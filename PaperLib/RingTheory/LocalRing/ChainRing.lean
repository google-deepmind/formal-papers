module

public import PaperLib.RingTheory.Artinian.CompositionSeries.BimoduleDuality
public import PaperLib.RingTheory.LocalRing.Noncommutative
public import Mathlib.RingTheory.ZMod.LocalRing
public import TauCeti.Algebra.Module.SpanRank
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.TrivSqZeroExt

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Lift
import TauCeti.RingTheory.Ideal.Operations

/-!
# Finite Chain Rings and Socle--Rank Duality

A **finite chain ring** (`Ring.IsFiniteChainRing A`) is an associative unital finite local ring
whose Jacobson radical `Ring.jacobson A` is a principal left ideal. Equivalently, its left and
right ideals form finite chains `(Ring.jacobson A) ^ k` (`0 ≤ k ≤ e`), every power is two-sided
and principal on both sides, `Aᵐᵒᵖ` is a finite chain ring, and `A` is quasi-Frobenius (Lam,
*A First Course in Noncommutative Rings*, §23; Horimoto--Shiromoto, LNCS 2227). Over `A`,
`Submodule.spanFinrank` agrees with the residue dimension and determines
`Nat.card (TauCeti.socle A X)`, yielding monotonicity, exactness bounds, left-right rank
symmetry, coordinate-support ranks, intermediate-rank realization, freeness of finitely generated
local projectives, free injective envelopes, and Horimoto--Shiromoto socle-rank duality.

## Main declarations

* `Ring.IsFiniteChainRing`, `Ring.isFiniteChainRing_iff`, `Ring.isFiniteChainRing_def`,
  `Ring.IsFiniteChainRing.exists_pow_jacobson_eq_bot`, `Ring.IsFiniteChainRing.nilpotencyIndex`,
  `Ring.IsFiniteChainRing.nilpotencyIndex_def`, `Ring.IsFiniteChainRing.one_le_nilpotencyIndex`,
  `Ring.IsFiniteChainRing.jacobson_pow_nilpotencyIndex`,
  `Ring.IsFiniteChainRing.jacobson_pow_ne_bot_of_lt`,
  `Ring.IsFiniteChainRing.jacobson_pow_eq_span_singleton`,
  `Ring.IsFiniteChainRing.exists_ideal_eq_jacobson_pow`, `Ring.IsFiniteChainRing.ideal_le_or_le`,
  `Ring.IsFiniteChainRing.coe_span_op_singleton_eq_jacobson`,
  `Ring.IsFiniteChainRing.mulOpposite`, `Ring.isFiniteChainRing_mulOpposite_iff`,
  `Ring.IsFiniteChainRing.coe_jacobson_pow_eq_span_op_singleton`,
  `Ring.IsFiniteChainRing.exists_op_submodule_eq_jacobson_pow`,
  `Ring.IsFiniteChainRing.op_submodule_le_or_le`,
  `Ring.IsFiniteChainRing.coe_rightAnnihilator_jacobson_pow`,
  `Ring.IsFiniteChainRing.leftAnnihilator_jacobson_pow`,
  `Ring.IsFiniteChainRing.isQuasiFrobenius`, `Ring.IsFiniteChainRing.toIsQuasiFrobenius`,
  `Ring.isFiniteChainRing_zmod_prime_pow`, `Ring.isFiniteChainRing_zmod_four`,
  `Ring.not_isFiniteChainRing_matrix_fin_two_zmod_two`,
  `Ring.isLocalRing_finite_trivSqZeroExt_zmod_two_and_not_isFiniteChainRing`.
* `Submodule.spanFinrank_top_eq_finrank_quotient_jacobson`,
  `Submodule.spanFinrank_eq_finrank_quotient_jacobson`,
  `Submodule.natCard_socle_eq_pow_spanFinrank`, `Submodule.spanFinrank_mono_of_finiteChainRing`,
  `Submodule.spanFinrank_le_add_quotient_of_finiteChainRing`,
  `Submodule.spanFinrank_left_eq_right_of_finiteChainRing`,
  `Submodule.spanFinrank_pi_finset_compl_bot`, `Submodule.spanFinrank_op_pi_finset_compl_bot`,
  `Submodule.exists_spanFinrank_eq_of_le_of_finiteChainRing`,
  `Module.nonempty_linearEquiv_fin_of_projective_of_isLocalRing`,
  `Module.Free.of_projective_of_isLocalRing`,
  `Submodule.exists_free_injectiveEnvelope_of_finiteChainRing`,
  `Submodule.exists_free_injectiveEnvelope_left_of_finiteChainRing`,
  `Submodule.spanFinrank_leftOrthogonal_pi_compl_bot_of_free`.

## References

* Yang Xu, Haibin Kan, Guangyue Han, *A Galois Connection Approach to Wei-Type Duality
  Theorems*, arXiv:2011.13599 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise
universe u v w

/-! ### Finite chain rings, ideal-power chains, opposite symmetry, quasi-Frobenius structure -/

namespace Ring

private lemma natCard_range_le_of_ker_le {G G₁ G₂ : Type*} [AddGroup G] [AddGroup G₁]
    [AddGroup G₂] [Finite G] (f₁ : G →+ G₁) (f₂ : G →+ G₂) (h : f₁.ker ≤ f₂.ker) :
    Nat.card f₂.range ≤ Nat.card f₁.range := by
  have hle := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective h)
  nlinarith [AddSubgroup.card_ker_mul_card_range f₁, AddSubgroup.card_ker_mul_card_range f₂,
    Nat.card_pos (α := f₁.ker)]

private lemma natCard_range_eq_of_ker_eq {G G₁ G₂ : Type*} [AddGroup G] [AddGroup G₁]
    [AddGroup G₂] [Finite G] (f₁ : G →+ G₁) (f₂ : G →+ G₂) (h : f₁.ker = f₂.ker) :
    Nat.card f₁.range = Nat.card f₂.range :=
  le_antisymm (natCard_range_le_of_ker_le f₂ f₁ h.symm.le) (natCard_range_le_of_ker_le f₁ f₂ h.le)

private lemma exists_least_pos_le {P : ℕ → Prop} {n : ℕ} (h0 : ¬ P 0) (hn : P n) :
    ∃ m, 0 < m ∧ m ≤ n ∧ P m ∧ ¬ P (m - 1) := by
  classical
  have hex : ∃ k, P k := ⟨n, hn⟩
  let m := Nat.find hex
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ Nat.find_spec hex)
  exact ⟨m, hm0, Nat.find_min' hex hn, Nat.find_spec hex, Nat.find_min hex (by omega)⟩

/-- A **finite chain ring** is an associative unital finite local ring whose Jacobson radical
`Ring.jacobson A` is a principal left ideal. -/
@[mk_iff]
class IsFiniteChainRing (A : Type u) [Ring A] : Prop extends IsLocalRing A where
  /-- The underlying ring is finite. -/
  finite : Finite A
  /-- The Jacobson radical is a principal left ideal. -/
  isPrincipal_jacobson : (Ring.jacobson A).IsPrincipal

attribute [instance 100] IsFiniteChainRing.finite

/-- Definitional characterization of `Ring.IsFiniteChainRing`. -/
theorem isFiniteChainRing_def (A : Type u) [Ring A] :
    IsFiniteChainRing A ↔ IsLocalRing A ∧ Finite A ∧ (Ring.jacobson A).IsPrincipal :=
  isFiniteChainRing_iff A

private lemma pow_isTwoSided {A : Type u} [Ring A] (I : Ideal A) [I.IsTwoSided] (k : ℕ) :
    (I ^ k).IsTwoSided := by
  induction k with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; infer_instance
  | succ _ _ => rw [Submodule.pow_succ]; infer_instance

namespace IsFiniteChainRing

/-- Existence of a positive exponent `e ≥ 1` where `(Ring.jacobson A) ^ e = ⊥`. -/
theorem exists_pow_jacobson_eq_bot (A : Type u) [Ring A] [IsFiniteChainRing A] :
    ∃ e : ℕ, 1 ≤ e ∧ (Ring.jacobson A) ^ e = ⊥ := by
  have _ : IsArtinianRing A := isArtinian_of_finite
  obtain ⟨e, he⟩ := IsArtinianRing.isNilpotent_jacobson A
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · rw [Submodule.pow_zero, Ideal.one_eq_top] at he; exact absurd he top_ne_bot
  · exact ⟨e, hpos, he⟩

/-- The **nilpotency index** of a finite chain ring `A`: the least positive integer `e ≥ 1` such
that `(Ring.jacobson A) ^ e = ⊥`. -/
noncomputable def nilpotencyIndex (A : Type u) [Ring A] [IsFiniteChainRing A] : ℕ :=
  @Nat.find (fun e ↦ 1 ≤ e ∧ (Ring.jacobson A) ^ e = ⊥) (Classical.decPred _)
    (exists_pow_jacobson_eq_bot A)

/-- Unfolding lemma for `Ring.IsFiniteChainRing.nilpotencyIndex`. -/
theorem nilpotencyIndex_def (A : Type u) [Ring A] [IsFiniteChainRing A] :
    nilpotencyIndex A =
      @Nat.find (fun e ↦ 1 ≤ e ∧ (Ring.jacobson A) ^ e = ⊥) (Classical.decPred _)
        (exists_pow_jacobson_eq_bot A) := by rfl

private lemma nilpotencyIndex_spec (A : Type u) [Ring A] [IsFiniteChainRing A] :
    1 ≤ nilpotencyIndex A ∧ (Ring.jacobson A) ^ nilpotencyIndex A = ⊥ :=
  @Nat.find_spec (fun e ↦ 1 ≤ e ∧ (Ring.jacobson A) ^ e = ⊥) (Classical.decPred _)
    (exists_pow_jacobson_eq_bot A)

/-- The nilpotency index of any finite chain ring is at least `1`. -/
theorem one_le_nilpotencyIndex (A : Type u) [Ring A] [IsFiniteChainRing A] :
    1 ≤ nilpotencyIndex A := (nilpotencyIndex_spec A).1

/-- The Jacobson radical vanishes at the nilpotency index:
`(Ring.jacobson A) ^ nilpotencyIndex A = ⊥`. -/
@[simp]
theorem jacobson_pow_nilpotencyIndex (A : Type u) [Ring A] [IsFiniteChainRing A] :
    (Ring.jacobson A) ^ nilpotencyIndex A = ⊥ := (nilpotencyIndex_spec A).2

/-- When `Ideal.span {π} = Ring.jacobson A`, every power `(Ring.jacobson A) ^ k` is the
principal left ideal `Ideal.span {π ^ k}`. -/
theorem jacobson_pow_eq_span_singleton {A : Type u} [Ring A] {π : A}
    (hπ : Ideal.span {π} = Ring.jacobson A) (k : ℕ) :
    (Ring.jacobson A) ^ k = Ideal.span {π ^ k} := by
  induction k with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ k ih =>
    have _ : ((Ring.jacobson A) ^ k).IsTwoSided := pow_isTwoSided (Ring.jacobson A) k
    rw [Submodule.pow_succ, ih]
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y hy ↦ ?_) ?_
    · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp (hπ ▸ hy)
      obtain ⟨c, hc⟩ :=
        Ideal.mem_span_singleton'.mp (ih ▸ Ideal.IsTwoSided.mul_mem_of_left b (ih ▸ hx))
      exact Ideal.mem_span_singleton'.mpr ⟨c, by rw [← mul_assoc, ← hc, mul_assoc, ← pow_succ]⟩
    · rw [Ideal.span_singleton_le_iff_mem, pow_succ]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (hπ ▸ Ideal.mem_span_singleton_self _)

section IdealStructure

variable {A : Type u} [Ring A] [IsFiniteChainRing A]

/-- Every smaller power `k < nilpotencyIndex A` of `Ring.jacobson A` is nonzero. -/
theorem jacobson_pow_ne_bot_of_lt {k : ℕ} (hk : k < nilpotencyIndex A) :
    (Ring.jacobson A) ^ k ≠ ⊥ := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [Submodule.pow_zero, Ideal.one_eq_top]; exact top_ne_bot
  · exact fun hbot ↦ (@Nat.find_min (fun e ↦ 1 ≤ e ∧ (Ring.jacobson A) ^ e = ⊥)
      (Classical.decPred _) (exists_pow_jacobson_eq_bot A) k hk) ⟨hpos, hbot⟩

private lemma isUnit_of_mul_pow_not_mem_succ {π u : A} (hπ : Ideal.span {π} = Ring.jacobson A)
    (k : ℕ) (hnot : u * π ^ k ∉ (Ring.jacobson A) ^ (k + 1)) : IsUnit u := by
  by_contra hnu; apply hnot; rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu)
    (jacobson_pow_eq_span_singleton hπ k ▸ Ideal.mem_span_singleton_self _)

/-- Every left ideal `I : Ideal A` of a finite chain ring equals `(Ring.jacobson A) ^ k` for
some `k ≤ nilpotencyIndex A`. -/
theorem exists_ideal_eq_jacobson_pow (I : Ideal A) :
    ∃ k : ℕ, k ≤ nilpotencyIndex A ∧ I = (Ring.jacobson A) ^ k := by
  by_cases hbot : I = ⊥
  · exact ⟨nilpotencyIndex A, le_rfl, by rw [hbot, jacobson_pow_nilpotencyIndex]⟩
  obtain ⟨π, hπ⟩ := IsFiniteChainRing.isPrincipal_jacobson (A := A); have hJ := hπ.symm
  obtain ⟨m, hm0, _, hm, hk⟩ := exists_least_pos_le (P := fun k ↦ ¬ (I ≤ (Ring.jacobson A) ^ k))
    (n := nilpotencyIndex A) (by simp [Submodule.pow_zero, Ideal.one_eq_top])
    fun h ↦ hbot (le_bot_iff.mp (h.trans_eq (jacobson_pow_nilpotencyIndex A)))
  let k := m - 1; have hI : I ≤ (Ring.jacobson A) ^ k := not_not.mp hk
  obtain ⟨x, hxI, _⟩ := not_le_iff_exists_mem_notMem.mp hm
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp (jacobson_pow_eq_span_singleton hJ k ▸ hI hxI)
  have hu := isUnit_of_mul_pow_not_mem_succ hJ k (by rwa [Nat.sub_add_cancel hm0])
  have hpi : π ^ k ∈ I := by
    have hmul := I.mul_mem_left ((hu.unit⁻¹ : Aˣ) : A) hxI
    rwa [← mul_assoc, hu.val_inv_mul, one_mul] at hmul
  refine ⟨k, by omega, le_antisymm hI ?_⟩
  rw [jacobson_pow_eq_span_singleton hJ k, Ideal.span_singleton_le_iff_mem]; exact hpi

/-- The left ideals of a finite chain ring form a chain under inclusion. -/
theorem ideal_le_or_le (I₁ I₂ : Ideal A) : I₁ ≤ I₂ ∨ I₂ ≤ I₁ := by
  obtain ⟨k₁, _, rfl⟩ := exists_ideal_eq_jacobson_pow I₁
  obtain ⟨k₂, _, rfl⟩ := exists_ideal_eq_jacobson_pow I₂
  exact (le_total k₁ k₂).elim (fun h ↦ Or.inr (Ideal.pow_le_pow_right h))
    (fun h ↦ Or.inl (Ideal.pow_le_pow_right h))

private lemma mul_pow_eq_zero_iff {π : A} (hπ : Ideal.span {π} = Ring.jacobson A)
    {k : ℕ} (hk : k ≤ nilpotencyIndex A) (a : A) :
    a * π ^ k = 0 ↔ a ∈ (Ring.jacobson A) ^ (nilpotencyIndex A - k) := by
  constructor
  · intro ha
    let K : Ideal A := LinearMap.ker (LinearMap.mulRight A (π ^ k))
    obtain ⟨m, _, hm⟩ := exists_ideal_eq_jacobson_pow K
    have haK : a ∈ K := ha; rw [hm] at haK; refine Ideal.pow_le_pow_right ?_ haK
    by_contra hlt
    have hmem : π ^ m ∈ K :=
      hm.symm ▸ jacobson_pow_eq_span_singleton hπ m ▸ Ideal.mem_span_singleton_self _
    have hzero : π ^ (m + k) = 0 := by change π ^ m * π ^ k = 0 at hmem; rwa [← pow_add] at hmem
    exact jacobson_pow_ne_bot_of_lt (A := A) (k := m + k) (by omega)
      (by rw [jacobson_pow_eq_span_singleton hπ (m + k), hzero, Ideal.span_singleton_eq_bot])
  · intro ha
    have hmul := Ideal.mul_mem_mul ha
      (jacobson_pow_eq_span_singleton hπ k ▸ Ideal.mem_span_singleton_self _)
    rwa [← Ideal.IsTwoSided.pow_add, Nat.sub_add_cancel hk, jacobson_pow_nilpotencyIndex,
      Submodule.mem_bot] at hmul

private lemma pow_mul_eq_zero_iff_left_lt {π : A} (hπ : Ideal.span {π} = Ring.jacobson A)
    (he2 : 2 ≤ nilpotencyIndex A) (a : A) (ha : π * a = 0) :
    a ∈ (Ring.jacobson A) ^ (nilpotencyIndex A - 1) := by
  by_contra hanot
  obtain ⟨m₁, hm₁0, hm₁_le, _, hm⟩ := exists_least_pos_le
    (P := fun m ↦ a ∉ (Ring.jacobson A) ^ m) (n := nilpotencyIndex A - 1)
    (by simp [Submodule.pow_zero, Ideal.one_eq_top]) hanot
  let m := m₁ - 1
  obtain ⟨u, hu⟩ :=
    Ideal.mem_span_singleton'.mp (jacobson_pow_eq_span_singleton hπ m ▸ not_not.mp hm)
  have hu_unit := isUnit_of_mul_pow_not_mem_succ hπ m (by rwa [hu, Nat.sub_add_cancel hm₁0])
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp
    (hπ ▸ Ideal.IsTwoSided.mul_mem_of_left u (hπ ▸ Ideal.mem_span_singleton_self π))
  have hv_unit : IsUnit v := by
    by_contra hnu; have hvJ := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu
    have h2 : π * u ∈ (Ring.jacobson A) ^ 2 := by
      rw [← hv, show (2 : ℕ) = 1 + 1 from rfl, Ideal.IsTwoSided.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul hvJ (hπ ▸ Ideal.mem_span_singleton_self π)
    have _ : ((Ring.jacobson A) ^ 2).IsTwoSided := pow_isTwoSided (Ring.jacobson A) 2
    have hpi2 : π ∈ (Ring.jacobson A) ^ 2 := by
      have h := Ideal.IsTwoSided.mul_mem_of_left ((hu_unit.unit⁻¹ : Aˣ) : A) h2
      rwa [mul_assoc, hu_unit.mul_val_inv, mul_one] at h
    have hJle : Ring.jacobson A ≤ (Ring.jacobson A) ^ 2 := by
      rw [← hπ, Ideal.span_singleton_le_iff_mem, hπ]; exact hpi2
    have hJle_pow : ∀ n, 1 ≤ n → Ring.jacobson A ≤ (Ring.jacobson A) ^ n :=
      Nat.le_induction (Submodule.pow_one _).ge fun _ _ ih ↦ hJle.trans (by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one]
        exact Ideal.mul_mono_left ih)
    exact jacobson_pow_ne_bot_of_lt (k := 1) (by omega)
      ((Submodule.pow_one _).trans (le_bot_iff.mp
        ((hJle_pow _ (one_le_nilpotencyIndex A)).trans_eq (jacobson_pow_nilpotencyIndex A))))
  have hpow0 : π ^ (m + 1) = 0 := by
    have hvpow : v * π ^ (m + 1) = 0 := by rw [pow_succ', ← mul_assoc, hv, mul_assoc, hu, ha]
    have hmul := congrArg (fun x ↦ ((hv_unit.unit⁻¹ : Aˣ) : A) * x) hvpow
    simpa [← mul_assoc, hv_unit.val_inv_mul] using hmul
  exact jacobson_pow_ne_bot_of_lt (A := A) (k := m + 1) (by omega)
    (by rw [jacobson_pow_eq_span_singleton hπ (m + 1), hpow0, Ideal.span_singleton_eq_bot])

/-- If `Ideal.span {π} = Ring.jacobson A`, then `π` also generates `Ring.jacobson A` as a right
ideal (`Submodule.span Aᵐᵒᵖ {π}`). -/
theorem coe_span_op_singleton_eq_jacobson {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) :
    (Submodule.span Aᵐᵒᵖ ({π} : Set A) : Set A) = (Ring.jacobson A : Set A) := by
  let Rsub : Submodule Aᵐᵒᵖ A :=
    { carrier := (Ring.jacobson A : Set A), add_mem' := (Ring.jacobson A).add_mem,
      zero_mem' := (Ring.jacobson A).zero_mem,
      smul_mem' := fun r {_} hx ↦ by
        rw [MulOpposite.smul_eq_mul_unop]; exact Ideal.IsTwoSided.mul_mem_of_left r.unop hx }
  have hsub : Submodule.span Aᵐᵒᵖ ({π} : Set A) ≤ Rsub := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change π ∈ Ring.jacobson A; rw [← hπ]; exact Ideal.mem_span_singleton_self π
  change (Submodule.span Aᵐᵒᵖ ({π} : Set A) : Set A) = (Rsub : Set A)
  rcases Nat.eq_or_lt_of_le (one_le_nilpotencyIndex A) with he1 | he2
  · have hJbot : Ring.jacobson A = ⊥ := by
      have h := jacobson_pow_nilpotencyIndex A; rwa [← he1, Submodule.pow_one] at h
    have hpi0 : π = 0 := (Submodule.mem_bot A).mp (hJbot ▸ hπ ▸ Ideal.mem_span_singleton_self π)
    ext x; simp [Rsub, hJbot, hpi0]
  · let fR : A →+ A := ⟨⟨fun a ↦ a * π, zero_mul _⟩, fun _ _ ↦ add_mul _ _ _⟩
    let fL : A →+ A := ⟨⟨fun a ↦ π * a, mul_zero _⟩, fun _ _ ↦ mul_add _ _ _⟩
    have hkerR : fR.ker = ((Ring.jacobson A) ^ (nilpotencyIndex A - 1)).toAddSubgroup := by
      ext a; simpa [fR] using mul_pow_eq_zero_iff hπ (one_le_nilpotencyIndex A) a
    have hrangeR : fR.range = (Ring.jacobson A).toAddSubgroup := by
      ext x; rw [AddMonoidHom.mem_range, ← hπ]; exact (Ideal.mem_span_singleton').symm
    have hkerL : fL.ker ≤ fR.ker := fun a ha ↦ hkerR ▸ pow_mul_eq_zero_iff_left_lt hπ he2 a ha
    have hrangeL : fL.range = (Submodule.span Aᵐᵒᵖ ({π} : Set A)).toAddSubgroup := by
      ext x
      rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦
          ⟨MulOpposite.op a, by simpa [MulOpposite.smul_eq_mul_unop, fL] using ha⟩,
        fun ⟨r, hr⟩ ↦ ⟨r.unop, by simpa [MulOpposite.smul_eq_mul_unop, fL] using hr⟩⟩
    have hcard_le := natCard_range_le_of_ker_le fL fR hkerL; rw [hrangeR, hrangeL] at hcard_le
    classical
    let _ := Fintype.ofFinite (Submodule.span Aᵐᵒᵖ ({π} : Set A)); let _ := Fintype.ofFinite Rsub
    have hsurj := ((Fintype.bijective_iff_injective_and_card (Submodule.inclusion hsub)).mpr
      ⟨Submodule.inclusion_injective hsub, Nat.le_antisymm
        (Fintype.card_le_of_injective _ (Submodule.inclusion_injective hsub))
        (by rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card])⟩).2
    exact congrArg SetLike.coe (le_antisymm hsub fun x hx ↦ by
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩; have hyx : y.val = x := congrArg Subtype.val hy
      exact hyx ▸ y.property)

private lemma span_op_singleton_eq_jacobson_op {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) :
    Ideal.span {MulOpposite.op π} = Ring.jacobson Aᵐᵒᵖ := by
  ext X
  have hcoe := Set.ext_iff.mp (coe_span_op_singleton_eq_jacobson hπ) X.unop
  rw [SetLike.mem_coe, Submodule.mem_span_singleton, SetLike.mem_coe,
    ← TauCeti.Ring.mem_jacobson_mulOpposite_iff] at hcoe
  rw [Ideal.mem_span_singleton', ← hcoe]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by
      simpa [MulOpposite.smul_eq_mul_unop] using congrArg MulOpposite.unop hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, MulOpposite.unop_injective (by
      simpa [MulOpposite.smul_eq_mul_unop] using hr)⟩⟩

/-- The opposite ring `Aᵐᵒᵖ` of a finite chain ring `A` is also a finite chain ring. -/
instance mulOpposite : IsFiniteChainRing Aᵐᵒᵖ where
  finite := Finite.of_equiv A MulOpposite.opEquiv
  isPrincipal_jacobson := by
    obtain ⟨π, hπ⟩ := IsFiniteChainRing.isPrincipal_jacobson (A := A)
    exact ⟨MulOpposite.op π, (span_op_singleton_eq_jacobson_op hπ.symm).symm⟩

private lemma nilpotencyIndex_mulOpposite : nilpotencyIndex Aᵐᵒᵖ = nilpotencyIndex A := by
  refine le_antisymm ?_ ?_ <;>
    refine @Nat.find_min' _ (Classical.decPred _) _ _ ⟨one_le_nilpotencyIndex _,
      eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · rw [TauCeti.Ring.mem_jacobson_mulOpposite_pow_iff, jacobson_pow_nilpotencyIndex,
      Submodule.mem_bot] at hx
    exact MulOpposite.unop_injective (by simpa using hx)
  · rw [← TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff,
      jacobson_pow_nilpotencyIndex Aᵐᵒᵖ, Submodule.mem_bot] at hx
    exact MulOpposite.op_injective (by simpa using hx)

/-- Every power `(Ring.jacobson A) ^ k` is also generated as a right ideal by `π ^ k` whenever
`Ideal.span {π} = Ring.jacobson A`. -/
theorem coe_jacobson_pow_eq_span_op_singleton {π : A} (hπ : Ideal.span {π} = Ring.jacobson A)
    (k : ℕ) :
    (((Ring.jacobson A) ^ k : Ideal A) : Set A) =
      (Submodule.span Aᵐᵒᵖ ({π ^ k} : Set A) : Set A) := by
  have hpow := jacobson_pow_eq_span_singleton (span_op_singleton_eq_jacobson_op hπ) k
  ext x
  rw [SetLike.mem_coe, ← TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff, hpow,
    Ideal.mem_span_singleton', SetLike.mem_coe, Submodule.mem_span_singleton]
  simp only [← MulOpposite.op_pow, MulOpposite.smul_eq_mul_unop]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, by simpa [MulOpposite.unop_mul] using congrArg MulOpposite.unop hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨r, MulOpposite.unop_injective (by simpa [MulOpposite.unop_mul] using hr)⟩⟩

/-- Every right ideal `J : Submodule Aᵐᵒᵖ A` of a finite chain ring has the same underlying set
as `(Ring.jacobson A) ^ k` for some `k ≤ nilpotencyIndex A`. -/
theorem exists_op_submodule_eq_jacobson_pow (J : Submodule Aᵐᵒᵖ A) :
    ∃ k : ℕ, k ≤ nilpotencyIndex A ∧
      (J : Set A) = (((Ring.jacobson A) ^ k : Ideal A) : Set A) := by
  let e : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := MulOpposite.opLinearEquiv Aᵐᵒᵖ
  obtain ⟨k, hk, hkI⟩ := exists_ideal_eq_jacobson_pow (J.map e.toLinearMap)
  refine ⟨k, nilpotencyIndex_mulOpposite (A := A) ▸ hk, ?_⟩
  ext x
  have hx : e x ∈ J.map e.toLinearMap ↔ x ∈ J :=
    ⟨fun ⟨_, hy, hyx⟩ ↦ e.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [SetLike.mem_coe, ← hx, hkI, SetLike.mem_coe]
  exact TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff

/-- The right ideals of a finite chain ring form a chain under inclusion. -/
theorem op_submodule_le_or_le (J₁ J₂ : Submodule Aᵐᵒᵖ A) : J₁ ≤ J₂ ∨ J₂ ≤ J₁ := by
  obtain ⟨k₁, _, hk₁⟩ := exists_op_submodule_eq_jacobson_pow J₁
  obtain ⟨k₂, _, hk₂⟩ := exists_op_submodule_eq_jacobson_pow J₂
  rcases le_total k₁ k₂ with h | h
  · right; intro _ hx; rw [← SetLike.mem_coe, hk₁]; rw [← SetLike.mem_coe, hk₂] at hx
    exact Ideal.pow_le_pow_right h hx
  · left; intro _ hx; rw [← SetLike.mem_coe, hk₂]; rw [← SetLike.mem_coe, hk₁] at hx
    exact Ideal.pow_le_pow_right h hx

private theorem pow_mul_eq_zero_iff {π : A} (hπ : Ideal.span {π} = Ring.jacobson A)
    {k : ℕ} (hk : k ≤ nilpotencyIndex A) (a : A) :
    π ^ k * a = 0 ↔ a ∈ (Ring.jacobson A) ^ (nilpotencyIndex A - k) := by
  have h := mul_pow_eq_zero_iff (span_op_singleton_eq_jacobson_op hπ)
    (nilpotencyIndex_mulOpposite (A := A) ▸ hk) (MulOpposite.op a)
  rwa [← MulOpposite.op_pow, ← MulOpposite.op_mul, MulOpposite.op_eq_zero_iff,
    nilpotencyIndex_mulOpposite, TauCeti.Ring.op_mem_jacobson_mulOpposite_pow_iff] at h

/-- Right annihilator of `(Ring.jacobson A) ^ k` (`k ≤ nilpotencyIndex A`) has underlying set
`(Ring.jacobson A) ^ (nilpotencyIndex A - k)`. -/
theorem coe_rightAnnihilator_jacobson_pow {k : ℕ} (hk : k ≤ nilpotencyIndex A) :
    (Ring.rightAnnihilator ((Ring.jacobson A ^ k : Ideal A) : Set A) : Set A) =
      (((Ring.jacobson A) ^ (nilpotencyIndex A - k) : Ideal A) : Set A) := by
  obtain ⟨π, hπ⟩ := IsFiniteChainRing.isPrincipal_jacobson (A := A); ext a
  rw [SetLike.mem_coe, Ring.mem_rightAnnihilator, SetLike.mem_coe,
    ← pow_mul_eq_zero_iff hπ.symm hk a]
  refine ⟨fun h ↦ h (π ^ k) (jacobson_pow_eq_span_singleton hπ.symm k ▸
      Ideal.mem_span_singleton_self _), fun h s hs ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (jacobson_pow_eq_span_singleton hπ.symm k ▸ hs)
  rw [mul_assoc, h, mul_zero]

/-- Left annihilator of `(Ring.jacobson A) ^ k` (`k ≤ nilpotencyIndex A`) is
`(Ring.jacobson A) ^ (nilpotencyIndex A - k)`. -/
theorem leftAnnihilator_jacobson_pow {k : ℕ} (hk : k ≤ nilpotencyIndex A) :
    Ring.leftAnnihilator ((Ring.jacobson A ^ k : Ideal A) : Set A) =
      (Ring.jacobson A) ^ (nilpotencyIndex A - k) := by
  obtain ⟨π, hπ⟩ := IsFiniteChainRing.isPrincipal_jacobson (A := A); ext a
  rw [Ring.mem_leftAnnihilator, ← mul_pow_eq_zero_iff hπ.symm hk a]
  refine ⟨fun h ↦ h (π ^ k) (jacobson_pow_eq_span_singleton hπ.symm k ▸
      Ideal.mem_span_singleton_self _), fun h s hs ↦ ?_⟩
  have hs' : s ∈ Submodule.span Aᵐᵒᵖ ({π ^ k} : Set A) := by
    rw [← SetLike.mem_coe, ← coe_jacobson_pow_eq_span_op_singleton hπ.symm k]; exact hs
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hs'
  rw [MulOpposite.smul_eq_mul_unop] at hr; rw [← hr, ← mul_assoc, h, zero_mul]

end IdealStructure

/-- Every finite chain ring is quasi-Frobenius (`Ring.IsQuasiFrobenius`), proved via two-sided
annihilator closure on ideal powers `(Ring.jacobson A) ^ k`. -/
theorem isQuasiFrobenius (A : Type u) [Ring A] [IsFiniteChainRing A] : IsQuasiFrobenius A := by
  have _ : IsArtinianRing A := isArtinian_of_finite
  have _ : IsArtinianRing Aᵐᵒᵖ := isArtinian_of_finite
  refine IsQuasiFrobenius.of_isNoetherianRing_of_double_annihilator (fun I ↦ ?_) (fun J ↦ ?_)
  · obtain ⟨k, hk, rfl⟩ := exists_ideal_eq_jacobson_pow I
    rw [coe_rightAnnihilator_jacobson_pow hk, leftAnnihilator_jacobson_pow (Nat.sub_le _ _),
      Nat.sub_sub_self hk]
  · obtain ⟨k, hk, hJ⟩ := exists_op_submodule_eq_jacobson_pow J
    apply SetLike.coe_injective
    rw [hJ, leftAnnihilator_jacobson_pow hk, coe_rightAnnihilator_jacobson_pow (Nat.sub_le _ _),
      Nat.sub_sub_self hk]

/-- Every finite chain ring is quasi-Frobenius. -/
instance (priority := 100) toIsQuasiFrobenius {A : Type u} [Ring A] [IsFiniteChainRing A] :
    IsQuasiFrobenius A := isQuasiFrobenius A

end IsFiniteChainRing

/-- Symmetry of `Ring.IsFiniteChainRing` under passing to the opposite ring `Aᵐᵒᵖ`. -/
theorem isFiniteChainRing_mulOpposite_iff (R : Type u) [Ring R] :
    IsFiniteChainRing Rᵐᵒᵖ ↔ IsFiniteChainRing R :=
  ⟨fun _ ↦ by
    let e := RingEquiv.opOp R; let _ := IsFiniteChainRing.mulOpposite (A := Rᵐᵒᵖ)
    obtain ⟨π, hπ⟩ := IsFiniteChainRing.isPrincipal_jacobson (A := Rᵐᵒᵖᵐᵒᵖ)
    refine { toIsLocalRing := e.symm.isLocalRing,
             finite := Finite.of_equiv Rᵐᵒᵖ MulOpposite.opEquiv.symm,
             isPrincipal_jacobson := ⟨e.symm π, ?_⟩ }
    ext x; rw [Ideal.mem_span_singleton']
    have hmem : e x ∈ Ring.jacobson Rᵐᵒᵖᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
      change MulOpposite.op (MulOpposite.op x) ∈ Ring.jacobson Rᵐᵒᵖᵐᵒᵖ ↔ x ∈ Ring.jacobson R
      simp
    rw [← hmem, hπ, Ideal.mem_span_singleton']
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨e.symm r, e.injective (by simpa using hr)⟩,
      fun ⟨r, hr⟩ ↦ ⟨e r, by simpa using congrArg e hr⟩⟩, fun _ ↦ inferInstance⟩

/-! ### Concrete finite chain ring and separation witnesses -/

/-- Every prime-power quotient `ZMod (p ^ k)` (`p` prime, `k ≠ 0`) is a finite chain ring. -/
theorem isFiniteChainRing_zmod_prime_pow (p k : ℕ) [Fact p.Prime] [NeZero k] :
    IsFiniteChainRing (ZMod (p ^ k)) where
  toIsLocalRing := inferInstance; finite := inferInstance
  isPrincipal_jacobson := by
    have hp : Nat.Prime p := Fact.out; have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    have hpn : ¬ IsUnit (p : ZMod (p ^ k)) := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk]; simp [hp.ne_one]
    refine ⟨(p : ZMod (p ^ k)), ?_⟩
    ext x; rw [Ideal.mem_span_singleton', TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit]
    refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ hu ↦ hpn (isUnit_of_mul_isUnit_right (hq ▸ hu))⟩
    obtain ⟨m, hm⟩ : p ∣ x.val := by
      by_contra hd; exact hx (by
        rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk]
        exact (hp.coprime_iff_not_dvd.mpr hd).symm)
    exact ⟨(m : ZMod (p ^ k)), by rw [← ZMod.natCast_zmod_val x, hm, Nat.cast_mul, mul_comm]⟩

/-- `ZMod 4` is a finite chain ring. -/
theorem isFiniteChainRing_zmod_four : IsFiniteChainRing (ZMod 4) :=
  isFiniteChainRing_zmod_prime_pow 2 2

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is finite, yet fails `IsLocalRing` and therefore fails
`Ring.IsFiniteChainRing`. -/
theorem not_isFiniteChainRing_matrix_fin_two_zmod_two :
    Finite (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      ¬ IsFiniteChainRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let _ : IsLocalRing (Matrix (Fin 2) (Fin 2) (ZMod 2)) := h.toIsLocalRing
  have he : IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ZMod 2)) := by
    simp [IsIdempotentElem]
  rcases he.eq_zero_or_eq_one_of_isLocalRing with h0 | h1
  · simpa using congrFun (congrFun h0 (0 : Fin 2)) (0 : Fin 2)
  · simpa using congrFun (congrFun h1 (1 : Fin 2)) (1 : Fin 2)

/-- `TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)` is a finite local ring that is not quasi-Frobenius
and therefore not a finite chain ring. -/
theorem isLocalRing_finite_trivSqZeroExt_zmod_two_and_not_isFiniteChainRing :
    IsLocalRing (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      Finite (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) ∧
      ¬ IsFiniteChainRing (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) := by
  have h := isLocalRing_trivSqZeroExt_prod_and_not_isSelfInjective (ZMod 2)
  have _ : Finite (TrivSqZeroExt (ZMod 2) (ZMod 2 × ZMod 2)) := Module.finite_of_finite (ZMod 2)
  exact ⟨h.1, ‹_›, fun _ ↦ h.2.2.2.2.2.2.2.2 (IsFiniteChainRing.isQuasiFrobenius _)⟩

end Ring

/-! ### Minimum generator rank `Submodule.spanFinrank` over finite chain rings -/

namespace Submodule

section QuotientJacobsonBase

variable {A : Type u} [Ring A] {X : Type v} [AddCommGroup X] [Module A X]

private lemma quotient_jacobson_span_set_eq
    (s : Set (X ⧸ Ring.jacobson A • (⊤ : Submodule A X))) :
    (Submodule.span (A ⧸ Ring.jacobson A) s :
        Set (X ⧸ Ring.jacobson A • (⊤ : Submodule A X))) =
      (Submodule.span A s : Set (X ⧸ Ring.jacobson A • (⊤ : Submodule A X))) := by
  refine Set.Subset.antisymm (fun q hq ↦ ?_) (fun q hq ↦ ?_) <;>
    induction hq using Submodule.span_induction with
    | mem _ hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul c _ _ hy =>
      first
      | (obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c; exact Submodule.smul_mem _ a hy)
      | exact Submodule.smul_mem _ (Ideal.Quotient.mk (Ring.jacobson A) c) hy

private lemma finite_quotient_jacobson_of_finite [Module.Finite A X] :
    Module.Finite (A ⧸ Ring.jacobson A) (X ⧸ Ring.jacobson A • (⊤ : Submodule A X)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := X)
  refine Module.finite_def.mpr ⟨s.image (Ring.jacobson A • (⊤ : Submodule A X)).mkQ,
    SetLike.coe_injective ?_⟩
  rw [quotient_jacobson_span_set_eq, Finset.coe_image, ← Submodule.map_span, hs,
    Submodule.map_top, Submodule.range_mkQ]; rfl

end QuotientJacobsonBase

section LocalNakayamaSpanFinrank

variable {A : Type u} [Ring A] [IsLocalRing A]
variable {X : Type v} [AddCommGroup X] [Module A X]

/-- **Nakayama equality for minimum generator rank**: for a finitely generated module `X` over
any local ring `A`, `(⊤ : Submodule A X).spanFinrank` equals the dimension of `X ⧸ J • ⊤` over the
residue division ring `A ⧸ Ring.jacobson A`. -/
theorem spanFinrank_top_eq_finrank_quotient_jacobson [Module.Finite A X] :
    (⊤ : Submodule A X).spanFinrank =
      Module.finrank (A ⧸ Ring.jacobson A) (X ⧸ Ring.jacobson A • (⊤ : Submodule A X)) := by
  classical
  let J := Ring.jacobson A; let K := A ⧸ J; let Q := X ⧸ J • (⊤ : Submodule A X)
  have _ : Module.Finite K Q := finite_quotient_jacobson_of_finite
  let b := Module.finBasis K Q
  have hle : (⊤ : Submodule A X).spanFinrank ≤ Module.finrank K Q := by
    choose x hx using fun i ↦ Submodule.mkQ_surjective (J • (⊤ : Submodule A X)) (b i)
    let S : Submodule A X := Submodule.span A (Set.range x)
    have hmapS : S.map (J • (⊤ : Submodule A X)).mkQ = ⊤ := by
      rw [Submodule.eq_top_iff']; intro q
      have hq : q ∈ Submodule.span A (Set.range b) := by
        rw [← SetLike.mem_coe, ← quotient_jacobson_span_set_eq, SetLike.mem_coe, b.span_eq]
        exact Submodule.mem_top
      induction hq using Submodule.span_induction with
      | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact ⟨x i, Submodule.subset_span ⟨i, rfl⟩, hx i⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul a _ _ hy => exact Submodule.smul_mem _ a hy
    have hsup : S ⊔ (J • (⊤ : Submodule A X)) = ⊤ := by
      rwa [Submodule.map_mkQ_eq_top, sup_comm] at hmapS
    have htopQ : (⊤ : Submodule A (X ⧸ S)) ≤ J • (⊤ : Submodule A (X ⧸ S)) := by
      rw [← (by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] :
        (J • (⊤ : Submodule A X)).map S.mkQ = J • (⊤ : Submodule A (X ⧸ S)))]
      intro q _; obtain ⟨y, rfl⟩ := S.mkQ_surjective q
      obtain ⟨s, hs, j, hj, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : y ∈ _)
      exact ⟨j, hj, by
        simp [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs]⟩
    have hS : S = ⊤ := eq_top_iff.mpr fun y _ ↦ (Submodule.Quotient.mk_eq_zero S).mp
      ((Submodule.mem_bot _).mp
        ((Submodule.FG.eq_bot_of_le_jacobson_smul Module.Finite.fg_top htopQ) ▸
          Submodule.mem_top : S.mkQ y ∈ _))
    nth_rw 1 [← hS, show S = Submodule.span A ((Finset.univ.image x : Finset X) : Set X) by
      simp [S, Finset.coe_image]]
    exact ((Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _)).trans (Finset.card_image_le.trans_eq (by simp))
  have hge : Module.finrank K Q ≤ (⊤ : Submodule A X).spanFinrank := by
    obtain ⟨s, hscard, hsspan⟩ :=
      (Module.Finite.fg_top (R := A) (M := X)).exists_span_finset_card_eq_spanFinrank
    have hqspan :
        Submodule.span K ((s.image (J • (⊤ : Submodule A X)).mkQ : Finset Q) : Set Q) = ⊤ :=
      SetLike.coe_injective (by
        rw [quotient_jacobson_span_set_eq, Finset.coe_image, ← Submodule.map_span, hsspan,
          Submodule.map_top, Submodule.range_mkQ]; rfl)
    have hle_card := linearIndependent_le_span_finset b b.linearIndependent
      (s.image (J • (⊤ : Submodule A X)).mkQ) hqspan
    rw [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_le] at hle_card
    exact hle_card.trans ((Finset.card_image_le).trans_eq hscard)
  exact le_antisymm hle hge

/-- Nakayama generator-rank equality for any finitely generated submodule `V : Submodule A X`. -/
theorem spanFinrank_eq_finrank_quotient_jacobson {V : Submodule A X} (hV : V.FG) :
    V.spanFinrank =
      Module.finrank (A ⧸ Ring.jacobson A) (V ⧸ Ring.jacobson A • (⊤ : Submodule A V)) := by
  have _ : Module.Finite A V := Module.Finite.iff_fg.mpr hV
  rw [← spanFinrank_top V]; exact spanFinrank_top_eq_finrank_quotient_jacobson

end LocalNakayamaSpanFinrank

section FiniteChainRank

variable {A : Type u} [Ring A] [Ring.IsFiniteChainRing A]
variable {X : Type v} [AddCommGroup X] [Module A X]

private lemma mem_socle_iff_jacobson_smul_eq_zero {Y : Type*} [AddCommGroup Y] [Module A Y]
    (y : Y) : y ∈ TauCeti.socle A Y ↔ ∀ r ∈ Ring.jacobson A, r • y = 0 := by
  refine ⟨fun hy r hr ↦ congrArg Subtype.val (Module.mem_annihilator.mp
    (IsSemisimpleModule.jacobson_le_annihilator A _ hr) ⟨y, hy⟩), fun hy ↦ ?_⟩
  let N : Submodule A Y :=
    { carrier := {z : Y | ∀ r ∈ Ring.jacobson A, r • z = 0},
      add_mem' := fun ha hb r hr ↦ by rw [smul_add, ha r hr, hb r hr, add_zero],
      zero_mem' := fun _ _ ↦ smul_zero _,
      smul_mem' := fun a {_} hz r hr ↦ by
        rw [smul_smul]; exact hz (r * a) (Ideal.IsTwoSided.mul_mem_of_left a hr) }
  have htor : Module.IsTorsionBySet A N (Ring.jacobson A) :=
    fun ⟨_, hz⟩ r ↦ Subtype.ext (hz r.val r.property)
  let _ := htor.module; have _ : IsSemisimpleModule (A ⧸ Ring.jacobson A) N := inferInstance
  exact (TauCeti.le_socle_iff_isSemisimpleModule (N := N)).mpr
    (htor.isSemisimpleModule_iff.mp inferInstance) hy

private lemma mem_socle_iff_generator_smul_eq_zero {Y : Type*} [AddCommGroup Y] [Module A Y]
    {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) (y : Y) :
    y ∈ TauCeti.socle A Y ↔ π • y = 0 := by
  rw [mem_socle_iff_jacobson_smul_eq_zero]
  refine ⟨fun h ↦ h π (hπ ▸ Ideal.mem_span_singleton_self π), fun h r hr ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp (hπ ▸ hr); rw [mul_smul, h, smul_zero]

private lemma jacobson_smul_top_eq_range_generator_smul {Y : Type*} [AddCommGroup Y] [Module A Y]
    {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) (y : Y) :
    y ∈ Ring.jacobson A • (⊤ : Submodule A Y) ↔ ∃ x : Y, π • x = y := by
  have hop := Ring.IsFiniteChainRing.coe_span_op_singleton_eq_jacobson hπ
  refine ⟨fun hy ↦ Submodule.smul_induction_on hy ?_ ?_, fun ⟨x, hx⟩ ↦
    hx ▸ Submodule.smul_mem_smul (hπ ▸ Ideal.mem_span_singleton_self π) Submodule.mem_top⟩
  · intro r hr x _
    have hr' : r ∈ Submodule.span Aᵐᵒᵖ ({π} : Set A) := by rw [← SetLike.mem_coe, hop]; exact hr
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hr'
    rw [MulOpposite.smul_eq_mul_unop] at hs; exact ⟨s.unop • x, by rw [← mul_smul, hs]⟩
  · rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, smul_add π x₁ x₂⟩

private lemma natCard_eq_pow_finrank_of_divisionRing {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nat.card V = Nat.card K ^ Module.finrank K V := by
  rw [Nat.card_congr (Module.finBasis K V).equivFun.toEquiv, Nat.card_pi, Finset.prod_const,
    Finset.card_fin]

private lemma one_lt_natCard_quotient_jacobson : 1 < Nat.card (A ⧸ Ring.jacobson A) := by
  have _ : Finite (A ⧸ Ring.jacobson A) := Quotient.finite _
  exact Finite.one_lt_card_iff_nontrivial.mpr inferInstance

private lemma natCard_socle_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Nat.card (TauCeti.socle R N) = Nat.card ↥(N ⊓ TauCeti.socle R M) := by
  rw [← TauCeti.map_subtype_socle N]
  exact Nat.card_congr
    ((TauCeti.socle R N).equivMapOfInjective N.subtype N.injective_subtype).toEquiv

private lemma finite_fun_of_finite (E R : Type*) [Finite E] [Finite R] : Finite (E → R) := by
  classical
  let _ := Fintype.ofFinite E; let _ := Fintype.ofFinite R; infer_instance

/-- For a finite module `X` over a finite chain ring `A`, the cardinality of its socle equals
`Nat.card (A ⧸ Ring.jacobson A) ^ (⊤ : Submodule A X).spanFinrank`. -/
theorem natCard_socle_eq_pow_spanFinrank [Module.Finite A X] :
    Nat.card (TauCeti.socle A X) =
      Nat.card (A ⧸ Ring.jacobson A) ^ (⊤ : Submodule A X).spanFinrank := by
  obtain ⟨π, hπ⟩ := Ring.IsFiniteChainRing.isPrincipal_jacobson (A := A)
  have _ : Finite X := Module.finite_of_finite A
  let T : X →+ X := ⟨⟨fun x ↦ π • x, smul_zero π⟩, smul_add π⟩
  have hkerT : T.ker = (TauCeti.socle A X).toAddSubgroup := by
    ext x; exact (mem_socle_iff_generator_smul_eq_zero hπ.symm x).symm
  have hrangeT : T.range = (Ring.jacobson A • (⊤ : Submodule A X)).toAddSubgroup := by
    ext y; exact (jacobson_smul_top_eq_range_generator_smul hπ.symm y).symm
  let fQ : X →+ (X ⧸ Ring.jacobson A • (⊤ : Submodule A X)) :=
    (Ring.jacobson A • (⊤ : Submodule A X)).mkQ.toAddMonoidHom
  have hkerQ : fQ.ker = (Ring.jacobson A • (⊤ : Submodule A X)).toAddSubgroup := by
    ext x; simp [fQ, Submodule.Quotient.mk_eq_zero]
  have hcardT := AddSubgroup.card_ker_mul_card_range T
  have hcardQ := AddSubgroup.card_ker_mul_card_range fQ
  rw [hkerT, hrangeT] at hcardT
  rw [hkerQ, AddMonoidHom.range_eq_top.mpr (Submodule.mkQ_surjective _),
    Nat.card_congr AddSubgroup.topEquiv.toEquiv] at hcardQ
  have hsoc_eq : Nat.card (TauCeti.socle A X) =
      Nat.card (X ⧸ Ring.jacobson A • (⊤ : Submodule A X)) :=
    Nat.mul_right_cancel Nat.card_pos (hcardT.trans (by rw [mul_comm, hcardQ]))
  have _ : Module.Finite (A ⧸ Ring.jacobson A) (X ⧸ Ring.jacobson A • (⊤ : Submodule A X)) :=
    finite_quotient_jacobson_of_finite
  have _ : Finite (A ⧸ Ring.jacobson A) := Quotient.finite _
  rw [hsoc_eq, natCard_eq_pow_finrank_of_divisionRing (K := A ⧸ Ring.jacobson A),
    spanFinrank_top_eq_finrank_quotient_jacobson]

/-- Monotonicity of minimum generator rank `Submodule.spanFinrank` under inclusion of finite
submodules over a finite chain ring. -/
theorem spanFinrank_mono_of_finiteChainRing {V W : Submodule A X} [Module.Finite A W]
    (hVW : V ≤ W) : V.spanFinrank ≤ W.spanFinrank := by
  have _ : Finite W := Module.finite_of_finite A
  have _ : Finite V := Finite.of_injective _ (Submodule.inclusion_injective hVW)
  have _ : Module.Finite A V := Module.Finite.of_finite
  let f : TauCeti.socle A V → TauCeti.socle A W := fun x ↦
    ⟨Submodule.inclusion hVW x.val, TauCeti.map_socle_le
        (Submodule.inclusion hVW) ⟨x.val, x.property, rfl⟩⟩
  have hcard := Nat.card_le_card_of_injective f fun _ _ hxy ↦
    Subtype.ext (Submodule.inclusion_injective hVW (congrArg Subtype.val hxy))
  rw [natCard_socle_eq_pow_spanFinrank, natCard_socle_eq_pow_spanFinrank,
    spanFinrank_top, spanFinrank_top] at hcard
  exact (Nat.pow_le_pow_iff_right one_lt_natCard_quotient_jacobson).mp hcard

/-- Exactness generator bound for finite submodules over a finite chain ring:
`W.spanFinrank ≤ V.spanFinrank + (⊤ : Submodule A (W ⧸ V.comap W.subtype)).spanFinrank`. -/
theorem spanFinrank_le_add_quotient_of_finiteChainRing (V W : Submodule A X)
    [Module.Finite A V] [Module.Finite A W] :
    W.spanFinrank ≤ V.spanFinrank + (⊤ : Submodule A (W ⧸ V.comap W.subtype)).spanFinrank := by
  let p : Submodule A W := V.comap W.subtype
  have _ : Finite W := Module.finite_of_finite A
  have _ : Module.Finite A p := Module.Finite.of_finite
  have hp_map : p.map W.subtype = V ⊓ W := by
    ext x; simp only [p, Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_inf]
    exact ⟨fun ⟨w, hwV, hwx⟩ ↦ ⟨hwx ▸ hwV, hwx ▸ w.property⟩, fun ⟨hxV, hxW⟩ ↦ ⟨⟨x, hxW⟩, hxV, rfl⟩⟩
  have hle := Submodule.spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank
    (p := p) (q := (⊤ : Submodule A W)) le_top (Module.Finite.iff_fg.mp inferInstance)
  rw [Submodule.spanFinrank_top, Submodule.map_top, Submodule.range_mkQ,
    ← Submodule.spanFinrank_map_eq_of_injective W.subtype W.injective_subtype, hp_map] at hle
  have hmono : (V ⊓ W).spanFinrank ≤ V.spanFinrank :=
    spanFinrank_mono_of_finiteChainRing inf_le_left
  omega

/-- **Left-right rank equality for two-sided submodules of `E → A`**: over a finite chain ring
`A`, if `L : Submodule A (E → A)` and `L_op : Submodule Aᵐᵒᵖ (E → A)` have the same underlying
subset, then `L.spanFinrank = L_op.spanFinrank`. -/
theorem spanFinrank_left_eq_right_of_finiteChainRing {E : Type w} [Finite E]
    (L : Submodule A (E → A)) (L_op : Submodule Aᵐᵒᵖ (E → A))
    (hL : (L : Set (E → A)) = L_op) : L.spanFinrank = L_op.spanFinrank := by
  obtain ⟨π, hπ⟩ := Ring.IsFiniteChainRing.isPrincipal_jacobson (A := A)
  have _ : Finite (E → A) := finite_fun_of_finite E A
  have _ : Module.Finite A L := Module.Finite.of_finite
  have _ : Module.Finite Aᵐᵒᵖ L_op := Module.Finite.of_finite
  have hsoc_pi : (TauCeti.socle A (E → A) : Set (E → A)) =
      (TauCeti.socle Aᵐᵒᵖ (E → A) : Set (E → A)) := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_socle_iff_generator_smul_eq_zero hπ.symm,
      mem_socle_iff_generator_smul_eq_zero
        (Ring.IsFiniteChainRing.span_op_singleton_eq_jacobson_op hπ.symm)]
    simp only [funext_iff, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact forall_congr' fun e ↦ by
      rw [← pow_one π, Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ.symm
        (Ring.IsFiniteChainRing.one_le_nilpotencyIndex A),
        ← Ring.IsFiniteChainRing.mul_pow_eq_zero_iff hπ.symm
        (Ring.IsFiniteChainRing.one_le_nilpotencyIndex A), pow_one]
  have hinf : (L ⊓ TauCeti.socle A (E → A) : Set (E → A)) =
      (L_op ⊓ TauCeti.socle Aᵐᵒᵖ (E → A) : Set (E → A)) := by
    ext x; change x ∈ L ∧ x ∈ TauCeti.socle A (E → A) ↔ x ∈ L_op ∧ x ∈ TauCeti.socle Aᵐᵒᵖ (E → A)
    simp only [← SetLike.mem_coe]; rw [hL, hsoc_pi]
  have hcard_eq : Nat.card (TauCeti.socle A L) = Nat.card (TauCeti.socle Aᵐᵒᵖ L_op) := by
    rw [natCard_socle_submodule, natCard_socle_submodule]
    exact Nat.card_congr (Set.equivOfEq hinf)
  rw [natCard_socle_eq_pow_spanFinrank, natCard_socle_eq_pow_spanFinrank,
    spanFinrank_top, spanFinrank_top] at hcard_eq
  have hbase : Nat.card (Aᵐᵒᵖ ⧸ Ring.jacobson Aᵐᵒᵖ) = Nat.card (A ⧸ Ring.jacobson A) :=
    Nat.card_congr ((TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv A).toEquiv.trans
      MulOpposite.opEquiv.symm)
  rw [hbase] at hcard_eq
  exact Nat.pow_right_injective one_lt_natCard_quotient_jacobson hcard_eq

private lemma spanFinrank_top_eq_of_bijective {R S M N : Type*} [Ring R] [Ring S]
    {σ : R →+* S} [RingHomSurjective σ] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    (⊤ : Submodule R M).spanFinrank = (⊤ : Submodule S N).spanFinrank := by
  rw [← Submodule.spanFinrank_map_eq_of_injective f hf.1 (p := ⊤), Submodule.map_top,
    LinearMap.range_eq_top.mpr hf.2]

private noncomputable def piComplBotEquivFun (S M : Type*) [Ring S] [AddCommGroup M]
    [Module S M] (E : Type*) (J : Finset E) :
    ↥(Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule S M))) ≃ₗ[S] (J → M) where
  toFun α j := α.val j.val; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun β := by
    classical
    exact ⟨fun e ↦ if he : e ∈ J then β ⟨e, he⟩ else 0,
      Submodule.mem_pi.mpr fun e he ↦ by simp [show e ∉ J from he]⟩
  left_inv := fun ⟨α, hα⟩ ↦ Subtype.ext (funext fun e ↦ by
    classical
    by_cases he : e ∈ J <;> simp [he, fun h ↦ (Submodule.mem_bot S).mp (hα e h)])
  right_inv _ := funext fun ⟨_, hj⟩ ↦ by classical simp [hj]

/-- Coordinate-support `spanFinrank` formula for left submodules:
`(Submodule.pi (J : Set E)ᶜ (fun _ ↦ ⊥)).spanFinrank = J.card`. -/
theorem spanFinrank_pi_finset_compl_bot {R : Type u} [Ring R] [StrongRankCondition R]
    {E : Type w} [Finite E] (J : Finset E) :
    (Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule R R))).spanFinrank = J.card := by
  classical
  let _ := Fintype.ofFinite E; let e := piComplBotEquivFun R R E J
  rw [← spanFinrank_top, spanFinrank_top_eq_of_bijective e.toLinearMap e.bijective,
    ← Module.finrank_eq_spanFinrank_of_free, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Coordinate-support `spanFinrank` formula for right submodules over `Rᵐᵒᵖ`:
`(Submodule.pi (J : Set E)ᶜ (fun _ ↦ ⊥)).spanFinrank = J.card`. -/
theorem spanFinrank_op_pi_finset_compl_bot {R : Type u} [Ring R] [StrongRankCondition Rᵐᵒᵖ]
    {E : Type w} [Finite E] (J : Finset E) :
    (Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule Rᵐᵒᵖ R))).spanFinrank = J.card := by
  classical
  let _ := Fintype.ofFinite E
  let e := (piComplBotEquivFun Rᵐᵒᵖ R E J).trans
    (LinearEquiv.piCongrRight fun _ ↦ MulOpposite.opLinearEquiv Rᵐᵒᵖ)
  rw [← spanFinrank_top, spanFinrank_top_eq_of_bijective e.toLinearMap e.bijective,
    ← Module.finrank_eq_spanFinrank_of_free, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Realizing every generator rank `a ≤ C.spanFinrank` by a submodule `D ≤ C` over a finite
chain ring. -/
theorem exists_spanFinrank_eq_of_le_of_finiteChainRing
    {C : Submodule A X} {a : ℕ} (ha : a ≤ C.spanFinrank) :
    ∃ D : Submodule A X, D ≤ C ∧ D.spanFinrank = a := by
  classical
  by_cases hC : C.FG
  · have _ : Module.Finite A C := Module.Finite.iff_fg.mpr hC
    obtain ⟨s, hscard, hsspan⟩ := hC.exists_span_finset_card_eq_spanFinrank
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (hscard ▸ ha)
    let D : Submodule A X := Submodule.span A (t : Set X)
    have hDC : D ≤ C := Submodule.span_le.mpr fun x hx ↦ hsspan ▸ Submodule.subset_span (hts hx)
    have _ : Module.Finite A D := Module.Finite.iff_fg.mpr (Submodule.fg_span t.finite_toSet)
    have hDle : D.spanFinrank ≤ a := htcard ▸ (Submodule.spanFinrank_span_le_ncard_of_finite
      t.finite_toSet).trans_eq (Set.ncard_coe_finset t)
    have hbound := spanFinrank_le_add_quotient_of_finiteChainRing D C
    let t' : Finset C := (s \ t).attach.image fun x ↦
      ⟨x.val, hsspan ▸ Submodule.subset_span (Finset.sdiff_subset x.property)⟩
    let T : Submodule A C := Submodule.span A (t' : Set C)
    have hT_map : T.map C.subtype = Submodule.span A ((s \ t : Finset X) : Set X) := by
      rw [Submodule.map_span, ← Finset.coe_image]; congr 1; ext y
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and,
        Submodule.coe_subtype, t']
      exact ⟨fun ⟨_, ⟨⟨_, hz⟩, rfl⟩, rfl⟩ ↦ hz,
        fun hy ↦ ⟨⟨y, hsspan ▸ Submodule.subset_span (Finset.sdiff_subset hy)⟩,
          ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
    have hsup_map : ((D.comap C.subtype) ⊔ T).map C.subtype = C := by
      rw [Submodule.map_sup, Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype]),
        hT_map, ← Submodule.span_union, ← Finset.coe_union,
        Finset.union_sdiff_of_subset hts, hsspan]
    have hQspan : T.map (D.comap C.subtype).mkQ = ⊤ := by
      rw [Submodule.map_mkQ_eq_top]
      exact Submodule.map_injective_of_injective C.injective_subtype (by simpa using hsup_map)
    have hQle : (⊤ : Submodule A (C ⧸ D.comap C.subtype)).spanFinrank ≤ C.spanFinrank - a := by
      calc (⊤ : Submodule A (C ⧸ D.comap C.subtype)).spanFinrank
          = (T.map (D.comap C.subtype).mkQ).spanFinrank := by rw [hQspan]
        _ ≤ T.spanFinrank :=
          Submodule.spanFinrank_map_le_of_fg _ (Submodule.fg_span t'.finite_toSet)
        _ ≤ t'.card := (Submodule.spanFinrank_span_le_ncard_of_finite
            t'.finite_toSet).trans_eq (Set.ncard_coe_finset t')
        _ ≤ (s \ t).card := Finset.card_image_le.trans_eq Finset.card_attach
        _ = C.spanFinrank - a := by rw [Finset.card_sdiff_of_subset hts, hscard, htcard]
    exact ⟨D, hDC, by omega⟩
  · rw [Submodule.spanFinrank_of_not_fg hC] at ha
    obtain rfl : a = 0 := Nat.le_zero.mp ha; exact ⟨⊥, bot_le, by simp⟩

end FiniteChainRank

end Submodule

/-! ### Free projective modules, injective envelopes, and Horimoto--Shiromoto duality -/

namespace Module

section LocalProjectiveFree

variable {A : Type u} [Ring A] [IsLocalRing A]
variable {P : Type v} [AddCommGroup P] [Module A P]

/-- Every finitely generated projective module over a local ring `A` is isomorphic to a finite
free module `Fin r → A`. -/
theorem nonempty_linearEquiv_fin_of_projective_of_isLocalRing
    [Module.Finite A P] [Module.Projective A P] :
    ∃ r : ℕ, Nonempty (P ≃ₗ[A] (Fin r → A)) := by
  let J := Ring.jacobson A; let K := A ⧸ J; let Q := P ⧸ J • (⊤ : Submodule A P)
  have _ : Module.Finite K Q := Submodule.finite_quotient_jacobson_of_finite
  let r := Module.finrank K Q; let b := Module.finBasis K Q
  let eQ : Q ≃ₗ[A] (Fin r → K) :=
    { toFun := b.equivFun, invFun := b.equivFun.symm, left_inv := b.equivFun.left_inv,
      right_inv := b.equivFun.right_inv, map_add' := b.equivFun.map_add,
      map_smul' := fun a q ↦ by
        change b.equivFun (Ideal.Quotient.mk J a • q) = a • b.equivFun q
        rw [b.equivFun.map_smul]; ext i
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (b.equivFun q i)
        change Ideal.Quotient.mk J a * b.equivFun q i = a • b.equivFun q i; rw [← hx]; rfl }
  let πr : (Fin r → A) →ₗ[A] (Fin r → K) :=
    { toFun := fun x i ↦ J.mkQ (x i), map_add' := fun _ _ ↦ funext fun i ↦ map_add _ _ _,
      map_smul' := fun a x ↦ funext fun i ↦ J.mkQ.map_smul a (x i) }
  have hsurj : Function.Surjective πr := fun y ↦
    ⟨fun i ↦ (J.mkQ_surjective (y i)).choose, funext fun i ↦ (J.mkQ_surjective (y i)).choose_spec⟩
  have hker : LinearMap.ker πr = J • (⊤ : Submodule A (Fin r → A)) := by
    ext x; rw [LinearMap.mem_ker, Module.Basis.mem_smul_top_iff (Pi.basisFun A (Fin r))]
    simp only [funext_iff, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Pi.basisFun_repr, πr]
  let eFr : ((Fin r → A) ⧸ J • (⊤ : Submodule A (Fin r → A))) ≃ₗ[A] (Fin r → K) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (πr.quotKerEquivOfSurjective hsurj)
  exact ⟨r, ⟨(J.nonempty_linearEquiv_of_quotient_smul_top P (Fin r → A) le_rfl
    ⟨eQ.trans eFr.symm⟩).some⟩⟩

namespace Free

/-- Every finitely generated projective module over a local ring is free. -/
theorem of_projective_of_isLocalRing [Module.Finite A P] [Module.Projective A P] :
    Module.Free A P :=
  let ⟨_, ⟨e⟩⟩ := nonempty_linearEquiv_fin_of_projective_of_isLocalRing (A := A) (P := P)
  Module.Free.of_equiv e.symm

end Free

end LocalProjectiveFree

end Module

namespace Submodule

section FreeInjectiveEnvelope

open PaperLib.Submodule (leftOrthogonal rightOrthogonal mem_leftOrthogonal)
open PaperLib.LinearMap (piDotPairing mulPairing piDotPairing_apply mulPairing_apply
  mulPairing_isNondegenerate)
open PaperLib.LinearEquiv (homRightCongr)
open PaperLib.Module (omegaLength_add_omegaLength_leftOrthogonal omegaLength_eq_finrank)
open PaperLib.Ring.IsSimpleDualBimodule (isSimpleModule_hom_left_any)

private noncomputable def opFunDualEquiv (A : Type u) [Ring A] (s : ℕ) :
    ((Fin s → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] (Fin s → A) where
  toFun θ i := θ (Pi.single i 1); map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v :=
    { toFun := fun u ↦ ∑ i, v i * (u i).unop,
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib],
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, RingHom.id_apply,
          MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc] }
  left_inv θ := LinearMap.ext fun u ↦ by
    have hu : u = ∑ i : Fin s, u i • Pi.single i (1 : Aᵐᵒᵖ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu]
    simp [map_sum, map_smul, MulOpposite.smul_eq_mul_unop]
  right_inv v := funext fun i ↦ by
    change (∑ x : Fin s,
      v x * MulOpposite.unop ((Pi.single i (1 : Aᵐᵒᵖ) : Fin s → Aᵐᵒᵖ) x)) = v i
    rw [Finset.sum_eq_single i] <;> simp +contextual

private lemma piDotPairing_eval_op_linear {A : Type u} [Ring A] {E : Type w} [Fintype E]
    [DecidableEq E] (ψ : (E → A) →ₗ[Aᵐᵒᵖ] A) (y : E → A) :
    piDotPairing (E := E) (mulPairing A)
      (fun e ↦ ψ (Pi.single e 1)) y = ψ y := by
  have hy : y = ∑ e : E, MulOpposite.op (y e) • Pi.single e (1 : A) := by
    ext i; simp [Finset.sum_apply, MulOpposite.smul_eq_mul_unop, Pi.single_apply]
  rw [piDotPairing_apply]; conv_rhs => rw [hy]
  simp only [map_sum, map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mulPairing_apply]

private noncomputable def splitEquivOfRetraction {A : Type u} [Ring A] {E : Type w}
    {M : Submodule Aᵐᵒᵖ (E → A)} (ρ : (E → A) →ₗ[Aᵐᵒᵖ] M) (hρ : ∀ x : M, ρ (M.subtype x) = x) :
    (E → A) ≃ₗ[Aᵐᵒᵖ] M × LinearMap.ker ρ where
  toFun x := (ρ x, ⟨x - M.subtype (ρ x), by rw [LinearMap.mem_ker, map_sub, hρ, sub_self]⟩)
  invFun p := p.1.val + p.2.val; left_inv x := add_sub_cancel _ _
  right_inv := fun ⟨m, m'⟩ ↦ by
    have hm : ρ m.val = m := hρ m; have hm' : ρ m'.val = 0 := LinearMap.mem_ker.mp m'.property
    exact Prod.ext (Subtype.ext (by simp [map_add, hm, hm']))
      (Subtype.ext (by simp [map_add, hm, hm']))
  map_add' _ _ := Prod.ext (Subtype.ext (by simp [map_add]))
    (Subtype.ext (by simp [map_add]; abel))
  map_smul' _ _ := Prod.ext (Subtype.ext (by simp [map_smul]))
    (Subtype.ext (by simp [map_smul, smul_sub]))

private noncomputable def leftOrthogonalSplitEquiv {A : Type u} [Ring A] {E : Type w} [Fintype E]
    [DecidableEq E] {M : Submodule Aᵐᵒᵖ (E → A)} (ρ : (E → A) →ₗ[Aᵐᵒᵖ] M)
    (hρ : ∀ x : M, ρ (M.subtype x) = x) :
    ↥(leftOrthogonal (piDotPairing (E := E) (mulPairing A)) M) ≃ₗ[A]
      (LinearMap.ker ρ →ₗ[Aᵐᵒᵖ] A) :=
  let ϖ := piDotPairing (E := E) (mulPairing A)
  let eProd := splitEquivOfRetraction ρ hρ
  { toFun := fun α ↦
      { toFun := fun m' ↦ ϖ α.val m'.val, map_add' := fun _ _ ↦ map_add _ _ _,
        map_smul' := fun _ _ ↦ map_smul _ _ _ }
    invFun := fun g ↦
      let ψ : (E → A) →ₗ[Aᵐᵒᵖ] A :=
        g ∘ₗ (LinearMap.snd Aᵐᵒᵖ M (LinearMap.ker ρ) ∘ₗ eProd.toLinearMap)
      ⟨fun e ↦ ψ (Pi.single e 1), fun y hy ↦ by
        have hy0 : (eProd y).2 = 0 := Subtype.ext (by
          change y - M.subtype (ρ y) = 0; rw [sub_eq_zero]
          exact (congrArg Subtype.val (hρ ⟨y, hy⟩)).symm)
        have hψ : ψ y = 0 := by change g (eProd y).2 = 0; rw [hy0, map_zero]
        rw [piDotPairing_eval_op_linear ψ y, hψ]⟩
    left_inv := fun α ↦ Subtype.ext (funext fun e ↦ by
      have he_sum : ϖ α.val (Pi.single e 1) = α.val e := by
        rw [piDotPairing_apply, Finset.sum_eq_single e]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro he'; exact absurd (Finset.mem_univ e) he'
      have hsub : ϖ α.val (M.subtype (ρ (Pi.single e 1))) = 0 :=
          α.property _ (ρ (Pi.single e 1)).property
      change ϖ α.val (Pi.single e 1 - M.subtype (ρ (Pi.single e 1))) = α.val e
      rw [map_sub, hsub, sub_zero, he_sum])
    right_inv := fun g ↦ LinearMap.ext fun m' ↦ by
      let ψ : (E → A) →ₗ[Aᵐᵒᵖ] A :=
        g ∘ₗ (LinearMap.snd Aᵐᵒᵖ M (LinearMap.ker ρ) ∘ₗ eProd.toLinearMap)
      change ϖ (fun e ↦ ψ (Pi.single e 1)) m'.val = g m'
      rw [piDotPairing_eval_op_linear ψ m'.val]
      have h2 : (eProd m'.val).2 = m' := Subtype.ext (by
        change m'.val - M.subtype (ρ m'.val) = m'.val; simp [LinearMap.mem_ker.mp m'.property])
      change g (eProd m'.val).2 = g m'; rw [h2]
    map_add' := fun α₁ α₂ ↦ LinearMap.ext fun m' ↦ by
      change ϖ (α₁.val + α₂.val) m'.val = ϖ α₁.val m'.val + ϖ α₂.val m'.val; rw [map_add]; rfl
    map_smul' := fun c α ↦ LinearMap.ext fun m' ↦ by
      change ϖ (c • α.val) m'.val = c • ϖ α.val m'.val; rw [map_smul]; rfl }

private def restrictToFinset (A : Type u) [Ring A] {E : Type w} (J : Finset E) :
    (E → A) →ₗ[Aᵐᵒᵖ] (J → A) where
  toFun y j := y j.val; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def quotientJacobsonPi (A : Type u) [Ring A] (J : Type*) :
    (J → A) →+ (J → A ⧸ Ring.jacobson A) where
  toFun u j := Ideal.Quotient.mk (Ring.jacobson A) (u j)
  map_zero' := funext fun _ ↦ map_zero _; map_add' _ _ := funext fun _ ↦ map_add _ _ _

private def quotientJacobsonImage {A : Type u} [Ring A] {E : Type w}
    (M : Submodule Aᵐᵒᵖ (E → A)) (J : Finset E) :
    Submodule (A ⧸ Ring.jacobson A)ᵐᵒᵖ (J → A ⧸ Ring.jacobson A) where
  carrier := {u | ∃ r ∈ LinearMap.range ((restrictToFinset A J) ∘ₗ M.subtype),
    quotientJacobsonPi A J r = u}
  zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := fun ⟨_, hr₁, h₁⟩ ⟨_, hr₂, h₂⟩ ↦
    ⟨_, Submodule.add_mem _ hr₁ hr₂, by rw [map_add, h₁, h₂]⟩
  smul_mem' := by
    rintro c _ ⟨r, hr, rfl⟩; obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective c.unop
    refine ⟨MulOpposite.op a • r, Submodule.smul_mem _ _ hr, funext fun j ↦ ?_⟩
    change Ideal.Quotient.mk _ (r j * a) = Ideal.Quotient.mk _ (r j) * c.unop; rw [map_mul, ha]

private lemma sum_eq_sum_subtype_of_compl_zero {A : Type u} [Ring A] {E : Type w} [Fintype E]
    (J : Finset E) (x y : E → A) (hx0 : ∀ i : E, i ∉ J → x i = 0) :
    (∑ e : E, x e * y e) = ∑ j : J, x j.val * y j.val := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : E ↦ i ∈ J)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : E ↦ ¬ i ∈ J), x i * y i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hx0 i (Finset.mem_filter.mp hi).2, zero_mul]
  rw [hzero, add_zero]
  exact (Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

section FiniteChainDualityCore

variable {A : Type u} [Ring A] [Ring.IsFiniteChainRing A] {E : Type w}

private lemma card_socle_leftOrthogonal_eq (M : Submodule Aᵐᵒᵖ (E → A)) (J : Finset E)
    {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) :
    Nat.card (TauCeti.socle A
      ↥(leftOrthogonal (piDotPairing (E := J) (mulPairing A))
        (LinearMap.range ((restrictToFinset A J) ∘ₗ M.subtype)))) =
      Nat.card ↥(leftOrthogonal
        (piDotPairing (E := J) (mulPairing (A ⧸ Ring.jacobson A)))
        (quotientJacobsonImage M J)) := by
  classical
  let k := A ⧸ Ring.jacobson A; let qJ := quotientJacobsonPi A J
  let ϖJ := piDotPairing (E := J) (mulPairing A)
  let ϖk := piDotPairing (E := J) (mulPairing k)
  let R := LinearMap.range ((restrictToFinset A J) ∘ₗ M.subtype)
  let qR := quotientJacobsonImage M J
  let e := Ring.IsFiniteChainRing.nilpotencyIndex A
  have he1 : 1 ≤ e := Ring.IsFiniteChainRing.one_le_nilpotencyIndex A
  have _ : Finite (J → A) := finite_fun_of_finite J A
  let h : (J → A) →+ (J → A) :=
    ⟨⟨fun c j ↦ π ^ (e - 1) * c j, funext fun _ ↦ mul_zero _⟩,
      fun _ _ ↦ funext fun _ ↦ mul_add _ _ _⟩
  have hker_h : h.ker = qJ.ker := by
    ext c; simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply]
    refine forall_congr' fun j ↦ ?_
    change π ^ (e - 1) * c j = 0 ↔ Ideal.Quotient.mk (Ring.jacobson A) (c j) = 0
    rw [Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ (Nat.sub_le e 1),
      Nat.sub_sub_self he1, Submodule.pow_one]
    exact (Ideal.Quotient.eq_zero_iff_mem).symm
  have hrange_h : h.range = (TauCeti.socle A (J → A)).toAddSubgroup := by
    ext u; rw [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
      mem_socle_iff_generator_smul_eq_zero hπ]
    simp only [funext_iff, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, h]; constructor
    · rintro ⟨c, hc⟩ j
      have hmem : u j ∈ (Ring.jacobson A) ^ (e - 1) := by
        rw [← SetLike.mem_coe, Ring.IsFiniteChainRing.coe_jacobson_pow_eq_span_op_singleton hπ
          (e - 1), SetLike.mem_coe, Submodule.mem_span_singleton]
        exact ⟨MulOpposite.op (c j), by simpa [MulOpposite.smul_eq_mul_unop] using hc j⟩
      rw [← pow_one π]; exact (Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ he1 (u j)).mpr hmem
    · intro hu
      have hc : ∀ j : J, ∃ cj : A, π ^ (e - 1) * cj = u j := fun j ↦ by
        have hm := (Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ he1 (u j)).mp
          (by simpa using hu j)
        rw [← SetLike.mem_coe, Ring.IsFiniteChainRing.coe_jacobson_pow_eq_span_op_singleton hπ
          (e - 1), SetLike.mem_coe, Submodule.mem_span_singleton] at hm
        obtain ⟨r, hr⟩ := hm; exact ⟨r.unop, by simpa [MulOpposite.smul_eq_mul_unop] using hr⟩
      choose c hc using hc; exact ⟨c, hc⟩
  have hleft_iff : ∀ c : J → A, h c ∈ leftOrthogonal ϖJ R ↔ qJ c ∈ leftOrthogonal ϖk qR := by
    intro c; simp only [mem_leftOrthogonal]; constructor
    · intro hc v ⟨r, hr, hv⟩; subst hv
      have hprod : π ^ (e - 1) * (∑ j : J, c j * r j) = 0 := by
        rw [Finset.mul_sum]
        simpa [ϖJ, h, piDotPairing_apply, mulPairing_apply, mul_assoc]
          using hc r hr
      have hJ := (Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ (Nat.sub_le e 1) _).mp hprod
      rw [Nat.sub_sub_self he1, Submodule.pow_one] at hJ
      simpa [ϖk, qJ, quotientJacobsonPi, piDotPairing_apply, mulPairing_apply,
        map_sum, map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hJ
    · intro hc r hr; have hmk := hc (qJ r) ⟨r, hr, rfl⟩
      simp only [ϖk, qJ, quotientJacobsonPi, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        piDotPairing_apply, mulPairing_apply, ← map_mul, ← map_sum] at hmk
      have hJ : (∑ j : J, c j * r j) ∈ (Ring.jacobson A) ^ (e - (e - 1)) := by
        rw [Nat.sub_sub_self he1, Submodule.pow_one]; exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
      have hprod := (Ring.IsFiniteChainRing.pow_mul_eq_zero_iff hπ (Nat.sub_le e 1) _).mpr hJ
      rw [Finset.mul_sum] at hprod
      simpa [ϖJ, h, piDotPairing_apply, mulPairing_apply, mul_assoc]
        using hprod
  let L : AddSubgroup (J → A) := (leftOrthogonal ϖk qR).toAddSubgroup.comap qJ
  let hL : L →+ ↥(leftOrthogonal ϖJ R ⊓ TauCeti.socle A (J → A)).toAddSubgroup :=
    { toFun := fun c ↦ ⟨h c.val, (hleft_iff c.val).mpr c.property,
        show h c.val ∈ (TauCeti.socle A (J → A)).toAddSubgroup from hrange_h ▸ ⟨c.val, rfl⟩⟩,
      map_zero' := Subtype.ext (map_zero h), map_add' := fun _ _ ↦ Subtype.ext (map_add h _ _) }
  let qL : L →+ ↥(leftOrthogonal ϖk qR).toAddSubgroup :=
    { toFun := fun c ↦ ⟨qJ c.val, c.property⟩, map_zero' := Subtype.ext (map_zero qJ),
      map_add' := fun _ _ ↦ Subtype.ext (map_add qJ _ _) }
  have hhL : Function.Surjective hL := fun ⟨u, huO, huS⟩ ↦ by
    obtain ⟨c, rfl⟩ := (hrange_h ▸ huS : u ∈ h.range); exact ⟨⟨c, (hleft_iff c).mp huO⟩, rfl⟩
  have hqL : Function.Surjective qL := fun ⟨v, hv⟩ ↦ by
    choose c hc using fun j : J ↦ Ideal.Quotient.mk_surjective (v j)
    have hq : qJ c = v := funext hc
    exact ⟨⟨c, show qJ c ∈ leftOrthogonal ϖk qR from hq ▸ hv⟩, Subtype.ext hq⟩
  have hker_L : hL.ker = qL.ker := by
    ext x; simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
    exact SetLike.ext_iff.mp hker_h x.val
  have hcard_r := Ring.natCard_range_eq_of_ker_eq hL qL hker_L
  rw [AddMonoidHom.range_eq_top.mpr hhL, AddMonoidHom.range_eq_top.mpr hqL,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_congr AddSubgroup.topEquiv.toEquiv]
    at hcard_r
  exact (natCard_socle_submodule (leftOrthogonal ϖJ R)).trans hcard_r

variable [Fintype E]

/-- **Existence of free injective envelopes (right-module form)**: every right submodule
`C : Submodule Aᵐᵒᵖ (E → A)` embeds into a free submodule `M : Submodule Aᵐᵒᵖ (E → A)` with the
same `spanFinrank`, preserving intersection ranks `(C ⊓ K).spanFinrank = (M ⊓ K).spanFinrank`,
and whose left orthogonal `leftOrthogonal (piDotPairing (mulPairing A)) M` is free of rank
`Fintype.card E - C.spanFinrank`. -/
theorem exists_free_injectiveEnvelope_of_finiteChainRing (C : Submodule Aᵐᵒᵖ (E → A)) :
    ∃ M : Submodule Aᵐᵒᵖ (E → A),
      C ≤ M ∧ Module.Free Aᵐᵒᵖ M ∧ M.spanFinrank = C.spanFinrank ∧
      (∀ K : Submodule Aᵐᵒᵖ (E → A), (C ⊓ K).spanFinrank = (M ⊓ K).spanFinrank) ∧
      Module.Free A
        (leftOrthogonal (piDotPairing (mulPairing A)) M) ∧
      (leftOrthogonal (piDotPairing (mulPairing A)) M).spanFinrank +
        C.spanFinrank = Fintype.card E := by
  classical
  have _ : Module.Injective Aᵐᵒᵖ (E → A) := Module.Injective.pi Aᵐᵒᵖ (fun _ : E ↦ A)
  obtain ⟨M, hCM_range, hEnv⟩ :=
    LinearMap.exists_isInjectiveEnvelope_submodule C.subtype C.injective_subtype
  have hCM : C ≤ M := by simpa using hCM_range
  have _ : Module.Injective Aᵐᵒᵖ M := hEnv.moduleInjective
  obtain ⟨ρ, hρ⟩ := hEnv.moduleInjective.out M.subtype M.injective_subtype LinearMap.id
  have hρ' : ∀ x : M, ρ (M.subtype x) = x := hρ
  let M' : Submodule Aᵐᵒᵖ (E → A) := LinearMap.ker ρ
  let eProd : (E → A) ≃ₗ[Aᵐᵒᵖ] M × M' := splitEquivOfRetraction ρ hρ'
  have _ : Finite (E → A) := finite_fun_of_finite E A
  have _ : Module.Finite Aᵐᵒᵖ (E → A) := Module.Finite.of_finite
  have _ : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_finite
  have _ : Module.Finite Aᵐᵒᵖ M' := Module.Finite.of_finite
  let eE : (E → A) ≃ₗ[Aᵐᵒᵖ] (E → Aᵐᵒᵖ) :=
    LinearEquiv.piCongrRight fun _ ↦ MulOpposite.opLinearEquiv Aᵐᵒᵖ
  have _ : Module.Free Aᵐᵒᵖ (E → A) := Module.Free.of_equiv eE.symm
  have _ : Module.Projective Aᵐᵒᵖ M := Module.Projective.of_split M.subtype ρ (LinearMap.ext hρ')
  have _ : Module.Projective Aᵐᵒᵖ M' :=
    Module.Projective.of_split M'.subtype (LinearMap.snd Aᵐᵒᵖ M M' ∘ₗ eProd.toLinearMap)
      (LinearMap.ext fun m' ↦ Subtype.ext (by
        change m'.val - M.subtype (ρ m'.val) = m'.val; simp [LinearMap.mem_ker.mp m'.property]))
  obtain ⟨r, ⟨eM⟩⟩ :=
    Module.nonempty_linearEquiv_fin_of_projective_of_isLocalRing (A := Aᵐᵒᵖ) (P := M)
  obtain ⟨s, ⟨eM'⟩⟩ :=
    Module.nonempty_linearEquiv_fin_of_projective_of_isLocalRing (A := Aᵐᵒᵖ) (P := M')
  have _ : Module.Free Aᵐᵒᵖ M := Module.Free.of_equiv eM.symm
  have _ : Module.Free Aᵐᵒᵖ M' := Module.Free.of_equiv eM'.symm
  have hsum_rs : r + s = Fintype.card E := by
    rw [← Module.finrank_fin_fun (R := Aᵐᵒᵖ) (n := r), ← eM.finrank_eq,
      ← Module.finrank_fin_fun (R := Aᵐᵒᵖ) (n := s), ← eM'.finrank_eq,
      ← Module.finrank_prod, ← eProd.finrank_eq, eE.finrank_eq,
      Module.finrank_fintype_fun_eq_card]
  have hM_rank : M.spanFinrank = r := by
    rw [← spanFinrank_top, ← Module.finrank_eq_spanFinrank_of_free, eM.finrank_eq,
      Module.finrank_fin_fun]
  have hsoc_le : M ⊓ TauCeti.socle Aᵐᵒᵖ (E → A) ≤ C := by
    have hess := hEnv.isEssential_range
    have hrange : LinearMap.range (C.subtype.codRestrict M fun x ↦ hCM x.property) =
        C.comap M.subtype := by
      ext m; simp only [LinearMap.mem_range, Submodule.mem_comap]
      exact ⟨fun ⟨⟨a, _⟩, h⟩ ↦ h ▸ ‹_›, fun hm ↦ ⟨⟨m.val, hm⟩, rfl⟩⟩
    rw [hrange] at hess
    have hmap := Submodule.map_mono (f := M.subtype) (TauCeti.IsEssential.socle_le hess)
    rwa [TauCeti.map_subtype_socle,
      Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])] at hmap
  have hCK : ∀ K : Submodule Aᵐᵒᵖ (E → A), (C ⊓ K).spanFinrank = (M ⊓ K).spanFinrank := fun K ↦ by
    have hinf_sub : (C ⊓ K) ⊓ TauCeti.socle Aᵐᵒᵖ (E → A) =
        (M ⊓ K) ⊓ TauCeti.socle Aᵐᵒᵖ (E → A) :=
      le_antisymm (inf_le_inf_right _ (inf_le_inf_right K hCM))
        fun x ⟨⟨hm, hk⟩, hs⟩ ↦ ⟨⟨hsoc_le ⟨hm, hs⟩, hk⟩, hs⟩
    have _ : Module.Finite Aᵐᵒᵖ ↥(C ⊓ K) := Module.Finite.of_finite
    have _ : Module.Finite Aᵐᵒᵖ ↥(M ⊓ K) := Module.Finite.of_finite
    have hcard_eq : Nat.card (TauCeti.socle Aᵐᵒᵖ ↥(C ⊓ K)) =
        Nat.card (TauCeti.socle Aᵐᵒᵖ ↥(M ⊓ K)) := by
      rw [natCard_socle_submodule, natCard_socle_submodule, hinf_sub]
    rw [natCard_socle_eq_pow_spanFinrank, natCard_socle_eq_pow_spanFinrank,
      spanFinrank_top, spanFinrank_top] at hcard_eq
    exact Nat.pow_right_injective one_lt_natCard_quotient_jacobson hcard_eq
  have hMC : M.spanFinrank = C.spanFinrank := by simpa using (hCK ⊤).symm
  let ϖ := piDotPairing (E := E) (mulPairing A)
  let eOrthoFin : ↥(leftOrthogonal ϖ M) ≃ₗ[A] (Fin s → A) :=
    (leftOrthogonalSplitEquiv ρ hρ').trans
      ((homRightCongr (R := A) (U := A) eM').trans (opFunDualEquiv A s))
  have _ : Module.Free A (leftOrthogonal ϖ M) := Module.Free.of_equiv eOrthoFin.symm
  have hOrtho_rank : (leftOrthogonal ϖ M).spanFinrank = s := by
    rw [← spanFinrank_top, spanFinrank_top_eq_of_bijective eOrthoFin.toLinearMap
      eOrthoFin.bijective, ← Module.finrank_eq_spanFinrank_of_free, Module.finrank_fin_fun]
  exact ⟨M, hCM, ‹_›, hMC, hCK, ‹_›, by dsimp only [ϖ] at hOrtho_rank; omega⟩

/-- **Existence of free injective envelopes (left-module form)**: every left submodule
`C : Submodule A (E → A)` embeds into a free submodule `M : Submodule A (E → A)` with the same
`spanFinrank`, preserving intersection ranks `(C ⊓ K).spanFinrank = (M ⊓ K).spanFinrank`, and
whose right orthogonal `rightOrthogonal (piDotPairing (mulPairing A)) M` is free of rank
`Fintype.card E - C.spanFinrank`. -/
theorem exists_free_injectiveEnvelope_left_of_finiteChainRing (C : Submodule A (E → A)) :
    ∃ M : Submodule A (E → A),
      C ≤ M ∧ Module.Free A M ∧ M.spanFinrank = C.spanFinrank ∧
      (∀ K : Submodule A (E → A), (C ⊓ K).spanFinrank = (M ⊓ K).spanFinrank) ∧
      Module.Free Aᵐᵒᵖ
        (rightOrthogonal (piDotPairing (mulPairing A)) M) ∧
      (rightOrthogonal (piDotPairing (mulPairing A)) M).spanFinrank +
        C.spanFinrank = Fintype.card E := by
  let eRing := RingEquiv.opOp A
  let σ : A →+* Aᵐᵒᵖᵐᵒᵖ := eRing; let σ' : Aᵐᵒᵖᵐᵒᵖ →+* A := eRing.symm
  let _ : RingHomInvPair σ σ' := ⟨RingHom.ext eRing.left_inv, RingHom.ext eRing.right_inv⟩
  let _ : RingHomInvPair σ' σ := ⟨RingHom.ext eRing.right_inv, RingHom.ext eRing.left_inv⟩
  have _ : RingHomSurjective σ := ⟨eRing.surjective⟩
  have _ : RingHomSurjective σ' := ⟨eRing.symm.surjective⟩
  let ePi : (E → A) ≃ₛₗ[σ] (E → Aᵐᵒᵖ) :=
    { toFun := fun α e ↦ MulOpposite.op (α e), invFun := fun β e ↦ (β e).unop,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨M', hCM', _, hRankM', hInf', _, hSum'⟩ :=
    exists_free_injectiveEnvelope_of_finiteChainRing (A := Aᵐᵒᵖ) (C.map ePi.toLinearMap)
  let M : Submodule A (E → A) := M'.comap ePi.toLinearMap
  have hM_map : M.map ePi.toLinearMap = M' := by
    ext y; exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨ePi.symm y, hy, ePi.right_inv y⟩⟩
  have _ : Module.Free A M :=
    Module.Free.of_equiv ((ePi.submoduleMap M).trans (LinearEquiv.ofEq _ _ hM_map)).symm
  let eOpPi : (E → A) ≃ₗ[Aᵐᵒᵖ] (E → Aᵐᵒᵖ) :=
    LinearEquiv.piCongrRight fun _ ↦ MulOpposite.opLinearEquiv Aᵐᵒᵖ
  have hePi_a : ∀ x e, (ePi x) e = MulOpposite.op (x e) := fun _ _ ↦ rfl
  have hePi_s : ∀ y e, (ePi.symm y) e = (y e).unop := fun _ _ ↦ rfl
  have heOp_a : ∀ α e, (eOpPi α) e = MulOpposite.op (α e) := fun _ _ ↦ rfl
  have heOp_s : ∀ β e, (eOpPi.symm β) e = (β e).unop := fun _ _ ↦ rfl
  let O := rightOrthogonal (piDotPairing (mulPairing A)) M
  let O' := leftOrthogonal (piDotPairing (mulPairing Aᵐᵒᵖ)) M'
  have hO_map : O.map eOpPi.toLinearMap = O' := by
    ext β; rw [Submodule.mem_map]; constructor
    · rintro ⟨α, hα, rfl⟩ y hy
      have hsum := congrArg MulOpposite.op (hα (ePi.symm y) (by simpa [M] using hy))
      simp only [piDotPairing_apply, mulPairing_apply, hePi_s] at hsum
      simpa [piDotPairing_apply, mulPairing_apply, heOp_a] using hsum
    · intro hβ; refine ⟨eOpPi.symm β, fun x hx ↦ ?_, eOpPi.right_inv β⟩
      have hsum := congrArg MulOpposite.unop (hβ (ePi x) hx)
      simp only [piDotPairing_apply, mulPairing_apply, hePi_a] at hsum
      simpa [piDotPairing_apply, mulPairing_apply, heOp_s] using hsum
  have _ : Module.Free Aᵐᵒᵖ O :=
    Module.Free.of_equiv ((eOpPi.submoduleMap O).trans (LinearEquiv.ofEq _ _ hO_map)).symm
  refine ⟨M, fun _ hx ↦ hCM' (Submodule.mem_map_of_mem hx), ‹_›, ?_, fun K ↦ ?_, ‹_›, ?_⟩
  · rw [← Submodule.spanFinrank_map_eq_of_injective ePi.toLinearMap ePi.injective (p := M),
      hM_map, hRankM', Submodule.spanFinrank_map_eq_of_injective ePi.toLinearMap ePi.injective]
  · rw [← Submodule.spanFinrank_map_eq_of_injective ePi.toLinearMap ePi.injective (p := C ⊓ K),
      ← Submodule.spanFinrank_map_eq_of_injective ePi.toLinearMap ePi.injective (p := M ⊓ K),
      Submodule.map_inf ePi.toLinearMap ePi.injective,
      Submodule.map_inf ePi.toLinearMap ePi.injective, hM_map, hInf' (K.map ePi.toLinearMap)]
  · rw [← Submodule.spanFinrank_map_eq_of_injective eOpPi.toLinearMap eOpPi.injective (p := O),
      hO_map, ← Submodule.spanFinrank_map_eq_of_injective ePi.toLinearMap ePi.injective (p := C)]
    exact hSum'

private lemma socle_free_eq_smul_pow {M : Type*} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [Module.Free Aᵐᵒᵖ M] {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) :
    ∀ m : M, m ∈ TauCeti.socle Aᵐᵒᵖ M ↔
      ∃ m' : M, MulOpposite.op (π ^ (Ring.IsFiniteChainRing.nilpotencyIndex A - 1)) • m' = m := by
  classical
  let e := Ring.IsFiniteChainRing.nilpotencyIndex A
  have he1 : 1 ≤ e := Ring.IsFiniteChainRing.one_le_nilpotencyIndex A
  have hop := Ring.IsFiniteChainRing.span_op_singleton_eq_jacobson_op hπ
  let B := Module.Free.chooseBasis Aᵐᵒᵖ M
  intro m; constructor
  · intro hm; rw [Submodule.mem_socle_iff_generator_smul_eq_zero hop] at hm
    have hcoeff : ∀ i, ∃ c : A, B.repr m i = MulOpposite.op (π ^ (e - 1)) * MulOpposite.op c := by
      intro i
      have h0 : (B.repr m i).unop * π = 0 := MulOpposite.op_injective (by
        simpa [map_smul, MulOpposite.op_mul] using congrArg (fun x ↦ B.repr x i) hm)
      have hmem : (B.repr m i).unop ∈ Ideal.span {π ^ (e - 1)} := by
        rw [← Ring.IsFiniteChainRing.jacobson_pow_eq_span_singleton hπ (e - 1),
          ← Ring.IsFiniteChainRing.mul_pow_eq_zero_iff hπ he1]
        simpa using h0
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
      exact ⟨c, MulOpposite.unop_injective (by simp [MulOpposite.unop_mul, hc])⟩
    choose c hc using hcoeff
    refine ⟨∑ i ∈ (B.repr m).support, MulOpposite.op (c i) • B i, ?_⟩
    rw [Finset.smul_sum]
    conv_rhs => rw [← B.linearCombination_repr m, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_assoc, smul_eq_mul, ← hc i]
  · rintro ⟨m', rfl⟩
    rw [Submodule.mem_socle_iff_generator_smul_eq_zero hop, ← smul_assoc, smul_eq_mul,
      ← MulOpposite.op_mul, ← pow_succ, Nat.sub_add_cancel he1]
    have hpe : π ^ e = 0 := (Submodule.mem_bot A).mp (by
      rw [← Ring.IsFiniteChainRing.jacobson_pow_nilpotencyIndex A,
        Ring.IsFiniteChainRing.jacobson_pow_eq_span_singleton hπ e]
      exact Ideal.mem_span_singleton_self _)
    simp [hpe]

private noncomputable def leftOrthogonalPiComplEquiv (M : Submodule Aᵐᵒᵖ (E → A))
    (J : Finset E) :
    ↥(leftOrthogonal (piDotPairing (E := E) (mulPairing A)) M ⊓
        Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule A A))) ≃ₗ[A]
      ↥(leftOrthogonal (piDotPairing (E := J) (mulPairing A))
        (LinearMap.range ((restrictToFinset A J) ∘ₗ M.subtype))) :=
  let eδJ := piComplBotEquivFun A A E J
  { toFun := fun x ↦ ⟨eδJ ⟨x.val, x.property.2⟩, by
      rintro _ ⟨m, rfl⟩
      have hx0 : ∀ i : E, i ∉ J → x.val i = 0 :=
          fun i hi ↦ (Submodule.mem_bot A).mp (x.property.2 i hi)
      have hsum := x.property.1 m.val m.property
      simp only [piDotPairing_apply, mulPairing_apply] at hsum ⊢
      change ∑ j : J, x.val j.val * m.val j.val = 0
      rwa [← sum_eq_sum_subtype_of_compl_zero J x.val m.val hx0]⟩
    invFun := fun u ↦ ⟨(eδJ.symm u.val).val, by
      intro y hy
      have hu_sum := u.property ((restrictToFinset A J) y) ⟨⟨y, hy⟩, rfl⟩
      have h0 : ∀ i : E, i ∉ J → (eδJ.symm u.val).val i = 0 := fun i hi ↦
        (Submodule.mem_bot A).mp ((eδJ.symm u.val).property i hi)
      simp only [piDotPairing_apply, mulPairing_apply] at hu_sum ⊢
      change ∑ e : E, (eδJ.symm u.val).val e * y e = 0
      rw [sum_eq_sum_subtype_of_compl_zero J (eδJ.symm u.val).val y h0]
      have hval : ∀ j : J, (eδJ.symm u.val).val j.val = u.val j := fun j ↦
        congrFun (eδJ.apply_symm_apply u.val) j
      simp only [hval]; exact hu_sum, (eδJ.symm u.val).property⟩
    left_inv := fun x ↦ by
      ext e; exact congrFun (congrArg Subtype.val (eδJ.symm_apply_apply ⟨x.val, x.property.2⟩)) e
    right_inv := fun u ↦ by ext j; exact congrFun (eδJ.apply_symm_apply u.val) j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma card_socle_free_inf_eq [DecidableEq E] (M : Submodule Aᵐᵒᵖ (E → A))
    [Module.Free Aᵐᵒᵖ M] (J : Finset E) {π : A} (hπ : Ideal.span {π} = Ring.jacobson A) :
    Nat.card (TauCeti.socle Aᵐᵒᵖ M) =
      Nat.card (TauCeti.socle Aᵐᵒᵖ ↥(M ⊓ Submodule.pi ((Finset.univ \ J : Finset E) : Set E)ᶜ
        (fun _ ↦ (⊥ : Submodule Aᵐᵒᵖ A)))) * Nat.card (quotientJacobsonImage M J) := by
  let e := Ring.IsFiniteChainRing.nilpotencyIndex A
  have he1 : 1 ≤ e := Ring.IsFiniteChainRing.one_le_nilpotencyIndex A
  let εJc : Submodule Aᵐᵒᵖ (E → A) :=
    Submodule.pi ((Finset.univ \ J : Finset E) : Set E)ᶜ (fun _ ↦ (⊥ : Submodule Aᵐᵒᵖ A))
  let f : M →ₗ[Aᵐᵒᵖ] (J → A) := (restrictToFinset A J) ∘ₗ M.subtype; let R := LinearMap.range f
  have _ : Finite (E → A) := finite_fun_of_finite E A
  have _ : Finite (J → A) := finite_fun_of_finite J A
  have hkerf : LinearMap.ker f = εJc.comap M.subtype := by
    ext ⟨m, _⟩; simp [LinearMap.mem_ker, Submodule.mem_comap, f, restrictToFinset, εJc,
      Submodule.mem_pi, funext_iff, Subtype.forall]
  let g₁ : R →+ (J → A) :=
    ⟨⟨fun r j ↦ r.val j * π ^ (e - 1), funext fun _ ↦ zero_mul _⟩,
      fun _ _ ↦ funext fun _ ↦ add_mul _ _ _⟩
  let g₂ : R →+ (J → (A ⧸ Ring.jacobson A)) :=
    (quotientJacobsonPi A J).comp R.subtype.toAddMonoidHom
  have hker_g : g₁.ker = g₂.ker := by
    ext ⟨r, _⟩; simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply]
    refine forall_congr' fun j ↦ ?_
    change r j * π ^ (e - 1) = 0 ↔ Ideal.Quotient.mk (Ring.jacobson A) (r j) = 0
    rw [Ring.IsFiniteChainRing.mul_pow_eq_zero_iff hπ (Nat.sub_le e 1),
      Nat.sub_sub_self he1, Submodule.pow_one]
    exact (Ideal.Quotient.eq_zero_iff_mem).symm
  have hcard_g : Nat.card g₁.range = Nat.card (quotientJacobsonImage M J) :=
    (Ring.natCard_range_eq_of_ker_eq g₁ g₂ hker_g).trans
      (Nat.card_congr (Set.equivOfEq (by ext u; simp [g₂, quotientJacobsonImage, R, f])))
  let fSoc : TauCeti.socle Aᵐᵒᵖ M →+ (J → A) :=
    (f.comp (TauCeti.socle Aᵐᵒᵖ M).subtype).toAddMonoidHom
  have hrange_soc : fSoc.range = g₁.range := by
    ext u; constructor
    · rintro ⟨⟨m, hm⟩, rfl⟩; obtain ⟨m', rfl⟩ := (socle_free_eq_smul_pow hπ m).mp hm
      exact ⟨⟨f m', ⟨m', rfl⟩⟩, funext fun j ↦ by
        change f (MulOpposite.op (π ^ (e - 1)) • m') j = f m' j * π ^ (e - 1); rw [map_smul]; rfl⟩
    · rintro ⟨⟨_, m', rfl⟩, rfl⟩
      refine ⟨⟨MulOpposite.op (π ^ (e - 1)) • m', (socle_free_eq_smul_pow hπ _).mpr ⟨m', rfl⟩⟩,
        funext fun j ↦ ?_⟩
      change f (MulOpposite.op (π ^ (e - 1)) • m') j = f m' j * π ^ (e - 1); rw [map_smul]; rfl
  let eKer : fSoc.ker ≃ TauCeti.socle Aᵐᵒᵖ ↥(M ⊓ εJc) :=
    { toFun := fun ⟨⟨m, hm⟩, hfm⟩ ↦
        ⟨⟨m.val, m.property, by
            have h : m ∈ LinearMap.ker f := hfm; rwa [hkerf, Submodule.mem_comap] at h⟩, by
          rw [← TauCeti.comap_subtype_socle, Submodule.mem_comap]
          exact TauCeti.map_socle_le M.subtype ⟨m, hm, rfl⟩⟩
      invFun := fun ⟨⟨y, hyM, hyε⟩, hys⟩ ↦
        ⟨⟨⟨y, hyM⟩, by
            rw [← TauCeti.comap_subtype_socle, Submodule.mem_comap]
            exact TauCeti.map_socle_le (M ⊓ εJc).subtype ⟨⟨y, hyM, hyε⟩, hys, rfl⟩⟩, by
          change ⟨y, hyM⟩ ∈ LinearMap.ker f; rwa [hkerf, Submodule.mem_comap]⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have h1 := AddSubgroup.card_ker_mul_card_range fSoc
  rw [Nat.card_congr eKer, hrange_soc, hcard_g] at h1; exact h1.symm

/-- **Horimoto--Shiromoto socle-rank duality**: for any free right submodule
`M : Submodule Aᵐᵒᵖ (E → A)` over a finite chain ring `A` and subset `J : Finset E`,
`(leftOrthogonal ϖ M ⊓ δ(J)).spanFinrank + M.spanFinrank =
(M ⊓ ε(E \ J)).spanFinrank + J.card`. -/
theorem spanFinrank_leftOrthogonal_pi_compl_bot_of_free [DecidableEq E]
    (M : Submodule Aᵐᵒᵖ (E → A)) [Module.Free Aᵐᵒᵖ M] (J : Finset E) :
    (leftOrthogonal (piDotPairing (mulPairing A)) M ⊓
        Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule A A))).spanFinrank +
      M.spanFinrank =
      (M ⊓ Submodule.pi ((Finset.univ \ J : Finset E) : Set E)ᶜ
        (fun _ ↦ (⊥ : Submodule Aᵐᵒᵖ A))).spanFinrank + J.card := by
  classical
  obtain ⟨π, hπ⟩ := Ring.IsFiniteChainRing.isPrincipal_jacobson (A := A)
  let k := A ⧸ Ring.jacobson A; let ϖ := piDotPairing (E := E) (mulPairing A)
  let ϖJ := piDotPairing (E := J) (mulPairing A)
  let ϖk := piDotPairing (E := J) (mulPairing k)
  let δJ : Submodule A (E → A) := Submodule.pi (J : Set E)ᶜ (fun _ ↦ (⊥ : Submodule A A))
  let εJc : Submodule Aᵐᵒᵖ (E → A) :=
    Submodule.pi ((Finset.univ \ J : Finset E) : Set E)ᶜ (fun _ ↦ (⊥ : Submodule Aᵐᵒᵖ A))
  let R := LinearMap.range ((restrictToFinset A J) ∘ₗ M.subtype)
  let qR := quotientJacobsonImage M J
  have _ : Finite (E → A) := finite_fun_of_finite E A
  have _ : Finite (J → A) := finite_fun_of_finite J A
  have _ : Module.Finite A ↥(leftOrthogonal ϖJ R) := Module.Finite.of_finite
  have _ : Module.Finite Aᵐᵒᵖ M := Module.Finite.of_finite
  have _ : Module.Finite Aᵐᵒᵖ ↥(M ⊓ εJc) := Module.Finite.of_finite
  have hOrtho_rank :
      (leftOrthogonal ϖ M ⊓ δJ).spanFinrank = (leftOrthogonal ϖJ R).spanFinrank := by
    let e := leftOrthogonalPiComplEquiv M J
    rw [← spanFinrank_top, spanFinrank_top_eq_of_bijective e.toLinearMap e.bijective,
      spanFinrank_top]
  have _ : Finite k := Quotient.finite _
  have _ : Finite kᵐᵒᵖ := Finite.of_equiv k MulOpposite.opEquiv
  have _ : Finite (J → k) := finite_fun_of_finite J k
  have _ : Module.Finite k (J → k) := Module.Finite.of_finite
  have _ : Module.Finite kᵐᵒᵖ qR := Module.Finite.of_finite
  have _ : Module.Finite k ↥(leftOrthogonal ϖk qR) := Module.Finite.of_finite
  have _ : IsArtinian k (J → k) := isArtinian_of_finite
  have _ : IsArtinian kᵐᵒᵖ qR := isArtinian_of_finite
  let W : Unit → Type u := fun _ ↦ k
  have hW : ∀ i : Unit, IsSimpleModule k (W i) := fun _ ↦ inferInstance
  have hduality := omegaLength_add_omegaLength_leftOrthogonal ϖk
    ((mulPairing_isNondegenerate k).piDotPairing) qR W hW
  have hW_op : ∀ i : Unit, IsSimpleModule kᵐᵒᵖ (W i →ₗ[k] k) := fun i ↦
    isSimpleModule_hom_left_any k k k (hW i)
  rw [omegaLength_eq_finrank (W := fun i ↦ W i →ₗ[k] k) hW_op,
    omegaLength_eq_finrank W hW, omegaLength_eq_finrank W hW,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hduality
  have hcard_k_op : Nat.card kᵐᵒᵖ = Nat.card k := Nat.card_congr MulOpposite.opEquiv.symm
  have hcard_k_prod : Nat.card ↥(leftOrthogonal ϖk qR) * Nat.card qR = Nat.card k ^ J.card := by
    rw [natCard_eq_pow_finrank_of_divisionRing (K := k) (V := ↥(leftOrthogonal ϖk qR)),
      natCard_eq_pow_finrank_of_divisionRing (K := kᵐᵒᵖ) (V := ↥qR), hcard_k_op, ← pow_add,
      add_comm, hduality]
  have hfull :
      Nat.card (TauCeti.socle A ↥(leftOrthogonal ϖJ R)) * Nat.card (TauCeti.socle Aᵐᵒᵖ M) =
        Nat.card (TauCeti.socle Aᵐᵒᵖ ↥(M ⊓ εJc)) * Nat.card k ^ J.card := by
    rw [card_socle_leftOrthogonal_eq M J hπ.symm, card_socle_free_inf_eq M J hπ.symm,
      mul_left_comm, hcard_k_prod]
  have hbase : Nat.card (Aᵐᵒᵖ ⧸ Ring.jacobson Aᵐᵒᵖ) = Nat.card k :=
    Nat.card_congr ((TauCeti.Ring.quotientJacobsonMulOppositeRingEquiv A).toEquiv.trans
      MulOpposite.opEquiv.symm)
  rw [natCard_socle_eq_pow_spanFinrank, natCard_socle_eq_pow_spanFinrank,
    natCard_socle_eq_pow_spanFinrank, spanFinrank_top, spanFinrank_top, spanFinrank_top,
    hbase, ← pow_add, ← pow_add] at hfull
  have hrank_eq := Nat.pow_right_injective one_lt_natCard_quotient_jacobson hfull
  rwa [← hOrtho_rank] at hrank_eq

end FiniteChainDualityCore
end FreeInjectiveEnvelope
end Submodule
