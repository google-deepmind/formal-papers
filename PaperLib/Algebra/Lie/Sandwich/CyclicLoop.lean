/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.Sandwich.Basic
public import Mathlib.Algebra.Lie.Loop

/-!
# Positive Cyclic Loop Lie Algebras and Sandwich Descent

Given a `ZMod N`-graded Lie algebra `S = ⨁ r : ZMod N, 𝒮 r` over a commutative ring `R`, the
positive cyclic loop Lie subalgebra inside `loopAlgebra R ℕ S = R[ℕ] ⊗[R] S` consists of
polynomial loops `∑ k ≥ 1, t ^ k ⊗ x_k` with zero constant term and `x_k ∈ 𝒮 (k : ZMod N)`. It
carries a natural positive `ℕ`-grading whose degree-`k` piece (`k ≥ 1`) is linearly isomorphic to
`𝒮 (k : ZMod N)`, is infinite-dimensional over a field whenever `N > 0` and some `𝒮 r` is
nontrivial, and satisfies exact descent for both square-zero adjoint elements and sandwich elements
in degree `1`. All definitions and results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LieAlgebra.cyclicLoopSubalgebra`, `LieAlgebra.CyclicLoopAlgebra`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp`, `LieAlgebra.CyclicLoopAlgebra.instCoeFun`:
  the positive cyclic loop Lie subalgebra of `loopAlgebra R ℕ S` and its coefficient API.
* `LieAlgebra.CyclicLoopAlgebra.mode`, `LieAlgebra.CyclicLoopAlgebra.modeOne`:
  homogeneous mode embeddings `t ^ k ⊗ x` (`k ≥ 1`) and degree-`1` specialization.
* `LieAlgebra.CyclicLoopAlgebra.grade`, `LieAlgebra.CyclicLoopAlgebra.modeEquiv`,
  `LieAlgebra.CyclicLoopAlgebra.instDecompositionGrade`,
  `LieAlgebra.CyclicLoopAlgebra.instGradedLieAlgebra`:
  positive `ℕ`-grading of `CyclicLoopAlgebra` and linear isomorphism with `𝒮 (k : ZMod N)`.
* `LieAlgebra.trivialZModOneGrade`, `LieAlgebra.instGradedLieAlgebraTrivialZModOneGrade`:
  the trivial `ZMod 1`-grading of an arbitrary Lie algebra `S`.
* `LieAlgebra.SpecialLinear.sl2ZMod2Grade`,
  `LieAlgebra.SpecialLinear.instGradedLieAlgebraSl2ZMod2Grade`:
  the canonical `ZMod 2`-grading of `sl (Fin 2) R`.

## Main results

* `LieAlgebra.mem_cyclicLoopSubalgebra_iff`, `LieAlgebra.single_tmul_mem_cyclicLoopSubalgebra`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_apply`, `LieAlgebra.CyclicLoopAlgebra.coe_apply`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_zero_coeff`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_mem_of_pos`, `LieAlgebra.CyclicLoopAlgebra.ext`:
  membership, coercion, and extensionality for `CyclicLoopAlgebra`.
* `LieAlgebra.CyclicLoopAlgebra.mode_def`, `LieAlgebra.CyclicLoopAlgebra.val_mode`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_mode_same`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_mode_of_ne`,
  `LieAlgebra.CyclicLoopAlgebra.mode_injective`,
  `LieAlgebra.CyclicLoopAlgebra.mode_eq_zero_iff`, `LieAlgebra.CyclicLoopAlgebra.lie_mode_mode`,
  `LieAlgebra.CyclicLoopAlgebra.val_modeOne`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_modeOne_one`,
  `LieAlgebra.CyclicLoopAlgebra.toFinsupp_modeOne_of_ne`,
  `LieAlgebra.CyclicLoopAlgebra.modeOne_injective`,
  `LieAlgebra.CyclicLoopAlgebra.modeOne_eq_zero_iff`,
  `LieAlgebra.CyclicLoopAlgebra.lie_mode_modeOne`, `LieAlgebra.CyclicLoopAlgebra.lie_modeOne_mode`:
  coefficient evaluation, injectivity, and Lie brackets of homogeneous modes.
* `LieAlgebra.CyclicLoopAlgebra.grade_def`, `LieAlgebra.CyclicLoopAlgebra.mem_grade_iff`,
  `LieAlgebra.CyclicLoopAlgebra.grade_zero`, `LieAlgebra.CyclicLoopAlgebra.mode_mem_grade`,
  `LieAlgebra.CyclicLoopAlgebra.modeOne_mem_grade_one`,
  `LieAlgebra.CyclicLoopAlgebra.exists_mode_of_mem_grade`,
  `LieAlgebra.CyclicLoopAlgebra.exists_modeOne_of_mem_grade_one`,
  `LieAlgebra.CyclicLoopAlgebra.modeEquiv_apply`,
  `LieAlgebra.CyclicLoopAlgebra.modeEquiv_symm_apply`,
  `LieAlgebra.CyclicLoopAlgebra.finrank_grade_of_pos`,
  `LieAlgebra.CyclicLoopAlgebra.not_finiteDimensional`,
  `LieAlgebra.CyclicLoopAlgebra.not_finiteDimensional_of_nontrivial`:
  grading characterizations, `finrank` formula, and infinite dimensionality when `N ≠ 0`.
* `LieAlgebra.CyclicLoopAlgebra.isAdSquareZero_modeOne_iff`,
  `LieAlgebra.CyclicLoopAlgebra.isSandwich_modeOne_iff`,
  `LieAlgebra.CyclicLoopAlgebra.not_isAdSquareZero_grade_one_of_forall`,
  `LieAlgebra.CyclicLoopAlgebra.not_isSandwich_grade_one_of_forall`:
  descent of `IsAdSquareZero` and `IsSandwich` from degree `1` in `CyclicLoopAlgebra` to `𝒮 1`.
* `LieAlgebra.SpecialLinear.finrank_sl2ZMod2Grade_zero`,
  `LieAlgebra.SpecialLinear.finrank_sl2ZMod2Grade_one`,
  `LieAlgebra.SpecialLinear.not_finiteDimensional_cyclicLoop_sl2_rat`,
  `LieAlgebra.SpecialLinear.finrank_grade_one_cyclicLoop_sl2_rat`,
  `LieAlgebra.SpecialLinear.finrank_grade_two_cyclicLoop_sl2_rat`,
  `LieAlgebra.SpecialLinear.finrank_grade_three_cyclicLoop_sl2_rat`,
  `LieAlgebra.SpecialLinear.not_isAdSquareZero_grade_one_cyclicLoop_sl2_rat`,
  `LieAlgebra.SpecialLinear.not_isSandwich_grade_one_cyclicLoop_sl2_rat`,
  `LieAlgebra.isSandwich_modeOne_heisenbergZ`, `LieAlgebra.isSandwich_modeOne_heisenbergZ_rat`:
  negative witness on the `ZMod 2`-graded loop algebra of `sl (Fin 2) ℚ` and positive witness on
  the `ZMod 1`-graded loop algebra of `TauCeti.heisenberg`.

## References

* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge University Press, Cambridge,
  1990, `doi:10.1017/cbo9780511626234`.
* R. W. Carter, *Lie Algebras of Finite and Affine Type*, Cambridge University Press, Cambridge,
  2005, `doi:10.1017/cbo9780511614910`, `ISBN 978-0-521-85138-1`.
* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  `ISBN 3-540-64242-0`.
* A. I. Kostrikin, *Sandwiches in Lie algebras*, Mathematics of the USSR-Sbornik (1981),
  `doi:10.1070/sm1981v038n01abeh001042`.
* A. A. Premet, *Lie algebras without strong degeneration*, Mathematics of the USSR-Sbornik (1987),
  `doi:10.1070/sm1987v057n01abeh003060`.
* M. Jimbo and T. Miwa, *Solitons and Infinite Dimensional Lie Algebras*, Publications of the
  Research Institute for Mathematical Sciences (1983), `doi:10.2977/prims/1195182017`.
* Sandro Mattarei, *A sandwich in thin Lie algebras*, arXiv:2102.12662 (2021) (source licensed
  under CC BY 4.0).

## Tags

Lie algebra, loop algebra, cyclic grading, graded Lie algebra, sandwich element, infinite dimension
-/

public section

open scoped DirectSum TensorProduct

namespace LieAlgebra

/-! ### 1. Positive cyclic loop subalgebra -/

section LoopAux

variable (R : Type*) (N : ℕ) (S : Type*) [CommRing R] [LieRing S] [LieAlgebra R S]
  (𝒮 : ZMod N → Submodule R S)

private lemma loopAlgebra_eq_sum_single (u : loopAlgebra R ℕ S) :
    u = ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u).support,
      AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] (LoopAlgebra.toFinsupp R ℕ S u k) := by
  have hsum : ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u).support,
      Finsupp.single k (LoopAlgebra.toFinsupp R ℕ S u k) = LoopAlgebra.toFinsupp R ℕ S u :=
    Finsupp.sum_single (LoopAlgebra.toFinsupp R ℕ S u)
  apply (LoopAlgebra.toFinsupp R ℕ S).injective
  rw [map_sum]
  simpa only [LoopAlgebra.toFinsupp_single_tmul] using hsum.symm

private lemma single_tmul_mem_cyclicLoopCarrier {k : ℕ} (hk : 0 < k) {x : S}
    (hx : x ∈ 𝒮 (k : ZMod N)) :
    LoopAlgebra.toFinsupp R ℕ S (AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] x) 0 = 0 ∧
      ∀ m : ℕ, 0 < m →
        LoopAlgebra.toFinsupp R ℕ S (AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] x) m ∈
          𝒮 (m : ZMod N) := by
  refine ⟨?_, fun m _ ↦ ?_⟩
  · rw [LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_of_ne hk.ne]
  · rw [LoopAlgebra.toFinsupp_single_tmul]
    by_cases hmk : m = k
    · subst hmk
      simpa only [Finsupp.single_eq_same] using hx
    · rw [Finsupp.single_eq_of_ne hmk]
      exact Submodule.zero_mem _

end LoopAux

section Subalgebra

variable (R : Type*) (N : ℕ) (S : Type*) [CommRing R] [LieRing S] [LieAlgebra R S]
  (𝒮 : ZMod N → Submodule R S) [SetLike.GradedBracket 𝒮 𝒮]

/-- The positive cyclic loop Lie subalgebra of `loopAlgebra R ℕ S` attached to a `ZMod N`-graded
Lie algebra `S`: elements with zero constant term whose degree-`k` (`k > 0`) coefficient lies in
`𝒮 (k : ZMod N)`. -/
@[expose] noncomputable def cyclicLoopSubalgebra : LieSubalgebra R (loopAlgebra R ℕ S) where
  carrier := {u | LoopAlgebra.toFinsupp R ℕ S u 0 = 0 ∧
    ∀ k : ℕ, 0 < k → LoopAlgebra.toFinsupp R ℕ S u k ∈ 𝒮 (k : ZMod N)}
  zero_mem' := ⟨by simp, fun k _ ↦ by simp⟩
  add_mem' {u v} hu hv := ⟨by simp [hu.1, hv.1], fun k hk ↦ by
    simp only [map_add, add_apply]
    exact Submodule.add_mem _ (hu.2 k hk) (hv.2 k hk)⟩
  smul_mem' r {u} hu := ⟨by simp [hu.1], fun k hk ↦ by
    simp only [map_smul, smul_apply]
    exact Submodule.smul_mem _ r (hu.2 k hk)⟩
  lie_mem' {u v} hu hv := by
    let f := LoopAlgebra.toFinsupp R ℕ S u
    let g := LoopAlgebra.toFinsupp R ℕ S v
    have hterm : ∀ m ∈ f.support, ∀ n ∈ g.support,
        LoopAlgebra.toFinsupp R ℕ S
            ⁅(AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] f m : loopAlgebra R ℕ S),
              AddMonoidAlgebra.single n (1 : R) ⊗ₜ[R] g n⁆ 0 = 0 ∧
          ∀ k : ℕ, 0 < k →
            LoopAlgebra.toFinsupp R ℕ S
              ⁅(AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] f m : loopAlgebra R ℕ S),
                AddMonoidAlgebra.single n (1 : R) ⊗ₜ[R] g n⁆ k ∈ 𝒮 (k : ZMod N) := by
      intro m hm n hn
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0] at hm
        exact (Finsupp.mem_support_iff.mp hm) hu.1
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
        rw [hn0] at hn
        exact (Finsupp.mem_support_iff.mp hn) hv.1
      have hbr : ⁅f m, g n⁆ ∈ 𝒮 ((m + n : ℕ) : ZMod N) := by
        simpa only [Nat.cast_add, vadd_eq_add] using
          SetLike.GradedBracket.bracket_mem (hu.2 m hm_pos) (hv.2 n hn_pos)
      rw [ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul]
      exact single_tmul_mem_cyclicLoopCarrier R N S 𝒮 (Nat.add_pos_left hm_pos n) hbr
    have hexp : ⁅u, v⁆ = ∑ m ∈ f.support, ∑ n ∈ g.support,
        ⁅(AddMonoidAlgebra.single m (1 : R) ⊗ₜ[R] f m : loopAlgebra R ℕ S),
          AddMonoidAlgebra.single n (1 : R) ⊗ₜ[R] g n⁆ := by
      conv_lhs => rw [loopAlgebra_eq_sum_single R S u, loopAlgebra_eq_sum_single R S v]
      exact sum_lie_sum f.support g.support _ _
    rw [hexp]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun n hn ↦ (hterm m hm n hn).1
    · simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun m hm ↦ Submodule.sum_mem _ fun n hn ↦
        (hterm m hm n hn).2 k hk

variable {R N S 𝒮}

/-- Membership characterization for `LieAlgebra.cyclicLoopSubalgebra`. -/
@[simp, grind =]
theorem mem_cyclicLoopSubalgebra_iff {u : loopAlgebra R ℕ S} :
    u ∈ cyclicLoopSubalgebra R N S 𝒮 ↔
      LoopAlgebra.toFinsupp R ℕ S u 0 = 0 ∧
        ∀ k : ℕ, 0 < k → LoopAlgebra.toFinsupp R ℕ S u k ∈ 𝒮 (k : ZMod N) :=
  Iff.rfl

/-- Any homogeneous mode `t ^ k ⊗ x` with `0 < k` and `x ∈ 𝒮 (k : ZMod N)` belongs to
`LieAlgebra.cyclicLoopSubalgebra`. -/
theorem single_tmul_mem_cyclicLoopSubalgebra {k : ℕ} (hk : 0 < k) {x : S}
    (hx : x ∈ 𝒮 (k : ZMod N)) :
    AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] x ∈ cyclicLoopSubalgebra R N S 𝒮 :=
  mem_cyclicLoopSubalgebra_iff.mpr (single_tmul_mem_cyclicLoopCarrier R N S 𝒮 hk hx)

variable (R N S 𝒮)

/-- The positive cyclic loop Lie algebra attached to a `ZMod N`-graded Lie algebra `S`. -/
abbrev CyclicLoopAlgebra := ↥(cyclicLoopSubalgebra R N S 𝒮)

end Subalgebra

namespace CyclicLoopAlgebra

section ModeAndGrade

variable {R : Type*} {N : ℕ} {S : Type*} [CommRing R] [LieRing S] [LieAlgebra R S]
  {𝒮 : ZMod N → Submodule R S} [SetLike.GradedBracket 𝒮 𝒮]

/-- The coefficient sequence `ℕ →₀ S` of an element of `CyclicLoopAlgebra`. -/
@[expose] noncomputable def toFinsupp : CyclicLoopAlgebra R N S 𝒮 →ₗ[R] (ℕ →₀ S) :=
  (LoopAlgebra.toFinsupp R ℕ S).toLinearMap.comp (cyclicLoopSubalgebra R N S 𝒮).subtype

/-- Evaluation of `CyclicLoopAlgebra.toFinsupp` via `LoopAlgebra.toFinsupp`. -/
@[simp]
theorem toFinsupp_apply (u : CyclicLoopAlgebra R N S 𝒮) :
    toFinsupp u = LoopAlgebra.toFinsupp R ℕ S u.val :=
  rfl

/-- View an element of `CyclicLoopAlgebra` as its coefficient function `ℕ → S`. -/
noncomputable instance instCoeFun : CoeFun (CyclicLoopAlgebra R N S 𝒮) (fun _ ↦ ℕ → S) where
  coe u k := LoopAlgebra.toFinsupp R ℕ S u.val k

/-- Evaluation of the function coercion on `CyclicLoopAlgebra`. -/
@[simp]
theorem coe_apply (u : CyclicLoopAlgebra R N S 𝒮) (k : ℕ) :
    (u : ℕ → S) k = LoopAlgebra.toFinsupp R ℕ S u.val k :=
  rfl

/-- Every element of `CyclicLoopAlgebra` has zero constant term. -/
@[simp]
theorem toFinsupp_zero_coeff (u : CyclicLoopAlgebra R N S 𝒮) :
    LoopAlgebra.toFinsupp R ℕ S u.val 0 = 0 :=
  (mem_cyclicLoopSubalgebra_iff.mp u.property).1

/-- Every positive-degree coefficient of an element of `CyclicLoopAlgebra` lies in the
corresponding `ZMod N`-graded piece of `S`. -/
theorem toFinsupp_mem_of_pos (u : CyclicLoopAlgebra R N S 𝒮) {k : ℕ} (hk : 0 < k) :
    LoopAlgebra.toFinsupp R ℕ S u.val k ∈ 𝒮 (k : ZMod N) :=
  (mem_cyclicLoopSubalgebra_iff.mp u.property).2 k hk

/-- Two elements of `CyclicLoopAlgebra` are equal if all their `ℕ`-mode coefficients agree. -/
@[ext]
theorem ext {u v : CyclicLoopAlgebra R N S 𝒮}
    (h : ∀ k : ℕ, LoopAlgebra.toFinsupp R ℕ S u.val k = LoopAlgebra.toFinsupp R ℕ S v.val k) :
    u = v :=
  Subtype.ext <| (LoopAlgebra.toFinsupp R ℕ S).injective (Finsupp.ext h)

variable (R N S 𝒮)

/-- The homogeneous mode embedding `t ^ k ⊗ x` from `𝒮 (k : ZMod N)` into
`CyclicLoopAlgebra R N S 𝒮` for `0 < k`. -/
@[expose] noncomputable def mode (k : ℕ) (hk : 0 < k) :
    𝒮 (k : ZMod N) →ₗ[R] CyclicLoopAlgebra R N S 𝒮 where
  toFun x := ⟨AddMonoidAlgebra.single k 1 ⊗ₜ[R] x.val,
    single_tmul_mem_cyclicLoopSubalgebra hk x.property⟩
  map_add' x y := Subtype.ext <| by simp [TensorProduct.tmul_add]
  map_smul' r x := Subtype.ext <| by simp [TensorProduct.tmul_smul]

variable {R N S 𝒮}

/-- Definitional formula for `CyclicLoopAlgebra.mode`. -/
theorem mode_def (k : ℕ) (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    mode R N S 𝒮 k hk x =
      ⟨AddMonoidAlgebra.single k 1 ⊗ₜ[R] x.val,
        single_tmul_mem_cyclicLoopSubalgebra hk x.property⟩ :=
  rfl

/-- Underlying loop-algebra element of a homogeneous mode `mode R N S 𝒮 k hk x`. -/
theorem val_mode {k : ℕ} (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    (mode R N S 𝒮 k hk x).val = AddMonoidAlgebra.single k 1 ⊗ₜ[R] x.val :=
  rfl

/-- Coefficient of `mode R N S 𝒮 k hk x` in its own degree `k`. -/
@[simp]
theorem toFinsupp_mode_same {k : ℕ} (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    LoopAlgebra.toFinsupp R ℕ S (mode R N S 𝒮 k hk x).val k = x.val := by
  rw [val_mode, LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_same]

/-- Coefficient of `mode R N S 𝒮 k hk x` in any degree `j ≠ k` vanishes. -/
@[simp]
theorem toFinsupp_mode_of_ne {k j : ℕ} (hk : 0 < k) (hjk : j ≠ k) (x : 𝒮 (k : ZMod N)) :
    LoopAlgebra.toFinsupp R ℕ S (mode R N S 𝒮 k hk x).val j = 0 := by
  rw [val_mode, LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_of_ne hjk]

/-- Each positive mode embedding `CyclicLoopAlgebra.mode` is injective. -/
theorem mode_injective {k : ℕ} (hk : 0 < k) : Function.Injective (mode R N S 𝒮 k hk) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun u : CyclicLoopAlgebra R N S 𝒮 ↦ LoopAlgebra.toFinsupp R ℕ S u.val k) hxy
  simpa only [toFinsupp_mode_same] using h

/-- A homogeneous mode `mode R N S 𝒮 k hk x` vanishes if and only if `x = 0`. -/
@[simp]
theorem mode_eq_zero_iff {k : ℕ} (hk : 0 < k) {x : 𝒮 (k : ZMod N)} :
    mode R N S 𝒮 k hk x = 0 ↔ x = 0 :=
  (mode_injective hk).eq_iff' (map_zero _)

/-- Lie bracket of two homogeneous modes `t ^ m ⊗ x` and `t ^ n ⊗ y`. -/
theorem lie_mode_mode {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x : 𝒮 (m : ZMod N)) (y : 𝒮 (n : ZMod N)) :
    ⁅mode R N S 𝒮 m hm x, mode R N S 𝒮 n hn y⁆ =
      mode R N S 𝒮 (m + n) (Nat.add_pos_left hm n)
        ⟨⁅x.val, y.val⁆, by
          simpa only [Nat.cast_add, vadd_eq_add] using
            SetLike.GradedBracket.bracket_mem x.property y.property⟩ := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_mode, val_mode, val_mode,
    ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

variable (R N S 𝒮)

/-- The canonical degree-`1` mode embedding `𝒮 1 →ₗ[R] CyclicLoopAlgebra R N S 𝒮`. -/
@[expose] noncomputable def modeOne : 𝒮 (1 : ZMod N) →ₗ[R] CyclicLoopAlgebra R N S 𝒮 :=
  (mode R N S 𝒮 1 Nat.one_pos).comp
    (LinearEquiv.ofEq _ _ (congrArg 𝒮 Nat.cast_one.symm)).toLinearMap

variable {R N S 𝒮}

/-- Underlying loop-algebra element of `modeOne R N S 𝒮 c`. -/
theorem val_modeOne (c : 𝒮 (1 : ZMod N)) :
    (modeOne R N S 𝒮 c).val = AddMonoidAlgebra.single 1 1 ⊗ₜ[R] c.val :=
  rfl

/-- Coefficient of `modeOne R N S 𝒮 c` in degree `1`. -/
@[simp]
theorem toFinsupp_modeOne_one (c : 𝒮 (1 : ZMod N)) :
    LoopAlgebra.toFinsupp R ℕ S (modeOne R N S 𝒮 c).val 1 = c.val := by
  rw [val_modeOne, LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_same]

/-- Coefficient of `modeOne R N S 𝒮 c` in any degree `j ≠ 1` vanishes. -/
@[simp]
theorem toFinsupp_modeOne_of_ne {j : ℕ} (hj : j ≠ 1) (c : 𝒮 (1 : ZMod N)) :
    LoopAlgebra.toFinsupp R ℕ S (modeOne R N S 𝒮 c).val j = 0 := by
  rw [val_modeOne, LoopAlgebra.toFinsupp_single_tmul, Finsupp.single_eq_of_ne hj]

/-- The degree-`1` mode embedding `CyclicLoopAlgebra.modeOne` is injective. -/
theorem modeOne_injective : Function.Injective (modeOne R N S 𝒮) :=
  (mode_injective Nat.one_pos).comp (LinearEquiv.injective _)

/-- A degree-`1` mode `modeOne R N S 𝒮 c` vanishes if and only if `c = 0`. -/
@[simp]
theorem modeOne_eq_zero_iff {c : 𝒮 (1 : ZMod N)} : modeOne R N S 𝒮 c = 0 ↔ c = 0 :=
  modeOne_injective.eq_iff' (map_zero _)

/-- Lie bracket of a degree-`m` mode with a degree-`1` mode. -/
theorem lie_mode_modeOne {m : ℕ} (hm : 0 < m) (x : 𝒮 (m : ZMod N)) (c : 𝒮 (1 : ZMod N)) :
    ⁅mode R N S 𝒮 m hm x, modeOne R N S 𝒮 c⁆ =
      mode R N S 𝒮 (m + 1) (Nat.succ_pos m)
        ⟨⁅x.val, c.val⁆, by
          simpa only [Nat.cast_add, Nat.cast_one, vadd_eq_add] using
            SetLike.GradedBracket.bracket_mem x.property c.property⟩ := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_mode, val_modeOne, val_mode,
    ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- Lie bracket of a degree-`1` mode with a degree-`m` mode. -/
theorem lie_modeOne_mode {m : ℕ} (hm : 0 < m) (c : 𝒮 (1 : ZMod N)) (x : 𝒮 (m : ZMod N)) :
    ⁅modeOne R N S 𝒮 c, mode R N S 𝒮 m hm x⁆ =
      mode R N S 𝒮 (1 + m) (Nat.add_pos_left Nat.one_pos m)
        ⟨⁅c.val, x.val⁆, by
          simpa only [Nat.cast_add, Nat.cast_one, vadd_eq_add] using
            SetLike.GradedBracket.bracket_mem c.property x.property⟩ := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, val_modeOne, val_mode, val_mode,
    ExtendScalars.bracket_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-! ### 2. Positive `ℕ`-grading and dimension theory -/

variable (R N S 𝒮)

/-- The degree-`k` homogeneous submodule of `CyclicLoopAlgebra R N S 𝒮`. For `k = 0` this is
`⊥`, and for `0 < k` it is isomorphic to `𝒮 (k : ZMod N)`. -/
@[expose] noncomputable def grade (k : ℕ) : Submodule R (CyclicLoopAlgebra R N S 𝒮) where
  carrier := {u | ∀ j ≠ k, LoopAlgebra.toFinsupp R ℕ S u.val j = 0}
  zero_mem' j _ := by simp
  add_mem' {u v} hu hv j hj := by
    change LoopAlgebra.toFinsupp R ℕ S (u.val + v.val) j = 0
    simp only [map_add, add_apply, hu j hj, hv j hj, add_zero]
  smul_mem' r {u} hu j hj := by
    change LoopAlgebra.toFinsupp R ℕ S (r • u.val) j = 0
    simp only [map_smul, smul_apply, hu j hj, smul_zero]

variable {R N S 𝒮}

/-- Set-level characterization of `CyclicLoopAlgebra.grade`. -/
theorem grade_def (k : ℕ) :
    (grade R N S 𝒮 k : Set (CyclicLoopAlgebra R N S 𝒮)) =
      {u | ∀ j ≠ k, LoopAlgebra.toFinsupp R ℕ S u.val j = 0} :=
  rfl

/-- Membership characterization for `CyclicLoopAlgebra.grade`. -/
@[simp, grind =]
theorem mem_grade_iff {u : CyclicLoopAlgebra R N S 𝒮} {k : ℕ} :
    u ∈ grade R N S 𝒮 k ↔ ∀ j ≠ k, LoopAlgebra.toFinsupp R ℕ S u.val j = 0 :=
  Iff.rfl

/-- The degree-`0` piece of `CyclicLoopAlgebra` is trivial. -/
@[simp]
theorem grade_zero : grade R N S 𝒮 0 = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  ext j
  by_cases hj : j = 0
  · subst hj
    simp
  · simpa using (mem_grade_iff.mp hu) j hj

/-- Every homogeneous mode `mode R N S 𝒮 k hk x` belongs to `grade R N S 𝒮 k`. -/
theorem mode_mem_grade {k : ℕ} (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    mode R N S 𝒮 k hk x ∈ grade R N S 𝒮 k :=
  mem_grade_iff.mpr fun _ hj ↦ toFinsupp_mode_of_ne hk hj x

/-- Every degree-`1` mode `modeOne R N S 𝒮 c` belongs to `grade R N S 𝒮 1`. -/
theorem modeOne_mem_grade_one (c : 𝒮 (1 : ZMod N)) :
    modeOne R N S 𝒮 c ∈ grade R N S 𝒮 1 :=
  mem_grade_iff.mpr fun _ hj ↦ toFinsupp_modeOne_of_ne hj c

/-- Every element of `grade R N S 𝒮 k` for `0 < k` is a homogeneous mode. -/
theorem exists_mode_of_mem_grade {k : ℕ} (hk : 0 < k) {u : CyclicLoopAlgebra R N S 𝒮}
    (hu : u ∈ grade R N S 𝒮 k) :
    ∃ x : 𝒮 (k : ZMod N), u = mode R N S 𝒮 k hk x := by
  refine ⟨⟨LoopAlgebra.toFinsupp R ℕ S u.val k, toFinsupp_mem_of_pos u hk⟩, ?_⟩
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [toFinsupp_mode_of_ne hk hjk, mem_grade_iff.mp hu j hjk]

/-- Every element of `grade R N S 𝒮 1` is of the form `modeOne R N S 𝒮 c`. -/
theorem exists_modeOne_of_mem_grade_one {u : CyclicLoopAlgebra R N S 𝒮}
    (hu : u ∈ grade R N S 𝒮 1) :
    ∃ c : 𝒮 (1 : ZMod N), u = modeOne R N S 𝒮 c := by
  obtain ⟨x, hx⟩ := exists_mode_of_mem_grade Nat.one_pos hu
  refine ⟨⟨x.val, by simpa only [Nat.cast_one] using x.property⟩, ?_⟩
  exact Subtype.ext (by rw [hx, val_mode, val_modeOne])

variable (R N S 𝒮)

/-- Linear equivalence identifying `𝒮 (k : ZMod N)` with the `k`-th homogeneous piece
`grade R N S 𝒮 k` for `0 < k`. -/
@[expose] noncomputable def modeEquiv (k : ℕ) (hk : 0 < k) :
    𝒮 (k : ZMod N) ≃ₗ[R] grade R N S 𝒮 k where
  toFun x := ⟨mode R N S 𝒮 k hk x, mode_mem_grade hk x⟩
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' r x := Subtype.ext (map_smul _ r x)
  invFun u := ⟨LoopAlgebra.toFinsupp R ℕ S u.val.val k, toFinsupp_mem_of_pos u.val hk⟩
  left_inv x := Subtype.ext (toFinsupp_mode_same hk x)
  right_inv u := by
    apply Subtype.ext
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp
    · rw [toFinsupp_mode_of_ne hk hjk, mem_grade_iff.mp u.property j hjk]

variable {R N S 𝒮}

/-- Forward evaluation of `CyclicLoopAlgebra.modeEquiv`. -/
@[simp]
theorem modeEquiv_apply (k : ℕ) (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    modeEquiv R N S 𝒮 k hk x = ⟨mode R N S 𝒮 k hk x, mode_mem_grade hk x⟩ :=
  rfl

/-- Inverse evaluation of `CyclicLoopAlgebra.modeEquiv`. -/
@[simp]
theorem modeEquiv_symm_apply (k : ℕ) (hk : 0 < k) (u : grade R N S 𝒮 k) :
    (modeEquiv R N S 𝒮 k hk).symm u =
      ⟨LoopAlgebra.toFinsupp R ℕ S u.val.val k, toFinsupp_mem_of_pos u.val hk⟩ :=
  rfl

private lemma decompose_component_sum_apply
    (comp : CyclicLoopAlgebra R N S 𝒮 → ∀ j : ℕ, grade R N S 𝒮 j)
    (hzero : ∀ (u : CyclicLoopAlgebra R N S 𝒮) (j : ℕ),
      j ∉ (LoopAlgebra.toFinsupp R ℕ S u.val).support → comp u j = 0)
    (u : CyclicLoopAlgebra R N S 𝒮) (j : ℕ) :
    (∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support,
      DirectSum.of (fun i ↦ grade R N S 𝒮 i) k (comp u k)) j = comp u j := by
  classical
  rw [DirectSum.sum_apply]
  by_cases hmem : j ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support
  · rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ DirectSum.of_eq_of_ne k j _ hkj.symm)
      (fun hj ↦ (hj hmem).elim), DirectSum.of_eq_same]
  · rw [Finset.sum_eq_zero fun k hk ↦
      DirectSum.of_eq_of_ne k j _ (fun hjk ↦ hmem (hjk ▸ hk))]
    exact (hzero u j hmem).symm

/-- Direct-sum decomposition of `CyclicLoopAlgebra R N S 𝒮` into its `grade R N S 𝒮 k`
pieces. -/
noncomputable instance instDecompositionGrade :
    DirectSum.Decomposition (grade R N S 𝒮) :=
  let comp : CyclicLoopAlgebra R N S 𝒮 → ∀ j : ℕ, grade R N S 𝒮 j := fun u j ↦
    if hj : 0 < j then
      ⟨mode R N S 𝒮 j hj ⟨LoopAlgebra.toFinsupp R ℕ S u.val j, toFinsupp_mem_of_pos u hj⟩,
        mode_mem_grade hj _⟩
    else 0
  let hzero : ∀ (u : CyclicLoopAlgebra R N S 𝒮) (j : ℕ),
      j ∉ (LoopAlgebra.toFinsupp R ℕ S u.val).support → comp u j = 0 := by
    intro u j hmem
    by_cases hj : 0 < j
    · apply Subtype.ext
      ext m
      have huj : LoopAlgebra.toFinsupp R ℕ S u.val j = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      by_cases hmj : m = j
      · subst hmj
        simp [comp, hj, huj]
      · simp [comp, hj, hmj]
    · simp [comp, hj]
  let hadd : ∀ u v j, comp (u + v) j = comp u j + comp v j := by
    intro u v j
    by_cases hj : 0 < j
    · apply Subtype.ext
      ext m
      by_cases hmj : m = j
      · subst hmj
        simp [comp, hj]
      · simp [comp, hj, hmj]
    · simp [comp, hj]
  let hsmul : ∀ (r : R) u j, comp (r • u) j = r • comp u j := by
    intro r u j
    by_cases hj : 0 < j
    · apply Subtype.ext
      ext m
      by_cases hmj : m = j
      · subst hmj
        simp [comp, hj]
      · simp [comp, hj, hmj]
    · simp [comp, hj]
  let decomposeGradeMap :
      CyclicLoopAlgebra R N S 𝒮 →ₗ[R] ⨁ k : ℕ, grade R N S 𝒮 k :=
    { toFun := fun u ↦ ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support,
        DirectSum.of (fun j ↦ grade R N S 𝒮 j) k (comp u k)
      map_add' := fun u v ↦ by
        apply DirectSum.ext
        intro j
        simp_rw [DirectSum.add_apply, decompose_component_sum_apply comp hzero, hadd]
      map_smul' := fun r u ↦ by
        apply DirectSum.ext
        intro j
        simp_rw [RingHom.id_apply, DirectSum.smul_apply,
          decompose_component_sum_apply comp hzero, hsmul] }
  DirectSum.Decomposition.ofLinearMap (grade R N S 𝒮) decomposeGradeMap
    (by
      refine LinearMap.ext fun u ↦ ?_
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, decomposeGradeMap,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [map_sum]
      apply CyclicLoopAlgebra.ext
      intro j
      have hcoe : (∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support,
          ((DirectSum.coeLinearMap (grade R N S 𝒮))
            (DirectSum.of (fun i ↦ grade R N S 𝒮 i) k (comp u k)))).val =
          ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support,
            (comp u k : CyclicLoopAlgebra R N S 𝒮).val := by
        change (cyclicLoopSubalgebra R N S 𝒮).subtype _ = _
        simp [map_sum]
      rw [hcoe, map_sum, FunLike.coe_sum, Finset.sum_apply]
      by_cases hmem : j ∈ (LoopAlgebra.toFinsupp R ℕ S u.val).support
      · have hj : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by
          rw [hj0] at hmem
          exact (Finsupp.mem_support_iff.mp hmem) (toFinsupp_zero_coeff u)
        rw [Finset.sum_eq_single j
          (fun k _ hkj ↦ by
            by_cases hk : 0 < k
            · simp [comp, hk, hkj.symm]
            · simp [comp, hk])
          (fun h ↦ (h hmem).elim)]
        simp [comp, hj]
      · rw [Finset.sum_eq_zero fun k hk ↦ by
          have hkj : j ≠ k := fun h ↦ hmem (h ▸ hk)
          by_cases hkpos : 0 < k
          · simp [comp, hkpos, hkj]
          · simp [comp, hkpos]]
        exact (Finsupp.notMem_support_iff.mp hmem).symm)
    (by
      refine DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun u ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      apply DirectSum.ext
      intro j
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hu0 : (u : CyclicLoopAlgebra R N S 𝒮) = 0 := by
          simpa only [grade_zero, Submodule.mem_bot] using u.property
        have hu_zero : u = 0 := Subtype.ext hu0
        simp [hu_zero]
      · have hsum_apply :
            (decomposeGradeMap (u : CyclicLoopAlgebra R N S 𝒮)) j =
              comp (u : CyclicLoopAlgebra R N S 𝒮) j :=
          decompose_component_sum_apply comp hzero (u : CyclicLoopAlgebra R N S 𝒮) j
        rw [hsum_apply]
        by_cases hjk : j = k
        · subst hjk
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
          apply Subtype.ext
          ext m
          by_cases hmj : m = j
          · subst hmj
            simp [comp, hk]
          · simp [comp, hk, hmj, mem_grade_iff.mp u.property m hmj]
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k j _ hjk]
          by_cases hj : 0 < j
          · apply Subtype.ext
            ext m
            by_cases hmj : m = j
            · subst hmj
              have hzero' : LoopAlgebra.toFinsupp R ℕ S (u : CyclicLoopAlgebra R N S 𝒮).val m =
                  0 := mem_grade_iff.mp u.property m hjk
              simp [comp, hj, hzero']
            · simp [comp, hj, hmj]
          · simp [comp, hj])

/-- The positive `ℕ`-grading makes `CyclicLoopAlgebra R N S 𝒮` a graded Lie algebra. -/
noncomputable instance instGradedLieAlgebra :
    GradedLieAlgebra (grade R N S 𝒮) where
  bracket_mem {m n u v} hu hv := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [grade_zero, Submodule.mem_bot] at hu
      simp [hu]
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [grade_zero, Submodule.mem_bot] at hv
        simp [hv]
      · obtain ⟨x, rfl⟩ := exists_mode_of_mem_grade hm hu
        obtain ⟨y, rfl⟩ := exists_mode_of_mem_grade hn hv
        rw [lie_mode_mode hm hn]
        simpa only [vadd_eq_add] using mode_mem_grade (Nat.add_pos_left hm n) _
  toDecomposition := instDecompositionGrade

/-- For every `0 < k`, the `k`-th graded piece of `CyclicLoopAlgebra` has the same `finrank` as
`𝒮 (k : ZMod N)`. -/
theorem finrank_grade_of_pos {k : ℕ} (hk : 0 < k) :
    Module.finrank R (grade R N S 𝒮 k) = Module.finrank R (𝒮 (k : ZMod N)) :=
  (modeEquiv R N S 𝒮 k hk).symm.finrank_eq

end ModeAndGrade

private lemma natCast_add_succ_mul_zmod {N : ℕ} [NeZero N] (r : ZMod N) (m : ℕ) :
    ((r.val + (m + 1) * N : ℕ) : ZMod N) = r := by
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]

private lemma add_succ_mul_pos {N : ℕ} [NeZero N] (r : ZMod N) (m : ℕ) :
    0 < r.val + (m + 1) * N := by
  have hN : 0 < N := NeZero.pos N
  nlinarith

section InfiniteDim

/-- Over a field `F`, if `N ≠ 0` and at least one homogeneous piece `𝒮 r` is nontrivial, then
`CyclicLoopAlgebra F N S 𝒮` is infinite-dimensional. -/
theorem not_finiteDimensional {F : Type*} {N : ℕ} [NeZero N] {S : Type*} [Field F]
    [LieRing S] [LieAlgebra F S] {𝒮 : ZMod N → Submodule F S} [SetLike.GradedBracket 𝒮 𝒮]
    (h : ∃ r : ZMod N, Nontrivial (𝒮 r)) :
    ¬ FiniteDimensional F (CyclicLoopAlgebra F N S 𝒮) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨x, hx0⟩ := exists_ne (0 : 𝒮 r)
  let k : ℕ → ℕ := fun m ↦ r.val + (m + 1) * N
  have hk_pos : ∀ m : ℕ, 0 < k m := fun m ↦ add_succ_mul_pos r m
  have hk_cast : ∀ m : ℕ, ((k m : ℕ) : ZMod N) = r := fun m ↦ natCast_add_succ_mul_zmod r m
  have hk_inj : Function.Injective k := fun m₁ m₂ hm ↦ by
    have hN : 0 < N := NeZero.pos N
    dsimp only [k] at hm
    have hmul : (m₁ + 1) * N = (m₂ + 1) * N := Nat.add_left_cancel hm
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hN hmul)
  -- Step 1: Embed an infinite family of distinct positive modes lifting `x ∈ 𝒮 r`.
  let v : ℕ → CyclicLoopAlgebra F N S 𝒮 := fun m ↦
    mode F N S 𝒮 (k m) (hk_pos m) ⟨x.val, by rw [hk_cast m]; exact x.property⟩
  -- Step 2: Check `F`-linear independence by extracting degree-`(k m)` coefficients.
  have hv_lin : LinearIndependent F v := by
    rw [linearIndependent_iff']
    intro s c hsum m hm
    have hcoe : (∑ i ∈ s, c i • v i : CyclicLoopAlgebra F N S 𝒮).val =
        ∑ i ∈ s, c i • (v i).val := by
      change (cyclicLoopSubalgebra F N S 𝒮).subtype _ = _
      simp [map_sum]
    have hcoeff := congrArg
      (fun w : loopAlgebra F ℕ S ↦ LoopAlgebra.toFinsupp F ℕ S w (k m)) hcoe
    rw [hsum, ZeroMemClass.coe_zero, map_zero, zero_apply, map_sum,
      FunLike.coe_sum, Finset.sum_apply] at hcoeff
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply] at hcoeff
    rw [Finset.sum_eq_single m
      (fun m' _ hmm' ↦ by
        have hkne : k m ≠ k m' := fun h ↦ hmm' (hk_inj h).symm
        simp only [v, toFinsupp_mode_of_ne (hk_pos m') hkne, smul_zero])
      (fun h ↦ (h hm).elim)] at hcoeff
    simp only [v, toFinsupp_mode_same (hk_pos m)] at hcoeff
    have hx1 : x.val ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
    exact (smul_eq_zero.mp hcoeff.symm).resolve_right hx1
  intro hfin
  exact (Module.rank_lt_aleph0 F (CyclicLoopAlgebra F N S 𝒮)).not_ge hv_lin.aleph0_le_rank

/-- Over a field `F`, if `N ≠ 0` and `S` is nontrivial and `ZMod N`-graded, then
`CyclicLoopAlgebra F N S 𝒮` is infinite-dimensional. -/
theorem not_finiteDimensional_of_nontrivial {F : Type*} {N : ℕ} [NeZero N] {S : Type*} [Field F]
    [LieRing S] [LieAlgebra F S] [Nontrivial S] (𝒮 : ZMod N → Submodule F S)
    [GradedLieAlgebra 𝒮] :
    ¬ FiniteDimensional F (CyclicLoopAlgebra F N S 𝒮) := by
  refine not_finiteDimensional ?_
  by_contra hnone
  push Not at hnone
  have hsum_sub : Subsingleton (⨁ r : ZMod N, 𝒮 r) := ⟨fun a b ↦ by
    apply DirectSum.ext
    intro r
    have hsub := hnone r
    exact Subsingleton.elim _ _⟩
  have hS_sub : Subsingleton S := (DirectSum.decomposeLinearEquiv 𝒮).injective.subsingleton
  exact false_of_nontrivial_of_subsingleton S

end InfiniteDim

/-! ### 3. Sandwich and square-zero adjoint descent -/

private lemma isSandwich_triple_iff_forall_lie_left {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (c : L) :
    (∀ z : L, (ad R L c).comp ((ad R L z).comp (ad R L c)) = 0) ↔
      ∀ z u : L, ⁅c, ⁅z, ⁅c, u⁆⁆⁆ = 0 := by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply, ad_apply, LinearMap.zero_apply]

section Descent

variable {R : Type*} {N : ℕ} [NeZero N] {S : Type*} [CommRing R] [LieRing S] [LieAlgebra R S]
  {𝒮 : ZMod N → Submodule R S} [GradedLieAlgebra 𝒮]

/-- A degree-`1` mode `modeOne R N S 𝒮 c` has square-zero adjoint action in `CyclicLoopAlgebra` if
and only if `c.1` has square-zero adjoint action in `S`. -/
theorem isAdSquareZero_modeOne_iff (c : 𝒮 (1 : ZMod N)) :
    IsAdSquareZero R (CyclicLoopAlgebra R N S 𝒮) (modeOne R N S 𝒮 c) ↔
      IsAdSquareZero R S c.val := by
  rw [isAdSquareZero_iff_forall_lie_lie_left, isAdSquareZero_iff_forall_lie_lie_left]
  constructor
  · -- Step 1: Decompose `x ∈ S` into `𝒮 r` pieces and lift each to a positive mode `r.val + N`.
    intro h x
    induction x using DirectSum.Decomposition.inductionOn 𝒮 with
    | zero => simp
    | @homogeneous r x =>
      let k := r.val + (0 + 1) * N
      have hk : 0 < k := add_succ_mul_pos r 0
      have hcast : ((k : ℕ) : ZMod N) = r := natCast_add_succ_mul_zmod r 0
      have hu := h (mode R N S 𝒮 k hk ⟨x.val, by rw [hcast]; exact x.property⟩)
      rw [lie_modeOne_mode, lie_modeOne_mode, mode_eq_zero_iff] at hu
      exact congrArg Subtype.val hu
    | add x y hx hy => rw [lie_add, lie_add, hx, hy, add_zero]
  · -- Step 2: Decompose `u ∈ CyclicLoopAlgebra` into homogeneous `grade k` modes.
    intro h u
    induction u using DirectSum.Decomposition.inductionOn (grade R N S 𝒮) with
    | zero => simp
    | @homogeneous k u =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hu0 : (u : CyclicLoopAlgebra R N S 𝒮) = 0 := by
          simpa only [grade_zero, Submodule.mem_bot] using u.property
        simp [hu0]
      · obtain ⟨x, hx⟩ := exists_mode_of_mem_grade hk u.property
        rw [hx, lie_modeOne_mode, lie_modeOne_mode, mode_eq_zero_iff]
        exact Subtype.ext (h x.val)
    | add u v hu hv => rw [lie_add, lie_add, hu, hv, add_zero]

/-- A degree-`1` mode `modeOne R N S 𝒮 c` is a sandwich element of `CyclicLoopAlgebra` if and only
if `c.1` is a sandwich element of `S`. -/
theorem isSandwich_modeOne_iff (c : 𝒮 (1 : ZMod N)) :
    IsSandwich R (CyclicLoopAlgebra R N S 𝒮) (modeOne R N S 𝒮 c) ↔
      IsSandwich R S c.val := by
  rw [isSandwich_iff, isSandwich_iff, isAdSquareZero_modeOne_iff,
    isSandwich_triple_iff_forall_lie_left, isSandwich_triple_iff_forall_lie_left]
  refine and_congr ?_ (and_congr Iff.rfl ?_)
  · constructor
    · intro hne hc0
      apply hne
      rw [modeOne_eq_zero_iff]
      exact Subtype.ext hc0
    · intro hne hmode
      apply hne
      exact congrArg Subtype.val (modeOne_eq_zero_iff.mp hmode)
  · constructor
    · -- Step 1: Decompose both `z, u ∈ S` into `𝒮`-homogeneous pieces lifted by `+ N`.
      intro h z u
      induction z using DirectSum.Decomposition.inductionOn 𝒮 with
      | zero => simp
      | @homogeneous r₁ z =>
        induction u using DirectSum.Decomposition.inductionOn 𝒮 with
        | zero => simp
        | @homogeneous r₂ u =>
          let m := r₁.val + (0 + 1) * N
          let n := r₂.val + (0 + 1) * N
          have hm : 0 < m := add_succ_mul_pos r₁ 0
          have hn : 0 < n := add_succ_mul_pos r₂ 0
          have hcast₁ : ((m : ℕ) : ZMod N) = r₁ := natCast_add_succ_mul_zmod r₁ 0
          have hcast₂ : ((n : ℕ) : ZMod N) = r₂ := natCast_add_succ_mul_zmod r₂ 0
          have hz := h (mode R N S 𝒮 m hm ⟨z.val, by rw [hcast₁]; exact z.property⟩)
            (mode R N S 𝒮 n hn ⟨u.val, by rw [hcast₂]; exact u.property⟩)
          rw [lie_modeOne_mode, lie_mode_mode, lie_modeOne_mode, mode_eq_zero_iff] at hz
          exact congrArg Subtype.val hz
        | add u₁ u₂ hu₁ hu₂ => simp only [lie_add, hu₁, hu₂, add_zero]
      | add z₁ z₂ hz₁ hz₂ => simp only [add_lie, lie_add, hz₁, hz₂, add_zero]
    · -- Step 2: Decompose `z, u ∈ CyclicLoopAlgebra` into homogeneous `grade`-modes.
      intro h z u
      induction z using DirectSum.Decomposition.inductionOn (grade R N S 𝒮) with
      | zero => simp
      | @homogeneous m z =>
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have hz0 : (z : CyclicLoopAlgebra R N S 𝒮) = 0 := by
            simpa only [grade_zero, Submodule.mem_bot] using z.property
          simp [hz0]
        · obtain ⟨z₀, hz₀⟩ := exists_mode_of_mem_grade hm z.property
          induction u using DirectSum.Decomposition.inductionOn (grade R N S 𝒮) with
          | zero => simp
          | @homogeneous n u =>
            rcases Nat.eq_zero_or_pos n with rfl | hn
            · have hu0 : (u : CyclicLoopAlgebra R N S 𝒮) = 0 := by
                simpa only [grade_zero, Submodule.mem_bot] using u.property
              simp [hu0]
            · obtain ⟨u₀, hu₀⟩ := exists_mode_of_mem_grade hn u.property
              rw [hz₀, hu₀, lie_modeOne_mode, lie_mode_mode, lie_modeOne_mode, mode_eq_zero_iff]
              exact Subtype.ext (h z₀.val u₀.val)
          | add u₁ u₂ hu₁ hu₂ => simp only [lie_add, hu₁, hu₂, add_zero]
      | add z₁ z₂ hz₁ hz₂ => simp only [add_lie, lie_add, hz₁, hz₂, add_zero]

/-- If `S` has no nonzero square-zero adjoint element in `𝒮 1`, then `CyclicLoopAlgebra` has no
nonzero square-zero adjoint element in `grade 1`. -/
theorem not_isAdSquareZero_grade_one_of_forall
    (hS : ∀ c : S, c ∈ 𝒮 (1 : ZMod N) → c ≠ 0 → ¬ IsAdSquareZero R S c)
    {y : CyclicLoopAlgebra R N S 𝒮} (hy_mem : y ∈ grade R N S 𝒮 1) (hy_ne : y ≠ 0) :
    ¬ IsAdSquareZero R (CyclicLoopAlgebra R N S 𝒮) y := by
  obtain ⟨c, rfl⟩ := exists_modeOne_of_mem_grade_one hy_mem
  have hc_ne : c.val ≠ 0 := fun hc0 ↦ hy_ne (modeOne_eq_zero_iff.mpr (Subtype.ext hc0))
  intro had
  exact hS c.val c.property hc_ne ((isAdSquareZero_modeOne_iff c).mp had)

/-- If `S` has no sandwich element in `𝒮 1`, then `CyclicLoopAlgebra` has no sandwich element in
`grade 1`. -/
theorem not_isSandwich_grade_one_of_forall
    (hS : ∀ c : S, c ∈ 𝒮 (1 : ZMod N) → ¬ IsSandwich R S c)
    {y : CyclicLoopAlgebra R N S 𝒮} (hy_mem : y ∈ grade R N S 𝒮 1) :
    ¬ IsSandwich R (CyclicLoopAlgebra R N S 𝒮) y := by
  obtain ⟨c, rfl⟩ := exists_modeOne_of_mem_grade_one hy_mem
  intro hs
  exact hS c.val c.property ((isSandwich_modeOne_iff c).mp hs)

end Descent

end CyclicLoopAlgebra

/-! ### 4. Concrete positive and negative witnesses -/

section TrivialZModOne

/-- The trivial `ZMod 1`-grading of a Lie algebra `S`, placing all of `S` in degree `0`. -/
@[expose] def trivialZModOneGrade (R S : Type*) [CommRing R] [LieRing S] [LieAlgebra R S] :
    ZMod 1 → Submodule R S :=
  fun _ ↦ ⊤

/-- Evaluation of `LieAlgebra.trivialZModOneGrade`. -/
@[simp]
theorem trivialZModOneGrade_apply (R S : Type*) [CommRing R] [LieRing S] [LieAlgebra R S]
    (r : ZMod 1) :
    trivialZModOneGrade R S r = ⊤ :=
  rfl

/-- The trivial `ZMod 1`-grading is a Lie algebra grading. -/
noncomputable instance instGradedLieAlgebraTrivialZModOneGrade (R S : Type*) [CommRing R]
    [LieRing S] [LieAlgebra R S] :
    GradedLieAlgebra (trivialZModOneGrade R S) where
  bracket_mem {_ _ _ _} _ _ := trivial
  toDecomposition :=
    let g : S →ₗ[R] trivialZModOneGrade R S 0 :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let f : S →ₗ[R] ⨁ r : ZMod 1, trivialZModOneGrade R S r :=
      (DirectSum.lof R (ZMod 1) (fun r : ZMod 1 ↦ trivialZModOneGrade R S r) 0).comp g
    DirectSum.Decomposition.ofLinearMap (trivialZModOneGrade R S) f
      (LinearMap.ext fun x ↦ by
        simp only [f, g, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply])
      (by
        apply DirectSum.linearMap_ext R
        intro r
        obtain rfl : r = 0 := Subsingleton.elim r 0
        apply LinearMap.ext
        intro x
        simp only [f, g, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply])

end TrivialZModOne

namespace SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical `ZMod 2`-grading on `sl (Fin 2) R`: degree `0` is `span {H}` (`H = E₀₀ - E₁₁`)
and degree `1` is `span {E, F}` (`E = E₀₁`, `F = E₁₀`). -/
@[expose] def sl2ZMod2Grade (R : Type*) [CommRing R] : ZMod 2 → Submodule R (sl (Fin 2) R) :=
  fun r ↦ if r = 0 then Submodule.span R {singleSubSingle 0 1 (1 : R)}
    else Submodule.span R {single 0 1 zero_ne_one (1 : R), single 1 0 one_ne_zero (1 : R)}

/-- Degree-`0` piece of `sl2ZMod2Grade R`. -/
@[simp]
theorem sl2ZMod2Grade_zero (R : Type*) [CommRing R] :
    sl2ZMod2Grade R 0 = Submodule.span R {singleSubSingle 0 1 (1 : R)} := by
  simp [sl2ZMod2Grade]

/-- Degree-`1` piece of `sl2ZMod2Grade R`. -/
@[simp]
theorem sl2ZMod2Grade_one (R : Type*) [CommRing R] :
    sl2ZMod2Grade R 1 =
      Submodule.span R {single 0 1 zero_ne_one (1 : R), single 1 0 one_ne_zero (1 : R)} := by
  simp [sl2ZMod2Grade]

private lemma zmod_two_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> [left; right] <;> rfl

private lemma lie_singleSubSingle_single_fin2 (R : Type*) [CommRing R] :
    ⁅singleSubSingle (0 : Fin 2) 1 (1 : R), single (0 : Fin 2) 1 zero_ne_one (1 : R)⁆ =
      (2 : R) • single (0 : Fin 2) 1 zero_ne_one (1 : R) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul]

private lemma lie_singleSubSingle_single_swap_fin2 (R : Type*) [CommRing R] :
    ⁅singleSubSingle (0 : Fin 2) 1 (1 : R), single (1 : Fin 2) 0 one_ne_zero (1 : R)⁆ =
      -((2 : R) • single (1 : Fin 2) 0 one_ne_zero (1 : R)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two_smul, sub_eq_add_neg]

private lemma sl2_eq_add_components {R : Type*} [CommRing R] (A : sl (Fin 2) R) :
    A = A.val 0 0 • singleSubSingle 0 1 (1 : R) +
      (A.val 0 1 • single 0 1 zero_ne_one (1 : R) +
        A.val 1 0 • single 1 0 one_ne_zero (1 : R)) := by
  have htr : A.val 0 0 + A.val 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using mem_sl_iff.mp A.property
  have h11 : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right htr
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h11]

private lemma mem_sl2ZMod2Grade_zero_off {R : Type*} [CommRing R] {A : sl (Fin 2) R}
    (hA : A ∈ sl2ZMod2Grade R 0) :
    A.val 0 1 = 0 ∧ A.val 1 0 = 0 := by
  rw [sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hA
  obtain ⟨c, rfl⟩ := hA
  simp

private lemma mem_sl2ZMod2Grade_one_diag {R : Type*} [CommRing R] {A : sl (Fin 2) R}
    (hA : A ∈ sl2ZMod2Grade R 1) :
    A.val 0 0 = 0 := by
  rw [sl2ZMod2Grade_one, Submodule.mem_span_pair] at hA
  obtain ⟨a, b, rfl⟩ := hA
  simp

/-- The canonical `ZMod 2`-grading on `sl (Fin 2) R` is a `GradedLieAlgebra` over any commutative
ring `R`. -/
noncomputable instance instGradedLieAlgebraSl2ZMod2Grade (R : Type*) [CommRing R] :
    GradedLieAlgebra (sl2ZMod2Grade R) where
  bracket_mem {i j x y} hx hy := by
    rcases zmod_two_eq_zero_or_one i with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one j with rfl | rfl
    · rw [sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      simp
    · rw [sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hx
      rw [sl2ZMod2Grade_one, Submodule.mem_span_pair] at hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b₁, b₂, rfl⟩ := hy
      rw [zero_vadd, sl2ZMod2Grade_one, Submodule.mem_span_pair]
      refine ⟨2 * (a * b₁), -(2 * (a * b₂)), ?_⟩
      simp only [smul_lie, lie_add, lie_smul, lie_singleSubSingle_single_fin2,
        lie_singleSubSingle_single_swap_fin2]
      module
    · rw [sl2ZMod2Grade_one, Submodule.mem_span_pair] at hx
      rw [sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hy
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have h1 : ⁅single (0 : Fin 2) 1 zero_ne_one (1 : R),
          singleSubSingle (0 : Fin 2) 1 (1 : R)⁆ =
          -((2 : R) • single (0 : Fin 2) 1 zero_ne_one (1 : R)) := by
        rw [← lie_skew, lie_singleSubSingle_single_fin2]
      have h2 : ⁅single (1 : Fin 2) 0 one_ne_zero (1 : R),
          singleSubSingle (0 : Fin 2) 1 (1 : R)⁆ =
          (2 : R) • single (1 : Fin 2) 0 one_ne_zero (1 : R) := by
        rw [← lie_skew, lie_singleSubSingle_single_swap_fin2, neg_neg]
      rw [vadd_eq_add, add_zero, sl2ZMod2Grade_one, Submodule.mem_span_pair]
      refine ⟨-(2 * (a₁ * b)), 2 * (a₂ * b), ?_⟩
      simp only [add_lie, smul_lie, lie_smul, h1, h2]
      module
    · rw [sl2ZMod2Grade_one, Submodule.mem_span_pair] at hx hy
      obtain ⟨a₁, a₂, rfl⟩ := hx
      obtain ⟨b₁, b₂, rfl⟩ := hy
      have h0 : ((1 : ZMod 2) +ᵥ (1 : ZMod 2)) = 0 := by decide
      have hfe : ⁅single (1 : Fin 2) 0 one_ne_zero (1 : R),
          single (0 : Fin 2) 1 zero_ne_one (1 : R)⁆ = -singleSubSingle (0 : Fin 2) 1 (1 : R) := by
        rw [← lie_skew, lie_single_single_swap]
      rw [h0, sl2ZMod2Grade_zero, Submodule.mem_span_singleton]
      refine ⟨a₁ * b₂ - a₂ * b₁, ?_⟩
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, zero_add, add_zero,
        lie_single_single_swap, hfe]
      module
  toDecomposition :=
    DirectSum.Decomposition.ofLinearMap (sl2ZMod2Grade R)
      { toFun := fun A ↦
          DirectSum.of (fun r : ZMod 2 ↦ sl2ZMod2Grade R r) 0
            ⟨A.val 0 0 • singleSubSingle 0 1 (1 : R), by
              rw [sl2ZMod2Grade_zero]
              exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩ +
          DirectSum.of (fun r : ZMod 2 ↦ sl2ZMod2Grade R r) 1
            ⟨A.val 0 1 • single 0 1 zero_ne_one (1 : R) +
              A.val 1 0 • single 1 0 one_ne_zero (1 : R), by
              rw [sl2ZMod2Grade_one, Submodule.mem_span_pair]
              exact ⟨A.val 0 1, A.val 1 0, rfl⟩⟩
        map_add' := fun A B ↦ by
          apply DirectSum.ext
          intro r
          rcases zmod_two_eq_zero_or_one r with rfl | rfl
          · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
              DirectSum.of_eq_of_ne 1 0 _ (by decide : (0 : ZMod 2) ≠ 1), add_zero]
            apply Subtype.ext
            simp [add_smul]
          · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
              DirectSum.of_eq_of_ne 0 1 _ (by decide : (1 : ZMod 2) ≠ 0), zero_add]
            apply Subtype.ext
            have h01 : (A + B).val 0 1 = A.val 0 1 + B.val 0 1 := rfl
            have h10 : (A + B).val 1 0 = A.val 1 0 + B.val 1 0 := rfl
            simp only [Submodule.coe_add, h01, h10, add_smul]
            abel
        map_smul' := fun c A ↦ by
          apply DirectSum.ext
          intro r
          rcases zmod_two_eq_zero_or_one r with rfl | rfl
          · simp only [RingHom.id_apply, DirectSum.smul_apply, DirectSum.add_apply,
              DirectSum.of_eq_same,
              DirectSum.of_eq_of_ne 1 0 _ (by decide : (0 : ZMod 2) ≠ 1), add_zero]
            apply Subtype.ext
            simp [smul_smul]
          · simp only [RingHom.id_apply, DirectSum.smul_apply, DirectSum.add_apply,
              DirectSum.of_eq_same,
              DirectSum.of_eq_of_ne 0 1 _ (by decide : (1 : ZMod 2) ≠ 0), zero_add]
            apply Subtype.ext
            simp [smul_add, smul_smul] }
      (by
        refine LinearMap.ext fun A ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
          DirectSum.coeLinearMap_of, LinearMap.id_apply]
        exact (sl2_eq_add_components A).symm)
      (by
        refine DirectSum.linearMap_ext R fun r ↦ LinearMap.ext fun A ↦ ?_
        simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
        apply DirectSum.ext
        intro s
        rcases zmod_two_eq_zero_or_one r with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one s with rfl | rfl
        · have hA := mem_sl2ZMod2Grade_zero_off A.property
          simp only [DirectSum.add_apply, DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne 1 0 _ (by decide : (0 : ZMod 2) ≠ 1),
            add_zero, DirectSum.lof_eq_of]
          apply Subtype.ext
          have hAeq := sl2_eq_add_components A.val
          rw [hA.1, hA.2, zero_smul, zero_smul, add_zero, add_zero] at hAeq
          exact hAeq.symm
        · have hA := mem_sl2ZMod2Grade_zero_off A.property
          simp [hA.1, hA.2, DirectSum.of_eq_of_ne 0 1 _ (by decide : (1 : ZMod 2) ≠ 0),
            DirectSum.lof_eq_of]
        · have hA := mem_sl2ZMod2Grade_one_diag A.property
          simp [hA, DirectSum.of_eq_of_ne 1 0 _ (by decide : (0 : ZMod 2) ≠ 1),
            DirectSum.lof_eq_of]
        · have hA := mem_sl2ZMod2Grade_one_diag A.property
          simp only [DirectSum.add_apply, DirectSum.of_eq_same,
            DirectSum.of_eq_of_ne 0 1 _ (by decide : (1 : ZMod 2) ≠ 0),
            zero_add, DirectSum.lof_eq_of]
          apply Subtype.ext
          have hAeq := sl2_eq_add_components A.val
          rw [hA, zero_smul, zero_add] at hAeq
          exact hAeq.symm)

/-- In `sl (Fin 2) ℚ`, the `ZMod 2` degree-`0` piece has dimension `1`. -/
theorem finrank_sl2ZMod2Grade_zero :
    Module.finrank ℚ (sl2ZMod2Grade ℚ 0) = 1 := by
  rw [sl2ZMod2Grade_zero]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
  simp at hent

/-- In `sl (Fin 2) ℚ`, the `ZMod 2` degree-`1` piece has dimension `2`. -/
theorem finrank_sl2ZMod2Grade_one :
    Module.finrank ℚ (sl2ZMod2Grade ℚ 1) = 2 := by
  rw [sl2ZMod2Grade_one]
  let v : Fin 2 → sl (Fin 2) ℚ :=
    ![single 0 1 zero_ne_one (1 : ℚ), single 1 0 one_ne_zero (1 : ℚ)]
  have hv_lin : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h01 := congrFun (congrFun (congrArg Subtype.val hc) 0) 1
    have h10 := congrFun (congrFun (congrArg Subtype.val hc) 1) 0
    have hcoe : (∑ k : Fin 2, c k • v k).val = ∑ k : Fin 2, c k • (v k).val := by
      change ((sl (Fin 2) ℚ).toSubmodule.subtype (∑ k : Fin 2, c k • v k)) = _
      simp
    rw [hcoe, Matrix.sum_apply] at h01 h10
    simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      Matrix.zero_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one, val_single,
      Matrix.single_apply] at h01 h10
    norm_num at h01 h10
    fin_cases i
    · simpa using h01
    · simpa using h10
  have hrange : Set.range v =
      ({single 0 1 zero_ne_one (1 : ℚ), single 1 0 one_ne_zero (1 : ℚ)} : Set (sl (Fin 2) ℚ)) := by
    ext x
    simp [v]
    tauto
  rw [← hrange, finrank_span_eq_card hv_lin, Fintype.card_fin]

/-- The positive `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ` is infinite-dimensional. -/
theorem not_finiteDimensional_cyclicLoop_sl2_rat :
    ¬ FiniteDimensional ℚ
      (CyclicLoopAlgebra ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ)) := by
  have hne : Nontrivial (sl (Fin 2) ℚ) :=
    ⟨⟨single 0 1 zero_ne_one 1, 0, fun h ↦ by
      have hent := congrFun (congrFun (congrArg Subtype.val h) 0) 1
      simp at hent⟩⟩
  exact CyclicLoopAlgebra.not_finiteDimensional_of_nontrivial (sl2ZMod2Grade ℚ)

/-- Degree-`1` dimension of the `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ` is `2`. -/
theorem finrank_grade_one_cyclicLoop_sl2_rat :
    Module.finrank ℚ
      (CyclicLoopAlgebra.grade ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ) 1) = 2 := by
  rw [CyclicLoopAlgebra.finrank_grade_of_pos Nat.one_pos]
  have h1 : ((1 : ℕ) : ZMod 2) = 1 := rfl
  rw [h1]
  exact finrank_sl2ZMod2Grade_one

/-- Degree-`2` dimension of the `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ` is `1`. -/
theorem finrank_grade_two_cyclicLoop_sl2_rat :
    Module.finrank ℚ
      (CyclicLoopAlgebra.grade ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ) 2) = 1 := by
  rw [CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 2)]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2]
  exact finrank_sl2ZMod2Grade_zero

/-- Degree-`3` dimension of the `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ` is `2`. -/
theorem finrank_grade_three_cyclicLoop_sl2_rat :
    Module.finrank ℚ
      (CyclicLoopAlgebra.grade ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ) 3) = 2 := by
  rw [CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 3)]
  have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
  rw [h3]
  exact finrank_sl2ZMod2Grade_one

/-- In the `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ`, no nonzero degree-`1` element has
square-zero adjoint action. -/
theorem not_isAdSquareZero_grade_one_cyclicLoop_sl2_rat
    {y : CyclicLoopAlgebra ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ)}
    (hy_mem : y ∈ CyclicLoopAlgebra.grade ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ) 1)
    (hy_ne : y ≠ 0) :
    ¬ IsAdSquareZero ℚ (CyclicLoopAlgebra ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ)) y :=
  CyclicLoopAlgebra.not_isAdSquareZero_grade_one_of_forall
    (fun _ _ hc ↦ not_isAdSquareZero_sl_fin_two_rat hc) hy_mem hy_ne

/-- In the `ZMod 2`-cyclic loop algebra of `sl (Fin 2) ℚ`, no degree-`1` element is a sandwich
element. -/
theorem not_isSandwich_grade_one_cyclicLoop_sl2_rat
    {y : CyclicLoopAlgebra ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ)}
    (hy_mem : y ∈ CyclicLoopAlgebra.grade ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ) 1) :
    ¬ IsSandwich ℚ (CyclicLoopAlgebra ℚ 2 (sl (Fin 2) ℚ) (sl2ZMod2Grade ℚ)) y :=
  CyclicLoopAlgebra.not_isSandwich_grade_one_of_forall
    (fun c _ ↦ not_isSandwich_sl_fin_two_rat c) hy_mem

end SpecialLinear

section HeisenbergLoopWitness

open TauCeti

/-- Over any nontrivial commutative ring `R`, the degree-`1` central mode of the Heisenberg Lie
algebra is a sandwich element in its `ZMod 1`-cyclic loop algebra. -/
theorem isSandwich_modeOne_heisenbergZ (R : Type*) [CommRing R] [Nontrivial R] :
    IsSandwich R
      (CyclicLoopAlgebra R 1 (heisenberg R) (trivialZModOneGrade R (heisenberg R)))
      (CyclicLoopAlgebra.modeOne R 1 (heisenberg R)
        (trivialZModOneGrade R (heisenberg R)) ⟨heisenbergZ R, trivial⟩) :=
  (CyclicLoopAlgebra.isSandwich_modeOne_iff ⟨heisenbergZ R, trivial⟩).mpr
    (isSandwich_heisenbergZ R)

/-- In the `ZMod 1`-cyclic loop algebra of `TauCeti.heisenberg ℚ`, the degree-`1` central mode
`modeOne ⟨heisenbergZ ℚ, trivial⟩` is a sandwich element. -/
theorem isSandwich_modeOne_heisenbergZ_rat :
    IsSandwich ℚ
      (CyclicLoopAlgebra ℚ 1 (heisenberg ℚ) (trivialZModOneGrade ℚ (heisenberg ℚ)))
      (CyclicLoopAlgebra.modeOne ℚ 1 (heisenberg ℚ)
        (trivialZModOneGrade ℚ (heisenberg ℚ)) ⟨heisenbergZ ℚ, trivial⟩) :=
  isSandwich_modeOne_heisenbergZ ℚ

end HeisenbergLoopWitness

end LieAlgebra
