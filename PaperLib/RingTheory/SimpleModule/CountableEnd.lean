module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# The Quillen–Dixmier Endomorphism Theorem for Simple Modules

Let $K$ be an algebraically closed field and $D$ a division algebra over $K$. If
$\dim_K D < |K|$ (in particular, if $K$ is uncountable and $\dim_K D \le \aleph_0$), then the
structure map $K \to D$ is bijective. Applying Schur's lemma, it follows that for any simple
module $M$ over a $K$-algebra $A$ with $\dim_K A < |K|$ (or with $K$ uncountable and
$\dim_K A \le \aleph_0$), the canonical $K$-algebra map $K \to \mathrm{End}_A(M)$ is bijective,
so every $A$-linear endomorphism of $M$ is multiplication by a scalar in $K$.

## Main declarations

- `DivisionRing.aeval_injective_of_notMem_range`: polynomial evaluation at an element of a
  division $K$-algebra outside the image of $K$ is injective when $K$ is algebraically closed.
- `DivisionRing.linearIndependent_inv_sub_algebraMap`: the family $c \mapsto (x - c)^{-1}$
  indexed by $K$ is $K$-linearly independent whenever $x \in D$ lies outside the image of $K$.
- `DivisionRing.algebraMap_bijective_of_rank_lt`,
  `DivisionRing.algebraMap_bijective_of_rank_le_aleph0`: Quillen–Dixmier lemma for division
  algebras over algebraically closed fields.
- `IsSimpleModule.rank_le_of_isScalarTower`, `IsSimpleModule.rank_end_le_of_isScalarTower`,
  `IsSimpleModule.lift_rank_end_le_of_isScalarTower`: dimension bounds for a simple module and
  its endomorphism algebra via Schur's lemma.
- `IsSimpleModule.algebraMap_end_bijective_of_rank_lt`,
  `IsSimpleModule.algebraMap_end_bijective_of_rank_le_aleph0`,
  `IsSimpleModule.exists_smul_eq_of_rank_lt`,
  `IsSimpleModule.exists_smul_eq_of_rank_le_aleph0`: Quillen–Dixmier–Schur endomorphism theorem
  for simple modules over $K$-algebras.
- `DivisionRing.algebraMap_bijective_complex_end`,
  `IsSimpleModule.algebraMap_end_bijective_complex_polynomial`,
  `DivisionRing.rank_ratFunc_of_isAlgClosed`, `DivisionRing.rank_ratFunc_complex`,
  `DivisionRing.not_algebraMap_bijective_ratFunc_complex`,
  `DivisionRing.not_algebraMap_bijective_real_complex`: concrete base cases and sharpness
  witnesses showing necessity of both $\dim_K D < |K|$ and algebraic closure of $K$.

## References

* Alexey Petukhov, *Countable separation property for associative algebras*, arXiv:2510.25455
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Polynomial
open scoped Cardinal

universe u v w t

namespace DivisionRing

section DivisionAlgebra

variable {K : Type u} {D : Type v} [Field K] [IsAlgClosed K] [DivisionRing D] [Algebra K D]

/-- Polynomial evaluation at an element `x` of a division algebra `D` over an algebraically closed
field `K` is injective whenever `x` does not lie in the image of `K`. -/
theorem aeval_injective_of_notMem_range {x : D} (hx : x ∉ Set.range (algebraMap K D)) :
    Function.Injective (Polynomial.aeval x : K[X] →ₐ[K] D) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset.mp (IsAlgClosed.splits p)
  obtain ⟨l, rfl⟩ := Quotient.exists_rep m
  have hl : p = C p.leadingCoeff * (l.map (fun r ↦ X - C r)).prod := by
    simpa [Multiset.coe_eq_coe] using hm
  have hprod0 :
      algebraMap K D p.leadingCoeff * (l.map (fun r ↦ x - algebraMap K D r)).prod = 0 := by
    have h := congrArg (Polynomial.aeval x) hl
    simpa [hp, map_list_prod, List.map_map] using h.symm
  have hlc : algebraMap K D p.leadingCoeff ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hp0
  rcases mul_eq_zero.mp hprod0 with h0 | hprod
  · exact hlc h0
  · obtain ⟨r, _, hr⟩ := by
      simpa using List.prod_eq_zero_iff.mp hprod
    exact hx ⟨r, (sub_eq_zero.mp hr).symm⟩

/-- If `x` lies in a division algebra `D` over an algebraically closed field `K` and outside the
image of `K`, then the family `c ↦ (x - algebraMap K D c)⁻¹` indexed by `K` is `K`-linearly
independent. -/
theorem linearIndependent_inv_sub_algebraMap {x : D} (hx : x ∉ Set.range (algebraMap K D)) :
    LinearIndependent K (fun c : K ↦ (x - algebraMap K D c)⁻¹) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  let q : K[X] := ∏ j ∈ s, (X - C j)
  let P : K[X] := ∑ j ∈ s, C (g j) * ∏ k ∈ s.erase j, (X - C k)
  have hmul :
      (∑ j ∈ s, g j • (x - algebraMap K D j)⁻¹) * aeval x q = aeval x P := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : x - algebraMap K D j ≠ 0 := fun h ↦ hx ⟨j, (sub_eq_zero.mp h).symm⟩
    have hq : q = (X - C j) * ∏ k ∈ s.erase j, (X - C k) :=
      (Finset.mul_prod_erase s (fun k ↦ X - C k) hj).symm
    calc
      (g j • (x - algebraMap K D j)⁻¹) * aeval x q
        = algebraMap K D (g j) * (x - algebraMap K D j)⁻¹ *
            ((x - algebraMap K D j) * aeval x (∏ k ∈ s.erase j, (X - C k))) := by
          rw [hq, map_mul, Algebra.smul_def]
          simp
      _ = algebraMap K D (g j) *
            ((x - algebraMap K D j)⁻¹ * (x - algebraMap K D j)) *
            aeval x (∏ k ∈ s.erase j, (X - C k)) := by
          simp only [mul_assoc]
      _ = aeval x (C (g j) * ∏ k ∈ s.erase j, (X - C k)) := by
          rw [inv_mul_cancel₀ hne, mul_one, map_mul, aeval_C]
  have hP0 : P = 0 := by
    apply aeval_injective_of_notMem_range hx
    rw [← hmul, hsum, zero_mul, map_zero]
  have heval : P.eval i = 0 := by
    rw [hP0, eval_zero]
  have hterm : P.eval i = g i * ∏ k ∈ s.erase i, (i - k) := by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.sum_eq_single i]
    · intro j hj hji
      have hij : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      rw [Finset.prod_eq_zero hij (sub_self i), mul_zero]
    · intro hni
      exact False.elim (hni hi)
  have hprod_ne : ∏ k ∈ s.erase i, (i - k) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hk).symm
  rw [hterm] at heval
  exact (mul_eq_zero.mp heval).resolve_right hprod_ne

/-- Quillen–Dixmier lemma for division algebras: if `D` is a division algebra over an
algebraically closed field `K` with `Module.rank K D < #K` (modulo universe lifts), then
`algebraMap K D` is bijective. -/
theorem algebraMap_bijective_of_rank_lt
    (h : Cardinal.lift.{u} (Module.rank K D) < Cardinal.lift.{v} #K) :
    Function.Bijective (algebraMap K D) := by
  refine ⟨RingHom.injective (algebraMap K D), fun x ↦ ?_⟩
  by_contra hx
  have hli : LinearIndependent K (fun c : K ↦ (x - algebraMap K D c)⁻¹) :=
    linearIndependent_inv_sub_algebraMap hx
  exact h.not_ge hli.cardinal_lift_le_rank

/-- Countable-dimension Quillen–Dixmier lemma: if `D` is a division algebra of at most countable
dimension over an uncountable algebraically closed field `K`, then `algebraMap K D` is
bijective. -/
theorem algebraMap_bijective_of_rank_le_aleph0 [Uncountable K]
    (h : Module.rank K D ≤ Cardinal.aleph0) :
    Function.Bijective (algebraMap K D) := by
  apply algebraMap_bijective_of_rank_lt
  calc
    Cardinal.lift.{u} (Module.rank K D) ≤ Cardinal.lift.{u} Cardinal.aleph0 :=
      Cardinal.lift_le.mpr h
    _ = Cardinal.lift.{v} Cardinal.aleph0 := by simp
    _ < Cardinal.lift.{v} #K := Cardinal.lift_lt.mpr Cardinal.aleph0_lt_mk

end DivisionAlgebra

end DivisionRing

namespace IsSimpleModule

section RankBounds

variable {K : Type u} {A : Type w} {M : Type t} [CommSemiring K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [IsSimpleModule A M]

/-- Any simple `A`-module `M` over a `K`-algebra `A` has `K`-rank at most the `K`-rank of `A`
(modulo universe lifts). -/
theorem rank_le_of_isScalarTower :
    Cardinal.lift.{w} (Module.rank K M) ≤ Cardinal.lift.{t} (Module.rank K A) := by
  have := IsSimpleModule.nontrivial A M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hsurj : Function.Surjective ((LinearMap.toSpanSingleton A M m₀).restrictScalars K) :=
    IsSimpleModule.toSpanSingleton_surjective A hm₀
  exact LinearMap.lift_rank_le_of_surjective _ hsurj

/-- Evaluation at a nonzero element embeds `Module.End A M` `K`-linearly into `M`, so
`Module.rank K (Module.End A M) ≤ Module.rank K M`. -/
theorem rank_end_le_of_isScalarTower :
    Module.rank K (Module.End A M) ≤ Module.rank K M := by
  have := IsSimpleModule.nontrivial A M
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let ev : Module.End A M →ₗ[K] M :=
    { toFun := fun f ↦ f m₀
      map_add' := fun f g ↦ rfl
      map_smul' := fun k f ↦ rfl }
  have hinj : Function.Injective ev := by
    intro f g hfg
    by_contra hne
    have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
    have hbij : Function.Bijective (f - g) := LinearMap.bijective_of_ne_zero hsub
    have h0 : (f - g) m₀ = 0 := sub_eq_zero.mpr hfg
    exact hm₀ (hbij.injective (by simpa using h0))
  exact LinearMap.rank_le_of_injective ev hinj

/-- The `K`-rank of the endomorphism ring `Module.End A M` of a simple `A`-module `M` is at
most the `K`-rank of `A` (modulo universe lifts). -/
theorem lift_rank_end_le_of_isScalarTower :
    Cardinal.lift.{w} (Module.rank K (Module.End A M)) ≤ Cardinal.lift.{t} (Module.rank K A) :=
  (Cardinal.lift_le.mpr (rank_end_le_of_isScalarTower (K := K) (A := A) (M := M))).trans
    (rank_le_of_isScalarTower (K := K) (A := A) (M := M))

end RankBounds

section EndomorphismTheorem

variable {K : Type u} {A : Type w} {M : Type t} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M] [IsSimpleModule A M]

/-- Quillen–Dixmier–Schur endomorphism theorem: if `M` is a simple `A`-module over a `K`-algebra
`A` where `K` is algebraically closed and `Module.rank K A < #K` (modulo universe lifts), then
`algebraMap K (Module.End A M)` is bijective. -/
theorem algebraMap_end_bijective_of_rank_lt
    (h : Cardinal.lift.{u} (Module.rank K A) < Cardinal.lift.{w} #K) :
    Function.Bijective (algebraMap K (Module.End A M)) := by
  classical
  have hrank : Cardinal.lift.{u} (Module.rank K (Module.End A M)) < Cardinal.lift.{t} #K := by
    refine Cardinal.lift_lt.mp ?_
    calc
      Cardinal.lift.{w} (Cardinal.lift.{u} (Module.rank K (Module.End A M)))
        = Cardinal.lift.{u} (Cardinal.lift.{w} (Module.rank K (Module.End A M))) := by
          simp only [Cardinal.lift_lift]
      _ ≤ Cardinal.lift.{u} (Cardinal.lift.{t} (Module.rank K A)) :=
          Cardinal.lift_le.mpr (lift_rank_end_le_of_isScalarTower (K := K) (A := A) (M := M))
      _ = Cardinal.lift.{t} (Cardinal.lift.{u} (Module.rank K A)) := by
          simp only [Cardinal.lift_lift]
      _ < Cardinal.lift.{t} (Cardinal.lift.{w} #K) := Cardinal.lift_lt.mpr h
      _ = Cardinal.lift.{w} (Cardinal.lift.{t} #K) := by
          simp only [Cardinal.lift_lift]
  exact DivisionRing.algebraMap_bijective_of_rank_lt hrank

/-- Under the hypotheses of `algebraMap_end_bijective_of_rank_lt`, every `A`-linear
endomorphism of `M` is scalar multiplication by some `c : K`. -/
theorem exists_smul_eq_of_rank_lt
    (h : Cardinal.lift.{u} (Module.rank K A) < Cardinal.lift.{w} #K) (f : Module.End A M) :
    ∃ c : K, f = c • (1 : Module.End A M) := by
  obtain ⟨c, hc⟩ := (algebraMap_end_bijective_of_rank_lt (M := M) h).surjective f
  exact ⟨c, by simpa [Algebra.algebraMap_eq_smul_one] using hc.symm⟩

/-- Countable-dimension Quillen–Dixmier–Schur endomorphism theorem: if `M` is a simple
`A`-module over a `K`-algebra `A` of at most countable dimension over an uncountable algebraically
closed field `K`, then `algebraMap K (Module.End A M)` is bijective. -/
theorem algebraMap_end_bijective_of_rank_le_aleph0 [Uncountable K]
    (h : Module.rank K A ≤ Cardinal.aleph0) :
    Function.Bijective (algebraMap K (Module.End A M)) := by
  apply algebraMap_end_bijective_of_rank_lt
  calc
    Cardinal.lift.{u} (Module.rank K A) ≤ Cardinal.lift.{u} Cardinal.aleph0 :=
      Cardinal.lift_le.mpr h
    _ = Cardinal.lift.{w} Cardinal.aleph0 := by simp
    _ < Cardinal.lift.{w} #K := Cardinal.lift_lt.mpr Cardinal.aleph0_lt_mk

/-- Under the hypotheses of `algebraMap_end_bijective_of_rank_le_aleph0`, every `A`-linear
endomorphism of `M` is scalar multiplication by some `c : K`. -/
theorem exists_smul_eq_of_rank_le_aleph0 [Uncountable K]
    (h : Module.rank K A ≤ Cardinal.aleph0) (f : Module.End A M) :
    ∃ c : K, f = c • (1 : Module.End A M) := by
  obtain ⟨c, hc⟩ := (algebraMap_end_bijective_of_rank_le_aleph0 (M := M) h).surjective f
  exact ⟨c, by simpa [Algebra.algebraMap_eq_smul_one] using hc.symm⟩

end EndomorphismTheorem

end IsSimpleModule

namespace DivisionRing

/-- Base case: `algebraMap ℂ (Module.End ℂ ℂ)` is bijective for `ℂ` viewed as a simple module
over itself. -/
theorem algebraMap_bijective_complex_end :
    Function.Bijective (algebraMap ℂ (Module.End ℂ ℂ)) := by
  have : Uncountable ℂ :=
    Cardinal.aleph0_lt_mk_iff.mp (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  have hrank : Module.rank ℂ ℂ ≤ Cardinal.aleph0 := by
    rw [Module.rank_self]
    exact Cardinal.one_le_aleph0
  exact IsSimpleModule.algebraMap_end_bijective_of_rank_le_aleph0 hrank

/-- For any algebraically closed field `K`, the rational function field `RatFunc K` has `K`-rank
equal to `#K`. -/
theorem rank_ratFunc_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    Module.rank K (RatFunc K) = #K := by
  apply le_antisymm
  · refine (rank_le_card K (RatFunc K)).trans ?_
    have hinj : Function.Injective (fun f : RatFunc K ↦ (f.num, f.denom)) := by
      intro f g hfg
      have hnum : f.num = g.num := congrArg Prod.fst hfg
      have hden : f.denom = g.denom := congrArg Prod.snd hfg
      rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g, hnum, hden]
    have hpoly : #K[X] = #K := by
      rw [Cardinal.mk_congr (Polynomial.basisMonomials K).repr.toEquiv]
      rw [Cardinal.mk_finsupp_lift_of_infinite]
      simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
      exact max_eq_right (Cardinal.aleph0_le_mk K)
    calc
      #(RatFunc K) ≤ #(K[X] × K[X]) := Cardinal.mk_le_of_injective hinj
      _ = #K[X] * #K[X] := by simp
      _ = #K * #K := by rw [hpoly]
      _ = #K := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk K)
  · have hx : (RatFunc.X : RatFunc K) ∉ Set.range (algebraMap K (RatFunc K)) := by
      rintro ⟨c, hc⟩
      have htr := RatFunc.transcendental_X (K := K)
      rw [← hc] at htr
      exact htr (isAlgebraic_algebraMap c)
    exact (linearIndependent_inv_sub_algebraMap hx).cardinal_le_rank

/-- Sharpness of `rank < #K`: `RatFunc ℂ` has `ℂ`-rank equal to `#ℂ`. -/
theorem rank_ratFunc_complex : Module.rank ℂ (RatFunc ℂ) = #ℂ :=
  rank_ratFunc_of_isAlgClosed ℂ

/-- Sharpness witness for `rank < #K`: `algebraMap ℂ (RatFunc ℂ)` is not bijective. -/
theorem not_algebraMap_bijective_ratFunc_complex :
    ¬ Function.Bijective (algebraMap ℂ (RatFunc ℂ)) := by
  intro hbij
  have htr := RatFunc.transcendental_X (K := ℂ)
  obtain ⟨c, hc⟩ := hbij.surjective RatFunc.X
  rw [← hc] at htr
  exact htr (isAlgebraic_algebraMap c)

/-- Sharpness witness for `IsAlgClosed K`: `algebraMap ℝ ℂ` is not bijective. -/
theorem not_algebraMap_bijective_real_complex :
    ¬ Function.Bijective (algebraMap ℝ ℂ) := by
  intro hbij
  obtain ⟨r, hr⟩ := hbij.surjective Complex.I
  have him := congrArg Complex.im hr
  simp at him

end DivisionRing

namespace IsSimpleModule

/-- Countable-dimension witness: every `ℂ[X]`-linear endomorphism of a simple `ℂ[X]`-module is
given by multiplication by a scalar in `ℂ`. -/
theorem algebraMap_end_bijective_complex_polynomial (M : Type*)
    [AddCommGroup M] [Module ℂ M] [Module ℂ[X] M] [IsScalarTower ℂ ℂ[X] M]
    [IsSimpleModule ℂ[X] M] :
    Function.Bijective (algebraMap ℂ (Module.End ℂ[X] M)) := by
  have : Uncountable ℂ :=
    Cardinal.aleph0_lt_mk_iff.mp (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  have hrank : Module.rank ℂ ℂ[X] ≤ Cardinal.aleph0 := by
    have h := (Polynomial.basisMonomials ℂ).mk_eq_rank
    simp only [Cardinal.mk_nat, Cardinal.lift_uzero] at h
    exact h.symm.le
  exact algebraMap_end_bijective_of_rank_le_aleph0 hrank

end IsSimpleModule
