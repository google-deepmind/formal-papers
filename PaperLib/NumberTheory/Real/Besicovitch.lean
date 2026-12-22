module

public import PaperLib.NumberTheory.Divisor.SquarefreeCore
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.NumberTheory.Real.AdjoinSqrt
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Besicovitch's Linear Independence Theorem and Square-Root Span Dimension

Every injective family of square-free natural numbers has `ℚ`-linearly independent real square
roots (Besicovitch's theorem in degree `2`). Combining this with canonical square-free
decompositions over `ℕ` (`Nat.sqfreeCore`) and `ℚ` (`Rat.squarefreePart`) yields complete
`iff` criteria for the `ℚ`-linear independence of families `i ↦ √(n i)` and `i ↦ √(q i)`, an
explicit `ℚ`-basis of the span of `{√1, …, √N}` indexed by `Nat.sqfreeCoresUpTo N`, and the
exact dimension formula counting square-free integers in `{1, …, N}`.

## Main declarations

- `Real.linearIndependent_sqrt_of_squarefree`: Besicovitch's theorem for square roots of an
  injective family of square-free natural numbers.
- `Real.linearIndependent_sqrt_of_squarefree_iff`: for a square-free family `l : ι → ℕ`,
  `LinearIndependent ℚ (fun i ↦ √(l i : ℝ)) ↔ Function.Injective l`.
- `Real.linearIndependent_sqrt_natCast_iff`: `LinearIndependent ℚ (fun i ↦ √(n i : ℝ))` holds
  if and only if every `n i` is positive and `i ↦ (n i).sqfreeCore` is injective.
- `Real.linearIndependent_sqrt_ratCast_iff`: `LinearIndependent ℚ (fun i ↦ √(q i : ℝ))` holds
  if and only if every `q i` is positive and `i ↦ (q i).squarefreePart` is injective.
- `Real.exists_linearIndependent_sqrt_fin_two`,
  `Real.exists_not_linearIndependent_sqrt_pos_fin_two`: non-vacuity and non-tautology witnesses
  on `Fin 2`.
- `Real.linearIndependent_sqrt_sqfreeCoresUpTo`,
  `Real.span_sqrt_Icc_eq_span_sqrt_sqfreeCoresUpTo`: `ℚ`-linear independence and spanning
  reduction of `{√1, …, √N}` to `Nat.sqfreeCoresUpTo N`.
- `Real.basisSqrtSqfreeCoresUpTo`, `Real.basisSqrtSqfreeCoresUpTo_apply_coe`: explicit `ℚ`-basis
  of `Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ))` indexed by
  `Nat.sqfreeCoresUpTo N`.
- `Real.finrank_span_sqrt_Icc_eq_card_sqfreeCoresUpTo`,
  `Real.finrank_span_sqrt_Icc_eq_card_filter_squarefree`: exact `ℚ`-dimension of the span of
  `{√1, …, √N}` as the number of square-free integers in `{1, …, N}`.

## References

* Christian Aebi, Grant Cairns, *Equable Triangles on the Eisenstein Lattice*, arXiv:2309.04476
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-- **Besicovitch's theorem for square roots.** For any index type `ι` and any injective family
`l : ι → ℕ` of square-free natural numbers, the real square roots `i ↦ √(l i : ℝ)` are linearly
independent over `ℚ`. -/
theorem linearIndependent_sqrt_of_squarefree {ι : Type*} {l : ι → ℕ}
    (hl_inj : Function.Injective l) (hl_sq : ∀ i, Squarefree (l i)) :
    LinearIndependent ℚ (fun i : ι ↦ √(l i : ℝ)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  let S : Finset ℕ := s.biUnion (fun j ↦ (l j).primeFactors)
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact Nat.prime_of_mem_primeFactors hpj
  let f : s → S.powerset := fun j ↦
    ⟨(l j.val).primeFactors, Finset.mem_powerset.mpr fun p hp ↦
      Finset.mem_biUnion.mpr ⟨j.val, j.property, hp⟩⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h_eq
    have h_pf : (l j₁.val).primeFactors = (l j₂.val).primeFactors := Subtype.ext_iff.mp h_eq
    have h_prod : l j₁.val = l j₂.val := by
      rw [← Nat.prod_primeFactors_of_squarefree (hl_sq j₁.val), h_pf,
        Nat.prod_primeFactors_of_squarefree (hl_sq j₂.val)]
    exact Subtype.ext (hl_inj h_prod)
  have hli := (linearIndependent_sqrt_prod_powerset hS).comp f hf_inj
  rw [Fintype.linearIndependent_iff] at hli
  have hg' : ∑ j : s, g j.val • (fun T : S.powerset ↦ √(∏ q ∈ T.val, q : ℕ)) (f j) = 0 := by
    rw [← hg, ← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, Nat.prod_primeFactors_of_squarefree (hl_sq j.val)]
  exact hli (fun j ↦ g j.val) hg' ⟨i, hi⟩

/-- For a family `l : ι → ℕ` of square-free natural numbers, `i ↦ √(l i : ℝ)` is linearly
independent over `ℚ` if and only if `l` is injective. -/
theorem linearIndependent_sqrt_of_squarefree_iff {ι : Type*} {l : ι → ℕ}
    (hl_sq : ∀ i, Squarefree (l i)) :
    LinearIndependent ℚ (fun i : ι ↦ √(l i : ℝ)) ↔ Function.Injective l :=
  ⟨fun hli _ _ h ↦ hli.injective (congrArg (fun n : ℕ ↦ √(n : ℝ)) h),
    fun hinj ↦ linearIndependent_sqrt_of_squarefree hinj hl_sq⟩

/-- A family `i ↦ √(n i : ℝ)` of square roots of natural numbers is linearly independent over `ℚ`
if and only if every `n i` is positive and the square-free cores `i ↦ (n i).sqfreeCore` are
pairwise distinct. -/
theorem linearIndependent_sqrt_natCast_iff {ι : Type*} {n : ι → ℕ} :
    LinearIndependent ℚ (fun i : ι ↦ √(n i : ℝ)) ↔
      (∀ i, 0 < n i) ∧ Function.Injective (fun i ↦ PaperLib.Nat.sqfreeCore (n i)) := by
  by_cases hn : ∀ i, 0 < n i
  · let w : ι → ℚˣ := fun i ↦
      Units.mk0 (PaperLib.Nat.sqfreeRoot (n i) : ℚ)
        (Nat.cast_ne_zero.mpr (PaperLib.Nat.sqfreeRoot_pos (hn i)).ne')
    have hw : (fun i : ι ↦ √(n i : ℝ)) =
        w • fun i : ι ↦ √(PaperLib.Nat.sqfreeCore (n i) : ℝ) := by
      ext i
      change √(n i : ℝ) = w i • √(PaperLib.Nat.sqfreeCore (n i) : ℝ)
      rw [Units.smul_def, Units.val_mk0, Rat.smul_def, Rat.cast_natCast,
        PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore (n i)]
    rw [hw, LinearIndependent.units_smul_iff,
      linearIndependent_sqrt_of_squarefree_iff fun i ↦ PaperLib.Nat.squarefree_sqfreeCore (n i),
      and_iff_right hn]
  · refine iff_of_false (fun hli ↦ hn fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_) (fun h ↦ hn h.1)
    exact hli.ne_zero i (by simp [h0])

/-- A family `i ↦ √(q i : ℝ)` of real square roots of rational numbers is linearly independent
over `ℚ` if and only if every `q i` is strictly positive and `i ↦ (q i).squarefreePart` is
injective. -/
theorem linearIndependent_sqrt_ratCast_iff {ι : Type*} {q : ι → ℚ} :
    LinearIndependent ℚ (fun i : ι ↦ √(q i : ℝ)) ↔
      (∀ i, 0 < q i) ∧ Function.Injective (fun i ↦ (q i).squarefreePart) := by
  by_cases hq : ∀ i, 0 < q i
  · choose c hc hqc using fun i ↦ Rat.exists_eq_squarefreePart_mul_sq (hq i).ne'
    let a : ι → ℕ := fun i ↦ (q i).squarefreePart.natAbs
    have ha_int : ∀ i, (a i : ℤ) = (q i).squarefreePart := fun i ↦
      Int.natAbs_of_nonneg (Rat.squarefreePart_pos_iff.mpr (hq i)).le
    have ha_sq : ∀ i, Squarefree (a i) := fun i ↦
      Int.squarefree_natAbs.mpr (Rat.squarefree_squarefreePart (hq i).ne')
    let w : ι → ℚˣ := fun i ↦ Units.mk0 |c i| (abs_ne_zero.mpr (hc i))
    have hw : (fun i : ι ↦ √(q i : ℝ)) = w • fun i : ι ↦ √(a i : ℝ) := by
      ext i
      change √(q i : ℝ) = w i • √(a i : ℝ)
      have hqi : (q i : ℝ) = (|c i| : ℝ) ^ 2 * (a i : ℝ) := by
        have hcast : (q i : ℝ) = ((a i : ℤ) : ℝ) * (c i : ℝ) ^ 2 := by
          conv_lhs => rw [hqc i, ← ha_int i]
          push_cast
          rfl
        rw [hcast, Int.cast_natCast, ← sq_abs, mul_comm]
      rw [hqi, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _), Units.smul_def,
        Units.val_mk0, Rat.smul_def, Rat.cast_abs]
    have hinj : Function.Injective a ↔ Function.Injective (fun i ↦ (q i).squarefreePart) :=
      ⟨fun h _ _ hij ↦ h (Nat.cast_injective (R := ℤ) (by rwa [ha_int, ha_int])),
        fun h _ _ hij ↦ h (by dsimp only; rw [← ha_int, ← ha_int, hij])⟩
    rw [hw, LinearIndependent.units_smul_iff, linearIndependent_sqrt_of_squarefree_iff ha_sq,
      hinj, and_iff_right hq]
  · refine iff_of_false (fun hli ↦ hq fun i ↦ ?_) (fun h ↦ hq h.1)
    by_contra hle
    push Not at hle
    exact hli.ne_zero i (Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr hle))

/-- Non-vacuity witness: there exists a `Fin 2`-indexed family of natural numbers whose real
square roots are linearly independent over `ℚ` (namely `![2, 3]`). -/
theorem exists_linearIndependent_sqrt_fin_two :
    ∃ n : Fin 2 → ℕ, LinearIndependent ℚ (fun i ↦ √(n i : ℝ)) :=
  ⟨![2, 3], linearIndependent_sqrt_of_squarefree (by decide)
    (Fin.forall_fin_two.mpr ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩)⟩

/-- Non-tautology witness: there exists an injective `Fin 2`-indexed family of positive natural
numbers whose real square roots are linearly dependent over `ℚ` (namely `![2, 8]`, which share
square-free core `2`). -/
theorem exists_not_linearIndependent_sqrt_pos_fin_two :
    ∃ n : Fin 2 → ℕ,
      (∀ i, 0 < n i) ∧ Function.Injective n ∧ ¬ LinearIndependent ℚ (fun i ↦ √(n i : ℝ)) := by
  refine ⟨![2, 8], by decide, by decide, ?_⟩
  rw [linearIndependent_sqrt_natCast_iff]
  rintro ⟨_, hinj⟩
  have h0 : PaperLib.Nat.sqfreeCore (![2, 8] 0) = 2 :=
    PaperLib.Nat.sqfreeCore_of_squarefree Nat.prime_two.squarefree
  have h1 : PaperLib.Nat.sqfreeCore (![2, 8] 1) = 2 :=
    PaperLib.Nat.sqfreeCore_eq_of_sq_mul_squarefree Nat.prime_two.squarefree two_pos (by norm_num)
  exact Fin.zero_ne_one (hinj (h0.trans h1.symm))

/-- For every `N : ℕ`, the real square roots `l ↦ √(l.1 : ℝ)` indexed by
`PaperLib.Nat.sqfreeCoresUpTo N` are linearly independent over `ℚ`. -/
theorem linearIndependent_sqrt_sqfreeCoresUpTo (N : ℕ) :
    LinearIndependent ℚ (fun l : PaperLib.Nat.sqfreeCoresUpTo N ↦ √(l.val : ℝ)) :=
  linearIndependent_sqrt_of_squarefree Subtype.val_injective
    fun l ↦ PaperLib.Nat.squarefree_of_mem_sqfreeCoresUpTo l.property

/-- The `ℚ`-span in `ℝ` of `{√1, …, √N}` coincides with the `ℚ`-span of `{√l | l ∈ C(N)}` over
`l : PaperLib.Nat.sqfreeCoresUpTo N`. -/
theorem span_sqrt_Icc_eq_span_sqrt_sqfreeCoresUpTo (N : ℕ) :
    Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ)) =
      Submodule.span ℚ (Set.range (fun l : PaperLib.Nat.sqfreeCoresUpTo N ↦ √(l.val : ℝ))) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    dsimp only
    rw [PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore n,
      ← Rat.cast_natCast, ← Rat.smul_def]
    exact Submodule.smul_mem _ (PaperLib.Nat.sqfreeRoot n : ℚ) (Submodule.subset_span
      ⟨⟨PaperLib.Nat.sqfreeCore n,
        PaperLib.Nat.sqfreeCore_mem_sqfreeCoresUpTo (Finset.mem_coe.mp hn)⟩, rfl⟩)
  · refine Submodule.span_mono ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨l.val, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨PaperLib.Nat.pos_of_mem_sqfreeCoresUpTo l.property,
        PaperLib.Nat.le_of_mem_sqfreeCoresUpTo l.property⟩), rfl⟩

/-- Canonical `ℚ`-basis of the span of `{√1, …, √N}` in `ℝ`, indexed by
`PaperLib.Nat.sqfreeCoresUpTo N`. -/
noncomputable def basisSqrtSqfreeCoresUpTo (N : ℕ) :
    Module.Basis (PaperLib.Nat.sqfreeCoresUpTo N) ℚ
      (Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ))) :=
  (Module.Basis.span (linearIndependent_sqrt_sqfreeCoresUpTo N)).map
    (LinearEquiv.ofEq _ _ (span_sqrt_Icc_eq_span_sqrt_sqfreeCoresUpTo N).symm)

/-- Coercion to `ℝ` of the `l`-th basis vector of `Real.basisSqrtSqfreeCoresUpTo N` is
`√(l.1 : ℝ)`. -/
@[simp]
theorem basisSqrtSqfreeCoresUpTo_apply_coe (N : ℕ) (l : PaperLib.Nat.sqfreeCoresUpTo N) :
    ((basisSqrtSqfreeCoresUpTo N l :
      Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ))) : ℝ) =
      √(l.val : ℝ) := by
  simp [basisSqrtSqfreeCoresUpTo]

/-- The `ℚ`-dimension (`Module.finrank`) of the span of `{√1, …, √N}` equals the cardinality of
`PaperLib.Nat.sqfreeCoresUpTo N`. -/
theorem finrank_span_sqrt_Icc_eq_card_sqfreeCoresUpTo (N : ℕ) :
    Module.finrank ℚ
      (Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ))) =
      (PaperLib.Nat.sqfreeCoresUpTo N).card :=
  Module.finrank_eq_card_finset_basis (basisSqrtSqfreeCoresUpTo N)

/-- The `ℚ`-dimension (`Module.finrank`) of the span of `{√1, …, √N}` equals the number of
square-free integers in `{1, …, N}`. -/
theorem finrank_span_sqrt_Icc_eq_card_filter_squarefree (N : ℕ) :
    Module.finrank ℚ
      (Submodule.span ℚ ((fun n : ℕ ↦ √(n : ℝ)) '' (Finset.Icc 1 N : Set ℕ))) =
      ((Finset.Icc 1 N).filter Squarefree).card := by
  rw [finrank_span_sqrt_Icc_eq_card_sqfreeCoresUpTo,
    PaperLib.Nat.sqfreeCoresUpTo_eq_filter_squarefree]

end Real
