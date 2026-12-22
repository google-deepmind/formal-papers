module

public import PaperLib.Combinatorics.OrthogonalArray.Strength
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Vandermonde

/-!
# `t`-Wise Linear Independence, Bose's Rowspace Duality, and Parity Orthogonal Arrays

Algebraic theory of linear orthogonal arrays over finite fields: `t`-wise linear independence of
indexed vector families `IsTIndependent` with monotonicity, equivalence transport, and explicit
characterizations at strengths `0, 1, 2, 3`; rowspace evaluation arrays `Matrix.rowspaceEval` and
Bose's duality equivalence between `IsStrengthOA t G.rowspaceEval` and `t`-wise linear
independence of `G.col`; full-row-rank codewords, projective Vandermonde `OA(q^m, n, q, t)` arrays,
and projective-ray `2`-independent extension and `OA(q^M, k, q, 2)` existence; and systematic
generators `[I_m | K]`, orthogonal-complement check partners `[-Kᵀ | I_r]`, odd-weight
`3`-independent binary families, and even/odd-parity `OA(2^(n-1), n, 2, 3)` arrays.

## Main declarations

- `IsTIndependent`, `isTIndependent_iff`, `isTIndependent_iff_card`, `IsTIndependent.mono`,
  `IsTIndependent.comp_embedding`, `IsTIndependent.map_linearEquiv`, `isTIndependent_zero`,
  `isTIndependent_one_iff`, `isTIndependent_two_iff`, `isTIndependent_three_zmod_two_iff`.
- `Matrix.rowspaceEval`, `Matrix.isStrengthOA_rowspaceEval_iff_isTIndependent_col`,
  `Matrix.linearIndependent_row_iff_rank_eq_card`, `Matrix.rowspaceEquiv`,
  `Matrix.isStrengthOA_range_vecMulLinear_iff`, `IsTIndependent.existsOA_pow`,
  `existsOA_pow_of_isPrimePow_of_le_succ`.
- `OrthogonalArray.exists_isTIndependent_two_extension_of_ne_zero`,
  `IsTIndependent.exists_extension_two`, `OrthogonalArray.exists_isTIndependent_two_projectiveRays`,
  `existsOA_pow_two_of_field`, `existsOA_pow_two_of_isPrimePow`.
- `OrthogonalArray.systematicGen`, `OrthogonalArray.systematicCheck`,
  `OrthogonalArray.isStrengthOA_two_rowspaceEval_systematicGen_iff`,
  `OrthogonalArray.isStrengthOA_two_rowspaceEval_systematicGen_zmod_two_iff`,
  `OrthogonalArray.exists_vecMul_systematicGen_iff_mulVec_systematicCheck_eq_zero`,
  `OrthogonalArray.isStrengthOA_two_rowspaceEval_systematicCheck_iff`.
- `IsTIndependent.of_linearMap_eq_one_zmod_two`,
  `OrthogonalArray.isTIndependent_three_of_odd_weight`,
  `OrthogonalArray.isStrengthOA_three_evenWeight`,
  `OrthogonalArray.isStrengthOA_three_oddWeight`, `existsOA_two_pow_pred_three_iff`.

## References

* Fahim Rahim, Nicholas J. Cavenagh, *Row-column factorial designs with strength at least 2*,
  arXiv:2207.02397 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrthogonalArray

/-! ### `t`-wise linear independence (`IsTIndependent`) -/

/-- An indexed family `v : C → M` in an `R`-module `M` is `t`-wise linearly independent over `R`
when `Nonempty (Fin t ↪ C)` and every `t`-tuple `v ∘ e` (`e : Fin t ↪ C`) is linearly
independent. -/
def IsTIndependent (R : Type*) [Semiring R] {M C : Type*} [AddCommMonoid M] [Module R M]
    (t : ℕ) (v : C → M) : Prop :=
  Nonempty (Fin t ↪ C) ∧ ∀ e : Fin t ↪ C, LinearIndependent R (v ∘ e)

lemma isTIndependent_def (R : Type*) [Semiring R] {M C : Type*} [AddCommMonoid M] [Module R M]
    (t : ℕ) (v : C → M) :
    IsTIndependent R t v =
      (Nonempty (Fin t ↪ C) ∧ ∀ e : Fin t ↪ C, LinearIndependent R (v ∘ e)) := rfl

/-- Every vector family is `0`-independent over any semiring `R`. -/
theorem isTIndependent_zero (R : Type*) [Semiring R] {M C : Type*} [AddCommMonoid M] [Module R M]
    (v : C → M) : IsTIndependent R 0 v :=
  ⟨⟨⟨Fin.elim0, fun x ↦ Fin.elim0 x⟩⟩, fun _ ↦ linearIndependent_empty_type⟩

section TIndependentDefs
variable {R M M' C C' : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R M']

@[simp, grind =]
lemma isTIndependent_iff {t : ℕ} {v : C → M} :
    IsTIndependent R t v ↔
      Nonempty (Fin t ↪ C) ∧ ∀ e : Fin t ↪ C, LinearIndependent R (v ∘ e) := Iff.rfl

/-- Any `t`-independent family admits an embedding `Fin t ↪ C`. -/
theorem IsTIndependent.nonempty_embedding {t : ℕ} {v : C → M} (h : IsTIndependent R t v) :
    Nonempty (Fin t ↪ C) := h.1

/-- Every `t`-element subfamily `v ∘ e` of a `t`-independent family is `R`-linearly independent. -/
theorem IsTIndependent.linearIndependent_comp {t : ℕ} {v : C → M}
    (h : IsTIndependent R t v) (e : Fin t ↪ C) : LinearIndependent R (v ∘ e) := h.2 e

/-- Over a finite index type `C`, `IsTIndependent R t v` implies `t ≤ Fintype.card C`. -/
theorem IsTIndependent.le_card [Fintype C] {t : ℕ} {v : C → M} (h : IsTIndependent R t v) :
    t ≤ Fintype.card C := by
  obtain ⟨e⟩ := h.nonempty_embedding; simpa using Fintype.card_le_of_embedding e

/-- Finite-index characterization of `IsTIndependent` using `t ≤ Fintype.card C`. -/
theorem isTIndependent_iff_card [Fintype C] {t : ℕ} {v : C → M} :
    IsTIndependent R t v ↔
      t ≤ Fintype.card C ∧ ∀ e : Fin t ↪ C, LinearIndependent R (v ∘ e) :=
  ⟨fun h ↦ ⟨h.le_card, h.2⟩, fun ⟨ht, hv⟩ ↦
    ⟨⟨(Fin.castLEEmb ht).trans (Fintype.equivFin C).symm.toEmbedding⟩, hv⟩⟩
end TIndependentDefs
end OrthogonalArray

section LinearIndependentBridge
variable {R M C : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
/-- Every linearly independent family `v : C → M` with `Nonempty (Fin t ↪ C)` is `t`-independent. -/
theorem LinearIndependent.isTIndependent {t : ℕ} {v : C → M}
    (hv : LinearIndependent R v) (hne : Nonempty (Fin t ↪ C)) :
    OrthogonalArray.IsTIndependent R t v :=
  ⟨hne, fun e ↦ hv.comp e e.injective⟩

/-- Over finite `C`, a linearly independent family `v` is `t`-independent for all `t ≤ |C|`. -/
theorem LinearIndependent.isTIndependent_of_le_card [Fintype C] {t : ℕ} {v : C → M}
    (hv : LinearIndependent R v) (ht : t ≤ Fintype.card C) :
    OrthogonalArray.IsTIndependent R t v :=
  OrthogonalArray.isTIndependent_iff_card.mpr ⟨ht, fun e ↦ hv.comp e e.injective⟩
end LinearIndependentBridge

namespace OrthogonalArray
section TIndependentDefs
variable {R M M' C C' : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R M']
/-- Over finite `C`, `|C|`-independence is equivalent to full `R`-linear independence. -/
theorem isTIndependent_card_iff [Fintype C] {v : C → M} :
    IsTIndependent R (Fintype.card C) v ↔ LinearIndependent R v := by
  refine ⟨fun h ↦ ?_, fun hv ↦ hv.isTIndependent_of_le_card le_rfl⟩
  let σ : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  have hcomp := (h.linearIndependent_comp σ.toEmbedding).comp σ.symm σ.symm.injective
  have heq : (v ∘ σ.toEmbedding) ∘ σ.symm = v := by ext c; simp [σ]
  rwa [heq] at hcomp

/-- One-step downward monotonicity of `t`-independence from `t + 1` to `t`. -/
theorem IsTIndependent.of_succ {t : ℕ} {v : C → M}
    (h : IsTIndependent R (t + 1) v) : IsTIndependent R t v := by
  classical
  obtain ⟨e₀⟩ := h.nonempty_embedding
  refine ⟨⟨Fin.castSuccEmb.trans e₀⟩, fun e ↦ ?_⟩
  have hlt : (Finset.univ.map e).card < (Finset.univ.map e₀).card := by simp
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hne : ∀ j : Fin t, e j ≠ c₀ := fun j hj ↦
    hc₀ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
  let e' : Fin (t + 1) ↪ C := ⟨Fin.cons (α := fun _ ↦ C) c₀ e, by
    intro x y; refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
    exacts [fun _ ↦ rfl, fun j hj ↦ (hne j hj.symm).elim, fun i hi ↦ (hne i hi).elim,
      fun i j hij ↦ congrArg Fin.succ (e.injective hij)]⟩
  exact (h.linearIndependent_comp e').comp Fin.succ (Fin.succ_injective t)

/-- Downward monotonicity: `t' ≤ t` preserves `IsTIndependent` from `t` to `t'`. -/
theorem IsTIndependent.mono {t' t : ℕ} {v : C → M}
    (h : IsTIndependent R t v) (ht' : t' ≤ t) : IsTIndependent R t' v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht'; subst hd; clear ht'
  induction d with | zero => exact h | succ _ ih => exact ih h.of_succ

/-- Precomposing along `f : C' ↪ C` preserves `t`-independence when `t ≤ Fintype.card C'`. -/
theorem IsTIndependent.comp_embedding [Fintype C'] {t : ℕ} {v : C → M}
    (h : IsTIndependent R t v) (f : C' ↪ C) (ht : t ≤ Fintype.card C') :
    IsTIndependent R t (v ∘ f) :=
  isTIndependent_iff_card.mpr ⟨ht, fun e' ↦ h.linearIndependent_comp (e'.trans f)⟩

/-- Reindexing along `σ : C' ≃ C` preserves `IsTIndependent R t`. -/
theorem IsTIndependent.comp_equiv {t : ℕ} {v : C → M}
    (h : IsTIndependent R t v) (σ : C' ≃ C) : IsTIndependent R t (v ∘ σ) := by
  obtain ⟨e₀⟩ := h.nonempty_embedding
  exact ⟨⟨e₀.trans σ.symm.toEmbedding⟩, fun e' ↦ h.linearIndependent_comp (e'.trans σ.toEmbedding)⟩

/-- Equivalence invariance of `IsTIndependent` under index bijection `σ : C' ≃ C`. -/
theorem isTIndependent_comp_equiv_iff {t : ℕ} {v : C → M} (σ : C' ≃ C) :
    IsTIndependent R t (v ∘ σ) ↔ IsTIndependent R t v :=
  ⟨fun h ↦ by
    have h' := h.comp_equiv σ.symm
    have heq : (v ∘ σ) ∘ σ.symm = v := by ext c; simp
    rwa [heq] at h', fun h ↦ h.comp_equiv σ⟩

/-- Transporting a `t`-independent family along a linear equivalence `φ : M ≃ₗ[R] M'`. -/
theorem IsTIndependent.map_linearEquiv {t : ℕ} {v : C → M}
    (h : IsTIndependent R t v) (φ : M ≃ₗ[R] M') : IsTIndependent R t (φ ∘ v) :=
  ⟨h.nonempty_embedding, fun e ↦ linearIndependent_iff'ₛ.mpr fun s f g hfg ↦
    linearIndependent_iff'ₛ.mp (h.linearIndependent_comp e) s f g <| φ.injective <| by
      simpa only [map_sum, map_smul, Function.comp_apply] using hfg⟩

/-- `IsTIndependent` is invariant under postcomposition with `φ : M ≃ₗ[R] M'`. -/
theorem isTIndependent_map_linearEquiv_iff {t : ℕ} {v : C → M} (φ : M ≃ₗ[R] M') :
    IsTIndependent R t (φ ∘ v) ↔ IsTIndependent R t v :=
  ⟨fun h ↦ by
    have h' := h.map_linearEquiv φ.symm
    have heq : ⇑φ.symm ∘ (⇑φ ∘ v) = v := by ext c; simp
    rwa [heq] at h', fun h ↦ h.map_linearEquiv φ⟩

end TIndependentDefs

/-! ### Explicit characterizations of `IsTIndependent` at strengths `1`, `2`, and `3` -/

section TIndependentLowStrength

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Over a nontrivial ring `R` and `[NoZeroSMulDivisors R M]`, `1`-independence on finite `C` is
equivalent to `1 ≤ |C|` and nonvanishing of all vectors. -/
theorem isTIndependent_one_iff {R M C : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M] [Fintype C] {v : C → M} :
    IsTIndependent R 1 v ↔ 1 ≤ Fintype.card C ∧ ∀ c : C, v c ≠ 0 := by
  rw [isTIndependent_iff_card]
  refine and_congr_right fun _ ↦ ⟨fun h c ↦ ?_, fun hv e ↦ ?_⟩
  · let e : Fin 1 ↪ C := ⟨fun _ ↦ c, fun x y _ ↦ Subsingleton.elim x y⟩
    exact (h e).ne_zero 0
  · rw [linearIndependent_iff]; intro l hl; rw [Finsupp.linearCombination_unique] at hl
    have hl0 : l 0 = 0 := (eq_zero_or_eq_zero_of_smul_eq_zero hl).resolve_right (hv (e 0))
    exact Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, hl0, zero_apply]

/-- Over a division ring `F`, `2`-independence on finite `C` holds iff `2 ≤ |C|`, all vectors are
nonzero, and no two distinct indices are scalar multiples of one another. -/
theorem isTIndependent_two_iff {F M C : Type*} [DivisionRing F] [AddCommGroup M] [Module F M]
    [Fintype C] {v : C → M} :
    IsTIndependent F 2 v ↔
      2 ≤ Fintype.card C ∧ (∀ c : C, v c ≠ 0) ∧
        ∀ c₁ c₂ : C, c₁ ≠ c₂ → ¬ ∃ a : F, a • v c₁ = v c₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 : IsTIndependent F 1 v := h.mono (by decide)
    refine ⟨h.le_card, (isTIndependent_one_iff.mp h1).2, fun c₁ c₂ hne ⟨a, ha⟩ ↦ ?_⟩
    let e : Fin 2 ↪ C := ⟨![c₂, c₁], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
    exact ((linearIndependent_fin2 (K := F) (f := v ∘ e)).mp (h.linearIndependent_comp e)).2 a ha
  · rintro ⟨hC, hv0, hscal⟩
    refine isTIndependent_iff_card.mpr ⟨hC, fun e ↦ linearIndependent_fin2.mpr ⟨hv0 (e 1), ?_⟩⟩
    exact fun a ha ↦ hscal (e 1) (e 0) (e.injective.ne (by decide)) ⟨a, ha⟩

/-- Over `ZMod 2`, `2`-independence on finite `C` holds iff `2 ≤ |C|`, all vectors are nonzero,
and `v` is injective. -/
theorem isTIndependent_two_zmod_two_iff {M C : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Fintype C] {v : C → M} :
    IsTIndependent (ZMod 2) 2 v ↔
      2 ≤ Fintype.card C ∧ (∀ c : C, v c ≠ 0) ∧ Function.Injective v := by
  rw [isTIndependent_two_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hv0 ↦ ⟨fun hscal c₁ c₂ heq ↦ ?_, ?_⟩
  · by_contra hne; exact hscal c₁ c₂ hne ⟨1, by simpa using heq⟩
  · rintro hinj c₁ c₂ hne ⟨a, ha⟩
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · simp only [zero_smul] at ha; exact hv0 c₂ ha.symm
    · simp only [one_smul] at ha; exact hne (hinj ha)

/-- Over `ZMod 2`, `3`-independence on finite `C` holds iff `3 ≤ |C|`, all vectors are nonzero,
`v` is injective, and no three pairwise distinct vectors sum to `0`. -/
theorem isTIndependent_three_zmod_two_iff {M C : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Fintype C] {v : C → M} :
    IsTIndependent (ZMod 2) 3 v ↔
      3 ≤ Fintype.card C ∧ (∀ c : C, v c ≠ 0) ∧ Function.Injective v ∧
        ∀ c₁ c₂ c₃ : C, c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ → v c₁ + v c₂ + v c₃ ≠ 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h2 := isTIndependent_two_zmod_two_iff.mp (h.mono (by decide))
    refine ⟨h.le_card, h2.2.1, h2.2.2, fun c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ hsum ↦ ?_⟩
    let e : Fin 3 ↪ C :=
      ⟨![c₁, c₂, c₃], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
    have hli := linearIndependent_iff'.mp (h.linearIndependent_comp e)
      Finset.univ (fun _ ↦ (1 : ZMod 2))
    have hcomb : ∑ j : Fin 3, (1 : ZMod 2) • (v ∘ e) j = 0 := by
      rw [Fin.sum_univ_three]; simp only [Function.comp_apply, one_smul]; exact hsum
    exact one_ne_zero (hli hcomb 0 (Finset.mem_univ 0))
  · rintro ⟨hC, hv0, hinj, hsum3⟩
    refine isTIndependent_iff_card.mpr ⟨hC, fun e ↦ linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_⟩
    classical
    let f : Fin 3 → ZMod 2 := fun k ↦ if k ∈ s then g k else 0
    have hf : f 0 • v (e 0) + f 1 • v (e 1) + f 2 • v (e 2) = 0 := by
      rw [← Fin.sum_univ_three fun k ↦ f k • v (e k)]
      have hsub : ∑ k : Fin 3, f k • v (e k) = ∑ k ∈ s, g k • v (e k) := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · exact Finset.sum_congr rfl fun k hk ↦ by simp [f, hk]
        · intro k _ hks; simp [f, hks]
      exact hsub.trans hg
    have hpair : ∀ (i k : Fin 3), i ≠ k → v (e i) + v (e k) ≠ 0 := fun i k hik h0 ↦ by
      have heq : v (e i) = v (e k) := by
        calc v (e i) = v (e i) + (v (e i) + v (e k)) := by rw [h0, add_zero]
          _ = (v (e i) + v (e i)) + v (e k) := (add_assoc _ _ _).symm
          _ = v (e k) := by rw [ZModModule.add_self, zero_add]
      exact hik (e.injective (hinj heq))
    have hf_zero : f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 := by
      rcases zmod_two_eq_zero_or_one (f 0) with h0 | h0 <;>
        rcases zmod_two_eq_zero_or_one (f 1) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one (f 2) with h2 | h2
      · exact ⟨h0, h1, h2⟩
      · rw [h0, h1, h2, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hf
        exact (hv0 _ hf).elim
      · rw [h0, h1, h2, zero_smul, one_smul, zero_smul, zero_add, add_zero] at hf
        exact (hv0 _ hf).elim
      · rw [h0, h1, h2, zero_smul, one_smul, one_smul, zero_add] at hf
        exact (hpair 1 2 (by decide) hf).elim
      · rw [h0, h1, h2, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hf
        exact (hv0 _ hf).elim
      · rw [h0, h1, h2, one_smul, zero_smul, one_smul, add_zero] at hf
        exact (hpair 0 2 (by decide) hf).elim
      · rw [h0, h1, h2, one_smul, one_smul, zero_smul, add_zero] at hf
        exact (hpair 0 1 (by decide) hf).elim
      · rw [h0, h1, h2, one_smul, one_smul, one_smul] at hf
        exact (hsum3 _ _ _ (e.injective.ne (by decide)) (e.injective.ne (by decide))
          (e.injective.ne (by decide)) hf).elim
    have hfj : f j = 0 := by fin_cases j; exacts [hf_zero.1, hf_zero.2.1, hf_zero.2.2]
    simpa [f, hj] using hfj
end TIndependentLowStrength
end OrthogonalArray

/-! ### Rowspace evaluation arrays (`Matrix.rowspaceEval`) and Bose's duality criterion -/

namespace Matrix
open OrthogonalArray

section RowspaceEval
variable {I C R : Type*} [Fintype I] [Semiring R]

/-- Rowspace evaluation array `G.rowspaceEval : (I → R) → C → R`, `(x, c) ↦ (x ᵥ* G) c`. -/
def rowspaceEval (G : Matrix I C R) : (I → R) → C → R := fun x c ↦ Matrix.vecMul x G c

lemma rowspaceEval_def (G : Matrix I C R) :
    G.rowspaceEval = fun x c ↦ Matrix.vecMul x G c := rfl

@[simp, grind =]
lemma rowspaceEval_apply (G : Matrix I C R) (x : I → R) (c : C) :
    G.rowspaceEval x c = Matrix.vecMul x G c := rfl

/-- Evaluating `G.rowspaceEval` at `0 : I → R` gives `0` in every column. -/
theorem rowspaceEval_zero (G : Matrix I C R) (c : C) : G.rowspaceEval 0 c = 0 := by simp

/-- `G.rowspaceEval` is injective on `I → R` iff the rows of `G` are `R`-linearly independent. -/
theorem injective_rowspaceEval_iff (G : Matrix I C R) :
    Function.Injective G.rowspaceEval ↔ LinearIndependent R G.row :=
  Matrix.vecMul_injective_iff

end RowspaceEval

section BoseDuality
variable {F I C : Type*} [Field F]

/-- Bose's Linear Duality Criterion: for `G : Matrix I C F` over a finite field `F`,
`G.rowspaceEval` has strength `t` if and only if `G.col` is `t`-independent over `F`. -/
theorem isStrengthOA_rowspaceEval_iff_isTIndependent_col
    [Fintype F] [Fintype I] [Fintype (I → F)] [Fintype C] {t : ℕ} (G : Matrix I C F) :
    IsStrengthOA t G.rowspaceEval ↔ IsTIndependent F t G.col := by
  rw [isStrengthOA_iff, isTIndependent_iff_card]
  have hR : 0 < Fintype.card (I → F) := Fintype.card_pos
  have hF : 0 < Fintype.card F := Fintype.card_pos
  refine ⟨fun ⟨_, _, ht, hfib⟩ ↦ ⟨ht, fun e ↦ ?_⟩, fun ⟨ht, hcol⟩ ↦ ⟨hR, hF, ht, fun e w ↦ ?_⟩⟩
  · have hA : IsStrengthOA t G.rowspaceEval := ⟨hR, hF, ht, hfib⟩
    have hsurj : Function.Surjective (G.submatrix id e).vecMul := fun w ↦ by
      obtain ⟨x, hx⟩ := hA.surjective_subtuple e w
      exact ⟨x, funext fun j ↦ by simpa [Matrix.vecMul, dotProduct] using hx.symm ▸ rfl⟩
    have hrk : (G.submatrix id e).rank = Fintype.card (Fin t) :=
      (Matrix.vecMul_surjective_iff_rank_eq_card (M := G.submatrix id e)).mp hsurj
    rw [← finrank_span_range_col] at hrk
    have hcol_eq : (G.submatrix id e).col = G.col ∘ e := rfl
    rw [hcol_eq] at hrk
    exact linearIndependent_iff_card_eq_finrank_span.mpr hrk.symm
  · have hcol_eq : (G.submatrix id e).col = G.col ∘ e := rfl
    have hli : LinearIndependent F (G.submatrix id e).col := hcol_eq ▸ hcol e
    have hsurj : Function.Surjective (G.submatrix id e).vecMul := hli.vecMul_surjective
    have hconst : ∀ u : Fin t → F,
        OrthogonalArray.subtupleFiberCount G.rowspaceEval e u =
          OrthogonalArray.subtupleFiberCount G.rowspaceEval e 0 := fun u ↦ by
      obtain ⟨x₀, hx₀⟩ := hsurj u
      have hx₀' : ∀ j : Fin t, (x₀ ᵥ* G) (e j) = u j := fun j ↦ by
        simpa [Matrix.vecMul, dotProduct] using congrFun hx₀ j
      rw [OrthogonalArray.subtupleFiberCount_def, OrthogonalArray.subtupleFiberCount_def]
      exact Nat.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x - x₀, fun j ↦ by
            simp only [rowspaceEval_apply, sub_vecMul, Pi.sub_apply, Pi.zero_apply]
            rw [← rowspaceEval_apply, hx j, hx₀' j, sub_self]⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z + x₀, fun j ↦ by
            simp only [rowspaceEval_apply, add_vecMul, Pi.add_apply]
            have hz' : (z ᵥ* G) (e j) = 0 := hz j
            rw [hz', hx₀' j, zero_add]⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (sub_add_cancel x x₀)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (add_sub_cancel_right z x₀) }
    have hsum := OrthogonalArray.sum_subtupleFiberCount G.rowspaceEval e
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul] at hsum
    rw [hconst w, mul_comm, hsum]

/-- Over a field `F`, `LinearIndependent F G.row` holds iff `G.rank = Fintype.card I`. -/
theorem linearIndependent_row_iff_rank_eq_card [Fintype I] [Finite C] (G : Matrix I C F) :
    LinearIndependent F G.row ↔ G.rank = Fintype.card I := by
  refine ⟨LinearIndependent.rank_matrix, fun hrk ↦ ?_⟩
  rw [← G.finrank_span_range_row] at hrk
  exact linearIndependent_iff_card_eq_finrank_span.mpr hrk.symm

/-- Linear equivalence `(I → R) ≃ₗ[R] LinearMap.range G.vecMulLinear` when `G.row` is linearly
independent. -/
noncomputable def rowspaceEquiv {I C R : Type*} [Ring R] [Fintype I] {G : Matrix I C R}
    (hG : LinearIndependent R G.row) : (I → R) ≃ₗ[R] LinearMap.range G.vecMulLinear :=
  LinearEquiv.ofInjective G.vecMulLinear (Matrix.vecMul_injective_iff.mpr hG)

@[simp, grind =]
lemma coe_rowspaceEquiv_apply {I C R : Type*} [Ring R] [Fintype I] {G : Matrix I C R}
    (hG : LinearIndependent R G.row) (x : I → R) :
    (G.rowspaceEquiv hG x : C → R) = G.vecMul x := rfl

/-- When `G : Matrix I C F` has linearly independent rows, `LinearMap.range G.vecMulLinear` has
cardinality `|F| ^ |I|`. -/
theorem card_range_vecMulLinear_of_linearIndependent_row [Fintype F] [Fintype I]
    {G : Matrix I C F} (hG : LinearIndependent F G.row) :
    Nat.card (LinearMap.range G.vecMulLinear) = Fintype.card F ^ Fintype.card I := by
  classical
  rw [← Nat.card_congr (G.rowspaceEquiv hG).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl F)),
    Fintype.card_fun, Fintype.card_fin]

/-- When `G : Matrix I C F` has linearly independent rows, the codeword inclusion array on
`LinearMap.range G.vecMulLinear` has strength `t` iff `G.col` is `t`-independent. -/
theorem isStrengthOA_range_vecMulLinear_iff [Fintype F] [Fintype I] [Fintype C]
    {t : ℕ} {G : Matrix I C F} [Fintype (LinearMap.range G.vecMulLinear)]
    (hG : LinearIndependent F G.row) :
    IsStrengthOA t (fun (u : LinearMap.range G.vecMulLinear) (c : C) ↦ u.val c) ↔
      IsTIndependent F t G.col := by
  classical
  rw [← isStrengthOA_comp_row_equiv_iff (G.rowspaceEquiv hG).toEquiv]
  exact G.isStrengthOA_rowspaceEval_iff_isTIndependent_col

end BoseDuality

end Matrix

namespace OrthogonalArray

/-! ### `ExistsOA` corollaries, projective Vandermonde arrays, and projective-ray extensions -/

section LinearExistence

/-- Any `t`-independent family `v : C → (I → F)` over a finite field `F` yields
`ExistsOA (|F| ^ |I|) |C| |F| t`. -/
theorem IsTIndependent.existsOA_pow {F I C : Type*} [Field F] [Fintype F] [Fintype I] [Fintype C]
    {t : ℕ} {v : C → I → F} (h : IsTIndependent F t v) :
    ExistsOA (Fintype.card F ^ Fintype.card I) (Fintype.card C) (Fintype.card F) t := by
  classical
  let G : Matrix I C F := Matrix.of fun i c ↦ v c i
  have hOA : IsStrengthOA t G.rowspaceEval :=
    (G.isStrengthOA_rowspaceEval_iff_isTIndependent_col).mpr h
  exact hOA.existsOA_of_card_eq
    (by rw [Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl F)),
          Fintype.card_fun, Fintype.card_fin]) rfl rfl

/-- Cardinality-parameterized version of `IsTIndependent.existsOA_pow`. -/
theorem IsTIndependent.existsOA_pow_of_card_eq {F I C : Type*} [Field F] [Fintype F]
    [Fintype I] [Fintype C] {q m n t : ℕ} {v : C → I → F} (h : IsTIndependent F t v)
    (hF : Fintype.card F = q) (hI : Fintype.card I = m) (hC : Fintype.card C = n) :
    ExistsOA (q ^ m) n q t := by subst hF hI hC; exact h.existsOA_pow

/-- Bush's projective Vandermonde construction: for `IsPrimePow q`, `t ≤ m`, `t ≤ n`, and
`n ≤ q + 1`, there exists an orthogonal array `OA(q^m, n, q, t)`. -/
theorem existsOA_pow_of_isPrimePow_of_le_succ {q m n t : ℕ}
    (hq : IsPrimePow q) (htm : t ≤ m) (htn : t ≤ n) (hn : n ≤ q + 1) :
    ExistsOA (q ^ m) n q t := by
  have hq_pos : 0 < q := hq.pos
  rcases eq_or_ne t 0 with rfl | ht0
  · exact existsOA_zero_iff.mpr ⟨Nat.pos_of_ne_zero (pow_ne_zero m hq_pos.ne'), hq_pos⟩
  · rw [isPrimePow_nat_iff] at hq; obtain ⟨p, r, hp, hr, hpr⟩ := hq
    have : Fact p.Prime := ⟨hp⟩
    let K := GaloisField p r
    have : Fintype K := Fintype.ofFinite K
    have hKcard : Fintype.card K = q := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne', hpr]
    let u₁ : Option K → K := fun o ↦ o.elim 1 id
    let u₂ : Option K → K := fun o ↦ o.elim 0 fun _ ↦ 1
    let G : Matrix (Fin t) (Option K) K := (Matrix.rectVandermonde u₁ u₂ t).transpose
    have hcol : IsTIndependent K t G.col := by
      refine isTIndependent_iff_card.mpr ⟨by rw [Fintype.card_option, hKcard]; omega, fun e ↦ ?_⟩
      let M : Matrix (Fin t) (Fin t) K := Matrix.projVandermonde (u₁ ∘ e) (u₂ ∘ e)
      have hdet : M.det ≠ 0 := by
        rw [Matrix.det_projVandermonde, Finset.prod_ne_zero_iff]; intro i _
        rw [Finset.prod_ne_zero_iff]; intro j hij
        have hne : e i ≠ e j := e.injective.ne (Finset.mem_Ioi.mp hij).ne
        rcases hi : e i with _ | a <;> rcases hj : e j with _ | b
        · exact (hne (hi.trans hj.symm)).elim
        · simp [u₁, u₂, hi, hj]
        · simp [u₁, u₂, hi, hj]
        · simpa [u₁, u₂, hi, hj] using sub_ne_zero.mpr fun hba ↦ hne (by rw [hi, hj, hba])
      have hsub : G.col ∘ e = M.row := by
        ext j i; simp [G, M, Matrix.projVandermonde_apply, Matrix.rectVandermonde_apply]
      rw [hsub]
      exact Matrix.linearIndependent_rows_of_isUnit
        ((Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit)
    have hbase : ExistsOA (q ^ t) (q + 1) q t :=
      hcol.existsOA_pow_of_card_eq hKcard (Fintype.card_fin t)
        (by rw [Fintype.card_option, hKcard])
    have hpow : q ^ (m - t) * q ^ t = q ^ m := by rw [← pow_add, Nat.sub_add_cancel htm]
    exact hpow ▸ (hbase.mono_degree htn hn).mul_rows (Nat.one_le_pow _ _ hq_pos)
end LinearExistence

section ProjectiveRays
private lemma two_le_geom_div {q M : ℕ} (hq : 2 ≤ q) (hM : 2 ≤ M) :
    2 ≤ (q ^ M - 1) / (q - 1) := by
  have hpow : q ^ 2 ≤ q ^ M := Nat.pow_le_pow_right (by omega) hM
  obtain ⟨u, rfl⟩ : ∃ u, q = u + 2 := ⟨q - 2, by omega⟩
  have hsq : 2 * (u + 1) + 1 ≤ (u + 2) ^ 2 := by nlinarith
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- For `2 ≤ M` over a finite field `F`, `2 ≤ (|F|^M - 1) / (|F| - 1)`. -/
theorem two_le_projectiveRayCount (F : Type*) [Field F] [Fintype F] {M : ℕ} (hM : 2 ≤ M) :
    2 ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1) :=
  two_le_geom_div Fintype.one_lt_card hM

/-- Any family `D : Fin d → (Fin M → F)` of nonzero pairwise non-collinear vectors extends to
`W : Fin k → (Fin M → F)` with `IsTIndependent F 2 W` when `d ≤ k`, `2 ≤ k`, and
`k ≤ (|F|^M - 1) / (|F| - 1)`. -/
theorem exists_isTIndependent_two_extension_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {M d k : ℕ} (hd : d ≤ k) (hk2 : 2 ≤ k)
    (hk : k ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) {D : Fin d → Fin M → F}
    (hD0 : ∀ i : Fin d, D i ≠ 0)
    (hDscal : ∀ i j : Fin d, i ≠ j → ¬ ∃ a : F, a • D i = D j) :
    ∃ W : Fin k → Fin M → F, (∀ i : Fin d, W (Fin.castLE hd i) = D i) ∧ IsTIndependent F 2 W := by
  classical
  let P := Projectivization F (Fin M → F)
  let _ : Fintype P := Fintype.ofFinite P
  have hPcard : Fintype.card P = (Fintype.card F ^ M - 1) / (Fintype.card F - 1) := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card'' F (Fin M → F),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  let f : Fin d ↪ P :=
    ⟨fun i ↦ Projectivization.mk F (D i) (hD0 i), fun i j hij ↦ by
      by_contra hne
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ (hD0 i) (hD0 j)).mp hij
      exact hDscal j i (Ne.symm hne) ⟨a, ha⟩⟩
  let s : Finset P := Finset.univ.map f
  have hs_card : Fintype.card {p : P // p ∉ s} = Fintype.card P - d := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hrem : k - d ≤ Fintype.card {p : P // p ∉ s} := by omega
  let g : Fin (k - d) ↪ {p : P // p ∉ s} :=
    (Fin.castLEEmb hrem).trans (Fintype.equivFin {p : P // p ∉ s}).symm.toEmbedding
  let W : Fin k → Fin M → F := fun j ↦
    if hj : j.val < d then D ⟨j.val, hj⟩ else (g ⟨j.val - d, by omega⟩).val.rep
  have hW_ext : ∀ i : Fin d, W (Fin.castLE hd i) = D i := fun i ↦ by simp [W, i.isLt]
  have hW0 : ∀ j : Fin k, W j ≠ 0 := fun j ↦ by
    by_cases hj : j.val < d <;> simp [W, hj, hD0, Projectivization.rep_ne_zero]
  have hmk_W : ∀ j : Fin k, Projectivization.mk F (W j) (hW0 j) =
      if hj : j.val < d then f ⟨j.val, hj⟩ else (g ⟨j.val - d, by omega⟩).val := fun j ↦ by
    by_cases hj : j.val < d
    · simp only [hj, ↓reduceDIte]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, by simp [W, hj]⟩
    · simp only [hj, ↓reduceDIte]
      have hrep : W j = (g ⟨j.val - d, by omega⟩).val.rep := by simp [W, hj]
      refine ((Projectivization.mk_eq_mk_iff' F _ _ _
        (g ⟨j.val - d, by omega⟩).val.rep_ne_zero).mpr ⟨1, by simp [hrep]⟩).trans ?_
      exact Projectivization.mk_rep _
  refine ⟨W, hW_ext, isTIndependent_two_iff.mpr ⟨by simpa using hk2, hW0,
    fun j₁ j₂ hne ⟨a, ha⟩ ↦ ?_⟩⟩
  have hmk_eq : Projectivization.mk F (W j₂) (hW0 j₂) = Projectivization.mk F (W j₁) (hW0 j₁) :=
    (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨a, ha⟩
  rw [hmk_W j₂, hmk_W j₁] at hmk_eq
  by_cases hj₂ : j₂.val < d <;> by_cases hj₁ : j₁.val < d
  · simp only [hj₂, hj₁, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] at hmk_eq
    exact hne (Fin.ext hmk_eq.symm)
  · simp only [hj₂, hj₁, ↓reduceDIte] at hmk_eq
    have hmem : f ⟨j₂.val, hj₂⟩ ∈ s := Finset.mem_map.mpr ⟨⟨j₂.val, hj₂⟩, Finset.mem_univ _, rfl⟩
    exact (g ⟨j₁.val - d, by omega⟩).property (hmk_eq ▸ hmem)
  · simp only [hj₂, hj₁, ↓reduceDIte] at hmk_eq
    have hmem : f ⟨j₁.val, hj₁⟩ ∈ s := Finset.mem_map.mpr ⟨⟨j₁.val, hj₁⟩, Finset.mem_univ _, rfl⟩
    exact (g ⟨j₂.val - d, by omega⟩).property (hmk_eq.symm ▸ hmem)
  · simp only [hj₂, hj₁, ↓reduceDIte, Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq,
      Fin.mk.injEq] at hmk_eq
    exact hne (Fin.ext (by omega))

/-- Full projective-ray selection theorem: for `2 ≤ M` over a finite field `F`, there exists a
`2`-independent family `W : Fin ((|F|^M - 1) / (|F| - 1)) → (Fin M → F)`. -/
theorem exists_isTIndependent_two_projectiveRays (F : Type*) [Field F] [Fintype F] {M : ℕ}
    (hM : 2 ≤ M) :
    ∃ W : Fin ((Fintype.card F ^ M - 1) / (Fintype.card F - 1)) → Fin M → F,
      IsTIndependent F 2 W := by
  obtain ⟨W, -, hW⟩ := exists_isTIndependent_two_extension_of_ne_zero (F := F) (M := M) (d := 0)
    (Nat.zero_le _) (two_le_projectiveRayCount F hM) le_rfl (D := Fin.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  exact ⟨W, hW⟩
end ProjectiveRays

/-- Any `2`-independent family `D : Fin d → (Fin M → F)` over a finite field `F` extends to a
`2`-independent family `W : Fin k → (Fin M → F)` for every `d ≤ k ≤ (|F|^M - 1) / (|F| - 1)`. -/
theorem IsTIndependent.exists_extension_two {F : Type*} [Field F] [Fintype F] {M d k : ℕ}
    {D : Fin d → Fin M → F} (hD : IsTIndependent F 2 D) (hd : d ≤ k)
    (hk : k ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) :
    ∃ W : Fin k → Fin M → F, (∀ i : Fin d, W (Fin.castLE hd i) = D i) ∧ IsTIndependent F 2 W := by
  obtain ⟨hd2, hD0, hDscal⟩ := isTIndependent_two_iff.mp hD
  exact exists_isTIndependent_two_extension_of_ne_zero hd
    (le_trans (by simpa using hd2) hd) hk hD0 hDscal

/-- Projective-ray strength-`2` orthogonal array existence over a finite field `F` for
`2 ≤ k ≤ (|F|^M - 1) / (|F| - 1)`. -/
theorem existsOA_pow_two_of_field (F : Type*) [Field F] [Fintype F] {M k : ℕ}
    (hk2 : 2 ≤ k) (hk : k ≤ (Fintype.card F ^ M - 1) / (Fintype.card F - 1)) :
    ExistsOA (Fintype.card F ^ M) k (Fintype.card F) 2 := by
  obtain ⟨W, -, hW⟩ := exists_isTIndependent_two_extension_of_ne_zero
    (F := F) (M := M) (d := 0) (Nat.zero_le k) hk2 hk (D := Fin.elim0)
    (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  exact hW.existsOA_pow_of_card_eq rfl (Fintype.card_fin M) (Fintype.card_fin k)

/-- Projective-ray strength-`2` orthogonal array existence for prime powers: if `IsPrimePow q` and
`2 ≤ k ≤ (q ^ M - 1) / (q - 1)`, then `ExistsOA (q ^ M) k q 2`. -/
theorem existsOA_pow_two_of_isPrimePow {q M k : ℕ}
    (hq : IsPrimePow q) (hk2 : 2 ≤ k) (hk : k ≤ (q ^ M - 1) / (q - 1)) :
    ExistsOA (q ^ M) k q 2 := by
  rw [isPrimePow_nat_iff] at hq; obtain ⟨p, r, hp, hr, hpr⟩ := hq
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p r
  have : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne', hpr]
  rw [← hKcard] at hk ⊢; exact existsOA_pow_two_of_field K hk2 hk

/-- Saturated Rao-Bose-Bush projective-ray orthogonal array `OA(q^M, (q^M - 1)/(q - 1), q, 2)` for
every prime power `q` and `2 ≤ M`. -/
theorem existsOA_pow_projectiveRays_of_isPrimePow {q M : ℕ} (hq : IsPrimePow q) (hM : 2 ≤ M) :
    ExistsOA (q ^ M) ((q ^ M - 1) / (q - 1)) q 2 :=
  existsOA_pow_two_of_isPrimePow hq (two_le_geom_div hq.two_le hM) le_rfl

/-! ### Systematic generators `[I_m | K]` and orthogonal-complement check matrices `[-Kᵀ | I_r]` -/

section SystematicDefs
variable {m r : ℕ} {R : Type*}

/-- Systematic generator matrix `[I_m | K] : Matrix (Fin m) (Fin m ⊕ Fin r) R`. -/
def systematicGen [Zero R] [One R] (K : Matrix (Fin m) (Fin r) R) :
    Matrix (Fin m) (Fin m ⊕ Fin r) R :=
  Matrix.of fun i ↦ Sum.elim (fun i' ↦ if i = i' then 1 else 0) (K i)

lemma systematicGen_def [Zero R] [One R] (K : Matrix (Fin m) (Fin r) R) :
    systematicGen K = Matrix.of fun i ↦ Sum.elim (fun i' ↦ if i = i' then 1 else 0) (K i) := rfl

@[simp, grind =]
lemma systematicGen_inl [Zero R] [One R] (K : Matrix (Fin m) (Fin r) R) (i i' : Fin m) :
    systematicGen K i (Sum.inl i') = if i = i' then 1 else 0 := rfl

@[simp, grind =]
lemma systematicGen_inr [Zero R] [One R] (K : Matrix (Fin m) (Fin r) R) (i : Fin m) (j : Fin r) :
    systematicGen K i (Sum.inr j) = K i j := rfl

/-- Systematic parity-check matrix `[-Kᵀ | I_r] : Matrix (Fin r) (Fin m ⊕ Fin r) R`. -/
def systematicCheck [Zero R] [One R] [Neg R] (K : Matrix (Fin m) (Fin r) R) :
    Matrix (Fin r) (Fin m ⊕ Fin r) R :=
  Matrix.of fun j ↦ Sum.elim (fun i ↦ -K i j) (fun j' ↦ if j = j' then 1 else 0)

lemma systematicCheck_def [Zero R] [One R] [Neg R] (K : Matrix (Fin m) (Fin r) R) :
    systematicCheck K =
      Matrix.of fun j ↦ Sum.elim (fun i ↦ -K i j) (fun j' ↦ if j = j' then 1 else 0) := rfl

@[simp, grind =]
lemma systematicCheck_inl [Zero R] [One R] [Neg R]
    (K : Matrix (Fin m) (Fin r) R) (j : Fin r) (i : Fin m) :
    systematicCheck K j (Sum.inl i) = -K i j := rfl

@[simp, grind =]
lemma systematicCheck_inr [Zero R] [One R] [Neg R]
    (K : Matrix (Fin m) (Fin r) R) (j j' : Fin r) :
    systematicCheck K j (Sum.inr j') = if j = j' then 1 else 0 := rfl

end SystematicDefs

private lemma exists_ne_nz_of_two_le_card {α : Type*} [Zero α] {m : ℕ} {u : Fin m → α}
    (hwt : 2 ≤ Nat.card {i : Fin m // u i ≠ 0}) (i₀ : Fin m) :
    ∃ k : Fin m, k ≠ i₀ ∧ u k ≠ 0 := by
  classical
  have htwo : 1 < Fintype.card {i : Fin m // u i ≠ 0} := by
    rw [Nat.card_eq_fintype_card] at hwt; omega
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, hk_ne⟩ := Fintype.one_lt_card_iff.mp htwo
  by_cases hk : k₁ = i₀
  · exact ⟨k₂, fun h ↦ hk_ne (Subtype.ext (hk.trans h.symm)), hk₂⟩
  · exact ⟨k₁, hk, hk₁⟩

section SystematicStrengthTwo
variable {F : Type*} [Field F] [Fintype F] {m r : ℕ}

/-- Systematic strength-`2` criterion: when `2 ≤ m + r`, `(systematicGen K).rowspaceEval` is a
strength-`2` orthogonal array iff every column of `K` has Hamming weight at least `2` and no two
distinct columns of `K` are scalar multiples of one another. -/
theorem isStrengthOA_two_rowspaceEval_systematicGen_iff (hmr : 2 ≤ m + r)
    (K : Matrix (Fin m) (Fin r) F) :
    IsStrengthOA 2 (systematicGen K).rowspaceEval ↔
      (∀ j : Fin r, 2 ≤ Nat.card {i : Fin m // K i j ≠ 0}) ∧
        ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → ¬ ∃ a : F, ∀ i : Fin m, a * K i j₁ = K i j₂ := by
  classical
  rw [Matrix.isStrengthOA_rowspaceEval_iff_isTIndependent_col, isTIndependent_two_iff]
  have hcard : 2 ≤ Fintype.card (Fin m ⊕ Fin r) := by simpa using hmr
  refine ⟨fun ⟨_, hv0, hscal⟩ ↦ ⟨fun j ↦ ?_, fun j₁ j₂ hne ⟨a, ha⟩ ↦
      hscal (Sum.inr j₁) (Sum.inr j₂) (Sum.inr_injective.ne hne) ⟨a, funext ha⟩⟩,
    fun ⟨hwt, hscal⟩ ↦ ⟨hcard, ?_, ?_⟩⟩
  · rw [Nat.card_eq_fintype_card]; by_contra hlt
    have hsub : Subsingleton {i : Fin m // K i j ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    by_cases hex : ∃ i₀ : Fin m, K i₀ j ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hex
      refine hscal (Sum.inl i₀) (Sum.inr j) Sum.inl_ne_inr ⟨K i₀ j, funext fun i ↦ ?_⟩
      simp only [Pi.smul_apply, Matrix.col_apply, systematicGen_inl, smul_eq_mul, systematicGen_inr]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp only [hi, ↓reduceIte, mul_zero]; by_contra hKij
        exact hi (congrArg Subtype.val
          (Subsingleton.elim (⟨i, Ne.symm hKij⟩ : {i // K i j ≠ 0}) ⟨i₀, hi₀⟩))
    · push Not at hex; exact hv0 (Sum.inr j) (funext fun i ↦ hex i)
  · rintro (i | j) h0
    · exact one_ne_zero (by simpa using congrFun h0 i : (1 : F) = 0)
    · have hempty : IsEmpty {i : Fin m // K i j ≠ 0} := ⟨fun ⟨i, hi⟩ ↦ hi (congrFun h0 i)⟩
      have h0card : Fintype.card {i : Fin m // K i j ≠ 0} = 0 := Fintype.card_eq_zero
      have hwtj := hwt j; rw [Nat.card_eq_fintype_card, h0card] at hwtj; omega
  · rintro (i₁ | j₁) (i₂ | j₂) hne ⟨a, ha⟩
    · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
      have ha₂ := congrFun ha i₂; simp [hi.symm] at ha₂
    · obtain ⟨k, hk_ne_i, hk_nz⟩ := exists_ne_nz_of_two_le_card (hwt j₂) i₁
      have ha' := congrFun ha k
      simp only [Pi.smul_apply, Matrix.col_apply, systematicGen_inl, hk_ne_i, ↓reduceIte,
        smul_zero, systematicGen_inr] at ha'
      exact hk_nz ha'.symm
    · obtain ⟨k, hk_ne_i, hk_nz⟩ := exists_ne_nz_of_two_le_card (hwt j₁) i₂
      have ha' := congrFun ha k
      simp only [Pi.smul_apply, Matrix.col_apply, systematicGen_inr, smul_eq_mul,
        systematicGen_inl, hk_ne_i, ↓reduceIte, mul_eq_zero] at ha'
      have ha0 : a = 0 := ha'.resolve_right hk_nz
      have ha_i₂ := congrFun ha i₂; simp [ha0] at ha_i₂
    · exact hscal j₁ j₂ (fun h ↦ hne (congrArg Sum.inr h)) ⟨a, fun i ↦ congrFun ha i⟩

/-- Binary (`ZMod 2`) systematic strength-`2` criterion: when `2 ≤ m + r`,
`(systematicGen K).rowspaceEval` has strength `2` iff `Function.Injective K.col` and each column of
`K` has Hamming weight at least `2`. -/
theorem isStrengthOA_two_rowspaceEval_systematicGen_zmod_two_iff {m r : ℕ}
    (hmr : 2 ≤ m + r) (K : Matrix (Fin m) (Fin r) (ZMod 2)) :
    IsStrengthOA 2 (systematicGen K).rowspaceEval ↔
      Function.Injective K.col ∧ ∀ j : Fin r, 2 ≤ Nat.card {i : Fin m // K i j ≠ 0} := by
  classical
  rw [isStrengthOA_two_rowspaceEval_systematicGen_iff hmr K]
  constructor
  · rintro ⟨hwt, hscal⟩
    refine ⟨fun j₁ j₂ heq ↦ ?_, hwt⟩
    by_contra hne; exact hscal j₁ j₂ hne ⟨1, fun i ↦ by simpa using congrFun heq i⟩
  · rintro ⟨hinj, hwt⟩
    refine ⟨hwt, fun j₁ j₂ hne ⟨a, ha⟩ ↦ ?_⟩
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · obtain ⟨i₀, -, hi₀⟩ := exists_ne_nz_of_two_le_card (hwt j₂) ⟨0, by
        by_contra hm0; obtain rfl : m = 0 := by omega
        have hwtj := hwt j₂; simp at hwtj⟩
      exact hi₀ (by simpa using (ha i₀).symm)
    · exact hne (hinj (funext fun i ↦ by simpa using ha i))

/-- Sharpness of `2 ≤ m + r`: at `m = 1, r = 0`, all conditions on `K : Matrix (Fin 1) (Fin 0) F`
hold vacuously, yet `¬ IsStrengthOA 2 (systematicGen K).rowspaceEval`. -/
theorem not_isStrengthOA_two_rowspaceEval_systematicGen_fin_one
    (K : Matrix (Fin 1) (Fin 0) F) :
    (Function.Injective K.col ∧ ∀ j : Fin 0, 2 ≤ Nat.card {i : Fin 1 // K i j ≠ 0}) ∧
      ¬ IsStrengthOA 2 (systematicGen K).rowspaceEval :=
  ⟨⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, fun h ↦ by
    have hle : 2 ≤ Fintype.card (Fin 1 ⊕ Fin 0) := h.le_card_cols; simp at hle⟩

end SystematicStrengthTwo

section SystematicNullspace
variable {m r : ℕ}

/-- Matrix orthogonality `(systematicGen K) * (systematicCheck K).transpose = 0` over any ring. -/
theorem systematicGen_mul_transpose_systematicCheck {R : Type*} [Ring R]
    (K : Matrix (Fin m) (Fin r) R) :
    systematicGen K * (systematicCheck K).transpose = 0 := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- Dual matrix orthogonality `(systematicCheck K) * (systematicGen K).transpose = 0`. -/
theorem systematicCheck_mul_transpose_systematicGen {R : Type*} [CommRing R]
    (K : Matrix (Fin m) (Fin r) R) :
    systematicCheck K * (systematicGen K).transpose = 0 := by
  rw [← Matrix.transpose_transpose (systematicCheck K), ← Matrix.transpose_mul,
    systematicGen_mul_transpose_systematicCheck, Matrix.transpose_zero]

/-- The rows of `systematicGen K = [I_m | K]` are linearly independent over any semiring. -/
theorem linearIndependent_row_systematicGen {R : Type*} [Semiring R]
    (K : Matrix (Fin m) (Fin r) R) : LinearIndependent R (systematicGen K).row := by
  rw [← Matrix.vecMul_injective_iff]; intro x y hxy; ext i
  simpa [Matrix.vecMul, dotProduct] using congrFun hxy (Sum.inl i)

/-- The rows of `systematicCheck K = [-Kᵀ | I_r]` are linearly independent over any ring. -/
theorem linearIndependent_row_systematicCheck {R : Type*} [Ring R]
    (K : Matrix (Fin m) (Fin r) R) : LinearIndependent R (systematicCheck K).row := by
  rw [← Matrix.vecMul_injective_iff]; intro x y hxy; ext j
  simpa [Matrix.vecMul, dotProduct] using congrFun hxy (Sum.inr j)

/-- Over a field `F`, `systematicGen K` has full row rank `m`. -/
theorem rank_systematicGen {F : Type*} [Field F] (K : Matrix (Fin m) (Fin r) F) :
    (systematicGen K).rank = m := by
  simpa using (linearIndependent_row_systematicGen K).rank_matrix

/-- Over a field `F`, `systematicCheck K` has full row rank `r`. -/
theorem rank_systematicCheck {F : Type*} [Field F] (K : Matrix (Fin m) (Fin r) F) :
    (systematicCheck K).rank = r := by
  simpa using (linearIndependent_row_systematicCheck K).rank_matrix

/-- Exact right-nullspace characterization: `(∃ x, (systematicGen K).vecMul x = v)` holds iff
`(systematicCheck K).mulVec v = 0`. -/
theorem exists_vecMul_systematicGen_iff_mulVec_systematicCheck_eq_zero {R : Type*} [CommRing R]
    (K : Matrix (Fin m) (Fin r) R) (v : Fin m ⊕ Fin r → R) :
    (∃ x : Fin m → R, (systematicGen K).vecMul x = v) ↔ (systematicCheck K).mulVec v = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      systematicGen_mul_transpose_systematicCheck, Matrix.vecMul_zero]
  · intro hv
    refine ⟨fun i ↦ v (Sum.inl i), ?_⟩
    ext (i | j)
    · simp [Matrix.vecMul, dotProduct]
    · have hj : ((systematicCheck K).mulVec v) j = 0 := congrFun hv j
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, systematicCheck_inl, neg_mul,
        Finset.sum_neg_distrib, systematicCheck_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hj
      have hsum : ∑ i : Fin m, K i j * v (Sum.inl i) = v (Sum.inr j) := neg_add_eq_zero.mp hj
      simpa [Matrix.vecMul, dotProduct, mul_comm] using hsum

/-- Submodule equality `LinearMap.range (systematicGen K).vecMulLinear =
LinearMap.ker (systematicCheck K).mulVecLin`. -/
theorem range_vecMulLinear_systematicGen_eq_ker_mulVecLin_systematicCheck {R : Type*} [CommRing R]
    (K : Matrix (Fin m) (Fin r) R) :
    LinearMap.range (systematicGen K).vecMulLinear = LinearMap.ker (systematicCheck K).mulVecLin :=
  Submodule.ext fun v ↦ exists_vecMul_systematicGen_iff_mulVec_systematicCheck_eq_zero K v

/-- Strength-`2` criterion for `systematicCheck K = [-Kᵀ | I_r]` when `2 ≤ m + r`. -/
theorem isStrengthOA_two_rowspaceEval_systematicCheck_iff {F : Type*} [Field F] [Fintype F]
    (hmr : 2 ≤ m + r) (K : Matrix (Fin m) (Fin r) F) :
    IsStrengthOA 2 (systematicCheck K).rowspaceEval ↔
      (∀ i : Fin m, 2 ≤ Nat.card {j : Fin r // K i j ≠ 0}) ∧
        ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → ¬ ∃ a : F, ∀ j : Fin r, a * K i₁ j = K i₂ j := by
  have hcomm : 2 ≤ r + m := by omega
  have heq : (fun y (c : Fin r ⊕ Fin m) ↦
      (systematicCheck K).rowspaceEval y (Equiv.sumComm (Fin r) (Fin m) c)) =
      (systematicGen (-K.transpose)).rowspaceEval := by
    ext y (j | i) <;> simp [Matrix.rowspaceEval, Matrix.vecMul, dotProduct]
  rw [← isStrengthOA_comp_col_equiv_iff (Equiv.sumComm (Fin r) (Fin m)), heq,
    isStrengthOA_two_rowspaceEval_systematicGen_iff hcomm (-K.transpose)]
  have hwt_eq : ∀ i : Fin m, Nat.card {j : Fin r // (-K.transpose) j i ≠ 0} =
      Nat.card {j : Fin r // K i j ≠ 0} := fun i ↦
    Nat.card_congr (Equiv.subtypeEquivRight fun j ↦ by
      simp only [Matrix.neg_apply, Matrix.transpose_apply, ne_eq, neg_eq_zero])
  simp_rw [hwt_eq, Matrix.neg_apply, Matrix.transpose_apply, mul_neg, neg_inj]

end SystematicNullspace

/-! ### Odd-weight `3`-independent families and even/odd-parity strength-`3` arrays -/

/-- Any injective family `v : C → M` of size `3 ≤ |C|` in a `ZMod 2`-module with `ℓ (v c) = 1` for
a linear functional `ℓ : M →ₗ[ZMod 2] ZMod 2` is `3`-independent. -/
theorem IsTIndependent.of_linearMap_eq_one_zmod_two {M C : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] [Fintype C] {v : C → M} (ℓ : M →ₗ[ZMod 2] ZMod 2)
    (hC : 3 ≤ Fintype.card C) (hinj : Function.Injective v) (hℓ : ∀ c : C, ℓ (v c) = 1) :
    IsTIndependent (ZMod 2) 3 v := by
  refine isTIndependent_three_zmod_two_iff.mpr ⟨hC, fun c h0 ↦ ?_, hinj,
    fun c₁ c₂ c₃ _ _ _ hsum ↦ ?_⟩
  · have h1 := hℓ c; rw [h0, map_zero] at h1; exact zero_ne_one h1
  · have h1 : ℓ (v c₁ + v c₂ + v c₃) = 1 := by
      rw [map_add, map_add, hℓ c₁, hℓ c₂, hℓ c₃]; decide
    rw [hsum, map_zero] at h1; exact zero_ne_one h1

section ParityArrays

private lemma sum_zmod_two_eq_one_iff_odd_card_support {I : Type*} [Fintype I] (u : I → ZMod 2) :
    ∑ i : I, u i = 1 ↔ Odd (Nat.card {i : I // u i ≠ 0}) := by
  rw [← ZMod.natCast_eq_one_iff_odd, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : ∑ i : I, u i = ∑ i ∈ Finset.univ.filter (fun i : I ↦ u i ≠ 0), (1 : ZMod 2) := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hui : u i ≠ 0 := (Finset.mem_filter.mp hi).2
    rcases zmod_two_eq_zero_or_one (u i) with h0 | h1
    · exact (hui h0).elim
    · exact h1
  rw [hfilter, Finset.sum_const, nsmul_one]

/-- Any injective family `v : C → (I → ZMod 2)` of size `3 ≤ |C|` with coordinate sum `1` is
`3`-independent over `ZMod 2`. -/
theorem isTIndependent_three_of_sum_eq_one {I C : Type*} [Fintype I] [Fintype C]
    {v : C → I → ZMod 2} (hC : 3 ≤ Fintype.card C) (hinj : Function.Injective v)
    (hsum : ∀ c : C, ∑ i : I, v c i = 1) : IsTIndependent (ZMod 2) 3 v := by
  let ℓ : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ ∑ i : I, u i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  exact IsTIndependent.of_linearMap_eq_one_zmod_two ℓ hC hinj hsum

/-- Any injective family `v : C → (I → ZMod 2)` of size `3 ≤ |C|` consisting of odd-Hamming-weight
vectors is `3`-independent over `ZMod 2`. -/
theorem isTIndependent_three_of_odd_weight {I C : Type*} [Finite I] [Fintype C]
    {v : C → I → ZMod 2} (hC : 3 ≤ Fintype.card C) (hinj : Function.Injective v)
    (hodd : ∀ c : C, Odd (Nat.card {i : I // v c i ≠ 0})) : IsTIndependent (ZMod 2) 3 v := by
  cases nonempty_fintype I
  exact isTIndependent_three_of_sum_eq_one hC hinj fun c ↦
    (sum_zmod_two_eq_one_iff_odd_card_support (v c)).mpr (hodd c)

private def evenWeightEquivSucc (m : ℕ) :
    (Fin m → ZMod 2) ≃ {x : Fin (m + 1) → ZMod 2 // ∑ j : Fin (m + 1), x j = 0} where
  toFun y := ⟨Fin.snoc y (∑ i : Fin m, y i), by
    rw [Fin.sum_univ_castSucc]; simp [ZModModule.add_self]⟩
  invFun x := Fin.init x.val
  left_inv y := by ext i; simp [Fin.init]
  right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have hlast : x (Fin.last m) = ∑ i : Fin m, x i.castSucc := by
      rw [Fin.sum_univ_castSucc] at hx
      calc x (Fin.last m) = (∑ i : Fin m, x i.castSucc) +
            ((∑ i : Fin m, x i.castSucc) + x (Fin.last m)) := by
              rw [← add_assoc, ZModModule.add_self, zero_add]
        _ = ∑ i : Fin m, x i.castSucc := by rw [hx, add_zero]
    change Fin.snoc (Fin.init x) (∑ i : Fin m, x i.castSucc) = x
    rw [← hlast]; exact Fin.snoc_init_self x

private def evenToOddWeightEquiv {n : ℕ} (hn : 1 ≤ n) :
    {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 0} ≃
      {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 1} :=
  let v₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have hv₀ : ∑ j : Fin n, v₀ j = 1 := by simp [v₀]
  { toFun := fun ⟨x, hx⟩ ↦ ⟨x + v₀, by simp [Finset.sum_add_distrib, hx, hv₀]⟩
    invFun := fun ⟨y, hy⟩ ↦ ⟨y + v₀, by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hy, hv₀]; decide⟩
    left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp [add_assoc, ZModModule.add_self]
    right_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by
      simp [add_assoc, ZModModule.add_self] }

/-- For `1 ≤ n`, `{x : Fin n → ZMod 2 // ∑ j, x j = 0}` has cardinality `2 ^ (n - 1)`. -/
theorem card_evenWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 0} = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← Fintype.card_congr (evenWeightEquivSucc m), Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- For `1 ≤ n`, `{x : Fin n → ZMod 2 // ∑ j, x j = 1}` has cardinality `2 ^ (n - 1)`. -/
theorem card_oddWeight_eq {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 1} = 2 ^ (n - 1) := by
  rw [← Fintype.card_congr (evenToOddWeightEquiv hn), card_evenWeight_eq hn]

/-- For `4 ≤ n`, `{x : Fin n → ZMod 2 // ∑ j, x j = 0}` forms an `OA(2^(n-1), n, 2, 3)`. -/
theorem isStrengthOA_three_evenWeight {n : ℕ} (hn : 4 ≤ n) :
    IsStrengthOA 3 (fun (x : {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 0}) (j : Fin n) ↦
      x.val j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 3 ≤ m := by omega
  let G : Matrix (Fin m) (Fin (m + 1)) (ZMod 2) :=
    Matrix.of fun i ↦ Fin.lastCases 1 (fun k ↦ if i = k then 1 else 0)
  have hrow_eq : (fun (y : Fin m → ZMod 2) (j : Fin (m + 1)) ↦
      (evenWeightEquivSucc m y).val j) = G.rowspaceEval := by
    ext y j; rcases j.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl <;>
      simp [evenWeightEquivSucc, G, Matrix.rowspaceEval, Matrix.vecMul, dotProduct]
  rw [← isStrengthOA_comp_row_equiv_iff (evenWeightEquivSucc m), hrow_eq,
    Matrix.isStrengthOA_rowspaceEval_iff_isTIndependent_col, isTIndependent_three_zmod_two_iff]
  have h_std_ne_last : ∀ k : Fin m, G.col k.castSucc ≠ G.col (Fin.last m) := fun k heq ↦ by
    let k' : Fin m := if k.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk' : k' ≠ k := fun h ↦ by
      have hv := congrArg Fin.val h; by_cases h0 : k.val = 0 <;> simp [k', h0] at hv; omega
    have h' := congrFun heq k'; simp [G, hk'] at h'
  have h_two_std_last : ∀ (k₁ k₂ : Fin m),
      G.col k₁.castSucc + G.col k₂.castSucc + G.col (Fin.last m) ≠ 0 := fun k₁ k₂ h0 ↦ by
    classical
    have hlt : ({k₁, k₂} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      have hle2 : ({k₁, k₂} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k₃, _, hk₃⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk₃
    have h0' := congrFun h0 k₃; simp [G, Function.swap, hk₃.1, hk₃.2] at h0'
  refine ⟨by rw [Fintype.card_fin]; omega, fun c h0 ↦ ?_, fun c₁ c₂ heq ↦ ?_,
    fun c₁ c₂ c₃ h₁₂ h₁₃ h₂₃ hsum ↦ ?_⟩
  · rcases c.eq_castSucc_or_eq_last with ⟨k, rfl⟩ | rfl
    · have h0' := congrFun h0 k; simp [G] at h0'
    · have h0' := congrFun h0 ⟨0, by omega⟩; simp [G] at h0'
  · rcases c₁.eq_castSucc_or_eq_last with ⟨k₁, rfl⟩ | rfl <;>
      rcases c₂.eq_castSucc_or_eq_last with ⟨k₂, rfl⟩ | rfl
    · by_contra hne; have hkk : k₁ ≠ k₂ := fun h ↦ hne (congrArg Fin.castSucc h)
      have h' := congrFun heq k₁; simp [G, hkk] at h'
    · exact (h_std_ne_last k₁ heq).elim
    · exact (h_std_ne_last k₂ heq.symm).elim
    · rfl
  · rcases c₁.eq_castSucc_or_eq_last with ⟨k₁, rfl⟩ | rfl <;>
      rcases c₂.eq_castSucc_or_eq_last with ⟨k₂, rfl⟩ | rfl <;>
      rcases c₃.eq_castSucc_or_eq_last with ⟨k₃, rfl⟩ | rfl
    · have hk₁₂ : k₁ ≠ k₂ := fun h ↦ h₁₂ (congrArg Fin.castSucc h)
      have hk₁₃ : k₁ ≠ k₃ := fun h ↦ h₁₃ (congrArg Fin.castSucc h)
      have h0' := congrFun hsum k₁; simp [G, Function.swap, hk₁₂, hk₁₃] at h0'
    · exact h_two_std_last k₁ k₂ hsum
    · exact h_two_std_last k₁ k₃ (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
    · exact (h₂₃ rfl).elim
    · exact h_two_std_last k₂ k₃ (by simpa [add_comm, add_left_comm, add_assoc] using hsum)
    · exact (h₁₃ rfl).elim
    · exact (h₁₂ rfl).elim
    · exact (h₁₂ rfl).elim

/-- For `4 ≤ n`, `{x : Fin n → ZMod 2 // ∑ j, x j = 1}` forms an `OA(2^(n-1), n, 2, 3)`. -/
theorem isStrengthOA_three_oddWeight {n : ℕ} (hn : 4 ≤ n) :
    IsStrengthOA 3 (fun (y : {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 1}) (j : Fin n) ↦
      y.val j) := by
  have hn1 : 1 ≤ n := by omega
  let v₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn1⟩ 1
  have htr : (fun (x : {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 0}) (j : Fin n) ↦
      (evenToOddWeightEquiv hn1 x).val j) = fun x j ↦ x.val j + v₀ j := rfl
  rw [← isStrengthOA_comp_row_equiv_iff (evenToOddWeightEquiv hn1), htr]
  exact (isStrengthOA_three_evenWeight hn).add_right v₀
end ParityArrays

/-- Even/odd-parity existence: for every `4 ≤ n`, `ExistsOA (2 ^ (n - 1)) n 2 3` holds. -/
theorem existsOA_two_pow_pred_three {n : ℕ} (hn : 4 ≤ n) : ExistsOA (2 ^ (n - 1)) n 2 3 :=
  (isStrengthOA_three_evenWeight hn).existsOA_of_card_eq
    (card_evenWeight_eq (by omega)) (Fintype.card_fin n) (ZMod.card 2)

/-- Nonexistence below `4`: for `n ≤ 3`, no orthogonal array `OA(2^(n-1), n, 2, 3)` exists. -/
theorem not_existsOA_two_pow_pred_three {n : ℕ} (hn : n ≤ 3) :
    ¬ ExistsOA (2 ^ (n - 1)) n 2 3 := fun h ↦ by
  have hdeg : 3 ≤ n := h.le_degree; obtain rfl : n = 3 := by omega
  have hdvd : 2 ^ 3 ∣ 2 ^ (3 - 1) := h.pow_dvd; omega

/-- Exact parameter threshold: `ExistsOA (2 ^ (n - 1)) n 2 3` holds if and only if `4 ≤ n`. -/
theorem existsOA_two_pow_pred_three_iff {n : ℕ} : ExistsOA (2 ^ (n - 1)) n 2 3 ↔ 4 ≤ n :=
  ⟨fun h ↦ by by_contra hlt; exact not_existsOA_two_pow_pred_three (by omega) h,
    existsOA_two_pow_pred_three⟩

end OrthogonalArray
