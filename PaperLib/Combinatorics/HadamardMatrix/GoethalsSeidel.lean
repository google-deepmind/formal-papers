module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.Combinatorics.HadamardMatrix.WeighingMatrix

import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases

/-!
# Goethals–Seidel Difference Families, Plug-In Arrays, and Skew-Hadamard Matrices

Combinatorial and matrix-theoretic framework of Goethals and Seidel (1970) (see also Seberry and
Yamada 1992; Craigen and Kharaghani 2007) under standard Lean axioms, connecting supplementary
difference families over finite groups to `4 × 4` plug-in arrays, Hadamard and skew-Hadamard
matrices, and `Matrix.HadamardConjecture`:

1. **Supplementary difference families, block complementation, and family order**:
   `Finset.IsSuppDifferenceFamily`, `Finset.addDiffCount_sdiff_univ`,
   `Finset.IsSuppDifferenceFamily.compl_update`, and `Finset.differenceFamilyOrder`.
2. **Goethals–Seidel parameter sets, Lagrange's four-square theorem, and skew subsets**:
   `Finset.IsGoethalsSeidelParamSet`, `Finset.exists_isGoethalsSeidelParamSet_le_half`,
   `Finset.exists_isGoethalsSeidelParamSet`, `Finset.IsGoethalsSeidelDifferenceFamily`, and
   `Finset.IsSkewSubset`.
3. **Goethals–Seidel `4 × 4` plug-in array and row-circulant specialization**:
   `Matrix.goethalsSeidelBlock`, `Matrix.goethalsSeidelArray`, `Matrix.goethalsSeidelMatrix`,
   `Matrix.isHadamard_goethalsSeidelArray`, `Matrix.isSkewHadamard_goethalsSeidelArray`,
   `Matrix.isHadamard_goethalsSeidelMatrix`, and `Matrix.isSkewHadamard_goethalsSeidelMatrix`.
4. **Abelian group development, cyclic `ZMod v` blocks, conjectures, and benchmarks**:
   `Matrix.negationPermMatrix`, `Finset.gsIncidenceMatrix`, `Finset.cyclicGSBlock`,
   `Finset.GoethalsSeidelConjecture`, `Finset.CyclicGoethalsSeidelConjecture`, unconditional
   implications for `Matrix.HadamardConjecture`, and order-`28` skew-Hadamard and sharpness
   witnesses.

## References

* Dragomir Ž. Đoković, *Two classes of Hadamard matrices of Goethals-Seidel type*,
  arXiv:2404.14375 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise Matrix

/-! ### 1. Supplementary Difference Families, Block Complementation & Family Order -/

namespace Finset

private lemma addDiffCount_eq_card_filter_add {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) (g : G) : addDiffCount A B g = #(B.filter fun b ↦ g + b ∈ A) := by
  rw [addDiffCount_def]
  refine card_bij (fun p _ ↦ p.2) (fun ⟨a, b⟩ hp ↦ ?_) (fun ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h ↦ ?_)
    fun b hb ↦ ⟨(g + b, b), ?_, rfl⟩
  · rw [mem_filter, mem_product] at hp
    exact mem_filter.mpr ⟨hp.1.2, eq_add_of_add_neg_eq hp.2 ▸ hp.1.1⟩
  · dsimp at h; subst h; rw [mem_filter] at hp₁ hp₂
    exact Prod.ext ((eq_add_of_add_neg_eq hp₁.2).trans (eq_add_of_add_neg_eq hp₂.2).symm) rfl
  · rw [mem_filter] at hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb.2, hb.1⟩, add_neg_cancel_right g b⟩

/-- Complement self-difference multiplicity identity:
`addDiffCount (univ \ A) (univ \ A) g + 2 * #A = addDiffCount A A g + Fintype.card G`. -/
theorem addDiffCount_sdiff_univ {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (g : G) :
    addDiffCount (univ \ A) (univ \ A) g + 2 * #A = addDiffCount A A g + Fintype.card G := by
  rw [addDiffCount_eq_card_filter_add, addDiffCount_eq_card_filter_add]
  have h1 : #((univ \ A).filter fun b ↦ g + b ∈ univ \ A) =
      #((univ \ A).filter fun b ↦ g + b ∉ A) := congrArg card (filter_congr fun _ _ ↦ by simp)
  have hdisj : Disjoint ((univ \ A).filter fun b ↦ g + b ∉ A)
      ((univ \ A).filter fun b ↦ g + b ∈ A) := disjoint_filter.mpr fun _ _ hn hi ↦ hn hi
  have h2 : #((univ \ A).filter fun b ↦ g + b ∉ A) +
      #((univ \ A).filter fun b ↦ g + b ∈ A) = #(univ \ A) := by
    rw [← card_union_of_disjoint hdisj]
    refine congrArg card (ext fun b ↦ ?_); by_cases hb : g + b ∈ A <;> simp [hb]
  have hcard : #((univ : Finset G).filter fun b ↦ g + b ∈ A) = #A :=
    card_bij (fun b _ ↦ g + b) (fun _ hb ↦ (mem_filter.mp hb).2) (fun _ _ _ _ h ↦ add_left_cancel h)
      fun a ha ↦ ⟨-g + a, mem_filter.mpr ⟨mem_univ _, by simp [ha]⟩, by simp⟩
  have h3 : #(A.filter fun b ↦ g + b ∈ A) + #((univ \ A).filter fun b ↦ g + b ∈ A) = #A := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff_self_right),
      ← filter_union, union_sdiff_of_subset (subset_univ A), hcard]
  have h4 : #(univ \ A) + #A = Fintype.card G := by
    rw [card_sdiff_add_card_eq_card (subset_univ A), card_univ]
  omega

section DifferenceFamily

variable {ι G : Type*} [Fintype ι] [AddGroup G] [Fintype G] [DecidableEq G]

/-- Supplementary `(v; k; lam)`-difference family on a finite additive group `G`. -/
def IsSuppDifferenceFamily (v : ℕ) (k : ι → ℕ) (lam : ℕ) (X : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
    ∀ g : G, g ≠ 0 → ∑ i, addDiffCount (X i) (X i) g = lam

/-- Definitional unfolding of `Finset.IsSuppDifferenceFamily`. -/
theorem isSuppDifferenceFamily_def (v : ℕ) (k : ι → ℕ) (lam : ℕ) (X : ι → Finset G) :
    IsSuppDifferenceFamily v k lam X = (Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
      ∀ g : G, g ≠ 0 → ∑ i, addDiffCount (X i) (X i) g = lam) := by rfl

/-- Logical characterization of `Finset.IsSuppDifferenceFamily`. -/
@[simp, grind =] theorem isSuppDifferenceFamily_iff {v : ℕ} {k : ι → ℕ} {lam : ℕ}
    {X : ι → Finset G} :
    IsSuppDifferenceFamily v k lam X ↔ Fintype.card G = v ∧ (∀ i, #(X i) = k i) ∧
      ∀ g : G, g ≠ 0 → ∑ i, addDiffCount (X i) (X i) g = lam := Iff.rfl

/-- Group-order projection for `Finset.IsSuppDifferenceFamily`. -/
theorem IsSuppDifferenceFamily.card_group {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G}
    (hX : IsSuppDifferenceFamily v k lam X) : Fintype.card G = v := hX.1

/-- Block-size projection for `Finset.IsSuppDifferenceFamily`. -/
theorem IsSuppDifferenceFamily.card_block {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G}
    (hX : IsSuppDifferenceFamily v k lam X) (i : ι) : #(X i) = k i := hX.2.1 i

/-- Total difference-count projection for `Finset.IsSuppDifferenceFamily`. -/
theorem IsSuppDifferenceFamily.sum_addDiffCount_eq {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G}
    (hX : IsSuppDifferenceFamily v k lam X) {g : G} (hg : g ≠ 0) :
    ∑ i, addDiffCount (X i) (X i) g = lam := hX.2.2 g hg

/-- Every block size `k i` of a difference family on `G` satisfies `k i ≤ v`. -/
theorem IsSuppDifferenceFamily.card_block_le {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G}
    (hX : IsSuppDifferenceFamily v k lam X) (i : ι) : k i ≤ v := by
  rw [← hX.card_block i, ← hX.card_group]; exact card_le_univ (X i)

/-- Quadratic counting identity `∑ i, k i * (k i - 1) = lam * (v - 1)`. -/
theorem IsSuppDifferenceFamily.sum_mul_sub_one_eq {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G}
    (hX : IsSuppDifferenceFamily v k lam X) : ∑ i, k i * (k i - 1) = lam * (v - 1) := by
  calc ∑ i, k i * (k i - 1)
      = ∑ g ∈ (univ : Finset G).erase 0, ∑ i, addDiffCount (X i) (X i) g := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ hX.card_block i ▸ (sum_addDiffCount_erase_zero (X i)).symm
    _ = ∑ _g ∈ (univ : Finset G).erase 0, lam :=
          sum_congr rfl fun _ hg ↦ hX.sum_addDiffCount_eq (mem_erase.mp hg).1
    _ = lam * (v - 1) := by
          rw [sum_const, card_erase_of_mem (mem_univ (0 : G)), card_univ, hX.card_group,
            smul_eq_mul, Nat.mul_comm]

/-- Over a nontrivial group `G`, every block size satisfies `2 * k i₀ ≤ lam + v`. -/
theorem IsSuppDifferenceFamily.two_mul_le_add [Nontrivial G] {v : ℕ} {k : ι → ℕ} {lam : ℕ}
    {X : ι → Finset G} (hX : IsSuppDifferenceFamily v k lam X) (i₀ : ι) : 2 * k i₀ ≤ lam + v := by
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have h := addDiffCount_sdiff_univ (X i₀) g; rw [hX.card_block i₀, hX.card_group] at h
  have hle : addDiffCount (X i₀) (X i₀) g ≤ lam := by
    rw [← hX.sum_addDiffCount_eq hg]
    exact single_le_sum (f := fun i ↦ addDiffCount (X i) (X i) g) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i₀)
  omega

/-- Block complementation: replacing `X i₀` by `univ \ X i₀` over a nontrivial group `G`. -/
theorem IsSuppDifferenceFamily.compl_update [Nontrivial G] [DecidableEq ι] {v : ℕ} {k : ι → ℕ}
    {lam : ℕ} {X : ι → Finset G} (hX : IsSuppDifferenceFamily v k lam X) (i₀ : ι) :
    IsSuppDifferenceFamily v (Function.update k i₀ (v - k i₀)) (lam + v - 2 * k i₀)
      (Function.update X i₀ (univ \ X i₀)) := by
  refine ⟨hX.card_group, fun i ↦ ?_, fun g hg ↦ ?_⟩
  · by_cases hi : i = i₀
    · subst hi; simp [card_sdiff_of_subset (subset_univ _), hX.card_block i, hX.card_group]
    · simp [hi, hX.card_block i]
  · have hbound := hX.two_mul_le_add i₀
    have hcomp := addDiffCount_sdiff_univ (X i₀) g; rw [hX.card_block i₀, hX.card_group] at hcomp
    have hsum1 := add_sum_erase univ (fun i ↦ addDiffCount
      (Function.update X i₀ (univ \ X i₀) i) (Function.update X i₀ (univ \ X i₀) i) g)
      (mem_univ i₀)
    have hsum2 := add_sum_erase univ (fun i ↦ addDiffCount (X i) (X i) g) (mem_univ i₀)
    rw [hX.sum_addDiffCount_eq hg] at hsum2
    have herase : ∑ i ∈ univ.erase i₀, addDiffCount
        (Function.update X i₀ (univ \ X i₀) i) (Function.update X i₀ (univ \ X i₀) i) g =
        ∑ i ∈ univ.erase i₀, addDiffCount (X i) (X i) g :=
      sum_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]
    simp only [Function.update_self] at hsum1; omega

end DifferenceFamily

/-- Single-block difference families on `[Unique ι]` coincide with `(v, k default, lam)`-difference
sets. -/
theorem isSuppDifferenceFamily_unique_iff_isDifferenceSet {ι G : Type*} [Unique ι] [AddGroup G]
    [Fintype G] [DecidableEq G] {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G} :
    IsSuppDifferenceFamily v k lam X ↔ (X default).IsDifferenceSet v (k default) lam := by
  rw [isSuppDifferenceFamily_iff, isDifferenceSet_iff_addDiffCount]
  exact and_congr_right fun _ ↦ and_congr ⟨fun h ↦ h default, fun h i ↦ Unique.eq_default i ▸ h⟩
    (forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [Fintype.sum_unique])

/-- The order `(∑ i, (k i : ℤ)) - lam` of a supplementary difference family parameter tuple. -/
def differenceFamilyOrder {ι : Type*} [Fintype ι] (k : ι → ℕ) (lam : ℕ) : ℤ :=
  (∑ i, (k i : ℤ)) - (lam : ℤ)

/-- Definitional unfolding of `Finset.differenceFamilyOrder`. -/
theorem differenceFamilyOrder_def {ι : Type*} [Fintype ι] (k : ι → ℕ) (lam : ℕ) :
    differenceFamilyOrder k lam = (∑ i, (k i : ℤ)) - (lam : ℤ) := by rfl

/-- Evaluation of `Finset.differenceFamilyOrder`. -/
@[simp, grind =] theorem differenceFamilyOrder_apply {ι : Type*} [Fintype ι] (k : ι → ℕ)
    (lam : ℕ) : differenceFamilyOrder k lam = (∑ i, (k i : ℤ)) - (lam : ℤ) := by rfl

/-- `differenceFamilyOrder k lam = (v : ℤ)` holds if and only if `∑ i, k i = v + lam`. -/
theorem differenceFamilyOrder_eq_natCast_iff {ι : Type*} [Fintype ι] {k : ι → ℕ} {lam v : ℕ} :
    differenceFamilyOrder k lam = (v : ℤ) ↔ ∑ i, k i = v + lam := by
  rw [differenceFamilyOrder_apply, sub_eq_iff_eq_add, ← Nat.cast_sum, ← Nat.cast_add, Nat.cast_inj]

end Finset

namespace AddEquiv
/-- Transporting blocks along `e : G ≃+ H` preserves and reflects
`Finset.IsSuppDifferenceFamily`. -/
theorem isSuppDifferenceFamily_map_iff {ι G H : Type*} [Fintype ι] [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {v : ℕ}
    {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G} :
    Finset.IsSuppDifferenceFamily v k lam (fun i ↦ (X i).map e.toEmbedding) ↔
      Finset.IsSuppDifferenceFamily v k lam X := by
  have hcard : Fintype.card H = Fintype.card G := Fintype.card_congr e.toEquiv.symm
  simp only [Finset.isSuppDifferenceFamily_iff, hcard, Finset.card_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g' hg' ↦ ?_⟩
  · simpa only [Finset.addDiffCount_map_addEquiv] using h (e g) (by simpa using hg)
  · rw [(e.apply_symm_apply g').symm]
    simpa only [Finset.addDiffCount_map_addEquiv] using h (e.symm g') (by simpa using hg')
end AddEquiv

namespace Equiv
/-- Reindexing blocks along `σ : ι' ≃ ι` preserves and reflects `Finset.IsSuppDifferenceFamily`. -/
theorem isSuppDifferenceFamily_comp_iff {ι ι' G : Type*} [Fintype ι] [Fintype ι'] [AddGroup G]
    [Fintype G] [DecidableEq G] (σ : ι' ≃ ι) {v : ℕ} {k : ι → ℕ} {lam : ℕ} {X : ι → Finset G} :
    Finset.IsSuppDifferenceFamily v (k ∘ σ) lam (X ∘ σ) ↔
      Finset.IsSuppDifferenceFamily v k lam X := by
  simp only [Finset.isSuppDifferenceFamily_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦
    and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i' ↦ h (σ i')⟩
      (forall_congr' fun g ↦ imp_congr_right fun _ ↦ ?_)
  rw [Fintype.sum_equiv σ _ (fun i ↦ Finset.addDiffCount (X i) (X i) g) (fun _ ↦ rfl)]
end Equiv

/-! ### 2. Goethals–Seidel Parameter Sets, Lagrange Four-Squares & Skew Subsets -/

namespace Finset

/-- Arithmetic parameter condition `(v; k₀, k₁, k₂, k₃; lam)` for a Goethals–Seidel difference
family of order `v`. -/
def IsGoethalsSeidelParamSet (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) : Prop :=
  0 < v ∧ (∀ i, k i ≤ v) ∧ (∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1)) ∧
    differenceFamilyOrder k lam = (v : ℤ)

/-- Definitional unfolding of `Finset.IsGoethalsSeidelParamSet`. -/
theorem isGoethalsSeidelParamSet_def (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ) :
    IsGoethalsSeidelParamSet v k lam =
      (0 < v ∧ (∀ i, k i ≤ v) ∧ (∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1)) ∧
        differenceFamilyOrder k lam = (v : ℤ)) := by rfl

/-- Logical characterization of `Finset.IsGoethalsSeidelParamSet`. -/
@[simp, grind =] theorem isGoethalsSeidelParamSet_iff {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} :
    IsGoethalsSeidelParamSet v k lam ↔
      0 < v ∧ (∀ i, k i ≤ v) ∧ (∑ i : Fin 4, k i * (k i - 1) = lam * (v - 1)) ∧
        differenceFamilyOrder k lam = (v : ℤ) := Iff.rfl

/-- Positivity `0 < v` for a Goethals–Seidel parameter set. -/
theorem IsGoethalsSeidelParamSet.pos {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (h : IsGoethalsSeidelParamSet v k lam) : 0 < v := h.1

/-- Bound `k i ≤ v` for each block parameter of a Goethals–Seidel parameter set. -/
theorem IsGoethalsSeidelParamSet.le_card {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (h : IsGoethalsSeidelParamSet v k lam) (i : Fin 4) : k i ≤ v := h.2.1 i

/-- Sum identity `∑ i, k i = v + lam` for a Goethals–Seidel parameter set. -/
theorem IsGoethalsSeidelParamSet.sum_eq_add {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (h : IsGoethalsSeidelParamSet v k lam) : ∑ i : Fin 4, k i = v + lam :=
  differenceFamilyOrder_eq_natCast_iff.mp h.2.2.2

private lemma natCast_mul_sub_one (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by cases m <;> simp

private lemma four_squares_poly_id (V K₀ K₁ K₂ K₃ : ℤ) :
    (V - 2 * K₀) ^ 2 + (V - 2 * K₁) ^ 2 + (V - 2 * K₂) ^ 2 + (V - 2 * K₃) ^ 2 - 4 * V =
      4 * ((K₀ * (K₀ - 1) + K₁ * (K₁ - 1) + K₂ * (K₂ - 1) + K₃ * (K₃ - 1)) -
        (K₀ + K₁ + K₂ + K₃ - V) * (V - 1)) := by ring

/-- Four-squares identity `∑ i : Fin 4, (v - 2 * k i) ^ 2 = 4 * v`. -/
theorem IsGoethalsSeidelParamSet.sum_sub_two_mul_sq_eq {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    (h : IsGoethalsSeidelParamSet v k lam) :
    ∑ i : Fin 4, ((v : ℤ) - 2 * (k i : ℤ)) ^ 2 = 4 * (v : ℤ) := by
  rcases h with ⟨hv, _, hquad, hord⟩
  have hquadZ : ∑ i : Fin 4, (k i : ℤ) * ((k i : ℤ) - 1) = (lam : ℤ) * ((v : ℤ) - 1) := by
    have hcast : ((∑ i : Fin 4, k i * (k i - 1) : ℕ) : ℤ) = ((lam * (v - 1) : ℕ) : ℤ) :=
      congrArg Nat.cast hquad
    rw [Nat.cast_sum] at hcast; simp_rw [natCast_mul_sub_one] at hcast
    rw [hcast, Nat.cast_mul, Nat.cast_sub hv, Nat.cast_one]
  rw [differenceFamilyOrder_apply] at hord; rw [Fin.sum_univ_four] at hquadZ hord ⊢
  have hid := four_squares_poly_id (v : ℤ) (k 0) (k 1) (k 2) (k 3)
  rw [show (k 0 : ℤ) + k 1 + k 2 + k 3 - v = lam by linarith] at hid; linarith [hquadZ, hid]

/-- Equivalence between `IsGoethalsSeidelParamSet v k lam` and the four-squares relation. -/
theorem isGoethalsSeidelParamSet_iff_sum_sub_two_mul_sq_eq {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} :
    IsGoethalsSeidelParamSet v k lam ↔
      0 < v ∧ (∀ i, k i ≤ v) ∧ ∑ i : Fin 4, k i = v + lam ∧
        ∑ i : Fin 4, ((v : ℤ) - 2 * (k i : ℤ)) ^ 2 = 4 * (v : ℤ) := by
  refine ⟨fun h ↦ ⟨h.pos, h.le_card, h.sum_eq_add, h.sum_sub_two_mul_sq_eq⟩, ?_⟩
  rintro ⟨hv, hle, hsum, hsq⟩
  refine ⟨hv, hle, ?_, differenceFamilyOrder_eq_natCast_iff.mpr hsum⟩
  have hid := four_squares_poly_id (v : ℤ) (k 0) (k 1) (k 2) (k 3)
  have hsumZ : (k 0 : ℤ) + k 1 + k 2 + k 3 - v = lam := by
    have hcast : ((∑ i : Fin 4, k i : ℕ) : ℤ) = ((v + lam : ℕ) : ℤ) := congrArg Nat.cast hsum
    rw [Nat.cast_sum, Fin.sum_univ_four, Nat.cast_add] at hcast; linarith
  rw [hsumZ] at hid; rw [Fin.sum_univ_four] at hsq
  have hquadZ : ∑ i : Fin 4, (k i : ℤ) * ((k i : ℤ) - 1) = (lam : ℤ) * ((v : ℤ) - 1) := by
    rw [Fin.sum_univ_four]; linarith [hid, hsq]
  have hcast : ((∑ i : Fin 4, k i * (k i - 1) : ℕ) : ℤ) = ((lam * (v - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; simp_rw [natCast_mul_sub_one]
    rw [hquadZ, Nat.cast_mul, Nat.cast_sub hv, Nat.cast_one]
  exact Nat.cast_inj.mp hcast

/-- Constructing a Goethals–Seidel parameter set from `∑ i, (v - 2 * k i) ^ 2 = 4 * v` and
`v ≤ ∑ i, k i`. -/
theorem isGoethalsSeidelParamSet_of_sum_sub_two_mul_sq_eq {v : ℕ} {k : Fin 4 → ℕ}
    (hv : 0 < v) (hk : ∀ i, k i ≤ v) (hsum : v ≤ ∑ i : Fin 4, k i)
    (hsq : ∑ i : Fin 4, ((v : ℤ) - 2 * (k i : ℤ)) ^ 2 = 4 * (v : ℤ)) :
    IsGoethalsSeidelParamSet v k ((∑ i : Fin 4, k i) - v) := by
  rw [isGoethalsSeidelParamSet_iff_sum_sub_two_mul_sq_eq]; exact ⟨hv, hk, by omega, hsq⟩

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have : (q + q) ^ 2 = 2 * (2 * q ^ 2) := by ring
    omega
  · have : (2 * q + 1) ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by ring
    omega

private lemma exists_four_squares_four_mul_parity (v : ℕ) :
    ∃ x : Fin 4 → ℕ, (∑ i : Fin 4, x i ^ 2 = 4 * v) ∧ ∀ i : Fin 4, x i % 2 = v % 2 := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares v
  rcases Nat.mod_two_eq_zero_or_one v with hv0 | hv1
  · refine ⟨![2 * a, 2 * b, 2 * c, 2 * d], ?_, fun i ↦ by fin_cases i <;> simp [hv0]⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  · let z : Fin 4 → ℤ := ![(a : ℤ) + b + c + d, (a : ℤ) + b - c - d,
      (a : ℤ) - b + c - d, (a : ℤ) - b - c + d]
    refine ⟨fun i ↦ (z i).natAbs, ?_, ?_⟩
    · have hZ : ∑ i : Fin 4, ((z i).natAbs : ℤ) ^ 2 = 4 * (v : ℤ) := by
        rw [Fin.sum_univ_four]
        simp only [Int.natAbs_sq, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have habcdZ : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = v := by exact_mod_cast habcd
        linarith
      exact_mod_cast hZ
    · have hparZ : ((a : ℤ) + b + c + d) % 2 = 1 := by
        have hparN : (a + b + c + d) % 2 = 1 := by
          have := sq_mod_two a; have := sq_mod_two b
          have := sq_mod_two c; have := sq_mod_two d; omega
        exact_mod_cast hparN
      intro i; rw [hv1]; fin_cases i <;> (dsimp [z]; omega)

/-- **Lagrange Four-Square Existence for Goethals–Seidel Parameters** (half-order normalized):
for every `v ≥ 2`, there exist `k` and `lam` with `2 * k i ≤ v` and
`IsGoethalsSeidelParamSet v k lam`. -/
theorem exists_isGoethalsSeidelParamSet_le_half {v : ℕ} (hv : 2 ≤ v) :
    ∃ (k : Fin 4 → ℕ) (lam : ℕ), (∀ i, 2 * k i ≤ v) ∧ IsGoethalsSeidelParamSet v k lam := by
  by_cases hv4 : v < 4
  · interval_cases v
    · exact ⟨![0, 0, 1, 1], 0, fun i ↦ by fin_cases i <;> decide, isGoethalsSeidelParamSet_iff.mpr
        ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide, by decide⟩⟩
    · exact ⟨![0, 1, 1, 1], 0, fun i ↦ by fin_cases i <;> decide, isGoethalsSeidelParamSet_iff.mpr
        ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide, by decide⟩⟩
  · push Not at hv4
    obtain ⟨x, hsq, hmod⟩ := exists_four_squares_four_mul_parity v
    rw [Fin.sum_univ_four] at hsq
    have hx_le : ∀ i : Fin 4, x i ≤ v := fun i ↦ by
      have hi : x i ^ 2 ≤ 4 * v := by fin_cases i <;> dsimp <;> omega
      nlinarith [show 4 * v ≤ v ^ 2 by nlinarith]
    have hx_sum : x 0 + x 1 + x 2 + x 3 ≤ 2 * v := by
      have hsqZ : (x 0 : ℤ) ^ 2 + (x 1 : ℤ) ^ 2 + (x 2 : ℤ) ^ 2 + (x 3 : ℤ) ^ 2 = 4 * v := by
        exact_mod_cast hsq
      have hvZ : (4 : ℤ) ≤ v := by exact_mod_cast hv4
      have hcs : ((x 0 : ℤ) + x 1 + x 2 + x 3) ^ 2 ≤ (2 * (v : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg ((x 0 : ℤ) - x 1), sq_nonneg ((x 0 : ℤ) - x 2),
          sq_nonneg ((x 0 : ℤ) - x 3), sq_nonneg ((x 1 : ℤ) - x 2),
          sq_nonneg ((x 1 : ℤ) - x 3), sq_nonneg ((x 2 : ℤ) - x 3)]
      exact_mod_cast (show (x 0 : ℤ) + x 1 + x 2 + x 3 ≤ 2 * v by nlinarith)
    let k : Fin 4 → ℕ := fun i ↦ (v - x i) / 2
    have h2k : ∀ i : Fin 4, 2 * k i = v - x i := fun i ↦ by
      have := hx_le i; have := hmod i; dsimp [k]; omega
    have hk_half : ∀ i : Fin 4, 2 * k i ≤ v := fun i ↦ by rw [h2k i]; exact Nat.sub_le _ _
    have hk_le : ∀ i : Fin 4, k i ≤ v := fun i ↦ by have := hk_half i; omega
    have hk_sum : v ≤ ∑ i : Fin 4, k i := by
      rw [Fin.sum_univ_four]
      have := h2k 0; have := h2k 1; have := h2k 2; have := h2k 3
      have := hx_le 0; have := hx_le 1; have := hx_le 2; have := hx_le 3; omega
    have hk_sq : ∑ i : Fin 4, ((v : ℤ) - 2 * (k i : ℤ)) ^ 2 = 4 * (v : ℤ) := by
      have hsub : ∀ i : Fin 4, (v : ℤ) - 2 * (k i : ℤ) = x i := fun i ↦ by
        have := h2k i; have := hx_le i; omega
      simp_rw [hsub]; rw [Fin.sum_univ_four]; exact_mod_cast hsq
    exact ⟨k, (∑ i : Fin 4, k i) - v, hk_half,
      isGoethalsSeidelParamSet_of_sum_sub_two_mul_sq_eq (by omega) hk_le hk_sum hk_sq⟩

/-- Unconditional existence of Goethals–Seidel parameter sets for every `v > 0`. -/
theorem exists_isGoethalsSeidelParamSet {v : ℕ} (hv : 0 < v) :
    ∃ (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam := by
  rcases eq_or_ne v 1 with rfl | _
  · exact ⟨![1, 0, 0, 0], 0, isGoethalsSeidelParamSet_iff.mpr
      ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide, by decide⟩⟩
  · obtain ⟨k, lam, _, hp⟩ := exists_isGoethalsSeidelParamSet_le_half (v := v) (by omega)
    exact ⟨k, lam, hp⟩

section GSDifferenceFamily

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- A `4`-block Goethals–Seidel difference family of order `v` on `G`. -/
def IsGoethalsSeidelDifferenceFamily (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ)
    (X : Fin 4 → Finset G) : Prop :=
  IsSuppDifferenceFamily v k lam X ∧ differenceFamilyOrder k lam = (v : ℤ)

/-- Definitional unfolding of `Finset.IsGoethalsSeidelDifferenceFamily`. -/
theorem isGoethalsSeidelDifferenceFamily_def (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ)
    (X : Fin 4 → Finset G) :
    IsGoethalsSeidelDifferenceFamily v k lam X =
      (IsSuppDifferenceFamily v k lam X ∧ differenceFamilyOrder k lam = (v : ℤ)) := by rfl

/-- Logical characterization of `Finset.IsGoethalsSeidelDifferenceFamily`. -/
@[simp, grind =] theorem isGoethalsSeidelDifferenceFamily_iff {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} :
    IsGoethalsSeidelDifferenceFamily v k lam X ↔
      IsSuppDifferenceFamily v k lam X ∧ differenceFamilyOrder k lam = (v : ℤ) := Iff.rfl

/-- Underlying `IsSuppDifferenceFamily` projection. -/
theorem IsGoethalsSeidelDifferenceFamily.isSuppDifferenceFamily {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    IsSuppDifferenceFamily v k lam X := hX.1

/-- Order equation `differenceFamilyOrder k lam = v`. -/
theorem IsGoethalsSeidelDifferenceFamily.order_eq {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    differenceFamilyOrder k lam = (v : ℤ) := hX.2

/-- Every Goethals–Seidel difference family on `G` has a valid `IsGoethalsSeidelParamSet`. -/
theorem IsGoethalsSeidelDifferenceFamily.isGoethalsSeidelParamSet {v : ℕ} {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    IsGoethalsSeidelParamSet v k lam :=
  ⟨hX.1.card_group ▸ Fintype.card_pos, hX.1.card_block_le, hX.1.sum_mul_sub_one_eq, hX.2⟩

/-- Over a nontrivial group `G`, complementing block `i₀` preserves
`IsGoethalsSeidelDifferenceFamily`. -/
theorem IsGoethalsSeidelDifferenceFamily.compl_update [Nontrivial G] {v : ℕ} {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X)
    (i₀ : Fin 4) :
    IsGoethalsSeidelDifferenceFamily v (Function.update k i₀ (v - k i₀))
      (lam + v - 2 * k i₀) (Function.update X i₀ (univ \ X i₀)) := by
  refine ⟨hX.1.compl_update i₀, ?_⟩
  have hsum := differenceFamilyOrder_eq_natCast_iff.mp hX.2
  have hle := hX.1.card_block_le i₀; have hbound := hX.1.two_mul_le_add i₀
  rw [differenceFamilyOrder_eq_natCast_iff]
  have h1 := add_sum_erase univ (Function.update k i₀ (v - k i₀)) (mem_univ i₀)
  have h2 := add_sum_erase univ k (mem_univ i₀)
  have herase : ∑ i ∈ univ.erase i₀, Function.update k i₀ (v - k i₀) i =
      ∑ i ∈ univ.erase i₀, k i := sum_congr rfl fun i hi ↦ by simp [ne_of_mem_erase hi]
  simp only [Function.update_self] at h1; omega

private lemma compl_if_gt_half [Nontrivial G] {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) (i₀ : Fin 4) :
    ∃ (k' : Fin 4 → ℕ) (lam' : ℕ) (X' : Fin 4 → Finset G),
      IsGoethalsSeidelDifferenceFamily v k' lam' X' ∧
        2 * k' i₀ ≤ v ∧ ∀ j : Fin 4, j ≠ i₀ → k' j = k j := by
  by_cases hi : 2 * k i₀ ≤ v
  · exact ⟨k, lam, X, hX, hi, fun _ _ ↦ rfl⟩
  · refine ⟨Function.update k i₀ (v - k i₀), lam + v - 2 * k i₀,
      Function.update X i₀ (univ \ X i₀), hX.compl_update i₀, ?_, fun _ hj ↦ by simp [hj]⟩
    simp only [Function.update_self]; omega

/-- Over a nontrivial group `G`, complementing blocks exceeding `v / 2` normalizes any
Goethals–Seidel difference family to one satisfying `∀ i, 2 * k' i ≤ v`. -/
theorem IsGoethalsSeidelDifferenceFamily.exists_le_half [Nontrivial G] {v : ℕ} {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    ∃ (k' : Fin 4 → ℕ) (lam' : ℕ) (X' : Fin 4 → Finset G),
      (∀ i, 2 * k' i ≤ v) ∧ IsGoethalsSeidelDifferenceFamily v k' lam' X' := by
  obtain ⟨k₁, l₁, X₁, h₁, hb0, _⟩ := compl_if_gt_half hX 0
  obtain ⟨k₂, l₂, X₂, h₂, hb1, eq₂⟩ := compl_if_gt_half h₁ 1
  obtain ⟨k₃, l₃, X₃, h₃, hb2, eq₃⟩ := compl_if_gt_half h₂ 2
  obtain ⟨k₄, l₄, X₄, h₄, hb3, eq₄⟩ := compl_if_gt_half h₃ 3
  refine ⟨k₄, l₄, X₄, fun i ↦ ?_, h₄⟩
  fin_cases i <;> dsimp
  · rw [eq₄ 0 (by decide), eq₃ 0 (by decide), eq₂ 0 (by decide)]; exact hb0
  · rw [eq₄ 1 (by decide), eq₃ 1 (by decide)]; exact hb1
  · rw [eq₄ 2 (by decide)]; exact hb2
  · exact hb3

/-- A subset `D ⊆ G` is a **skew subset** if `0 ∉ D`, `Disjoint D (-D)`, and
`D ∪ (-D) ∪ {0} = univ`. -/
def IsSkewSubset (D : Finset G) : Prop :=
  (0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ (-D) ∪ {0} = Finset.univ

/-- Definitional unfolding of `Finset.IsSkewSubset`. -/
theorem isSkewSubset_def (D : Finset G) :
    D.IsSkewSubset = ((0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ (-D) ∪ {0} = Finset.univ) := by rfl

/-- Logical characterization of `Finset.IsSkewSubset`. -/
@[simp, grind =] theorem isSkewSubset_iff {D : Finset G} :
    D.IsSkewSubset ↔ (0 : G) ∉ D ∧ Disjoint D (-D) ∧ D ∪ (-D) ∪ {0} = Finset.univ := Iff.rfl

/-- `0 ∉ D` for a skew subset `D`. -/
theorem IsSkewSubset.zero_notMem {D : Finset G} (hD : D.IsSkewSubset) : (0 : G) ∉ D := hD.1

/-- `Disjoint D (-D)` for a skew subset `D`. -/
theorem IsSkewSubset.disjoint_neg {D : Finset G} (hD : D.IsSkewSubset) : Disjoint D (-D) := hD.2.1

/-- Partition union `D ∪ (-D) ∪ {0} = univ` for a skew subset `D`. -/
theorem IsSkewSubset.union_neg_union_zero {D : Finset G} (hD : D.IsSkewSubset) :
    D ∪ (-D) ∪ {0} = Finset.univ := hD.2.2

/-- For any nonzero `g ∈ G` and skew subset `D`, `-g ∈ D ↔ g ∉ D`. -/
theorem IsSkewSubset.mem_neg_iff_notMem {D : Finset G} (hD : D.IsSkewSubset) {g : G}
    (hg : g ≠ 0) : -g ∈ D ↔ g ∉ D := by
  refine ⟨fun hng hgD ↦ Finset.disjoint_left.mp hD.disjoint_neg hgD (by simpa using hng),
    fun hgD ↦ ?_⟩
  rcases mem_union.mp (hD.union_neg_union_zero.symm ▸ mem_univ g) with h1 | h0
  · rcases mem_union.mp h1 with hD' | hnegD
    · exact absurd hD' hgD
    · simpa using hnegD
  · exact absurd (mem_singleton.mp h0) hg

/-- A skew subset `D ⊆ G` satisfies `2 * #D + 1 = Fintype.card G`. -/
theorem IsSkewSubset.two_mul_card_add_one {D : Finset G} (hD : D.IsSkewSubset) :
    2 * #D + 1 = Fintype.card G := by
  have hdisj0 : Disjoint (D ∪ -D) {0} := by
    rw [disjoint_singleton_right, mem_union, not_or]
    exact ⟨hD.zero_notMem, by simpa using hD.zero_notMem⟩
  have hu := congrArg card hD.union_neg_union_zero
  rw [card_union_of_disjoint hdisj0, card_union_of_disjoint hD.disjoint_neg, card_neg,
    card_singleton, card_univ] at hu; omega

/-- The ambient group of any skew subset has odd order. -/
theorem IsSkewSubset.odd_card {D : Finset G} (hD : D.IsSkewSubset) : Odd (Fintype.card G) :=
  ⟨#D, hD.two_mul_card_add_one.symm⟩

end GSDifferenceFamily
end Finset

/-! ### 3. The Goethals–Seidel `4 × 4` Array & Plug-In Theorems -/

namespace Matrix

section ArrayDefs

variable {m R : Type*} [Mul R] [AddCommMonoid R] [Neg R] [Fintype m]

/-- Block selector for the `4 × 4` Goethals–Seidel plug-in array (Goethals and Seidel, 1970). -/
def goethalsSeidelBlock (A₀ A₁ A₂ A₃ P : Matrix m m R) : Fin 4 → Fin 4 → Matrix m m R
  | ⟨0, _⟩, ⟨0, _⟩ => A₀        | ⟨0, _⟩, ⟨1, _⟩ => A₁ * P
  | ⟨0, _⟩, ⟨2, _⟩ => A₂ * P    | ⟨0, _⟩, ⟨3, _⟩ => A₃ * P
  | ⟨1, _⟩, ⟨0, _⟩ => -(A₁ * P) | ⟨1, _⟩, ⟨1, _⟩ => A₀
  | ⟨1, _⟩, ⟨2, _⟩ => -(P * A₃) | ⟨1, _⟩, ⟨3, _⟩ => P * A₂
  | ⟨2, _⟩, ⟨0, _⟩ => -(A₂ * P) | ⟨2, _⟩, ⟨1, _⟩ => P * A₃
  | ⟨2, _⟩, ⟨2, _⟩ => A₀        | ⟨2, _⟩, ⟨3, _⟩ => -(P * A₁)
  | ⟨3, _⟩, ⟨0, _⟩ => -(A₃ * P) | ⟨3, _⟩, ⟨1, _⟩ => -(P * A₂)
  | ⟨3, _⟩, ⟨2, _⟩ => P * A₁    | ⟨3, _⟩, ⟨3, _⟩ => A₀

/-- `(0, 0)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_zero_zero (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 0 0 = A₀ := by rfl

/-- `(0, 1)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_zero_one (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 0 1 = A₁ * P := by rfl

/-- `(0, 2)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_zero_two (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 0 2 = A₂ * P := by rfl

/-- `(0, 3)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_zero_three (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 0 3 = A₃ * P := by rfl

/-- `(1, 0)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_one_zero (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 1 0 = -(A₁ * P) := by rfl

/-- `(1, 1)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_one_one (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 1 1 = A₀ := by rfl

/-- `(1, 2)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_one_two (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 1 2 = -(P * A₃) := by rfl

/-- `(1, 3)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_one_three (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 1 3 = P * A₂ := by rfl

/-- `(2, 0)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_two_zero (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 2 0 = -(A₂ * P) := by rfl

/-- `(2, 1)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_two_one (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 2 1 = P * A₃ := by rfl

/-- `(2, 2)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_two_two (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 2 2 = A₀ := by rfl

/-- `(2, 3)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_two_three (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 2 3 = -(P * A₁) := by rfl

/-- `(3, 0)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_three_zero (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 3 0 = -(A₃ * P) := by rfl

/-- `(3, 1)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_three_one (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 3 1 = -(P * A₂) := by rfl

/-- `(3, 2)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_three_two (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 3 2 = P * A₁ := by rfl

/-- `(3, 3)` block of `Matrix.goethalsSeidelBlock`. -/
@[simp, grind =] theorem goethalsSeidelBlock_three_three (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelBlock A₀ A₁ A₂ A₃ P 3 3 = A₀ := by rfl

/-- **Goethals–Seidel plug-in array** (Goethals and Seidel, 1970) indexed by `Fin 4 × m`. -/
def goethalsSeidelArray (A₀ A₁ A₂ A₃ P : Matrix m m R) : Matrix (Fin 4 × m) (Fin 4 × m) R :=
  Matrix.of fun p q ↦ goethalsSeidelBlock A₀ A₁ A₂ A₃ P p.1 q.1 p.2 q.2

/-- Definitional unfolding of `Matrix.goethalsSeidelArray`. -/
theorem goethalsSeidelArray_def (A₀ A₁ A₂ A₃ P : Matrix m m R) :
    goethalsSeidelArray A₀ A₁ A₂ A₃ P =
      Matrix.of fun p q ↦ goethalsSeidelBlock A₀ A₁ A₂ A₃ P p.1 q.1 p.2 q.2 := by rfl

/-- Entrywise evaluation of `Matrix.goethalsSeidelArray`. -/
@[simp, grind =] theorem goethalsSeidelArray_apply (A₀ A₁ A₂ A₃ P : Matrix m m R)
    (p q : Fin 4 × m) : goethalsSeidelArray A₀ A₁ A₂ A₃ P p q =
      goethalsSeidelBlock A₀ A₁ A₂ A₃ P p.1 q.1 p.2 q.2 := by rfl

end ArrayDefs

/-- Goethals–Seidel plug-in matrix on `Fin (4 * n)` using `Matrix.exchangeMatrix n R`. -/
def goethalsSeidelMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) R) : Matrix (Fin (4 * n)) (Fin (4 * n)) R :=
  (goethalsSeidelArray A₀ A₁ A₂ A₃ (Matrix.exchangeMatrix n R)).reindex
    finProdFinEquiv finProdFinEquiv

/-- Definitional unfolding of `Matrix.goethalsSeidelMatrix`. -/
theorem goethalsSeidelMatrix_def {n : ℕ} {R : Type*} [CommRing R]
    (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) R) :
    goethalsSeidelMatrix A₀ A₁ A₂ A₃ =
      (goethalsSeidelArray A₀ A₁ A₂ A₃ (Matrix.exchangeMatrix n R)).reindex
        finProdFinEquiv finProdFinEquiv := by rfl

/-- Entrywise evaluation of `Matrix.goethalsSeidelMatrix`. -/
@[simp, grind =] theorem goethalsSeidelMatrix_apply {n : ℕ} {R : Type*} [CommRing R]
    (A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) R) (i j : Fin (4 * n)) :
    goethalsSeidelMatrix A₀ A₁ A₂ A₃ i j =
      goethalsSeidelBlock A₀ A₁ A₂ A₃ (Matrix.exchangeMatrix n R)
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by rfl

section PlugInTrace
variable {m : Type*} [Fintype m]
private def diagSum (M : Matrix m m ℤ) : ℤ := ∑ r : m, M r r

private lemma diagSum_add (X Y : Matrix m m ℤ) : diagSum (X + Y) = diagSum X + diagSum Y :=
  Finset.sum_add_distrib

private lemma diagSum_sub (X Y : Matrix m m ℤ) : diagSum (X - Y) = diagSum X - diagSum Y :=
  Finset.sum_sub_distrib _ _

private lemma sum_diagSum {ι : Type*} [Fintype ι] (f : ι → Matrix m m ℤ) :
    ∑ i, diagSum (f i) = diagSum (∑ i, f i) := by
  simp only [diagSum, Matrix.sum_apply]; exact Finset.sum_comm

private lemma diagSum_mul_comm (X Y : Matrix m m ℤ) : diagSum (X * Y) = diagSum (Y * X) := by
  simp only [diagSum, Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma diagSum_mul_transpose_eq_sq_sum (M : Matrix m m ℤ) :
    diagSum (M * Mᵀ) = ∑ r : m, ∑ s : m, (M r s) ^ 2 := by
  simp only [diagSum, Matrix.mul_apply, Matrix.transpose_apply, sq]
end PlugInTrace

section PlugIn

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma twist_left_eq_transpose_mul {X P : Matrix m m ℤ} (hP2 : P * P = 1)
    (hXP : X * P = P * Xᵀ) : P * X = Xᵀ * P := by
  calc P * X = P * ((X * P) * P) := by rw [Matrix.mul_assoc, hP2, mul_one]
    _ = (P * P) * (Xᵀ * P) := by rw [hXP]; simp only [Matrix.mul_assoc]
    _ = Xᵀ * P := by rw [hP2, one_mul]

private lemma conj_P_mul_transpose {X P : Matrix m m ℤ} (hP2 : P * P = 1)
    (hXP : X * P = P * Xᵀ) : P * (X * Xᵀ) * P = Xᵀ * X := by
  calc P * (X * Xᵀ) * P = (P * X) * (Xᵀ * P) := by simp only [Matrix.mul_assoc]
    _ = (Xᵀ * P) * (P * X) := by rw [twist_left_eq_transpose_mul hP2 hXP]
    _ = Xᵀ * ((P * P) * X) := by simp only [Matrix.mul_assoc]
    _ = Xᵀ * X := by rw [hP2, one_mul]

private lemma star_comm_of_commute_of_gram_sum {B : Fin 4 → Matrix m m ℤ} {P : Matrix m m ℤ}
    {c : ℤ} (hcomm : ∀ i j : Fin 4, B i * B j = B j * B i) (hP2 : P * P = 1)
    (hBP : ∀ i : Fin 4, B i * P = P * (B i)ᵀ)
    (hgram : ∑ i : Fin 4, B i * (B i)ᵀ = c • (1 : Matrix m m ℤ)) (i₀ j₀ : Fin 4) :
    B i₀ * (B j₀)ᵀ = (B j₀)ᵀ * B i₀ := by
  have hgramT : ∑ i : Fin 4, (B i)ᵀ * B i = c • (1 : Matrix m m ℤ) := by
    calc ∑ i : Fin 4, (B i)ᵀ * B i
        = ∑ i : Fin 4, P * (B i * (B i)ᵀ) * P :=
            Finset.sum_congr rfl fun i _ ↦ (conj_P_mul_transpose hP2 (hBP i)).symm
      _ = P * (∑ i : Fin 4, B i * (B i)ᵀ) * P := by rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = c • (1 : Matrix m m ℤ) := by rw [hgram, Matrix.mul_smul, mul_one, Matrix.smul_mul, hP2]
  let C : Fin 4 → Fin 4 → Matrix m m ℤ := fun i j ↦ B i * (B j)ᵀ - (B j)ᵀ * B i
  have htr0 : ∑ i : Fin 4, ∑ j : Fin 4, diagSum (C i j * (C i j)ᵀ) = 0 := by
    have hexp : ∀ i j : Fin 4, diagSum (C i j * (C i j)ᵀ) =
        diagSum ((B i)ᵀ * B i * ((B j)ᵀ * B j)) - diagSum (B i * (B i)ᵀ * ((B j)ᵀ * B j)) -
          diagSum ((B j)ᵀ * B j * (B i * (B i)ᵀ)) + diagSum (B j * (B j)ᵀ * (B i * (B i)ᵀ)) := by
      intro i j
      have h2 : (B j)ᵀ * ((B i)ᵀ * B j) = (B i)ᵀ * ((B j)ᵀ * B j) := by
        rw [← Matrix.mul_assoc, ← transpose_mul, hcomm i j, transpose_mul, Matrix.mul_assoc]
      have h3 : B i * (B j * (B i)ᵀ) = B j * (B i * (B i)ᵀ) := by
        rw [← Matrix.mul_assoc, hcomm i j, Matrix.mul_assoc]
      have hexpM : C i j * (C i j)ᵀ =
          B i * (B j)ᵀ * B j * (B i)ᵀ - B i * (B i)ᵀ * ((B j)ᵀ * B j) -
            (B j)ᵀ * B j * (B i * (B i)ᵀ) + (B j)ᵀ * (B i * (B i)ᵀ) * B j := by
        dsimp only [C]
        simp only [transpose_sub, transpose_mul, transpose_transpose, sub_mul, mul_sub,
          Matrix.mul_assoc]
        rw [h2, h3]; abel
      rw [hexpM, diagSum_add, diagSum_sub, diagSum_sub]
      rw [show diagSum (B i * (B j)ᵀ * B j * (B i)ᵀ) = diagSum ((B i)ᵀ * B i * ((B j)ᵀ * B j)) by
        rw [diagSum_mul_comm]; simp only [Matrix.mul_assoc]]
      rw [show diagSum ((B j)ᵀ * (B i * (B i)ᵀ) * B j) = diagSum (B j * (B j)ᵀ * (B i * (B i)ᵀ)) by
        rw [diagSum_mul_comm]; simp only [Matrix.mul_assoc]]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_diagSum]
    have hs1 : (∑ x : Fin 4, ∑ j : Fin 4, (B x)ᵀ * B x * ((B j)ᵀ * B j)) =
        (c • 1) * (c • (1 : Matrix m m ℤ)) := by
      simp_rw [← Matrix.mul_sum, ← Matrix.sum_mul, hgramT]
    have hs2 : (∑ x : Fin 4, ∑ j : Fin 4, B x * (B x)ᵀ * ((B j)ᵀ * B j)) =
        (c • 1) * (c • (1 : Matrix m m ℤ)) := by
      simp_rw [← Matrix.mul_sum, ← Matrix.sum_mul, hgram, hgramT]
    have hs3 : (∑ x : Fin 4, ∑ j : Fin 4, (B j)ᵀ * B j * (B x * (B x)ᵀ)) =
        (c • 1) * (c • (1 : Matrix m m ℤ)) := by
      rw [Finset.sum_comm]; simp_rw [← Matrix.mul_sum, ← Matrix.sum_mul, hgramT, hgram]
    have hs4 : (∑ x : Fin 4, ∑ j : Fin 4, B j * (B j)ᵀ * (B x * (B x)ᵀ)) =
        (c • 1) * (c • (1 : Matrix m m ℤ)) := by
      rw [Finset.sum_comm]; simp_rw [← Matrix.mul_sum, ← Matrix.sum_mul, hgram]
    rw [hs1, hs2, hs3, hs4]; ring
  simp_rw [diagSum_mul_transpose_eq_sq_sum] at htr0
  have hij0 : ∑ r : m, ∑ s : m, (C i₀ j₀ r s) ^ 2 = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg (C i j r s)).mp htr0
      i₀ (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun r _ ↦
      Finset.sum_nonneg fun s _ ↦ sq_nonneg (C i₀ j r s)).mp h1 j₀ (Finset.mem_univ _)
  ext r s
  have hrs0 : (C i₀ j₀ r s) ^ 2 = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ Finset.sum_nonneg fun s' _ ↦
      sq_nonneg (C i₀ j₀ r' s')).mp hij0 r (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ sq_nonneg (C i₀ j₀ r s')).mp h1 s
      (Finset.mem_univ _)
  simpa [C, sub_eq_zero] using sq_eq_zero_iff.mp hrs0

private lemma goethalsSeidelBlock_row_orthog {A₀ A₁ A₂ A₃ P : Matrix m m ℤ}
    (h01 : Commute A₀ A₁) (h02 : Commute A₀ A₂) (h03 : Commute A₀ A₃)
    (h12 : Commute A₁ A₂) (h13 : Commute A₁ A₃) (h23 : Commute A₂ A₃)
    (hPsym : P.IsSymm) (hP2 : P * P = 1)
    (h0P : A₀ * P = P * A₀ᵀ) (h1P : A₁ * P = P * A₁ᵀ)
    (h2P : A₂ * P = P * A₂ᵀ) (h3P : A₃ * P = P * A₃ᵀ)
    (hgram : A₀ * A₀ᵀ + A₁ * A₁ᵀ + A₂ * A₂ᵀ + A₃ * A₃ᵀ = (4 * Fintype.card m : ℤ) • 1)
    (r s : Fin 4) :
    ∑ t : Fin 4,
      goethalsSeidelBlock A₀ A₁ A₂ A₃ P r t * (goethalsSeidelBlock A₀ A₁ A₂ A₃ P s t)ᵀ =
        if r = s then (4 * Fintype.card m : ℤ) • 1 else 0 := by
  let B : Fin 4 → Matrix m m ℤ := ![A₀, A₁, A₂, A₃]
  have hBcomm : ∀ i j : Fin 4, B i * B j = B j * B i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [B, h01.eq, h02.eq, h03.eq, h12.eq, h13.eq, h23.eq]
  have hBP : ∀ i : Fin 4, B i * P = P * (B i)ᵀ := fun i ↦ by
    fin_cases i <;> simp [B, h0P, h1P, h2P, h3P]
  have hsc := star_comm_of_commute_of_gram_sum hBcomm hP2 hBP
    (by rw [Fin.sum_univ_four]; exact hgram)
  have hPsym' : Pᵀ = P := hPsym
  have hXP_sym : ∀ {X : Matrix m m ℤ}, X * P = P * Xᵀ → (X * P)ᵀ = X * P := fun h ↦ by
    rw [transpose_mul, hPsym', h]
  have hPX_sym : ∀ {X : Matrix m m ℤ}, X * P = P * Xᵀ → (P * X)ᵀ = P * X := fun h ↦ by
    rw [transpose_mul, hPsym', twist_left_eq_transpose_mul hP2 h]
  have hXP_XP : ∀ X Y : Matrix m m ℤ, (X * P) * (Y * P)ᵀ = X * Yᵀ := fun X Y ↦ by
    rw [transpose_mul, hPsym', Matrix.mul_assoc, ← Matrix.mul_assoc P, hP2, one_mul]
  have hPX_gram : ∀ {X : Matrix m m ℤ}, X * P = P * Xᵀ → X * Xᵀ = Xᵀ * X →
      (P * X) * (P * X)ᵀ = X * Xᵀ := fun {X} hX hn ↦ by
    calc (P * X) * (P * X)ᵀ = P * (X * Xᵀ) * P := by
          rw [transpose_mul, hPsym']; simp only [Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [conj_P_mul_transpose hP2 hX, hn]
  have hPXY : ∀ {X Y : Matrix m m ℤ}, X * P = P * Xᵀ → Y * P = P * Yᵀ →
      (P * X) * (P * Y)ᵀ = Xᵀ * Y := fun hX hY ↦ by
    rw [hPX_sym hY, twist_left_eq_transpose_mul hP2 hX, Matrix.mul_assoc,
      ← Matrix.mul_assoc P, hP2, one_mul]
  have hXP_PX : ∀ {X Y : Matrix m m ℤ}, Y * P = P * Yᵀ → (X * P) * (P * Y)ᵀ = X * Y :=
    fun hY ↦ by rw [hPX_sym hY, Matrix.mul_assoc, ← Matrix.mul_assoc P, hP2, one_mul]
  have h0_XP : ∀ {Y : Matrix m m ℤ}, Y * P = P * Yᵀ → A₀ * (Y * P)ᵀ = (A₀ * Y) * P :=
    fun hY ↦ by rw [hXP_sym hY, Matrix.mul_assoc]
  have hXP_0 : ∀ X : Matrix m m ℤ, (X * P) * A₀ᵀ = (X * A₀) * P := fun X ↦ by
    rw [Matrix.mul_assoc, ← h0P, Matrix.mul_assoc]
  have h0_PX : ∀ {Y : Matrix m m ℤ}, Y * P = P * Yᵀ → A₀ * (P * Y)ᵀ = P * (A₀ᵀ * Y) :=
    fun hY ↦ by rw [hPX_sym hY, ← Matrix.mul_assoc, h0P, Matrix.mul_assoc]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    fin_cases r <;> rw [Fin.sum_univ_four] <;> dsimp only [goethalsSeidelBlock] <;>
      simp only [transpose_neg, neg_mul, mul_neg, neg_neg, hXP_XP, hPX_gram h1P (hsc 1 1),
        hPX_gram h2P (hsc 2 2), hPX_gram h3P (hsc 3 3), ← hgram] <;> abel
  · simp only [hrs, ↓reduceIte]
    suffices hlt : ∀ {u w : Fin 4}, u < w →
        ∑ t : Fin 4, goethalsSeidelBlock A₀ A₁ A₂ A₃ P u t *
          (goethalsSeidelBlock A₀ A₁ A₂ A₃ P w t)ᵀ = 0 by
      rcases lt_trichotomy r s with h | rfl | h
      · exact hlt h
      · exact absurd rfl hrs
      · rw [← transpose_eq_zero, transpose_sum]
        simp_rw [transpose_mul, transpose_transpose]; exact hlt h
    intro u w huw
    fin_cases u <;> fin_cases w
    all_goals try (exfalso; revert huw; decide)
    all_goals
      rw [Fin.sum_univ_four]; dsimp only [goethalsSeidelBlock]
      simp only [transpose_neg, mul_neg, neg_mul, neg_neg, h0_XP h1P, h0_XP h2P, h0_XP h3P,
        hXP_0, hXP_PX h1P, hXP_PX h2P, hXP_PX h3P, hXP_XP, h0_PX h1P, h0_PX h2P, h0_PX h3P,
        hPXY h2P h1P, hPXY h3P h1P, hPXY h3P h2P, Matrix.mul_assoc P A₁ A₀ᵀ,
        Matrix.mul_assoc P A₂ A₀ᵀ, Matrix.mul_assoc P A₃ A₀ᵀ, h01.eq, h02.eq, h03.eq, h12.eq,
        h13.eq, h23.eq, show A₁ * A₀ᵀ = A₀ᵀ * A₁ from hsc 1 0,
        show A₂ * A₀ᵀ = A₀ᵀ * A₂ from hsc 2 0, show A₃ * A₀ᵀ = A₀ᵀ * A₃ from hsc 3 0,
        show A₁ * A₂ᵀ = A₂ᵀ * A₁ from hsc 1 2, show A₁ * A₃ᵀ = A₃ᵀ * A₁ from hsc 1 3,
        show A₂ * A₃ᵀ = A₃ᵀ * A₂ from hsc 2 3]
      abel

/-- **Goethals–Seidel Plug-In Theorem** (Goethals and Seidel, 1970). -/
theorem isHadamard_goethalsSeidelArray {A₀ A₁ A₂ A₃ P : Matrix m m ℤ}
    (h01 : Commute A₀ A₁) (h02 : Commute A₀ A₂) (h03 : Commute A₀ A₃)
    (h12 : Commute A₁ A₂) (h13 : Commute A₁ A₃) (h23 : Commute A₂ A₃)
    (hpm0 : A₀.IsPmOne)
    (hpm1R : (A₁ * P).IsPmOne) (hpm2R : (A₂ * P).IsPmOne) (hpm3R : (A₃ * P).IsPmOne)
    (hpm1L : (P * A₁).IsPmOne) (hpm2L : (P * A₂).IsPmOne) (hpm3L : (P * A₃).IsPmOne)
    (hPsym : P.IsSymm) (hP2 : P * P = 1)
    (h0P : A₀ * P = P * A₀ᵀ) (h1P : A₁ * P = P * A₁ᵀ)
    (h2P : A₂ * P = P * A₂ᵀ) (h3P : A₃ * P = P * A₃ᵀ)
    (hgram : A₀ * A₀ᵀ + A₁ * A₁ᵀ + A₂ * A₂ᵀ + A₃ * A₃ᵀ = (4 * Fintype.card m : ℤ) • 1) :
    (goethalsSeidelArray A₀ A₁ A₂ A₃ P).IsHadamard := by
  rw [isHadamard_int_iff_isPmOne]
  refine ⟨fun ⟨r, i⟩ ⟨s, j⟩ ↦ ?_, ?_⟩
  · rw [goethalsSeidelArray_apply]
    fin_cases r <;> fin_cases s <;> dsimp [goethalsSeidelBlock] <;>
      (first
        | exact hpm0 i j | exact hpm1R i j | exact hpm2R i j | exact hpm3R i j
        | exact hpm1R.neg i j | exact hpm2R.neg i j | exact hpm3R.neg i j
        | exact hpm1L i j | exact hpm2L i j | exact hpm3L i j
        | exact hpm1L.neg i j | exact hpm2L.neg i j | exact hpm3L.neg i j)
  · ext ⟨r, i⟩ ⟨s, k⟩
    have hsum := goethalsSeidelBlock_row_orthog h01 h02 h03 h12 h13 h23 hPsym hP2
      h0P h1P h2P h3P hgram r s
    calc ((goethalsSeidelArray A₀ A₁ A₂ A₃ P) *
          (goethalsSeidelArray A₀ A₁ A₂ A₃ P)ᵀ) (r, i) (s, k)
        = (∑ t : Fin 4, goethalsSeidelBlock A₀ A₁ A₂ A₃ P r t *
            (goethalsSeidelBlock A₀ A₁ A₂ A₃ P s t)ᵀ) i k := by
          rw [Matrix.sum_apply]; simp [Matrix.mul_apply, Fintype.sum_prod_type]
      _ = (if r = s then (4 * Fintype.card m : ℤ) • (1 : Matrix m m ℤ) else 0) i k :=
          congr($hsum i k)
      _ = ((Fintype.card (Fin 4 × m) : ℤ) •
            (1 : Matrix (Fin 4 × m) (Fin 4 × m) ℤ)) (r, i) (s, k) := by
          by_cases hrs : r = s
          · subst hrs; by_cases hik : i = k <;> simp [hik]
          · simp [hrs]

/-- **Skew-Hadamard Goethals–Seidel Plug-In Theorem**: if `A₀ + A₀ᵀ = 2 • 1`, then
`goethalsSeidelArray A₀ A₁ A₂ A₃ P` is skew-Hadamard. -/
theorem isSkewHadamard_goethalsSeidelArray {A₀ A₁ A₂ A₃ P : Matrix m m ℤ}
    (h01 : Commute A₀ A₁) (h02 : Commute A₀ A₂) (h03 : Commute A₀ A₃)
    (h12 : Commute A₁ A₂) (h13 : Commute A₁ A₃) (h23 : Commute A₂ A₃)
    (hpm0 : A₀.IsPmOne)
    (hpm1R : (A₁ * P).IsPmOne) (hpm2R : (A₂ * P).IsPmOne) (hpm3R : (A₃ * P).IsPmOne)
    (hpm1L : (P * A₁).IsPmOne) (hpm2L : (P * A₂).IsPmOne) (hpm3L : (P * A₃).IsPmOne)
    (hPsym : P.IsSymm) (hP2 : P * P = 1)
    (h0P : A₀ * P = P * A₀ᵀ) (h1P : A₁ * P = P * A₁ᵀ)
    (h2P : A₂ * P = P * A₂ᵀ) (h3P : A₃ * P = P * A₃ᵀ)
    (hgram : A₀ * A₀ᵀ + A₁ * A₁ᵀ + A₂ * A₂ᵀ + A₃ * A₃ᵀ = (4 * Fintype.card m : ℤ) • 1)
    (hskew : A₀ + A₀ᵀ = (2 : ℤ) • 1) :
    (goethalsSeidelArray A₀ A₁ A₂ A₃ P).IsSkewHadamard := by
  rw [isSkewHadamard_iff]
  refine ⟨isHadamard_goethalsSeidelArray h01 h02 h03 h12 h13 h23 hpm0 hpm1R hpm2R hpm3R
    hpm1L hpm2L hpm3L hPsym hP2 h0P h1P h2P h3P hgram, ?_⟩
  have hPsym' : Pᵀ = P := hPsym
  have hXP_sym : ∀ {X : Matrix m m ℤ}, X * P = P * Xᵀ → (X * P)ᵀ = X * P := fun h ↦ by
    rw [transpose_mul, hPsym', h]
  have hPX_sym : ∀ {X : Matrix m m ℤ}, X * P = P * Xᵀ → (P * X)ᵀ = P * X := fun h ↦ by
    rw [transpose_mul, hPsym', twist_left_eq_transpose_mul hP2 h]
  ext ⟨r, i⟩ ⟨s, j⟩
  have hblk : goethalsSeidelBlock A₀ A₁ A₂ A₃ P r s +
      (goethalsSeidelBlock A₀ A₁ A₂ A₃ P s r)ᵀ =
      if r = s then (2 : ℤ) • (1 : Matrix m m ℤ) else 0 := by
    fin_cases r <;> fin_cases s <;> dsimp only [goethalsSeidelBlock] <;>
      simp [hskew, hXP_sym h1P, hXP_sym h2P, hXP_sym h3P, hPX_sym h1P, hPX_sym h2P, hPX_sym h3P]
  change (goethalsSeidelBlock A₀ A₁ A₂ A₃ P r s +
      (goethalsSeidelBlock A₀ A₁ A₂ A₃ P s r)ᵀ) i j =
      ((2 : ℤ) • (1 : Matrix (Fin 4 × m) (Fin 4 × m) ℤ)) (r, i) (s, j)
  rw [hblk]
  by_cases hrs : r = s
  · subst hrs; by_cases hik : i = j <;> simp [hik]
  · simp [hrs]

private lemma isPmOne_mul_exchangeMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsPmOne) : (A * exchangeMatrix n ℤ).IsPmOne := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro i; exact Fin.elim0 i
  · let _ : NeZero n := ⟨hn⟩
    intro i j
    have hsum : (A * exchangeMatrix n ℤ) i j = A i (-1 - j) := by
      simp only [Matrix.mul_apply, exchangeMatrix_apply_eq_ite_add_eq_neg_one]
      rw [Finset.sum_eq_single (-1 - j)]
      · simp
      · intro k _ hk; simp [show k + j ≠ -1 from fun h ↦ hk (by rw [← h]; abel)]
      · simp
    rw [hsum]; exact hA i (-1 - j)

private lemma isPmOne_exchangeMatrix_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.IsPmOne) : (exchangeMatrix n ℤ * A).IsPmOne := by
  have htr : (exchangeMatrix n ℤ * A)ᵀ = Aᵀ * exchangeMatrix n ℤ := by
    rw [transpose_mul, (isSymm_exchangeMatrix n ℤ).eq]
  rw [← transpose_transpose (exchangeMatrix n ℤ * A), htr]
  exact (isPmOne_mul_exchangeMatrix hA.transpose).transpose

/-- **Row-Circulant Goethals–Seidel Theorem** on `Fin (4 * n)`. -/
theorem isHadamard_goethalsSeidelMatrix {n : ℕ} {A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℤ}
    (hc0 : IsRowCirculant A₀) (hc1 : IsRowCirculant A₁)
    (hc2 : IsRowCirculant A₂) (hc3 : IsRowCirculant A₃)
    (hpm0 : A₀.IsPmOne) (hpm1 : A₁.IsPmOne) (hpm2 : A₂.IsPmOne) (hpm3 : A₃.IsPmOne)
    (hgram : A₀ * A₀ᵀ + A₁ * A₁ᵀ + A₂ * A₂ᵀ + A₃ * A₃ᵀ = (4 * n : ℤ) • 1) :
    (goethalsSeidelMatrix A₀ A₁ A₂ A₃).IsHadamard := by
  have hPbc := isBackCirculant_exchangeMatrix n ℤ; have hPsym := isSymm_exchangeMatrix n ℤ
  have hP2 : exchangeMatrix n ℤ * exchangeMatrix n ℤ = 1 := by
    have := exchangeMatrix_mul_transpose n ℤ; rwa [hPsym.eq] at this
  exact (isHadamard_goethalsSeidelArray
    (hc0.mul_comm hc1) (hc0.mul_comm hc2) (hc0.mul_comm hc3)
    (hc1.mul_comm hc2) (hc1.mul_comm hc3) (hc2.mul_comm hc3)
    hpm0 (isPmOne_mul_exchangeMatrix hpm1) (isPmOne_mul_exchangeMatrix hpm2)
    (isPmOne_mul_exchangeMatrix hpm3) (isPmOne_exchangeMatrix_mul hpm1)
    (isPmOne_exchangeMatrix_mul hpm2) (isPmOne_exchangeMatrix_mul hpm3) hPsym hP2
    (hc0.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc1.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc2.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc3.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (by simpa using hgram)).reindex finProdFinEquiv finProdFinEquiv

/-- **Row-Circulant Skew-Hadamard Goethals–Seidel Theorem** on `Fin (4 * n)`. -/
theorem isSkewHadamard_goethalsSeidelMatrix {n : ℕ} {A₀ A₁ A₂ A₃ : Matrix (Fin n) (Fin n) ℤ}
    (hc0 : IsRowCirculant A₀) (hc1 : IsRowCirculant A₁)
    (hc2 : IsRowCirculant A₂) (hc3 : IsRowCirculant A₃)
    (hpm0 : A₀.IsPmOne) (hpm1 : A₁.IsPmOne) (hpm2 : A₂.IsPmOne) (hpm3 : A₃.IsPmOne)
    (hgram : A₀ * A₀ᵀ + A₁ * A₁ᵀ + A₂ * A₂ᵀ + A₃ * A₃ᵀ = (4 * n : ℤ) • 1)
    (hskew : A₀ + A₀ᵀ = (2 : ℤ) • 1) :
    (goethalsSeidelMatrix A₀ A₁ A₂ A₃).IsSkewHadamard := by
  have hPbc := isBackCirculant_exchangeMatrix n ℤ; have hPsym := isSymm_exchangeMatrix n ℤ
  have hP2 : exchangeMatrix n ℤ * exchangeMatrix n ℤ = 1 := by
    have := exchangeMatrix_mul_transpose n ℤ; rwa [hPsym.eq] at this
  have harr := isSkewHadamard_goethalsSeidelArray
    (hc0.mul_comm hc1) (hc0.mul_comm hc2) (hc0.mul_comm hc3)
    (hc1.mul_comm hc2) (hc1.mul_comm hc3) (hc2.mul_comm hc3)
    hpm0 (isPmOne_mul_exchangeMatrix hpm1) (isPmOne_mul_exchangeMatrix hpm2)
    (isPmOne_mul_exchangeMatrix hpm3) (isPmOne_exchangeMatrix_mul hpm1)
    (isPmOne_exchangeMatrix_mul hpm2) (isPmOne_exchangeMatrix_mul hpm3) hPsym hP2
    (hc0.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc1.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc2.mul_eq_mul_transpose_of_isBackCirculant hPbc)
    (hc3.mul_eq_mul_transpose_of_isBackCirculant hPbc) (by simpa using hgram) hskew
  rw [isSkewHadamard_iff] at harr ⊢
  refine ⟨harr.1.reindex finProdFinEquiv finProdFinEquiv, ?_⟩
  rw [goethalsSeidelMatrix_def]; ext i j
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    finProdFinEquiv.symm.injective.eq_iff] using
      congr($(harr.2) (finProdFinEquiv.symm i) (finProdFinEquiv.symm j))

/-- The negation-permutation matrix `(x, y) ↦ if x + y = 0 then 1 else 0` on `G`. -/
def negationPermMatrix (G : Type*) [AddGroup G] [DecidableEq G] : Matrix G G ℤ :=
  Matrix.of fun x y ↦ if x + y = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.negationPermMatrix`. -/
theorem negationPermMatrix_def (G : Type*) [AddGroup G] [DecidableEq G] :
    negationPermMatrix G = Matrix.of fun x y ↦ if x + y = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `Matrix.negationPermMatrix`. -/
@[simp, grind =] theorem negationPermMatrix_apply {G : Type*} [AddGroup G] [DecidableEq G]
    (x y : G) : negationPermMatrix G x y = if x + y = 0 then 1 else 0 := by rfl

/-- `Matrix.negationPermMatrix G` is symmetric over any additive group `G`. -/
theorem isSymm_negationPermMatrix (G : Type*) [AddGroup G] [DecidableEq G] :
    (negationPermMatrix G).IsSymm := by
  ext x y; simp only [transpose_apply, negationPermMatrix_apply]
  have hiff : y + x = 0 ↔ x + y = 0 :=
    ⟨fun h ↦ by rw [eq_neg_of_add_eq_zero_left h, add_neg_cancel],
     fun h ↦ by rw [eq_neg_of_add_eq_zero_left h, add_neg_cancel]⟩
  simp [hiff]

/-- `Matrix.negationPermMatrix G` is an involution (`P * P = 1`). -/
theorem negationPermMatrix_mul_self (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] :
    negationPermMatrix G * negationPermMatrix G = 1 := by
  ext x z; simp only [Matrix.mul_apply, negationPermMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-x)]
  · simp [show (-x + z = 0) ↔ x = z from ⟨eq_of_neg_add_eq_zero, fun h ↦ h ▸ neg_add_cancel x⟩]
  · intro y _ hy; simp [show x + y ≠ 0 from fun h ↦ hy (eq_neg_of_add_eq_zero_right h)]
  · simp

end PlugIn
end Matrix

/-! ### 4. Abelian Group Development & Cyclic `ZMod v` Specialization -/

namespace Finset

/-- The `±1` group-developed incidence matrix of `D : Finset G`. -/
def gsIncidenceMatrix {G : Type*} [AddGroup G] [DecidableEq G] (D : Finset G) : Matrix G G ℤ :=
  (Matrix.circulant fun g : G ↦ if g ∈ D then (-1 : ℤ) else 1)ᵀ

/-- Definitional unfolding of `Finset.gsIncidenceMatrix`. -/
theorem gsIncidenceMatrix_def {G : Type*} [AddGroup G] [DecidableEq G] (D : Finset G) :
    gsIncidenceMatrix D =
      (Matrix.circulant fun g : G ↦ if g ∈ D then (-1 : ℤ) else 1)ᵀ := by rfl

/-- Entrywise evaluation of `Finset.gsIncidenceMatrix`. -/
@[simp, grind =] theorem gsIncidenceMatrix_apply {G : Type*} [AddGroup G] [DecidableEq G]
    (D : Finset G) (x y : G) : gsIncidenceMatrix D x y = if y - x ∈ D then -1 else 1 := by rfl

/-- Every `gsIncidenceMatrix D` is a `±1`-matrix. -/
theorem isPmOne_gsIncidenceMatrix {G : Type*} [AddGroup G] [DecidableEq G] (D : Finset G) :
    (gsIncidenceMatrix D).IsPmOne := fun x y ↦ by
  simp only [gsIncidenceMatrix_apply]; split_ifs <;> simp

/-- For a skew subset `D ⊆ G`, `gsIncidenceMatrix D + (gsIncidenceMatrix D)ᵀ = 2 • 1`. -/
theorem IsSkewSubset.gsIncidenceMatrix_add_transpose {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G} (hD : D.IsSkewSubset) :
    gsIncidenceMatrix D + (gsIncidenceMatrix D)ᵀ = (2 : ℤ) • (1 : Matrix G G ℤ) := by
  ext x y
  simp only [Matrix.add_apply, Matrix.transpose_apply, gsIncidenceMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; simp [hD.zero_notMem]
  · have hmem : x - y ∈ D ↔ y - x ∉ D := by
      simpa [neg_sub] using hD.mem_neg_iff_notMem (sub_ne_zero.mpr (Ne.symm hxy))
    by_cases h1 : y - x ∈ D
    · simp [h1, show x - y ∉ D from fun hc ↦ hmem.mp hc h1, hxy]
    · simp [h1, hmem.mpr h1, hxy]

section Abelian

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Over a finite abelian group `G`, group-developed incidence matrices pairwise commute. -/
theorem gsIncidenceMatrix_commute (D₁ D₂ : Finset G) :
    Commute (gsIncidenceMatrix D₁) (gsIncidenceMatrix D₂) := by
  rw [Commute, SemiconjBy, gsIncidenceMatrix_def, gsIncidenceMatrix_def,
    ← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.circulant_mul_comm]

/-- Over a finite abelian group `G`, `gsIncidenceMatrix D * negationPermMatrix G =
negationPermMatrix G * (gsIncidenceMatrix D)ᵀ`. -/
theorem gsIncidenceMatrix_mul_negationPermMatrix (D : Finset G) :
    gsIncidenceMatrix D * Matrix.negationPermMatrix G =
      Matrix.negationPermMatrix G * (gsIncidenceMatrix D)ᵀ := by
  ext x z
  simp only [Matrix.mul_apply, gsIncidenceMatrix_apply, Matrix.negationPermMatrix_apply,
    Matrix.transpose_apply]
  have hL : (∑ y : G, (if y - x ∈ D then (-1 : ℤ) else 1) * (if y + z = 0 then 1 else 0)) =
      if -z - x ∈ D then -1 else 1 := by
    rw [Finset.sum_eq_single (-z)]
    · simp
    · intro y _ hy; simp [show y + z ≠ 0 from fun h ↦ hy (eq_neg_of_add_eq_zero_left h)]
    · simp
  have hR : (∑ y : G, (if x + y = 0 then 1 else 0) * (if y - z ∈ D then (-1 : ℤ) else 1)) =
      if -x - z ∈ D then -1 else 1 := by
    rw [Finset.sum_eq_single (-x)]
    · simp
    · intro y _ hy; simp [show x + y ≠ 0 from fun h ↦ hy (eq_neg_of_add_eq_zero_right h)]
    · simp
  rw [hL, hR, show -z - x = -x - z by abel]

private lemma isPmOne_mul_negationPermMatrix {A : Matrix G G ℤ} (hA : A.IsPmOne) :
    (A * Matrix.negationPermMatrix G).IsPmOne := fun x z ↦ by
  have h : (A * Matrix.negationPermMatrix G) x z = A x (-z) := by
    simp only [Matrix.mul_apply, Matrix.negationPermMatrix_apply]
    rw [Finset.sum_eq_single (-z)]
    · simp
    · intro y _ hy; simp [show y + z ≠ 0 from fun h ↦ hy (eq_neg_of_add_eq_zero_left h)]
    · simp
  rw [h]; exact hA x (-z)

private lemma isPmOne_negationPermMatrix_mul {A : Matrix G G ℤ} (hA : A.IsPmOne) :
    (Matrix.negationPermMatrix G * A).IsPmOne := by
  have htr : (Matrix.negationPermMatrix G * A)ᵀ = Aᵀ * Matrix.negationPermMatrix G := by
    rw [Matrix.transpose_mul, (Matrix.isSymm_negationPermMatrix G).eq]
  rw [← Matrix.transpose_transpose (Matrix.negationPermMatrix G * A), htr]
  exact (isPmOne_mul_negationPermMatrix hA.transpose).transpose

/-- Autocorrelation identity `(gsIncidenceMatrix D * (gsIncidenceMatrix D)ᵀ) x y =
card G - 4 * #D + 4 * addDiffCount D D (y - x)`. -/
theorem gsIncidenceMatrix_mul_transpose_apply (D : Finset G) (x y : G) :
    (gsIncidenceMatrix D * (gsIncidenceMatrix D)ᵀ) x y =
      (Fintype.card G : ℤ) - 4 * (#D : ℤ) + 4 * (addDiffCount D D (y - x) : ℤ) := by
  let χ : G → ℤ := fun g ↦ if g ∈ D then 1 else 0
  have hpm : ∀ g : G, (if g ∈ D then (-1 : ℤ) else 1) = 1 - 2 * χ g := fun g ↦ by
    dsimp [χ]; split_ifs <;> ring
  have hsum_chi : ∀ u : G, ∑ z : G, χ (z - u) = (#D : ℤ) := fun u ↦ by
    rw [Fintype.sum_equiv (Equiv.subRight u) (fun z ↦ χ (z - u)) χ (fun _ ↦ rfl)]; simp [χ]
  have hprod_chi : ∑ z : G, χ (z - x) * χ (z - y) = (addDiffCount D D (y - x) : ℤ) := by
    have hind : ∀ z : G, χ (z - x) * χ (z - y) =
        if z - x ∈ D ∧ z - y ∈ D then (1 : ℤ) else 0 := fun z ↦ by
      dsimp [χ]; split_ifs <;> simp_all
    simp_rw [hind]; rw [Finset.sum_boole]
    refine congrArg Nat.cast (card_bij (fun z _ ↦ (z - x, z - y)) ?_ ?_ ?_)
    · intro z hz; rw [mem_filter] at hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hz.2.1, hz.2.2⟩, by dsimp; abel⟩
    · intro _ _ _ _ h; injection h with h1 _; exact sub_left_inj.mp h1
    · rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
      have ha : b + y - x = a := calc
        b + y - x = b + (y - x) := by abel
        _ = b + (a + -b) := by rw [← hp.2]
        _ = a := by abel
      have hb : b + y - y = b := by abel
      exact ⟨b + y, mem_filter.mpr ⟨mem_univ _, ha.symm ▸ hp.1.1, hb.symm ▸ hp.1.2⟩,
        Prod.ext ha hb⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, gsIncidenceMatrix_apply, hpm]
  have hexp : ∀ z : G, (1 - 2 * χ (z - x)) * (1 - 2 * χ (z - y)) =
      1 - 2 * χ (z - x) - 2 * χ (z - y) + 4 * (χ (z - x) * χ (z - y)) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, card_univ, nsmul_one, hsum_chi, hprod_chi]; ring

/-- Entrywise split form of the autocorrelation identity for `gsIncidenceMatrix D`. -/
theorem gsIncidenceMatrix_mul_transpose_eq_ite (D : Finset G) (x y : G) :
    (gsIncidenceMatrix D * (gsIncidenceMatrix D)ᵀ) x y =
      if x = y then (Fintype.card G : ℤ)
      else (Fintype.card G : ℤ) - 4 * (#D : ℤ) + 4 * (addDiffCount D D (y - x) : ℤ) := by
  rw [gsIncidenceMatrix_mul_transpose_apply]; split_ifs with hxy
  · subst hxy; rw [sub_self, addDiffCount_self_zero]; ring
  · rfl

private lemma gsIncidenceMatrix_gram_sum {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    gsIncidenceMatrix (X 0) * (gsIncidenceMatrix (X 0))ᵀ +
      gsIncidenceMatrix (X 1) * (gsIncidenceMatrix (X 1))ᵀ +
      gsIncidenceMatrix (X 2) * (gsIncidenceMatrix (X 2))ᵀ +
      gsIncidenceMatrix (X 3) * (gsIncidenceMatrix (X 3))ᵀ =
        (4 * Fintype.card G : ℤ) • (1 : Matrix G G ℤ) := by
  ext x y
  have hsum : (∑ i : Fin 4, (gsIncidenceMatrix (X i) * (gsIncidenceMatrix (X i))ᵀ) x y) =
      ((4 * Fintype.card G : ℤ) • (1 : Matrix G G ℤ)) x y := by
    simp_rw [gsIncidenceMatrix_mul_transpose_eq_ite]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero]
      have hdiff := hX.1.sum_addDiffCount_eq (sub_ne_zero.mpr (Ne.symm hxy))
      have hord := hX.2; rw [differenceFamilyOrder_apply] at hord
      simp_rw [hX.1.card_group, hX.1.card_block]
      have hcast_diff : ∑ i : Fin 4, (addDiffCount (X i) (X i) (y - x) : ℤ) = lam := by
        exact_mod_cast hdiff
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hcast_diff]; linarith
  rw [Fin.sum_univ_four] at hsum; simpa [Matrix.add_apply] using hsum

/-- Developing a Goethals–Seidel difference family `X` over `G` produces a Hadamard matrix on
`Fin 4 × G`. -/
theorem IsGoethalsSeidelDifferenceFamily.isHadamard_goethalsSeidelArray {v : ℕ}
    {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    (Matrix.goethalsSeidelArray (gsIncidenceMatrix (X 0)) (gsIncidenceMatrix (X 1))
      (gsIncidenceMatrix (X 2)) (gsIncidenceMatrix (X 3))
      (Matrix.negationPermMatrix G)).IsHadamard :=
  Matrix.isHadamard_goethalsSeidelArray
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (isPmOne_gsIncidenceMatrix _) (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (Matrix.isSymm_negationPermMatrix G) (Matrix.negationPermMatrix_mul_self G)
    (gsIncidenceMatrix_mul_negationPermMatrix _) (gsIncidenceMatrix_mul_negationPermMatrix _)
    (gsIncidenceMatrix_mul_negationPermMatrix _) (gsIncidenceMatrix_mul_negationPermMatrix _)
    (gsIncidenceMatrix_gram_sum hX)

/-- If `(X 0).IsSkewSubset`, developing `X` produces a skew-Hadamard matrix on `Fin 4 × G`. -/
theorem IsGoethalsSeidelDifferenceFamily.isSkewHadamard_goethalsSeidelArray {v : ℕ}
    {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : IsGoethalsSeidelDifferenceFamily v k lam X) (hskew : (X 0).IsSkewSubset) :
    (Matrix.goethalsSeidelArray (gsIncidenceMatrix (X 0)) (gsIncidenceMatrix (X 1))
      (gsIncidenceMatrix (X 2)) (gsIncidenceMatrix (X 3))
      (Matrix.negationPermMatrix G)).IsSkewHadamard :=
  Matrix.isSkewHadamard_goethalsSeidelArray
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (gsIncidenceMatrix_commute _ _) (gsIncidenceMatrix_commute _ _)
    (isPmOne_gsIncidenceMatrix _) (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_mul_negationPermMatrix (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (isPmOne_negationPermMatrix_mul (isPmOne_gsIncidenceMatrix _))
    (Matrix.isSymm_negationPermMatrix G) (Matrix.negationPermMatrix_mul_self G)
    (gsIncidenceMatrix_mul_negationPermMatrix _) (gsIncidenceMatrix_mul_negationPermMatrix _)
    (gsIncidenceMatrix_mul_negationPermMatrix _) (gsIncidenceMatrix_mul_negationPermMatrix _)
    (gsIncidenceMatrix_gram_sum hX) hskew.gsIncidenceMatrix_add_transpose

end Abelian

section Cyclic

variable {v : ℕ} [NeZero v]

/-- Cyclic row-circulant `±1` block on `Fin v` associated to `D : Finset (ZMod v)`. -/
def cyclicGSBlock (D : Finset (ZMod v)) : Matrix (Fin v) (Fin v) ℤ :=
  Matrix.rowCirculant fun i : Fin v ↦ if ZMod.finEquiv v i ∈ D then (-1 : ℤ) else 1

/-- Definitional unfolding of `Finset.cyclicGSBlock`. -/
theorem cyclicGSBlock_def (D : Finset (ZMod v)) :
    cyclicGSBlock D =
      Matrix.rowCirculant fun i : Fin v ↦ if ZMod.finEquiv v i ∈ D then (-1 : ℤ) else 1 := by rfl

/-- Entrywise evaluation of `Finset.cyclicGSBlock`. -/
@[simp, grind =] theorem cyclicGSBlock_apply (D : Finset (ZMod v)) (i j : Fin v) :
    cyclicGSBlock D i j = if ZMod.finEquiv v (j - i) ∈ D then -1 else 1 := by rfl

/-- `Finset.cyclicGSBlock D` is row-circulant. -/
theorem isRowCirculant_cyclicGSBlock (D : Finset (ZMod v)) :
    Matrix.IsRowCirculant (cyclicGSBlock D) := Matrix.isRowCirculant_rowCirculant _

/-- `Finset.cyclicGSBlock D` is a `±1`-matrix. -/
theorem isPmOne_cyclicGSBlock (D : Finset (ZMod v)) : (cyclicGSBlock D).IsPmOne := fun i j ↦ by
  simp only [cyclicGSBlock_apply]; split_ifs <;> simp

private lemma cyclicGSBlock_mul_transpose (D : Finset (ZMod v)) :
    cyclicGSBlock D * (cyclicGSBlock D)ᵀ =
      (gsIncidenceMatrix D * (gsIncidenceMatrix D)ᵀ).submatrix
        (ZMod.finEquiv v) (ZMod.finEquiv v) := by
  have heq : cyclicGSBlock D =
      (gsIncidenceMatrix D).submatrix (ZMod.finEquiv v) (ZMod.finEquiv v) := by
    ext i j; simp [cyclicGSBlock_apply, gsIncidenceMatrix_apply, map_sub]
  rw [heq]
  exact Matrix.submatrix_mul_equiv (gsIncidenceMatrix D) (gsIncidenceMatrix D)ᵀ
    (ZMod.finEquiv v) (ZMod.finEquiv v).toEquiv (ZMod.finEquiv v)

/-- Cyclic Goethals–Seidel construction on `ZMod v` producing a `4 * v` Hadamard matrix. -/
theorem IsGoethalsSeidelDifferenceFamily.isHadamard_goethalsSeidelMatrix {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    (hX : IsGoethalsSeidelDifferenceFamily v k lam X) :
    (Matrix.goethalsSeidelMatrix (cyclicGSBlock (X 0)) (cyclicGSBlock (X 1))
      (cyclicGSBlock (X 2)) (cyclicGSBlock (X 3))).IsHadamard := by
  refine Matrix.isHadamard_goethalsSeidelMatrix
    (isRowCirculant_cyclicGSBlock _) (isRowCirculant_cyclicGSBlock _)
    (isRowCirculant_cyclicGSBlock _) (isRowCirculant_cyclicGSBlock _)
    (isPmOne_cyclicGSBlock _) (isPmOne_cyclicGSBlock _)
    (isPmOne_cyclicGSBlock _) (isPmOne_cyclicGSBlock _) ?_
  simp_rw [cyclicGSBlock_mul_transpose]
  have hgram := gsIncidenceMatrix_gram_sum hX; rw [ZMod.card] at hgram; ext i j
  simpa [Matrix.one_apply, (ZMod.finEquiv v).injective.eq_iff] using
    congr($hgram (ZMod.finEquiv v i) (ZMod.finEquiv v j))

/-- Cyclic Skew-Hadamard Goethals–Seidel construction on `ZMod v`. -/
theorem IsGoethalsSeidelDifferenceFamily.isSkewHadamard_goethalsSeidelMatrix {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    (hX : IsGoethalsSeidelDifferenceFamily v k lam X) (hskew : (X 0).IsSkewSubset) :
    (Matrix.goethalsSeidelMatrix (cyclicGSBlock (X 0)) (cyclicGSBlock (X 1))
      (cyclicGSBlock (X 2)) (cyclicGSBlock (X 3))).IsSkewHadamard := by
  refine Matrix.isSkewHadamard_goethalsSeidelMatrix
    (isRowCirculant_cyclicGSBlock _) (isRowCirculant_cyclicGSBlock _)
    (isRowCirculant_cyclicGSBlock _) (isRowCirculant_cyclicGSBlock _)
    (isPmOne_cyclicGSBlock _) (isPmOne_cyclicGSBlock _)
    (isPmOne_cyclicGSBlock _) (isPmOne_cyclicGSBlock _) ?_ ?_
  · simp_rw [cyclicGSBlock_mul_transpose]
    have hgram := gsIncidenceMatrix_gram_sum hX; rw [ZMod.card] at hgram; ext i j
    simpa [Matrix.one_apply, (ZMod.finEquiv v).injective.eq_iff] using
      congr($hgram (ZMod.finEquiv v i) (ZMod.finEquiv v j))
  · have hs := hskew.gsIncidenceMatrix_add_transpose; ext i j
    simpa [cyclicGSBlock_apply, gsIncidenceMatrix_apply, map_sub, Matrix.one_apply,
      (ZMod.finEquiv v).injective.eq_iff] using
        congr($hs (ZMod.finEquiv v i) (ZMod.finEquiv v j))

end Cyclic

/-! ### 5. Folklore Open Conjectures, Reduction to Hadamard's Conjecture & Benchmarks -/

/-- **Folklore Goethals–Seidel Difference Family Conjecture** (Goethals and Seidel 1970; Seberry
and Yamada 1992). -/
def GoethalsSeidelConjecture : Prop :=
  ∀ (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (X : Fin 4 → Finset G), IsGoethalsSeidelDifferenceFamily v k lam X

/-- Definitional unfolding of `Finset.GoethalsSeidelConjecture`. -/
theorem goethalsSeidelConjecture_def :
    GoethalsSeidelConjecture =
      (∀ (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
        ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
          (X : Fin 4 → Finset G), IsGoethalsSeidelDifferenceFamily v k lam X) := by rfl

/-- Logical characterization of `Finset.GoethalsSeidelConjecture`. -/
@[simp, grind =] theorem goethalsSeidelConjecture_iff :
    GoethalsSeidelConjecture ↔
      ∀ (v : ℕ) (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
        ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
          (X : Fin 4 → Finset G), IsGoethalsSeidelDifferenceFamily v k lam X := Iff.rfl

/-- **Folklore Cyclic Goethals–Seidel Conjecture** (Seberry and Yamada 1992; Craigen and
Kharaghani 2007). -/
def CyclicGoethalsSeidelConjecture : Prop :=
  ∀ (v : ℕ) [NeZero v] (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
    ∃ X : Fin 4 → Finset (ZMod v), IsGoethalsSeidelDifferenceFamily v k lam X

/-- Definitional unfolding of `Finset.CyclicGoethalsSeidelConjecture`. -/
theorem cyclicGoethalsSeidelConjecture_def :
    CyclicGoethalsSeidelConjecture =
      (∀ (v : ℕ) [NeZero v] (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
        ∃ X : Fin 4 → Finset (ZMod v), IsGoethalsSeidelDifferenceFamily v k lam X) := by rfl

/-- Logical characterization of `Finset.CyclicGoethalsSeidelConjecture`. -/
@[simp, grind =] theorem cyclicGoethalsSeidelConjecture_iff :
    CyclicGoethalsSeidelConjecture ↔
      ∀ (v : ℕ) [NeZero v] (k : Fin 4 → ℕ) (lam : ℕ), IsGoethalsSeidelParamSet v k lam →
        ∃ X : Fin 4 → Finset (ZMod v), IsGoethalsSeidelDifferenceFamily v k lam X := Iff.rfl

/-- `CyclicGoethalsSeidelConjecture` implies `GoethalsSeidelConjecture`. -/
theorem CyclicGoethalsSeidelConjecture.goethalsSeidelConjecture
    (hc : CyclicGoethalsSeidelConjecture) : GoethalsSeidelConjecture := by
  intro v k lam hp; let _ : NeZero v := ⟨Nat.ne_of_gt hp.pos⟩
  obtain ⟨X, hX⟩ := hc v k lam hp
  exact ⟨ZMod v, inferInstance, inferInstance, inferInstance, X, hX⟩

/-- `GoethalsSeidelConjecture` unconditionally implies `Matrix.HadamardConjecture`. -/
theorem GoethalsSeidelConjecture.hadamardConjecture (hgs : GoethalsSeidelConjecture) :
    Matrix.HadamardConjecture := by
  rw [Matrix.hadamardConjecture_iff]; intro m hm
  obtain ⟨k, lam, hp⟩ := exists_isGoethalsSeidelParamSet hm
  obtain ⟨G, _, _, _, X, hX⟩ := hgs m k lam hp
  have hcard : Fintype.card (Fin 4 × G) = 4 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, hX.1.card_group]
  exact (Matrix.exists_isHadamard_fintype_iff_fin hcard).mp ⟨_, hX.isHadamard_goethalsSeidelArray⟩

/-- `CyclicGoethalsSeidelConjecture` unconditionally implies `Matrix.HadamardConjecture`. -/
theorem CyclicGoethalsSeidelConjecture.hadamardConjecture
    (hc : CyclicGoethalsSeidelConjecture) : Matrix.HadamardConjecture :=
  hc.goethalsSeidelConjecture.hadamardConjecture

/-- Explicit cyclic `(7; 3, 2, 2, 2; 2)` Goethals–Seidel difference family on `ZMod 7`. -/
def gsSevenFamily : Fin 4 → Finset (ZMod 7) := ![{1, 2, 4}, {1, 6}, {2, 5}, {4, 3}]

/-- Definitional unfolding of `Finset.gsSevenFamily`. -/
theorem gsSevenFamily_def :
    gsSevenFamily = (![{1, 2, 4}, {1, 6}, {2, 5}, {4, 3}] : Fin 4 → Finset (ZMod 7)) := by rfl

/-- Block `0` of `Finset.gsSevenFamily`. -/
@[simp, grind =] theorem gsSevenFamily_zero : gsSevenFamily 0 = {1, 2, 4} := by rfl

/-- Block `1` of `Finset.gsSevenFamily`. -/
@[simp, grind =] theorem gsSevenFamily_one : gsSevenFamily 1 = {1, 6} := by rfl

/-- Block `2` of `Finset.gsSevenFamily`. -/
@[simp, grind =] theorem gsSevenFamily_two : gsSevenFamily 2 = {2, 5} := by rfl

/-- Block `3` of `Finset.gsSevenFamily`. -/
@[simp, grind =] theorem gsSevenFamily_three : gsSevenFamily 3 = {4, 3} := by rfl

/-- The initial block `{1, 2, 4}` of `Finset.gsSevenFamily` is a skew subset of `ZMod 7`. -/
theorem isSkewSubset_gsSevenFamily_zero : (gsSevenFamily 0).IsSkewSubset := by
  rw [isSkewSubset_iff, gsSevenFamily_zero]; exact ⟨by decide, by decide, by decide⟩

/-- `Finset.gsSevenFamily` is a `(7; 3, 2, 2, 2; 2)` Goethals–Seidel difference family on
`ZMod 7`. -/
theorem isGoethalsSeidelDifferenceFamily_gsSevenFamily :
    IsGoethalsSeidelDifferenceFamily 7 ![3, 2, 2, 2] 2 gsSevenFamily := by
  rw [isGoethalsSeidelDifferenceFamily_iff, isSuppDifferenceFamily_iff, gsSevenFamily_def]
  exact ⟨⟨ZMod.card 7, by decide, by decide⟩, by decide⟩

/-- Sharpness of `2 ≤ v` in `Finset.exists_isGoethalsSeidelParamSet_le_half` at `v = 1`. -/
theorem not_exists_le_half_isGoethalsSeidelParamSet_one :
    ¬ ∃ (k : Fin 4 → ℕ) (lam : ℕ), (∀ i, 2 * k i ≤ 1) ∧ IsGoethalsSeidelParamSet 1 k lam := by
  rintro ⟨k, lam, hhalf, hp⟩; have hsum := hp.sum_eq_add; rw [Fin.sum_univ_four] at hsum
  have := hhalf 0; have := hhalf 1; have := hhalf 2; have := hhalf 3; omega

/-- Negative parameter witness: `(7; 2, 2, 2, 2; 1)` fails `IsGoethalsSeidelParamSet`. -/
theorem not_isGoethalsSeidelParamSet_seven_all_two :
    ¬ IsGoethalsSeidelParamSet 7 ![2, 2, 2, 2] 1 := by
  rw [isGoethalsSeidelParamSet_iff]; rintro ⟨_, _, hquad, _⟩; revert hquad; decide

/-- Negative skew-subset witness: `{0, 1, 2}` is not a skew subset of `ZMod 7`. -/
theorem not_isSkewSubset_zero_one_two_zmod_seven :
    ¬ ({0, 1, 2} : Finset (ZMod 7)).IsSkewSubset := by
  rw [isSkewSubset_iff]; rintro ⟨h0, _, _⟩; exact h0 (by decide)

end Finset

namespace Matrix
/-- Explicit existence of a `28 × 28` integer skew-Hadamard matrix constructed from
`Finset.gsSevenFamily` via the cyclic Goethals–Seidel array. -/
theorem exists_isSkewHadamard_fin_twentyEight :
    ∃ H : Matrix (Fin 28) (Fin 28) ℤ, H.IsSkewHadamard :=
  ⟨goethalsSeidelMatrix
      (Finset.cyclicGSBlock (Finset.gsSevenFamily 0))
      (Finset.cyclicGSBlock (Finset.gsSevenFamily 1))
      (Finset.cyclicGSBlock (Finset.gsSevenFamily 2))
      (Finset.cyclicGSBlock (Finset.gsSevenFamily 3)),
    Finset.isGoethalsSeidelDifferenceFamily_gsSevenFamily.isSkewHadamard_goethalsSeidelMatrix
      Finset.isSkewSubset_gsSevenFamily_zero⟩
end Matrix
