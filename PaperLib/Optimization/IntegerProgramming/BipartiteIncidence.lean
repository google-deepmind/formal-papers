module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bipartite Incidence Matrices, Heller–Tompkins Criterion, and Transportation Polytopes

This module develops the Heller–Tompkins signed-bipartition criterion for total unimodularity over
arbitrary commutative rings, applies it to complete bipartite incidence matrices, establishes
extreme-point integrality for transportation polytopes (and `{0, 1}` extreme-point
characterization for unit-supply transportation polytopes), and provides concrete separation
witnesses:

- **Heller–Tompkins signed-bipartition criterion**: `Matrix.HasBipartiteSigning` characterizes
  matrices over any `[CommRing R]` whose entries lie in `{-1, 0, 1}`, whose columns each contain
  at most two nonzero entries, and whose rows admit a Boolean bipartition `part : m → Bool`
  cancelling the signed sum `(±1) * A i₁ j + (±1) * A i₂ j = 0` on every two-nonzero column. Any
  such matrix is `Matrix.IsTotallyUnimodular` (`Matrix.IsTotallyUnimodular.of_bipartiteSigning`),
  proved by induction on minor order via column Laplace expansion and adjugate annihilation.
- **Complete bipartite incidence matrix**: `Matrix.bipartiteIncidence ι κ R` encodes the vertex-edge
  incidence matrix of `K_{ι, κ}`, whose matrix-vector product computes row and column marginals and
  which satisfies `HasBipartiteSigning` (hence `IsTotallyUnimodular`) over every `[CommRing R]`.
- **Transportation polytopes and extreme-point integrality**: `Matrix.transportationPolytope r c`
  is convex, closed, and compact in `Matrix ι κ ℝ`; for integer marginals `r : ι → ℤ`, `c : κ → ℤ`,
  all extreme points are integral (`Matrix.extremePoints_transportationPolytope_subset_int`), and
  for unit supplies `r ≡ 1`, extreme points are precisely the `{0, 1}`-valued feasible matrices
  (`Matrix.extremePoints_unitTransportationPolytope_iff`).
- **Non-vacuity and odd-cycle sharpness witnesses**: `Fin 2 × Fin 2` bipartite incidence and
  doubly stochastic extreme-point witnesses, contrasted with the unoriented `K₃` incidence matrix
  `Matrix.oddTriangleIncidence` (`det = -2`, non-TU, and not `HasBipartiteSigning`).

## Main declarations

- `Matrix.HasBipartiteSigning`, `Matrix.hasBipartiteSigning_def`, `Matrix.hasBipartiteSigning_iff`,
  `Matrix.HasBipartiteSigning.submatrix`, `Matrix.HasBipartiteSigning.reindex`,
  `Matrix.HasBipartiteSigning.neg`, `Matrix.IsTotallyUnimodular.of_bipartiteSigning`,
  `Matrix.HasBipartiteSigning.isTotallyUnimodular`.
- `Matrix.bipartiteIncidence`, `Matrix.bipartiteIncidence_def`,
  `Matrix.bipartiteIncidence_apply_inl`, `Matrix.bipartiteIncidence_apply_inr`,
  `Matrix.bipartiteIncidence_mulVec`, `Matrix.bipartiteIncidence_hasBipartiteSigning`,
  `Matrix.bipartiteIncidence_isTotallyUnimodular`.
- `Matrix.transportationPolytope`, `Matrix.transportationPolytope_def`,
  `Matrix.mem_transportationPolytope_iff`, `Matrix.convex_transportationPolytope`,
  `Matrix.isClosed_transportationPolytope`, `Matrix.isCompact_transportationPolytope`,
  `Matrix.extremePoints_transportationPolytope_subset_int`,
  `Matrix.extremePoints_unitTransportationPolytope_iff`.
- `Matrix.oddTriangleIncidence`, `Matrix.det_oddTriangleIncidence`,
  `Matrix.not_isTotallyUnimodular_oddTriangleIncidence`,
  `Matrix.not_hasBipartiteSigning_oddTriangleIncidence`,
  `Matrix.exists_nontrivial_bipartiteSigning_separation`.

## References

* Peng Wang, Huikang Liu, Zirui Zhou, Anthony Man-Cho So, *Optimal Non-Convex Exact Recovery in
  Stochastic Block Model via Projected Power Method*, arXiv:2106.05644 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Heller–Tompkins signed-bipartition criterion -/

section HellerTompkins

variable {m m' n n' R : Type*} [CommRing R]

/-- A matrix `A : Matrix m n R` admits a *bipartite signing* (the Heller–Tompkins condition) if
every entry lies in `{-1, 0, 1}`, every column has at most two nonzero entries, and there is a
Boolean bipartition `part : m → Bool` such that any two distinct nonzero entries in the same
column satisfy `(±1) * A i₁ j + (±1) * A i₂ j = 0`. -/
def HasBipartiteSigning (A : Matrix m n R) : Prop :=
  (∀ i j, A i j ∈ Set.range (SignType.cast : SignType → R)) ∧
  (∀ j i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    A i₁ j = 0 ∨ A i₂ j = 0 ∨ A i₃ j = 0) ∧
  ∃ part : m → Bool, ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 →
    (if part i₁ then (1 : R) else -1) * A i₁ j +
      (if part i₂ then (1 : R) else -1) * A i₂ j = 0

/-- Definitional unfolding of `Matrix.HasBipartiteSigning`. -/
theorem hasBipartiteSigning_def (A : Matrix m n R) :
    A.HasBipartiteSigning =
      ((∀ i j, A i j ∈ Set.range (SignType.cast : SignType → R)) ∧
      (∀ j i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        A i₁ j = 0 ∨ A i₂ j = 0 ∨ A i₃ j = 0) ∧
      ∃ part : m → Bool, ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 →
        (if part i₁ then (1 : R) else -1) * A i₁ j +
          (if part i₂ then (1 : R) else -1) * A i₂ j = 0) := by
  rfl

/-- Characterization of `Matrix.HasBipartiteSigning`. -/
theorem hasBipartiteSigning_iff (A : Matrix m n R) :
    A.HasBipartiteSigning ↔
      (∀ i j, A i j ∈ Set.range (SignType.cast : SignType → R)) ∧
      (∀ j i₁ i₂ i₃, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        A i₁ j = 0 ∨ A i₂ j = 0 ∨ A i₃ j = 0) ∧
      ∃ part : m → Bool, ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 →
        (if part i₁ then (1 : R) else -1) * A i₁ j +
          (if part i₂ then (1 : R) else -1) * A i₂ j = 0 :=
  Iff.rfl

/-- Every entry of a matrix with `HasBipartiteSigning` belongs to `{-1, 0, 1}`. -/
theorem HasBipartiteSigning.apply {A : Matrix m n R} (hA : A.HasBipartiteSigning) (i : m)
    (j : n) :
    A i j ∈ Set.range (SignType.cast : SignType → R) :=
  hA.1 i j

/-- Every column of a matrix with `HasBipartiteSigning` contains at most two nonzero entries. -/
theorem HasBipartiteSigning.col_atMostTwoNonzero {A : Matrix m n R} (hA : A.HasBipartiteSigning)
    (j : n) {i₁ i₂ i₃ : m} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    A i₁ j = 0 ∨ A i₂ j = 0 ∨ A i₃ j = 0 :=
  hA.2.1 j i₁ i₂ i₃ h12 h13 h23

/-- Extracts a signed bipartition witnessing `Matrix.HasBipartiteSigning`. -/
theorem HasBipartiteSigning.exists_bipartition {A : Matrix m n R} (hA : A.HasBipartiteSigning) :
    ∃ part : m → Bool, ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 →
      (if part i₁ then (1 : R) else -1) * A i₁ j +
        (if part i₂ then (1 : R) else -1) * A i₂ j = 0 :=
  hA.2.2

/-- Pulling back a matrix along an injective row map `f` and an arbitrary column map `g`
preserves `Matrix.HasBipartiteSigning`. -/
theorem HasBipartiteSigning.submatrix {A : Matrix m n R} (hA : A.HasBipartiteSigning)
    (f : m' → m) (g : n' → n) (hf : Function.Injective f) :
    (A.submatrix f g).HasBipartiteSigning := by
  obtain ⟨hsign, hcol, part, hpart⟩ := hA
  refine ⟨fun i j ↦ hsign (f i) (g j), fun j i₁ i₂ i₃ h12 h13 h23 ↦ ?_, part ∘ f, ?_⟩
  · exact hcol (g j) (f i₁) (f i₂) (f i₃) (hf.ne h12) (hf.ne h13) (hf.ne h23)
  · intro j i₁ i₂ h12 hi₁ hi₂
    exact hpart (g j) (f i₁) (f i₂) (hf.ne h12) hi₁ hi₂

/-- Reindexing rows and columns by equivalences preserves `Matrix.HasBipartiteSigning`. -/
theorem HasBipartiteSigning.reindex {A : Matrix m n R} (hA : A.HasBipartiteSigning)
    (em : m ≃ m') (en : n ≃ n') :
    (A.reindex em en).HasBipartiteSigning :=
  hA.submatrix em.symm en.symm em.symm.injective

/-- Negating a matrix preserves `Matrix.HasBipartiteSigning`. -/
theorem HasBipartiteSigning.neg {A : Matrix m n R} (hA : A.HasBipartiteSigning) :
    (-A).HasBipartiteSigning := by
  obtain ⟨hsign, hcol, part, hpart⟩ := hA
  refine ⟨fun i j ↦ ?_, fun j i₁ i₂ i₃ h12 h13 h23 ↦ ?_, part, fun j i₁ i₂ h12 hi₁ hi₂ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hsign i j
    exact ⟨-s, by simp [hs]⟩
  · rcases hcol j i₁ i₂ i₃ h12 h13 h23 with h | h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [h]))
  · have hi₁' : A i₁ j ≠ 0 := fun h ↦ hi₁ (by simp [h])
    have hi₂' : A i₂ j ≠ 0 := fun h ↦ hi₂ (by simp [h])
    have hsum := hpart j i₁ i₂ h12 hi₁' hi₂'
    rw [Matrix.neg_apply, Matrix.neg_apply]
    simp only [mul_neg]
    linear_combination -hsum

/-- `-A` admits a bipartite signing if and only if `A` does. -/
@[simp]
theorem neg_hasBipartiteSigning_iff (A : Matrix m n R) :
    (-A).HasBipartiteSigning ↔ A.HasBipartiteSigning :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, HasBipartiteSigning.neg⟩

/-- Any matrix with empty row type trivially satisfies `Matrix.HasBipartiteSigning`. -/
@[simp]
theorem emptyRows_hasBipartiteSigning [IsEmpty m] (A : Matrix m n R) :
    A.HasBipartiteSigning :=
  ⟨fun i ↦ IsEmpty.elim ‹IsEmpty m› i, fun _ i₁ ↦ IsEmpty.elim ‹IsEmpty m› i₁,
    fun i ↦ IsEmpty.elim ‹IsEmpty m› i, fun _ i₁ ↦ IsEmpty.elim ‹IsEmpty m› i₁⟩

/-- Any matrix with empty column type trivially satisfies `Matrix.HasBipartiteSigning`. -/
@[simp]
theorem emptyCols_hasBipartiteSigning [IsEmpty n] (A : Matrix m n R) :
    A.HasBipartiteSigning :=
  ⟨fun _ j ↦ IsEmpty.elim ‹IsEmpty n› j, fun j ↦ IsEmpty.elim ‹IsEmpty n› j,
    fun _ ↦ true, fun j ↦ IsEmpty.elim ‹IsEmpty n› j⟩

/-- The zero matrix admits a bipartite signing over every commutative ring. -/
@[simp]
theorem zero_hasBipartiteSigning : (0 : Matrix m n R).HasBipartiteSigning :=
  ⟨fun _ _ ↦ ⟨0, SignType.coe_zero⟩, fun _ _ _ _ _ _ _ ↦ Or.inl rfl,
    fun _ ↦ true, fun _ _ _ _ h ↦ False.elim (h rfl)⟩

/-- The identity matrix admits a bipartite signing over every commutative ring. -/
@[simp]
theorem one_hasBipartiteSigning [DecidableEq n] : (1 : Matrix n n R).HasBipartiteSigning := by
  refine ⟨fun i j ↦ ?_, fun j i₁ i₂ i₃ h12 h13 _ ↦ ?_, fun _ ↦ true, fun j i₁ i₂ h12 hi₁ hi₂ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact ⟨1, by simp [one_apply_eq]⟩
    · exact ⟨0, by simp [one_apply_ne hij]⟩
  · by_cases h1 : i₁ = j
    · by_cases h2 : i₂ = j
      · exact False.elim (h12 (h1.trans h2.symm))
      · exact Or.inr (Or.inl (one_apply_ne h2))
    · exact Or.inl (one_apply_ne h1)
  · have h1 : i₁ = j := by_contra fun hne ↦ hi₁ (one_apply_ne hne)
    have h2 : i₂ = j := by_contra fun hne ↦ hi₂ (one_apply_ne hne)
    exact False.elim (h12 (h1.trans h2.symm))

/-- If a `±1`-weighted row combination of a square matrix `B` vanishes, then `B.det = 0` over any
commutative ring. -/
private lemma det_eq_zero_of_signed_row_sum_zero {k : ℕ} {B : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    {w : Fin (k + 1) → R} (hw : ∀ i, w i = 1 ∨ w i = -1)
    (hsum : ∀ j, ∑ i : Fin (k + 1), w i * B i j = 0) :
    B.det = 0 := by
  have hmul : Bᵀ *ᵥ w = 0 := by
    ext j
    simpa [mulVec, dotProduct, transpose_apply, mul_comm] using hsum j
  have hadj := congrFun (congrArg (· *ᵥ w) (adjugate_mul Bᵀ)) 0
  rw [← mulVec_mulVec, hmul, mulVec_zero, Pi.zero_apply, smul_mulVec, one_mulVec,
    Pi.smul_apply, smul_eq_mul, det_transpose] at hadj
  have hw0 : w 0 * w 0 = 1 := by
    rcases hw 0 with h | h <;> simp [h]
  calc
    B.det = B.det * (w 0 * w 0) := by rw [hw0, mul_one]
    _ = (B.det * w 0) * w 0 := (mul_assoc _ _ _).symm
    _ = 0 := by rw [← hadj, zero_mul]

/-- Every `k × k` matrix over `[CommRing R]` satisfying `HasBipartiteSigning` has determinant in
`{-1, 0, 1}`. -/
private lemma det_fin_mem_range_sign_of_hasBipartiteSigning :
    ∀ {k : ℕ} {B : Matrix (Fin k) (Fin k) R},
      B.HasBipartiteSigning → B.det ∈ Set.range (SignType.cast : SignType → R)
  | 0, B, _ => ⟨1, by simp⟩
  | k + 1, B, hB => by
    by_cases hcol : ∃ j₀ i₀ : Fin (k + 1), ∀ i : Fin (k + 1), i ≠ i₀ → B i j₀ = 0
    · obtain ⟨j₀, i₀, hj₀⟩ := hcol
      rw [det_succ_column B j₀, Finset.sum_eq_single i₀]
      · change _ ∈ MonoidHom.mrange (SignType.castHom : SignType →*₀ R).toMonoidHom
        have hneg1 : (-1 : R) ∈ MonoidHom.mrange (SignType.castHom : SignType →*₀ R).toMonoidHom :=
          ⟨-1, by simp⟩
        refine mul_mem (mul_mem (pow_mem hneg1 _) (hB.apply i₀ j₀)) ?_
        exact det_fin_mem_range_sign_of_hasBipartiteSigning
          (hB.submatrix i₀.succAbove j₀.succAbove Fin.succAbove_right_injective)
      · intro i _ hi
        simp [hj₀ i hi]
      · intro hi₀
        exact False.elim (hi₀ (Finset.mem_univ i₀))
    · obtain ⟨part, hpart⟩ := hB.exists_bipartition
      let w : Fin (k + 1) → R := fun i ↦ if part i then (1 : R) else -1
      have hw : ∀ i, w i = 1 ∨ w i = -1 := fun i ↦ by
        by_cases h : part i <;> simp [w, h]
      have hsum : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), w i * B i j = 0 := by
        intro j
        have hnot : ¬ ∃ i₀ : Fin (k + 1), ∀ i : Fin (k + 1), i ≠ i₀ → B i j = 0 :=
          fun ⟨i₀, hi₀⟩ ↦ hcol ⟨j, i₀, hi₀⟩
        push Not at hnot
        obtain ⟨i₁, -, hi₁⟩ := hnot 0
        obtain ⟨i₂, hne, hi₂⟩ := hnot i₁
        have hother : ∀ i : Fin (k + 1), i ≠ i₁ → i ≠ i₂ → B i j = 0 := by
          intro i hi_1 hi_2
          rcases hB.col_atMostTwoNonzero j hne.symm hi_1.symm hi_2.symm with h | h | h
          · exact False.elim (hi₁ h)
          · exact False.elim (hi₂ h)
          · exact h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₂⟩),
          Finset.sum_eq_zero]
        · rw [add_zero]
          exact hpart j i₁ i₂ hne.symm hi₁ hi₂
        · intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hi_2, hi'⟩
          rw [hother i (Finset.mem_erase.mp hi').1 hi_2, mul_zero]
      exact ⟨0, by simp [det_eq_zero_of_signed_row_sum_zero hw hsum]⟩

/-- **Heller–Tompkins signed-bipartition total unimodularity theorem.** Over any commutative ring
`R`, every matrix admitting a bipartite signing is totally unimodular. -/
theorem IsTotallyUnimodular.of_bipartiteSigning {A : Matrix m n R}
    (hA : A.HasBipartiteSigning) :
    A.IsTotallyUnimodular := by
  intro k f g hf _
  exact det_fin_mem_range_sign_of_hasBipartiteSigning (hA.submatrix f g hf)

/-- Dot-notation form of `Matrix.IsTotallyUnimodular.of_bipartiteSigning`. -/
theorem HasBipartiteSigning.isTotallyUnimodular {A : Matrix m n R}
    (hA : A.HasBipartiteSigning) :
    A.IsTotallyUnimodular :=
  IsTotallyUnimodular.of_bipartiteSigning hA

end HellerTompkins

/-! ### Complete bipartite incidence matrices -/

section BipartiteIncidence

/-- The complete bipartite incidence matrix `bipartiteIncidence ι κ R` of `K_{ι, κ}` over `R`,
with rows indexed by vertices `ι ⊕ κ` and columns indexed by edges `ι × κ`: column `(i', k')`
has `1` in row `Sum.inl i'` and row `Sum.inr k'`, and `0` everywhere else. -/
def bipartiteIncidence (ι κ R : Type*) [DecidableEq ι] [DecidableEq κ] [Zero R] [One R] :
    Matrix (ι ⊕ κ) (ι × κ) R :=
  of fun v e ↦
    match v with
    | Sum.inl i => if i = e.1 then 1 else 0
    | Sum.inr k => if k = e.2 then 1 else 0

/-- Definitional unfolding of `Matrix.bipartiteIncidence`. -/
theorem bipartiteIncidence_def (ι κ R : Type*) [DecidableEq ι] [DecidableEq κ] [Zero R] [One R] :
    bipartiteIncidence ι κ R =
      of fun v e ↦
        match v with
        | Sum.inl i => if i = e.1 then 1 else 0
        | Sum.inr k => if k = e.2 then 1 else 0 := by
  rfl

/-- Evaluation of `Matrix.bipartiteIncidence` on left-part vertices `Sum.inl i`. -/
@[simp, grind =]
theorem bipartiteIncidence_apply_inl {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] (i : ι) (e : ι × κ) :
    bipartiteIncidence ι κ R (Sum.inl i) e = if i = e.1 then 1 else 0 := by
  rfl

/-- Evaluation of `Matrix.bipartiteIncidence` on right-part vertices `Sum.inr k`. -/
@[simp, grind =]
theorem bipartiteIncidence_apply_inr {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] (k : κ) (e : ι × κ) :
    bipartiteIncidence ι κ R (Sum.inr k) e = if k = e.2 then 1 else 0 := by
  rfl

/-- Mapping `bipartiteIncidence` along a ring homomorphism yields `bipartiteIncidence` over the
target ring. -/
@[simp]
theorem map_bipartiteIncidence {ι κ R S : Type*} [DecidableEq ι] [DecidableEq κ]
    [NonAssocSemiring R] [NonAssocSemiring S] (φ : R →+* S) :
    (bipartiteIncidence ι κ R).map φ = bipartiteIncidence ι κ S := by
  ext v e
  cases v with
  | inl i => by_cases hi : i = e.1 <;> simp [hi]
  | inr k => by_cases hk : k = e.2 <;> simp [hk]

/-- Multiplying `bipartiteIncidence ι κ R` by a vector `x : ι × κ → R` computes the row sums on
`Sum.inl` and the column sums on `Sum.inr`. -/
theorem bipartiteIncidence_mulVec {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [NonAssocSemiring R] (x : ι × κ → R) :
    bipartiteIncidence ι κ R *ᵥ x =
      Sum.elim (fun i ↦ ∑ k : κ, x (i, k)) (fun k ↦ ∑ i : ι, x (i, k)) := by
  ext v
  cases v with
  | inl i =>
    simp only [mulVec, dotProduct, bipartiteIncidence_apply_inl, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  | inr k =>
    simp only [mulVec, dotProduct, bipartiteIncidence_apply_inr, Fintype.sum_prod_type,
      ite_mul, one_mul, zero_mul, Sum.elim_inr]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      simp [hk'.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))

/-- Left-vertex component of `(bipartiteIncidence ι κ R) *ᵥ x`. -/
@[simp]
theorem bipartiteIncidence_mulVec_inl {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [NonAssocSemiring R] (x : ι × κ → R) (i : ι) :
    (bipartiteIncidence ι κ R *ᵥ x) (Sum.inl i) = ∑ k : κ, x (i, k) := by
  rw [bipartiteIncidence_mulVec, Sum.elim_inl]

/-- Right-vertex component of `(bipartiteIncidence ι κ R) *ᵥ x`. -/
@[simp]
theorem bipartiteIncidence_mulVec_inr {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [NonAssocSemiring R] (x : ι × κ → R) (k : κ) :
    (bipartiteIncidence ι κ R *ᵥ x) (Sum.inr k) = ∑ i : ι, x (i, k) := by
  rw [bipartiteIncidence_mulVec, Sum.elim_inr]

/-- Every complete bipartite incidence matrix `bipartiteIncidence ι κ R` admits the canonical
bipartite signing `Sum.elim (fun _ ↦ true) (fun _ ↦ false)`. -/
theorem bipartiteIncidence_hasBipartiteSigning (ι κ R : Type*) [DecidableEq ι] [DecidableEq κ]
    [CommRing R] :
    (bipartiteIncidence ι κ R).HasBipartiteSigning := by
  refine ⟨fun v e ↦ ?_, fun e v₁ v₂ v₃ h12 h13 h23 ↦ ?_,
    Sum.elim (fun _ ↦ true) (fun _ ↦ false), fun e v₁ v₂ h12 hv₁ hv₂ ↦ ?_⟩
  · cases v with
    | inl i => by_cases hi : i = e.1 <;> [exact ⟨1, by simp [hi]⟩; exact ⟨0, by simp [hi]⟩]
    | inr k => by_cases hk : k = e.2 <;> [exact ⟨1, by simp [hk]⟩; exact ⟨0, by simp [hk]⟩]
  · rcases v₁ with i₁ | k₁ <;> rcases v₂ with i₂ | k₂ <;> rcases v₃ with i₃ | k₃
    · exact by_cases (fun h : i₁ = e.1 ↦ Or.inr (Or.inl (by
        simp [show i₂ ≠ e.1 from fun h2 ↦ h12 (by rw [h, h2])]))) (fun h ↦ Or.inl (by simp [h]))
    · exact by_cases (fun h : i₁ = e.1 ↦ Or.inr (Or.inl (by
        simp [show i₂ ≠ e.1 from fun h2 ↦ h12 (by rw [h, h2])]))) (fun h ↦ Or.inl (by simp [h]))
    · exact by_cases (fun h : i₁ = e.1 ↦ Or.inr (Or.inr (by
        simp [show i₃ ≠ e.1 from fun h3 ↦ h13 (by rw [h, h3])]))) (fun h ↦ Or.inl (by simp [h]))
    · exact by_cases (fun h : k₂ = e.2 ↦ Or.inr (Or.inr (by
        simp [show k₃ ≠ e.2 from fun h3 ↦ h23 (by rw [h, h3])])))
        (fun h ↦ Or.inr (Or.inl (by simp [h])))
    · exact by_cases (fun h : i₂ = e.1 ↦ Or.inr (Or.inr (by
        simp [show i₃ ≠ e.1 from fun h3 ↦ h23 (by rw [h, h3])])))
        (fun h ↦ Or.inr (Or.inl (by simp [h])))
    · exact by_cases (fun h : k₁ = e.2 ↦ Or.inr (Or.inr (by
        simp [show k₃ ≠ e.2 from fun h3 ↦ h13 (by rw [h, h3])]))) (fun h ↦ Or.inl (by simp [h]))
    · exact by_cases (fun h : k₁ = e.2 ↦ Or.inr (Or.inl (by
        simp [show k₂ ≠ e.2 from fun h2 ↦ h12 (by rw [h, h2])]))) (fun h ↦ Or.inl (by simp [h]))
    · exact by_cases (fun h : k₁ = e.2 ↦ Or.inr (Or.inl (by
        simp [show k₂ ≠ e.2 from fun h2 ↦ h12 (by rw [h, h2])]))) (fun h ↦ Or.inl (by simp [h]))
  · rcases v₁ with i₁ | k₁ <;> rcases v₂ with i₂ | k₂
    · have hi₁ : i₁ = e.1 := by_contra fun h ↦ hv₁ (by simp [h])
      have hi₂ : i₂ = e.1 := by_contra fun h ↦ hv₂ (by simp [h])
      exact False.elim (h12 (by rw [hi₁, hi₂]))
    · have hi₁ : i₁ = e.1 := by_contra fun h ↦ hv₁ (by simp [h])
      have hk₂ : k₂ = e.2 := by_contra fun h ↦ hv₂ (by simp [h])
      simp [hi₁, hk₂]
    · have hk₁ : k₁ = e.2 := by_contra fun h ↦ hv₁ (by simp [h])
      have hi₂ : i₂ = e.1 := by_contra fun h ↦ hv₂ (by simp [h])
      simp [hk₁, hi₂]
    · have hk₁ : k₁ = e.2 := by_contra fun h ↦ hv₁ (by simp [h])
      have hk₂ : k₂ = e.2 := by_contra fun h ↦ hv₂ (by simp [h])
      exact False.elim (h12 (by rw [hk₁, hk₂]))

/-- Every complete bipartite incidence matrix `bipartiteIncidence ι κ R` is totally unimodular
over any commutative ring `R`. -/
theorem bipartiteIncidence_isTotallyUnimodular (ι κ R : Type*) [DecidableEq ι] [DecidableEq κ]
    [CommRing R] :
    (bipartiteIncidence ι κ R).IsTotallyUnimodular :=
  (bipartiteIncidence_hasBipartiteSigning ι κ R).isTotallyUnimodular

end BipartiteIncidence

/-! ### Transportation polytopes and extreme-point integrality -/

section TransportationPolytope

/-- The transportation polytope in `Matrix ι κ ℝ` with supply marginals `r : ι → ℝ` and demand
marginals `c : κ → ℝ`: all entrywise nonnegative matrices whose row sums equal `r` and column sums
equal `c`. -/
def transportationPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (c : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {H | (∀ i k, 0 ≤ H i k) ∧ (∀ i, ∑ k, H i k = r i) ∧ (∀ k, ∑ i, H i k = c k)}

/-- Definitional unfolding of `Matrix.transportationPolytope`. -/
theorem transportationPolytope_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (c : κ → ℝ) :
    transportationPolytope r c =
      {H | (∀ i k, 0 ≤ H i k) ∧ (∀ i, ∑ k, H i k = r i) ∧ (∀ k, ∑ i, H i k = c k)} := by
  rfl

/-- Membership characterization for `Matrix.transportationPolytope`. -/
@[simp, grind =]
theorem mem_transportationPolytope_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {H : Matrix ι κ ℝ} :
    H ∈ transportationPolytope r c ↔
      (∀ i k, 0 ≤ H i k) ∧ (∀ i, ∑ k, H i k = r i) ∧ (∀ k, ∑ i, H i k = c k) :=
  Iff.rfl

/-- Every entry `H i k` of a matrix in `transportationPolytope r c` is bounded above by the row
marginal `r i`. -/
theorem mem_transportationPolytope_le_rowSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {H : Matrix ι κ ℝ}
    (hH : H ∈ transportationPolytope r c) (i : ι) (k : κ) :
    H i k ≤ r i := by
  rw [mem_transportationPolytope_iff] at hH
  calc
    H i k ≤ ∑ k', H i k' :=
      Finset.single_le_sum (fun k' _ ↦ hH.1 i k') (Finset.mem_univ k)
    _ = r i := hH.2.1 i

/-- Every entry `H i k` of a matrix in `transportationPolytope r c` is bounded above by the column
marginal `c k`. -/
theorem mem_transportationPolytope_le_colSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {r : ι → ℝ} {c : κ → ℝ} {H : Matrix ι κ ℝ}
    (hH : H ∈ transportationPolytope r c) (i : ι) (k : κ) :
    H i k ≤ c k := by
  rw [mem_transportationPolytope_iff] at hH
  calc
    H i k ≤ ∑ i', H i' k :=
      Finset.single_le_sum (fun i' _ ↦ hH.1 i' k) (Finset.mem_univ i)
    _ = c k := hH.2.2 k

/-- Every transportation polytope is convex in `Matrix ι κ ℝ`. -/
theorem convex_transportationPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (c : κ → ℝ) :
    Convex ℝ (transportationPolytope r c) := by
  rintro H₁ hH₁ H₂ hH₂ a b ha hb hab
  rw [mem_transportationPolytope_iff] at hH₁ hH₂ ⊢
  refine ⟨fun i k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hH₁.1 i k)) (mul_nonneg hb (hH₂.1 i k))
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hH₁.2.1 i, hH₂.2.1 i]
    rw [← add_mul, hab, one_mul]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hH₁.2.2 k, hH₂.2.2 k]
    rw [← add_mul, hab, one_mul]

/-- Every transportation polytope is closed in the product topology on `Matrix ι κ ℝ`. -/
theorem isClosed_transportationPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (c : κ → ℝ) :
    IsClosed (transportationPolytope r c) := by
  have heq : transportationPolytope r c =
      (⋂ i : ι, ⋂ k : κ, {H : Matrix ι κ ℝ | 0 ≤ H i k}) ∩
      (⋂ i : ι, {H : Matrix ι κ ℝ | ∑ k : κ, H i k = r i}) ∩
      (⋂ k : κ, {H : Matrix ι κ ℝ | ∑ i : ι, H i k = c k}) := by
    ext H
    simp [mem_transportationPolytope_iff, and_assoc]
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ ?_).inter
    (isClosed_iInter fun i ↦ ?_)).inter (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le continuous_const (continuous_id.matrix_elem i k)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_eq (by fun_prop) continuous_const

/-- Every transportation polytope is compact in `Matrix ι κ ℝ`. -/
theorem isCompact_transportationPolytope {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (c : κ → ℝ) :
    IsCompact (transportationPolytope r c) := by
  let box : Set (ι → κ → ℝ) := Set.pi Set.univ fun i ↦ Set.pi Set.univ fun _ : κ ↦ Set.Icc 0 (r i)
  have hbox_comp : IsCompact (Matrix.of '' box) :=
    (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (Continuous.matrixOf continuous_id)
  refine IsCompact.of_isClosed_subset hbox_comp (isClosed_transportationPolytope r c) ?_
  intro H hH
  refine ⟨fun i k ↦ H i k, ?_, ?_⟩
  · intro i _ k _
    exact ⟨(mem_transportationPolytope_iff.mp hH).1 i k,
      mem_transportationPolytope_le_rowSum hH i k⟩
  · ext i k
    rfl

/-- Flattens `Matrix ι κ R` to `ι × κ → R` as a linear equivalence. -/
private def prodCurryLinearEquiv (ι κ R : Type*) [Semiring R] :
    Matrix ι κ R ≃ₗ[R] (ι × κ → R) where
  toFun H p := H p.1 p.2
  invFun x := of fun i k ↦ x (i, k)
  left_inv H := by
    ext i k
    rfl
  right_inv x := by
    ext p
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma prodCurryLinearEquiv_apply {ι κ R : Type*} [Semiring R]
    (H : Matrix ι κ R) (p : ι × κ) :
    prodCurryLinearEquiv ι κ R H p = H p.1 p.2 := rfl

@[simp] private lemma prodCurryLinearEquiv_symm_apply {ι κ R : Type*} [Semiring R]
    (x : ι × κ → R) (i : ι) (k : κ) :
    (prodCurryLinearEquiv ι κ R).symm x i k = x (i, k) := rfl

/-- **Integrality of transportation polytope extreme points.** For integer supply and demand vectors
`r : ι → ℤ` and `c : κ → ℤ`, every extreme point of `transportationPolytope r c` is entrywise
integer-valued. -/
theorem extremePoints_transportationPolytope_subset_int {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → ℤ) (c : κ → ℤ) :
    ∀ H ∈ Set.extremePoints ℝ
        (transportationPolytope (fun i ↦ (r i : ℝ)) (fun k ↦ (c k : ℝ))),
      ∀ i k, ∃ z : ℤ, (z : ℝ) = H i k := by
  classical
  intro H hH i k
  let e := prodCurryLinearEquiv ι κ ℝ
  let P : Set (Matrix ι κ ℝ) := transportationPolytope (fun i ↦ (r i : ℝ)) (fun k ↦ (c k : ℝ))
  let A_ℤ : Matrix (ι ⊕ κ) (ι × κ) ℤ := bipartiteIncidence ι κ ℤ
  let A_ℝ : Matrix (ι ⊕ κ) (ι × κ) ℝ := A_ℤ.map (Int.cast : ℤ → ℝ)
  have hA_ℝ : A_ℝ = bipartiteIncidence ι κ ℝ :=
    map_bipartiteIncidence (Int.castRingHom ℝ)
  let ℓ : ι × κ → ℤ := fun _ ↦ 0
  let u : ι × κ → ℤ := fun p ↦ r p.1
  let b : ι ⊕ κ → ℤ := Sum.elim r c
  have himg : e '' P =
      {x : ι × κ → ℝ | (fun p ↦ (ℓ p : ℝ)) ≤ x ∧ x ≤ (fun p ↦ (u p : ℝ)) ∧
        (fun v ↦ (b v : ℝ)) ≤ A_ℝ *ᵥ x ∧ A_ℝ *ᵥ x ≤ (fun v ↦ (b v : ℝ))} := by
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨M, hM, rfl⟩
      have hMx : A_ℝ *ᵥ e M = Sum.elim (fun i ↦ (r i : ℝ)) (fun k ↦ (c k : ℝ)) := by
        rw [hA_ℝ, bipartiteIncidence_mulVec]
        ext v
        cases v with
        | inl i' =>
          simp only [Sum.elim_inl, e, prodCurryLinearEquiv_apply]
          exact (mem_transportationPolytope_iff.mp hM).2.1 i'
        | inr k' =>
          simp only [Sum.elim_inr, e, prodCurryLinearEquiv_apply]
          exact (mem_transportationPolytope_iff.mp hM).2.2 k'
      refine ⟨fun p ↦ ?_, fun p ↦ ?_, ?_, ?_⟩
      · simpa [e, ℓ] using (mem_transportationPolytope_iff.mp hM).1 p.1 p.2
      · simpa [e, u] using mem_transportationPolytope_le_rowSum hM p.1 p.2
      · rw [hMx]; intro v; cases v <;> simp [b]
      · rw [hMx]; intro v; cases v <;> simp [b]
    · rintro ⟨hℓ, _, hb₁, hb₂⟩
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      have hAx : A_ℝ *ᵥ x = fun v ↦ (b v : ℝ) := le_antisymm hb₂ hb₁
      rw [hA_ℝ, bipartiteIncidence_mulVec] at hAx
      rw [mem_transportationPolytope_iff]
      refine ⟨fun i' k' ↦ ?_, fun i' ↦ ?_, fun k' ↦ ?_⟩
      · simpa [e, ℓ] using hℓ (i', k')
      · simpa [e, b] using congrFun hAx (Sum.inl i')
      · simpa [e, b] using congrFun hAx (Sum.inr k')
  have heH : e H ∈ Set.extremePoints ℝ (e '' P) := by
    rw [← image_extremePoints]
    exact Set.mem_image_of_mem e hH
  rw [himg] at heH
  have htu : A_ℤ.IsTotallyUnimodular := bipartiteIncidence_isTotallyUnimodular ι κ ℤ
  have hint := htu.extremePoints_box_inter_subset_intPoints ℓ u b b heH
  exact (mem_intPoints_iff.mp hint) (i, k)

/-- **Characterization of extreme points of unit-supply transportation polytopes.** A matrix `H`
is an extreme point of `transportationPolytope (fun _ ↦ 1) (fun k ↦ (c k : ℝ))` if and only if
`H` is feasible and every entry `H i k` equals `0` or `1`. -/
theorem extremePoints_unitTransportationPolytope_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℤ) {H : Matrix ι κ ℝ} :
    H ∈ Set.extremePoints ℝ (transportationPolytope (fun _ ↦ 1) (fun k ↦ (c k : ℝ))) ↔
      H ∈ transportationPolytope (fun _ ↦ 1) (fun k ↦ (c k : ℝ)) ∧
        ∀ i k, H i k = 0 ∨ H i k = 1 := by
  have h1 : (fun _ : ι ↦ (1 : ℝ)) = fun i ↦ (((fun _ : ι ↦ (1 : ℤ)) i : ℤ) : ℝ) := by
    ext i
    simp
  constructor
  · intro hH
    have hH₀ := extremePoints_subset hH
    refine ⟨hH₀, fun i k ↦ ?_⟩
    have h0 : 0 ≤ H i k := (mem_transportationPolytope_iff.mp hH₀).1 i k
    have hle : H i k ≤ 1 := mem_transportationPolytope_le_rowSum hH₀ i k
    rw [h1] at hH
    obtain ⟨z, hz⟩ := extremePoints_transportationPolytope_subset_int (fun _ ↦ 1) c H hH i k
    rw [← hz] at h0 hle ⊢
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast hle
    have hcases : z = 0 ∨ z = 1 := by omega
    rcases hcases with rfl | rfl <;> [exact Or.inl (by simp); exact Or.inr (by simp)]
  · rintro ⟨hH, h01⟩
    refine mem_extremePoints.mpr ⟨hH, fun H₁ hH₁ H₂ hH₂ hseg ↦ ?_⟩
    rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
    have hentry : ∀ i k, H₁ i k = H i k ∧ H₂ i k = H i k := by
      intro i k
      have hcomb : a * H₁ i k + b * H₂ i k = H i k := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun heq i) k
      have h1_0 : 0 ≤ H₁ i k := (mem_transportationPolytope_iff.mp hH₁).1 i k
      have h2_0 : 0 ≤ H₂ i k := (mem_transportationPolytope_iff.mp hH₂).1 i k
      have h1_1 : H₁ i k ≤ 1 := mem_transportationPolytope_le_rowSum hH₁ i k
      have h2_1 : H₂ i k ≤ 1 := mem_transportationPolytope_le_rowSum hH₂ i k
      rcases h01 i k with h0 | h1'
      · rw [h0] at hcomb ⊢
        have ha1 : a * H₁ i k = 0 := by nlinarith
        have hb1 : b * H₂ i k = 0 := by nlinarith
        exact ⟨(mul_eq_zero.mp ha1).resolve_left ha.ne',
          (mul_eq_zero.mp hb1).resolve_left hb.ne'⟩
      · rw [h1'] at hcomb ⊢
        have ha1 : a * (1 - H₁ i k) = 0 := by nlinarith
        have hb1 : b * (1 - H₂ i k) = 0 := by nlinarith
        exact ⟨by linarith [(mul_eq_zero.mp ha1).resolve_left ha.ne'],
          by linarith [(mul_eq_zero.mp hb1).resolve_left hb.ne']⟩
    exact ⟨Matrix.ext fun i k ↦ (hentry i k).1, Matrix.ext fun i k ↦ (hentry i k).2⟩

end TransportationPolytope

/-! ### Non-vacuity and odd-cycle sharpness witnesses -/

section Witnesses

/-- Positive witness on `Fin 2 × Fin 2`: the `4 × 4` incidence matrix of `K_{2,2}` admits a
bipartite signing. -/
theorem bipartiteIncidence_fin_two_hasBipartiteSigning :
    (bipartiteIncidence (Fin 2) (Fin 2) ℤ).HasBipartiteSigning :=
  bipartiteIncidence_hasBipartiteSigning (Fin 2) (Fin 2) ℤ

/-- Positive witness on `Fin 2 × Fin 2`: the `4 × 4` incidence matrix of `K_{2,2}` is totally
unimodular. -/
theorem bipartiteIncidence_fin_two_isTotallyUnimodular :
    (bipartiteIncidence (Fin 2) (Fin 2) ℤ).IsTotallyUnimodular :=
  bipartiteIncidence_isTotallyUnimodular (Fin 2) (Fin 2) ℤ

/-- Positive witness on `Fin 2 × Fin 2`: the `2 × 2` identity matrix is an extreme point of the
`2 × 2` doubly stochastic (unit-supply, unit-demand) transportation polytope. -/
theorem one_mem_extremePoints_unitTransportationPolytope_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Set.extremePoints ℝ (transportationPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) := by
  simpa using (extremePoints_unitTransportationPolytope_iff
    (ι := Fin 2) (κ := Fin 2) (fun _ ↦ 1) (H := 1)).mpr
    ⟨⟨fun i k ↦ by by_cases hik : i = k <;> simp [Matrix.one_apply, hik],
      fun i ↦ by fin_cases i <;> simp [Matrix.one_apply],
      fun k ↦ by fin_cases k <;> simp [Matrix.one_apply]⟩,
      fun i k ↦ by by_cases hik : i = k <;> simp [Matrix.one_apply, hik]⟩

/-- Strict interior witness on `Fin 2 × Fin 2`: the constant `1/2` matrix lies in the `2 × 2`
unit transportation polytope but is not an extreme point. -/
theorem half_mem_transportationPolytope_not_extreme_fin_two :
    (of fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) ∈
      transportationPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1) \
        Set.extremePoints ℝ
          (transportationPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) := by
  refine ⟨⟨fun _ _ ↦ by norm_num, fun i ↦ by norm_num, fun k ↦ by norm_num⟩, fun h ↦ ?_⟩
  have h' := (extremePoints_unitTransportationPolytope_iff
    (ι := Fin 2) (κ := Fin 2) (fun _ ↦ 1) (H := of fun _ _ ↦ (1 / 2 : ℝ))).mp (by simpa using h)
  rcases h'.2 0 0 with h0 | h0 <;> norm_num at h0

/-- The unoriented vertex-edge incidence matrix of the triangle `K₃` over `ℤ`, with rows
`(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)`. -/
def oddTriangleIncidence : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j ↦ if (i : ℕ) + (j : ℕ) = 2 then 0 else 1

/-- Definitional unfolding of `Matrix.oddTriangleIncidence`. -/
theorem oddTriangleIncidence_def :
    oddTriangleIncidence = of fun i j : Fin 3 ↦ if (i : ℕ) + (j : ℕ) = 2 then 0 else 1 := by
  rfl

/-- Entry evaluation for `Matrix.oddTriangleIncidence`. -/
@[simp]
theorem oddTriangleIncidence_apply (i j : Fin 3) :
    oddTriangleIncidence i j = if (i : ℕ) + (j : ℕ) = 2 then 0 else 1 := by
  rfl

/-- The `K₃` incidence matrix `oddTriangleIncidence` has determinant `-2`. -/
theorem det_oddTriangleIncidence : oddTriangleIncidence.det = -2 := by
  rw [det_fin_three]
  decide

/-- Negative witness on `Fin 3`: `oddTriangleIncidence` is not totally unimodular. -/
theorem not_isTotallyUnimodular_oddTriangleIncidence :
    ¬ oddTriangleIncidence.IsTotallyUnimodular := by
  intro htu
  obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype oddTriangleIncidence).mp htu (Fin 3) id id
  rw [submatrix_id_id, det_oddTriangleIncidence] at hs
  cases s <;> revert hs <;> decide

/-- Negative witness on `Fin 3`: `oddTriangleIncidence` does not admit a bipartite signing,
showing that bipartiteness in the Heller–Tompkins theorem cannot be omitted. -/
theorem not_hasBipartiteSigning_oddTriangleIncidence :
    ¬ oddTriangleIncidence.HasBipartiteSigning :=
  fun h ↦ not_isTotallyUnimodular_oddTriangleIncidence h.isTotallyUnimodular

/-- Combined positive and negative separation witness contrasting `bipartiteIncidence (Fin 2)
(Fin 2) ℤ` and the `2 × 2` doubly stochastic extreme point `(1 : Matrix (Fin 2) (Fin 2) ℝ)` with
the non-bipartite triangle incidence matrix `oddTriangleIncidence`. -/
theorem exists_nontrivial_bipartiteSigning_separation :
    (bipartiteIncidence (Fin 2) (Fin 2) ℤ).HasBipartiteSigning ∧
    (bipartiteIncidence (Fin 2) (Fin 2) ℤ).IsTotallyUnimodular ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Set.extremePoints ℝ (transportationPolytope (fun _ : Fin 2 ↦ 1) (fun _ : Fin 2 ↦ 1)) ∧
    ¬ oddTriangleIncidence.HasBipartiteSigning ∧
    ¬ oddTriangleIncidence.IsTotallyUnimodular :=
  ⟨bipartiteIncidence_fin_two_hasBipartiteSigning,
    bipartiteIncidence_fin_two_isTotallyUnimodular,
    one_mem_extremePoints_unitTransportationPolytope_fin_two,
    not_hasBipartiteSigning_oddTriangleIncidence,
    not_isTotallyUnimodular_oddTriangleIncidence⟩

end Witnesses

end Matrix
