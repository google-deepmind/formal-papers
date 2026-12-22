module

public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.CompoundMatrix

/-!
# Peña's Block Parametrization of Sign Consistency

For `1 ≤ m < n` and an `n × m` matrix `X` whose leading `m × m` block `X₀` is invertible, this
module formalizes Peña's block parametrization of `m`-sign consistency and strict `m`-sign
consistency via the `(n - m) × m` block matrix `C = B * K_m`, where
`X * X₀⁻¹ = [I_m; B]` and `K_m = Matrix.signedAntidiag R m`.

## Main declarations

- `Matrix.leadingSquareBlock`, `Matrix.trailingRowsBlock`, `Matrix.penaBlockMatrix`: leading
  `m × m` block, trailing `(n - m) × m` block, and Peña's block matrix `C = B * K_m`, with
  `_def` / `_apply` APIs and block-partition identities for `X * X₀⁻¹ * K_m`.
- `Matrix.penaMinorIndexEquiv`: explicit canonical bijection between non-leading row embeddings
  `γ ≠ Fin.castLEOrderEmb hmn.le` and
  `Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.1 ↪o Fin (n - m)) × (Fin r.1 ↪o Fin m)`.
- `Matrix.det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix`,
  `Matrix.det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix_of_det_ne_zero`: Peña's
  determinant identity `det X[γ | all] = det(X₀) * det C[α | β]`.
- `Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix`,
  `Matrix.isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix`,
  `Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix_of_det_ne_zero`,
  `Matrix.isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix_of_det_ne_zero`:
  characterizations `X ∈ SC_m ↔ C ∈ TN` and `X ∈ SSC_m ↔ C ∈ TP`.
- `Matrix.penaBlockMatrix_witness_finThree_finTwo`,
  `Matrix.isTotallyPositive_penaBlockMatrix_witness_finThree_finTwo`,
  `Matrix.exists_isTotallyPositive_penaBlockMatrix_finThree_finTwo`: concrete `Fin 3 × Fin 2`
  Vandermonde-transpose witness with Peña block matrix `(2, 1) ∈ TP`.

## References

* Maya V. Marmary, Christian Grussler, *Tractable Downfall of Basis Pursuit in Structured Sparse
  Optimization*, arXiv:2503.19126 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Block carriers and partition identities -/

section BlockCarriers

variable {n m : ℕ} {R : Type*}

/-- The leading `m × m` block `X[0, ..., m - 1 | all]` of an `n × m` matrix `X` (`m ≤ n`). -/
def leadingSquareBlock (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin m) (Fin m) R :=
  X.submatrix (Fin.castLE hmn) id

/-- Definitional unfolding of `Matrix.leadingSquareBlock`. -/
theorem leadingSquareBlock_def (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    leadingSquareBlock hmn X = X.submatrix (Fin.castLE hmn) id := rfl

/-- Entrywise evaluation of `Matrix.leadingSquareBlock`. -/
@[simp, grind =]
theorem leadingSquareBlock_apply (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) (i j : Fin m) :
    leadingSquareBlock hmn X i j = X (Fin.castLE hmn i) j := rfl

/-- The trailing `(n - m) × m` block `X[m, ..., n - 1 | all]` of an `n × m` matrix `X`
(`m ≤ n`). -/
def trailingRowsBlock (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin (n - m)) (Fin m) R :=
  X.submatrix (fun i ↦ ⟨m + i.val, by omega⟩) id

/-- Definitional unfolding of `Matrix.trailingRowsBlock`. -/
theorem trailingRowsBlock_def (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    trailingRowsBlock hmn X = X.submatrix (fun i ↦ ⟨m + i.val, by omega⟩) id := rfl

/-- Entrywise evaluation of `Matrix.trailingRowsBlock`. -/
@[simp, grind =]
theorem trailingRowsBlock_apply (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R)
    (i : Fin (n - m)) (j : Fin m) :
    trailingRowsBlock hmn X i j = X ⟨m + i.val, by omega⟩ j := rfl

/-- Peña's `(n - m) × m` block matrix `C = B * K_m`, where `B = trailingRowsBlock hmn X *
(leadingSquareBlock hmn X)⁻¹` and `K_m = signedAntidiag R m`. -/
noncomputable def penaBlockMatrix [CommRing R] (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin (n - m)) (Fin m) R :=
  trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m

/-- Definitional unfolding of `Matrix.penaBlockMatrix`. -/
theorem penaBlockMatrix_def [CommRing R] (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    penaBlockMatrix hmn X =
      trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m := rfl

/-- Entrywise evaluation of `Matrix.penaBlockMatrix`: entry `(i, j)` equals `(-1) ^ j.1` times
entry `(i, j.rev)` of `trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹`. -/
@[simp, grind =]
theorem penaBlockMatrix_apply [CommRing R] (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R)
    (i : Fin (n - m)) (j : Fin m) :
    penaBlockMatrix hmn X i j =
      (trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹) i j.rev * (-1 : R) ^ j.val := by
  rw [penaBlockMatrix_def, Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · congr 1
    rw [signedAntidiag_apply_eq_ite_rev]
    simp only [Fin.rev_rev, ↓reduceIte]
  · intro k _ hk
    have h0 : signedAntidiag R m k j = 0 := by
      rw [signedAntidiag_apply_eq_ite_rev]
      have hne : j ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
      simp only [hne, ↓reduceIte]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma submatrix_mul_id {ι κ μ ν R' : Type*} [Fintype κ] [CommRing R']
    (A : Matrix ι κ R') (B : Matrix κ ν R') (f : μ → ι) :
    (A * B).submatrix f id = A.submatrix f id * B := by
  ext i j; simp [Matrix.mul_apply]

/-- When `leadingSquareBlock hmn X` is a unit, the leading `m × m` block of
`X * (leadingSquareBlock hmn X)⁻¹` is `1`. -/
theorem mul_leadingSquareBlock_inv_submatrix_leading [CommRing R] {hmn : m ≤ n}
    {X : Matrix (Fin n) (Fin m) R} (hX₀ : IsUnit (leadingSquareBlock hmn X)) :
    (X * (leadingSquareBlock hmn X)⁻¹).submatrix (Fin.castLE hmn) id = 1 := by
  have hdet : IsUnit (leadingSquareBlock hmn X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX₀
  rw [submatrix_mul_id, ← leadingSquareBlock_def, Matrix.mul_nonsing_inv _ hdet]

/-- The trailing `(n - m) × m` block of `X * (leadingSquareBlock hmn X)⁻¹` is
`trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹`. -/
theorem mul_leadingSquareBlock_inv_submatrix_trailing [CommRing R] (hmn : m ≤ n)
    (X : Matrix (Fin n) (Fin m) R) :
    (X * (leadingSquareBlock hmn X)⁻¹).submatrix (fun i : Fin (n - m) ↦ ⟨m + i.val, by omega⟩) id =
      trailingRowsBlock hmn X * (leadingSquareBlock hmn X)⁻¹ := by
  rw [submatrix_mul_id, ← trailingRowsBlock_def]

/-- When `leadingSquareBlock hmn X` is a unit, the leading `m × m` block of
`X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m` equals `signedAntidiag R m`. -/
theorem mul_leadingSquareBlock_inv_mul_signedAntidiag_submatrix_leading [CommRing R]
    {hmn : m ≤ n} {X : Matrix (Fin n) (Fin m) R} (hX₀ : IsUnit (leadingSquareBlock hmn X)) :
    (X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m).submatrix (Fin.castLE hmn) id =
      signedAntidiag R m := by
  rw [submatrix_mul_id, mul_leadingSquareBlock_inv_submatrix_leading hX₀, Matrix.one_mul]

/-- The trailing `(n - m) × m` block of `X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m`
equals `penaBlockMatrix hmn X`. -/
theorem mul_leadingSquareBlock_inv_mul_signedAntidiag_submatrix_trailing [CommRing R]
    (hmn : m ≤ n) (X : Matrix (Fin n) (Fin m) R) :
    (X * (leadingSquareBlock hmn X)⁻¹ * signedAntidiag R m).submatrix
        (fun i : Fin (n - m) ↦ ⟨m + i.val, by omega⟩) id =
      penaBlockMatrix hmn X := by
  rw [submatrix_mul_id, mul_leadingSquareBlock_inv_submatrix_trailing, ← penaBlockMatrix_def]

end BlockCarriers

/-! ### 2. Explicit minor-index equivalence -/

section MinorIndexEquiv

/-- The trailing shifted row indices `{z : Fin (n - m) | m + z ∈ im γ}` of an order embedding
`γ : Fin m ↪o Fin n`. -/
def penaTrailingFinset {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) : Finset (Fin (n - m)) :=
  Finset.univ.filter fun z ↦ ∃ i : Fin m, γ i = ⟨m + z.val, by omega⟩

/-- Definitional unfolding of `Matrix.penaTrailingFinset`. -/
theorem penaTrailingFinset_def {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    penaTrailingFinset hmn γ =
      Finset.univ.filter fun z ↦ ∃ i : Fin m, γ i = ⟨m + z.val, by omega⟩ := rfl

/-- Membership characterization for `Matrix.penaTrailingFinset`. -/
@[simp, grind =]
theorem mem_penaTrailingFinset {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) (z : Fin (n - m)) :
    z ∈ penaTrailingFinset hmn γ ↔ (⟨m + z.val, by omega⟩ : Fin n) ∈ Set.range γ := by
  simp [penaTrailingFinset_def, eq_comm]

/-- The omitted leading row indices `{x : Fin m | castLE x ∉ im γ}` of an order embedding
`γ : Fin m ↪o Fin n`. -/
def penaOmittedFinset {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin m, γ i ≠ Fin.castLE hmn x

/-- Definitional unfolding of `Matrix.penaOmittedFinset`. -/
theorem penaOmittedFinset_def {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    penaOmittedFinset hmn γ =
      Finset.univ.filter fun x ↦ ∀ i : Fin m, γ i ≠ Fin.castLE hmn x := rfl

/-- Membership characterization for `Matrix.penaOmittedFinset`. -/
@[simp, grind =]
theorem mem_penaOmittedFinset {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) (x : Fin m) :
    x ∈ penaOmittedFinset hmn γ ↔ Fin.castLE hmn x ∉ Set.range γ := by
  simp [penaOmittedFinset_def]

private lemma penaOmittedFinset_eq_compl {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    penaOmittedFinset hmn γ =
      (Finset.univ.filter fun x : Fin m ↦ ∃ i : Fin m, γ i = Fin.castLE hmn x)ᶜ := by
  ext x; simp

/-- Embedding of `Fin m` into the leading `m` rows of `Fin n` (`m ≤ n`). -/
def penaLeadingEmb {m n : ℕ} (hmn : m ≤ n) : Fin m ↪ Fin n :=
  Fin.castLEEmb hmn

@[simp, grind =]
theorem penaLeadingEmb_apply {m n : ℕ} (hmn : m ≤ n) (x : Fin m) :
    penaLeadingEmb hmn x = Fin.castLE hmn x := rfl

/-- Embedding of `Fin (n - m)` into the trailing `n - m` rows of `Fin n` (`m ≤ n`). -/
def penaTrailingEmb {m n : ℕ} (hmn : m ≤ n) : Fin (n - m) ↪ Fin n where
  toFun z := ⟨m + z.val, by omega⟩
  inj' a b hab := Fin.ext (by simp only [Fin.ext_iff] at hab; omega)

@[simp, grind =]
theorem penaTrailingEmb_apply {m n : ℕ} (hmn : m ≤ n) (z : Fin (n - m)) :
    penaTrailingEmb hmn z = ⟨m + z.val, by omega⟩ := rfl

private lemma pena_split_finset_eq_map {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    ((penaOmittedFinset hmn γ)ᶜ.map (penaLeadingEmb hmn)) ∪
        ((penaTrailingFinset hmn γ).map (penaTrailingEmb hmn)) =
      Finset.univ.map γ.toEmbedding := by
  ext y
  simp only [Finset.mem_union, Finset.mem_map, Finset.mem_compl, mem_penaOmittedFinset, not_not,
    mem_penaTrailingFinset, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  constructor
  · rintro (⟨x, ⟨i, hi⟩, rfl⟩ | ⟨z, ⟨i, hi⟩, rfl⟩)
    · exact ⟨i, hi⟩
    · exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    by_cases hy : (γ i).val < m
    · left
      refine ⟨⟨(γ i).val, hy⟩, ⟨i, Fin.ext rfl⟩, Fin.ext rfl⟩
    · right
      refine ⟨⟨(γ i).val - m, by omega⟩, ⟨i, Fin.ext (by simp; omega)⟩, Fin.ext (by simp; omega)⟩

private lemma pena_split_disjoint {m n : ℕ} (hmn : m ≤ n)
    (S : Finset (Fin m)) (A : Finset (Fin (n - m))) :
    Disjoint (S.map (penaLeadingEmb hmn)) (A.map (penaTrailingEmb hmn)) := by
  rw [Finset.disjoint_left]
  rintro y hy1 hy2
  rcases Finset.mem_map.mp hy1 with ⟨x, _, rfl⟩
  rcases Finset.mem_map.mp hy2 with ⟨z, _, hz⟩
  have hval := congrArg Fin.val hz
  simp only [penaTrailingEmb_apply, penaLeadingEmb_apply, Fin.val_castLE] at hval
  have := x.isLt
  omega

/-- The omitted leading-row set and the trailing-row set of any `γ : Fin m ↪o Fin n` have equal
cardinality (`m ≤ n`). -/
theorem penaOmittedFinset_card_eq {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    (penaOmittedFinset hmn γ).card = (penaTrailingFinset hmn γ).card := by
  have hsplit := congrArg Finset.card (pena_split_finset_eq_map hmn γ)
  rw [Finset.card_union_of_disjoint (pena_split_disjoint hmn _ _), Finset.card_map,
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin,
    Finset.card_compl, Fintype.card_fin] at hsplit
  have hle : (penaOmittedFinset hmn γ).card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (penaOmittedFinset hmn γ)
  omega

private lemma penaTrailingFinset_card_pos_of_ne {m n : ℕ} (hmn : m ≤ n)
    {γ : Fin m ↪o Fin n} (hne : γ ≠ Fin.castLEOrderEmb hmn) :
    1 ≤ (penaTrailingFinset hmn γ).card := by
  by_contra hlt
  have hzero : (penaTrailingFinset hmn γ).card = 0 := by omega
  have hOmitZero : (penaOmittedFinset hmn γ).card = 0 := by
    rw [penaOmittedFinset_card_eq hmn γ, hzero]
  rw [Finset.card_eq_zero] at hOmitZero
  have hrange : Set.range γ = Set.range (Fin.castLEOrderEmb hmn) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hy : (γ i).val < m
      · exact ⟨⟨(γ i).val, hy⟩, Fin.ext rfl⟩
      · have hz : (⟨(γ i).val - m, by omega⟩ : Fin (n - m)) ∈ penaTrailingFinset hmn γ := by
          rw [mem_penaTrailingFinset]; exact ⟨i, Fin.ext (by dsimp; omega)⟩
        rw [Finset.card_eq_zero.mp hzero] at hz
        exact (Finset.notMem_empty _ hz).elim
    · rintro ⟨x, rfl⟩
      have hx : x ∉ penaOmittedFinset hmn γ := by rw [hOmitZero]; exact Finset.notMem_empty x
      rw [mem_penaOmittedFinset, not_not] at hx
      exact hx
  exact hne ((OrderEmbedding.range_inj_of_wellFoundedLT).mp hrange)

/-- For `γ ≠ Fin.castLEOrderEmb hmn`, the trailing-row cardinality lies in
`Finset.Icc 1 (min m (n - m))`. -/
theorem penaTrailingFinset_card_mem_Icc {m n : ℕ} (hmn : m ≤ n)
    {γ : Fin m ↪o Fin n} (hne : γ ≠ Fin.castLEOrderEmb hmn) :
    (penaTrailingFinset hmn γ).card ∈ Finset.Icc 1 (min m (n - m)) := by
  rw [Finset.mem_Icc]
  refine ⟨penaTrailingFinset_card_pos_of_ne hmn hne, le_min ?_ ?_⟩
  · rw [← penaOmittedFinset_card_eq hmn γ]
    simpa [Fintype.card_fin] using Finset.card_le_univ (penaOmittedFinset hmn γ)
  · simpa [Fintype.card_fin] using Finset.card_le_univ (penaTrailingFinset hmn γ)

/-- Order embedding enumerating `penaOmittedFinset hmn γ` in increasing order. -/
def penaOmittedOrderEmb {m n : ℕ} (hmn : m ≤ n) (γ : Fin m ↪o Fin n) :
    Fin (penaTrailingFinset hmn γ).card ↪o Fin m :=
  (penaOmittedFinset hmn γ).orderEmbOfFin (penaOmittedFinset_card_eq hmn γ)

/-- Reversal-conjugation `v ↦ (uEmb v.rev).rev` of an order embedding `uEmb : Fin r ↪o Fin m`. -/
def penaRevOrderEmb {r m : ℕ} (uEmb : Fin r ↪o Fin m) : Fin r ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun v ↦ (uEmb v.rev).rev) fun _ _ h ↦
    Fin.rev_lt_rev.mpr (uEmb.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr h))

@[simp, grind =]
theorem penaRevOrderEmb_apply {r m : ℕ} (uEmb : Fin r ↪o Fin m) (v : Fin r) :
    penaRevOrderEmb uEmb v = (uEmb v.rev).rev := rfl

private lemma penaRevOrderEmb_involutive {r m : ℕ} (uEmb : Fin r ↪o Fin m) :
    penaRevOrderEmb (penaRevOrderEmb uEmb) = uEmb := by
  ext v; simp

/-- Reconstructed `m`-element subset of `Fin n` associated to `(α, β)`. -/
def penaReconstructFinset {m n r : ℕ} (hmn : m ≤ n)
    (α : Fin r ↪o Fin (n - m)) (β : Fin r ↪o Fin m) : Finset (Fin n) :=
  ((Finset.univ.map (penaRevOrderEmb β).toEmbedding)ᶜ.map (penaLeadingEmb hmn)) ∪
    ((Finset.univ.map α.toEmbedding).map (penaTrailingEmb hmn))

/-- Cardinality of `Matrix.penaReconstructFinset hmn α β` is `m` when `r ≤ m`. -/
theorem penaReconstructFinset_card {m n r : ℕ} (hmn : m ≤ n) (hr : r ≤ m)
    (α : Fin r ↪o Fin (n - m)) (β : Fin r ↪o Fin m) :
    (penaReconstructFinset hmn α β).card = m := by
  rw [penaReconstructFinset, Finset.card_union_of_disjoint (pena_split_disjoint hmn _ _),
    Finset.card_map, Finset.card_map, Finset.card_compl, Finset.card_map, Finset.card_univ,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The reconstructed order embedding associated to `(α, β)` (`1 ≤ r ≤ m`) is distinct from
`Fin.castLEOrderEmb hmn`. -/
theorem penaReconstruct_ne_castLE {m n r : ℕ} (hmn : m ≤ n) (hr1 : 1 ≤ r) (hr : r ≤ m)
    (α : Fin r ↪o Fin (n - m)) (β : Fin r ↪o Fin m) :
    (penaReconstructFinset hmn α β).orderEmbOfFin (penaReconstructFinset_card hmn hr α β) ≠
      Fin.castLEOrderEmb hmn := by
  intro heq
  let z₀ := α ⟨0, hr1⟩
  have hz₀_mem : penaTrailingEmb hmn z₀ ∈ penaReconstructFinset hmn α β := by
    rw [penaReconstructFinset, Finset.mem_union]
    right
    exact Finset.mem_map.mpr ⟨z₀, Finset.mem_map.mpr ⟨⟨0, hr1⟩, Finset.mem_univ _, rfl⟩, rfl⟩
  have hrange := Finset.range_orderEmbOfFin (penaReconstructFinset hmn α β)
    (penaReconstructFinset_card hmn hr α β)
  have hz₀_rng : penaTrailingEmb hmn z₀ ∈
      Set.range ((penaReconstructFinset hmn α β).orderEmbOfFin
        (penaReconstructFinset_card hmn hr α β)) := by
    rw [hrange]; exact hz₀_mem
  rw [heq] at hz₀_rng
  rcases hz₀_rng with ⟨x, hx⟩
  have hval := congrArg Fin.val hx
  simp only [Fin.coe_castLEOrderEmb, Fin.val_castLE, penaTrailingEmb_apply] at hval
  have := x.isLt
  omega

private lemma sigma_eq_of_range_eq {m n : ℕ}
    {k₁ k₂ : Finset.Icc 1 (min m (n - m))} (hk : k₁.val = k₂.val)
    {α₁ : Fin k₁.val ↪o Fin (n - m)} {β₁ : Fin k₁.val ↪o Fin m}
    {α₂ : Fin k₂.val ↪o Fin (n - m)} {β₂ : Fin k₂.val ↪o Fin m}
    (hα : Set.range α₁ = Set.range α₂) (hβ : Set.range β₁ = Set.range β₂) :
    (⟨k₁, α₁, β₁⟩ :
      Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m)) =
      ⟨k₂, α₂, β₂⟩ := by
  have hk' : k₁ = k₂ := Subtype.ext hk
  cases hk'
  congr 1
  ext1
  · exact (OrderEmbedding.range_inj_of_wellFoundedLT).mp hα
  · exact (OrderEmbedding.range_inj_of_wellFoundedLT).mp hβ

private lemma mem_range_penaRevOrderEmb_iff {r m : ℕ} (uEmb : Fin r ↪o Fin m) (x : Fin m) :
    x ∈ Set.range (penaRevOrderEmb uEmb) ↔ x.rev ∈ Set.range uEmb := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v.rev, ?_⟩
    rw [← hv, penaRevOrderEmb_apply, Fin.rev_rev]
  · rintro ⟨w, hw⟩
    refine ⟨w.rev, ?_⟩
    rw [penaRevOrderEmb_apply, Fin.rev_rev, hw, Fin.rev_rev]

/-- Peña's explicit minor-index equivalence: for `1 ≤ m < n`, order embeddings
`γ : Fin m ↪o Fin n` other than `Fin.castLEOrderEmb hmn.le` correspond canonically to triples
`(r, α, β)` with `1 ≤ r ≤ min m (n - m)`, `α : Fin r ↪o Fin (n - m)` enumerating
`{z | m + z ∈ im γ}`, and `β : Fin r ↪o Fin m` given by `β v = (u_{r-1-v}).rev` where
`u₀ < ... < u_{r-1}` are the elements of `{0, ..., m - 1} \ im γ`. -/
def penaMinorIndexEquiv {m n : ℕ} (_hm : 1 ≤ m) (hmn : m < n) :
    {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le} ≃
      Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m) where
  toFun γ :=
    ⟨⟨(penaTrailingFinset hmn.le γ.val).card, penaTrailingFinset_card_mem_Icc hmn.le γ.property⟩,
      (penaTrailingFinset hmn.le γ.val).orderEmbOfFin rfl,
      penaRevOrderEmb (penaOmittedOrderEmb hmn.le γ.val)⟩
  invFun p :=
    have hr1 : 1 ≤ p.1.val := (Finset.mem_Icc.mp p.1.property).1
    have hrm : p.1.val ≤ m := le_trans (Finset.mem_Icc.mp p.1.property).2 (min_le_left _ _)
    ⟨(penaReconstructFinset hmn.le p.2.1 p.2.2).orderEmbOfFin
        (penaReconstructFinset_card hmn.le hrm p.2.1 p.2.2),
      penaReconstruct_ne_castLE hmn.le hr1 hrm p.2.1 p.2.2⟩
  left_inv γ := by
    ext : 1
    apply (OrderEmbedding.range_inj_of_wellFoundedLT).mp
    rw [Finset.range_orderEmbOfFin]
    have hα : Finset.univ.map ((penaTrailingFinset hmn.le γ.val).orderEmbOfFin rfl).toEmbedding =
        penaTrailingFinset hmn.le γ.val :=
      Finset.map_orderEmbOfFin_univ _ rfl
    have hβ : Finset.univ.map
        (penaRevOrderEmb (penaRevOrderEmb (penaOmittedOrderEmb hmn.le γ.val))).toEmbedding =
        penaOmittedFinset hmn.le γ.val := by
      rw [penaRevOrderEmb_involutive]
      exact Finset.map_orderEmbOfFin_univ _ (penaOmittedFinset_card_eq hmn.le γ.val)
    have hset : penaReconstructFinset hmn.le
        ((penaTrailingFinset hmn.le γ.val).orderEmbOfFin rfl)
        (penaRevOrderEmb (penaOmittedOrderEmb hmn.le γ.val)) =
        Finset.univ.map γ.val.toEmbedding := by
      rw [penaReconstructFinset, hα, hβ, pena_split_finset_eq_map hmn.le γ.val]
    rw [hset, Finset.coe_map, Finset.coe_univ, Set.image_univ, RelEmbedding.coe_toEmbedding]
  right_inv p := by
    rcases p with ⟨⟨r, hr⟩, α, β⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrm : r ≤ m := le_trans (Finset.mem_Icc.mp hr).2 (min_le_left _ _)
    let γ := (penaReconstructFinset hmn.le α β).orderEmbOfFin
      (penaReconstructFinset_card hmn.le hrm α β)
    have hγ_map : Finset.univ.map γ.toEmbedding = penaReconstructFinset hmn.le α β :=
      Finset.map_orderEmbOfFin_univ _ _
    have hTrail : penaTrailingFinset hmn.le γ = Finset.univ.map α.toEmbedding := by
      ext z
      rw [mem_penaTrailingFinset]
      change penaTrailingEmb hmn.le z ∈ Set.range γ ↔ _
      rw [← Set.image_univ, ← RelEmbedding.coe_toEmbedding, ← Finset.coe_univ, ← Finset.coe_map,
        Finset.mem_coe, hγ_map, penaReconstructFinset, Finset.mem_union]
      constructor
      · rintro (hL | hR)
        · exfalso
          exact Finset.disjoint_left.mp (pena_split_disjoint hmn.le _ _) hL
            (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_map.mp hR with ⟨z', hz', hz⟩
          rwa [← (penaTrailingEmb hmn.le).injective hz]
      · intro hz
        right
        exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
    have hOmit : penaOmittedFinset hmn.le γ = Finset.univ.map (penaRevOrderEmb β).toEmbedding := by
      ext x
      rw [mem_penaOmittedFinset]
      change penaLeadingEmb hmn.le x ∉ Set.range γ ↔ _
      rw [← Set.image_univ, ← RelEmbedding.coe_toEmbedding, ← Finset.coe_univ, ← Finset.coe_map,
        Finset.mem_coe, hγ_map, penaReconstructFinset, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hL, _⟩
        rw [Finset.mem_map] at hL
        by_contra hx
        exact hL ⟨x, Finset.mem_compl.mpr hx, rfl⟩
      · intro hx
        refine ⟨?_, ?_⟩
        · rintro hL
          rcases Finset.mem_map.mp hL with ⟨x', hx', hxx'⟩
          rw [(penaLeadingEmb hmn.le).injective hxx'] at hx'
          exact (Finset.mem_compl.mp hx') hx
        · intro hR
          exact Finset.disjoint_left.mp (pena_split_disjoint hmn.le _ _)
            (Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩) hR
    have hr_eq : (penaTrailingFinset hmn.le γ).card = r := by
      rw [hTrail, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    refine sigma_eq_of_range_eq hr_eq ?_ ?_
    · rw [Finset.range_orderEmbOfFin, hTrail, Finset.coe_map, Finset.coe_univ, Set.image_univ]
      rfl
    · ext x
      rw [mem_range_penaRevOrderEmb_iff]
      change x.rev ∈ Set.range ((penaOmittedFinset hmn.le γ).orderEmbOfFin _) ↔ _
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe, hOmit, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding, penaRevOrderEmb_apply]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w.rev, Fin.rev_inj.mp hw⟩
      · rintro ⟨w, rfl⟩
        exact ⟨w.rev, by simp⟩

/-- Range characterization of the first component `α` of `penaMinorIndexEquiv`. -/
theorem mem_range_penaMinorIndexEquiv_fst {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (γ : {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le}) (z : Fin (n - m)) :
    z ∈ Set.range (penaMinorIndexEquiv hm hmn γ).2.1 ↔
      (⟨m + z.val, by omega⟩ : Fin n) ∈ Set.range γ.val := by
  change z ∈ Set.range ((penaTrailingFinset hmn.le γ.val).orderEmbOfFin rfl) ↔ _
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_penaTrailingFinset]

/-- Range characterization of the second component `β` of `penaMinorIndexEquiv`. -/
theorem mem_range_penaMinorIndexEquiv_snd {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (γ : {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le}) (x : Fin m) :
    x ∈ Set.range (penaMinorIndexEquiv hm hmn γ).2.2 ↔
      Fin.castLE hmn.le x.rev ∉ Set.range γ.val := by
  change x ∈ Set.range (penaRevOrderEmb (penaOmittedOrderEmb hmn.le γ.val)) ↔ _
  rw [mem_range_penaRevOrderEmb_iff]
  change x.rev ∈ Set.range ((penaOmittedFinset hmn.le γ.val).orderEmbOfFin _) ↔ _
  rw [Finset.range_orderEmbOfFin, Finset.mem_coe, mem_penaOmittedFinset]

/-- Leading-row range characterization of `(penaMinorIndexEquiv hm hmn).symm`. -/
theorem mem_range_penaMinorIndexEquiv_symm_castLE {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (p : Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m))
    (x : Fin m) :
    Fin.castLE hmn.le x ∈ Set.range ((penaMinorIndexEquiv hm hmn).symm p).val ↔
      x.rev ∉ Set.range p.2.2 := by
  have h := mem_range_penaMinorIndexEquiv_snd hm hmn ((penaMinorIndexEquiv hm hmn).symm p) x.rev
  rw [Equiv.apply_symm_apply, Fin.rev_rev] at h
  simpa using h.not.symm

/-- Trailing-row range characterization of `(penaMinorIndexEquiv hm hmn).symm`. -/
theorem mem_range_penaMinorIndexEquiv_symm_add {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (p : Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m))
    (z : Fin (n - m)) :
    (⟨m + z.val, by omega⟩ : Fin n) ∈ Set.range ((penaMinorIndexEquiv hm hmn).symm p).val ↔
      z ∈ Set.range p.2.1 := by
  have h := mem_range_penaMinorIndexEquiv_fst hm hmn ((penaMinorIndexEquiv hm hmn).symm p) z
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end MinorIndexEquiv

/-! ### 3. Determinant identity -/

section DeterminantIdentity

private lemma strictMono_le_val {a b : ℕ} (f : Fin a → Fin b) (hf : StrictMono f) (i : Fin a) :
    i.val ≤ (f i).val := by
  suffices h : ∀ k (hk : k < a), k ≤ (f ⟨k, hk⟩).val from h i.val i.isLt
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have hk' : k < a := Nat.lt_of_succ_lt hk
    have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hf (Nat.lt_succ_self k)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private lemma neg_one_pow_add_two_mul {R : Type*} [CommRing R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul]
  norm_num

private lemma det_submatrix_id_rev {R : Type*} [CommRing R] :
    ∀ {r : ℕ} (N : Matrix (Fin r) (Fin r) R),
      (N.submatrix id Fin.rev).det = (-1 : R) ^ (r * (r - 1) / 2) * N.det
  | 0, N => by simp
  | r + 1, N => by
    rw [Matrix.det_succ_row_zero]
    have hstep : ∀ j : Fin (r + 1),
        (-1 : R) ^ j.val * (N.submatrix id Fin.rev) 0 j *
            ((N.submatrix id Fin.rev).submatrix Fin.succ j.succAbove).det =
          (-1 : R) ^ (j.val + r * (r - 1) / 2) * N 0 j.rev *
            (N.submatrix Fin.succ j.rev.succAbove).det := by
      intro j
      have hsub : (N.submatrix id Fin.rev).submatrix Fin.succ j.succAbove =
          (N.submatrix Fin.succ j.rev.succAbove).submatrix id Fin.rev := by
        ext a b
        simp [Fin.succAbove_rev_right]
      rw [hsub, det_submatrix_id_rev (N.submatrix Fin.succ j.rev.succAbove)]
      simp only [Matrix.submatrix_apply, id_eq, pow_add]
      ring
    simp_rw [hstep]
    rw [← Equiv.sum_comp Fin.revPerm]
    have hreidx : ∀ k : Fin (r + 1),
        (-1 : R) ^ ((Fin.revPerm k).val + r * (r - 1) / 2) * N 0 (Fin.revPerm k).rev *
            (N.submatrix Fin.succ (Fin.revPerm k).rev.succAbove).det =
          (-1 : R) ^ ((r + 1) * r / 2) *
            ((-1 : R) ^ k.val * N 0 k * (N.submatrix Fin.succ k.succAbove).det) := by
      intro k
      simp only [Fin.revPerm_apply, Fin.rev_rev]
      have hpow : (-1 : R) ^ (k.rev.val + r * (r - 1) / 2) =
          (-1 : R) ^ ((r + 1) * r / 2 + k.val) := by
        have hsum : (r + 1) * r / 2 = r + r * (r - 1) / 2 := by
          rcases r with _ | r'
          · simp
          · have h1 : 2 * ((r' + 1) * r' / 2) = (r' + 1) * r' :=
              Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (r' + 1)))
            have h2 : 2 * ((r' + 2) * (r' + 1) / 2) = (r' + 2) * (r' + 1) :=
              Nat.mul_div_cancel'
                (even_iff_two_dvd.mp
                  (Nat.mul_comm (r' + 1) (r' + 2) ▸ Nat.even_mul_succ_self (r' + 1)))
            have hmul : 2 * ((r' + 2) * (r' + 1) / 2) =
                2 * (r' + 1 + (r' + 1) * r' / 2) := by
              rw [h2, mul_add 2 (r' + 1), h1]
              ring
            exact Nat.eq_of_mul_eq_mul_left zero_lt_two hmul
        have hrev : k.rev.val = r - k.val := by simp [Fin.val_rev]
        have hk : k.val ≤ r := Nat.le_of_lt_succ k.isLt
        have heq : k.rev.val + r * (r - 1) / 2 + 2 * k.val = (r + 1) * r / 2 + k.val := by omega
        rw [← neg_one_pow_add_two_mul (k.rev.val + r * (r - 1) / 2) k.val, heq]
      rw [hpow, pow_add]
      ring
    simp_rw [hreidx, ← Finset.mul_sum, ← Matrix.det_succ_row_zero]
    simp only [Nat.add_sub_cancel]

private lemma det_topUnitRows_mul {R : Type*} [CommRing R] :
    ∀ {k r : ℕ} (sEmb : Fin k ↪o Fin (k + r)) (uEmb : Fin r ↪o Fin (k + r)),
      Set.range uEmb = (Set.range sEmb)ᶜ →
      ∀ (N : Matrix (Fin (k + r)) (Fin (k + r)) R) (B : Matrix (Fin r) (Fin (k + r)) R),
        (∀ t : Fin k, ∀ j : Fin (k + r),
          N (Fin.castAdd r t) j = if j = sEmb t then 1 else 0) →
        (∀ a : Fin r, ∀ j : Fin (k + r), N (Fin.natAdd k a) j = B a j) →
        N.det = (-1 : R) ^ (∑ t : Fin k, ((sEmb t).val - t.val)) * (B.submatrix id uEmb).det
  | 0, r, sEmb, uEmb, hu, N, B, _, hBot => by
    let e0 : Fin r ≃ Fin (0 + r) := finCongr (Nat.zero_add r).symm
    have hsm_e0 : StrictMono (e0 : Fin r → Fin (0 + r)) := fun a b h ↦ h
    have hrng_e0 : Set.range (e0 : Fin r → Fin (0 + r)) = Set.univ := by
      ext y
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨e0.symm y, e0.apply_symm_apply y⟩
    have hrng_u : Set.range (uEmb : Fin r → Fin (0 + r)) = Set.univ := by
      rw [hu]
      ext y
      simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_univ, iff_true]
      rintro ⟨t, _⟩
      exact Fin.elim0 t
    have hue : (uEmb : Fin r → Fin (0 + r)) = e0 :=
      StrictMono.eq_of_range_eq uEmb.strictMono hsm_e0 (hrng_u.trans hrng_e0.symm)
    have hmat : B.submatrix id uEmb = N.submatrix e0 e0 := by
      ext a b
      rw [Matrix.submatrix_apply, id_eq, Matrix.submatrix_apply, hue]
      have ha : Fin.natAdd 0 a = e0 a := Fin.ext (by simp [e0])
      rw [← ha, hBot]
    rw [hmat, Matrix.det_submatrix_equiv_self e0 N]
    simp
  | k + 1, r, sEmb, uEmb, hu, N, B, hTop, hBot => by
    let e : Fin ((k + r) + 1) ≃ Fin ((k + 1) + r) := finCongr (Nat.succ_add k r).symm
    let N' : Matrix (Fin ((k + r) + 1)) (Fin ((k + r) + 1)) R := N.submatrix e e
    have hN' : N.det = N'.det := (Matrix.det_submatrix_equiv_self e N).symm
    rw [hN', Matrix.det_succ_row_zero]
    let p₀ : Fin ((k + r) + 1) := e.symm (sEmb 0)
    have he0 : e 0 = Fin.castAdd r (0 : Fin (k + 1)) := Fin.ext (by simp [e])
    have hrow0 : ∀ c : Fin ((k + r) + 1), N' 0 c = if c = p₀ then 1 else 0 := by
      intro c
      change N (e 0) (e c) = _
      rw [he0, hTop 0 (e c)]
      simp only [p₀, ← e.eq_symm_apply]
    have hsum : ∑ c : Fin ((k + r) + 1),
        (-1 : R) ^ c.val * N' 0 c * (N'.submatrix Fin.succ c.succAbove).det =
        (-1 : R) ^ p₀.val * (N'.submatrix Fin.succ p₀.succAbove).det := by
      rw [Finset.sum_eq_single p₀]
      · simp [hrow0 p₀]
      · intro c _ hc
        simp [hrow0 c, hc]
      · intro hp
        exact (hp (Finset.mem_univ p₀)).elim
    rw [hsum]
    have hlt_s : ∀ t : Fin k, p₀ < e.symm (sEmb t.succ) := by
      intro t
      change (e.symm (sEmb 0)).val < (e.symm (sEmb t.succ)).val
      simp [e]
    have hne0_s : ∀ t : Fin k, e.symm (sEmb t.succ) ≠ 0 := fun t ↦
      Fin.ne_zero_of_lt (lt_of_le_of_lt (Fin.zero_le p₀) (hlt_s t))
    let sEmbFun : Fin k → Fin (k + r) := fun t ↦ (e.symm (sEmb t.succ)).pred (hne0_s t)
    have hsEmbFun : StrictMono sEmbFun := by
      intro t₁ t₂ ht
      change (sEmbFun t₁).val < (sEmbFun t₂).val
      have h1 : (e.symm (sEmb t₁.succ)).val < (e.symm (sEmb t₂.succ)).val := by
        simp only [e, finCongr_symm_apply, Fin.val_cast]
        exact sEmb.strictMono (show t₁.succ < t₂.succ from Nat.succ_lt_succ ht)
      have hpos : 0 < (e.symm (sEmb t₁.succ)).val :=
        lt_of_le_of_lt (Nat.zero_le _) (hlt_s t₁)
      have hv1 : (sEmbFun t₁).val = (e.symm (sEmb t₁.succ)).val - 1 := by simp [sEmbFun]
      have hv2 : (sEmbFun t₂).val = (e.symm (sEmb t₂.succ)).val - 1 := by simp [sEmbFun]
      omega
    let sEmb' : Fin k ↪o Fin (k + r) := OrderEmbedding.ofStrictMono sEmbFun hsEmbFun
    have hsEmb'_succAbove : ∀ t : Fin k, p₀.succAbove (sEmb' t) = e.symm (sEmb t.succ) := by
      intro t
      exact Fin.succAbove_pred_of_lt p₀ (e.symm (sEmb t.succ)) (hlt_s t)
    have huCard : (Finset.univ.map sEmb'.toEmbedding)ᶜ.card = r := by
      rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    let uEmb' : Fin r ↪o Fin (k + r) :=
      (Finset.univ.map sEmb'.toEmbedding)ᶜ.orderEmbOfFin huCard
    have hu' : Set.range uEmb' = (Set.range sEmb')ᶜ := by
      rw [Finset.range_orderEmbOfFin, Finset.coe_compl, Finset.coe_map, Finset.coe_univ,
        Set.image_univ, RelEmbedding.coe_toEmbedding]
    let N₁ := N'.submatrix Fin.succ p₀.succAbove
    let B₁ : Matrix (Fin r) (Fin (k + r)) R := B.submatrix id (e ∘ p₀.succAbove)
    have hTop₁ : ∀ t : Fin k, ∀ j : Fin (k + r),
        N₁ (Fin.castAdd r t) j = if j = sEmb' t then 1 else 0 := by
      intro t j
      have hsucc : e (Fin.castAdd r t).succ = Fin.castAdd r t.succ := Fin.ext (by simp [e])
      change N (e (Fin.castAdd r t).succ) (e (p₀.succAbove j)) = _
      rw [hsucc, hTop t.succ (e (p₀.succAbove j))]
      have hinj : e (p₀.succAbove j) = sEmb t.succ ↔ j = sEmb' t := by
        rw [← e.eq_symm_apply, ← hsEmb'_succAbove t, Fin.succAbove_right_injective.eq_iff]
      simp [hinj]
    have hBot₁ : ∀ a : Fin r, ∀ j : Fin (k + r), N₁ (Fin.natAdd k a) j = B₁ a j := by
      intro a j
      have hsucc : e (Fin.natAdd k a).succ = Fin.natAdd (k + 1) a := Fin.ext (by simp [e]; omega)
      change N (e (Fin.natAdd k a).succ) (e (p₀.succAbove j)) = B a (e (p₀.succAbove j))
      rw [hsucc, hBot]
    have hIH := det_topUnitRows_mul sEmb' uEmb' hu' N₁ B₁ hTop₁ hBot₁
    have hB_eq : B₁.submatrix id uEmb' = B.submatrix id uEmb := by
      have hsm1 : StrictMono (p₀.succAbove ∘ uEmb') :=
        (Fin.strictMono_succAbove p₀).comp uEmb'.strictMono
      have hsm2 : StrictMono (fun w : Fin r ↦ e.symm (uEmb w)) := fun a b hab ↦ by
        change (e.symm (uEmb a)).val < (e.symm (uEmb b)).val
        simp only [e, finCongr_symm_apply, Fin.val_cast]
        exact uEmb.strictMono hab
      have hrng : Set.range (p₀.succAbove ∘ uEmb') =
          Set.range (fun w : Fin r ↦ e.symm (uEmb w)) := by
        ext y
        by_cases hy : y = p₀
        · subst hy
          simp only [Set.mem_range, Function.comp_apply, Fin.succAbove_ne, exists_false,
            false_iff, not_exists]
          intro w hw
          have hw' : uEmb w = sEmb 0 := by simpa [p₀] using congrArg e hw
          have hmem : sEmb 0 ∈ Set.range uEmb := ⟨w, hw'⟩
          rw [hu] at hmem
          exact hmem ⟨0, rfl⟩
        · obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hy
          simp only [Set.mem_range, Function.comp_apply, Fin.succAbove_right_inj]
          change y' ∈ Set.range uEmb' ↔ ∃ w, e.symm (uEmb w) = p₀.succAbove y'
          have hmem : y' ∈ Set.range uEmb' ↔ y' ∉ Set.range sEmb' := by rw [hu']; rfl
          rw [hmem]
          constructor
          · intro hnot
            have he_not : e (p₀.succAbove y') ∉ Set.range sEmb := by
              rintro ⟨i, hi⟩
              refine Fin.cases (fun h0 ↦ ?_) (fun t ht ↦ ?_) i hi
              · exact hy (by simpa [p₀] using congrArg e.symm h0.symm)
              · apply hnot ⟨t, ?_⟩
                apply Fin.succAbove_right_injective (p := p₀)
                rw [hsEmb'_succAbove t, ht, e.symm_apply_apply]
            have he_mem : e (p₀.succAbove y') ∈ Set.range uEmb := by rw [hu]; exact he_not
            rcases he_mem with ⟨w, hw⟩
            exact ⟨w, by rw [hw, e.symm_apply_apply]⟩
          · rintro ⟨w, hw⟩ ⟨t, ht⟩
            have h1 := congrArg (fun z ↦ e (p₀.succAbove z)) ht
            rw [hsEmb'_succAbove t, e.apply_symm_apply, ← hw, e.apply_symm_apply] at h1
            have hmem : sEmb t.succ ∈ Set.range uEmb := ⟨w, h1.symm⟩
            rw [hu] at hmem
            exact hmem ⟨t.succ, rfl⟩
      have hcomp := StrictMono.eq_of_range_eq hsm1 hsm2 hrng
      ext a b
      have hb := congrFun hcomp b
      change B a (e (p₀.succAbove (uEmb' b))) = B a (uEmb b)
      rw [Function.comp_apply] at hb
      rw [hb, e.apply_symm_apply]
    rw [hB_eq] at hIH
    rw [hIH, ← mul_assoc, ← pow_add]
    congr 2
    rw [Fin.sum_univ_succ]
    have hp0_val : p₀.val = (sEmb 0).val - (0 : Fin (k + 1)).val := by simp [p₀, e]
    have hsucc_val : ∀ t : Fin k, (sEmb' t).val - t.val = (sEmb t.succ).val - (t.succ).val := by
      intro t
      have hge := strictMono_le_val sEmb sEmb.strictMono t.succ
      have hs' : (sEmb' t).val = (sEmb t.succ).val - 1 := by simp [sEmb', sEmbFun, e]
      rw [hs', Fin.val_succ]
      omega
    rw [hp0_val]
    simp_rw [hsucc_val]

private lemma sum_fin_val_mul_two : ∀ k : ℕ, 2 * ∑ i : Fin k, i.val = k * (k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, sum_fin_val_mul_two k]
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private lemma pena_sign_exponent_identity {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (S : Finset (Fin m)) (sEmb : Fin (m - r) ↪o Fin m) (uEmb : Fin r ↪o Fin m)
    (hs_map : Finset.univ.map sEmb.toEmbedding = S)
    (hu_map : Finset.univ.map uEmb.toEmbedding = Sᶜ) :
    ∑ t : Fin (m - r), ((sEmb t).val - t.val) + r * (r - 1) / 2 =
      ∑ w : Fin r, (m - 1 - (uEmb w).val) := by
  let a := m - r
  have hS_sum : ∑ t : Fin a, ((sEmb t).val - t.val) + ∑ t : Fin a, t.val = ∑ x ∈ S, x.val := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ t : Fin a, (sEmb t).val - t.val + t.val = (sEmb t).val := fun t ↦
      Nat.sub_add_cancel (strictMono_le_val sEmb sEmb.strictMono t)
    simp_rw [hterm]
    rw [← hs_map, Finset.sum_map]
    rfl
  have hU_sum : ∑ w : Fin r, (m - 1 - (uEmb w).val) + ∑ w : Fin r, (uEmb w).val = r * (m - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ w : Fin r, m - 1 - (uEmb w).val + (uEmb w).val = m - 1 := fun w ↦
      Nat.sub_add_cancel (Nat.le_sub_one_of_lt (uEmb w).isLt)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcompl : ∑ x ∈ S, x.val + ∑ w : Fin r, (uEmb w).val = ∑ x : Fin m, x.val := by
    have hu_sum : ∑ w : Fin r, (uEmb w).val = ∑ x ∈ Sᶜ, x.val := by
      rw [← hu_map, Finset.sum_map]
      rfl
    rw [hu_sum, Finset.sum_add_sum_compl]
  have hhalf_r : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self r))
  have h2_a := sum_fin_val_mul_two a
  have h2_m := sum_fin_val_mul_two m
  have hlin : 2 * (∑ t : Fin a, ((sEmb t).val - t.val) + r * (r - 1) / 2) +
      2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val =
      2 * ∑ w : Fin r, (m - 1 - (uEmb w).val) +
      2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val := by
    have hLHS : 2 * (∑ t : Fin a, ((sEmb t).val - t.val) + r * (r - 1) / 2) +
        2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val =
        m * (m - 1) + r * (r - 1) := by
      calc 2 * (∑ t : Fin a, ((sEmb t).val - t.val) + r * (r - 1) / 2) +
            2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val
          = 2 * (∑ t : Fin a, ((sEmb t).val - t.val) + ∑ t : Fin a, t.val) +
            2 * (r * (r - 1) / 2) + 2 * ∑ w : Fin r, (uEmb w).val := by ring
        _ = 2 * ∑ x ∈ S, x.val + r * (r - 1) + 2 * ∑ w : Fin r, (uEmb w).val := by
            rw [hS_sum, hhalf_r]
        _ = 2 * (∑ x ∈ S, x.val + ∑ w : Fin r, (uEmb w).val) + r * (r - 1) := by ring
        _ = 2 * ∑ x : Fin m, x.val + r * (r - 1) := by rw [hcompl]
        _ = m * (m - 1) + r * (r - 1) := by rw [h2_m]
    have hRHS : 2 * ∑ w : Fin r, (m - 1 - (uEmb w).val) +
        2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val =
        2 * r * (m - 1) + a * (a - 1) := by
      calc 2 * ∑ w : Fin r, (m - 1 - (uEmb w).val) +
            2 * ∑ t : Fin a, t.val + 2 * ∑ w : Fin r, (uEmb w).val
          = 2 * (∑ w : Fin r, (m - 1 - (uEmb w).val) + ∑ w : Fin r, (uEmb w).val) +
            2 * ∑ t : Fin a, t.val := by ring
        _ = 2 * (r * (m - 1)) + a * (a - 1) := by rw [hU_sum, h2_a]
        _ = 2 * r * (m - 1) + a * (a - 1) := by ring
    rw [hLHS, hRHS]
    rcases r with _ | r'
    · omega
    · rcases ha_eq : a with _ | a'
      · have hm_eq : m = r' + 1 := by dsimp [a] at ha_eq; omega
        subst hm_eq
        simp only [Nat.add_sub_cancel, zero_mul, add_zero]
        ring
      · have hm_eq : m = a' + 1 + (r' + 1) := by dsimp [a] at ha_eq; omega
        rw [hm_eq]
        have hsub1 : a' + 1 + (r' + 1) - 1 = a' + 1 + r' := by omega
        have hsub2 : r' + 1 - 1 = r' := by omega
        have hsub3 : a' + 1 - 1 = a' := by omega
        rw [hsub1, hsub2, hsub3]
        ring
  have hcancel : 2 * (∑ t : Fin a, ((sEmb t).val - t.val) + r * (r - 1) / 2) =
      2 * ∑ w : Fin r, (m - 1 - (uEmb w).val) :=
    Nat.add_right_cancel (Nat.add_right_cancel hlin)
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two hcancel

/-- Peña's determinant identity: over any commutative ring `R`, for `1 ≤ m < n`,
`X : Matrix (Fin n) (Fin m) R` with `hX₀ : IsUnit (leadingSquareBlock hmn.le X)`, and
`γ ≠ Fin.castLEOrderEmb hmn.le`, writing `(⟨r, _⟩, α, β) := penaMinorIndexEquiv hm hmn γ`,
we have `(X.submatrix γ.1 id).det = (leadingSquareBlock hmn.le X).det *
((penaBlockMatrix hmn.le X).submatrix α β).det`. -/
theorem det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix {m n : ℕ} {R : Type*}
    [CommRing R] (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) R)
    (hX₀ : IsUnit (leadingSquareBlock hmn.le X))
    (γ : {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le}) :
    (X.submatrix γ.val id).det =
      (leadingSquareBlock hmn.le X).det *
        ((penaBlockMatrix hmn.le X).submatrix
          (penaMinorIndexEquiv hm hmn γ).2.1
          (penaMinorIndexEquiv hm hmn γ).2.2).det := by
  let X₀ := leadingSquareBlock hmn.le X
  let B := trailingRowsBlock hmn.le X * X₀⁻¹
  let M := X * X₀⁻¹
  have hdetX₀ : IsUnit X₀.det := (Matrix.isUnit_iff_isUnit_det X₀).mp hX₀
  have hX_fac : X.submatrix γ.val id = (M.submatrix γ.val id) * X₀ := by
    rw [← submatrix_mul_id M X₀ γ.val]
    simp only [M, Matrix.mul_assoc, Matrix.nonsing_inv_mul X₀ hdetX₀, Matrix.mul_one]
  rw [hX_fac, Matrix.det_mul, mul_comm _ X₀.det]
  congr 1
  -- Decompose indices into leading `k = m - r` and trailing `r`
  let r := (penaTrailingFinset hmn.le γ.val).card
  let k := m - r
  let α : Fin r ↪o Fin (n - m) := (penaMinorIndexEquiv hm hmn γ).2.1
  let β : Fin r ↪o Fin m := (penaMinorIndexEquiv hm hmn γ).2.2
  let uEmb : Fin r ↪o Fin m := penaOmittedOrderEmb hmn.le γ.val
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (penaMinorIndexEquiv hm hmn γ).1.property).1
  have hrm : r ≤ m :=
    le_trans (Finset.mem_Icc.mp (penaMinorIndexEquiv hm hmn γ).1.property).2 (min_le_left _ _)
  have hkr : k + r = m := Nat.sub_add_cancel hrm
  let S : Finset (Fin m) := (penaOmittedFinset hmn.le γ.val)ᶜ
  have hS_card : S.card = k := by
    rw [Finset.card_compl, Fintype.card_fin, penaOmittedFinset_card_eq hmn.le γ.val]
  let sEmb : Fin k ↪o Fin m := S.orderEmbOfFin hS_card
  let eIso : Fin (k + r) ≃o Fin m := Fin.castOrderIso hkr
  let e : Fin (k + r) ≃ Fin m := eIso.toEquiv
  let sEmb_kr : Fin k ↪o Fin (k + r) := sEmb.trans eIso.symm.toOrderEmbedding
  let uEmb_kr : Fin r ↪o Fin (k + r) := uEmb.trans eIso.symm.toOrderEmbedding
  have hu_kr : Set.range uEmb_kr = (Set.range sEmb_kr)ᶜ := by
    ext x
    simp only [uEmb_kr, sEmb_kr, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
      Set.mem_compl_iff, Set.mem_range, Function.comp_apply]
    have hcomp : ∀ {ι : Type} (f : ι → Fin m),
        (∃ a, eIso.symm (f a) = x) ↔ eIso x ∈ Set.range f := by
      intro ι f
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, by rw [← ha, eIso.apply_symm_apply]⟩
      · rintro ⟨a, ha⟩
        exact ⟨a, by rw [ha, eIso.symm_apply_apply]⟩
    rw [hcomp (uEmb : Fin r → Fin m), hcomp (sEmb : Fin k → Fin m)]
    simp only [uEmb, penaOmittedOrderEmb, sEmb, Finset.range_orderEmbOfFin, Finset.mem_coe, S,
      Finset.mem_compl, not_not]
  -- Identify `γ.1 ∘ e` with `Fin.append (castLE ∘ sEmb) (trail ∘ α)`
  have hγ_split : (γ.val ∘ e : Fin (k + r) → Fin n) =
      Fin.append (fun t ↦ Fin.castLE hmn.le (sEmb t)) (fun a ↦ ⟨m + (α a).val, by omega⟩) := by
    have hsm1 : StrictMono (γ.val ∘ e) := γ.val.strictMono.comp eIso.strictMono
    have hsm2 : StrictMono
        (Fin.append (fun t ↦ Fin.castLE hmn.le (sEmb t)) (fun a ↦ ⟨m + (α a).val, by omega⟩)) := by
      intro i j hij
      revert hij
      refine Fin.addCases (fun ti ↦ ?_) (fun ai ↦ ?_) i <;>
        refine Fin.addCases (fun tj ↦ ?_) (fun aj ↦ ?_) j
      · intro hij
        simp only [Fin.append_left]
        have ht : ti < tj := Fin.lt_def.mpr (by
          change (Fin.castAdd r ti).val < (Fin.castAdd r tj).val at hij
          simpa only [Fin.val_castAdd] using hij)
        change (sEmb ti).val < (sEmb tj).val
        exact sEmb.strictMono ht
      · intro _
        simp only [Fin.append_left, Fin.append_right]
        change (sEmb ti).val < m + (α aj).val
        have := (sEmb ti).isLt
        omega
      · intro hij
        exfalso
        have : (Fin.natAdd k ai).val < (Fin.castAdd r tj).val := hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      · intro hij
        simp only [Fin.append_right]
        have ha : ai < aj := by
          change ai.val < aj.val
          change (Fin.natAdd k ai).val < (Fin.natAdd k aj).val at hij
          simp only [Fin.val_natAdd] at hij
          omega
        change m + (α ai).val < m + (α aj).val
        exact Nat.add_lt_add_left (α.strictMono ha) m
    have hrng1 : Set.range (γ.val ∘ e) = Set.range γ.val := by
      ext y
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
    have hrng2 : Set.range (Fin.append (fun t ↦ Fin.castLE hmn.le (sEmb t))
        (fun a ↦ ⟨m + (α a).val, by omega⟩)) = Set.range γ.val := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.addCases (fun t ↦ ?_) (fun a ↦ ?_) i
        · simp only [Fin.append_left]
          have ht : sEmb t ∈ S := Finset.orderEmbOfFin_mem S hS_card t
          simp only [S, Finset.mem_compl, mem_penaOmittedFinset, not_not] at ht
          exact ht
        · simp only [Fin.append_right]
          have ha : α a ∈ penaTrailingFinset hmn.le γ.val :=
            Finset.orderEmbOfFin_mem (penaTrailingFinset hmn.le γ.val) rfl a
          rwa [mem_penaTrailingFinset] at ha
      · intro hy
        rcases hy with ⟨i, rfl⟩
        by_cases hlt : (γ.val i).val < m
        · have hxS : (⟨(γ.val i).val, hlt⟩ : Fin m) ∈ S := by
            simp only [S, Finset.mem_compl, mem_penaOmittedFinset, not_not]
            exact ⟨i, Fin.ext rfl⟩
          have hmem : (⟨(γ.val i).val, hlt⟩ : Fin m) ∈ Set.range sEmb := by
            rw [Finset.range_orderEmbOfFin]; exact hxS
          rcases hmem with ⟨t, ht⟩
          refine ⟨Fin.castAdd r t, ?_⟩
          simp only [Fin.append_left, ht]
          exact Fin.ext rfl
        · have hz : (⟨(γ.val i).val - m, by omega⟩ : Fin (n -
            m)) ∈ penaTrailingFinset hmn.le γ.val := by
            rw [mem_penaTrailingFinset]
            exact ⟨i, Fin.ext (by dsimp; omega)⟩
          have hmem : (⟨(γ.val i).val - m, by omega⟩ : Fin (n - m)) ∈ Set.range α := by
            change _ ∈ Set.range ((penaTrailingFinset hmn.le γ.val).orderEmbOfFin rfl)
            rw [Finset.range_orderEmbOfFin]; exact hz
          rcases hmem with ⟨a, ha⟩
          refine ⟨Fin.natAdd k a, ?_⟩
          simp only [Fin.append_right, ha]
          exact Fin.ext (by dsimp; omega)
    exact StrictMono.eq_of_range_eq hsm1 hsm2 (hrng1.trans hrng2.symm)
  have hγ_castAdd : ∀ t : Fin k, γ.val (e (Fin.castAdd r t)) = Fin.castLE hmn.le (sEmb t) := fun t ↦
    by simpa only [Function.comp_apply, Fin.append_left] using congrFun hγ_split (Fin.castAdd r t)
  have hγ_natAdd : ∀ a : Fin r, γ.val (e (Fin.natAdd k a)) = ⟨m + (α a).val, by omega⟩ := fun a ↦
    by simpa only [Function.comp_apply, Fin.append_right] using congrFun hγ_split (Fin.natAdd k a)
  let N := (M.submatrix γ.val id).submatrix e e
  let Bmat : Matrix (Fin r) (Fin (k + r)) R := B.submatrix α e
  have hN_det : (M.submatrix γ.val id).det = N.det := (Matrix.det_submatrix_equiv_self e _).symm
  have hTop : ∀ t : Fin k, ∀ j : Fin (k + r),
      N (Fin.castAdd r t) j = if j = sEmb_kr t then 1 else 0 := by
    intro t j
    change M (γ.val (e (Fin.castAdd r t))) (e j) = _
    rw [hγ_castAdd t]
    have hlead :=
      congrFun (congrFun (mul_leadingSquareBlock_inv_submatrix_leading hX₀) (sEmb t)) (e j)
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hlead
    change M (Fin.castLE hmn.le (sEmb t)) (e j) = _ at hlead
    rw [hlead]
    have hij : sEmb t = e j ↔ j = sEmb_kr t := by
      simp only [sEmb_kr, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding,
        Function.comp_apply]
      refine ⟨fun h ↦ e.injective ?_, fun h ↦ by rw [h]; exact (eIso.apply_symm_apply _).symm⟩
      change e j = e (eIso.symm (sEmb t))
      rw [← h]; exact (eIso.apply_symm_apply _).symm
    simp only [hij]
  have hBot : ∀ a : Fin r, ∀ j : Fin (k + r), N (Fin.natAdd k a) j = Bmat a j := by
    intro a j; change M (γ.val (e (Fin.natAdd k a))) (e j) = B (α a) (e j); rw [hγ_natAdd a]
    have htr :=
      congrFun (congrFun (mul_leadingSquareBlock_inv_submatrix_trailing hmn.le X) (α a)) (e j)
    simpa [B, M] using htr
  rw [hN_det, det_topUnitRows_mul sEmb_kr uEmb_kr hu_kr N Bmat hTop hBot]
  have hBu : Bmat.submatrix id uEmb_kr = B.submatrix α uEmb := by
    ext a b
    simp only [Bmat, Matrix.submatrix_apply, id_eq, uEmb_kr, RelEmbedding.coe_trans,
      OrderIso.coe_toOrderEmbedding, Function.comp_apply]
    change B (α a) (eIso (eIso.symm (uEmb b))) = B (α a) (uEmb b); rw [eIso.apply_symm_apply]
  rw [hBu]
  -- Evaluate `((penaBlockMatrix hmn.le X).submatrix α β).det`
  have hC_mat : (penaBlockMatrix hmn.le X).submatrix α β =
      ((B.submatrix α uEmb).submatrix id Fin.rev) *
        Matrix.diagonal (fun v : Fin r ↦ (-1 : R) ^ (β v).val) := by
    ext i v
    rw [Matrix.submatrix_apply, penaBlockMatrix_apply, Matrix.mul_diagonal]
    simp only [Matrix.submatrix_apply, id_eq, B]
    have hv : (β v).rev = uEmb v.rev := by
      change ((uEmb v.rev).rev).rev = uEmb v.rev; exact Fin.rev_rev _
    rw [hv]
  have hC_det : ((penaBlockMatrix hmn.le X).submatrix α β).det =
      (-1 : R) ^ (r * (r - 1) / 2 + ∑ v : Fin r, (β v).val) * (B.submatrix α uEmb).det := by
    rw [hC_mat, Matrix.det_mul, det_submatrix_id_rev, Matrix.det_diagonal,
      Finset.prod_pow_eq_pow_sum, pow_add]; ring
  change _ = ((penaBlockMatrix hmn.le X).submatrix α β).det; rw [hC_det]
  have hs_map : Finset.univ.map sEmb.toEmbedding = S := Finset.map_orderEmbOfFin_univ S hS_card
  have hu_map : Finset.univ.map uEmb.toEmbedding = Sᶜ := by
    change Finset.univ.map (penaOmittedOrderEmb hmn.le γ.val).toEmbedding =
      (penaOmittedFinset hmn.le γ.val)ᶜᶜ
    rw [compl_compl]; exact Finset.map_orderEmbOfFin_univ _ (penaOmittedFinset_card_eq hmn.le γ.val)
  have hexp_s : ∑ t : Fin k, ((sEmb_kr t).val - t.val) = ∑ t : Fin k, ((sEmb t).val - t.val) :=
    Finset.sum_congr rfl fun t _ ↦ by simp [sEmb_kr, eIso]
  have hexp_b : ∑ v : Fin r, (β v).val = ∑ w : Fin r, (m - 1 - (uEmb w).val) := by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hbw : β (Fin.revPerm w) = (uEmb w).rev := by
      change (uEmb (w.rev).rev).rev = (uEmb w).rev; rw [Fin.rev_rev]
    rw [hbw, Fin.val_rev]; omega
  have hpar := pena_sign_exponent_identity hr1 hrm S sEmb uEmb hs_map hu_map
  have hpow_eq : (-1 : R) ^ ∑ t : Fin k, ((sEmb_kr t).val - t.val) =
      (-1 : R) ^ (r * (r - 1) / 2 + ∑ v : Fin r, (β v).val) := by
    rw [hexp_s, hexp_b, ← hpar]
    have h2 : ∑ t : Fin k, ((sEmb t).val - t.val) + 2 * (r * (r - 1) / 2) =
        r * (r - 1) / 2 + (∑ t : Fin k, ((sEmb t).val - t.val) + r * (r - 1) / 2) := by ring
    rw [← neg_one_pow_add_two_mul _ (r * (r - 1) / 2), h2]
  rw [hpow_eq]

/-- Field specialization of `Matrix.det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix`
under nonvanishing determinant `(leadingSquareBlock hmn.le X).det ≠ 0`. -/
theorem det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix_of_det_ne_zero
    {m n : ℕ} {𝔽 : Type*} [Field 𝔽] (hm : 1 ≤ m) (hmn : m < n)
    (X : Matrix (Fin n) (Fin m) 𝔽) (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0)
    (γ : {γ : Fin m ↪o Fin n // γ ≠ Fin.castLEOrderEmb hmn.le}) :
    (X.submatrix γ.val id).det =
      (leadingSquareBlock hmn.le X).det *
        ((penaBlockMatrix hmn.le X).submatrix
          (penaMinorIndexEquiv hm hmn γ).2.1
          (penaMinorIndexEquiv hm hmn γ).2.2).det :=
  det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix hm hmn X
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hX₀)) γ

end DeterminantIdentity

/-! ### 4. Characterization of sign consistency via Peña's block matrix -/

section SignConsistencyCharacterization

private lemma rectCompoundMatrix_self_right_eq_det_submatrix_id {n m : ℕ} {R : Type*}
    [CommRing R] (X : Matrix (Fin n) (Fin m) R) (I : Fin m ↪o Fin n) (J : Fin m ↪o Fin m) :
    rectCompoundMatrix m X I J = (X.submatrix I id).det := by
  have hrng : Set.range (J : Fin m → Fin m) = Set.range (id : Fin m → Fin m) := by
    rw [(Finite.surjective_of_injective J.injective).range_eq, Set.range_id]
  rw [rectCompoundMatrix_apply, StrictMono.eq_of_range_eq J.strictMono strictMono_id hrng]

private lemma exists_minor_eq_of_strictMono {m n k : ℕ} {R : Type*} [CommRing R]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) R)
    (hX₀ : IsUnit (leadingSquareBlock hmn.le X)) (hk1 : 1 ≤ k)
    {rows : Fin k → Fin (n - m)} {cols : Fin k → Fin m}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    ∃ γ : Fin m ↪o Fin n, (X.submatrix γ id).det =
      (leadingSquareBlock hmn.le X).det * ((penaBlockMatrix hmn.le X).submatrix rows cols).det := by
  have hknm : k ≤ n - m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  have hkm : k ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  let p : Σ r : Finset.Icc 1 (min m (n - m)), (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m) :=
    ⟨⟨k, Finset.mem_Icc.mpr ⟨hk1, le_min hkm hknm⟩⟩,
      OrderEmbedding.ofStrictMono rows hrows, OrderEmbedding.ofStrictMono cols hcols⟩
  let γ := (penaMinorIndexEquiv hm hmn).symm p
  let f : (Σ r : Finset.Icc 1 (min m (n - m)),
      (Fin r.val ↪o Fin (n - m)) × (Fin r.val ↪o Fin m)) → R :=
    fun q ↦ ((penaBlockMatrix hmn.le X).submatrix q.2.1 q.2.2).det
  exact ⟨γ.val, (det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix hm hmn X hX₀ γ).trans
    (congrArg ((leadingSquareBlock hmn.le X).det * f ·)
      ((penaMinorIndexEquiv hm hmn).apply_symm_apply p))⟩

private lemma exists_penaMinor_factor_of_orderEmb {m n : ℕ} {R : Type*} [CommRing R]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) R)
    (hX₀ : IsUnit (leadingSquareBlock hmn.le X)) (γ : Fin m ↪o Fin n) :
    (X.submatrix γ id).det = (leadingSquareBlock hmn.le X).det ∨
      ∃ (r : ℕ) (α : Fin r ↪o Fin (n - m)) (β : Fin r ↪o Fin m),
        (X.submatrix γ id).det =
          (leadingSquareBlock hmn.le X).det * ((penaBlockMatrix hmn.le X).submatrix α β).det := by
  by_cases hγ : γ = Fin.castLEOrderEmb hmn.le
  · subst hγ; exact Or.inl rfl
  · let q := penaMinorIndexEquiv hm hmn ⟨γ, hγ⟩
    exact Or.inr ⟨q.1.val, q.2.1, q.2.2,
      det_submatrix_eq_det_leadingSquareBlock_mul_penaBlockMatrix hm hmn X hX₀ ⟨γ, hγ⟩⟩

/-- Peña's block criterion for `m`-sign consistency: over any linearly strictly ordered
commutative ring `R`, for `1 ≤ m < n` and `X : Matrix (Fin n) (Fin m) R` with invertible leading
`m × m` block, `X` is `m`-sign consistent if and only if `penaBlockMatrix hmn.le X` is totally
nonnegative. -/
theorem isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) R)
    (hX₀ : IsUnit (leadingSquareBlock hmn.le X)) :
    X.IsSignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyNonnegRect := by
  let d := (leadingSquareBlock hmn.le X).det
  have hd_ne : d ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hX₀).ne_zero
  let I₀ : Fin m ↪o Fin n := Fin.castLEOrderEmb hmn.le
  let J₀ : Fin m ↪o Fin m := (OrderIso.refl (Fin m)).toOrderEmbedding
  have hd_eq : rectCompoundMatrix m X I₀ J₀ = d :=
    rectCompoundMatrix_self_right_eq_det_submatrix_id X I₀ J₀
  rw [isSignConsistent_fin_iff X (le_min hmn.le le_rfl), isTotallyNonnegRect_def]
  refine ⟨?_, fun hTN ↦ ?_⟩
  · rintro (hpos | hneg) k rows cols hrows hcols
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨γ, hγ⟩ := exists_minor_eq_of_strictMono hm hmn X hX₀ hk1 hrows hcols
        have hd0 : 0 < d := lt_of_le_of_ne (hd_eq ▸ hpos I₀ J₀) hd_ne.symm
        have hmul : 0 ≤ d * ((penaBlockMatrix hmn.le X).submatrix rows cols).det := by
          simpa only [rectCompoundMatrix_self_right_eq_det_submatrix_id, hγ] using hpos γ J₀
        exact not_lt.mp fun hlt ↦ not_lt_of_ge hmul (mul_neg_of_pos_of_neg hd0 hlt)
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨γ, hγ⟩ := exists_minor_eq_of_strictMono hm hmn X hX₀ hk1 hrows hcols
        have hd0 : d < 0 := lt_of_le_of_ne (hd_eq ▸ hneg I₀ J₀) hd_ne
        have hmul : d * ((penaBlockMatrix hmn.le X).submatrix rows cols).det ≤ 0 := by
          simpa only [rectCompoundMatrix_self_right_eq_det_submatrix_id, hγ] using hneg γ J₀
        exact not_lt.mp fun hlt ↦ not_lt_of_ge hmul (mul_pos_of_neg_of_neg hd0 hlt)
  · rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · refine Or.inr fun I J ↦ ?_
      rw [rectCompoundMatrix_self_right_eq_det_submatrix_id]
      rcases exists_penaMinor_factor_of_orderEmb hm hmn X hX₀ I with hI | ⟨_, α, β, hI⟩
      · rw [hI]; exact hd_neg.le
      · rw [hI]; exact mul_nonpos_of_nonpos_of_nonneg hd_neg.le (hTN α.strictMono β.strictMono)
    · refine Or.inl fun I J ↦ ?_
      rw [rectCompoundMatrix_self_right_eq_det_submatrix_id]
      rcases exists_penaMinor_factor_of_orderEmb hm hmn X hX₀ I with hI | ⟨_, α, β, hI⟩
      · rw [hI]; exact hd_pos.le
      · rw [hI]; exact mul_nonneg hd_pos.le (hTN α.strictMono β.strictMono)

/-- Peña's block criterion for strict `m`-sign consistency: over any linearly strictly ordered
commutative ring `R`, for `1 ≤ m < n` and `X : Matrix (Fin n) (Fin m) R` with invertible leading
`m × m` block, `X` is strictly `m`-sign consistent if and only if `penaBlockMatrix hmn.le X` is
totally positive. -/
theorem isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix {m n : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) R)
    (hX₀ : IsUnit (leadingSquareBlock hmn.le X)) :
    X.IsStrictlySignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyPositive := by
  let d := (leadingSquareBlock hmn.le X).det
  have hd_ne : d ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hX₀).ne_zero
  let I₀ : Fin m ↪o Fin n := Fin.castLEOrderEmb hmn.le
  let J₀ : Fin m ↪o Fin m := (OrderIso.refl (Fin m)).toOrderEmbedding
  have hd_eq : rectCompoundMatrix m X I₀ J₀ = d :=
    rectCompoundMatrix_self_right_eq_det_submatrix_id X I₀ J₀
  rw [isStrictlySignConsistent_fin_iff X (le_min hmn.le le_rfl), isTotallyPositive_def]
  refine ⟨?_, fun hTP ↦ ?_⟩
  · rintro (hpos | hneg) k rows cols hrows hcols
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨γ, hγ⟩ := exists_minor_eq_of_strictMono hm hmn X hX₀ hk1 hrows hcols
        have hd0 : 0 < d := hd_eq ▸ hpos I₀ J₀
        have hmul : 0 < d * ((penaBlockMatrix hmn.le X).submatrix rows cols).det := by
          simpa only [rectCompoundMatrix_self_right_eq_det_submatrix_id, hγ] using hpos γ J₀
        exact not_le.mp fun hle ↦ not_le_of_gt hmul (mul_nonpos_of_nonneg_of_nonpos hd0.le hle)
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp
      · obtain ⟨γ, hγ⟩ := exists_minor_eq_of_strictMono hm hmn X hX₀ hk1 hrows hcols
        have hd0 : d < 0 := hd_eq ▸ hneg I₀ J₀
        have hmul : d * ((penaBlockMatrix hmn.le X).submatrix rows cols).det < 0 := by
          simpa only [rectCompoundMatrix_self_right_eq_det_submatrix_id, hγ] using hneg γ J₀
        exact not_le.mp fun hle ↦ not_le_of_gt hmul (mul_nonneg_of_nonpos_of_nonpos hd0.le hle)
  · rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · refine Or.inr fun I J ↦ ?_
      rw [rectCompoundMatrix_self_right_eq_det_submatrix_id]
      rcases exists_penaMinor_factor_of_orderEmb hm hmn X hX₀ I with hI | ⟨_, α, β, hI⟩
      · rw [hI]; exact hd_neg
      · rw [hI]; exact mul_neg_of_neg_of_pos hd_neg (hTP α.strictMono β.strictMono)
    · refine Or.inl fun I J ↦ ?_
      rw [rectCompoundMatrix_self_right_eq_det_submatrix_id]
      rcases exists_penaMinor_factor_of_orderEmb hm hmn X hX₀ I with hI | ⟨_, α, β, hI⟩
      · rw [hI]; exact hd_pos
      · rw [hI]; exact mul_pos hd_pos (hTP α.strictMono β.strictMono)

/-- Linearly ordered field specialization of
`Matrix.isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix` under
`(leadingSquareBlock hmn.le X).det ≠ 0`. -/
theorem isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix_of_det_ne_zero
    {m n : ℕ} {𝔽 : Type*} [Field 𝔽] [LinearOrder 𝔽] [IsStrictOrderedRing 𝔽]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) 𝔽)
    (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0) :
    X.IsSignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyNonnegRect :=
  isSignConsistent_iff_isTotallyNonnegRect_penaBlockMatrix hm hmn X
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hX₀))

/-- Linearly ordered field specialization of
`Matrix.isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix` under
`(leadingSquareBlock hmn.le X).det ≠ 0`. -/
theorem isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix_of_det_ne_zero
    {m n : ℕ} {𝔽 : Type*} [Field 𝔽] [LinearOrder 𝔽] [IsStrictOrderedRing 𝔽]
    (hm : 1 ≤ m) (hmn : m < n) (X : Matrix (Fin n) (Fin m) 𝔽)
    (hX₀ : (leadingSquareBlock hmn.le X).det ≠ 0) :
    X.IsStrictlySignConsistent m ↔ (penaBlockMatrix hmn.le X).IsTotallyPositive :=
  isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix hm hmn X
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hX₀))

end SignConsistencyCharacterization

/-! ### 5. Concrete `Fin 3 × Fin 2` Peña block witness -/

section Witnesses

/-- Explicit evaluation of Peña's `1 × 2` block matrix on the `Fin 3 × Fin 2` Vandermonde
transpose `((1, 1); (1, 2); (1, 3))`. -/
theorem penaBlockMatrix_witness_finThree_finTwo :
    penaBlockMatrix (by decide : 2 ≤ 3)
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ if j.val = 0 then 1 else (i.val : ℝ) + 1) =
    Matrix.of fun _ j ↦ if j.val = 0 then 2 else 1 := by
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j.val = 0 then 1 else (i.val : ℝ) + 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := leadingSquareBlock (by decide : 2 ≤ 3) X
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2 | 0, _ => -1
    | _, 0 => -1 | _, _ => 1
  have hdet : IsUnit X₀.det := by rw [Matrix.det_fin_two]; norm_num [X₀, X]
  have hmul : X₀ * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [X₀, X, M, Matrix.one_apply]
  have hinv : X₀⁻¹ = M := by
    calc X₀⁻¹ = X₀⁻¹ * (X₀ * M) := by rw [hmul, Matrix.mul_one]
      _ = (X₀⁻¹ * X₀) * M := (Matrix.mul_assoc _ _ _).symm
      _ = M := by rw [Matrix.nonsing_inv_mul X₀ hdet, Matrix.one_mul]
  change penaBlockMatrix (by decide : 2 ≤ 3) X = _
  ext i j
  rw [penaBlockMatrix_apply]
  change (trailingRowsBlock (by decide : 2 ≤ 3) X * X₀⁻¹) i j.rev * (-1 : ℝ) ^ j.val = _
  rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i; fin_cases j <;> norm_num [X, M, Fin.val_rev]

/-- Total positivity of Peña's `1 × 2` block matrix `(2, 1)` on the `Fin 3 × Fin 2` Vandermonde
transpose `((1, 1); (1, 2); (1, 3))`. -/
theorem isTotallyPositive_penaBlockMatrix_witness_finThree_finTwo :
    (penaBlockMatrix (by decide : 2 ≤ 3)
      (Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
        if j.val = 0 then 1 else (i.val : ℝ) + 1)).IsTotallyPositive := by
  rw [penaBlockMatrix_witness_finThree_finTwo, isTotallyPositive_def]
  intro k rows cols hrows _
  have hk : k ≤ 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one, Matrix.submatrix_apply, Matrix.of_apply]
    split_ifs <;> norm_num

/-- Non-vacuity witness for Peña's block criterion on `Fin 3 × Fin 2`: there exists a `3 × 2`
real matrix with invertible leading `2 × 2` block, strictly `2`-sign consistent columns, and
totally positive Peña block matrix. -/
theorem exists_isTotallyPositive_penaBlockMatrix_finThree_finTwo :
    ∃ X : Matrix (Fin 3) (Fin 2) ℝ,
      (leadingSquareBlock (by decide : 2 ≤ 3) X).det ≠ 0 ∧
      X.IsStrictlySignConsistent 2 ∧
      (penaBlockMatrix (by decide : 2 ≤ 3) X).IsTotallyPositive := by
  let X : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j.val = 0 then 1 else (i.val : ℝ) + 1
  have hdet : (leadingSquareBlock (by decide : 2 ≤ 3) X).det ≠ 0 := by
    rw [Matrix.det_fin_two]; norm_num [X]
  have hTP : (penaBlockMatrix (by decide : 2 ≤ 3) X).IsTotallyPositive :=
    isTotallyPositive_penaBlockMatrix_witness_finThree_finTwo
  exact ⟨X, hdet, (isStrictlySignConsistent_iff_isTotallyPositive_penaBlockMatrix_of_det_ne_zero
    (by decide) (by decide) X hdet).mpr hTP, hTP⟩

end Witnesses

end Matrix
