module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Tactic.Linarith

/-!
# Ghouila-Houri Equitable Bicoloring Characterization and Interval-Row Total Unimodularity

This module proves Ghouila-Houri's equitable bicoloring characterization of totally unimodular
integer matrices over arbitrary row and column index types together with the consecutive-ones
(order-interval) total unimodularity theorem over arbitrary commutative rings:

- **Equitable column and row bicolorings**: `Matrix.HasEquitableColBicoloring A` asserts that every
  finite column subset `S : Finset n` admits a `±1` coloring `σ : n → ℤ` whose signed row sums
  `∑ j ∈ S, A i j * σ j` lie in `{-1, 0, 1}` for all `i : m`; `Matrix.HasEquitableRowBicoloring A`
  is the dual row formulation (`Aᵀ.HasEquitableColBicoloring`).
- **Ghouila-Houri theorem**: for any `A : Matrix m n ℤ`, `A.IsTotallyUnimodular ↔
  A.HasEquitableColBicoloring` and `A.IsTotallyUnimodular ↔ A.HasEquitableRowBicoloring`.
  Sufficiency inducts on square minor order via cofactor signs, `mul_adjugate`, `adjugate_mul`, and
  parity of `y + σ`; necessity extracts an integer point of the rounded half-vector box polytope
  via Hoffman–Kruskal integer-hull exactness on each `F : Finset m` and lifts to `m` by finiteness
  of `S → Bool`.
- **Alternating signs and consecutive-ones total unimodularity**: `Matrix.alternatingSign S` assigns
  alternating `±1` signs along `S.sort (· ≤ ·)`, yielding sums in `{0, 1}` on lower sets and in
  `{-1, 0, 1}` on order-connected sets. Consequently, over any commutative ring `R`, every matrix
  whose rows satisfy `Matrix.IsIntervalRow` (or columns satisfy `Matrix.IsIntervalCol`) is totally
  unimodular.
- **Separation witnesses on `Fin 3`**: `Matrix.upperTriOnesFin3` satisfies `IsIntervalRow`,
  `HasEquitableColBicoloring`, and `IsTotallyUnimodular`, whereas `Matrix.cyclicOnesFin3`
  (`det = 2`) refutes all three properties.

## Main declarations

- `Matrix.HasEquitableColBicoloring`, `Matrix.HasEquitableRowBicoloring`,
  `Matrix.hasEquitableRowBicoloring_iff_transpose`, `Matrix.HasEquitableColBicoloring.submatrix`,
  `Matrix.HasEquitableRowBicoloring.submatrix`.
- `Matrix.isTotallyUnimodular_iff_hasEquitableColBicoloring`,
  `Matrix.isTotallyUnimodular_iff_hasEquitableRowBicoloring`,
  `Matrix.isTotallyUnimodular_of_int_equitableColBicoloring`,
  `Matrix.isTotallyUnimodular_of_int_equitableRowBicoloring`.
- `Matrix.alternatingSign`, `Matrix.sum_alternatingSign_mem_zero_one`,
  `Matrix.sum_alternatingSign_mem_zero_one_of_isLowerSet`,
  `Matrix.sum_mul_alternatingSign_mem_zero_one_of_isLowerSet`,
  `Matrix.sum_alternatingSign_mem_of_ordConnected`.
- `Matrix.IsIntervalRow`, `Matrix.IsIntervalCol`, `Matrix.isTotallyUnimodular_of_intervalRows`,
  `Matrix.isTotallyUnimodular_of_intervalCols`.
- `Matrix.upperTriOnesFin3`, `Matrix.cyclicOnesFin3`,
  `Matrix.exists_ghouilaHouri_intervalRow_separation`.
-/

@[expose] public section

namespace Matrix

/-! ### Equitable column and row bicolorings -/

section EquitableBicoloring

/-- An integer matrix `A : Matrix m n ℤ` admits *equitable column bicolorings* if for every finite
subset `S : Finset n` of columns there exists a `±1` assignment `σ : n → ℤ` on `S` such that every
row sum `∑ j ∈ S, A i j * σ j` belongs to `{-1, 0, 1}`. -/
def HasEquitableColBicoloring {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ S : Finset n, ∃ σ : n → ℤ,
    (∀ j ∈ S, σ j = 1 ∨ σ j = -1) ∧ ∀ i : m, ∑ j ∈ S, A i j * σ j ∈ ({-1, 0, 1} : Set ℤ)

/-- Definitional unfolding of `Matrix.HasEquitableColBicoloring`. -/
lemma hasEquitableColBicoloring_def {m n : Type*} (A : Matrix m n ℤ) :
    A.HasEquitableColBicoloring = (∀ S : Finset n, ∃ σ : n → ℤ,
      (∀ j ∈ S, σ j = 1 ∨ σ j = -1) ∧ ∀ i : m, ∑ j ∈ S, A i j * σ j ∈ ({-1, 0, 1} : Set ℤ)) :=
  rfl

@[simp, grind =]
lemma hasEquitableColBicoloring_iff {m n : Type*} {A : Matrix m n ℤ} :
    A.HasEquitableColBicoloring ↔ ∀ S : Finset n, ∃ σ : n → ℤ,
      (∀ j ∈ S, σ j = 1 ∨ σ j = -1) ∧ ∀ i : m, ∑ j ∈ S, A i j * σ j ∈ ({-1, 0, 1} : Set ℤ) :=
  Iff.rfl

/-- An integer matrix `A : Matrix m n ℤ` admits *equitable row bicolorings* if for every finite
subset `S : Finset m` of rows there exists a `±1` assignment `σ : m → ℤ` on `S` such that every
column sum `∑ i ∈ S, σ i * A i j` belongs to `{-1, 0, 1}`. -/
def HasEquitableRowBicoloring {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  ∀ S : Finset m, ∃ σ : m → ℤ,
    (∀ i ∈ S, σ i = 1 ∨ σ i = -1) ∧ ∀ j : n, ∑ i ∈ S, σ i * A i j ∈ ({-1, 0, 1} : Set ℤ)

/-- Definitional unfolding of `Matrix.HasEquitableRowBicoloring`. -/
lemma hasEquitableRowBicoloring_def {m n : Type*} (A : Matrix m n ℤ) :
    A.HasEquitableRowBicoloring = (∀ S : Finset m, ∃ σ : m → ℤ,
      (∀ i ∈ S, σ i = 1 ∨ σ i = -1) ∧ ∀ j : n, ∑ i ∈ S, σ i * A i j ∈ ({-1, 0, 1} : Set ℤ)) :=
  rfl

@[simp, grind =]
lemma hasEquitableRowBicoloring_iff {m n : Type*} {A : Matrix m n ℤ} :
    A.HasEquitableRowBicoloring ↔ ∀ S : Finset m, ∃ σ : m → ℤ,
      (∀ i ∈ S, σ i = 1 ∨ σ i = -1) ∧ ∀ j : n, ∑ i ∈ S, σ i * A i j ∈ ({-1, 0, 1} : Set ℤ) :=
  Iff.rfl

/-- Equitable row bicoloring of `A` is equivalent to equitable column bicoloring of `Aᵀ`. -/
theorem hasEquitableRowBicoloring_iff_transpose {m n : Type*} (A : Matrix m n ℤ) :
    A.HasEquitableRowBicoloring ↔ Aᵀ.HasEquitableColBicoloring := by
  simp only [hasEquitableRowBicoloring_iff, hasEquitableColBicoloring_iff, transpose_apply,
    mul_comm]

/-- Equitable column bicoloring passes to submatrices along any row map `f` and injective column
map `g`. -/
theorem HasEquitableColBicoloring.submatrix {m m' n n' : Type*} {A : Matrix m n ℤ}
    (hA : A.HasEquitableColBicoloring) (f : m' → m) {g : n' → n} (hg : Function.Injective g) :
    (A.submatrix f g).HasEquitableColBicoloring := by
  classical
  intro S
  obtain ⟨σ, hσ_sign, hσ_sum⟩ := hA (S.image g)
  refine ⟨σ ∘ g, fun j hj ↦ hσ_sign (g j) (Finset.mem_image_of_mem g hj), fun i ↦ ?_⟩
  simpa [Finset.sum_image (fun a _ b _ hab ↦ hg hab)] using hσ_sum (f i)

/-- Equitable row bicoloring passes to submatrices along any injective row map `f` and column map
`g`. -/
theorem HasEquitableRowBicoloring.submatrix {m m' n n' : Type*} {A : Matrix m n ℤ}
    (hA : A.HasEquitableRowBicoloring) {f : m' → m} (hf : Function.Injective f) (g : n' → n) :
    (A.submatrix f g).HasEquitableRowBicoloring := by
  rw [hasEquitableRowBicoloring_iff_transpose, transpose_submatrix]
  exact ((hasEquitableRowBicoloring_iff_transpose A).mp hA).submatrix g hf

end EquitableBicoloring

/-! ### Ghouila-Houri equivalence theorem -/

section GhouilaHouri

private lemma mem_neg_one_zero_one_iff {x : ℤ} :
    x ∈ ({-1, 0, 1} : Set ℤ) ↔ x = -1 ∨ x = 0 ∨ x = 1 := by simp

private lemma mem_range_signType_cast_int_iff {x : ℤ} :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_neg_one_zero_one_iff]
  refine ⟨fun ⟨s, hs⟩ ↦ by subst hs; cases s <;> simp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact ⟨-1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Sufficiency half of Ghouila-Houri on square matrices: every `B : Matrix (Fin k) (Fin k) ℤ`
satisfying `HasEquitableColBicoloring` has determinant in `{-1, 0, 1}`. -/
private lemma det_mem_of_hasEquitableColBicoloring :
    ∀ {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ},
      B.HasEquitableColBicoloring → B.det ∈ ({-1, 0, 1} : Set ℤ)
  | 0, B, _ => by simp
  | k + 1, B, hB => by
    by_cases hdet : B.det = 0
    · simp [hdet]
    let y : Fin (k + 1) → ℤ := fun j ↦ B.adjugate j 0
    have hy_mem : ∀ j : Fin (k + 1), y j = -1 ∨ y j = 0 ∨ y j = 1 := fun j ↦ by
      dsimp only [y]
      rw [adjugate_fin_succ_eq_det_submatrix]
      have hminor := mem_neg_one_zero_one_iff.mp (det_mem_of_hasEquitableColBicoloring
        (hB.submatrix (0 : Fin (k + 1)).succAbove (Fin.succAbove_right_injective (p := j))))
      rcases neg_one_pow_eq_or ℤ ((0 : Fin (k + 1)) + j : ℕ) with hp | hp <;>
        rcases hminor with hm | hm | hm <;> (rw [hp, hm]; decide)
    have hBy : ∀ i : Fin (k + 1), (B *ᵥ y) i = if i = 0 then B.det else 0 := fun i ↦ by
      simpa [mulVec, dotProduct, Matrix.mul_apply, y, Matrix.one_apply] using
        congrArg (fun M ↦ M i 0) (mul_adjugate B)
    let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j ↦ y j ≠ 0)
    have hS_ne : S.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hS0
      have hy0 : y = 0 := funext fun j ↦ by
        by_contra hj
        exact Finset.notMem_empty j (hS0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have h0 := hBy 0
      simp only [hy0, mulVec_zero, Pi.zero_apply, ↓reduceIte] at h0
      exact hdet h0.symm
    obtain ⟨j₀, hj₀⟩ := hS_ne
    obtain ⟨σ', hσ'_sign, hσ'_sum⟩ := hB S
    let σ : Fin (k + 1) → ℤ := fun j ↦ if j ∈ S then σ' j else 0
    have hBσ_mem : ∀ i : Fin (k + 1),
        (B *ᵥ σ) i = -1 ∨ (B *ᵥ σ) i = 0 ∨ (B *ᵥ σ) i = 1 := fun i ↦ by
      have heq : (B *ᵥ σ) i = ∑ j ∈ S, B i j * σ' j := by
        simp [mulVec, dotProduct, σ, mul_ite, Finset.sum_ite_mem]
      exact mem_neg_one_zero_one_iff.mp (heq ▸ hσ'_sum i)
    have hdvd_coord : ∀ j : Fin (k + 1), (2 : ℤ) ∣ y j + σ j := fun j ↦ by
      by_cases hj : j ∈ S
      · have hy_nz : y j ≠ 0 := (Finset.mem_filter.mp hj).2
        simp only [σ, hj, ↓reduceIte]
        rcases hy_mem j with hy1 | hy0 | hy1
        · rcases hσ'_sign j hj with hs | hs <;> omega
        · exact absurd hy0 hy_nz
        · rcases hσ'_sign j hj with hs | hs <;> omega
      · have hy0 : y j = 0 := by
          by_contra hne
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        simp [σ, hj, hy0]
    have hdvd_vec : ∀ i : Fin (k + 1), (2 : ℤ) ∣ (B *ᵥ y) i + (B *ᵥ σ) i := fun i ↦ by
      have hadd : (B *ᵥ y) i + (B *ᵥ σ) i = ∑ j : Fin (k + 1), B i j * (y j + σ j) := by
        rw [← Pi.add_apply, ← mulVec_add]; rfl
      exact hadd ▸ Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdvd_coord j) (B i j)
    have hBσ_single : B *ᵥ σ = (B *ᵥ σ) 0 • Pi.single 0 1 := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp
      · have hd := hdvd_vec i
        rw [hBy i] at hd
        simp only [hi, ↓reduceIte, zero_add] at hd
        have hz : (B *ᵥ σ) i = 0 := by rcases hBσ_mem i with h1 | h0 | h1 <;> omega
        simp [hi, hz]
    have hadj_eq : B.det * σ j₀ = (B *ᵥ σ) 0 * y j₀ := by
      have h1 := congrFun (congrArg (B.adjugate *ᵥ ·) hBσ_single) j₀
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
        mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
      simpa [mulVec, dotProduct, Pi.single_apply, y] using h1
    have hy_j₀_nz : y j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
    have hσ_j₀ : σ j₀ = 1 ∨ σ j₀ = -1 := by simpa [σ, hj₀] using hσ'_sign j₀ hj₀
    rw [mem_neg_one_zero_one_iff]
    rcases hy_mem j₀ with hy1 | hy0 | hy1
    · rcases hσ_j₀ with hs | hs <;> rcases hBσ_mem 0 with hw | hw | hw <;>
        (rw [hs, hy1, hw] at hadj_eq; omega)
    · exact absurd hy0 hy_j₀_nz
    · rcases hσ_j₀ with hs | hs <;> rcases hBσ_mem 0 with hw | hw | hw <;>
        (rw [hs, hy1, hw] at hadj_eq; omega)

/-- Finite-row necessity lemma: for a totally unimodular integer matrix `A`, any `S : Finset n` and
`F : Finset m` admit a Boolean sign vector `τ : S → Bool` whose signed row sums on `F` lie in
`{-1, 0, 1}`. -/
private lemma exists_equitableBicoloring_finset {m n : Type*} {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (S : Finset n) (F : Finset m) :
    ∃ τ : S → Bool, ∀ i ∈ F,
      (∑ j : S, A i j.val * (if τ j then (1 : ℤ) else -1)) ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  let B : Matrix F S ℤ := A.submatrix Subtype.val Subtype.val
  have hB_tu : B.IsTotallyUnimodular := hA.submatrix Subtype.val Subtype.val
  let B_ℝ : Matrix F S ℝ := B.map (Int.cast : ℤ → ℝ)
  let x₀ : S → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let ℓ : S → ℤ := 0
  let u : S → ℤ := fun _ ↦ 1
  let b₁ : F → ℤ := fun i ↦ ⌊(B_ℝ *ᵥ x₀) i⌋
  let b₂ : F → ℤ := fun i ↦ ⌈(B_ℝ *ᵥ x₀) i⌉
  let Q : Set (S → ℝ) :=
    {x : S → ℝ | (fun j ↦ (ℓ j : ℝ)) ≤ x ∧ x ≤ (fun j ↦ (u j : ℝ)) ∧
      (fun i ↦ (b₁ i : ℝ)) ≤ B_ℝ *ᵥ x ∧ B_ℝ *ᵥ x ≤ (fun i ↦ (b₂ i : ℝ))}
  have hx₀_mem : x₀ ∈ Q :=
    ⟨fun _ ↦ by norm_num [ℓ, x₀], fun _ ↦ by norm_num [u, x₀],
      fun _ ↦ Int.floor_le _, fun _ ↦ Int.le_ceil _⟩
  have hne : (Q ∩ intPoints S).Nonempty := by
    rw [← integerHull_nonempty_iff, hB_tu.integerHull_box_inter_eq ℓ u b₁ b₂]
    exact ⟨x₀, hx₀_mem⟩
  obtain ⟨z, ⟨hz_lo, hz_hi, hz_b₁, hz_b₂⟩, hz_int⟩ := hne
  choose z_int hz_int_eq using mem_intPoints_iff.mp hz_int
  have hz01 : ∀ j : S, z_int j = 0 ∨ z_int j = 1 := fun j ↦ by
    have h0 : 0 ≤ z_int j := by exact_mod_cast (show (0 : ℝ) ≤ z_int j by
      simpa [ℓ, ← hz_int_eq j] using hz_lo j)
    have h1 : z_int j ≤ 1 := by exact_mod_cast (show (z_int j : ℝ) ≤ 1 by
      simpa [u, ← hz_int_eq j] using hz_hi j)
    omega
  let τ : S → Bool := fun j ↦ decide (z_int j = 1)
  have hτ_val : ∀ j : S, (if τ j then (1 : ℤ) else -1) = 2 * z_int j - 1 := fun j ↦ by
    rcases hz01 j with h | h <;> simp [τ, h]
  refine ⟨τ, fun i hi ↦ ?_⟩
  let i' : F := ⟨i, hi⟩
  let s_z : ℤ := ∑ j : S, A i j.val * z_int j
  let s_all : ℤ := ∑ j : S, A i j.val
  have hsum_eq : ∑ j : S, A i j.val * (if τ j then (1 : ℤ) else -1) = 2 * s_z - s_all := by
    calc
      ∑ j : S, A i j.val * (if τ j then (1 : ℤ) else -1) =
          ∑ j : S, (2 * (A i j.val * z_int j) - A i j.val) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hτ_val j]; ring
      _ = 2 * s_z - s_all := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hBz_eq : (B_ℝ *ᵥ z) i' = (s_z : ℝ) := by
    simp [B_ℝ, B, mulVec, dotProduct, ← hz_int_eq, s_z, i']
  have hBx₀_eq : (B_ℝ *ᵥ x₀) i' = (s_all : ℝ) / 2 := by
    calc
      (B_ℝ *ᵥ x₀) i' = ∑ j : S, (A i j.val : ℝ) * (1 / 2 : ℝ) := by
        simp [B_ℝ, B, x₀, mulVec, dotProduct, i']
      _ = (∑ j : S, (A i j.val : ℝ)) * (1 / 2 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (s_all : ℝ) / 2 := by push_cast [s_all]; ring
  have hlo_int : -2 < 2 * s_z - s_all := by
    have hr : (-2 : ℝ) < ((2 * s_z - s_all : ℤ) : ℝ) := by
      push_cast; linarith [Int.sub_one_lt_floor ((B_ℝ *ᵥ x₀) i'), hz_b₁ i']
    exact_mod_cast hr
  have hhi_int : 2 * s_z - s_all < 2 := by
    have hr : ((2 * s_z - s_all : ℤ) : ℝ) < 2 := by
      push_cast; linarith [Int.ceil_lt_add_one ((B_ℝ *ᵥ x₀) i'), hz_b₂ i']
    exact_mod_cast hr
  rw [hsum_eq, mem_neg_one_zero_one_iff]
  omega

/-- **Ghouila-Houri equitable column bicoloring characterization.** Over arbitrary row and column
index types `m` and `n`, an integer matrix `A : Matrix m n ℤ` is totally unimodular if and only if
every finite subset of columns admits an equitable `±1` bicoloring. -/
theorem isTotallyUnimodular_iff_hasEquitableColBicoloring {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔ A.HasEquitableColBicoloring := by
  constructor
  · intro hA S
    classical
    have hglob : ∃ τ : S → Bool, ∀ i : m,
        (∑ j : S, A i j.val * (if τ j then (1 : ℤ) else -1)) ∈ ({-1, 0, 1} : Set ℤ) := by
      by_contra! hbad_all
      choose bad hbad using hbad_all
      obtain ⟨τ₀, hτ₀⟩ := exists_equitableBicoloring_finset hA S (Finset.univ.image bad)
      exact hbad τ₀ (hτ₀ (bad τ₀) (Finset.mem_image_of_mem bad (Finset.mem_univ τ₀)))
    obtain ⟨τ, hτ⟩ := hglob
    refine ⟨fun j ↦ if hj : j ∈ S then (if τ ⟨j, hj⟩ then 1 else -1) else 1,
      fun j hj ↦ ?_, fun i ↦ ?_⟩
    · simp only [hj, ↓reduceDIte]
      cases τ ⟨j, hj⟩ <;> simp
    · have hsum_coe :
          ∑ j ∈ S, A i j * (if hj : j ∈ S then (if τ ⟨j, hj⟩ then (1 : ℤ) else -1) else 1) =
            ∑ j : S, A i j.val * (if τ j then (1 : ℤ) else -1) := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.property]
      exact hsum_coe ▸ hτ i
  · intro hA k f g _ hg
    rw [mem_range_signType_cast_int_iff]
    exact det_mem_of_hasEquitableColBicoloring (hA.submatrix f hg)

/-- **Ghouila-Houri equitable row bicoloring characterization.** Over arbitrary row and column index
types `m` and `n`, an integer matrix `A : Matrix m n ℤ` is totally unimodular if and only if every
finite subset of rows admits an equitable `±1` bicoloring. -/
theorem isTotallyUnimodular_iff_hasEquitableRowBicoloring {m n : Type*} (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔ A.HasEquitableRowBicoloring := by
  rw [← transpose_isTotallyUnimodular_iff, isTotallyUnimodular_iff_hasEquitableColBicoloring,
    hasEquitableRowBicoloring_iff_transpose]

private lemma isTotallyUnimodular_map_intCast {m n R : Type*} [CommRing R] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) : (A.map (Int.cast : ℤ → R)).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  obtain ⟨s, hs⟩ := hA k f g
  refine ⟨s, ?_⟩
  have hsub : (A.map (Int.cast : ℤ → R)).submatrix f g =
      (Int.castRingHom R).mapMatrix (A.submatrix f g) := by ext; rfl
  rw [hsub, ← (Int.castRingHom R).map_det, ← hs]
  cases s <;> simp

/-- Scalar-extension corollary of Ghouila-Houri: if `A : Matrix m n ℤ` admits equitable column
bicolorings, then its cast `A.map (Int.cast : ℤ → R)` to any commutative ring `R` is totally
unimodular. -/
theorem isTotallyUnimodular_of_int_equitableColBicoloring {m n R : Type*} [CommRing R]
    {A : Matrix m n ℤ} (hA : A.HasEquitableColBicoloring) :
    (A.map (Int.cast : ℤ → R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_intCast ((isTotallyUnimodular_iff_hasEquitableColBicoloring A).mpr hA)

/-- Scalar-extension corollary of Ghouila-Houri for equitable row bicolorings. -/
theorem isTotallyUnimodular_of_int_equitableRowBicoloring {m n R : Type*} [CommRing R]
    {A : Matrix m n ℤ} (hA : A.HasEquitableRowBicoloring) :
    (A.map (Int.cast : ℤ → R)).IsTotallyUnimodular :=
  isTotallyUnimodular_map_intCast ((isTotallyUnimodular_iff_hasEquitableRowBicoloring A).mpr hA)

end GhouilaHouri

/-! ### Alternating signs on sorted finite sets and consecutive-ones total unimodularity -/

section IntervalRows

private lemma mem_zero_one_int_iff {x : ℤ} :
    x ∈ ({0, 1} : Set ℤ) ↔ x = 0 ∨ x = 1 := by simp

/-- Alternating `±1` sign assignment on a finite subset `S : Finset α` of a linear order `α`: maps
the `idx`-th element of `S.sort (· ≤ ·)` to `(-1 : ℤ) ^ idx` for `a ∈ S` (giving `+1` to the
minimum of `S`, `-1` to the second smallest element, and so on) and `0` to `a ∉ S`. -/
noncomputable def alternatingSign {α : Type*} [LinearOrder α] (S : Finset α) (a : α) : ℤ :=
  if a ∈ S then (-1 : ℤ) ^ (S.sort (· ≤ ·)).idxOf a else 0

/-- Definitional unfolding of `Matrix.alternatingSign`. -/
lemma alternatingSign_def {α : Type*} [LinearOrder α] (S : Finset α) (a : α) :
    alternatingSign S a = if a ∈ S then (-1 : ℤ) ^ (S.sort (· ≤ ·)).idxOf a else 0 :=
  rfl

/-- Every member `a ∈ S` receives sign `+1` or `-1` under `Matrix.alternatingSign S`. -/
theorem alternatingSign_mem_of_mem {α : Type*} [LinearOrder α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    alternatingSign S a = 1 ∨ alternatingSign S a = -1 := by
  simp only [alternatingSign, ha, ↓reduceIte]
  exact neg_one_pow_eq_or ℤ _

/-- Elements outside `S` receive `0` under `Matrix.alternatingSign S`. -/
@[simp]
theorem alternatingSign_eq_zero_of_notMem {α : Type*} [LinearOrder α] {S : Finset α} {a : α}
    (ha : a ∉ S) :
    alternatingSign S a = 0 := by simp [alternatingSign, ha]

private lemma alternatingSign_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    (i : Fin S.card) :
    alternatingSign S (S.orderEmbOfFin rfl i) = (-1 : ℤ) ^ (i : ℕ) := by
  have hmem : S.orderEmbOfFin rfl i ∈ S := S.orderEmbOfFin_mem rfl i
  have hidx : (S.sort (· ≤ ·)).idxOf (S.orderEmbOfFin rfl i) = (i : ℕ) := by
    have hsymm := S.orderIsoOfFin_symm_apply rfl (S.orderIsoOfFin rfl i)
    rw [OrderIso.symm_apply_apply] at hsymm
    exact hsymm.symm
  simp [alternatingSign, hmem, hidx]

private lemma sum_finset_eq_sum_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    (g : α → ℤ) :
    ∑ a ∈ S, g a = ∑ i : Fin S.card, g (S.orderEmbOfFin rfl i) := by
  have h := Finset.sum_map Finset.univ (S.orderEmbOfFin rfl).toEmbedding g
  rwa [S.map_orderEmbOfFin_univ rfl] at h

private lemma sum_range_neg_one_pow_mem_zero_one :
    ∀ k : ℕ, ∑ m ∈ Finset.range k, (-1 : ℤ) ^ m ∈ ({0, 1} : Set ℤ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    have ih := mem_zero_one_int_iff.mp (sum_range_neg_one_pow_mem_zero_one k)
    rw [mem_zero_one_int_iff, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : (-1 : ℤ) ^ k + (-1 : ℤ) ^ (k + 1) = 0 := by ring
    omega

private lemma sum_fin_neg_one_pow_of_downward :
    ∀ {k : ℕ} (P : Fin k → Prop) [DecidablePred P],
      (∀ i j : Fin k, i ≤ j → P j → P i) →
      (∑ i : Fin k, if P i then (-1 : ℤ) ^ (i : ℕ) else 0) ∈ ({0, 1} : Set ℤ)
  | 0, _, _, _ => by simp
  | k + 1, P, _, hP => by
    by_cases hlast : P (Fin.last k)
    · have hall : ∀ i : Fin (k + 1), P i := fun i ↦ hP i (Fin.last k) (Fin.le_last i) hlast
      have hsum : (∑ i : Fin (k + 1), if P i then (-1 : ℤ) ^ (i : ℕ) else 0) =
          ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m := by
        simp only [hall, ↓reduceIte]
        exact Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m) (k + 1)
      exact hsum ▸ sum_range_neg_one_pow_mem_zero_one (k + 1)
    · rw [Fin.sum_univ_castSucc]
      simp only [hlast, ↓reduceIte, add_zero]
      exact sum_fin_neg_one_pow_of_downward (fun i : Fin k ↦ P i.castSucc)
        fun i j hij hj ↦ hP i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij) hj

/-- The total sum of `Matrix.alternatingSign S` over `S` belongs to `{0, 1}`. -/
theorem sum_alternatingSign_mem_zero_one {α : Type*} [LinearOrder α] (S : Finset α) :
    ∑ a ∈ S, alternatingSign S a ∈ ({0, 1} : Set ℤ) := by
  rw [sum_finset_eq_sum_orderEmbOfFin]
  simp only [alternatingSign_orderEmbOfFin]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ (-1 : ℤ) ^ m) S.card]
  exact sum_range_neg_one_pow_mem_zero_one S.card

/-- Restricting `Matrix.alternatingSign S` to any lower set `I : Set α` yields a partial sum in
`{0, 1}`. -/
theorem sum_alternatingSign_mem_zero_one_of_isLowerSet {α : Type*} [LinearOrder α] (S : Finset α)
    {I : Set α} (hI : IsLowerSet I) [DecidablePred (· ∈ I)] :
    (∑ a ∈ S, if a ∈ I then alternatingSign S a else 0) ∈ ({0, 1} : Set ℤ) := by
  rw [sum_finset_eq_sum_orderEmbOfFin]
  simp only [alternatingSign_orderEmbOfFin]
  exact sum_fin_neg_one_pow_of_downward (fun i : Fin S.card ↦ S.orderEmbOfFin rfl i ∈ I)
    fun i j hij hj ↦ hI ((S.orderEmbOfFin rfl).map_rel_iff.mpr hij) hj

/-- Indicator-function form of `sum_alternatingSign_mem_zero_one_of_isLowerSet` without decidability
binders on `I`. -/
theorem sum_mul_alternatingSign_mem_zero_one_of_isLowerSet {α : Type*} [LinearOrder α]
    (S : Finset α) {I : Set α} (hI : IsLowerSet I) (f : α → ℤ)
    (hf : ∀ a ∈ S, (a ∈ I ∧ f a = 1) ∨ (a ∉ I ∧ f a = 0)) :
    ∑ a ∈ S, f a * alternatingSign S a ∈ ({0, 1} : Set ℤ) := by
  classical
  have heq : ∑ a ∈ S, f a * alternatingSign S a =
      ∑ a ∈ S, if a ∈ I then alternatingSign S a else 0 :=
    Finset.sum_congr rfl fun a ha ↦ by rcases hf a ha with ⟨haI, hf_eq⟩ | ⟨haI, hf_eq⟩ <;>
      simp [haI, hf_eq]
  exact heq ▸ sum_alternatingSign_mem_zero_one_of_isLowerSet S hI

/-- Restricting `Matrix.alternatingSign S` to any order-connected set `I : Set α` yields a partial
sum in `{-1, 0, 1}`. -/
theorem sum_alternatingSign_mem_of_ordConnected {α : Type*} [LinearOrder α] (S : Finset α)
    {I : Set α} (hI : I.OrdConnected) (f : α → ℤ)
    (hf : ∀ a ∈ S, (a ∈ I ∧ f a = 1) ∨ (a ∉ I ∧ f a = 0)) :
    ∑ a ∈ S, f a * alternatingSign S a ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  let J : Set α := {a : α | ∃ b ∈ I, a ≤ b}
  have hJ_lower : IsLowerSet J := fun _ _ hab ⟨c, hcI, hbc⟩ ↦ ⟨c, hcI, hab.trans hbc⟩
  have hJI_lower : IsLowerSet (J \ I) := fun _ _ hab ⟨⟨c, hcI, hbc⟩, hb_notI⟩ ↦
    ⟨⟨c, hcI, hab.trans hbc⟩, fun haI ↦ hb_notI (hI.out haI hcI ⟨hab, hbc⟩)⟩
  have hdiff : ∑ a ∈ S, f a * alternatingSign S a =
      (∑ a ∈ S, if a ∈ J then alternatingSign S a else 0) -
        (∑ a ∈ S, if a ∈ J \ I then alternatingSign S a else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rcases hf a ha with ⟨haI, hf1⟩ | ⟨ha_notI, hf0⟩
    · have haJ : a ∈ J := ⟨a, haI, le_rfl⟩
      have haJI : a ∉ J \ I := fun h ↦ h.2 haI
      simp [hf1, haJ, haJI]
    · by_cases haJ : a ∈ J
      · have haJI : a ∈ J \ I := ⟨haJ, ha_notI⟩
        simp [hf0, haJ, haJI]
      · have haJI : a ∉ J \ I := fun h ↦ haJ h.1
        simp [hf0, haJ, haJI]
  rw [hdiff, mem_neg_one_zero_one_iff]
  have h1 := mem_zero_one_int_iff.mp (sum_alternatingSign_mem_zero_one_of_isLowerSet S hJ_lower)
  have h2 := mem_zero_one_int_iff.mp (sum_alternatingSign_mem_zero_one_of_isLowerSet S hJI_lower)
  omega

/-- A row `r : n → R` over a preordered index type `n` is an *order-interval row* (satisfying the
consecutive-ones property with respect to the order on `n`) if there exists an order-connected set
`I : Set n` on which `r` equals `1` and outside which `r` equals `0`. -/
def IsIntervalRow {n R : Type*} [Preorder n] [Zero R] [One R] (r : n → R) : Prop :=
  ∃ I : Set n, I.OrdConnected ∧ ∀ j : n, (j ∈ I ∧ r j = 1) ∨ (j ∉ I ∧ r j = 0)

/-- Definitional unfolding of `Matrix.IsIntervalRow`. -/
lemma isIntervalRow_def {n R : Type*} [Preorder n] [Zero R] [One R] (r : n → R) :
    IsIntervalRow r =
      (∃ I : Set n, I.OrdConnected ∧ ∀ j : n, (j ∈ I ∧ r j = 1) ∨ (j ∉ I ∧ r j = 0)) :=
  rfl

@[simp, grind =]
lemma isIntervalRow_iff {n R : Type*} [Preorder n] [Zero R] [One R] {r : n → R} :
    IsIntervalRow r ↔
      ∃ I : Set n, I.OrdConnected ∧ ∀ j : n, (j ∈ I ∧ r j = 1) ∨ (j ∉ I ∧ r j = 0) :=
  Iff.rfl

/-- The identically zero row is an order-interval row (`I = ∅`). -/
theorem isIntervalRow_zero {n R : Type*} [Preorder n] [Zero R] [One R] :
    IsIntervalRow (0 : n → R) :=
  ⟨∅, Set.ordConnected_empty, fun _ ↦ Or.inr ⟨Set.notMem_empty _, rfl⟩⟩

/-- The identically one row is an order-interval row (`I = Set.univ`). -/
theorem isIntervalRow_const_one {n R : Type*} [Preorder n] [Zero R] [One R] :
    IsIntervalRow (fun _ : n ↦ (1 : R)) :=
  ⟨Set.univ, Set.ordConnected_univ, fun _ ↦ Or.inl ⟨Set.mem_univ _, rfl⟩⟩

/-- Characteristic `{0, 1}`-row of a closed order interval `Set.Icc a b`. -/
theorem isIntervalRow_ite_Icc {n R : Type*} [Preorder n] [Zero R] [One R] (a b : n)
    [DecidablePred (· ∈ Set.Icc a b)] :
    IsIntervalRow (fun j ↦ if j ∈ Set.Icc a b then (1 : R) else 0) :=
  ⟨Set.Icc a b, Set.ordConnected_Icc, fun j ↦ by by_cases hj : j ∈ Set.Icc a b <;> simp [hj]⟩

/-- Characteristic `{0, 1}`-row of a principal lower set `Set.Iic b`. -/
theorem isIntervalRow_ite_Iic {n R : Type*} [Preorder n] [Zero R] [One R] (b : n)
    [DecidablePred (· ∈ Set.Iic b)] :
    IsIntervalRow (fun j ↦ if j ∈ Set.Iic b then (1 : R) else 0) :=
  ⟨Set.Iic b, Set.ordConnected_Iic, fun j ↦ by by_cases hj : j ∈ Set.Iic b <;> simp [hj]⟩

/-- Characteristic `{0, 1}`-row of a principal upper set `Set.Ici a`. -/
theorem isIntervalRow_ite_Ici {n R : Type*} [Preorder n] [Zero R] [One R] (a : n)
    [DecidablePred (· ∈ Set.Ici a)] :
    IsIntervalRow (fun j ↦ if j ∈ Set.Ici a then (1 : R) else 0) :=
  ⟨Set.Ici a, Set.ordConnected_Ici, fun j ↦ by by_cases hj : j ∈ Set.Ici a <;> simp [hj]⟩

/-- A column `c : m → R` over a preordered row index type `m` is an *order-interval column* if it
equals `1` on an order-connected subset `I : Set m` and `0` outside `I`. -/
def IsIntervalCol {m R : Type*} [Preorder m] [Zero R] [One R] (c : m → R) : Prop :=
  ∃ I : Set m, I.OrdConnected ∧ ∀ i : m, (i ∈ I ∧ c i = 1) ∨ (i ∉ I ∧ c i = 0)

/-- Definitional unfolding of `Matrix.IsIntervalCol`. -/
lemma isIntervalCol_def {m R : Type*} [Preorder m] [Zero R] [One R] (c : m → R) :
    IsIntervalCol c =
      (∃ I : Set m, I.OrdConnected ∧ ∀ i : m, (i ∈ I ∧ c i = 1) ∨ (i ∉ I ∧ c i = 0)) :=
  rfl

@[simp, grind =]
lemma isIntervalCol_iff {m R : Type*} [Preorder m] [Zero R] [One R] {c : m → R} :
    IsIntervalCol c ↔
      ∃ I : Set m, I.OrdConnected ∧ ∀ i : m, (i ∈ I ∧ c i = 1) ∨ (i ∉ I ∧ c i = 0) :=
  Iff.rfl

/-- `Matrix.IsIntervalCol` coincides with `Matrix.IsIntervalRow` on vectors `m → R`. -/
theorem isIntervalCol_iff_isIntervalRow {m R : Type*} [Preorder m] [Zero R] [One R] (c : m → R) :
    IsIntervalCol c ↔ IsIntervalRow c :=
  Iff.rfl

/-- **Consecutive-ones row total unimodularity theorem.** Over any commutative ring `R` and linearly
ordered column index type `n`, any matrix `A : Matrix m n R` every row of which satisfies
`Matrix.IsIntervalRow` is totally unimodular. -/
theorem isTotallyUnimodular_of_intervalRows {m n R : Type*} [LinearOrder n] [CommRing R]
    {A : Matrix m n R} (hA : ∀ i : m, IsIntervalRow (A i)) :
    A.IsTotallyUnimodular := by
  classical
  choose I hI_ord hI_val using hA
  let A_ℤ : Matrix m n ℤ := of fun i j ↦ if j ∈ I i then 1 else 0
  have hcol : A_ℤ.HasEquitableColBicoloring := fun S ↦
    ⟨alternatingSign S, fun _ hj ↦ alternatingSign_mem_of_mem hj, fun i ↦
      sum_alternatingSign_mem_of_ordConnected S (hI_ord i) (A_ℤ i) fun j _ ↦ by
        by_cases hj : j ∈ I i <;> simp [A_ℤ, hj]⟩
  have hmap : A_ℤ.map (Int.cast : ℤ → R) = A := by
    ext i j
    rcases hI_val i j with ⟨hj, hr⟩ | ⟨hj, hr⟩ <;> simp [A_ℤ, hj, hr]
  rw [← hmap]
  exact isTotallyUnimodular_of_int_equitableColBicoloring hcol

/-- **Consecutive-ones column total unimodularity theorem.** Over any commutative ring `R` and
linearly ordered row index type `m`, any matrix `A : Matrix m n R` every column of which satisfies
`Matrix.IsIntervalCol` is totally unimodular. -/
theorem isTotallyUnimodular_of_intervalCols {m n R : Type*} [LinearOrder m] [CommRing R]
    {A : Matrix m n R} (hA : ∀ j : n, IsIntervalCol (fun i ↦ A i j)) :
    A.IsTotallyUnimodular := by
  rw [← transpose_isTotallyUnimodular_iff]
  exact isTotallyUnimodular_of_intervalRows hA

end IntervalRows

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

/-- Concrete `3 × 3` upper-triangular `0-1` matrix on `Fin 3` with entries `1` for `i ≤ j` and `0`
for `j < i`. -/
def upperTriOnesFin3 : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j : Fin 3 ↦ if i ≤ j then 1 else 0

/-- Definitional unfolding of `Matrix.upperTriOnesFin3`. -/
lemma upperTriOnesFin3_def :
    upperTriOnesFin3 = of fun i j : Fin 3 ↦ if i ≤ j then 1 else 0 :=
  rfl

/-- Every row `i` of `Matrix.upperTriOnesFin3` is the consecutive-ones indicator of `Set.Ici i`. -/
theorem isIntervalRow_upperTriOnesFin3 (i : Fin 3) :
    IsIntervalRow (upperTriOnesFin3 i) :=
  isIntervalRow_ite_Ici i

/-- Positive witness on `Fin 3`: `Matrix.upperTriOnesFin3` is totally unimodular. -/
theorem isTotallyUnimodular_upperTriOnesFin3 :
    upperTriOnesFin3.IsTotallyUnimodular :=
  isTotallyUnimodular_of_intervalRows isIntervalRow_upperTriOnesFin3

/-- Positive witness on `Fin 3`: `Matrix.upperTriOnesFin3` admits equitable column bicolorings. -/
theorem hasEquitableColBicoloring_upperTriOnesFin3 :
    upperTriOnesFin3.HasEquitableColBicoloring :=
  (isTotallyUnimodular_iff_hasEquitableColBicoloring upperTriOnesFin3).mp
    isTotallyUnimodular_upperTriOnesFin3

/-- Concrete `3 × 3` cyclic non-consecutive `0-1` matrix `[[1, 1, 0], [0, 1, 1], [1, 0, 1]]` on
`Fin 3`. -/
def cyclicOnesFin3 : Matrix (Fin 3) (Fin 3) ℤ :=
  of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => 1
    | _, _ => 0

/-- Definitional unfolding of `Matrix.cyclicOnesFin3`. -/
lemma cyclicOnesFin3_def :
    cyclicOnesFin3 = of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => 1
      | _, _ => 0 :=
  rfl

/-- `Matrix.cyclicOnesFin3` has determinant `2`. -/
theorem det_cyclicOnesFin3 : cyclicOnesFin3.det = 2 := by
  rw [det_fin_three]; decide

/-- Row `2` of `Matrix.cyclicOnesFin3` (`(1, 0, 1)`) violates `Matrix.IsIntervalRow` on `Fin 3`
since `0 < 1 < 2` with endpoints equal to `1` and middle entry `0`. -/
theorem not_isIntervalRow_cyclicOnesFin3_two :
    ¬ IsIntervalRow (cyclicOnesFin3 2) := by
  rintro ⟨I, hI_ord, hI_val⟩
  have h0 : (0 : Fin 3) ∈ I :=
    (hI_val 0).elim And.left fun ⟨_, h⟩ ↦ by simp [cyclicOnesFin3] at h
  have h2 : (2 : Fin 3) ∈ I :=
    (hI_val 2).elim And.left fun ⟨_, h⟩ ↦ by simp [cyclicOnesFin3] at h
  have h1 : (1 : Fin 3) ∈ I := hI_ord.out h0 h2 ⟨by decide, by decide⟩
  rcases hI_val 1 with ⟨-, h1_eq⟩ | ⟨h1_not, -⟩
  · simp [cyclicOnesFin3] at h1_eq
  · exact h1_not h1

/-- Explicit obstruction to equitable column bicoloring of `Matrix.cyclicOnesFin3` on the full
column set `Finset.univ`: any three signs `σ 0, σ 1, σ 2 ∈ {-1, 1}` repeat on at least one of the
three pairs `{0, 1}`, `{1, 2}`, `{0, 2}`, producing a row sum in `{-2, 2}`. -/
theorem not_exists_equitableColBicoloring_univ_cyclicOnesFin3 :
    ¬ ∃ σ : Fin 3 → ℤ,
      (∀ j ∈ (Finset.univ : Finset (Fin 3)), σ j = 1 ∨ σ j = -1) ∧
      ∀ i : Fin 3,
        ∑ j ∈ (Finset.univ : Finset (Fin 3)), cyclicOnesFin3 i j * σ j ∈ ({-1, 0, 1} : Set ℤ) := by
  rintro ⟨σ, hσ_sign, hσ_sum⟩
  have hr0 := mem_neg_one_zero_one_iff.mp (hσ_sum 0)
  have hr1 := mem_neg_one_zero_one_iff.mp (hσ_sum 1)
  have hr2 := mem_neg_one_zero_one_iff.mp (hσ_sum 2)
  rw [Fin.sum_univ_three] at hr0 hr1 hr2
  simp only [cyclicOnesFin3, of_apply] at hr0 hr1 hr2
  rcases hσ_sign 0 (Finset.mem_univ 0) with s0 | s0 <;>
    rcases hσ_sign 1 (Finset.mem_univ 1) with s1 | s1 <;>
    rcases hσ_sign 2 (Finset.mem_univ 2) with s2 | s2 <;>
    omega

/-- Negative witness on `Fin 3`: `Matrix.cyclicOnesFin3` does not admit equitable column
bicolorings. -/
theorem not_hasEquitableColBicoloring_cyclicOnesFin3 :
    ¬ cyclicOnesFin3.HasEquitableColBicoloring :=
  fun h ↦ not_exists_equitableColBicoloring_univ_cyclicOnesFin3 (h Finset.univ)

/-- Negative witness on `Fin 3`: `Matrix.cyclicOnesFin3` is not totally unimodular. -/
theorem not_isTotallyUnimodular_cyclicOnesFin3 :
    ¬ cyclicOnesFin3.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff_hasEquitableColBicoloring]
  exact not_hasEquitableColBicoloring_cyclicOnesFin3

/-- Combined positive and negative separation witness on `3 × 3` integer `0-1` matrices for
`Matrix.IsIntervalRow`, `Matrix.HasEquitableColBicoloring`, and `Matrix.IsTotallyUnimodular`. -/
theorem exists_ghouilaHouri_intervalRow_separation :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ i, IsIntervalRow (A i)) ∧ A.HasEquitableColBicoloring ∧ A.IsTotallyUnimodular ∧
      ¬ (∀ i, IsIntervalRow (B i)) ∧ ¬ B.HasEquitableColBicoloring ∧ ¬ B.IsTotallyUnimodular :=
  ⟨upperTriOnesFin3, cyclicOnesFin3,
    isIntervalRow_upperTriOnesFin3,
    hasEquitableColBicoloring_upperTriOnesFin3,
    isTotallyUnimodular_upperTriOnesFin3,
    fun h ↦ not_isIntervalRow_cyclicOnesFin3_two (h 2),
    not_hasEquitableColBicoloring_cyclicOnesFin3,
    not_isTotallyUnimodular_cyclicOnesFin3⟩

end Witnesses

end Matrix
