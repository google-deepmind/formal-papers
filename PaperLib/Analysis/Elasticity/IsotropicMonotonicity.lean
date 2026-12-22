module

public import PaperLib.Analysis.Elasticity.IsotropicTensor
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Isotropic Tensor Monotonicity: Domains, Weak and Strict Equivalence

Dimension-generic domain geometry (`PosOrthant n` and `Sym++(n)`), permutation-monotone
coordinate inequalities, and the Hill–Ogden–Martin–Voss–Ghiba–Neff equivalence between weak and
strict Hilbert-space matrix monotonicity of `isotropicTensorFun f` / `symmTensorMap f` and
Euclidean vector monotonicity of `f` on `PosOrthant n`.

## Main declarations

- Domain geometry and permutation-monotone coordinates:
  `Elasticity.isOpen_posOrthant`, `Elasticity.convex_posOrthant`,
  `Elasticity.isOpen_selfAdjoint_posDef`, `Elasticity.convex_selfAdjoint_posDef`,
  `Elasticity.IsPermSymmVec.apply_le_of_isVectorMonotone`,
  `Elasticity.IsPermSymmVec.apply_lt_of_isStrictVectorMonotone`.
- Frobenius inner-product identities:
  `Elasticity.frobenius_inner_conj_orthogonal`, `Elasticity.frobenius_inner_diagonal`.
- Weak and strict Hilbert–vector monotonicity equivalence:
  `Elasticity.isHilbertMonotone_isotropicTensorFun_iff`,
  `Elasticity.isHilbertMonotone_symmTensorMap_iff`,
  `Elasticity.isStrictHilbertMonotone_isotropicTensorFun_iff`,
  `Elasticity.isStrictHilbertMonotone_symmTensorMap_iff`.

## References

* Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
  *The Biot stress -- right stretch relation for the compressible Neo-Hooke-Ciarlet-Geymonat
  model and Rivlin's cube problem*, arXiv:2408.03821 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Elasticity
noncomputable section

open Filter Function Matrix Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] Matrix.frobenius_normedStarGroup

local instance instContinuousSMulSelfAdjointMono {n : ℕ} :
    ContinuousSMul ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) where
  continuous_smul := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    exact continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)

/-! ### Matrix, Frobenius, and Doubly-Stochastic Helpers -/

private lemma diagonal_sub_mono {n : ℕ} (a b : Fin n → ℝ) :
    Matrix.diagonal a - Matrix.diagonal b = Matrix.diagonal (a - b) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Orthogonal invariance of the real Frobenius matrix inner product:
`⟪Qᵀ * A * Q, Qᵀ * B * Q⟫_ℝ = ⟪A, B⟫_ℝ` for `Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem frobenius_inner_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (A B : Matrix (Fin n) (Fin n) ℝ) :
    ⟪Qᵀ * A * Q, Qᵀ * B * Q⟫_ℝ = ⟪A, B⟫_ℝ := by
  have hQR : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hprod : (Qᵀ * A * Q)ᵀ * (Qᵀ * B * Q) = Qᵀ * (Aᵀ * B) * Q := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQR, Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hQR, Matrix.one_mul]

/-- Frobenius inner product of two diagonal real matrices equals the Euclidean dot product:
`⟪Matrix.diagonal u, Matrix.diagonal v⟫_ℝ = u ⬝ᵥ v`. -/
theorem frobenius_inner_diagonal {n : ℕ} (u v : Fin n → ℝ) :
    ⟪Matrix.diagonal u, Matrix.diagonal v⟫_ℝ = u ⬝ᵥ v := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma frobenius_inner_diagonal_conj {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    ⟪Matrix.diagonal u, P * Matrix.diagonal v * Pᵀ⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * u i * v j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma abel_step_decomp {m : ℕ} (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    a i = a 0 + ∑ k : Fin m, if k.castSucc < i then a k.succ - a k.castSucc else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsum : (∑ k : Fin m, if k.castSucc < j.succ then a k.succ - a k.castSucc else 0) =
        (∑ k : Fin m, if k.castSucc < j.castSucc then a k.succ - a k.castSucc else 0) +
          (a j.succ - a j.castSucc) := by
      have hterm : ∀ k : Fin m,
          (if k.castSucc < j.succ then a k.succ - a k.castSucc else 0) =
            (if k.castSucc < j.castSucc then a k.succ - a k.castSucc else 0) +
              (if k = j then a j.succ - a j.castSucc else 0) := fun k ↦ by
        rcases lt_trichotomy k j with hkj | rfl | hjk
        · have h1 : k.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hkj.le
          have h2 : k.castSucc < j.castSucc := hkj
          simp [h1, h2, hkj.ne]
        · have h1 : k.castSucc < k.succ := Fin.castSucc_lt_succ
          have h2 : ¬ k.castSucc < k.castSucc := lt_irrefl _
          simp [h1]
        · have h1 : ¬ k.castSucc < j.succ := by
            rw [Fin.castSucc_lt_succ_iff]; exact not_le_of_gt hjk
          have h2 : ¬ k.castSucc < j.castSucc := not_lt_of_ge hjk.le
          simp [h1, h2, hjk.ne']
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, ← add_assoc, ← ih]; ring

private lemma doubly_stochastic_indicator_le_left {m : ℕ} {B : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = 1) {k l : Fin m} (hlk : l ≤ k) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        B i j * (if k.castSucc < i then (1 : ℝ) else 0) *
          (if l.castSucc < j then (1 : ℝ) else 0)) ≤
      ∑ i : Fin (m + 1),
        (if k.castSucc < i then (1 : ℝ) else 0) * (if l.castSucc < i then (1 : ℝ) else 0) := by
  have hsub : ∀ i : Fin (m + 1),
      (if k.castSucc < i then (1 : ℝ) else 0) * (if l.castSucc < i then (1 : ℝ) else 0) =
        if k.castSucc < i then 1 else 0 := fun i ↦ by
    by_cases h1 : k.castSucc < i <;> by_cases h2 : l.castSucc < i
    · simp [h1, h2]
    · exact absurd (lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hlk) h1) h2
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hsub]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : k.castSucc < i
  · simp only [hi, ↓reduceIte, mul_one]
    calc (∑ j : Fin (m + 1), B i j * if l.castSucc < j then (1 : ℝ) else 0)
        ≤ ∑ j : Fin (m + 1), B i j * 1 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hB_nonneg i j)
      _ = 1 := by simp [hrow i]
  · simp [hi]

private lemma doubly_stochastic_indicator_le {m : ℕ} {B : Fin (m + 1) → Fin (m + 1) → ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = 1) (hcol : ∀ j, ∑ i, B i j = 1)
    (k l : Fin m) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        B i j * (if k.castSucc < i then (1 : ℝ) else 0) *
          (if l.castSucc < j then (1 : ℝ) else 0)) ≤
      ∑ i : Fin (m + 1),
        (if k.castSucc < i then (1 : ℝ) else 0) * (if l.castSucc < i then (1 : ℝ) else 0) := by
  rcases le_total l k with hlk | hkl
  · exact doubly_stochastic_indicator_le_left hB_nonneg hrow hlk
  · rw [Finset.sum_comm]
    have hsym := doubly_stochastic_indicator_le_left (B := fun j i ↦ B i j)
      (fun j i ↦ hB_nonneg i j) hcol hkl
    simpa only [mul_assoc, mul_comm (if k.castSucc < _ then (1 : ℝ) else 0)] using hsym

private lemma doubly_stochastic_expansion {m : ℕ} (B : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hrow : ∀ i, ∑ j, B i j = 1) (hcol : ∀ j, ∑ i, B i j = 1) (a b : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j * a i * b j) =
      (m + 1 : ℝ) * a 0 * b 0 +
        a 0 * ∑ l : Fin m, (b l.succ - b l.castSucc) *
          (∑ j : Fin (m + 1), if l.castSucc < j then (1 : ℝ) else 0) +
        b 0 * ∑ k : Fin m, (a k.succ - a k.castSucc) *
          (∑ i : Fin (m + 1), if k.castSucc < i then (1 : ℝ) else 0) +
        ∑ k : Fin m, ∑ l : Fin m, (a k.succ - a k.castSucc) * (b l.succ - b l.castSucc) *
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            B i j * (if k.castSucc < i then (1 : ℝ) else 0) *
              (if l.castSucc < j then (1 : ℝ) else 0)) := by
  let I : Fin m → Fin (m + 1) → ℝ := fun k i ↦ if k.castSucc < i then 1 else 0
  let δa : Fin m → ℝ := fun k ↦ a k.succ - a k.castSucc
  let δb : Fin m → ℝ := fun l ↦ b l.succ - b l.castSucc
  have ha_eq : ∀ i, a i = a 0 + ∑ k : Fin m, δa k * I k i := fun i ↦ by
    rw [abel_step_decomp a i]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [δa, I]; split_ifs <;> ring
  have hb_eq : ∀ j, b j = b 0 + ∑ l : Fin m, δb l * I l j := fun j ↦ by
    rw [abel_step_decomp b j]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [δb, I]; split_ifs <;> ring
  have hterm : ∀ i j : Fin (m + 1), B i j * a i * b j =
      (B i j * a 0 * b 0) + (∑ l : Fin m, B i j * a 0 * (δb l * I l j)) +
        (∑ k : Fin m, B i j * (δa k * I k i) * b 0) +
        (∑ k : Fin m, ∑ l : Fin m, B i j * (δa k * I k i) * (δb l * I l j)) := fun i j ↦ by
    rw [ha_eq i, hb_eq j]
    set S₁ := ∑ k : Fin m, δa k * I k i
    set S₂ := ∑ l : Fin m, δb l * I l j
    have hS1 : B i j * S₁ * b 0 = ∑ k : Fin m, B i j * (δa k * I k i) * b 0 := by
      simp only [S₁, Finset.mul_sum, Finset.sum_mul]
    have hS2 : B i j * a 0 * S₂ = ∑ l : Fin m, B i j * a 0 * (δb l * I l j) := by
      simp only [S₂, Finset.mul_sum]
    have hS12 : B i j * S₁ * S₂ =
        ∑ k : Fin m, ∑ l : Fin m, B i j * (δa k * I k i) * (δb l * I l j) := by
      have h1 : B i j * S₁ = ∑ k : Fin m, B i j * (δa k * I k i) := by
        simp only [S₁, Finset.mul_sum]
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [S₂, Finset.mul_sum]
    rw [← hS2, ← hS1, ← hS12]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j * a 0 * b 0) =
      (m + 1 : ℝ) * a 0 * b 0 := by
    have hs : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j = (m + 1 : ℝ) := by simp [hrow]
    calc ∑ i, ∑ j, B i j * a 0 * b 0 = (∑ i, ∑ j, B i j) * a 0 * b 0 := by
          simp_rw [Finset.sum_mul]
      _ = (m + 1 : ℝ) * a 0 * b 0 := by rw [hs]
  have hmarg : ∀ (M : Fin (m + 1) → Fin (m + 1) → ℝ) (hm : ∀ j, ∑ i, M i j = 1)
      (c : ℝ) (g : Fin m → ℝ) (J : Fin m → Fin (m + 1) → ℝ),
      (∑ j : Fin (m + 1), ∑ i : Fin (m + 1), ∑ k : Fin m, M i j * c * (g k * J k j)) =
        c * ∑ k : Fin m, g k * ∑ j : Fin (m + 1), J k j := fun M hm c g J ↦ by
    calc (∑ j, ∑ i, ∑ k, M i j * c * (g k * J k j))
        = ∑ j, ∑ k, ∑ i, M i j * c * (g k * J k j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ j, c * (g k * ((∑ i, M i j) * J k j)) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl
              fun j _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = c * ∑ k, g k * ∑ j, J k j := by
            simp_rw [hm, one_mul, ← Finset.mul_sum]
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin m, B i j * a 0 * (δb l * I l j)) =
      a 0 * ∑ l : Fin m, δb l * ∑ j : Fin (m + 1), I l j := by
    rw [Finset.sum_comm]; exact hmarg B hcol (a 0) δb I
  have h3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, B i j * (δa k * I k i) * b 0) =
      b 0 * ∑ k : Fin m, δa k * ∑ i : Fin (m + 1), I k i := by
    have hswap := hmarg (fun j i ↦ B i j) hrow (b 0) δa I
    simpa only [mul_assoc, mul_left_comm (b 0), mul_comm (b 0)] using hswap
  have h4 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin m, ∑ l : Fin m,
        B i j * (δa k * I k i) * (δb l * I l j)) =
      ∑ k : Fin m, ∑ l : Fin m, δa k * δb l *
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B i j * I k i * I l j) := by
    calc (∑ i, ∑ j, ∑ k, ∑ l, B i j * (δa k * I k i) * (δb l * I l j))
        = ∑ i, ∑ k, ∑ l, ∑ j, B i j * (δa k * I k i) * (δb l * I l j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, B i j * (δa k * I k i) * (δb l * I l j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [h1, h2, h3, h4]

private lemma doubly_stochastic_monotone_pairing_le {n : ℕ} {B : Fin n → Fin n → ℝ}
    (hB_nonneg : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = 1) (hcol : ∀ j, ∑ i, B i j = 1)
    {a b : Fin n → ℝ} (ha : Monotone a) (hb : Monotone b) :
    (∑ i : Fin n, ∑ j : Fin n, B i j * a i * b j) ≤ ∑ i : Fin n, a i * b i := by
  cases n with
  | zero => simp
  | succ m =>
    let Id : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦ if i = j then 1 else 0
    have hId_row : ∀ i, ∑ j, Id i j = 1 := fun i ↦ by simp [Id]
    have hId_col : ∀ j, ∑ i, Id i j = 1 := fun j ↦ by simp [Id]
    have hId_sum : (∑ i : Fin (m + 1), a i * b i) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), Id i j * a i * b j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Id]
    have hId_ind : ∀ k l : Fin m,
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          Id i j * (if k.castSucc < i then (1 : ℝ) else 0) *
            (if l.castSucc < j then (1 : ℝ) else 0)) =
          ∑ i : Fin (m + 1),
            (if k.castSucc < i then (1 : ℝ) else 0) * (if l.castSucc < i then (1 : ℝ) else 0) :=
      fun k l ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i]
        · simp [Id]
        · intro j _ hji; simp [Id, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hId_sum, doubly_stochastic_expansion B hrow hcol a b,
      doubly_stochastic_expansion Id hId_row hId_col a b]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)
    rw [hId_ind k l]
    have hda : 0 ≤ a k.succ - a k.castSucc :=
      sub_nonneg.mpr (ha (Fin.castSucc_lt_succ (i := k)).le)
    have hdb : 0 ≤ b l.succ - b l.castSucc :=
      sub_nonneg.mpr (hb (Fin.castSucc_lt_succ (i := l)).le)
    exact mul_le_mul_of_nonneg_left (doubly_stochastic_indicator_le hB_nonneg hrow hcol k l)
      (mul_nonneg hda hdb)

/-! ### Section 1: Domain Geometry and Permutation-Monotone Coordinates -/

section DomainsAndSymmetry

/-- The open positive orthant `PosOrthant n` is open in `Fin n → ℝ`. -/
theorem isOpen_posOrthant (n : ℕ) : IsOpen (PosOrthant n) := by
  have heq : PosOrthant n = ⋂ i : Fin n, (fun v : Fin n → ℝ ↦ v i) ⁻¹' Set.Ioi 0 := by
    ext v; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi, mem_posOrthant_iff]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The open positive orthant `PosOrthant n` is convex. -/
theorem convex_posOrthant (n : ℕ) : Convex ℝ (PosOrthant n) := by
  intro u hu v hv a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; simp [hab, hv i]
  · have hb_nonneg : 0 ≤ b * v i := mul_nonneg hb (hv i).le
    have ha_pos' : 0 < a * u i := mul_pos ha_pos (hu i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- The cone of positive-definite symmetric matrices in `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`
is open. -/
theorem isOpen_selfAdjoint_posDef (n : ℕ) :
    IsOpen {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef} := by
  by_cases hn : n = 0
  · subst hn
    have huniv : {U : selfAdjoint (Matrix (Fin 0) (Fin 0) ℝ) | U.val.PosDef} = Set.univ := by
      ext U; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      exact ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr U.property,
        fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    rw [huniv]; exact isOpen_univ
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [isOpen_iff_mem_nhds]
    intro U hU
    have hUH : U.val.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr U.property
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hUH.eigenvalues
    have hlamMin_pos : 0 < lamMin := by
      rw [Finset.lt_inf'_iff]; intro i _; exact hU.eigenvalues_pos i
    have hU_lower : ∀ x : Fin n → ℝ, lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (U.val *ᵥ x) := by
      intro x
      let Q : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
      have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
      have hQTQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
      have hspec : U.val = Qᵀ * Matrix.diagonal hUH.eigenvalues * Q :=
        spectral_decomp_real hUH
      have hquad : x ⬝ᵥ (U.val *ᵥ x) =
          ∑ i : Fin n, hUH.eigenvalues i * (Q *ᵥ x) i ^ 2 := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, Matrix.mulVec_diagonal, sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      have hnorm_Qx : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
        calc (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x)
            = (x ᵥ* Qᵀ) ⬝ᵥ (Q *ᵥ x) := by rw [← Matrix.vecMul_transpose]
          _ = x ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ x)) := (Matrix.dotProduct_mulVec x Qᵀ (Q *ᵥ x)).symm
          _ = x ⬝ᵥ ((Qᵀ * Q) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ x := by rw [hQTQ, Matrix.one_mulVec]
      rw [hquad, ← hnorm_Qx, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le hUH.eigenvalues (Finset.mem_univ i))
        (sq_nonneg _)
    have hcs : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
        |x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (x ⬝ᵥ x) := fun A x ↦ by
      have hsum_id : x ⬝ᵥ (A *ᵥ x) =
          ∑ p : Fin n × Fin n, A p.1 p.2 * (x p.1 * x p.2) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
      have hsq_norm : ‖A‖ ^ 2 = ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          ← Fintype.sum_prod_type']
        simp only [sq]
      have hsq_x : (x ⬝ᵥ x) ^ 2 = ∑ p : Fin n × Fin n, (x p.1 * x p.2) ^ 2 := by
        calc (x ⬝ᵥ x) ^ 2 = (∑ i : Fin n, x i ^ 2) * (∑ j : Fin n, x j ^ 2) := by
              simp only [dotProduct, sq]
          _ = ∑ i : Fin n, ∑ j : Fin n, (x i * x j) ^ 2 := by
              rw [Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ p : Fin n × Fin n, (x p.1 * x p.2) ^ 2 := by rw [← Fintype.sum_prod_type']
      have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p : Fin n × Fin n ↦ A p.1 p.2) (fun p : Fin n × Fin n ↦ x p.1 * x p.2)
      rw [← hsum_id, ← hsq_norm, ← hsq_x, ← mul_pow] at hcs_sq
      exact abs_le.mpr (abs_le_of_sq_le_sq' hcs_sq
        (mul_nonneg (norm_nonneg A) (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))))
    refine Filter.mem_of_superset
      ((continuous_subtypeVal.continuousAt (x := U)).preimage_mem_nhds
        (Metric.ball_mem_nhds U.val (half_pos hlamMin_pos))) fun V hV ↦ ?_
    rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr V.property, fun x hx ↦ ?_⟩
    have hx_dot : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hdiff_bound : |x ⬝ᵥ ((U.val - V.val) *ᵥ x)| ≤ (lamMin / 2) * (x ⬝ᵥ x) := by
      have hV_ball : dist V.val U.val < lamMin / 2 := Metric.mem_ball.mp hV
      have hdist : ‖U.val - V.val‖ < lamMin / 2 := by
        rwa [dist_eq_norm, norm_sub_rev] at hV_ball
      exact (hcs (U.val - V.val) x).trans
        (mul_le_mul_of_nonneg_right hdist.le hx_dot.le)
    have hid : x ⬝ᵥ (V.val *ᵥ x) = x ⬝ᵥ (U.val *ᵥ x) - x ⬝ᵥ ((U.val - V.val) *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel]
    have h1 := hU_lower x
    have h2 := (abs_le.mp hdiff_bound).2
    simp only [star_trivial]
    nlinarith

/-- The positive-definite cone in `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)` is convex. -/
theorem convex_selfAdjoint_posDef (n : ℕ) :
    Convex ℝ {U : selfAdjoint (Matrix (Fin n) (Fin n) ℝ) | U.val.PosDef} := by
  intro U hU V hV a b ha hb hab
  rw [Set.mem_ofPred_eq, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr (a • U + b • V).property, fun x hx ↦ ?_⟩
  have hU' := hU.dotProduct_mulVec_pos hx
  have hV' := hV.dotProduct_mulVec_pos hx
  simp only [star_trivial] at hU' hV' ⊢
  have hid : x ⬝ᵥ ((a • U + b • V).val *ᵥ x) =
      a * (x ⬝ᵥ (U.val *ᵥ x)) + b * (x ⬝ᵥ (V.val *ᵥ x)) := by
    change x ⬝ᵥ ((a • U.val + b • V.val) *ᵥ x) = _
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hid]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; simp [hab, hV']
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hU') (mul_nonneg hb hV'.le)

private lemma dot_swap_eq {n : ℕ} (w v : Fin n → ℝ) {i j : Fin n} (hne : i ≠ j) :
    (w ∘ Equiv.swap i j - w) ⬝ᵥ (v ∘ Equiv.swap i j - v) =
      2 * (w i - w j) * (v i - v j) := by
  have hterm : ∀ k : Fin n,
      (w (Equiv.swap i j k) - w k) * (v (Equiv.swap i j k) - v k) =
        if k = i then (w j - w i) * (v j - v i)
        else if k = j then (w i - w j) * (v i - v j)
        else 0 := fun k ↦ by
    rcases eq_or_ne k i with rfl | hki
    · simp
    · rcases eq_or_ne k j with rfl | hkj
      · simp [hne.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  simp only [dotProduct, Pi.sub_apply, Function.comp_apply]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
  simp only [↓reduceIte, hne.symm]
  have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
      (if x = i then (w j - w i) * (v j - v i)
       else if x = j then (w i - w j) * (v i - v j) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      simp [hx2.1, hx1.1]
  rw [hrest, add_zero]; ring

/-- A permutation-symmetric vector-monotone map on `PosOrthant n` preserves coordinate order:
`v i ≤ v j → f v i ≤ f v j` for `v ∈ PosOrthant n`. -/
theorem IsPermSymmVec.apply_le_of_isVectorMonotone {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) (hf_mono : IsVectorMonotone f)
    {v : Fin n → ℝ} (hv : v ∈ PosOrthant n) {i j : Fin n} (hij : v i ≤ v j) :
    f v i ≤ f v j := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · exact (hf_symm.apply_eq_of_eq hv heq).le
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hv_swap : v ∘ Equiv.swap i j ∈ PosOrthant n := fun k ↦ hv _
    have hdot := hf_mono hv_swap hv
    rw [hf_symm (Equiv.swap i j) v hv, dot_swap_eq (f v) v hne] at hdot
    nlinarith

/-- A permutation-symmetric strictly vector-monotone map on `PosOrthant n` preserves strict
coordinate order: `v i < v j → f v i < f v j` for `v ∈ PosOrthant n`. -/
theorem IsPermSymmVec.apply_lt_of_isStrictVectorMonotone {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf_symm : IsPermSymmVec f (PosOrthant n))
    (hf_strict : IsStrictVectorMonotone f) {v : Fin n → ℝ} (hv : v ∈ PosOrthant n)
    {i j : Fin n} (hij : v i < v j) : f v i < f v j := by
  have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hij
  have hv_swap : v ∘ Equiv.swap i j ∈ PosOrthant n := fun k ↦ hv _
  have hv_ne : v ∘ Equiv.swap i j ≠ v := fun heq ↦
    hij.ne' (by simpa using congrFun heq i)
  have hdot := hf_strict hv_swap hv hv_ne
  rw [hf_symm (Equiv.swap i j) v hv, dot_swap_eq (f v) v hne] at hdot
  nlinarith

end DomainsAndSymmetry

/-! ### Section 2: Weak and Strict Hilbert-Monotonicity Equivalence (Theorem 3.9) -/

section WeakAndStrictEquivalence

private lemma spectral_sorted_factorization {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ PosDefMatrix n) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ v ∈ PosOrthant n ∧ Monotone v ∧
        U = Qᵀ * Matrix.diagonal v * Q ∧
        isotropicTensorFun f U = Qᵀ * Matrix.diagonal (f v) * Q := by
  have hUH : U.IsHermitian := hU.isHermitian
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    orthogonal_transpose_mem hUH.eigenvectorUnitary.prop
  let σ : Equiv.Perm (Fin n) := Tuple.sort hUH.eigenvalues
  let Pσ : Matrix (Fin n) (Fin n) ℝ := Equiv.Perm.permMatrix ℝ σ
  have hPσ : Pσ ∈ Matrix.orthogonalGroup (Fin n) ℝ := Matrix.permMatrix_mem_orthogonalGroup ℝ σ
  have hPσ_L : Pσᵀ * Pσ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hPσ
  let Q : Matrix (Fin n) (Fin n) ℝ := Pσ * Q₀
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hPσ hQ₀
  let v : Fin n → ℝ := hUH.eigenvalues ∘ σ
  have hv_pos : v ∈ PosOrthant n := fun i ↦ hU.eigenvalues_pos (σ i)
  have hv_mono : Monotone v := Tuple.monotone_sort hUH.eigenvalues
  have hdiag_eq : Matrix.diagonal hUH.eigenvalues = Pσᵀ * Matrix.diagonal v * Pσ := by
    calc Matrix.diagonal hUH.eigenvalues
        = 1 * Matrix.diagonal hUH.eigenvalues * 1 := by simp
      _ = (Pσᵀ * Pσ) * Matrix.diagonal hUH.eigenvalues * (Pσᵀ * Pσ) := by rw [hPσ_L]
      _ = Pσᵀ * (Pσ * Matrix.diagonal hUH.eigenvalues * Pσᵀ) * Pσ := by
          simp only [Matrix.mul_assoc]
      _ = Pσᵀ * Matrix.diagonal v * Pσ := by
          rw [permMatrix_conj_diagonal hUH.eigenvalues σ]
  have hU_eq : U = Qᵀ * Matrix.diagonal v * Q := by
    calc U = Q₀ᵀ * Matrix.diagonal hUH.eigenvalues * Q₀ := spectral_decomp_real hUH
      _ = Q₀ᵀ * (Pσᵀ * Matrix.diagonal v * Pσ) * Q₀ := by rw [hdiag_eq]
      _ = Qᵀ * Matrix.diagonal v * Q := by
          dsimp [Q]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  refine ⟨Q, v, hQ, hv_pos, hv_mono, hU_eq, ?_⟩
  rw [hU_eq]
  exact isotropicTensorFun_conj_orthogonal_diagonal hf_symm (fun _ _ hv i ↦ hv _) hQ hv_pos

private lemma spectral_pair_inner_formula {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) {U₁ U₂ : Matrix (Fin n) (Fin n) ℝ}
    (hU₁ : U₁ ∈ PosDefMatrix n) (hU₂ : U₂ ∈ PosDefMatrix n) :
    ∃ (v₁ v₂ : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      P ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        v₁ ∈ PosOrthant n ∧ v₂ ∈ PosOrthant n ∧ Monotone v₁ ∧ Monotone v₂ ∧
        (U₁ = U₂ ↔ Pᵀ * Matrix.diagonal v₁ * P = Matrix.diagonal v₂) ∧
        ⟪isotropicTensorFun f U₁ - isotropicTensorFun f U₂, U₁ - U₂⟫_ℝ =
          (f v₁ ⬝ᵥ v₁ + f v₂ ⬝ᵥ v₂) -
            (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₁ i * v₂ j +
              ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₂ j * v₁ i) := by
  obtain ⟨Q₁, v₁, hQ₁, hv₁_pos, hv₁_mono, hU₁_eq, hΦ₁⟩ :=
    spectral_sorted_factorization hf_symm hU₁
  obtain ⟨Q₂, v₂, hQ₂, hv₂_pos, hv₂_mono, hU₂_eq, hΦ₂⟩ :=
    spectral_sorted_factorization hf_symm hU₂
  let P : Matrix (Fin n) (Fin n) ℝ := Q₁ * Q₂ᵀ
  have hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Submonoid.mul_mem _ hQ₁ (orthogonal_transpose_mem hQ₂)
  have hQ₂_R : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₂
  have hQ₂_L : Q₂ᵀ * Q₂ = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₂
  have hconj_eq : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      Q₁ * (Q₂ᵀ * A * Q₂) * Q₁ᵀ = P * A * Pᵀ := fun A ↦ by
    dsimp [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hU₁₂ : U₁ = U₂ ↔ Pᵀ * Matrix.diagonal v₁ * P = Matrix.diagonal v₂ := by
    rw [hU₁_eq, hU₂_eq]
    constructor
    · intro heq
      have h1 := congrArg (fun M ↦ Q₂ * M * Q₂ᵀ) heq
      have hL : Q₂ * (Q₁ᵀ * Matrix.diagonal v₁ * Q₁) * Q₂ᵀ = Pᵀ * Matrix.diagonal v₁ * P := by
        dsimp [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc]
      have hR : Q₂ * (Q₂ᵀ * Matrix.diagonal v₂ * Q₂) * Q₂ᵀ = Matrix.diagonal v₂ := by
        calc Q₂ * (Q₂ᵀ * Matrix.diagonal v₂ * Q₂) * Q₂ᵀ =
              (Q₂ * Q₂ᵀ) * Matrix.diagonal v₂ * (Q₂ * Q₂ᵀ) := by simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal v₂ := by rw [hQ₂_R, Matrix.one_mul, Matrix.mul_one]
      rwa [hL, hR] at h1
    · intro heq
      have h1 := congrArg (fun M ↦ Q₂ᵀ * M * Q₂) heq
      have hid : Q₂ᵀ * (Pᵀ * Matrix.diagonal v₁ * P) * Q₂ = Q₁ᵀ * Matrix.diagonal v₁ * Q₁ := by
        dsimp [P]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc Q₂ᵀ * (Q₂ * Q₁ᵀ * Matrix.diagonal v₁ * (Q₁ * Q₂ᵀ)) * Q₂
            = (Q₂ᵀ * Q₂) * (Q₁ᵀ * Matrix.diagonal v₁ * Q₁) * (Q₂ᵀ * Q₂) := by
                simp only [Matrix.mul_assoc]
          _ = Q₁ᵀ * Matrix.diagonal v₁ * Q₁ := by rw [hQ₂_L, Matrix.one_mul, Matrix.mul_one]
      exact hid.symm.trans h1
  refine ⟨v₁, v₂, P, hP, hv₁_pos, hv₂_pos, hv₁_mono, hv₂_mono, hU₁₂, ?_⟩
  have h11 : ⟪isotropicTensorFun f U₁, U₁⟫_ℝ = f v₁ ⬝ᵥ v₁ := by
    rw [hΦ₁, hU₁_eq, frobenius_inner_conj_orthogonal hQ₁, frobenius_inner_diagonal]
  have h22 : ⟪isotropicTensorFun f U₂, U₂⟫_ℝ = f v₂ ⬝ᵥ v₂ := by
    rw [hΦ₂, hU₂_eq, frobenius_inner_conj_orthogonal hQ₂, frobenius_inner_diagonal]
  have hcross : ∀ (a b : Fin n → ℝ),
      ⟪Q₁ᵀ * Matrix.diagonal a * Q₁, Q₂ᵀ * Matrix.diagonal b * Q₂⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * a i * b j := fun a b ↦ by
    calc ⟪Q₁ᵀ * Matrix.diagonal a * Q₁, Q₂ᵀ * Matrix.diagonal b * Q₂⟫_ℝ
        = ⟪Q₁ᵀ * Matrix.diagonal a * Q₁,
            Q₁ᵀ * (Q₁ * (Q₂ᵀ * Matrix.diagonal b * Q₂) * Q₁ᵀ) * Q₁⟫_ℝ := by
          congr 1
          calc Q₂ᵀ * Matrix.diagonal b * Q₂ =
                (Q₁ᵀ * Q₁) * (Q₂ᵀ * Matrix.diagonal b * Q₂) * (Q₁ᵀ * Q₁) := by
                  rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hQ₁, Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = ⟪Matrix.diagonal a, P * Matrix.diagonal b * Pᵀ⟫_ℝ := by
          rw [hconj_eq, frobenius_inner_conj_orthogonal hQ₁]
      _ = ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * a i * b j :=
          frobenius_inner_diagonal_conj P a b
  have h12 : ⟪isotropicTensorFun f U₁, U₂⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₁ i * v₂ j := by
    rw [hΦ₁, hU₂_eq]; exact hcross (f v₁) v₂
  have h21 : ⟪isotropicTensorFun f U₂, U₁⟫_ℝ =
      ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₂ j * v₁ i := by
    rw [real_inner_comm, hU₁_eq, hΦ₂, hcross v₁ (f v₂)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h22, h12, h21]
  ring

private lemma orthogonal_sq_row_col_sums {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (∀ i j, 0 ≤ (P i j) ^ 2) ∧ (∀ i, ∑ j, (P i j) ^ 2 = 1) ∧ (∀ j, ∑ i, (P i j) ^ 2 = 1) := by
  have hPR : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hP
  have hPL : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hP
  refine ⟨fun i j ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h := congrFun (congrFun hPR i) i
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h
  · have h := congrFun (congrFun hPL j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] using h

private lemma spectral_pair_monotone_lower {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) (hf_mon : IsVectorMonotone f)
    {v₁ v₂ : Fin n → ℝ} (hv₁_pos : v₁ ∈ PosOrthant n) (hv₂_pos : v₂ ∈ PosOrthant n)
    (hv₁_mono : Monotone v₁) (hv₂_mono : Monotone v₂)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂) ≤
      (f v₁ ⬝ᵥ v₁ + f v₂ ⬝ᵥ v₂) -
        (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₁ i * v₂ j +
          ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₂ j * v₁ i) := by
  obtain ⟨hB_nn, hrow, hcol⟩ := orthogonal_sq_row_col_sums hP
  have hfv₁_mono : Monotone (f v₁) := fun i j hij ↦
    hf_symm.apply_le_of_isVectorMonotone hf_mon hv₁_pos (hv₁_mono hij)
  have hfv₂_mono : Monotone (f v₂) := fun i j hij ↦
    hf_symm.apply_le_of_isVectorMonotone hf_mon hv₂_pos (hv₂_mono hij)
  have h1 := doubly_stochastic_monotone_pairing_le hB_nn hrow hcol hfv₁_mono hv₂_mono
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₂ j * v₁ i) ≤
      ∑ i : Fin n, f v₂ i * v₁ i := by
    rw [Finset.sum_comm]
    simpa only [mul_assoc] using doubly_stochastic_monotone_pairing_le (B := fun j i ↦ (P i j) ^ 2)
      (fun j i ↦ hB_nn i j) hcol hrow hfv₂_mono hv₁_mono
  have hvec_exp : (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂) =
      (f v₁ ⬝ᵥ v₁ + f v₂ ⬝ᵥ v₂) - (∑ i, f v₁ i * v₂ i + ∑ i, f v₂ i * v₁ i) := by
    simp only [dotProduct, Pi.sub_apply]; ring_nf
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  linarith

private lemma diagonal_inner_isotropicTensorFun {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : v₁ ∈ PosOrthant n) (hv₂ : v₂ ∈ PosOrthant n) :
    ⟪isotropicTensorFun f (Matrix.diagonal v₁) - isotropicTensorFun f (Matrix.diagonal v₂),
        Matrix.diagonal v₁ - Matrix.diagonal v₂⟫_ℝ = (f v₁ - f v₂) ⬝ᵥ (v₁ - v₂) := by
  rw [isotropicTensorFun_diagonal hf_symm (fun _ _ hv i ↦ hv _) hv₁,
    isotropicTensorFun_diagonal hf_symm (fun _ _ hv i ↦ hv _) hv₂,
    diagonal_sub_mono, diagonal_sub_mono, frobenius_inner_diagonal]

/-- **Theorem 3.9 (Weak Hilbert-monotonicity equivalence)**: a permutation-symmetric vector map
`f` on `PosOrthant n` induces a Hilbert-monotone isotropic tensor map `isotropicTensorFun f` on
`PosDefMatrix n` if and only if `f` is vector-monotone on `PosOrthant n`. -/
theorem isHilbertMonotone_isotropicTensorFun_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) :
    IsHilbertMonotone (isotropicTensorFun f) ↔ IsVectorMonotone f := by
  constructor
  · intro hmon v₁ v₂ hv₁ hv₂
    have h0 := hmon (Matrix.posDef_diagonal_iff.mpr hv₁) (Matrix.posDef_diagonal_iff.mpr hv₂)
    rwa [diagonal_inner_isotropicTensorFun hf_symm hv₁ hv₂] at h0
  · intro hf_mon U₁ U₂ hU₁ hU₂
    obtain ⟨v₁, v₂, P, hP, hv₁_pos, hv₂_pos, hv₁_mono, hv₂_mono, _, hid⟩ :=
      spectral_pair_inner_formula hf_symm hU₁ hU₂
    rw [hid]
    exact (hf_mon hv₁_pos hv₂_pos).trans
      (spectral_pair_monotone_lower hf_symm hf_mon hv₁_pos hv₂_pos hv₁_mono hv₂_mono hP)

/-- **Weak Hilbert-monotonicity equivalence on `selfAdjoint`**: `symmTensorMap f` is
Hilbert-monotone on `{U : selfAdjoint _ | U.val.PosDef}` iff `IsVectorMonotone f`. -/
theorem isHilbertMonotone_symmTensorMap_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) :
    (∀ ⦃U₁ U₂ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, U₁.val.PosDef → U₂.val.PosDef →
        0 ≤ ⟪(symmTensorMap f U₁ - symmTensorMap f U₂).val, U₁.val - U₂.val⟫_ℝ) ↔
      IsVectorMonotone f := by
  rw [← isHilbertMonotone_isotropicTensorFun_iff hf_symm]
  constructor
  · intro h U₁ U₂ h₁ h₂
    exact h (U₁ := ⟨U₁, Matrix.isHermitian_iff_isSelfAdjoint.mp h₁.isHermitian⟩)
      (U₂ := ⟨U₂, Matrix.isHermitian_iff_isSelfAdjoint.mp h₂.isHermitian⟩) h₁ h₂
  · intro h U₁ U₂ h₁ h₂; exact h h₁ h₂

/-- **Theorem 3.9 (Strict Hilbert-monotonicity equivalence)**: a permutation-symmetric vector map
`f` on `PosOrthant n` induces a strictly Hilbert-monotone isotropic tensor map
`isotropicTensorFun f` on `PosDefMatrix n` if and only if `f` is strictly vector-monotone on
`PosOrthant n`. -/
theorem isStrictHilbertMonotone_isotropicTensorFun_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) :
    IsStrictHilbertMonotone (isotropicTensorFun f) ↔ IsStrictVectorMonotone f := by
  constructor
  · intro hstrict v₁ v₂ hv₁ hv₂ hne
    have hDne : Matrix.diagonal v₁ ≠ Matrix.diagonal v₂ := fun heq ↦
      hne (funext fun i ↦ by simpa using congrFun (congrFun heq i) i)
    have h0 := hstrict (Matrix.posDef_diagonal_iff.mpr hv₁)
      (Matrix.posDef_diagonal_iff.mpr hv₂) hDne
    rwa [diagonal_inner_isotropicTensorFun hf_symm hv₁ hv₂] at h0
  · intro hf_strict U₁ U₂ hU₁ hU₂ hUne
    have hf_mon : IsVectorMonotone f := hf_strict.isVectorMonotone
    obtain ⟨v₁, v₂, P, hP, hv₁_pos, hv₂_pos, hv₁_mono, hv₂_mono, hU_iff, hid⟩ :=
      spectral_pair_inner_formula hf_symm hU₁ hU₂
    obtain ⟨hB_nn, hrow, hcol⟩ := orthogonal_sq_row_col_sums hP
    by_cases hv_eq : v₁ = v₂
    · subst hv_eq
      have hcomm_ne : Pᵀ * Matrix.diagonal v₁ * P ≠ Matrix.diagonal v₁ := fun heq ↦
        hUne (hU_iff.mpr heq)
      have hsum_id : ⟪isotropicTensorFun f U₁ - isotropicTensorFun f U₂, U₁ - U₂⟫_ℝ =
          ∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * (f v₁ i - f v₁ j) * (v₁ i - v₁ j) := by
        rw [hid]
        have hS1 : (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₁ i * v₁ i) = f v₁ ⬝ᵥ v₁ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show (∑ j : Fin n, (P i j) ^ 2 * f v₁ i * v₁ i) =
                (∑ j : Fin n, (P i j) ^ 2) * (f v₁ i * v₁ i) by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring,
              hrow i, one_mul]
        have hS2 : (∑ i : Fin n, ∑ j : Fin n, (P i j) ^ 2 * f v₁ j * v₁ j) = f v₁ ⬝ᵥ v₁ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show (∑ i : Fin n, (P i j) ^ 2 * f v₁ j * v₁ j) =
              (∑ i : Fin n, (P i j) ^ 2) * (f v₁ j * v₁ j) by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring,
            hcol j, one_mul]
        calc f v₁ ⬝ᵥ v₁ + f v₁ ⬝ᵥ v₁ -
              (∑ i, ∑ j, (P i j) ^ 2 * f v₁ i * v₁ j +
                ∑ i, ∑ j, (P i j) ^ 2 * f v₁ j * v₁ i)
            = (∑ i, ∑ j, (P i j) ^ 2 * f v₁ i * v₁ i) +
                (∑ i, ∑ j, (P i j) ^ 2 * f v₁ j * v₁ j) -
                (∑ i, ∑ j, (P i j) ^ 2 * f v₁ i * v₁ j +
                  ∑ i, ∑ j, (P i j) ^ 2 * f v₁ j * v₁ i) := by rw [hS1, hS2]
          _ = ∑ i, ∑ j, (P i j) ^ 2 * (f v₁ i - f v₁ j) * (v₁ i - v₁ j) := by
              simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
      have hterm_nn : ∀ i j : Fin n,
          0 ≤ (P i j) ^ 2 * (f v₁ i - f v₁ j) * (v₁ i - v₁ j) := fun i j ↦ by
        rcases le_total (v₁ i) (v₁ j) with hij | hji
        · have hfij := hf_symm.apply_le_of_isVectorMonotone hf_mon hv₁_pos hij
          rw [mul_assoc]; exact mul_nonneg (hB_nn i j) (by nlinarith)
        · have hfji := hf_symm.apply_le_of_isVectorMonotone hf_mon hv₁_pos hji
          rw [mul_assoc]; exact mul_nonneg (hB_nn i j) (by nlinarith)
      have hex_pair : ∃ i j : Fin n, P i j ≠ 0 ∧ v₁ i ≠ v₁ j := by
        by_contra hall; push Not at hall; apply hcomm_ne
        have hcomm : Matrix.diagonal v₁ * P = P * Matrix.diagonal v₁ := by
          ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
          by_cases hP0 : P i j = 0
          · simp [hP0]
          · rw [hall i j hP0, mul_comm]
        calc Pᵀ * Matrix.diagonal v₁ * P = Pᵀ * (P * Matrix.diagonal v₁) := by
              rw [Matrix.mul_assoc, ← hcomm]
          _ = (Pᵀ * P) * Matrix.diagonal v₁ := by rw [← Matrix.mul_assoc]
          _ = Matrix.diagonal v₁ := by
              rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hP, Matrix.one_mul]
      obtain ⟨i₀, j₀, hP₀, hv_ne⟩ := hex_pair
      have hterm_pos : 0 < (P i₀ j₀) ^ 2 * (f v₁ i₀ - f v₁ j₀) * (v₁ i₀ - v₁ j₀) := by
        have hfv_pos : 0 < (f v₁ i₀ - f v₁ j₀) * (v₁ i₀ - v₁ j₀) := by
          rcases lt_or_gt_of_ne hv_ne with hlt | hgt
          · have hflt := hf_symm.apply_lt_of_isStrictVectorMonotone hf_strict hv₁_pos hlt
            nlinarith
          · have hfgt := hf_symm.apply_lt_of_isStrictVectorMonotone hf_strict hv₁_pos hgt
            nlinarith
        rw [mul_assoc]; exact mul_pos (sq_pos_of_ne_zero hP₀) hfv_pos
      rw [hsum_id]
      exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ hterm_nn i₀ j)
          ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩⟩
    · rw [hid]
      exact (hf_strict hv₁_pos hv₂_pos hv_eq).trans_le
        (spectral_pair_monotone_lower hf_symm hf_mon hv₁_pos hv₂_pos hv₁_mono hv₂_mono hP)

/-- **Strict Hilbert-monotonicity equivalence on `selfAdjoint`**: `symmTensorMap f` is strictly
Hilbert-monotone on `{U : selfAdjoint _ | U.val.PosDef}` iff `IsStrictVectorMonotone f`. -/
theorem isStrictHilbertMonotone_symmTensorMap_iff {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf_symm : IsPermSymmVec f (PosOrthant n)) :
    (∀ ⦃U₁ U₂ : selfAdjoint (Matrix (Fin n) (Fin n) ℝ)⦄, U₁.val.PosDef → U₂.val.PosDef →
        U₁ ≠ U₂ → 0 < ⟪(symmTensorMap f U₁ - symmTensorMap f U₂).val, U₁.val - U₂.val⟫_ℝ) ↔
      IsStrictVectorMonotone f := by
  rw [← isStrictHilbertMonotone_isotropicTensorFun_iff hf_symm]
  constructor
  · intro h U₁ U₂ h₁ h₂ hne
    exact h (U₁ := ⟨U₁, Matrix.isHermitian_iff_isSelfAdjoint.mp h₁.isHermitian⟩)
      (U₂ := ⟨U₂, Matrix.isHermitian_iff_isSelfAdjoint.mp h₂.isHermitian⟩) h₁ h₂
      (fun heq ↦ hne (congrArg Subtype.val heq))
  · intro h U₁ U₂ h₁ h₂ hne
    exact h h₁ h₂ (fun heq ↦ hne (Subtype.ext heq))

end WeakAndStrictEquivalence

end
end Elasticity
