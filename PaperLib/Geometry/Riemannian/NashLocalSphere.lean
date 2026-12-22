/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
import PaperLib.Geometry.Riemannian.NashFreeMap
import PaperLib.Geometry.Riemannian.NashGuntherSolve
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Sym.Card

/-!
# Local Spherical Isometric Embeddings via Günther's Method

This file combines the free spherical base map (`exists_free_spherical_base`), Günther's spherical
elliptic perturbation solver (`exists_gunther_spherical_perturbation`), and high-frequency rank-one
spirals to construct local smooth spherical isometric embeddings of any Riemannian metric close to
the reference metric `nashBaseMetric n` on the unit ball of `ℝⁿ` into a prescribed small spherical
cap of radius `R` in `ℝ^(nashLocalDim n)`.

## Main declarations

* `nashBaseMetric`: the canonical symmetric positive-definite reference metric
  `g₀(i, j) = if i = j then n else 1` on `ℝⁿ`.
* `nashLocalDim`: the local ambient dimension `n * (3 * n + 11) / 2`, satisfying
  `(n + 1) * nashLocalDim n = nashEmbeddingDim n` for `n ≥ 1`.
* `exists_local_spherical_isometric_embedding`: produces a globally smooth map
  `f : ℝⁿ → ℝ^(nashLocalDim n)` landing on the sphere of radius `R` inside a prescribed spherical
  cap of radius `δ_cap` around the last coordinate basis vector, bi-Lipschitz on
  `Metric.closedBall 0 (1 / 2)`, and realizing the prescribed metric `g` exactly on
  `Metric.closedBall 0 (1 / 2)`.
-/

public section

noncomputable section

namespace TauCeti

open Filter Metric Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Real

/-! ### Reference Metric and Local Ambient Dimension -/

/-- Canonical positive-definite symmetric reference metric on `ℝⁿ`: `n` on the diagonal and `1`
off the diagonal, so that every rank-one decomposition coefficient equals `1`. -/
@[expose] def nashBaseMetric (n : ℕ) (i j : Fin n) : ℝ :=
  if i = j then (n : ℝ) else 1

@[simp]
theorem nashBaseMetric_apply (n : ℕ) (i j : Fin n) :
    nashBaseMetric n i j = if i = j then (n : ℝ) else 1 := rfl

theorem nashBaseMetric_symm (n : ℕ) (i j : Fin n) :
    nashBaseMetric n i j = nashBaseMetric n j i := by
  simp only [nashBaseMetric_apply, eq_comm]

/-- Local spherical embedding ambient dimension `n * (3 * n + 11) / 2` for each color class in
Nash's smooth isometric embedding theorem. -/
@[expose] def nashLocalDim (n : ℕ) : ℕ :=
  n * (3 * n + 11) / 2

theorem nashLocalDim_def (n : ℕ) :
    nashLocalDim n = n * (3 * n + 11) / 2 := rfl

theorem nashLocalDim_pos {n : ℕ} (hn : 1 ≤ n) : 0 < nashLocalDim n := by
  rw [nashLocalDim_def]
  have h14 : 14 ≤ n * (3 * n + 11) := by nlinarith
  omega

theorem two_le_nashLocalDim {n : ℕ} (hn : 1 ≤ n) : 2 ≤ nashLocalDim n := by
  rw [nashLocalDim_def]
  have h14 : 14 ≤ n * (3 * n + 11) := by nlinarith
  omega

private theorem even_mul_three_mul_add_eleven (n : ℕ) : Even (n * (3 * n + 11)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 11), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 7), by ring⟩

theorem nashLocalDim_mul_succ {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) * nashLocalDim n = nashEmbeddingDim n := by
  rw [nashLocalDim_def, nashEmbeddingDim_def]
  obtain ⟨m, hm⟩ := even_mul_three_mul_add_eleven n
  have hdiv1 : n * (3 * n + 11) / 2 = m := by omega
  have hmul : n * (n + 1) * (3 * n + 11) = (n + 1) * m + (n + 1) * m := by
    calc n * (n + 1) * (3 * n + 11)
        = (n + 1) * (n * (3 * n + 11)) := by ring
      _ = (n + 1) * (m + m) := by rw [hm]
      _ = (n + 1) * m + (n + 1) * m := by ring
  have hdiv2 : n * (n + 1) * (3 * n + 11) / 2 = (n + 1) * m := by omega
  have hm_pos : 1 ≤ (n + 1) * m := by
    have h14 : 14 ≤ n * (3 * n + 11) := by nlinarith
    have : 7 ≤ m := by omega
    nlinarith
  rw [hdiv1, hdiv2, max_eq_right hm_pos]

/-! ### Rank-One Decomposition Over `Sym2 (Fin n)` -/

section RankOneDecomp

/-- Rank-one direction vector associated to an unordered pair `s ∈ Sym2 (Fin n)`:
`e_p` for diagonal pairs `s(p, p)` and `e_p + e_q` for off-diagonal pairs `s(p, q)`. -/
private def rankOneVec {n : ℕ} (s : Sym2 (Fin n)) (i : Fin n) : ℝ :=
  Sym2.lift ⟨fun p q ↦ if p = q then (if i = p then 1 else 0)
    else (if i = p then 1 else 0) + (if i = q then 1 else 0),
    fun p q ↦ by
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq, Ne.symm hpq, add_comm]⟩ s

private theorem rankOneVec_diag {n : ℕ} (p i : Fin n) :
    rankOneVec s(p, p) i = if i = p then 1 else 0 := by
  simp [rankOneVec]

private theorem rankOneVec_off {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (i : Fin n) :
    rankOneVec s(p, q) i = (if i = p then 1 else 0) + (if i = q then 1 else 0) := by
  simp [rankOneVec, hpq]

private theorem rankOneVec_eq_zero_of_notMem {n : ℕ} {s : Sym2 (Fin n)} {i : Fin n}
    (hi : i ∉ s) : rankOneVec s i = 0 := by
  induction s using Sym2.ind with
  | _ p q =>
    have hip : i ≠ p := fun h ↦ hi (h ▸ Sym2.mem_mk_left p q)
    have hiq : i ≠ q := fun h ↦ hi (h ▸ Sym2.mem_mk_right p q)
    by_cases hpq : p = q
    · subst hpq; simp [rankOneVec_diag, hip]
    · simp [rankOneVec_off hpq, hip, hiq]

/-- Symmetrized rank-one decomposition coefficient of a matrix `M : Fin n → Fin n → ℝ` on
`s ∈ Sym2 (Fin n)`. For symmetric `M`, `rankOneCoeff M s(p, q) = M p q` when `p ≠ q` and
`rankOneCoeff M s(p, p) = M p p - ∑ r ≠ p, M p r`. -/
private def rankOneCoeff {n : ℕ} (M : Fin n → Fin n → ℝ) (s : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun p q ↦
    if p = q then M p p - ∑ r ∈ Finset.univ.erase p, (M p r + M r p) / 2
    else (M p q + M q p) / 2,
    fun p q ↦ by
      by_cases hpq : p = q
      · subst hpq; rfl
      · simp [hpq, Ne.symm hpq, add_comm]⟩ s

private theorem rankOneCoeff_diag_of_symm {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ i j, M i j = M j i) (p : Fin n) :
    rankOneCoeff M s(p, p) = M p p - ∑ r ∈ Finset.univ.erase p, M p r := by
  simp only [rankOneCoeff, Sym2.lift_mk, ↓reduceIte]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hM r p]; ring

private theorem rankOneCoeff_off_of_symm {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ i j, M i j = M j i) {p q : Fin n} (hpq : p ≠ q) :
    rankOneCoeff M s(p, q) = M p q := by
  simp only [rankOneCoeff, Sym2.lift_mk, hpq, ↓reduceIte]
  rw [hM q p]; ring

private theorem sum_rankOneCoeff_mul_rankOneVec {n : ℕ} {M : Fin n → Fin n → ℝ}
    (hM : ∀ i j, M i j = M j i) (i j : Fin n) :
    ∑ s : Sym2 (Fin n), rankOneCoeff M s * (rankOneVec s i * rankOneVec s j) = M i j := by
  by_cases hij : i = j
  · subst hij
    let img : Finset (Sym2 (Fin n)) := Finset.univ.image (fun r : Fin n ↦ s(i, r))
    have hsub : ∑ s : Sym2 (Fin n),
        rankOneCoeff M s * (rankOneVec s i * rankOneVec s i) =
        ∑ s ∈ img, rankOneCoeff M s * (rankOneVec s i * rankOneVec s i) := by
      refine (Finset.sum_subset (Finset.subset_univ img) fun s _ hs ↦ ?_).symm
      have hi : i ∉ s := by
        intro hmem
        refine hs (Finset.mem_image.mpr ?_)
        induction s using Sym2.ind with
        | _ p q =>
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨q, Finset.mem_univ q, rfl⟩
          · exact ⟨p, Finset.mem_univ p, Sym2.eq_swap⟩
      rw [rankOneVec_eq_zero_of_notMem hi]; ring
    rw [hsub, Finset.sum_image]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : rankOneCoeff M s(i, i) * (rankOneVec s(i, i) i * rankOneVec s(i, i) i) =
          M i i - ∑ r ∈ Finset.univ.erase i, M i r := by
        rw [rankOneCoeff_diag_of_symm hM i, rankOneVec_diag]; simp
      have hoff : ∑ r ∈ Finset.univ.erase i,
          rankOneCoeff M s(i, r) * (rankOneVec s(i, r) i * rankOneVec s(i, r) i) =
          ∑ r ∈ Finset.univ.erase i, M i r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hir : i ≠ r := (Finset.mem_erase.mp hr).1.symm
        rw [rankOneCoeff_off_of_symm hM hir, rankOneVec_off hir]; simp [hir]
      rw [hdiag, hoff]; ring
    · intro r₁ _ r₂ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exact h2.trans h1
  · rw [Finset.sum_eq_single s(i, j)]
    · rw [rankOneCoeff_off_of_symm hM hij, rankOneVec_off hij, rankOneVec_off hij]
      simp [hij, Ne.symm hij]
    · intro s _ hs
      induction s using Sym2.ind with
      | _ p q =>
        by_cases hpq : p = q
        · subst hpq
          rw [rankOneVec_diag, rankOneVec_diag]
          by_cases hip : i = p
          · subst hip; simp [Ne.symm hij]
          · simp [hip]
        · have hnot : ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := fun h ↦
            hs (Sym2.eq_iff.mpr h)
          rw [rankOneVec_off hpq, rankOneVec_off hpq]
          by_cases hip : i = p
          · subst hip
            have hjq : j ≠ q := fun h ↦ hnot (Or.inl ⟨rfl, h.symm⟩)
            simp [Ne.symm hij, hjq]
          · by_cases hiq : i = q
            · subst hiq
              have hjp : j ≠ p := fun h ↦ hnot (Or.inr ⟨h.symm, rfl⟩)
              simp [hjp, Ne.symm hij]
            · simp [hip, hiq]
    · simp

private theorem rankOneCoeff_bounds {n : ℕ} (hn : 1 ≤ n) {M : Fin n → Fin n → ℝ}
    (hM : ∀ i j, M i j = M j i)
    (hclose : ∀ i j, |M i j - nashBaseMetric n i j| ≤ 1 / (2 * (n : ℝ)))
    (s : Sym2 (Fin n)) :
    1 / 2 ≤ rankOneCoeff M s ∧ rankOneCoeff M s ≤ 3 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  induction s using Sym2.ind with
  | _ p q =>
    by_cases hpq : p = q
    · subst hpq
      rw [rankOneCoeff_diag_of_symm hM p]
      have hcard : ((Finset.univ.erase p).card : ℝ) = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub hn, Nat.cast_one]
      have hdecomp : M p p - (∑ r ∈ Finset.univ.erase p, M p r) - 1 =
          (M p p - (n : ℝ)) - ∑ r ∈ Finset.univ.erase p, (M p r - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; ring
      have habs : |M p p - (∑ r ∈ Finset.univ.erase p, M p r) - 1| ≤ 1 / 2 := by
        rw [hdecomp]
        have h1 : |M p p - (n : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
          simpa [nashBaseMetric_apply] using hclose p p
        have h2 : |∑ r ∈ Finset.univ.erase p, (M p r - 1)| ≤
            ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) := by
          calc |∑ r ∈ Finset.univ.erase p, (M p r - 1)|
              ≤ ∑ r ∈ Finset.univ.erase p, |M p r - 1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _r ∈ Finset.univ.erase p, (1 / (2 * (n : ℝ))) := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hpr : p ≠ r := (Finset.mem_erase.mp hr).1.symm
              simpa [nashBaseMetric_apply, hpr] using hclose p r
            _ = ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have htri : |(M p p - (n : ℝ)) - ∑ r ∈ Finset.univ.erase p, (M p r - 1)| ≤
            |M p p - (n : ℝ)| + |∑ r ∈ Finset.univ.erase p, (M p r - 1)| := abs_sub _ _
        have hsum : 1 / (2 * (n : ℝ)) + ((n : ℝ) - 1) * (1 / (2 * (n : ℝ))) = 1 / 2 := by
          field_simp [hn_pos.ne']; ring
        linarith
      rw [abs_le] at habs
      constructor <;> linarith
    · rw [rankOneCoeff_off_of_symm hM hpq]
      have h1 : |M p q - 1| ≤ 1 / 2 := by
        have := hclose p q
        simp only [nashBaseMetric_apply, hpq, ↓reduceIte] at this
        exact this.trans h1n
      rw [abs_le] at h1
      constructor <;> linarith

private theorem contDiff_rankOneCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {M : Fin n → Fin n → E → ℝ} (hM : ∀ i j, ContDiff ℝ ∞ (M i j))
    (s : Sym2 (Fin n)) :
    ContDiff ℝ ∞ (fun x ↦ rankOneCoeff (fun i j ↦ M i j x) s) := by
  induction s using Sym2.ind with
  | _ p q =>
    by_cases hpq : p = q
    · subst hpq
      simp only [rankOneCoeff, Sym2.lift_mk, ↓reduceIte]
      exact (hM p p).sub (ContDiff.sum fun r _ ↦ ((hM p r).add (hM r p)).div_const 2)
    · simp only [rankOneCoeff, Sym2.lift_mk, hpq, ↓reduceIte]
      exact ((hM p q).add (hM q p)).div_const 2

end RankOneDecomp

/-! ### High-Frequency Spiral Derivative and Cutoff Helpers -/

section SpiralHelpers

private theorem hasFDerivAt_rankOneLin {n : ℕ} (s : Sym2 (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, rankOneVec s r * y r)
      (∑ r : Fin n, rankOneVec s r • (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : Fin n ↦ ℝ) r)) x := by
  have hterm : ∀ r : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ rankOneVec s r * y r)
        (rankOneVec s r • PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) r) x := fun r ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) r).hasFDerivAt.const_mul
      (rankOneVec s r)
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r

private theorem contDiff_rankOneLin {n : ℕ} (s : Sym2 (Fin n)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, rankOneVec s r * y r) := by
  refine ContDiff.sum fun r _ ↦ contDiff_const.mul ?_
  exact (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n ↦ ℝ) r).contDiff

private theorem fderiv_rankOneLin_basis {n : ℕ} (s : Sym2 (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, rankOneVec s r * y r) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) = rankOneVec s i := by
  rw [(hasFDerivAt_rankOneLin s x).fderiv]
  simp only [sum_apply, smul_apply, PiLp.proj_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem fderiv_spiral_cos_sin {n : ℕ} {α : EuclideanSpace ℝ (Fin n) → ℝ}
    (hα : ContDiff ℝ ∞ α) (s : Sym2 (Fin n)) {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ (fun y ↦ lam⁻¹ * α y * Real.cos (lam * ∑ r : Fin n, rankOneVec s r * y r)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      lam⁻¹ * fderiv ℝ α x (EuclideanSpace.basisFun (Fin n) ℝ i) *
        Real.cos (lam * ∑ r : Fin n, rankOneVec s r * x r) -
      α x * rankOneVec s i * Real.sin (lam * ∑ r : Fin n, rankOneVec s r * x r) ∧
    fderiv ℝ (fun y ↦ lam⁻¹ * α y * Real.sin (lam * ∑ r : Fin n, rankOneVec s r * y r)) x
        (EuclideanSpace.basisFun (Fin n) ℝ i) =
      lam⁻¹ * fderiv ℝ α x (EuclideanSpace.basisFun (Fin n) ℝ i) *
        Real.sin (lam * ∑ r : Fin n, rankOneVec s r * x r) +
      α x * rankOneVec s i * Real.cos (lam * ∑ r : Fin n, rankOneVec s r * x r) := by
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ r : Fin n, rankOneVec s r * y r
  set bi := EuclideanSpace.basisFun (Fin n) ℝ i
  have hdα : HasFDerivAt α (fderiv ℝ α x) x :=
    (hα.differentiable (by simp) x).hasFDerivAt
  have hdℓ : HasFDerivAt ℓ (fderiv ℝ ℓ x) x :=
    ((contDiff_rankOneLin s).differentiable (by simp) x).hasFDerivAt
  have hdθ : HasFDerivAt (fun y ↦ lam * ℓ y) (lam • fderiv ℝ ℓ x) x := hdℓ.const_mul lam
  have hcos : HasFDerivAt (fun y ↦ Real.cos (lam * ℓ y))
      ((-Real.sin (lam * ℓ x)) • (lam • fderiv ℝ ℓ x)) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_cos (lam * ℓ x)) hdθ
  have hsin : HasFDerivAt (fun y ↦ Real.sin (lam * ℓ y))
      ((Real.cos (lam * ℓ x)) • (lam • fderiv ℝ ℓ x)) x := by
    simpa [Function.comp_def] using
      HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (lam * ℓ x)) hdθ
  have hdA : HasFDerivAt (fun y ↦ lam⁻¹ * α y) (lam⁻¹ • fderiv ℝ α x) x := hdα.const_mul lam⁻¹
  have hfc := hdA.fun_mul hcos
  have hfs := hdA.fun_mul hsin
  have hℓi : fderiv ℝ ℓ x bi = rankOneVec s i := fderiv_rankOneLin_basis s x i
  constructor
  · rw [hfc.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hℓi]
    field_simp [hlam]; ring
  · rw [hfs.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hℓi]
    field_simp [hlam]; ring

private theorem exists_compact_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hsupp : tsupport f ⊆ Metric.closedBall (0 : E) R) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖iteratedFDeriv ℝ k f x‖ ≤ M := by
  have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ k f x‖) :=
    (hf.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : E) R
  · have hCx := hC x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hCx
    exact hCx.trans (le_max_left C 0)
  · have hnot : x ∉ tsupport (iteratedFDeriv ℝ k f) := fun hm ↦
      hx (hsupp (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) k hm))
    rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
    exact le_max_right C 0

private theorem exists_uniform_bump_metric_bound {n : ℕ}
    {K : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hK_cd : ∀ i j, ContDiff ℝ ∞ (K i j))
    (hK_supp : ∀ i j, tsupport (K i j) ⊆ Metric.closedBall 0 (7 / 8)) :
    ∃ M : ℝ, 0 < M ∧ ∀ i j, ∀ k ≤ n + 5, ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (K i j) x‖ ≤ M := by
  have hall : ∀ (p : (Fin n × Fin n) × Fin (n + 6)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ p.2.val (K p.1.1 p.1.2) x‖ ≤ M := fun p ↦
    exists_compact_iteratedFDeriv_bound (hK_cd p.1.1 p.1.2) (hK_supp p.1.1 p.1.2) p.2.val
  choose M hM_nn hM using hall
  let Mmax : ℝ := (∑ p : (Fin n × Fin n) × Fin (n + 6), M p) + 1
  have hsum_nn : 0 ≤ ∑ p : (Fin n × Fin n) × Fin (n + 6), M p :=
    Finset.sum_nonneg fun p _ ↦ hM_nn p
  refine ⟨Mmax, by linarith, fun i j k hk x ↦ ?_⟩
  let idx : (Fin n × Fin n) × Fin (n + 6) := ((i, j), ⟨k, by omega⟩)
  have hle : M idx ≤ ∑ p : (Fin n × Fin n) × Fin (n + 6), M p :=
    Finset.single_le_sum (fun p _ ↦ hM_nn p) (Finset.mem_univ idx)
  exact (hM idx x).trans (by linarith)

private theorem contDiff_global_metric_ext {n : ℕ}
    {g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ∀ i j, ContDiffOn ℝ ∞ (g i j) (Metric.ball 0 1))
    (χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hχ_out : χ.rOut = 3 / 4) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x ↦ (1 - χ x) * nashBaseMetric n i j + χ x * g i j x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · have hgAt : ContDiffAt ℝ ∞ (g i j) x :=
      (hg_cd i j).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    exact ((contDiffAt_const.sub χ.contDiffAt).mul contDiffAt_const).add (χ.contDiffAt.mul hgAt)
  · have hopen : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
    have hx_compl : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4))ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
      have h1 : 1 ≤ dist x 0 := by simpa [Metric.mem_ball] using hx
      linarith
    have hev : (fun y ↦ (1 - χ y) * nashBaseMetric n i j + χ y * g i j y) =ᶠ[𝓝 x]
        fun _ ↦ nashBaseMetric n i j := by
      filter_upwards [hopen.mem_nhds hx_compl] with y hy
      simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
      have hχ0 : χ y = 0 := χ.zero_of_le_dist (by linarith)
      simp [hχ0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private theorem inner_fderiv_piLp_eq {n d : ℕ}
    {fCoord : Fin d → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (fCoord k)) (x w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (fun y ↦ WithLp.toLp 2 (fun k ↦ fCoord k y)) x w₁)
      (fderiv ℝ (fun y ↦ WithLp.toLp 2 (fun k ↦ fCoord k y)) x w₂) =
      ∑ k : Fin d, fderiv ℝ (fCoord k) x w₁ * fderiv ℝ (fCoord k) x w₂ := by
  set f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ WithLp.toLp 2 (fun k ↦ fCoord k y)
  have hf_diff : DifferentiableAt ℝ f x :=
    ((contDiff_piLp 2).2 hf).differentiable (by simp) x
  have hproj : ∀ k : Fin d, ∀ w : EuclideanSpace ℝ (Fin n),
      (fderiv ℝ f x w) k = fderiv ℝ (fCoord k) x w := fun k w ↦ by
    have hcomp : HasFDerivAt (fun y ↦ fCoord k y)
        ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) k).comp (fderiv ℝ f x)) x := by
      simpa [Function.comp_def, f] using
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) k).hasFDerivAt.comp x
          hf_diff.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Pi.star_apply, hproj]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private theorem sum_pack_coords {α Pack : Type*} [Fintype Pack] {d : ℕ} (hd : 0 < d)
    (hcard : Fintype.card Pack ≤ d - 1) (valOf : Pack → α) (cLast z0 : α)
    (Φ : α → ℝ) (hΦ0 : Φ z0 = 0) :
    let ePack := Fintype.equivFin Pack
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    let fCoord : Fin d → α := fun k ↦
      if hk : k.val < Fintype.card Pack then valOf (ePack.symm ⟨k.val, hk⟩)
      else if k = lastIdx then cLast
      else z0
    ∑ k : Fin d, Φ (fCoord k) = (∑ p : Pack, Φ (valOf p)) + Φ cLast := by
  intro ePack lastIdx fCoord
  have hlast : fCoord lastIdx = cLast := by
    have hnot : ¬ lastIdx.val < Fintype.card Pack := by change ¬ (d - 1 < Fintype.card Pack); omega
    simp [fCoord, hnot]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx), hlast, add_comm]
  congr 1
  let emb : Pack ↪ Fin d :=
    ⟨fun p ↦ ⟨(ePack p).val, by omega⟩, fun p₁ p₂ heq ↦ ePack.injective (Fin.ext (by
      simpa using congrArg Fin.val heq))⟩
  have hsub : Finset.univ.image emb ⊆ Finset.univ.erase lastIdx := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hv : (ePack p).val = d - 1 := congrArg Fin.val heq
    omega
  have hsum_eq : ∑ k ∈ Finset.univ.erase lastIdx, Φ (fCoord k) =
      ∑ k ∈ Finset.univ.image emb, Φ (fCoord k) := by
    refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).symm
    have hne : k ≠ lastIdx := (Finset.mem_erase.mp hk).1
    have hge : ¬ k.val < Fintype.card Pack := fun hlt ↦ by
      refine hnot (Finset.mem_image.mpr ⟨ePack.symm ⟨k.val, hlt⟩, Finset.mem_univ _, ?_⟩)
      apply Fin.ext
      change (ePack (ePack.symm ⟨k.val, hlt⟩)).val = k.val
      simp
    simp [fCoord, hge, hne, hΦ0]
  rw [hsum_eq, Finset.sum_image (fun p₁ _ p₂ _ h ↦ emb.injective h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlt : (emb p).val < Fintype.card Pack := (ePack p).isLt
  simp only [fCoord, hlt, ↓reduceDIte]
  have hfin : (⟨(emb p).val, hlt⟩ : Fin (Fintype.card Pack)) = ePack p := Fin.ext rfl
  rw [hfin, Equiv.symm_apply_apply]

private theorem local_spherical_cap_bound {d : ℕ} (lastIdx : Fin d)
    {y : EuclideanSpace ℝ (Fin d)} {R B₀ rem δ_cap : ℝ}
    (hR : 0 < R) (hB₀ : 0 < B₀) (hδ : 0 < δ_cap) (hrem_nn : 0 ≤ rem)
    (hy_norm : ‖y‖ = R) (hy_last : y lastIdx = B₀)
    (hB₀_sq : B₀ ^ 2 = R ^ 2 - rem) (hrem_le : rem ≤ δ_cap ^ 2 * R ^ 2 / 4) :
    ‖R⁻¹ • y - EuclideanSpace.basisFun (Fin d) ℝ lastIdx‖ < δ_cap := by
  set eL := EuclideanSpace.basisFun (Fin d) ℝ lastIdx
  have hnorm1 : ‖R⁻¹ • y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hy_norm, inv_mul_cancel₀ hR.ne']
  have heL_norm : ‖eL‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one _
  have hinner : inner ℝ (R⁻¹ • y) eL = B₀ / R := by
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    simp only [PiLp.smul_apply, smul_eq_mul, hy_last]
    ring
  have hsq : ‖R⁻¹ • y - eL‖ ^ 2 = 2 * (1 - B₀ / R) := by
    rw [norm_sub_sq_real, hnorm1, heL_norm, hinner]; ring
  have hBR_le : B₀ / R ≤ 1 := by
    rw [div_le_one hR]
    nlinarith
  have hBR_nn : 0 ≤ B₀ / R := div_nonneg hB₀.le hR.le
  have hstep : 1 - B₀ / R ≤ 1 - (B₀ / R) ^ 2 := by nlinarith
  have hnum : 1 - (B₀ / R) ^ 2 = rem / R ^ 2 := by
    rw [div_pow, hB₀_sq]
    field_simp [hR.ne']; ring
  have hdiv : rem / R ^ 2 ≤ δ_cap ^ 2 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hbound : 2 * (1 - B₀ / R) < δ_cap ^ 2 := by nlinarith [sq_pos_of_pos hδ]
  nlinarith [norm_nonneg (R⁻¹ • y - eL), hδ]

private theorem local_spherical_lip_bound {n q₀ d : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin n) → Fin q₀ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → Fin (q₀ + 1) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {ρ c_lip : ℝ} (hρ : 0 < ρ) (hc_lip : 0 < c_lip)
    (hv_cd : ∀ a, ContDiff ℝ ∞ (fun x ↦ v x a))
    (hv_deriv : ∀ x a, ‖fderiv ℝ (fun y ↦ v y a) x‖ ≤ c_lip / (2 * Real.sqrt ((q₀ + 1 : ℕ) : ℝ)))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hu₀_lip : c_lip ^ 2 * ‖x - y‖ ^ 2 ≤ ∑ a : Fin q₀, (u₀ x a - u₀ y a) ^ 2)
    (hf_ge : ρ ^ 2 * ∑ a : Fin q₀,
      ((u₀ x a - u₀ y a) + (v x (Fin.castSucc a) - v y (Fin.castSucc a))) ^ 2 ≤ ‖f x - f y‖ ^ 2) :
    (ρ * c_lip / 2) * ‖x - y‖ ≤ ‖f x - f y‖ := by
  let ε : ℝ := c_lip / (2 * Real.sqrt ((q₀ + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  have hcl2_nn : 0 ≤ c_lip / 2 := by positivity
  have hrc2_nn : 0 ≤ ρ * c_lip / 2 := by positivity
  let U : EuclideanSpace ℝ (Fin q₀) := WithLp.toLp 2 (fun a ↦ u₀ x a - u₀ y a)
  let V : EuclideanSpace ℝ (Fin q₀) :=
    WithLp.toLp 2 (fun a ↦ v x (Fin.castSucc a) - v y (Fin.castSucc a))
  have hU : c_lip * ‖x - y‖ ≤ ‖U‖ := by
    have hsq : (c_lip * ‖x - y‖) ^ 2 ≤ ‖U‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, U]
      exact hu₀_lip
    nlinarith [norm_nonneg U, mul_nonneg hc_lip.le (norm_nonneg (x - y))]
  have hV : ‖V‖ ≤ (c_lip / 2) * ‖x - y‖ := by
    have hcoord : ∀ a : Fin q₀, |v x (Fin.castSucc a) - v y (Fin.castSucc a)| ≤
        ε * ‖x - y‖ := fun a ↦ by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hv_cd (Fin.castSucc a)).differentiable (by simp) z)
        (fun z _ ↦ hv_deriv z (Fin.castSucc a)) (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs, ε] using hmvt
    have hsq : ‖V‖ ^ 2 ≤ ((c_lip / 2) * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, V]
      have hqle : (q₀ : ℝ) ≤ ((q₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ q₀
      calc ∑ a : Fin q₀, (v x (Fin.castSucc a) - v y (Fin.castSucc a)) ^ 2
          ≤ ∑ _a : Fin q₀, (ε * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (v x (Fin.castSucc a) -
              v y (Fin.castSucc a)), mul_nonneg hε.le (norm_nonneg (x - y))]) (hcoord a)
        _ = (q₀ : ℝ) * (ε * ‖x - y‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((q₀ + 1 : ℕ) : ℝ) * (ε * ‖x - y‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hqle (sq_nonneg _)
        _ = ((c_lip / 2) * ‖x - y‖) ^ 2 := by
          dsimp only [ε]
          have hqpos : (0 : ℝ) < ((q₀ + 1 : ℕ) : ℝ) := by positivity
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hqpos.le]
          field_simp [hqpos.ne']
    nlinarith [norm_nonneg V, mul_nonneg hcl2_nn (norm_nonneg (x - y))]
  have hUV : (c_lip / 2) * ‖x - y‖ ≤ ‖U + V‖ := by
    have htri : ‖U‖ - ‖V‖ ≤ ‖U + V‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (U + V) V
    linarith
  have hUV_sq : ‖U + V‖ ^ 2 = ∑ a : Fin q₀,
      ((u₀ x a - u₀ y a) + (v x (Fin.castSucc a) - v y (Fin.castSucc a))) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.add_apply, Real.norm_eq_abs, sq_abs, U, V]
  have hsq_fin : ((ρ * c_lip / 2) * ‖x - y‖) ^ 2 ≤ ‖f x - f y‖ ^ 2 := by
    have h1 : ((c_lip / 2) * ‖x - y‖) ^ 2 ≤ ‖U + V‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (U + V), mul_nonneg hcl2_nn (norm_nonneg (x - y))]) hUV
    calc ((ρ * c_lip / 2) * ‖x - y‖) ^ 2
        = ρ ^ 2 * ((c_lip / 2) * ‖x - y‖) ^ 2 := by ring
      _ ≤ ρ ^ 2 * ‖U + V‖ ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
      _ ≤ ‖f x - f y‖ ^ 2 := hUV_sq ▸ hf_ge
  nlinarith [norm_nonneg (f x - f y), mul_nonneg hrc2_nn (norm_nonneg (x - y))]

end SpiralHelpers

/-! ### Main Local Spherical Isometric Embedding Theorem -/

/-- **Local spherical smooth isometric embedding theorem**: on `ℝⁿ` (`n ≥ 1`), any smooth
symmetric metric `g` on `Metric.ball 0 1` within `1 / (4 * n)` of `nashBaseMetric n` on
`Metric.closedBall 0 (3 / 4)` admits, for any radius `R > 0` and spherical cap opening
`δ_cap > 0`, a globally smooth map `f : ℝⁿ → ℝ^(nashLocalDim n)` such that:
1. `‖f x‖ = R` for every `x : ℝⁿ`;
2. `R⁻¹ • f x` lies strictly inside the open `δ_cap`-ball around the last coordinate basis vector;
3. `f` is bi-Lipschitz on `Metric.closedBall 0 (1 / 2)` with constant `c_lip > 0`;
4. `f` realizes the metric `g` exactly at every `x ∈ Metric.closedBall 0 (1 / 2)`. -/
theorem exists_local_spherical_isometric_embedding {n : ℕ} (hn : 1 ≤ n)
    {g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ∀ i j, ContDiffOn ℝ ∞ (g i j) (Metric.ball 0 1))
    (hg_symm : ∀ i j, ∀ x ∈ Metric.ball 0 1, g i j x = g j i x)
    (hg_close : ∀ i j, ∀ x ∈ Metric.closedBall 0 (3 / 4),
      |g i j x - nashBaseMetric n i j| ≤ 1 / (4 * (n : ℝ)))
    {R δ_cap : ℝ} (hR : 0 < R) (hδ : 0 < δ_cap) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (nashLocalDim n))) (c_out : ℝ),
      0 < c_out ∧
      ContDiff ℝ ∞ f ∧
      (∀ x, ‖f x‖ = R) ∧
      (∀ x, ‖R⁻¹ • f x - EuclideanSpace.basisFun (Fin (nashLocalDim n)) ℝ
        ⟨nashLocalDim n - 1, Nat.sub_lt (nashLocalDim_pos hn) zero_lt_one⟩‖ < δ_cap) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
       ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
         c_out * ‖x - y‖ ≤ ‖f x - f y‖) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ∀ i j : Fin n,
        inner ℝ (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i))
          (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j)) = g i j x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: Smooth global extension `gtilde` of `g` agreeing with `nashBaseMetric n` outside `3/4`
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let gtilde : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j x ↦ (1 - χ x) * nashBaseMetric n i j + χ x * g i j x
  have hgt_cd : ∀ i j, ContDiff ℝ ∞ (gtilde i j) := fun i j ↦
    contDiff_global_metric_ext hg_cd χ rfl i j
  have hgt_symm : ∀ i j x, gtilde i j x = gtilde j i x := fun i j x ↦ by
    dsimp only [gtilde]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · rw [nashBaseMetric_symm, hg_symm i j x hx]
    · have h1 : 1 ≤ dist x 0 := by simpa [Metric.mem_ball] using hx
      have hχ0 : χ x = 0 := χ.zero_of_le_dist (by change (3 / 4 : ℝ) ≤ dist x 0; linarith)
      rw [hχ0]; simp only [sub_zero, one_mul, zero_mul, add_zero, nashBaseMetric_symm]
  have hgt_eq : ∀ i j, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      gtilde i j x = g i j x := fun i j x hx ↦ by
    dsimp only [gtilde]
    have hχ1 : χ x = 1 := χ.one_of_mem_closedBall hx
    simp [hχ1]
  have hgt_close : ∀ i j x, |gtilde i j x - nashBaseMetric n i j| ≤ 1 / (4 * (n : ℝ)) := by
    intro i j x
    have hsub : gtilde i j x - nashBaseMetric n i j = χ x * (g i j x - nashBaseMetric n i j) := by
      dsimp only [gtilde]; ring
    rw [hsub, abs_mul, abs_of_nonneg χ.nonneg]
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4)
    · calc χ x * |g i j x - nashBaseMetric n i j|
          ≤ 1 * (1 / (4 * (n : ℝ))) :=
            mul_le_mul χ.le_one (hg_close i j x hx) (abs_nonneg _) zero_le_one
        _ = 1 / (4 * (n : ℝ)) := one_mul _
    · have hlt : (3 / 4 : ℝ) < dist x 0 := by simpa [Metric.mem_closedBall] using hx
      have hχ0 : χ x = 0 := χ.zero_of_le_dist (by change (3 / 4 : ℝ) ≤ dist x 0; linarith)
      rw [hχ0, zero_mul]; positivity
  -- Step 2: Free spherical base map `u₀` and Günther's perturbation solver
  let q₀ : ℕ := nashFreeDim n
  obtain ⟨u₀, E₁, E₂, R₀, c_lip, hR₀, hc_lip, hu₀, hE₁, hE₂, hu₀_sph, hu₀_lip,
    h11, h12, h21, h22⟩ := exists_free_spherical_base hn
  let ε : ℝ := c_lip / (2 * Real.sqrt ((q₀ + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨η, hη, hgunther⟩ := exists_gunther_spherical_perturbation b u₀ hu₀
    (c₀ := (1 : ℝ)) zero_lt_one E₁ E₂ hE₁ hE₂ h11 h12 h21 h22 hε
  -- Step 3: Induced metric `g₀` of `u₀` and its global uniform bound `M₀`
  let g₀ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦
    ∑ a : Fin q₀, fderiv ℝ (fun y ↦ u₀ y a) x (b i) * fderiv ℝ (fun y ↦ u₀ y a) x (b j)
  have hg₀_cd : ∀ i j, ContDiff ℝ ∞ (g₀ i j) := fun i j ↦
    ContDiff.sum fun a _ ↦ ((hu₀ a).fderiv_apply (b i)).1.mul ((hu₀ a).fderiv_apply (b j)).1
  have hg₀_symm : ∀ i j x, g₀ i j x = g₀ j i x := fun i j x ↦
    Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hdu₀_bdd : ∀ a : Fin q₀, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun y ↦ u₀ y a) x‖ ≤ C := fun a ↦ by
    obtain ⟨C, hC⟩ := (hu₀ a).2 1
    refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
    have hx := hC x
    rw [norm_iteratedFDeriv_one] at hx
    exact hx.trans (le_max_left C 0)
  choose Cu hCu_nn hCu using hdu₀_bdd
  let M₀ : ℝ := (∑ a : Fin q₀, (Cu a) ^ 2) + 1
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ a : Fin q₀, (Cu a) ^ 2 := Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    linarith
  have hg₀_bd : ∀ i j x, |g₀ i j x| ≤ M₀ := fun i j x ↦ by
    calc |g₀ i j x|
        ≤ ∑ a : Fin q₀, |fderiv ℝ (fun y ↦ u₀ y a) x (b i) *
            fderiv ℝ (fun y ↦ u₀ y a) x (b j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin q₀, (Cu a) ^ 2 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [abs_mul, sq]
        have hi : |fderiv ℝ (fun y ↦ u₀ y a) x (b i)| ≤ Cu a := by
          simpa [b.norm_eq_one i] using
            (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ u₀ y a) x) (b i)).trans
              (by simpa [b.norm_eq_one i] using
                mul_le_mul_of_nonneg_right (hCu a x) (norm_nonneg (b i)))
        have hj : |fderiv ℝ (fun y ↦ u₀ y a) x (b j)| ≤ Cu a := by
          simpa [b.norm_eq_one j] using
            (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ u₀ y a) x) (b j)).trans
              (by simpa [b.norm_eq_one j] using
                mul_le_mul_of_nonneg_right (hCu a x) (norm_nonneg (b j)))
        exact mul_le_mul hi hj (abs_nonneg _) (hCu_nn a)
      _ ≤ M₀ := by linarith
  -- Step 4: Scale `ρ > 0` for the free base map
  have hR₀sq_pos : 0 < R₀ ^ 2 + 1 := by positivity
  let Brho : ℝ := min (1 / (4 * (n : ℝ) * M₀))
    (min (R ^ 2 / (4 * (R₀ ^ 2 + 1))) (δ_cap ^ 2 * R ^ 2 / (8 * (R₀ ^ 2 + 1))))
  have hBrho_pos : 0 < Brho := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let ρ : ℝ := Real.sqrt Brho
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hBrho_pos
  have hρ_sq : ρ ^ 2 = Brho := Real.sq_sqrt hBrho_pos.le
  have hρ_met : ρ ^ 2 * M₀ ≤ 1 / (4 * (n : ℝ)) := by
    rw [hρ_sq]
    calc Brho * M₀ ≤ (1 / (4 * (n : ℝ) * M₀)) * M₀ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hM₀_pos.le
      _ = 1 / (4 * (n : ℝ)) := by field_simp [hM₀_pos.ne', hn_pos.ne']
  have hρ_sph : ρ ^ 2 * (R₀ ^ 2 + 1) ≤ R ^ 2 / 4 := by
    rw [hρ_sq]
    calc Brho * (R₀ ^ 2 + 1)
        ≤ (R ^ 2 / (4 * (R₀ ^ 2 + 1))) * (R₀ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hR₀sq_pos.le
      _ = R ^ 2 / 4 := by field_simp [hR₀sq_pos.ne']
  have hρ_cap : ρ ^ 2 * (R₀ ^ 2 + 1) ≤ δ_cap ^ 2 * R ^ 2 / 8 := by
    rw [hρ_sq]
    calc Brho * (R₀ ^ 2 + 1)
        ≤ (δ_cap ^ 2 * R ^ 2 / (8 * (R₀ ^ 2 + 1))) * (R₀ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hR₀sq_pos.le
      _ = δ_cap ^ 2 * R ^ 2 / 8 := by field_simp [hR₀sq_pos.ne']
  -- Step 5: Residual metric `Mres`, rank-one spiral amplitudes `α s`, and sphere balancer `β`
  let Mres : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i j x ↦ gtilde i j x - ρ ^ 2 * g₀ i j x
  have hMres_cd : ∀ i j, ContDiff ℝ ∞ (Mres i j) := fun i j ↦
    (hgt_cd i j).sub (contDiff_const.mul (hg₀_cd i j))
  have hMres_symm : ∀ i j x, Mres i j x = Mres j i x := fun i j x ↦ by
    dsimp only [Mres]; rw [hgt_symm i j x, hg₀_symm i j x]
  have hMres_close : ∀ x i j, |Mres i j x - nashBaseMetric n i j| ≤ 1 / (2 * (n : ℝ)) := by
    intro x i j
    have hsplit : Mres i j x - nashBaseMetric n i j =
        (gtilde i j x - nashBaseMetric n i j) - ρ ^ 2 * g₀ i j x := by
      dsimp only [Mres]; ring
    rw [hsplit]
    have h1 := hgt_close i j x
    have h2 : |ρ ^ 2 * g₀ i j x| ≤ 1 / (4 * (n : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      exact (mul_le_mul_of_nonneg_left (hg₀_bd i j x) (sq_nonneg ρ)).trans hρ_met
    have htri := abs_sub (gtilde i j x - nashBaseMetric n i j) (ρ ^ 2 * g₀ i j x)
    have hhalf : 1 / (4 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith
  let aCoeff : Sym2 (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ rankOneCoeff (fun i j ↦ Mres i j x) s
  have ha_cd : ∀ s, ContDiff ℝ ∞ (aCoeff s) := fun s ↦ contDiff_rankOneCoeff hMres_cd s
  have ha_bd : ∀ s x, 1 / 2 ≤ aCoeff s x ∧ aCoeff s x ≤ 3 / 2 := fun s x ↦
    rankOneCoeff_bounds hn (fun i j ↦ hMres_symm i j x) (hMres_close x) s
  have ha_sum : ∀ x i j,
      ∑ s : Sym2 (Fin n), aCoeff s x * (rankOneVec s i * rankOneVec s j) = Mres i j x :=
    fun x i j ↦ sum_rankOneCoeff_mul_rankOneVec (fun a b ↦ hMres_symm a b x) i j
  let α : Sym2 (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun s x ↦ Real.sqrt (aCoeff s x)
  have hα_cd : ∀ s, ContDiff ℝ ∞ (α s) := fun s ↦
    (ha_cd s).sqrt fun x ↦ by linarith [(ha_bd s x).1]
  have hα_sq : ∀ s x, (α s x) ^ 2 = aCoeff s x := fun s x ↦
    Real.sq_sqrt (by linarith [(ha_bd s x).1])
  let C₀sq : ℝ := 2 * (Fintype.card (Sym2 (Fin n)) : ℝ) + 1
  have hC₀sq_pos : 0 < C₀sq := by positivity
  let remFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ C₀sq - ∑ s : Sym2 (Fin n), aCoeff s x
  have hrem_pos : ∀ x, 1 ≤ remFn x := fun x ↦ by
    dsimp only [remFn, C₀sq]
    have hsum_le : ∑ s : Sym2 (Fin n), aCoeff s x ≤
        (3 / 2 : ℝ) * (Fintype.card (Sym2 (Fin n)) : ℝ) := by
      calc ∑ s : Sym2 (Fin n), aCoeff s x
          ≤ ∑ _s : Sym2 (Fin n), (3 / 2 : ℝ) := Finset.sum_le_sum fun s _ ↦ (ha_bd s x).2
        _ = (3 / 2 : ℝ) * (Fintype.card (Sym2 (Fin n)) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card (Sym2 (Fin n)) : ℝ) := Nat.cast_nonneg _
    linarith
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sqrt (remFn x)
  have hβ_cd : ContDiff ℝ ∞ β :=
    (contDiff_const.sub (ContDiff.sum fun s _ ↦ ha_cd s)).sqrt fun x ↦ by linarith [hrem_pos x]
  have hβ_sq : ∀ x, (∑ s : Sym2 (Fin n), (α s x) ^ 2) + (β x) ^ 2 = C₀sq := fun x ↦ by
    have h1 : (β x) ^ 2 = C₀sq - ∑ s : Sym2 (Fin n), aCoeff s x :=
      Real.sq_sqrt (by linarith [hrem_pos x])
    simp_rw [hα_sq]
    linarith
  -- Step 6: Spiral metric error `Err`, cutoff `K = ζ * Err`, and frequency `lam`
  let Err : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦
    (∑ s : Sym2 (Fin n), fderiv ℝ (α s) x (b i) * fderiv ℝ (α s) x (b j)) +
      fderiv ℝ β x (b i) * fderiv ℝ β x (b j)
  have hErr_cd : ∀ i j, ContDiff ℝ ∞ (Err i j) := fun i j ↦
    (ContDiff.sum fun s _ ↦
      (((hα_cd s).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).mul
        (((hα_cd s).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).add
      ((((hβ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).mul
        (((hβ_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)))
  have hErr_symm : ∀ i j x, Err i j x = Err j i x := fun i j x ↦ by
    dsimp only [Err]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    · exact mul_comm _ _
  let ζ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let K : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦ ζ x * Err i j x
  have hK_cd : ∀ i j, ContDiff ℝ ∞ (K i j) := fun i j ↦ ζ.contDiff.mul (hErr_cd i j)
  have hK_symm : ∀ i j x, K i j x = K j i x := fun i j x ↦ by
    dsimp only [K]; rw [hErr_symm i j x]
  have hK_supp : ∀ i j, tsupport (K i j) ⊆ Metric.closedBall 0 (7 / 8) := fun i j ↦
    (tsupport_mul_subset_left (f := fun x ↦ ζ x) (g := Err i j)).trans (by rw [ζ.tsupport_eq])
  obtain ⟨M_K, hMK_pos, hMK⟩ := exists_uniform_bump_metric_bound hK_cd hK_supp
  let lamSq : ℝ := max 1 (max (M_K / (ρ ^ 2 * η))
    (max (4 * C₀sq / R ^ 2) (8 * C₀sq / (δ_cap ^ 2 * R ^ 2))))
  have hlamSq_ge_one : 1 ≤ lamSq := le_max_left _ _
  let lam : ℝ := Real.sqrt lamSq
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : lam ^ 2 = lamSq := Real.sq_sqrt (by linarith)
  have hlam_eta : (ρ ^ 2 * lam ^ 2)⁻¹ * M_K ≤ η := by
    have hge : M_K / (ρ ^ 2 * η) ≤ lam ^ 2 := by
      rw [hlam_sq]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at hge
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hlam_sph : lam⁻¹ ^ 2 * C₀sq ≤ R ^ 2 / 4 := by
    have hge : 4 * C₀sq / R ^ 2 ≤ lam ^ 2 := by
      rw [hlam_sq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at hge
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  have hlam_cap : lam⁻¹ ^ 2 * C₀sq ≤ δ_cap ^ 2 * R ^ 2 / 8 := by
    have hge : 8 * C₀sq / (δ_cap ^ 2 * R ^ 2) ≤ lam ^ 2 := by
      rw [hlam_sq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at hge
    rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
    linarith
  -- Step 7: Apply Günther's spherical perturbation solver to `h = -(ρ² lam²)⁻¹ K`
  let cscale : ℝ := -(ρ ^ 2 * lam ^ 2)⁻¹
  let h : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i j x ↦ cscale * K i j x
  have hh_cd : ∀ i j, ContDiff ℝ ∞ (h i j) := fun i j ↦ contDiff_const.mul (hK_cd i j)
  have hh_symm : ∀ i j x, h i j x = h j i x := fun i j x ↦ by
    dsimp only [h]; rw [hK_symm i j x]
  have hh_supp : ∀ i j, tsupport (h i j) ⊆ Metric.closedBall 0 1 := fun i j ↦
    ((tsupport_mul_subset_right (f := fun _ ↦ cscale) (g := K i j)).trans (hK_supp i j)).trans
      (Metric.closedBall_subset_closedBall (by norm_num))
  have hh_bd : ∀ i j, ∀ k ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 5,
      ∀ x, ‖iteratedFDeriv ℝ k (h i j) x‖ ≤ η := by
    intro i j k hk x
    rw [finrank_euclideanSpace_fin] at hk
    have hsmul : iteratedFDeriv ℝ k (h i j) x = cscale • iteratedFDeriv ℝ k (K i j) x := by
      simpa [h, smul_eq_mul] using
        iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := k) (a := cscale)
          ((hK_cd i j).contDiffAt.of_le (by simp))
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    have habs : |cscale| = (ρ ^ 2 * lam ^ 2)⁻¹ := by
      dsimp only [cscale]
      rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [habs]
    exact (mul_le_mul_of_nonneg_left (hMK i j k hk x) (by positivity)).trans hlam_eta
  obtain ⟨v, hv_cd, hv_sph, hv_met, _hv_bd, hv_deriv⟩ :=
    hgunther h hh_cd hh_symm hh_supp hh_bd
  -- Step 8: Assemble all coordinates into `Fin (nashLocalDim n)` via a disjoint packing
  let remTotal : ℝ := ρ ^ 2 * (R₀ ^ 2 + 1) + lam⁻¹ ^ 2 * C₀sq
  let B₀sq : ℝ := R ^ 2 - remTotal
  have hB₀sq_pos : 0 < B₀sq := by
    dsimp only [B₀sq, remTotal]; linarith [sq_pos_of_pos hR, hρ_sph, hlam_sph]
  let B₀ : ℝ := Real.sqrt B₀sq
  have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr hB₀sq_pos
  have hB₀_sq : B₀ ^ 2 = B₀sq := Real.sq_sqrt hB₀sq_pos.le
  let Pack := Fin (q₀ + 1) ⊕ ((Sym2 (Fin n) ⊕ Sym2 (Fin n)) ⊕ Unit)
  have hcard_pack : Fintype.card Pack ≤ nashLocalDim n - 1 := by
    have h2s : 2 * Fintype.card (Sym2 (Fin n)) = n * (n + 1) := by
      rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
      have hcomm : (n + 1) * n = n * (n + 1) := mul_comm _ _
      rw [hcomm]
      obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
      omega
    have hcp : Fintype.card Pack = q₀ + 1 + (n * (n + 1) + 1) := by
      simp only [Pack, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    have hle := nashFreeDim_add_spiral_le hn
    rw [hcp, nashLocalDim_def]
    omega
  let ePack : Pack ≃ Fin (Fintype.card Pack) := Fintype.equivFin Pack
  let lastIdx : Fin (nashLocalDim n) :=
    ⟨nashLocalDim n - 1, Nat.sub_lt (nashLocalDim_pos hn) zero_lt_one⟩
  let uPert : Fin (q₀ + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun a x ↦ Fin.snoc (α := fun _ ↦ ℝ) (u₀ x) (1 : ℝ) a + v x a
  have huPert_cd : ∀ a, ContDiff ℝ ∞ (uPert a) := fun a ↦ by
    refine Fin.lastCases ?_ (fun b₀ ↦ ?_) a
    · have heq : uPert (Fin.last q₀) = fun x ↦ (1 : ℝ) + v x (Fin.last q₀) :=
        funext fun x ↦ by simp [uPert, q₀]
      rw [heq]; exact contDiff_const.add (hv_cd (Fin.last _))
    · have heq : uPert (Fin.castSucc b₀) = fun x ↦ u₀ x b₀ + v x (Fin.castSucc b₀) :=
        funext fun x ↦ by simp [uPert, q₀]
      rw [heq]; exact (hu₀ b₀).1.add (hv_cd (Fin.castSucc b₀))
  let φ_c : Sym2 (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ lam⁻¹ * α s x * Real.cos (lam * ∑ r : Fin n, rankOneVec s r * x r)
  let φ_s : Sym2 (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun s x ↦ lam⁻¹ * α s x * Real.sin (lam * ∑ r : Fin n, rankOneVec s r * x r)
  let φ_β : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ lam⁻¹ * β x
  let valOf : Pack → EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦
    match p with
    | Sum.inl a => fun x ↦ ρ * uPert a x
    | Sum.inr (Sum.inl (Sum.inl s)) => φ_c s
    | Sum.inr (Sum.inl (Sum.inr s)) => φ_s s
    | Sum.inr (Sum.inr ()) => φ_β
  have hval_cd : ∀ p : Pack, ContDiff ℝ ∞ (valOf p) := fun p ↦ by
    rcases p with a | ((s | s) | ⟨⟩)
    · exact contDiff_const.mul (huPert_cd a)
    · exact (contDiff_const.mul (hα_cd s)).mul
        (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_rankOneLin s)))
    · exact (contDiff_const.mul (hα_cd s)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_rankOneLin s)))
    · exact contDiff_const.mul hβ_cd
  let fCoord : Fin (nashLocalDim n) → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    if hk : k.val < Fintype.card Pack then valOf (ePack.symm ⟨k.val, hk⟩)
    else if k = lastIdx then fun _ ↦ B₀
    else fun _ ↦ 0
  have hfCoord_cd : ∀ k, ContDiff ℝ ∞ (fCoord k) := fun k ↦ by
    dsimp only [fCoord]
    split_ifs with hk hlast
    · exact hval_cd _
    · exact contDiff_const
    · exact contDiff_const
  have hfCoord_last : fCoord lastIdx = fun _ ↦ B₀ := by
    have hnot : ¬ lastIdx.val < Fintype.card Pack := by
      change ¬ (nashLocalDim n - 1 < Fintype.card Pack); omega
    simp [fCoord, hnot]
  have hsum_pack : ∀ (Φ : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ), Φ (fun _ ↦ 0) = 0 →
      ∑ k : Fin (nashLocalDim n), Φ (fCoord k) =
        (∑ p : Pack, Φ (valOf p)) + Φ (fun _ ↦ B₀) := fun Φ hΦ0 ↦
    sum_pack_coords (nashLocalDim_pos hn) hcard_pack valOf (fun _ ↦ B₀) (fun _ ↦ 0) Φ hΦ0
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (nashLocalDim n)) :=
    fun x ↦ WithLp.toLp 2 (fun k ↦ fCoord k x)
  have hf_cd : ContDiff ℝ ∞ f := (contDiff_piLp 2).2 hfCoord_cd
  -- Step 9: Verify spherical norm, cap bound, bi-Lipschitz bound, and exact induced metric
  have hf_norm : ∀ x, ‖f x‖ = R := fun x ↦ by
    have hsq : ‖f x‖ ^ 2 = R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      have hs := hsum_pack (fun g ↦ (g x) ^ 2) (by simp)
      change ∑ k : Fin (nashLocalDim n), (fCoord k x) ^ 2 = R ^ 2
      rw [hs]
      dsimp only [Pack]
      simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, valOf]
      have hA : ∑ a : Fin (q₀ + 1), (ρ * uPert a x) ^ 2 = ρ ^ 2 * (R₀ ^ 2 + 1) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        rw [hv_sph x, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_pow]
        rw [hu₀_sph x]
      have hS : (∑ s : Sym2 (Fin n), (φ_c s x) ^ 2) + (∑ s : Sym2 (Fin n), (φ_s s x) ^ 2) +
          (φ_β x) ^ 2 = lam⁻¹ ^ 2 * C₀sq := by
        rw [← Finset.sum_add_distrib]
        have hcs : ∀ s : Sym2 (Fin n), (φ_c s x) ^ 2 + (φ_s s x) ^ 2 = lam⁻¹ ^ 2 * (α s x) ^ 2 :=
          fun s ↦ by
            dsimp only [φ_c, φ_s]
            linear_combination (lam⁻¹ ^ 2 * (α s x) ^ 2) *
              Real.cos_sq_add_sin_sq (lam * ∑ r : Fin n, rankOneVec s r * x r)
        simp_rw [hcs, ← Finset.mul_sum]
        dsimp only [φ_β]
        rw [mul_pow, ← mul_add, hβ_sq x]
      rw [hA, hS, hB₀_sq]
      dsimp only [B₀sq, remTotal]; ring
    nlinarith [norm_nonneg (f x), hR]
  have hf_cap : ∀ x, ‖R⁻¹ • f x - EuclideanSpace.basisFun (Fin (nashLocalDim n)) ℝ lastIdx‖ <
      δ_cap := fun x ↦
    local_spherical_cap_bound lastIdx hR hB₀_pos hδ (by positivity) (hf_norm x)
      (by simp [f, hfCoord_last]) hB₀_sq (by dsimp only [remTotal]; linarith [hρ_cap, hlam_cap])
  have hf_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        (ρ * c_lip / 2) * ‖x - y‖ ≤ ‖f x - f y‖ := fun x hx y hy ↦ by
    refine local_spherical_lip_bound hρ_pos hc_lip hv_cd hv_deriv (hu₀_lip x hx y hy) ?_
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hs := hsum_pack (fun g ↦ (g x - g y) ^ 2) (by simp)
    change ρ ^ 2 * ∑ a : Fin q₀,
      ((u₀ x a - u₀ y a) + (v x (Fin.castSucc a) - v y (Fin.castSucc a))) ^ 2 ≤
      ∑ k : Fin (nashLocalDim n), (fCoord k x - fCoord k y) ^ 2
    rw [hs]
    dsimp only [Pack]
    rw [Fintype.sum_sum_type]
    have hnn : 0 ≤ (∑ p : (Sym2 (Fin n) ⊕ Sym2 (Fin n)) ⊕ Unit,
        (valOf (Sum.inr p) x - valOf (Sum.inr p) y) ^ 2) + (B₀ - B₀) ^ 2 := by positivity
    have hA : ρ ^ 2 * ∑ a : Fin q₀,
        ((u₀ x a - u₀ y a) + (v x (Fin.castSucc a) - v y (Fin.castSucc a))) ^ 2 ≤
        ∑ a : Fin (q₀ + 1), (valOf (Sum.inl a) x - valOf (Sum.inl a) y) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hlast_nn : 0 ≤ (valOf (Sum.inl (Fin.last q₀)) x -
          valOf (Sum.inl (Fin.last q₀)) y) ^ 2 := sq_nonneg _
      have hcast : ∑ a : Fin q₀,
          (valOf (Sum.inl (Fin.castSucc a)) x - valOf (Sum.inl (Fin.castSucc a)) y) ^ 2 =
          ρ ^ 2 * ∑ a : Fin q₀,
            ((u₀ x a - u₀ y a) + (v x (Fin.castSucc a) - v y (Fin.castSucc a))) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [valOf, uPert]
        simp only [Fin.snoc_castSucc]; ring
      linarith
    linarith
  have hf_met : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      ∀ i j : Fin n, inner ℝ (fderiv ℝ f x (b i)) (fderiv ℝ f x (b j)) = g i j x := by
    intro x hx i j
    rw [inner_fderiv_piLp_eq hfCoord_cd]
    have hs := hsum_pack (fun gfn ↦ fderiv ℝ gfn x (b i) * fderiv ℝ gfn x (b j)) (by simp)
    rw [hs]
    dsimp only [Pack]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, fderiv_fun_const, zero_apply, zero_mul, add_zero, valOf]
    have hA : ∑ a : Fin (q₀ + 1),
        fderiv ℝ (fun y ↦ ρ * uPert a y) x (b i) * fderiv ℝ (fun y ↦ ρ * uPert a y) x (b j) =
        ρ ^ 2 * g₀ i j x - lam⁻¹ ^ 2 * Err i j x := by
      have hterm : ∀ a : Fin (q₀ + 1),
          fderiv ℝ (fun y ↦ ρ * uPert a y) x (b i) * fderiv ℝ (fun y ↦ ρ * uPert a y) x (b j) =
            ρ ^ 2 * (fderiv ℝ (uPert a) x (b i) * fderiv ℝ (uPert a) x (b j)) := fun a ↦ by
        have hd : HasFDerivAt (fun y ↦ ρ * uPert a y) (ρ • fderiv ℝ (uPert a) x) x :=
          ((huPert_cd a).differentiable (by simp) x).hasFDerivAt.const_mul ρ
        rw [hd.fderiv]
        simp only [smul_apply, smul_eq_mul]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [hv_met x i j]
      have hζ1 : ζ x = 1 :=
        ζ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (by norm_num) hx)
      dsimp only [h, cscale, K, g₀]
      rw [hζ1, one_mul]
      field_simp [hρ_pos.ne', hlam_pos.ne']; ring
    have hS : (∑ s : Sym2 (Fin n), fderiv ℝ (φ_c s) x (b i) * fderiv ℝ (φ_c s) x (b j)) +
        (∑ s : Sym2 (Fin n), fderiv ℝ (φ_s s) x (b i) * fderiv ℝ (φ_s s) x (b j)) +
        fderiv ℝ φ_β x (b i) * fderiv ℝ φ_β x (b j) =
        lam⁻¹ ^ 2 * Err i j x + Mres i j x := by
      rw [← Finset.sum_add_distrib]
      have hcs : ∀ s : Sym2 (Fin n),
          fderiv ℝ (φ_c s) x (b i) * fderiv ℝ (φ_c s) x (b j) +
            fderiv ℝ (φ_s s) x (b i) * fderiv ℝ (φ_s s) x (b j) =
          lam⁻¹ ^ 2 * (fderiv ℝ (α s) x (b i) * fderiv ℝ (α s) x (b j)) +
            aCoeff s x * (rankOneVec s i * rankOneVec s j) := fun s ↦ by
        have hdi := fderiv_spiral_cos_sin (hα_cd s) s hlam_pos.ne' x i
        have hdj := fderiv_spiral_cos_sin (hα_cd s) s hlam_pos.ne' x j
        dsimp only [φ_c, φ_s]
        rw [hdi.1, hdi.2, hdj.1, hdj.2, ← hα_sq s x]
        linear_combination (lam⁻¹ ^ 2 * (fderiv ℝ (α s) x (b i) * fderiv ℝ (α s) x (b j)) +
          (α s x) ^ 2 * (rankOneVec s i * rankOneVec s j)) *
          Real.cos_sq_add_sin_sq (lam * ∑ r : Fin n, rankOneVec s r * x r)
      simp_rw [hcs]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum x i j]
      have hdβ : HasFDerivAt φ_β (lam⁻¹ • fderiv ℝ β x) x :=
        (hβ_cd.differentiable (by simp) x).hasFDerivAt.const_mul lam⁻¹
      rw [hdβ.fderiv]
      simp only [smul_apply, smul_eq_mul]
      dsimp only [Err]; ring
    rw [hA, hS]
    dsimp only [Mres]
    rw [hgt_eq i j x hx]; ring
  exact ⟨f, ρ * c_lip / 2, by positivity, hf_cd, hf_norm, hf_cap, hf_lip, hf_met⟩

end TauCeti

end
