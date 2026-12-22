module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.GivensTracking
public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.NuclearExcision
public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.O2CommutantPath
public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.CommutatorPath
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Stage 1: Homotopy Implies Approximate Unitary Equivalence for Kirchberg Algebras

This module establishes the shared `O₂`-corner + Givens tracking frame and proves Stage 1 of the
Kirchberg--Phillips homotopy uniqueness theorem:
1. Uniform grid oscillation (`exists_uniform_grid_osc`) and sub-path homotopy
   (`homotopicStarAlgHom_of_path`).
2. `O2CornerFrame`: an `N`-fold orthogonal `O₂`-corner decomposition `1 = e₀ + ∑ j, Q j` with
   block-diagonal unitary assembly (`sum_cornerUnitaries_mem_unitary`, `sum_cornerUnitaries_conj`)
   and uniform Givens tracking (`norm_givensTrackPath_o2Corners_sub`).
3. **Stage 1 (`homotopy_approxUnitaryEquiv`)**: any two homotopic unital `*`-homomorphisms
   `φ, ψ : A →⋆ₐ[ℂ] B` between unital Kirchberg algebras are approximately unitarily equivalent.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra unitInterval BigOperators

namespace CStarAlgebra.Kirchberg

section GridHelpers

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Uniform grid partition of `[0, 1]` bounding the oscillation of a pointwise continuous homotopy
`H : I → (A →⋆ₐ[ℂ] B)` on a finite subset `F : Finset A` within `δ > 0`. -/
theorem exists_uniform_grid_osc (H : I → (A →⋆ₐ[ℂ] B))
    (hH : ∀ a : A, Continuous fun t : I ↦ H t a) (F : Finset A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ), 0 < N ∧
      ∀ a ∈ F, ∀ t₁ t₂ : I,
        |(N : ℝ) * (t₁ : ℝ) - (N : ℝ) * (t₂ : ℝ)| ≤ 1 → ‖H t₁ a - H t₂ a‖ ≤ δ := by
  have huc : ∀ a : A, ∃ η : ℝ, 0 < η ∧
      ∀ t₁ t₂ : I, |(t₁ : ℝ) - (t₂ : ℝ)| < η → ‖H t₁ a - H t₂ a‖ < δ := by
    intro a
    have hcu := CompactSpace.uniformContinuous_of_continuous (hH a)
    obtain ⟨η, hη, hball⟩ := Metric.uniformContinuous_iff.mp hcu δ hδ
    exact ⟨η, hη, fun t₁ t₂ ht ↦ by
      simpa [dist_eq_norm, Subtype.dist_eq, Real.dist_eq] using hball (by
        simpa [Subtype.dist_eq, Real.dist_eq] using ht)⟩
  choose η hη_pos hη_est using huc
  by_cases hF : F.Nonempty
  · let ηmin : ℝ := F.inf' hF η
    have hηmin_pos : 0 < ηmin := by
      rw [Finset.lt_inf'_iff]; exact fun a _ ↦ hη_pos a
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ηmin)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      have : (0 : ℝ) < 1 / ηmin := by positivity
      linarith
    refine ⟨N, hN_pos, fun a ha t₁ t₂ hclose ↦ ?_⟩
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hlt_ηmin : |(t₁ : ℝ) - (t₂ : ℝ)| < ηmin := by
      have hmul : (N : ℝ) * |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := by
        have : |(N : ℝ) * (t₁ : ℝ) - (N : ℝ) * (t₂ : ℝ)| = (N : ℝ) * |(t₁ : ℝ) - (t₂ : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hN_posR]
        linarith
      have h1 : 1 < (N : ℝ) * ηmin := (div_lt_iff₀ hηmin_pos).mp hN_gt
      have h2 : (N : ℝ) * |(t₁ : ℝ) - (t₂ : ℝ)| < (N : ℝ) * ηmin := lt_of_le_of_lt hmul h1
      exact lt_of_mul_lt_mul_left h2 hN_posR.le
    have hle_η : ηmin ≤ η a := Finset.inf'_le η ha
    exact (hη_est a t₁ t₂ (lt_of_lt_of_le hlt_ηmin hle_η)).le
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    exact ⟨1, zero_lt_one, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩

/-- Any two points `t₀, t₁ : I` along a pointwise continuous path `H : I → (A →⋆ₐ[ℂ] B)` yield
homotopic unital `*`-homomorphisms `H t₀` and `H t₁`. -/
theorem homotopicStarAlgHom_of_path (H : I → (A →⋆ₐ[ℂ] B))
    (hH : ∀ a : A, Continuous fun t : I ↦ H t a) (t₀ t₁ : I) :
    HomotopicStarAlgHom (H t₀) (H t₁) := by
  let γ : I → I := fun s ↦
    ⟨(1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t₁ : ℝ),
      by nlinarith [s.property.1, s.property.2, t₀.property.1, t₁.property.1],
      by nlinarith [s.property.1, s.property.2, t₀.property.2, t₁.property.2]⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk
      (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
        (continuous_subtypeVal.mul continuous_const)) _
  refine ⟨fun s ↦ H (γ s), fun a ↦ (hH a).comp hγ_cont, ?_, ?_⟩
  · have h0 : γ 0 = t₀ := Subtype.ext (by simp [γ])
    dsimp only; rw [h0]
  · have h1 : γ 1 = t₁ := Subtype.ext (by simp [γ])
    dsimp only; rw [h1]

/-- For `N > 0` and any `t : I`, there exists `m : Fin N` with `m ≤ N * t ≤ m + 1`. -/
lemma exists_grid_interval {N : ℕ} (hN : 0 < N) (t : I) :
    ∃ m : Fin N, (m.val : ℝ) ≤ (N : ℝ) * (t : ℝ) ∧ (N : ℝ) * (t : ℝ) ≤ (m.val : ℝ) + 1 := by
  have hNt_nn : 0 ≤ (N : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg N) t.property.1
  by_cases h1 : (t : ℝ) = 1
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
      dsimp only; rw [h1, mul_one, hsub]; linarith
    · have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_of_lt hN)]; simp
      dsimp only; rw [h1, mul_one, hsub]; linarith
  · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 h1
    let k := Nat.floor ((N : ℝ) * (t : ℝ))
    have hk : k < N := (Nat.floor_lt hNt_nn).mpr
      (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hN) ht_lt)
    exact ⟨⟨k, hk⟩, Nat.floor_le hNt_nn, (Nat.lt_floor_add_one _).le⟩

end GridHelpers

section O2CornerFrame

variable {D : Type*} [CStarAlgebra D]

/-- Any element `z` annihilated on both sides by every range projection `s i * star (s i)` is
fixed by `givensStepProd hs k hk`. -/
lemma givensStepProd_mul_of_ortho {N : ℕ} {s : Fin (N + 1) → D} (hs : IsOrthoIsometries s)
    {z : D} (hz : ∀ i : Fin (N + 1), (s i * star (s i)) * z = 0 ∧ z * (s i * star (s i)) = 0) :
    ∀ (k : ℕ) (hk : k ≤ N),
      (givensStepProd hs k hk : D) * z = z ∧ z * star (givensStepProd hs k hk : D) = z := by
  intro k
  induction k with
  | zero => intro hk; simp [givensStepProd]
  | succ k ih =>
    intro hk
    have hk' : k ≤ N := Nat.le_of_succ_le hk
    obtain ⟨ihl, ihr⟩ := ih hk'
    let kFin : Fin N := ⟨k, hk⟩
    have hstep : (givensStepProd hs (k + 1) hk : D) =
        (givensRot hs (Fin.succ_ne_zero kFin).symm (Real.pi / 2) : D) *
          (givensStepProd hs k hk' : D) := rfl
    refine ⟨?_, ?_⟩
    · rw [hstep, mul_assoc, ihl]
      exact givensRot_mul_of_ortho hs (Fin.succ_ne_zero kFin).symm (Real.pi / 2)
        (hz 0).1 (hz kFin.succ).1
    · rw [hstep, star_mul, ← mul_assoc, ihr]
      exact mul_givensRot_star_of_ortho hs (Fin.succ_ne_zero kFin).symm (Real.pi / 2)
        (hz 0).2 (hz kFin.succ).2

/-- Any element `z` annihilated on both sides by all `s i * star (s i)` is fixed under conjugation
by `givensTrackPath hN hs t` for every `t : I`. -/
lemma givensTrackPath_conj_of_ortho {N : ℕ} (hN : 0 < N) {s : Fin (N + 1) → D}
    (hs : IsOrthoIsometries s) {z : D}
    (hz : ∀ i : Fin (N + 1), (s i * star (s i)) * z = 0 ∧ z * (s i * star (s i)) = 0) (t : I) :
    (givensTrackPath hN hs t : D) * z * star (givensTrackPath hN hs t : D) = z := by
  obtain ⟨m, ht1, ht2⟩ := exists_grid_interval hN t
  rw [givensTrackPath_eq_on hN hs m.isLt ht1 ht2]
  simp only [Submonoid.coe_mul, star_mul]
  obtain ⟨hpl, hpr⟩ := givensStepProd_mul_of_ortho hs hz m.val m.isLt.le
  let α : ℝ := (Real.pi / 2) * ((N : ℝ) * (t : ℝ) - (m.val : ℝ))
  let R := givensRot hs (Fin.succ_ne_zero m).symm α
  calc (R : D) * (givensStepProd hs m.val m.isLt.le : D) * z *
          (star (givensStepProd hs m.val m.isLt.le : D) * star (R : D))
      = (R : D) * (((givensStepProd hs m.val m.isLt.le : D) * z) *
          star (givensStepProd hs m.val m.isLt.le : D)) * star (R : D) := by simp only [mul_assoc]
    _ = ((R : D) * z) * star (R : D) := by rw [hpl, hpr]
    _ = z := by
        rw [givensRot_mul_of_ortho hs (Fin.succ_ne_zero m).symm α (hz 0).1 (hz m.succ).1,
          mul_givensRot_star_of_ortho hs (Fin.succ_ne_zero m).symm α (hz 0).2 (hz m.succ).2]

/-- Direct sum of corner unitaries in pairwise orthogonal projections `e₀` and `Q : Fin N → D`
summing to `1` is a unitary in `D`. -/
lemma sum_cornerUnitaries_mem_unitary {N : ℕ} {e₀ : D} {Q u : Fin N → D}
    (he₀_sa : star e₀ = e₀) (he₀_sq : e₀ * e₀ = e₀)
    (hQ_sa : ∀ j, star (Q j) = Q j)
    (hQ_mul : ∀ i j, Q i * Q j = if i = j then Q i else 0)
    (heQ : ∀ j, e₀ * Q j = 0)
    (hsum : e₀ + ∑ j : Fin N, Q j = 1)
    (hu : ∀ j, Q j * u j = u j ∧ u j * Q j = u j ∧
      star (u j) * u j = Q j ∧ u j * star (u j) = Q j) :
    e₀ + ∑ j : Fin N, u j ∈ unitary D := by
  have hQe : ∀ j, Q j * e₀ = 0 := fun j ↦ by
    have := congrArg star (heQ j); simpa [star_mul, he₀_sa, hQ_sa j] using this
  have hQsu : ∀ j, Q j * star (u j) = star (u j) := fun j ↦ by
    have := congrArg star (hu j).2.1; simpa [star_mul, hQ_sa j] using this
  have hsuQ : ∀ j, star (u j) * Q j = star (u j) := fun j ↦ by
    have := congrArg star (hu j).1; simpa [star_mul, hQ_sa j] using this
  have heu : ∀ j, e₀ * u j = 0 := fun j ↦ by
    rw [← (hu j).1, ← mul_assoc, heQ j, zero_mul]
  have hue : ∀ j, u j * e₀ = 0 := fun j ↦ by
    rw [← (hu j).2.1, mul_assoc, hQe j, mul_zero]
  have hesu : ∀ j, e₀ * star (u j) = 0 := fun j ↦ by
    rw [← hQsu j, ← mul_assoc, heQ j, zero_mul]
  have hsue : ∀ j, star (u j) * e₀ = 0 := fun j ↦ by
    rw [← hsuQ j, mul_assoc, hQe j, mul_zero]
  have hsuu : ∀ i j, star (u i) * u j = if i = j then Q i else 0 := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [(hu i).2.2.1]
    · simp only [h, ↓reduceIte]
      rw [← hsuQ i, ← (hu j).1]
      calc star (u i) * Q i * (Q j * u j) = star (u i) * (Q i * Q j) * u j := by
            simp only [mul_assoc]
        _ = 0 := by rw [hQ_mul i j]; simp [h]
  have huus : ∀ i j, u i * star (u j) = if i = j then Q i else 0 := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [(hu i).2.2.2]
    · simp only [h, ↓reduceIte]
      rw [← (hu i).2.1, ← hQsu j]
      calc u i * Q i * (Q j * star (u j)) = u i * (Q i * Q j) * star (u j) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hQ_mul i j]; simp [h]
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [star_add, he₀_sa, star_sum, add_mul, mul_add, mul_add, he₀_sq]
    have h1 : e₀ * ∑ j : Fin N, u j = 0 := by rw [Finset.mul_sum]; simp [heu]
    have h2 : (∑ j : Fin N, star (u j)) * e₀ = 0 := by rw [Finset.sum_mul]; simp [hsue]
    have h3 : (∑ i : Fin N, star (u i)) * ∑ j : Fin N, u j = ∑ i : Fin N, Q i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [hsuu]
      · intro j _ hji; simp [hsuu i j, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1, h2, h3, add_zero, zero_add, hsum]
  · rw [star_add, he₀_sa, star_sum, add_mul, mul_add, mul_add, he₀_sq]
    have h1 : e₀ * ∑ j : Fin N, star (u j) = 0 := by rw [Finset.mul_sum]; simp [hesu]
    have h2 : (∑ j : Fin N, u j) * e₀ = 0 := by rw [Finset.sum_mul]; simp [hue]
    have h3 : (∑ i : Fin N, u i) * ∑ j : Fin N, star (u j) = ∑ i : Fin N, Q i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · simp [huus]
      · intro j _ hji; simp [huus i j, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [h1, h2, h3, add_zero, zero_add, hsum]

/-- Conjugation by a direct sum of corner unitaries `U = e₀ + ∑ j, u j` acts block-diagonally on
any element `x` commuting with `e₀` and every `Q j`. -/
lemma sum_cornerUnitaries_conj {N : ℕ} {e₀ : D} {Q u : Fin N → D}
    (he₀_sa : star e₀ = e₀) (he₀_sq : e₀ * e₀ = e₀)
    (hQ_sa : ∀ j, star (Q j) = Q j)
    (hQ_mul : ∀ i j, Q i * Q j = if i = j then Q i else 0)
    (heQ : ∀ j, e₀ * Q j = 0)
    (hu : ∀ j, Q j * u j = u j ∧ u j * Q j = u j ∧
      star (u j) * u j = Q j ∧ u j * star (u j) = Q j)
    {x : D} (hxe : Commute x e₀) (hxQ : ∀ j, Commute x (Q j)) :
    (e₀ + ∑ j : Fin N, u j) * x * star (e₀ + ∑ j : Fin N, u j) =
      x * e₀ + ∑ j : Fin N, u j * (x * Q j) * star (u j) := by
  have hQe : ∀ j, Q j * e₀ = 0 := fun j ↦ by
    have := congrArg star (heQ j); simpa [star_mul, he₀_sa, hQ_sa j] using this
  have hQsu : ∀ j, Q j * star (u j) = star (u j) := fun j ↦ by
    have := congrArg star (hu j).2.1; simpa [star_mul, hQ_sa j] using this
  rw [star_add, he₀_sa, star_sum, add_mul, add_mul, mul_add, mul_add]
  have h00 : e₀ * x * e₀ = x * e₀ := by rw [← hxe.eq, mul_assoc, he₀_sq]
  have h01 : e₀ * x * ∑ j : Fin N, star (u j) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← hxe.eq, ← hQsu j]
    calc x * e₀ * (Q j * star (u j)) = x * (e₀ * Q j) * star (u j) := by simp only [mul_assoc]
      _ = 0 := by rw [heQ j, mul_zero, zero_mul]
  have h10 : (∑ j : Fin N, u j) * x * e₀ = 0 := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← (hu j).2.1]
    calc u j * Q j * x * e₀ = u j * (Q j * x) * e₀ := by simp only [mul_assoc]
      _ = u j * (x * Q j) * e₀ := by rw [(hxQ j).symm.eq]
      _ = u j * x * (Q j * e₀) := by simp only [mul_assoc]
      _ = 0 := by rw [hQe j, mul_zero]
  have h11 : (∑ i : Fin N, u i) * x * ∑ j : Fin N, star (u j) =
      ∑ i : Fin N, u i * (x * Q i) * star (u i) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · calc u i * x * star (u i) = (u i * Q i) * x * star (u i) := by rw [(hu i).2.1]
        _ = u i * (Q i * x) * star (u i) := by simp only [mul_assoc]
        _ = u i * (x * Q i) * star (u i) := by rw [(hxQ i).symm.eq]
    · intro j _ hji
      rw [← (hu i).2.1, ← hQsu j]
      calc u i * Q i * x * (Q j * star (u j))
          = u i * (x * Q i) * (Q j * star (u j)) := by rw [mul_assoc (u i), (hxQ i).symm.eq]
        _ = u i * x * (Q i * Q j) * star (u j) := by simp only [mul_assoc]
        _ = 0 := by rw [hQ_mul i j]; simp [Ne.symm hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h00, h01, h10, h11, add_zero, zero_add]

/-- The `N`-fold `O₂` + Givens tracking frame built from two orthogonal isometries `S₀, S₁`:
if `x : I → D` commutes with `S₀, star S₀, S₁, star S₁` and has mesh oscillation `≤ δ`, then
`givensTrackPath` built on `s = Fin.cases S₀ (fun j ↦ c j * S₁)` tracks the full `O₂`-corner
sum `x t * e₀ + ∑ j, x (grid j.succ) * Q j` within `2 * δ` (independent of `N`)! -/
theorem norm_givensTrackPath_o2Corners_sub {N : ℕ} (hN : 0 < N) {S₀ S₁ : D}
    (hS₀ : star S₀ * S₀ = 1) (hS₁ : star S₁ * S₁ = 1) (hS₀₁ : star S₀ * S₁ = 0) :
    let e₀ : D := S₀ * star S₀
    let p : D := twoIsoToO2P S₀
    let t₁ : D := twoIsoToO2T₁ S₀ S₁
    let t₂ : D := twoIsoToO2T₂ S₀ S₁
    let c : Fin N → D := fun j ↦ cuntzWords p t₁ t₂ (N - 1) ⟨j.val, by omega⟩
    let Q : Fin N → D := fun j ↦ c j * star (c j)
    let s : Fin (N + 1) → D := Fin.cases S₀ (fun j ↦ c j * S₁)
    ∃ hs : IsOrthoIsometries s,
      (∀ (x : I → D),
        (∀ t : I, Commute (x t) S₀ ∧ Commute (x t) (star S₀) ∧
          Commute (x t) S₁ ∧ Commute (x t) (star S₁)) →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ t₁ t₂ : I, |(N : ℝ) * (t₁ : ℝ) - (N : ℝ) * (t₂ : ℝ)| ≤ 1 → ‖x t₁ - x t₂‖ ≤ δ) →
        ∀ t : I,
          let grid : Fin (N + 1) → I := fun i ↦
            ⟨(i.val : ℝ) / (N : ℝ), by positivity,
              div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg N)⟩
          ‖(givensTrackPath hN hs t : D) *
              (x 0 * e₀ + ∑ j : Fin N, x (grid j.succ) * Q j) *
              star (givensTrackPath hN hs t : D) -
            (x t * e₀ + ∑ j : Fin N, x (grid j.succ) * Q j)‖ ≤ 2 * δ) := by
  intro e₀ p t₁ t₂ c Q s
  have hO2 : IsO2Corner p t₁ t₂ := isO2Corner_twoIsoToO2 hS₀ hS₁ hS₀₁
  obtain ⟨hc_abs, hc_orth, _⟩ := cuntzWords_props hO2 (N - 1)
  have hp_s₀ : p * S₀ = 0 := by
    dsimp only [p]; rw [twoIsoToO2P_def]; simp [sub_mul, mul_assoc, hS₀]
  have hp_s₁ : p * S₁ = S₁ := by
    dsimp only [p]; rw [twoIsoToO2P_def]; simp [sub_mul, mul_assoc, hS₀₁]
  have hss₀_p : star S₀ * p = 0 := by
    have := congrArg star hp_s₀; simpa [star_mul, hO2.star_p] using this
  have hss₀_c : ∀ j : Fin N, star S₀ * c j = 0 := fun j ↦ by
    dsimp only [c]; rw [← (hc_abs ⟨j.val, by omega⟩).1, ← mul_assoc, hss₀_p, zero_mul]
  have hsc_s₀ : ∀ j : Fin N, star (c j) * S₀ = 0 := fun j ↦ by
    have := congrArg star (hss₀_c j); simpa [star_mul] using this
  have hsc_c : ∀ i j : Fin N, star (c i) * c j = if i = j then p else 0 := fun i j ↦ by
    have h := hc_orth ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    by_cases hij : i = j
    · subst hij; simpa [c] using h
    · have hne : (⟨i.val, by omega⟩ : Fin (N - 1 + 1)) ≠ ⟨j.val, by omega⟩ :=
        fun h' ↦ hij (Fin.ext (by simpa using congrArg Fin.val h'))
      simpa [c, hij, hne] using h
  have hs : IsOrthoIsometries s := by
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun l ↦ ?_) j) (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · simp [s, hS₀]
    · simp only [s, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero l).symm, ↓reduceIte]
      rw [← mul_assoc, hss₀_c l, zero_mul]
    · simp only [s, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, star_mul]
      rw [mul_assoc, hsc_s₀ k, mul_zero]
    · simp only [s, Fin.cases_succ, Fin.succ_inj, star_mul]
      calc star S₁ * star (c k) * (c l * S₁)
          = star S₁ * (star (c k) * c l) * S₁ := by simp only [mul_assoc]
        _ = star S₁ * (if k = l then p else 0) * S₁ := by rw [hsc_c k l]
        _ = if k = l then 1 else 0 := by
            split_ifs
            · rw [mul_assoc, hp_s₁, hS₁]
            · simp
  refine ⟨hs, fun x hx {δ} hδ hosc t ↦ ?_⟩
  intro grid
  let _ : PartialOrder D := CStarAlgebra.spectralOrder D
  let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
  have hx_s : ∀ (u : I) (j : Fin (N + 1)), Commute (x u) (s j) ∧ Commute (x u) (star (s j)) := by
    intro u j
    obtain ⟨h0, hs0, h1, hs1⟩ := hx u
    obtain ⟨hp, ht₁, hst₁, ht₂, hst₂⟩ :=
      commute_twoIsoToO2 h0.symm hs0.symm h1.symm hs1.symm
    refine Fin.cases ⟨h0, hs0⟩ (fun k ↦ ?_) j
    have hc_comm := commute_cuntzWords hO2 hp ht₁ hst₁ ht₂ hst₂ (N - 1) ⟨k.val, by omega⟩
    simp only [s, Fin.cases_succ, star_mul]
    exact ⟨hc_comm.1.symm.mul_right h1, hs1.mul_right hc_comm.2.symm⟩
  have hQ_comm : ∀ (u : I) (j : Fin N), Commute (x u) (Q j) := by
    intro u j
    obtain ⟨h0, hs0, h1, hs1⟩ := hx u
    obtain ⟨hp, ht₁, hst₁, ht₂, hst₂⟩ :=
      commute_twoIsoToO2 h0.symm hs0.symm h1.symm hs1.symm
    have hc_comm := commute_cuntzWords hO2 hp ht₁ hst₁ ht₂ hst₂ (N - 1) ⟨j.val, by omega⟩
    exact hc_comm.1.symm.mul_right hc_comm.2.symm
  let R_x : D := ∑ j : Fin N, x (grid j.succ) * (Q j - s j.succ * star (s j.succ))
  have hQ_sub_ortho : ∀ (j : Fin N) (i : Fin (N + 1)),
      (s i * star (s i)) * (Q j - s j.succ * star (s j.succ)) = 0 ∧
      (Q j - s j.succ * star (s j.succ)) * (s i * star (s i)) = 0 := by
    intro j i
    have hP_le_Q : (s j.succ * star (s j.succ)) * Q j = s j.succ * star (s j.succ) ∧
        Q j * (s j.succ * star (s j.succ)) = s j.succ * star (s j.succ) := by
      have hc_l : Q j * c j = c j := by
        dsimp only [Q]; rw [mul_assoc, hsc_c j j]; simp only [↓reduceIte]
        exact (hc_abs ⟨j.val, by omega⟩).2
      have hsc_r : star (c j) * Q j = star (c j) := by
        dsimp only [Q]; rw [← mul_assoc, hsc_c j j]; simp only [↓reduceIte]
        have := congrArg star (hc_abs ⟨j.val, by omega⟩).2
        simpa [star_mul, hO2.star_p] using this
      refine ⟨?_, ?_⟩
      · change (c j * S₁) * star (c j * S₁) * Q j = (c j * S₁) * star (c j * S₁)
        rw [star_mul, mul_assoc, mul_assoc, mul_assoc, hsc_r]; simp only [mul_assoc]
      · change Q j * ((c j * S₁) * star (c j * S₁)) = (c j * S₁) * star (c j * S₁)
        rw [← mul_assoc, ← mul_assoc, hc_l]
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have heQ : e₀ * Q j = 0 := by
        dsimp only [e₀, Q]; rw [mul_assoc, ← mul_assoc (star S₀), hss₀_c j, zero_mul, mul_zero]
      have hQe : Q j * e₀ = 0 := by
        dsimp only [e₀, Q]; rw [mul_assoc, ← mul_assoc (star (c j)), hsc_s₀ j, zero_mul, mul_zero]
      have heP : e₀ * (s j.succ * star (s j.succ)) = 0 := by
        simpa [e₀, s, (Fin.succ_ne_zero j).symm] using hs.proj_mul 0 j.succ
      have hPe : (s j.succ * star (s j.succ)) * e₀ = 0 := by
        simpa [e₀, s, Fin.succ_ne_zero j] using hs.proj_mul j.succ 0
      exact ⟨by change e₀ * (Q j - _) = 0; rw [mul_sub, heQ, heP, sub_self],
        by change (Q j - _) * e₀ = 0; rw [sub_mul, hQe, hPe, sub_self]⟩
    · by_cases hkj : k = j
      · subst hkj
        have hP2 : (s k.succ * star (s k.succ)) * (s k.succ * star (s k.succ)) =
            s k.succ * star (s k.succ) := by simpa using hs.proj_mul k.succ k.succ
        exact ⟨by rw [mul_sub, hP_le_Q.1, hP2, sub_self],
          by rw [sub_mul, hP_le_Q.2, hP2, sub_self]⟩
      · have hPQ : (s k.succ * star (s k.succ)) * Q j = 0 := by
          change (c k * S₁) * star (c k * S₁) * (c j * star (c j)) = 0
          rw [star_mul]
          calc c k * S₁ * (star S₁ * star (c k)) * (c j * star (c j))
              = c k * S₁ * star S₁ * (star (c k) * c j) * star (c j) := by simp only [mul_assoc]
            _ = 0 := by rw [hsc_c k j]; simp [hkj]
        have hQP : Q j * (s k.succ * star (s k.succ)) = 0 := by
          change (c j * star (c j)) * ((c k * S₁) * star (c k * S₁)) = 0
          calc c j * star (c j) * (c k * S₁ * star (c k * S₁))
              = c j * (star (c j) * c k) * S₁ * star (c k * S₁) := by simp only [mul_assoc]
            _ = 0 := by rw [hsc_c j k]; simp [Ne.symm hkj]
        have hPP1 : (s k.succ * star (s k.succ)) * (s j.succ * star (s j.succ)) = 0 := by
          simpa [hkj] using hs.proj_mul k.succ j.succ
        have hPP2 : (s j.succ * star (s j.succ)) * (s k.succ * star (s k.succ)) = 0 := by
          simpa [Ne.symm hkj] using hs.proj_mul j.succ k.succ
        exact ⟨by rw [mul_sub, hPQ, hPP1, sub_self],
          by rw [sub_mul, hQP, hPP2, sub_self]⟩
  have hR_ortho : ∀ i : Fin (N + 1),
      (s i * star (s i)) * R_x = 0 ∧ R_x * (s i * star (s i)) = 0 := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp only [R_x]
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcomm : Commute (s i * star (s i)) (x (grid j.succ)) :=
        ((hx_s (grid j.succ) i).1.mul_right (hx_s (grid j.succ) i).2).symm
      rw [← mul_assoc, hcomm.eq, mul_assoc, (hQ_sub_ortho j i).1, mul_zero]
    · dsimp only [R_x]
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [mul_assoc, (hQ_sub_ortho j i).2, mul_zero]
  have hsplit : ∀ u : I, x u * e₀ + ∑ j : Fin N, x (grid j.succ) * Q j =
      (x u * (s 0 * star (s 0)) + ∑ j : Fin N, x (grid j.succ) * (s j.succ * star (s j.succ))) +
        R_x := by
    intro u
    change x u * e₀ + ∑ j : Fin N, x (grid j.succ) * Q j =
      (x u * e₀ + ∑ j : Fin N, x (grid j.succ) * (s j.succ * star (s j.succ))) +
        ∑ j : Fin N, x (grid j.succ) * (Q j - s j.succ * star (s j.succ))
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, add_sub_cancel]
  have hR_fix : (givensTrackPath hN hs t : D) * R_x * star (givensTrackPath hN hs t : D) = R_x :=
    givensTrackPath_conj_of_ortho hN hs hR_ortho t
  rw [hsplit 0, hsplit t, mul_add, add_mul, hR_fix, add_sub_add_right_eq_sub]
  have hcore := norm_givensTrackPath_conj_sub hN hs x hx_s hδ hosc t
  have hzero : (⟨0, le_rfl, zero_le_one⟩ : I) = 0 := Subtype.ext rfl
  simpa only [grid, Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_div, hzero] using hcore

end O2CornerFrame

/-- Bundled `N`-fold `O₂`-corner decomposition `1 = e₀ + ∑ j, Q j` constructed from two orthogonal
isometries `S₀, S₁` in a unital `C*`-algebra `D`. Bundling these projections in a top-level
structure avoids repeated `whnf` unfolding of `cuntzWords` inside large proofs. -/
structure O2CornerFrame (D : Type*) [CStarAlgebra D] (N : ℕ) where
  /-- First orthogonal isometry `S₀`. -/
  S₀ : D
  /-- Second orthogonal isometry `S₁`. -/
  S₁ : D
  hS₀ : star S₀ * S₀ = 1
  hS₁ : star S₁ * S₁ = 1
  hS₀₁ : star S₀ * S₁ = 0
  /-- Range projection `e₀ = S₀ * star S₀`. -/
  e₀ : D
  he₀_eq : e₀ = S₀ * star S₀
  he₀_sa : star e₀ = e₀
  he₀_sq : e₀ * e₀ = e₀
  /-- Family of `N` pairwise orthogonal `O₂`-corner projections summing to `1 - e₀`. -/
  Q : Fin N → D
  /-- First `O₂` corner generator on `Q j`. -/
  t1 : Fin N → D
  /-- Second `O₂` corner generator on `Q j`. -/
  t2 : Fin N → D
  hO2 : ∀ j : Fin N, IsO2Corner (Q j) (t1 j) (t2 j)
  hQ_sa : ∀ j : Fin N, star (Q j) = Q j
  hQ_mul : ∀ i j : Fin N, Q i * Q j = if i = j then Q i else 0
  heQ : ∀ j : Fin N, e₀ * Q j = 0
  hsum_1 : e₀ + ∑ j : Fin N, Q j = 1
  hQ_eq : ∀ j : Fin N,
    Q j = cuntzWords (twoIsoToO2P S₀) (twoIsoToO2T₁ S₀ S₁) (twoIsoToO2T₂ S₀ S₁) (N - 1)
            ⟨j.val, by omega⟩ *
          star (cuntzWords (twoIsoToO2P S₀) (twoIsoToO2T₁ S₀ S₁) (twoIsoToO2T₂ S₀ S₁) (N - 1)
            ⟨j.val, by omega⟩)
  hcomm : ∀ {x : D},
    Commute S₀ x → Commute (star S₀) x → Commute S₁ x → Commute (star S₁) x →
    Commute x e₀ ∧ ∀ j : Fin N,
      Commute x (Q j) ∧ Commute (Q j) x ∧
      Commute (t1 j) x ∧ Commute (star (t1 j)) x ∧
      Commute (t2 j) x ∧ Commute (star (t2 j)) x

section O2CornerFrameOps

variable {D : Type*} [CStarAlgebra D]

/-- Construct an `O2CornerFrame D N` from any two orthogonal isometries `S₀, S₁ ∈ D` for `N > 0`. -/
def O2CornerFrame.ofTwoIso {N : ℕ} (hN : 0 < N) {S₀ S₁ : D}
    (hS₀ : star S₀ * S₀ = 1) (hS₁ : star S₁ * S₁ = 1) (hS₀₁ : star S₀ * S₁ = 0) :
    O2CornerFrame D N := by
  let e₀ : D := S₀ * star S₀
  let p : D := twoIsoToO2P S₀
  let t₁ : D := twoIsoToO2T₁ S₀ S₁
  let t₂ : D := twoIsoToO2T₂ S₀ S₁
  have hO2 : IsO2Corner p t₁ t₂ := isO2Corner_twoIsoToO2 hS₀ hS₁ hS₀₁
  let c : Fin N → D := fun j ↦ cuntzWords p t₁ t₂ (N - 1) ⟨j.val, by omega⟩
  let Q : Fin N → D := fun j ↦ c j * star (c j)
  let t1j : Fin N → D := fun j ↦ c j * t₁ * star (c j)
  let t2j : Fin N → D := fun j ↦ c j * t₂ * star (c j)
  have hO2j : ∀ j : Fin N, IsO2Corner (Q j) (t1j j) (t2j j) :=
    fun j ↦ isO2Corner_cuntzWord hO2 (N - 1) ⟨j.val, by omega⟩
  obtain ⟨hc_abs, hc_orth, hc_sum⟩ := cuntzWords_props hO2 (N - 1)
  have he₀_sa : star e₀ = e₀ := by simp [e₀, star_mul]
  have he₀_sq : e₀ * e₀ = e₀ := by
    dsimp only [e₀]
    calc S₀ * star S₀ * (S₀ * star S₀) = S₀ * (star S₀ * S₀) * star S₀ := by
          simp only [mul_assoc]
      _ = S₀ * star S₀ := by rw [hS₀, mul_one]
  have hQ_sa : ∀ j, star (Q j) = Q j := fun j ↦ (hO2j j).star_p
  have hQ_mul : ∀ i j, Q i * Q j = if i = j then Q i else 0 := fun i j ↦ by
    have hsc : star (c i) * c j = if i = j then p else 0 := by
      have h := hc_orth ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      by_cases hij : i = j
      · subst hij; simpa [c] using h
      · have hne : (⟨i.val, by omega⟩ : Fin (N - 1 + 1)) ≠ ⟨j.val, by omega⟩ :=
          fun h' ↦ hij (Fin.ext (by simpa using congrArg Fin.val h'))
        simpa [c, hij, hne] using h
    dsimp only [Q]
    calc c i * star (c i) * (c j * star (c j))
        = c i * (star (c i) * c j) * star (c j) := by simp only [mul_assoc]
      _ = c i * (if i = j then p else 0) * star (c j) := by rw [hsc]
      _ = if i = j then c i * star (c i) else 0 := by
          split_ifs with h
          · subst h; rw [(hc_abs ⟨i.val, by omega⟩).2]
          · simp
  have heQ : ∀ j, e₀ * Q j = 0 := fun j ↦ by
    have hep : e₀ * p = 0 := by
      dsimp only [e₀, p]; rw [twoIsoToO2P_def, mul_sub, mul_one, he₀_sq, sub_self]
    dsimp only [Q, c]
    rw [← (hc_abs ⟨j.val, by omega⟩).1, ← mul_assoc, ← mul_assoc, hep, zero_mul, zero_mul]
  have hsum_Q : ∑ j : Fin N, Q j = p := by
    let e : Fin N ≃ Fin (N - 1 + 1) :=
      { toFun := fun j ↦ ⟨j.val, by omega⟩
        invFun := fun k ↦ ⟨k.val, by omega⟩
        left_inv := fun _ ↦ Fin.ext rfl
        right_inv := fun _ ↦ Fin.ext rfl }
    rw [← Equiv.sum_comp e.symm]
    simpa [Q, c, e] using hc_sum
  have hsum_1 : e₀ + ∑ j : Fin N, Q j = 1 := by
    rw [hsum_Q]; dsimp only [e₀, p]; rw [twoIsoToO2P_def]; abel
  have hcomm : ∀ {x : D},
      Commute S₀ x → Commute (star S₀) x → Commute S₁ x → Commute (star S₁) x →
      Commute x e₀ ∧ ∀ j : Fin N,
        Commute x (Q j) ∧ Commute (Q j) x ∧
        Commute (t1j j) x ∧ Commute (star (t1j j)) x ∧
        Commute (t2j j) x ∧ Commute (star (t2j j)) x := by
    intro x h0 hs0 h1 hs1
    obtain ⟨hp, ht₁, hst₁, ht₂, hst₂⟩ := commute_twoIsoToO2 h0 hs0 h1 hs1
    refine ⟨(h0.mul_left hs0).symm, fun j ↦ ?_⟩
    obtain ⟨hc1, hc2⟩ := commute_cuntzWords hO2 hp ht₁ hst₁ ht₂ hst₂ (N - 1) ⟨j.val, by omega⟩
    have hst1j : star (t1j j) = c j * star t₁ * star (c j) := by
      simp [t1j, star_mul, mul_assoc]
    have hst2j : star (t2j j) = c j * star t₂ * star (c j) := by
      simp [t2j, star_mul, mul_assoc]
    exact ⟨(hc1.mul_left hc2).symm, hc1.mul_left hc2,
      (hc1.mul_left ht₁).mul_left hc2, by rw [hst1j]; exact (hc1.mul_left hst₁).mul_left hc2,
      (hc1.mul_left ht₂).mul_left hc2, by rw [hst2j]; exact (hc1.mul_left hst₂).mul_left hc2⟩
  exact ⟨S₀, S₁, hS₀, hS₁, hS₀₁, e₀, rfl, he₀_sa, he₀_sq, Q, t1j, t2j, hO2j, hQ_sa, hQ_mul,
    heQ, hsum_1, fun _ ↦ rfl, hcomm⟩

/-- Givens tracking estimate stated directly on an `O2CornerFrame D N`. -/
theorem O2CornerFrame.exists_givensTrack {N : ℕ} (hN : 0 < N) (fr : O2CornerFrame D N) :
    ∃ (s : Fin (N + 1) → D) (hs : IsOrthoIsometries s),
      ∀ (x : I → D),
        (∀ t : I, Commute (x t) fr.S₀ ∧ Commute (x t) (star fr.S₀) ∧
          Commute (x t) fr.S₁ ∧ Commute (x t) (star fr.S₁)) →
        ∀ {δ : ℝ}, 0 ≤ δ →
        (∀ t₁ t₂ : I, |(N : ℝ) * (t₁ : ℝ) - (N : ℝ) * (t₂ : ℝ)| ≤ 1 → ‖x t₁ - x t₂‖ ≤ δ) →
        ∀ t : I,
          let grid : Fin (N + 1) → I := fun i ↦
            ⟨(i.val : ℝ) / (N : ℝ), by positivity,
              div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg N)⟩
          ‖(givensTrackPath hN hs t : D) *
              (x 0 * fr.e₀ + ∑ j : Fin N, x (grid j.succ) * fr.Q j) *
              star (givensTrackPath hN hs t : D) -
            (x t * fr.e₀ + ∑ j : Fin N, x (grid j.succ) * fr.Q j)‖ ≤ 2 * δ := by
  obtain ⟨hs, hgiv⟩ := norm_givensTrackPath_o2Corners_sub hN fr.hS₀ fr.hS₁ fr.hS₀₁
  refine ⟨_, hs, fun x hx {δ} hδ hosc t ↦ ?_⟩
  have hsum : ∀ u : I, x u * fr.e₀ + ∑ j : Fin N, x (⟨(j.succ.val : ℝ) / (N : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.succ.isLt)
          (Nat.cast_nonneg N)⟩ : I) *
        fr.Q j =
      x u * (fr.S₀ * star fr.S₀) + ∑ j : Fin N,
        x (⟨(j.succ.val : ℝ) / (N : ℝ), by positivity,
          div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.succ.isLt)
            (Nat.cast_nonneg N)⟩ : I) *
          (cuntzWords (twoIsoToO2P fr.S₀) (twoIsoToO2T₁ fr.S₀ fr.S₁)
            (twoIsoToO2T₂ fr.S₀ fr.S₁) (N - 1) ⟨j.val, by omega⟩ *
          star (cuntzWords (twoIsoToO2P fr.S₀) (twoIsoToO2T₁ fr.S₀ fr.S₁)
            (twoIsoToO2T₂ fr.S₀ fr.S₁) (N - 1) ⟨j.val, by omega⟩)) := by
    intro u
    rw [fr.he₀_eq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fr.hQ_eq j]
  simpa only [hsum 0, hsum t] using hgiv x hx hδ hosc t

end O2CornerFrameOps

section GabeExact

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Exact Gabe corner unitary intertwining on a single `O₂`-corner `Q j` in `B_∞`. -/
lemma gabeCorner_exact_intertwine {N : ℕ} (fr : O2CornerFrame (CStarSequenceAlgebra B) N)
    (hcomm_B : ∀ b : B,
      Commute fr.S₀ (seqIota B b) ∧ Commute (star fr.S₀) (seqIota B b) ∧
      Commute fr.S₁ (seqIota B b) ∧ Commute (star fr.S₁) (seqIota B b))
    (j : Fin N) (α β : A →⋆ₐ[ℂ] B) (Vj Wj : CStarSequenceAlgebra B)
    (hVj : star Vj * Vj = 1) (hWj : star Wj * Wj = 1)
    (hVi : ∀ a, Vj * seqIota B (α a) = seqIota B (β a) * Vj)
    (hWi : ∀ a, Wj * seqIota B (β a) = seqIota B (α a) * Wj)
    (hVc : Commute Vj (fr.Q j)) (hWc : Commute Wj (fr.Q j)) :
    let u := gabeCornerUnitary (fr.Q j) (fr.t1 j) (fr.t2 j) (Vj * fr.Q j) (Wj * fr.Q j)
    (fr.Q j * u = u ∧ u * fr.Q j = u ∧ star u * u = fr.Q j ∧ u * star u = fr.Q j) ∧
    ∀ a : A, u * (seqIota B (α a) * fr.Q j) * star u = seqIota B (β a) * fr.Q j := by
  let _ : PartialOrder (CStarSequenceAlgebra B) := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing (CStarSequenceAlgebra B) := CStarAlgebra.spectralOrderedRing _
  have hq2 : fr.Q j * fr.Q j = fr.Q j := (fr.hO2 j).p_mul_p
  have hv : star (Vj * fr.Q j) * (Vj * fr.Q j) = fr.Q j := by
    rw [star_mul, fr.hQ_sa j]
    calc fr.Q j * star Vj * (Vj * fr.Q j) = fr.Q j * (star Vj * Vj) * fr.Q j := by
          simp only [mul_assoc]
      _ = fr.Q j * fr.Q j := by rw [hVj, mul_one]
      _ = fr.Q j := hq2
  have hqv : fr.Q j * (Vj * fr.Q j) = Vj * fr.Q j := by
    rw [← mul_assoc, hVc.symm.eq, mul_assoc, hq2]
  have hvq : (Vj * fr.Q j) * fr.Q j = Vj * fr.Q j := by rw [mul_assoc, hq2]
  have hw : star (Wj * fr.Q j) * (Wj * fr.Q j) = fr.Q j := by
    rw [star_mul, fr.hQ_sa j]
    calc fr.Q j * star Wj * (Wj * fr.Q j) = fr.Q j * (star Wj * Wj) * fr.Q j := by
          simp only [mul_assoc]
      _ = fr.Q j * fr.Q j := by rw [hWj, mul_one]
      _ = fr.Q j := hq2
  have hqw : fr.Q j * (Wj * fr.Q j) = Wj * fr.Q j := by
    rw [← mul_assoc, hWc.symm.eq, mul_assoc, hq2]
  have hwq : (Wj * fr.Q j) * fr.Q j = Wj * fr.Q j := by rw [mul_assoc, hq2]
  refine ⟨gabeCornerUnitary_props (fr.hO2 j) hv hqv hvq hw hqw hwq, fun a ↦ ?_⟩
  obtain ⟨h0a, hs0a, h1a, hs1a⟩ := hcomm_B (α a)
  obtain ⟨_, hfa⟩ := fr.hcomm h0a hs0a h1a hs1a
  obtain ⟨h0b, hs0b, h1b, hs1b⟩ := hcomm_B (β a)
  obtain ⟨_, hfb⟩ := fr.hcomm h0b hs0b h1b hs1b
  have hqa : fr.Q j * (seqIota B (α a) * fr.Q j) = seqIota B (α a) * fr.Q j := by
    rw [← mul_assoc, (hfa j).1.symm.eq, mul_assoc, hq2]
  have haq : (seqIota B (α a) * fr.Q j) * fr.Q j = seqIota B (α a) * fr.Q j := by
    rw [mul_assoc, hq2]
  have hqb : fr.Q j * (seqIota B (β a) * fr.Q j) = seqIota B (β a) * fr.Q j := by
    rw [← mul_assoc, (hfb j).1.symm.eq, mul_assoc, hq2]
  have hbq : (seqIota B (β a) * fr.Q j) * fr.Q j = seqIota B (β a) * fr.Q j := by
    rw [mul_assoc, hq2]
  have hst1Q : Commute (star (fr.t1 j)) (fr.Q j) := by
    rw [Commute, SemiconjBy, (fr.hO2 j).star_t₁_mul_p, (fr.hO2 j).p_mul_star_t₁]
  have hst2Q : Commute (star (fr.t2 j)) (fr.Q j) := by
    rw [Commute, SemiconjBy, (fr.hO2 j).star_t₂_mul_p, (fr.hO2 j).p_mul_star_t₂]
  have hbound := norm_gabeCornerUnitary_conj_le (fr.hO2 j) hv hqv hvq hw hqw hwq
    hqa haq hqb hbq ((hfa j).2.2.2.1.mul_right hst1Q) ((hfa j).2.2.2.2.2.mul_right hst2Q)
    ((hfb j).2.2.2.1.mul_right hst1Q) ((hfb j).2.2.2.2.2.mul_right hst2Q)
  have hVi_s : star Vj * seqIota B (β a) = seqIota B (α a) * star Vj := by
    have := congrArg star (hVi (star a)); simpa [star_mul, map_star] using this.symm
  have hWi_s : star Wj * seqIota B (α a) = seqIota B (β a) * star Wj := by
    have := congrArg star (hWi (star a)); simpa [star_mul, map_star] using this.symm
  have hsVc : Commute (star Vj) (fr.Q j) := by
    rw [Commute, SemiconjBy]
    have := congrArg star hVc.eq; simpa [star_mul, fr.hQ_sa j] using this.symm
  have hsWc : Commute (star Wj) (fr.Q j) := by
    rw [Commute, SemiconjBy]
    have := congrArg star hWc.eq; simpa [star_mul, fr.hQ_sa j] using this.symm
  have h1 : (Vj * fr.Q j) * (seqIota B (α a) * fr.Q j) -
      (seqIota B (β a) * fr.Q j) * (Vj * fr.Q j) = 0 := by
    calc (Vj * fr.Q j) * (seqIota B (α a) * fr.Q j) -
            (seqIota B (β a) * fr.Q j) * (Vj * fr.Q j)
        = Vj * (fr.Q j * seqIota B (α a)) * fr.Q j -
            seqIota B (β a) * (fr.Q j * Vj) * fr.Q j := by simp only [mul_assoc]
      _ = (Vj * seqIota B (α a)) * (fr.Q j * fr.Q j) -
            (seqIota B (β a) * Vj) * (fr.Q j * fr.Q j) := by
          rw [(hfa j).1.symm.eq, hVc.symm.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hVi a, sub_self]
  have h2 : star (Vj * fr.Q j) * (seqIota B (β a) * fr.Q j) -
      (seqIota B (α a) * fr.Q j) * star (Vj * fr.Q j) = 0 := by
    rw [star_mul, fr.hQ_sa j]
    calc fr.Q j * star Vj * (seqIota B (β a) * fr.Q j) -
            seqIota B (α a) * fr.Q j * (fr.Q j * star Vj)
        = (fr.Q j * star Vj) * (seqIota B (β a) * fr.Q j) -
            seqIota B (α a) * (fr.Q j * fr.Q j) * star Vj := by simp only [mul_assoc]
      _ = (star Vj * fr.Q j) * (seqIota B (β a) * fr.Q j) -
            seqIota B (α a) * fr.Q j * star Vj := by rw [hsVc.symm.eq, hq2]
      _ = star Vj * (fr.Q j * seqIota B (β a)) * fr.Q j -
            seqIota B (α a) * (fr.Q j * star Vj) := by simp only [mul_assoc]
      _ = (star Vj * seqIota B (β a)) * (fr.Q j * fr.Q j) -
            (seqIota B (α a) * star Vj) * fr.Q j := by
          rw [(hfb j).1.symm.eq, hsVc.symm.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hVi_s, hq2, sub_self]
  have h3 : (Wj * fr.Q j) * (seqIota B (β a) * fr.Q j) -
      (seqIota B (α a) * fr.Q j) * (Wj * fr.Q j) = 0 := by
    calc (Wj * fr.Q j) * (seqIota B (β a) * fr.Q j) -
            (seqIota B (α a) * fr.Q j) * (Wj * fr.Q j)
        = Wj * (fr.Q j * seqIota B (β a)) * fr.Q j -
            seqIota B (α a) * (fr.Q j * Wj) * fr.Q j := by simp only [mul_assoc]
      _ = (Wj * seqIota B (β a)) * (fr.Q j * fr.Q j) -
            (seqIota B (α a) * Wj) * (fr.Q j * fr.Q j) := by
          rw [(hfb j).1.symm.eq, hWc.symm.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hWi a, sub_self]
  have h4 : star (Wj * fr.Q j) * (seqIota B (α a) * fr.Q j) -
      (seqIota B (β a) * fr.Q j) * star (Wj * fr.Q j) = 0 := by
    rw [star_mul, fr.hQ_sa j]
    calc fr.Q j * star Wj * (seqIota B (α a) * fr.Q j) -
            seqIota B (β a) * fr.Q j * (fr.Q j * star Wj)
        = (fr.Q j * star Wj) * (seqIota B (α a) * fr.Q j) -
            seqIota B (β a) * (fr.Q j * fr.Q j) * star Wj := by simp only [mul_assoc]
      _ = (star Wj * fr.Q j) * (seqIota B (α a) * fr.Q j) -
            seqIota B (β a) * fr.Q j * star Wj := by rw [hsWc.symm.eq, hq2]
      _ = star Wj * (fr.Q j * seqIota B (α a)) * fr.Q j -
            seqIota B (β a) * (fr.Q j * star Wj) := by simp only [mul_assoc]
      _ = (star Wj * seqIota B (α a)) * (fr.Q j * fr.Q j) -
            (seqIota B (β a) * star Wj) * fr.Q j := by
          rw [(hfa j).1.symm.eq, hsWc.symm.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hWi_s, hq2, sub_self]
  rw [h1, h2, h3, h4] at hbound
  simp only [norm_zero, add_zero, mul_zero] at hbound
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))

end GabeExact

section StageOne

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Stage 1 (Homotopy Implies Approximate Unitary Equivalence)**:
if `φ, ψ : A →⋆ₐ[ℂ] B` are homotopic unital `*`-homomorphisms between unital Kirchberg algebras,
then for every finite set `F : Finset A` and `ε > 0` there is a unitary `u : unitary B` with
`‖u * φ a * star u - ψ a‖ < ε` for all `a ∈ F`. -/
theorem homotopy_approxUnitaryEquiv
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B)
    {φ ψ : A →⋆ₐ[ℂ] B} (h : HomotopicStarAlgHom φ ψ)
    (F : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : unitary B, ∀ a ∈ F, ‖(u : B) * φ a * star (u : B) - ψ a‖ < ε := by
  rcases h with ⟨H, hH_cont, hH0, hH1⟩
  let δ : ℝ := ε / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN, hosc⟩ := exists_uniform_grid_osc H hH_cont F hδ
  let grid : Fin (N + 1) → I := fun i ↦
    ⟨(i.val : ℝ) / (N : ℝ), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg N)⟩
  let E := CStarSequenceAlgebra B
  -- Exact isometry intertwiners in `E = B_∞` via nuclear excision
  have hV_ex : ∀ j : Fin N, ∃ v : E, star v * v = 1 ∧
      ∀ a : A, v * seqIota B (φ a) = seqIota B (H (grid j.succ) a) * v :=
    fun j ↦ exists_seqAlg_intertwining_isometry hA hB.2.2 φ (H (grid j.succ))
  have hW_ex : ∀ j : Fin N, ∃ w : E, star w * w = 1 ∧
      ∀ a : A, w * seqIota B (H (grid j.succ) a) = seqIota B (φ a) * w :=
    fun j ↦ exists_seqAlg_intertwining_isometry hA hB.2.2 (H (grid j.succ)) φ
  have hV'_ex : ∀ j : Fin N, ∃ v : E, star v * v = 1 ∧
      ∀ a : A, v * seqIota B (ψ a) = seqIota B (H (grid j.succ) a) * v :=
    fun j ↦ exists_seqAlg_intertwining_isometry hA hB.2.2 ψ (H (grid j.succ))
  have hW'_ex : ∀ j : Fin N, ∃ w : E, star w * w = 1 ∧
      ∀ a : A, w * seqIota B (H (grid j.succ) a) = seqIota B (ψ a) * w :=
    fun j ↦ exists_seqAlg_intertwining_isometry hA hB.2.2 (H (grid j.succ)) ψ
  choose V hV_iso hV_int using hV_ex
  choose W hW_iso hW_int using hW_ex
  choose V' hV'_iso hV'_int using hV'_ex
  choose W' hW'_iso hW'_int using hW'_ex
  let X : Fin (4 * N) → E := fun idx ↦
    let q := idx.val / N
    let r : Fin N := ⟨idx.val % N, Nat.mod_lt _ hN⟩
    if q = 0 then V r else if q = 1 then W r else if q = 2 then V' r else W' r
  obtain ⟨S₀, S₁, hS₀, hS₁, hS₀₁, hS_B, hS_X⟩ :=
    exists_ortho_isometries_comm_seqIota_and_fin hB X
  let fr : O2CornerFrame E N := O2CornerFrame.ofTwoIso hN hS₀ hS₁ hS₀₁
  have hcomm_B : ∀ b : B,
      Commute fr.S₀ (seqIota B b) ∧ Commute (star fr.S₀) (seqIota B b) ∧
      Commute fr.S₁ (seqIota B b) ∧ Commute (star fr.S₁) (seqIota B b) := fun b ↦ by
    refine ⟨(hS_B b).1, ?_, (hS_B b).2, ?_⟩
    · change star S₀ * seqIota B b = seqIota B b * star S₀
      have := congrArg star ((hS_B (star b)).1.eq)
      simpa [star_mul, map_star] using this.symm
    · change star S₁ * seqIota B b = seqIota B b * star S₁
      have := congrArg star ((hS_B (star b)).2.eq)
      simpa [star_mul, map_star] using this.symm
  have hX_comm : ∀ j : Fin N,
      Commute (V j) (fr.Q j) ∧ Commute (W j) (fr.Q j) ∧
      Commute (V' j) (fr.Q j) ∧ Commute (W' j) (fr.Q j) := by
    intro j
    have extract : ∀ i : Fin (4 * N), Commute (X i) (fr.Q j) := fun i ↦ by
      obtain ⟨c0, cs0, c1, cs1⟩ := hS_X i
      have h0s : Commute (star S₀) (X i) := by
        rw [Commute, SemiconjBy]; have := congrArg star cs0.eq; simpa [star_mul] using this.symm
      have h1s : Commute (star S₁) (X i) := by
        rw [Commute, SemiconjBy]; have := congrArg star cs1.eq; simpa [star_mul] using this.symm
      exact ((fr.hcomm c0 h0s c1 h1s).2 j).1
    have h0 : X ⟨j.val, by omega⟩ = V j := by
      have hd : j.val / N = 0 := Nat.div_eq_of_lt j.isLt
      have hr : (⟨j.val % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt j.isLt)
      dsimp only [X]; rw [hd, hr]; simp
    have h1 : X ⟨N + j.val, by omega⟩ = W j := by
      have hd : (N + j.val) / N = 1 := by
        rw [add_comm, Nat.add_div_right _ hN, Nat.div_eq_of_lt j.isLt, zero_add]
      have hr : (⟨(N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
        Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt])
      dsimp only [X]; rw [hd, hr]; simp
    have h2 : X ⟨2 * N + j.val, by omega⟩ = V' j := by
      have hd : (2 * N + j.val) / N = 2 := by
        rw [mul_comm 2 N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
      have hr : (⟨(2 * N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
        Fin.ext (by dsimp only; rw [mul_comm 2 N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
      dsimp only [X]; rw [hd, hr]; simp
    have h3 : X ⟨3 * N + j.val, by omega⟩ = W' j := by
      have hd : (3 * N + j.val) / N = 3 := by
        rw [mul_comm 3 N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
      have hr : (⟨(3 * N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
        Fin.ext (by dsimp only; rw [mul_comm 3 N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
      dsimp only [X]; rw [hd, hr]; simp
    exact ⟨h0 ▸ extract ⟨j.val, by omega⟩, h1 ▸ extract ⟨N + j.val, by omega⟩,
      h2 ▸ extract ⟨2 * N + j.val, by omega⟩, h3 ▸ extract ⟨3 * N + j.val, by omega⟩⟩
  let u0 : Fin N → E := fun j ↦
    gabeCornerUnitary (fr.Q j) (fr.t1 j) (fr.t2 j) (V j * fr.Q j) (W j * fr.Q j)
  let u1 : Fin N → E := fun j ↦
    gabeCornerUnitary (fr.Q j) (fr.t1 j) (fr.t2 j) (V' j * fr.Q j) (W' j * fr.Q j)
  have hu0_spec : ∀ j : Fin N,
      (fr.Q j * u0 j = u0 j ∧ u0 j * fr.Q j = u0 j ∧
        star (u0 j) * u0 j = fr.Q j ∧ u0 j * star (u0 j) = fr.Q j) ∧
      ∀ a : A, u0 j * (seqIota B (φ a) * fr.Q j) * star (u0 j) =
        seqIota B (H (grid j.succ) a) * fr.Q j := fun j ↦
    gabeCorner_exact_intertwine fr hcomm_B j φ (H (grid j.succ)) (V j) (W j)
      (hV_iso j) (hW_iso j) (hV_int j) (hW_int j) (hX_comm j).1 (hX_comm j).2.1
  have hu1_spec : ∀ j : Fin N,
      (fr.Q j * u1 j = u1 j ∧ u1 j * fr.Q j = u1 j ∧
        star (u1 j) * u1 j = fr.Q j ∧ u1 j * star (u1 j) = fr.Q j) ∧
      ∀ a : A, u1 j * (seqIota B (ψ a) * fr.Q j) * star (u1 j) =
        seqIota B (H (grid j.succ) a) * fr.Q j := fun j ↦
    gabeCorner_exact_intertwine fr hcomm_B j ψ (H (grid j.succ)) (V' j) (W' j)
      (hV'_iso j) (hW'_iso j) (hV'_int j) (hW'_int j) (hX_comm j).2.2.1 (hX_comm j).2.2.2
  let U0 : unitary E :=
    ⟨fr.e₀ + ∑ j : Fin N, u0 j,
      sum_cornerUnitaries_mem_unitary fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ fr.hsum_1
        (fun j ↦ (hu0_spec j).1)⟩
  let U1 : unitary E :=
    ⟨fr.e₀ + ∑ j : Fin N, u1 j,
      sum_cornerUnitaries_mem_unitary fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ fr.hsum_1
        (fun j ↦ (hu1_spec j).1)⟩
  obtain ⟨s, hs, hgiv⟩ := fr.exists_givensTrack hN
  let Z : unitary E := star U1 * givensTrackPath hN hs 1 * U0
  have hZ_est : ∀ a ∈ F,
      ‖(Z : E) * seqIota B (φ a) * star (Z : E) - seqIota B (ψ a)‖ < 3 * δ := by
    intro a ha
    have hU0_act : (U0 : E) * seqIota B (φ a) * star (U0 : E) =
        seqIota B (H 0 a) * fr.e₀ + ∑ j : Fin N, seqIota B (H (grid j.succ) a) * fr.Q j := by
      obtain ⟨h0, hs0, h1, hs1⟩ := hcomm_B (φ a)
      obtain ⟨hxe, hxQ⟩ := fr.hcomm h0 hs0 h1 hs1
      change (fr.e₀ + ∑ j : Fin N, u0 j) * seqIota B (φ a) * star (fr.e₀ + ∑ j : Fin N, u0 j) = _
      rw [sum_cornerUnitaries_conj fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ
        (fun j ↦ (hu0_spec j).1) hxe (fun j ↦ (hxQ j).1), hH0]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hu0_spec j).2 a
    have hU1_act : (U1 : E) * seqIota B (ψ a) * star (U1 : E) =
        seqIota B (H 1 a) * fr.e₀ + ∑ j : Fin N, seqIota B (H (grid j.succ) a) * fr.Q j := by
      obtain ⟨h0, hs0, h1, hs1⟩ := hcomm_B (ψ a)
      obtain ⟨hxe, hxQ⟩ := fr.hcomm h0 hs0 h1 hs1
      change (fr.e₀ + ∑ j : Fin N, u1 j) * seqIota B (ψ a) * star (fr.e₀ + ∑ j : Fin N, u1 j) = _
      rw [sum_cornerUnitaries_conj fr.he₀_sa fr.he₀_sq fr.hQ_sa fr.hQ_mul fr.heQ
        (fun j ↦ (hu1_spec j).1) hxe (fun j ↦ (hxQ j).1), hH1]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hu1_spec j).2 a
    have hG_bound :
        ‖(givensTrackPath hN hs 1 : E) * ((U0 : E) * seqIota B (φ a) * star (U0 : E)) *
            star (givensTrackPath hN hs 1 : E) -
          (U1 : E) * seqIota B (ψ a) * star (U1 : E)‖ ≤ 2 * δ := by
      rw [hU0_act, hU1_act]
      refine hgiv (fun t ↦ seqIota B (H t a)) (fun t ↦ ?_) hδ.le (fun t₁ t₂ hclose ↦ ?_) 1
      · obtain ⟨h0, hs0, h1, hs1⟩ := hcomm_B (H t a)
        exact ⟨h0.symm, hs0.symm, h1.symm, hs1.symm⟩
      · rw [← map_sub, norm_seqIota]; exact hosc a ha t₁ t₂ hclose
    have hrew : (Z : E) * seqIota B (φ a) * star (Z : E) - seqIota B (ψ a) =
        star (U1 : E) *
          ((givensTrackPath hN hs 1 : E) * ((U0 : E) * seqIota B (φ a) * star (U0 : E)) *
              star (givensTrackPath hN hs 1 : E) -
            (U1 : E) * seqIota B (ψ a) * star (U1 : E)) * (U1 : E) := by
      have hU1l : star (U1 : E) * (U1 : E) = 1 := U1.property.1
      simp only [Z, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
      calc star (U1 : E) * (givensTrackPath hN hs 1 : E) * (U0 : E) * seqIota B (φ a) *
              (star (U0 : E) * (star (givensTrackPath hN hs 1 : E) * (U1 : E))) -
            seqIota B (ψ a)
          = star (U1 : E) * (givensTrackPath hN hs 1 : E) *
              ((U0 : E) * seqIota B (φ a) * star (U0 : E)) *
              star (givensTrackPath hN hs 1 : E) * (U1 : E) -
            (star (U1 : E) * (U1 : E)) * seqIota B (ψ a) * (star (U1 : E) * (U1 : E)) := by
              rw [hU1l]; noncomm_ring
        _ = _ := by noncomm_ring
    have hnorm_U1 : ∀ x : E, ‖star (U1 : E) * x * (U1 : E)‖ = ‖x‖ := fun x ↦ by
      simpa [Unitary.coe_star] using norm_unitaryConj (star U1) x
    rw [hrew, hnorm_U1]
    linarith
  obtain ⟨u, hu⟩ := exists_unitary_lift_of_seqUnitary (fun a ↦ φ a) (fun a ↦ ψ a) F
    (by positivity : 0 < 2 * δ) Z (fun a ha ↦ hZ_est a ha)
  refine ⟨u, fun a ha ↦ ?_⟩
  have h1 := hu a ha
  dsimp [δ] at h1
  linarith

end StageOne

end CStarAlgebra.Kirchberg
