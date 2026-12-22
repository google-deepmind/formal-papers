module

public import PaperLib.Combinatorics.HypergraphRegularity.LinearRemoval

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Coprime-Minor Linear-System Removal and Arithmetic Progressions

Constructs the `(k - 2) × k` integer arithmetic-progression matrix `Matrix.arithProgSystemMatrix k`
for `k ≥ 3`, proves that its maximal-minor gcd equals `1`, characterizes its solution set in any
additive abelian group `G` as the `k`-term arithmetic progressions `ℓ ↦ x + (ℓ : ℕ) • d` with
unique parameters `(x, d) = (y 0, y 1 - y 0)`, and deduces uniform Varnavides-type counting lower
bounds for both all `k`-term progressions and nonzero-difference progressions (`d ≠ 0`) across
arbitrary finite abelian groups via `Matrix.abelian_linear_removal_diag_removed`, together with
hypothesis-sharpness refutations.

## Main declarations

* `Matrix.arithProgSystemMatrix`, `Matrix.arithProgSystemMatrix_def`,
  `Matrix.arithProgSystemMatrix_apply`, `Matrix.arithProgSystemMatrix_three`: canonical
  `(k - 2) × k` integer matrix encoding `k`-term arithmetic progressions, coinciding with
  `Matrix.threeAPMatrix` at `k = 3`.
* `Matrix.minorGcd_arithProgSystemMatrix_eq_one`: maximal-minor gcd `1` for every `k ≥ 3`.
* `Matrix.arithProg_params_unique`, `Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff`,
  `Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff_eq`,
  `Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff_existsUnique`: solution-set
  characterization and parameter uniqueness in arbitrary additive abelian groups.
* `AddCommGroup.card_arithProg_eq_card_filter_arithProgSystemMatrix`,
  `AddCommGroup.card_arithProg_three_eq_card_threeAP`: cardinality bijections between `G × G`
  progression pairs and solutions to `Matrix.arithProgSystemMatrix k`.
* `AddCommGroup.exists_card_arithProg_ge`: Varnavides `k`-AP counting lower bound
  `c * |G| ^ 2` in every finite abelian group.
* `AddCommGroup.exists_card_nontrivial_arithProg_ge`: nonzero-difference `k`-AP counting lower
  bound `c * |G| ^ 2` for finite abelian groups of order `|G| ≥ N₀`.
* `AddCommGroup.not_exists_card_arithProg_ge_zero_eta`,
  `AddCommGroup.not_exists_card_arithProg_ge_zero_eta_forall`,
  `AddCommGroup.no_nontrivial_arithProg_zmod_prime`,
  `AddCommGroup.no_nontrivial_arithProg_zmod_two`,
  `AddCommGroup.no_nontrivial_arithProg_zmod_three`,
  `AddCommGroup.no_nontrivial_arithProg_zmod_five`,
  `AddCommGroup.not_exists_card_nontrivial_arithProg_ge_without_large_card`,
  `AddCommGroup.no_inj_arithProg_zmod_two`: hypothesis-sharpness refutations for `0 < η`, `N₀`,
  and injective tuples in characteristic `2`.

## References

* Jop Briët, Davi Castro-Silva, *On the threshold for Szemer\'edi's theorem with random
  differences*, arXiv:2304.03234 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Matrix

/-! ### Progression Matrix, Maximal-Minor GCD, and Abelian Solution Set -/

/-- The `(k - 2) × k` integer matrix encoding `k`-term arithmetic progressions: row `i` represents
`((i : ℕ) + 1) • y 0 - ((i : ℕ) + 2) • y 1 + y (i + 2) = 0`. -/
def arithProgSystemMatrix (k : ℕ) : Matrix (Fin (k - 2)) (Fin k) ℤ :=
  Matrix.of fun (i : Fin (k - 2)) (j : Fin k) ↦
    if (j : ℕ) = 0 then ((i : ℕ) + 1 : ℤ)
    else if (j : ℕ) = 1 then -((i : ℕ) + 2 : ℤ)
    else if (j : ℕ) = (i : ℕ) + 2 then 1
    else 0

/-- Definitional constructor formula for `Matrix.arithProgSystemMatrix`. -/
theorem arithProgSystemMatrix_def (k : ℕ) :
    arithProgSystemMatrix k = Matrix.of fun (i : Fin (k - 2)) (j : Fin k) ↦
      if (j : ℕ) = 0 then ((i : ℕ) + 1 : ℤ)
      else if (j : ℕ) = 1 then -((i : ℕ) + 2 : ℤ)
      else if (j : ℕ) = (i : ℕ) + 2 then 1
      else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.arithProgSystemMatrix`. -/
@[simp, grind =]
theorem arithProgSystemMatrix_apply (k : ℕ) (i : Fin (k - 2)) (j : Fin k) :
    arithProgSystemMatrix k i j =
      if (j : ℕ) = 0 then ((i : ℕ) + 1 : ℤ)
      else if (j : ℕ) = 1 then -((i : ℕ) + 2 : ℤ)
      else if (j : ℕ) = (i : ℕ) + 2 then 1
      else 0 := by
  rfl

/-- At `k = 3`, `Matrix.arithProgSystemMatrix 3` coincides with `Matrix.threeAPMatrix`. -/
theorem arithProgSystemMatrix_three : arithProgSystemMatrix 3 = threeAPMatrix := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [arithProgSystemMatrix_apply, threeAPMatrix_apply]

/-- For every `k ≥ 3`, the arithmetic-progression matrix `Matrix.arithProgSystemMatrix k` has
maximal-minor gcd equal to `1`. -/
theorem minorGcd_arithProgSystemMatrix_eq_one {k : ℕ} (hk : 3 ≤ k) :
    (arithProgSystemMatrix k).minorGcd = 1 := by
  let e : Fin (k - 2) ↪ Fin k :=
    ⟨fun i ↦ (i.addNat 2).cast (by omega), fun i₁ i₂ h ↦ by
      have hval := congrArg Fin.val h
      simp only [Fin.val_cast, Fin.val_addNat] at hval
      exact Fin.ext (by omega)⟩
  have hsub : (arithProgSystemMatrix k).submatrix id e =
      (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℤ) := by
    ext i r
    have he : (e r : ℕ) = (r : ℕ) + 2 := rfl
    simp only [submatrix_apply, id_eq, arithProgSystemMatrix_apply, Matrix.one_apply, he]
    have hne0 : (r : ℕ) + 2 ≠ 0 := by omega
    have hne1 : (r : ℕ) + 2 ≠ 1 := by omega
    simp only [hne0, ↓reduceIte, hne1]
    by_cases hir : i = r
    · subst hir; simp
    · have hne2 : (r : ℕ) ≠ (i : ℕ) := fun h ↦ hir (Fin.ext h.symm)
      simp [hne2, hir]
  have hdet : ((arithProgSystemMatrix k).submatrix id e).det = 1 := by
    rw [hsub, det_one]
  exact Int.eq_one_of_dvd_one (minorGcd_nonneg _) (hdet ▸ minorGcd_dvd _ e)

private lemma sum_arithProgSystemMatrix_smul {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 3 ≤ k)
    (i : Fin (k - 2)) (y : Fin k → G) :
    ∑ j : Fin k, arithProgSystemMatrix k i j • y j =
      ((i : ℕ) + 1 : ℤ) • y ⟨0, by omega⟩ +
        (-((i : ℕ) + 2 : ℤ)) • y ⟨1, by omega⟩ + y ⟨(i : ℕ) + 2, by omega⟩ := by
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let j₂ : Fin k := ⟨(i : ℕ) + 2, by omega⟩
  have h01 : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
  have h02 : j₀ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₂] at hv; omega
  have h12 : j₁ ≠ j₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₁, j₂] at hv; omega
  have hsub : ∑ j : Fin k, arithProgSystemMatrix k i j • y j =
      ∑ j ∈ ({j₀, j₁, j₂} : Finset (Fin k)), arithProgSystemMatrix k i j • y j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
    have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
    have hj2 : (j : ℕ) ≠ (i : ℕ) + 2 := fun h ↦ hj.2.2 (Fin.ext h)
    simp [arithProgSystemMatrix_apply, hj0, hj1, hj2]
  have hnot0 : j₀ ∉ ({j₁, j₂} : Finset (Fin k)) := by
    simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]
  have hnot1 : j₁ ∉ ({j₂} : Finset (Fin k)) := by
    simp [Finset.mem_singleton, h12]
  rw [hsub, Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_singleton]
  have ha0 : arithProgSystemMatrix k i j₀ = ((i : ℕ) + 1 : ℤ) := by
    simp [arithProgSystemMatrix_apply, j₀]
  have ha1 : arithProgSystemMatrix k i j₁ = -((i : ℕ) + 2 : ℤ) := by
    simp [arithProgSystemMatrix_apply, j₁]
  have ha2 : arithProgSystemMatrix k i j₂ = 1 := by
    have hne1 : (j₂ : ℕ) ≠ 1 := by dsimp [j₂]; omega
    simp [arithProgSystemMatrix_apply, j₂, hne1]
  rw [ha0, ha1, ha2, one_zsmul, add_assoc]

/-- The initial term `x` and common difference `d` of an arithmetic progression `ℓ ↦ x + ℓ • d`
of length `k ≥ 2` in an additive abelian group are uniquely determined by its first two terms. -/
theorem arithProg_params_unique {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 2 ≤ k)
    {y : Fin k → G} {x d : G} (hy : ∀ ℓ : Fin k, y ℓ = x + (ℓ : ℕ) • d) :
    x = y ⟨0, by omega⟩ ∧ d = y ⟨1, by omega⟩ - y ⟨0, by omega⟩ := by
  have h0 := hy ⟨0, by omega⟩
  have h1 := hy ⟨1, by omega⟩
  simp only [zero_smul, add_zero, one_smul] at h0 h1
  refine ⟨h0.symm, ?_⟩
  rw [h0, h1]
  abel

/-- A tuple `y : Fin k → G` (`k ≥ 3`) in an additive abelian group satisfies the homogeneous
linear system of `Matrix.arithProgSystemMatrix k` if and only if `y` is a `k`-term arithmetic
progression `ℓ ↦ x + (ℓ : ℕ) • d`. -/
theorem arithProgSystemMatrix_sum_smul_eq_zero_iff {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 3 ≤ k)
    (y : Fin k → G) :
    (∀ i : Fin (k - 2), ∑ j : Fin k, arithProgSystemMatrix k i j • y j = 0) ↔
      ∃ x d : G, ∀ ℓ : Fin k, y ℓ = x + (ℓ : ℕ) • d := by
  constructor
  · intro hy
    refine ⟨y ⟨0, by omega⟩, y ⟨1, by omega⟩ - y ⟨0, by omega⟩, fun ℓ ↦ ?_⟩
    by_cases h0 : (ℓ : ℕ) = 0
    · have hℓ : ℓ = ⟨0, by omega⟩ := Fin.ext h0
      rw [hℓ]; simp
    · by_cases h1 : (ℓ : ℕ) = 1
      · have hℓ : ℓ = ⟨1, by omega⟩ := Fin.ext h1
        rw [hℓ]; simp
      · let i : Fin (k - 2) := ⟨(ℓ : ℕ) - 2, by omega⟩
        have hi2 : (i : ℕ) + 2 = (ℓ : ℕ) := by dsimp [i]; omega
        have hℓ : (⟨(i : ℕ) + 2, by omega⟩ : Fin k) = ℓ := Fin.ext hi2
        have hrow := hy i
        rw [sum_arithProgSystemMatrix_smul hk i y, hℓ] at hrow
        have hyℓ : y ℓ = -((i : ℕ) + 1 : ℤ) • y ⟨0, by omega⟩ +
            ((i : ℕ) + 2 : ℤ) • y ⟨1, by omega⟩ := by
          have h := eq_neg_of_add_eq_zero_right hrow
          rw [h, neg_add, ← neg_smul, ← neg_smul, neg_neg]
        rw [hyℓ, ← hi2, ← natCast_zsmul, smul_sub]
        push_cast
        simp only [add_zsmul, one_zsmul, neg_smul]
        abel
  · rintro ⟨x, d, hxd⟩ i
    rw [sum_arithProgSystemMatrix_smul hk i y, hxd ⟨0, by omega⟩, hxd ⟨1, by omega⟩,
      hxd ⟨(i : ℕ) + 2, by omega⟩]
    simp only [zero_smul, add_zero, one_smul]
    rw [← natCast_zsmul]
    push_cast
    simp only [smul_add, add_zsmul, one_zsmul, neg_smul]
    abel

/-- Explicit parameter form of `Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff`: `y : Fin k → G`
(`k ≥ 3`) satisfies the homogeneous linear system of `Matrix.arithProgSystemMatrix k` if and only if
`y ℓ = y ⟨0, _⟩ + (ℓ : ℕ) • (y ⟨1, _⟩ - y ⟨0, _⟩)` for every `ℓ : Fin k`. -/
theorem arithProgSystemMatrix_sum_smul_eq_zero_iff_eq {G : Type*} [AddCommGroup G] {k : ℕ}
    (hk : 3 ≤ k) (y : Fin k → G) :
    (∀ i : Fin (k - 2), ∑ j : Fin k, arithProgSystemMatrix k i j • y j = 0) ↔
      ∀ ℓ : Fin k, y ℓ = y ⟨0, by omega⟩ + (ℓ : ℕ) • (y ⟨1, by omega⟩ - y ⟨0, by omega⟩) := by
  constructor
  · intro hy ℓ
    obtain ⟨x, d, hxd⟩ := (arithProgSystemMatrix_sum_smul_eq_zero_iff hk y).mp hy
    obtain ⟨rfl, rfl⟩ := arithProg_params_unique (by omega) hxd
    exact hxd ℓ
  · intro hy
    exact (arithProgSystemMatrix_sum_smul_eq_zero_iff hk y).mpr ⟨_, _, hy⟩

/-- Unique-parameter characterization of solutions to `Matrix.arithProgSystemMatrix k` (`k ≥ 3`):
every solution `y : Fin k → G` corresponds to a unique pair `(x, d) ∈ G × G` with
`y ℓ = x + (ℓ : ℕ) • d`. -/
theorem arithProgSystemMatrix_sum_smul_eq_zero_iff_existsUnique {G : Type*} [AddCommGroup G]
    {k : ℕ} (hk : 3 ≤ k) (y : Fin k → G) :
    (∀ i : Fin (k - 2), ∑ j : Fin k, arithProgSystemMatrix k i j • y j = 0) ↔
      ∃! p : G × G, ∀ ℓ : Fin k, y ℓ = p.1 + (ℓ : ℕ) • p.2 := by
  constructor
  · intro hy
    obtain ⟨x, d, hxd⟩ := (arithProgSystemMatrix_sum_smul_eq_zero_iff hk y).mp hy
    refine ⟨(x, d), hxd, fun q hq ↦ ?_⟩
    obtain ⟨hx1, hd1⟩ := arithProg_params_unique (by omega) hxd
    obtain ⟨hx2, hd2⟩ := arithProg_params_unique (by omega) hq
    exact Prod.ext (hx2.trans hx1.symm) (hd2.trans hd1.symm)
  · rintro ⟨p, hp, _⟩
    exact (arithProgSystemMatrix_sum_smul_eq_zero_iff hk y).mpr ⟨p.1, p.2, hp⟩

end Matrix

namespace AddCommGroup

/-! ### Varnavides-Type `k`-AP Counting via Coprime-Minor Abelian Removal -/

/-- Bijection between arithmetic-progression parameter pairs `(x, d) ∈ G × G` inside `A ⊆ G` and
solutions `y ∈ A ^ k` to the homogeneous system of `Matrix.arithProgSystemMatrix k` (`k ≥ 3`). -/
theorem card_arithProg_eq_card_filter_arithProgSystemMatrix {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k : ℕ} (hk : 3 ≤ k) (A : Finset G) :
    #{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} =
      #{y ∈ Fintype.piFinset fun _ : Fin k ↦ A |
        ∀ i : Fin (k - 2), ∑ j : Fin k, Matrix.arithProgSystemMatrix k i j • y j = 0} := by
  refine card_bij (fun p _ ↦ fun ℓ : Fin k ↦ p.1 + (ℓ : ℕ) • p.2) ?_ ?_ ?_
  · intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨Fintype.mem_piFinset.mpr fun ℓ ↦ hp.2 ℓ, ?_⟩
    exact (Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff hk _).mpr ⟨p.1, p.2, fun _ ↦ rfl⟩
  · intro p₁ _ p₂ _ hEq
    have h0 := congrFun hEq ⟨0, by omega⟩
    have h1 := congrFun hEq ⟨1, by omega⟩
    simp only [zero_smul, add_zero, one_smul] at h0 h1
    exact Prod.ext h0 (by rw [h0] at h1; exact add_left_cancel h1)
  · intro y hy
    rw [mem_filter, Fintype.mem_piFinset] at hy
    refine ⟨(y ⟨0, by omega⟩, y ⟨1, by omega⟩ - y ⟨0, by omega⟩), mem_filter.mpr ⟨mem_univ _, ?_⟩,
      ?_⟩
    · intro ℓ
      rw [← (Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff_eq hk y).mp hy.2 ℓ]
      exact hy.1 ℓ
    · funext ℓ
      exact ((Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff_eq hk y).mp hy.2 ℓ).symm

/-- At `k = 3`, the cardinality of `3`-AP pairs `(x, d) ∈ G × G` in `A` equals the cardinality
of `3`-AP triples `(x 0, x 1, x 2) ∈ A ^ 3` satisfying `x 0 - (2 : ℤ) • x 1 + x 2 = 0`. -/
theorem card_arithProg_three_eq_card_threeAP {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    #{p : G × G | ∀ ℓ : Fin 3, p.1 + (ℓ : ℕ) • p.2 ∈ A} =
      #{x ∈ Fintype.piFinset fun _ : Fin 3 ↦ A | x 0 - (2 : ℤ) • x 1 + x 2 = 0} := by
  rw [card_arithProg_eq_card_filter_arithProgSystemMatrix (by omega) A]
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [← Matrix.threeAPMatrix_sum_smul_eq_zero_iff x]
  change (∀ i : Fin 1, ∑ j : Fin 3, Matrix.arithProgSystemMatrix 3 i j • x j = 0) ↔
    ∀ i : Fin 1, ∑ j : Fin 3, Matrix.threeAPMatrix i j • x j = 0
  simp only [Matrix.arithProgSystemMatrix_three]

/-- **Varnavides `k`-Term Arithmetic Progression Counting in Finite Abelian Groups**: for every
`k ≥ 3` and every `η > 0`, there exists `c > 0` such that in every finite additive abelian group
`G`, every subset `A ⊆ G` with `|A| ≥ η * |G|` contains at least `c * |G| ^ 2` pairs
`(x, d) ∈ G × G` satisfying `x + ℓ • d ∈ A` for all `ℓ : Fin k`. -/
theorem exists_card_arithProg_ge.{u} {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
        η * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        c * (Fintype.card G : ℝ) ^ 2 ≤
          (#{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hε : 0 < η / (2 * (k : ℝ)) := div_pos hη (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Matrix.abelian_linear_removal_diag_removed.{u} (Matrix.arithProgSystemMatrix k) hε
  refine ⟨δ, hδ_pos, fun {G} _ _ _ A hA ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hcop : Nat.Coprime (Fintype.card G) (Matrix.arithProgSystemMatrix k).minorGcd.natAbs := by
    rw [Matrix.minorGcd_arithProgSystemMatrix_eq_one hk]
    simp
  have hexp : ((k : ℤ) - ((k - 2 : ℕ) : ℤ)) = 2 := by omega
  have hsol : (#{y ∈ Fintype.piFinset fun _ : Fin k ↦ A |
        ∀ i : Fin (k - 2), ∑ j : Fin k, Matrix.arithProgSystemMatrix k i j • y j = 0} : ℝ) ≤
      δ * (Fintype.card G : ℝ) ^ ((k : ℤ) - ((k - 2 : ℕ) : ℤ)) := by
    rw [← card_arithProg_eq_card_filter_arithProgSystemMatrix hk A, hexp]
    norm_num
    exact hlt.le
  obtain ⟨R, hRsub, hRcard, hRno⟩ := hδ hcop A hsol
  have hRcard' : (#R : ℝ) ≤ (η / 2) * (Fintype.card G : ℝ) := by
    have hmul : (k : ℝ) * (η / (2 * (k : ℝ))) = η / 2 := by
      field_simp [hk_pos.ne']
    rwa [hmul] at hRcard
  have hcardG_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hsdiff_pos : (0 : ℝ) < (#(A \ R) : ℝ) := by
    have hcast : (#(A \ R) : ℝ) = (#A : ℝ) - (#R : ℝ) := by
      rw [card_sdiff_of_subset hRsub, Nat.cast_sub (card_le_card hRsub)]
    nlinarith
  obtain ⟨y₀, hy₀⟩ := card_pos.mp (by exact_mod_cast hsdiff_pos : 0 < #(A \ R))
  obtain ⟨i, hi⟩ := hRno (fun _ ↦ y₀) (Fintype.mem_piFinset.mpr fun _ ↦ hy₀)
  exact hi (((Matrix.arithProgSystemMatrix_sum_smul_eq_zero_iff hk (fun _ ↦ y₀)).mpr
    ⟨y₀, 0, fun _ ↦ by simp⟩) i)

/-- **Nonzero-Difference `k`-Term Arithmetic Progression Counting in Large Finite Abelian Groups**:
for every `k ≥ 3` and every `η > 0`, there exist `c > 0` and `N₀ ≥ 1` such that in every finite
additive abelian group `G` of order `|G| ≥ N₀`, every subset `A ⊆ G` with `|A| ≥ η * |G|`
contains at least `c * |G| ^ 2` pairs `(x, d) ∈ G × G` with `d ≠ 0` and `x + ℓ • d ∈ A` for
all `ℓ : Fin k`. -/
theorem exists_card_nontrivial_arithProg_ge.{u} {k : ℕ} (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        N₀ ≤ Fintype.card G → ∀ A : Finset G, η * Fintype.card G ≤ (#A : ℝ) →
          c * (Fintype.card G : ℝ) ^ 2 ≤
            (#{p : G × G | p.2 ≠ 0 ∧ ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_card_arithProg_ge.{u} hk hη
  refine ⟨δ / 2, half_pos hδ_pos, Nat.ceil (2 / δ) + 1, Nat.succ_le_succ (Nat.zero_le _),
    fun {G} _ _ _ hN₀ A hA ↦ ?_⟩
  let S : Finset (G × G) := univ.filter fun p ↦ ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A
  have hzero_sub : S.filter (fun p ↦ ¬ p.2 ≠ 0) ⊆ univ.image (fun x : G ↦ (x, (0 : G))) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨_, hp0⟩
    push Not at hp0
    exact mem_image.mpr ⟨p.1, mem_univ _, Prod.ext rfl hp0.symm⟩
  have hzero_le : (#(S.filter fun p ↦ ¬ p.2 ≠ 0) : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast ((card_le_card hzero_sub).trans card_image_le).trans (by simp)
  have hN_real : 2 / δ ≤ (Fintype.card G : ℝ) :=
    (Nat.le_ceil (2 / δ)).trans (by exact_mod_cast le_of_lt hN₀)
  have hG_le : (Fintype.card G : ℝ) ≤ (δ / 2) * (Fintype.card G : ℝ) ^ 2 := by
    have hmul : 2 ≤ δ * (Fintype.card G : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN_real hδ_pos.le
      rwa [mul_div_cancel₀ 2 hδ_pos.ne'] at h
    have hcard_nn : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
    nlinarith
  have htot : δ * (Fintype.card G : ℝ) ^ 2 ≤ (#S : ℝ) := hδ A hA
  have hsplit : (#S : ℝ) = (#(S.filter fun p ↦ p.2 ≠ 0) : ℝ) +
      (#(S.filter fun p ↦ ¬ p.2 ≠ 0) : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun p ↦ p.2 ≠ 0)).symm
  have hfilt_eq : S.filter (fun p ↦ p.2 ≠ 0) =
      univ.filter (fun p : G × G ↦ p.2 ≠ 0 ∧ ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A) := by
    ext p
    simp only [S, mem_filter, mem_univ, true_and]
    tauto
  rw [← hfilt_eq]
  linarith

/-! ### Hypothesis-Sharpness Refutations -/

/-- **Sharpness of `0 < η` in `k`-AP Counting**: for every `k ≥ 3`, every `c > 0`, and every
finite additive abelian group `G`, the empty subset `∅ ⊆ G` satisfies `0 * |G| ≤ |∅|` while
admitting zero `k`-term arithmetic progressions, strictly less than `c * |G| ^ 2`. -/
theorem not_exists_card_arithProg_ge_zero_eta {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : 0 < c)
    (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (0 : ℝ) * (Fintype.card G : ℝ) ≤ (#(∅ : Finset G) : ℝ) ∧
      (#{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ (∅ : Finset G)} : ℝ) <
        c * (Fintype.card G : ℝ) ^ 2 := by
  have hempty : #{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ (∅ : Finset G)} = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    exact notMem_empty _ ((mem_filter.mp hp).2 ⟨0, by omega⟩)
  refine ⟨by simp, ?_⟩
  rw [hempty, Nat.cast_zero]
  have hcardG_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  positivity

/-- Refutation form of `0 < η` in `AddCommGroup.exists_card_arithProg_ge`: at `η = 0`, no `c > 0`
satisfies the `c * |G| ^ 2` lower bound across all finite abelian groups `G` and subsets `A ⊆ G`. -/
theorem not_exists_card_arithProg_ge_zero_eta_forall {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
        (0 : ℝ) * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
        c * (Fintype.card G : ℝ) ^ 2 ≤
          (#{p : G × G | ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨hden, hlt⟩ := not_exists_card_arithProg_ge_zero_eta hk hc (ZMod 5)
  exact not_le_of_gt hlt (hbound (∅ : Finset (ZMod 5)) hden)

/-- **Prime-Modulus Obstruction to Small-Group Nonzero-Difference `k`-APs**: for any prime `p`
and `k ≥ p`, the `(p - 1)`-element set `A = univ.erase 0 ⊆ ZMod p` has density `(p - 1) / p` yet
contains zero pairs `(x, d) ∈ ZMod p × ZMod p` with `d ≠ 0` generating a `k`-AP inside `A`. -/
theorem no_nontrivial_arithProg_zmod_prime (p : ℕ) [Fact p.Prime] {k : ℕ} (hpk : p ≤ k) :
    ((p - 1 : ℝ) / p) * (Fintype.card (ZMod p) : ℝ) ≤
        (#((univ : Finset (ZMod p)).erase 0) : ℝ) ∧
      #{p' : ZMod p × ZMod p | p'.2 ≠ 0 ∧
        ∀ ℓ : Fin k, p'.1 + (ℓ : ℕ) • p'.2 ∈ (univ : Finset (ZMod p)).erase 0} = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨?_, ?_⟩
  · rw [ZMod.card, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
    rw [div_mul_cancel₀ _ hp_pos.ne']
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    rintro ⟨x, d⟩ hmem
    rcases (mem_filter.mp hmem).2 with ⟨hd, hap⟩
    let t : ZMod p := -x * d⁻¹
    let ℓ : Fin k := ⟨t.val, lt_of_lt_of_le (ZMod.val_lt t) hpk⟩
    have hmemA := hap ℓ
    have hzero : x + (ℓ : ℕ) • d = 0 := by
      change x + (t.val : ℕ) • d = 0
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
      simp only [t, mul_assoc, inv_mul_cancel₀ hd, mul_one, add_neg_cancel]
    rw [hzero] at hmemA
    exact (mem_erase.mp hmemA).1 rfl

/-- In `ZMod 2`, `A = {0}` has density `1 / 2` yet contains zero nonzero-difference `k`-term
arithmetic progressions for every `k ≥ 2`. -/
theorem no_nontrivial_arithProg_zmod_two {k : ℕ} (hk : 2 ≤ k) :
    ((1 : ℝ) / 2) * (Fintype.card (ZMod 2) : ℝ) ≤ (#({0} : Finset (ZMod 2)) : ℝ) ∧
      #{p : ZMod 2 × ZMod 2 | p.2 ≠ 0 ∧
        ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ ({0} : Finset (ZMod 2))} = 0 := by
  refine ⟨by rw [ZMod.card]; norm_num, ?_⟩
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨x, d⟩ hp
  rcases (mem_filter.mp hp).2 with ⟨hd, hap⟩
  have h0 : x ∈ ({0} : Finset (ZMod 2)) := by simpa using hap ⟨0, by omega⟩
  have h1 : x + d ∈ ({0} : Finset (ZMod 2)) := by simpa using hap ⟨1, by omega⟩
  rw [mem_singleton] at h0 h1
  rw [h0, zero_add] at h1
  exact hd h1

/-- In `ZMod 3`, `A = {0, 1}` has density `2 / 3` yet contains zero nonzero-difference `3`-term
arithmetic progressions. -/
theorem no_nontrivial_arithProg_zmod_three :
    ((2 : ℝ) / 3) * (Fintype.card (ZMod 3) : ℝ) ≤ (#({0, 1} : Finset (ZMod 3)) : ℝ) ∧
      #{p : ZMod 3 × ZMod 3 | p.2 ≠ 0 ∧
        ∀ ℓ : Fin 3, p.1 + (ℓ : ℕ) • p.2 ∈ ({0, 1} : Finset (ZMod 3))} = 0 := by
  refine ⟨?_, by decide⟩
  have hcard : #({0, 1} : Finset (ZMod 3)) = 2 := by decide
  rw [ZMod.card, hcard]
  norm_num

/-- In `ZMod 5`, `A = {0, 1, 2, 3}` has density `4 / 5` yet contains zero nonzero-difference
`5`-term arithmetic progressions. -/
theorem no_nontrivial_arithProg_zmod_five :
    ((4 : ℝ) / 5) * (Fintype.card (ZMod 5) : ℝ) ≤ (#({0, 1, 2, 3} : Finset (ZMod 5)) : ℝ) ∧
      #{p : ZMod 5 × ZMod 5 | p.2 ≠ 0 ∧
        ∀ ℓ : Fin 5, p.1 + (ℓ : ℕ) • p.2 ∈ ({0, 1, 2, 3} : Finset (ZMod 5))} = 0 := by
  refine ⟨?_, by decide⟩
  have hcard : #({0, 1, 2, 3} : Finset (ZMod 5)) = 4 := by decide
  rw [ZMod.card, hcard]
  norm_num

/-- **Sharpness of `N₀ ≤ Fintype.card G` in Nonzero-Difference `k`-AP Counting**: for every
`k ≥ 3` and every `η ≤ 1 / 2`, no `c > 0` guarantees at least `c * |G| ^ 2` nonzero-difference
`k`-term arithmetic progressions across all finite abelian groups `G` without a lower bound on
`|G|`. -/
theorem not_exists_card_nontrivial_arithProg_ge_without_large_card {k : ℕ} (hk : 3 ≤ k)
    {η : ℝ} (hη : η ≤ 1 / 2) :
    ¬ ∃ c > 0, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G),
      η * (Fintype.card G : ℝ) ≤ (#A : ℝ) →
      c * (Fintype.card G : ℝ) ^ 2 ≤
        (#{p : G × G | p.2 ≠ 0 ∧ ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨hden, hzero⟩ := no_nontrivial_arithProg_zmod_two (by omega : 2 ≤ k)
  have hA : η * (Fintype.card (ZMod 2) : ℝ) ≤ (#({0} : Finset (ZMod 2)) : ℝ) :=
    (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _)).trans hden
  have hle := hbound ({0} : Finset (ZMod 2)) hA
  rw [hzero, Nat.cast_zero, ZMod.card] at hle
  norm_num at hle
  linarith

/-- **Characteristic-`2` Obstruction to Injective `k`-APs**: in `Fin n → ZMod 2`, for every
`k ≥ 3` and every subset `A`, zero pairs `(x, d)` generate an injective `k`-tuple
`ℓ ↦ x + ℓ • d`, showing why `AddCommGroup.exists_card_nontrivial_arithProg_ge` counts `d ≠ 0`
rather than injective `k`-tuples across general finite abelian groups. -/
theorem no_inj_arithProg_zmod_two (n : ℕ) {k : ℕ} (hk : 3 ≤ k)
    (A : Finset (Fin n → ZMod 2)) :
    #{p : (Fin n → ZMod 2) × (Fin n → ZMod 2) |
      Function.Injective (fun ℓ : Fin k ↦ p.1 + (ℓ : ℕ) • p.2) ∧
        ∀ ℓ : Fin k, p.1 + (ℓ : ℕ) • p.2 ∈ A} = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  rintro ⟨x, d⟩ hp
  rcases (mem_filter.mp hp).2 with ⟨hinj, _⟩
  have h2d : (2 : ℕ) • d = 0 := by
    funext j
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [nsmul_eq_mul, h2]
  have heq : x + (⟨0, by omega⟩ : Fin k).val • d = x + (⟨2, by omega⟩ : Fin k).val • d := by
    simp [h2d]
  have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  exact hne (hinj heq)

end AddCommGroup
