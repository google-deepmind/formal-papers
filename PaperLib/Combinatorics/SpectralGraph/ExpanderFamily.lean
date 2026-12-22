/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander

import PaperLib.Combinatorics.SpectralGraph.FourthMomentFourier
import PaperLib.Combinatorics.SpectralGraph.GabberGalil
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Explicit Constant-Degree Spectral Expander Families

This module proves the unconditional existence under standard Lean axioms of infinite families of
constant-degree
spectral expanders of every prescribed spectral ratio `ε > 0` and relative density tolerance
`δ ∈ (0, 1)`.

## Main declarations

* `SimpleGraph.isSpectralExpander_of_mulVec_norm_le`: operator-contraction criterion for
  `SimpleGraph.IsSpectralExpander`.
* `SimpleGraph.exists_isSpectralExpander_family`,
  `SimpleGraph.exists_isSpectralExpander_family_ge`: unconditional constant-degree
  `(d, ε * d)` spectral expander family for arbitrary `ε > 0` and `δ ∈ (0, 1)`, with optional
  prescribed minimum degree `d₀ ≤ d`.
* `SimpleGraph.isSpectralExpander_of_mulVec_norm_le_witness`,
  `SimpleGraph.exists_isSpectralExpander_family_witness`: concrete `[Nontrivial]` witnesses.

## References

* Noga Alon, *Connectivity Graph-Codes*, arXiv:2308.07653 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix BigOperators

namespace SimpleGraph

/-! ### 1. From Mean-Zero $L^2$ Contraction to `IsSpectralExpander` -/

section OperatorCriterion

private lemma connected_of_mulVec_norm_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hμd : μ < (d : ℝ))
    (hreg : G.IsRegularOfDegree d)
    (hcontr : ∀ g : V → ℝ, (∑ v : V, g v = 0) →
      ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤ μ ^ 2 * ∑ v : V, g v ^ 2) :
    G.Connected := by
  classical
  refine ⟨fun u₀ v₀ ↦ ?_⟩
  by_contra hnr
  let C : Finset V := Finset.univ.filter fun v ↦ G.Reachable u₀ v
  have hu₀ : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl u₀⟩
  have hv₀ : v₀ ∉ C := fun h ↦ hnr (Finset.mem_filter.mp h).2
  let n : ℕ := Fintype.card V
  let c : ℕ := #C
  have hc_pos : 0 < c := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hc_lt : c < n := by
    have hsub : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦
      hv₀ (h ▸ Finset.mem_univ v₀)⟩
    simpa [n, c] using Finset.card_lt_card hsub
  let g : V → ℝ := fun v ↦ if v ∈ C then ((n - c : ℕ) : ℝ) else -((c : ℕ) : ℝ)
  have hsum : ∑ v : V, g v = 0 := by
    have hsplit : ∑ v : V, g v =
        (∑ v ∈ C, g v) + ∑ v ∈ Finset.univ \ C, g v := by
      rw [← Finset.sum_union disjoint_sdiff_self_right]
      congr 1
      ext v
      simp
    have h1 : ∑ v ∈ C, g v = (c : ℝ) * ((n - c : ℕ) : ℝ) := calc
      ∑ v ∈ C, g v = ∑ _v ∈ C, ((n - c : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by simp [g, hv]
      _ = (c : ℝ) * ((n - c : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ v ∈ Finset.univ \ C, g v = ((n - c : ℕ) : ℝ) * -((c : ℕ) : ℝ) := by
      have hcard_diff : #(Finset.univ \ C) = n - c := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ]
      calc ∑ v ∈ Finset.univ \ C, g v
          = ∑ _v ∈ Finset.univ \ C, -((c : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun v hv ↦ by simp [g, (Finset.mem_sdiff.mp hv).2]
        _ = ((n - c : ℕ) : ℝ) * -((c : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard_diff, nsmul_eq_mul]
    rw [hsplit, h1, h2]
    ring
  have heig : ∀ v : V, (G.adjMatrix ℝ *ᵥ g) v = (d : ℝ) * g v := by
    intro v
    rw [adjMatrix_mulVec_apply]
    have hsame : ∀ w ∈ G.neighborFinset v, g w = g v := fun w hw ↦ by
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hv : v ∈ C
      · have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hv).2.trans hadj.reachable⟩
        simp [g, hv, hwC]
      · have hwC : w ∉ C := fun h ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp h).2.trans hadj.symm.reachable⟩)
        simp [g, hv, hwC]
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, G.card_neighborFinset_eq_degree,
      hreg.degree_eq v, nsmul_eq_mul]
  have hpos : 0 < ∑ v : V, g v ^ 2 := by
    have hu₀_pos : 0 < g u₀ ^ 2 := by
      have hnc : (0 : ℝ) < ((n - c : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hc_lt)
      simpa [g, hu₀] using sq_pos_of_pos hnc
    exact lt_of_lt_of_le hu₀_pos
      (Finset.single_le_sum (fun v _ ↦ sq_nonneg (g v)) (Finset.mem_univ u₀))
  have hle := hcontr g hsum
  have hlhs : ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 = (d : ℝ) ^ 2 * ∑ v : V, g v ^ 2 := by
    simp_rw [heig, mul_pow, ← Finset.mul_sum]
  rw [hlhs] at hle
  have hsq : (d : ℝ) ^ 2 ≤ μ ^ 2 := le_of_mul_le_mul_right hle hpos
  nlinarith

/-- Criterion deriving `SimpleGraph.IsSpectralExpander d μ` from `d`-regularity and the mean-zero
`L²` contraction bound `∑ v, (A g v)^2 ≤ μ^2 * ∑ v, g v ^ 2` with `0 ≤ μ < d`. -/
theorem isSpectralExpander_of_mulVec_norm_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) (hμd : μ < (d : ℝ))
    (hreg : G.IsRegularOfDegree d)
    (hcontr : ∀ g : V → ℝ, (∑ v : V, g v = 0) →
      ∑ v : V, ((G.adjMatrix ℝ *ᵥ g) v) ^ 2 ≤ μ ^ 2 * ∑ v : V, g v ^ 2) :
    G.IsSpectralExpander d μ := by
  classical
  have hconn : G.Connected := connected_of_mulVec_norm_le hμ hμd hreg hcontr
  rw [isSpectralExpander_iff]
  refine ⟨hμ, hreg, hconn, fun i hi ↦ ?_⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  have hb_eig : ∀ j : Fin (Fintype.card V),
      G.adjMatrix ℝ *ᵥ (b j).ofLp = G.adjEigenvalues j • (b j).ofLp := fun j ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e j) = G.adjEigenvalues j := by
      simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def]
    simpa [b, OrthonormalBasis.reindex_apply, heig_val, Matrix.toLpLin_apply] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e j)
  have hsymm : (G.adjMatrix ℝ)ᵀ = G.adjMatrix ℝ := by
    ext u v
    simp [adjMatrix_apply, adj_comm]
  have hones_eig : G.adjMatrix ℝ *ᵥ (Function.const V (1 : ℝ)) =
      (d : ℝ) • Function.const V (1 : ℝ) := by
    ext v
    simp [adjMatrix_mulVec_apply, hreg.degree_eq v]
  have hlam0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
    have hspec : G.adjSpectralRadius = (d : ℝ) :=
      (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
        (fun _ ↦ by norm_num) (by
          intro h
          have := congrFun h (Classical.arbitrary V)
          simp at this) hones_eig).symm
    have heig0 := G.adjSpectralRadius_eq_adjEigenvalues_zero
    linarith
  have hquad_contr : ∀ j : Fin (Fintype.card V), G.adjEigenvalues j ≠ (d : ℝ) →
      |G.adjEigenvalues j| ≤ μ := by
    intro j hj_ne
    let v : V → ℝ := fun u ↦ (b j).ofLp u
    have hv_eig : G.adjMatrix ℝ *ᵥ v = G.adjEigenvalues j • v := hb_eig j
    have hsum_v : ∑ u : V, v u = 0 := by
      have hdot : G.adjEigenvalues j * (v ⬝ᵥ Function.const V 1) =
          (d : ℝ) * (v ⬝ᵥ Function.const V 1) := by
        calc G.adjEigenvalues j * (v ⬝ᵥ Function.const V 1)
            = (G.adjEigenvalues j • v) ⬝ᵥ Function.const V 1 := by
                rw [smul_dotProduct, smul_eq_mul]
          _ = (G.adjMatrix ℝ *ᵥ v) ⬝ᵥ Function.const V 1 := by rw [hv_eig]
          _ = v ⬝ᵥ (G.adjMatrix ℝ *ᵥ Function.const V 1) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
          _ = v ⬝ᵥ ((d : ℝ) • Function.const V 1) := by rw [hones_eig]
          _ = (d : ℝ) * (v ⬝ᵥ Function.const V 1) := by rw [dotProduct_smul, smul_eq_mul]
      have hmul : (G.adjEigenvalues j - (d : ℝ)) * (v ⬝ᵥ Function.const V 1) = 0 := by linarith
      have hv1 : v ⬝ᵥ Function.const V 1 = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hj_ne)
      simpa [dotProduct] using hv1
    have hv_norm : ∑ u : V, v u ^ 2 = 1 := by
      have hn : ‖b j‖ ^ 2 = 1 := by simp [b.orthonormal.norm_eq_one j]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [sq, v] using hn
    have hc := hcontr v hsum_v
    have hlhs : ∑ u : V, ((G.adjMatrix ℝ *ᵥ v) u) ^ 2 = G.adjEigenvalues j ^ 2 := by
      simp_rw [hv_eig, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hv_norm, mul_one]
    rw [hlhs, hv_norm, mul_one] at hc
    rw [← sq_le_sq₀ (abs_nonneg _) hμ, sq_abs]
    exact hc
  have hi_ne_d : G.adjEigenvalues i ≠ (d : ℝ) := by
    intro hi_eq
    have hi0 : i ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦ by subst h; simp at hi
    let v₀ : V → ℝ := fun u ↦ (b ⟨0, Fintype.card_pos⟩).ofLp u
    let v₁ : V → ℝ := fun u ↦ (b i).ofLp u
    let w : V → ℝ := (∑ u, v₁ u) • v₀ - (∑ u, v₀ u) • v₁
    have hw_sum : ∑ u : V, w u = 0 := by
      simp [w, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    have hv0_eig : G.adjMatrix ℝ *ᵥ v₀ = (d : ℝ) • v₀ := by
      simpa [v₀, ← hlam0] using hb_eig ⟨0, Fintype.card_pos⟩
    have hv1_eig : G.adjMatrix ℝ *ᵥ v₁ = (d : ℝ) • v₁ := by
      simpa [v₁, hi_eq] using hb_eig i
    have hw_eig : G.adjMatrix ℝ *ᵥ w = (d : ℝ) • w := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hv0_eig, hv1_eig, smul_sub,
        smul_comm (d : ℝ)]
    have hww_pos : 0 < ∑ u : V, w u ^ 2 := by
      have hdot00 : v₀ ⬝ᵥ v₀ = 1 := by
        have h := congrArg (· ^ 2) (b.orthonormal.norm_eq_one ⟨0, Fintype.card_pos⟩)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq, v₀] using h
      have hdot11 : v₁ ⬝ᵥ v₁ = 1 := by
        have h := congrArg (· ^ 2) (b.orthonormal.norm_eq_one i)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [dotProduct, sq, v₁] using h
      have hdot01 : v₀ ⬝ᵥ v₁ = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v₀, v₁,
          mul_comm] using b.orthonormal.inner_eq_zero hi0.symm
      have hdot10 : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hdot01]
      have hww : ∑ u : V, w u ^ 2 = (∑ u, v₁ u) ^ 2 + (∑ u, v₀ u) ^ 2 := by
        have hdot : w ⬝ᵥ w = (∑ u, v₁ u) ^ 2 + (∑ u, v₀ u) ^ 2 := by
          simp only [w, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, hdot00, hdot11, hdot01, hdot10]
          ring
        simpa [dotProduct, sq] using hdot
      have hones_nz : (∑ u, v₀ u) ≠ 0 ∨ (∑ u, v₁ u) ≠ 0 := by
        by_contra hboth
        push Not at hboth
        have h0_sum : ∑ u, v₀ u = 0 := hboth.1
        have hc0 := hcontr v₀ h0_sum
        have hlhs0 : ∑ u : V, ((G.adjMatrix ℝ *ᵥ v₀) u) ^ 2 = (d : ℝ) ^ 2 := by
          have hnorm0 : ∑ u : V, v₀ u ^ 2 = 1 := by simpa [dotProduct, sq] using hdot00
          simp_rw [hv0_eig, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hnorm0, mul_one]
        have hnorm0 : ∑ u : V, v₀ u ^ 2 = 1 := by simpa [dotProduct, sq] using hdot00
        rw [hlhs0, hnorm0, mul_one] at hc0
        nlinarith
      rw [hww]
      rcases hones_nz with h0 | h1
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h0)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    have hcw := hcontr w hw_sum
    have hlhs_w : ∑ u : V, ((G.adjMatrix ℝ *ᵥ w) u) ^ 2 = (d : ℝ) ^ 2 * ∑ u : V, w u ^ 2 := by
      simp_rw [hw_eig, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hlhs_w] at hcw
    have hsq : (d : ℝ) ^ 2 ≤ μ ^ 2 := le_of_mul_le_mul_right hcw hww_pos
    nlinarith
  exact hquad_contr i hi_ne_d

end OperatorCriterion

/-! ### 2. Cyclic Gabber–Galil Coupling and Expander Family -/

section ExpanderFamilyConstruction

private lemma ggPowInv_ne_self_of_odd {t : ℕ} (ht : t % 2 = 1) (w : Fin t → Fin 8) :
    ggPowInv t w ≠ w := by
  intro h
  have hmid : t / 2 < t := Nat.div_lt_self (by omega) (by decide)
  let k₀ : Fin t := ⟨t / 2, hmid⟩
  have hrev : k₀.rev = k₀ := Fin.ext (by simp [k₀, Fin.rev]; omega)
  have hk := congrFun h k₀
  rw [ggPowInv_apply, hrev] at hk
  exact ggInv_ne_self (w k₀) hk

private noncomputable def ggHalfWords (t : ℕ) : Finset (Fin t → Fin 8) :=
  Finset.univ.filter fun w ↦
    (Fintype.equivFin (Fin t → Fin 8) w) < (Fintype.equivFin (Fin t → Fin 8) (ggPowInv t w))

private lemma card_ggHalfWords {t : ℕ} (ht : t % 2 = 1) :
    #(ggHalfWords t) = 8 ^ t / 2 := by
  let H := ggHalfWords t
  let H' := H.image (ggPowInv t)
  have hdisj : Disjoint H H' := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_image.mp hw2 with ⟨u, hu, rfl⟩
    simp only [H, ggHalfWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hu
    rw [ggPowInv_ggPowInv] at hw1
    exact lt_asymm hw1 hu
  have hunion : H ∪ H' = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases lt_trichotomy (Fintype.equivFin (Fin t → Fin 8) w)
        (Fintype.equivFin (Fin t → Fin 8) (ggPowInv t w)) with hlt | heq | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    · exact absurd ((Fintype.equivFin (Fin t → Fin 8)).injective heq).symm
        (ggPowInv_ne_self_of_odd ht w)
    · refine Or.inr (Finset.mem_image.mpr ⟨ggPowInv t w, ?_, ggPowInv_ggPowInv t w⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ggPowInv_ggPowInv] using hgt⟩
  have hcard_eq : #H' = #H := Finset.card_image_of_injective H (ggPowInv t).injective
  have htot : #H + #H = 8 ^ t := by
    calc #H + #H = #H + #H' := by rw [hcard_eq]
      _ = #(H ∪ H') := (Finset.card_union_of_disjoint hdisj).symm
      _ = #(Finset.univ : Finset (Fin t → Fin 8)) := by rw [hunion]
      _ = 8 ^ t := by simp
  have h8_even : 2 ∣ 8 ^ t := dvd_trans (by decide) (dvd_pow_self 8 (by omega))
  rcases h8_even with ⟨q, hq⟩
  have h1 : #H = q := by rw [hq] at htot; omega
  rw [hq, Nat.mul_div_cancel_left q (by decide)]
  exact h1

private noncomputable def ggCyclicGraph (m t s : ℕ) (ht : t % 2 = 1)
    (σ : Equiv.Perm (Fin ((8 ^ t / 2) * s))) (η : Fin ((8 ^ t / 2) * s) → Bool) :
    SimpleGraph ((ZMod m × ZMod m) × ZMod (2 * ((8 ^ t / 2) * s) + 1)) :=
  let k : ℕ := 8 ^ t / 2
  let M : ℕ := k * s
  let R : ℕ := 2 * M + 1
  let eH : Fin k ≃ ↥(ggHalfWords t) :=
    (Fintype.equivFinOfCardEq (α := ↥(ggHalfWords t))
      (by rw [Fintype.card_coe, card_ggHalfWords ht])).symm
  let wordOf : Fin k → (Fin t → Fin 8) := fun j ↦ (eH j).val
  let step : Fin k × Fin s → ZMod R := fun ji ↦
    (if η (finProdFinEquiv ji) then (1 : ZMod R) else -1) *
      (((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)
  let gen : (Fin k × Fin s) × Bool → (ZMod m × ZMod m) × ZMod R →
      (ZMod m × ZMod m) × ZMod R := fun idx u ↦
    if idx.2 then
      (ggPowPerm m t (wordOf idx.1.1) u.1, u.2 + step idx.1)
    else
      (ggPowPerm m t (ggPowInv t (wordOf idx.1.1)) u.1, u.2 - step idx.1)
  { Adj := fun u v ↦ ∃ idx : (Fin k × Fin s) × Bool, gen idx u = v
    symm := ⟨by
      rintro u v ⟨⟨ji, b⟩, rfl⟩
      refine ⟨(ji, !b), ?_⟩
      cases b
      · simp only [Bool.not_false, ↓reduceIte, gen, ggPowPerm_ggPowInv]
        exact Prod.ext ((ggPowPerm m t (wordOf ji.1)).apply_symm_apply u.1) (sub_add_cancel _ _)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, gen, ggPowPerm_ggPowInv]
        exact Prod.ext ((ggPowPerm m t (wordOf ji.1)).symm_apply_apply u.1)
          (add_sub_cancel_right _ _)⟩
    loopless := ⟨by
      rintro u ⟨⟨ji, b⟩, h⟩
      have h2 := congrArg Prod.snd h
      have hstep_ne : step ji ≠ 0 := by
        dsimp [step]
        have hnz2 : (((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R) ≠ 0 := by
          intro hz
          have hval := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_zero] at hval
          have hlt : (σ (finProdFinEquiv ji)).val + 1 < R := by
            have := (σ (finProdFinEquiv ji)).isLt
            dsimp [R, M, k] at *; omega
          rw [Nat.mod_eq_of_lt hlt] at hval; omega
        cases hη : η (finProdFinEquiv ji) <;>
          [ (rw [show (if false = true then (1 : ZMod R) else -1) = -1 from rfl, neg_one_mul];
              exact neg_ne_zero.mpr hnz2);
            (rw [show (if true = true then (1 : ZMod R) else -1) = 1 from rfl, one_mul];
              exact hnz2) ]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, gen] at h2
        rw [sub_eq_add_neg, add_eq_left, neg_eq_zero] at h2
        exact hstep_ne h2
      · simp only [↓reduceIte, gen] at h2
        exact hstep_ne (add_eq_left.mp h2)⟩ }

private lemma ggCyclicGraph_isSpectralExpander {m t s : ℕ} [NeZero m]
    (ht : t % 2 = 1) (ht_pos : 1 ≤ t) (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1)
    (ht_eps : ((199 / 200 : ℝ)) ^ t ≤ ε / 2)
    (σ : Equiv.Perm (Fin ((8 ^ t / 2) * s))) (η : Fin ((8 ^ t / 2) * s) → Bool)
    (hfourier : ∀ (j : Fin (8 ^ t / 2)) (ξ : ZMod (2 * ((8 ^ t / 2) * s) + 1)), ξ ≠ 0 →
      ‖∑ i : Fin s, zExp (2 * ((8 ^ t / 2) * s) + 1)
        (ξ * ((if η (finProdFinEquiv (j, i)) then (1 : ZMod (2 * ((8 ^ t / 2) * s) + 1)) else -1) *
          (((σ (finProdFinEquiv (j, i))).val + 1 : ℕ) :
            ZMod (2 * ((8 ^ t / 2) * s) + 1))))‖ < (ε / 2) * s) :
    (ggCyclicGraph m t s ht σ η).IsSpectralExpander (2 * ((8 ^ t / 2) * s))
      (ε * (2 * ((8 ^ t / 2) * s) : ℕ)) := by
  classical
  let k : ℕ := 8 ^ t / 2
  let M : ℕ := k * s
  let R : ℕ := 2 * M + 1
  let d : ℕ := 2 * M
  have : NeZero R := ⟨by omega⟩
  have htwo_k : 2 * k = 8 ^ t := by
    have h8_even : 2 ∣ 8 ^ t := dvd_trans (by decide) (dvd_pow_self 8 (by omega))
    exact Nat.mul_div_cancel' h8_even
  have hd_eq : d = 8 ^ t * s := by dsimp [d, M]; rw [← htwo_k]; ring
  let eH : Fin k ≃ ↥(ggHalfWords t) :=
    (Fintype.equivFinOfCardEq (α := ↥(ggHalfWords t))
      (by rw [Fintype.card_coe, card_ggHalfWords ht])).symm
  let wordOf : Fin k → (Fin t → Fin 8) := fun j ↦ (eH j).val
  let step : Fin k × Fin s → ZMod R := fun ji ↦
    (if η (finProdFinEquiv ji) then (1 : ZMod R) else -1) *
      (((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)
  let shift : (Fin k × Fin s) × Bool → ZMod R := fun idx ↦
    if idx.2 then step idx.1 else -step idx.1
  let gen : (Fin k × Fin s) × Bool → (ZMod m × ZMod m) × ZMod R →
      (ZMod m × ZMod m) × ZMod R := fun idx u ↦
    if idx.2 then
      (ggPowPerm m t (wordOf idx.1.1) u.1, u.2 + step idx.1)
    else
      (ggPowPerm m t (ggPowInv t (wordOf idx.1.1)) u.1, u.2 - step idx.1)
  have hshift_inj : Function.Injective shift := by
    have habs_val : ∀ ji : Fin k × Fin s,
        (step ji = (((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)) ∨
        (step ji = -(((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)) := fun ji ↦ by
      dsimp [step]
      cases η (finProdFinEquiv ji)
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
    have hneg_ne : ∀ a b : Fin M,
        ((a.val + 1 : ℕ) : ZMod R) ≠ -((b.val + 1 : ℕ) : ZMod R) := fun a b h ↦ by
      have h0 : (((a.val + 1) + (b.val + 1) : ℕ) : ZMod R) = 0 := by
        rw [Nat.cast_add, h, neg_add_cancel]
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero] at hval
      have hlt : (a.val + 1) + (b.val + 1) < R := by omega
      rw [Nat.mod_eq_of_lt hlt] at hval; omega
    have hpos_inj : ∀ a b : Fin M,
        ((a.val + 1 : ℕ) : ZMod R) = ((b.val + 1 : ℕ) : ZMod R) → a = b := fun a b h ↦ by
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : a.val + 1 < R),
        Nat.mod_eq_of_lt (by omega : b.val + 1 < R)] at hval
      exact Fin.ext (by omega)
    intro ⟨ji₁, b₁⟩ ⟨ji₂, b₂⟩ h
    have hsigned : ∀ (ji : Fin k × Fin s) (b : Bool),
        (shift (ji, b) = (((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)) ∨
        (shift (ji, b) = -(((σ (finProdFinEquiv ji)).val + 1 : ℕ) : ZMod R)) := fun ji b ↦ by
      cases b <;> rcases habs_val ji with hs1 | hs2
      · exact Or.inr (by simp [shift, hs1])
      · exact Or.inl (by simp [shift, hs2])
      · exact Or.inl (by simp [shift, hs1])
      · exact Or.inr (by simp [shift, hs2])
    have hji_eq : ji₁ = ji₂ := by
      rcases hsigned ji₁ b₁ with h1 | h1 <;> rcases hsigned ji₂ b₂ with h2 | h2
      · rw [h1, h2] at h
        exact finProdFinEquiv.injective (σ.injective (hpos_inj _ _ h))
      · rw [h1, h2] at h; exact absurd h (hneg_ne _ _)
      · rw [h1, h2] at h; exact absurd h.symm (hneg_ne _ _)
      · rw [h1, h2] at h
        exact finProdFinEquiv.injective (σ.injective (hpos_inj _ _ (neg_inj.mp h)))
    subst hji_eq
    have hstep_ne_neg : step ji₁ ≠ -step ji₁ := fun hs_eq ↦ by
      have hstep2 : step ji₁ + step ji₁ = 0 := by linear_combination hs_eq
      rcases habs_val ji₁ with hs1 | hs2
      · rw [hs1] at hstep2; exact absurd (eq_neg_of_add_eq_zero_left hstep2) (hneg_ne _ _)
      · rw [hs2] at hstep2
        have hpos2 : (((σ (finProdFinEquiv ji₁)).val + 1 : ℕ) : ZMod R) =
            -(((σ (finProdFinEquiv ji₁)).val + 1 : ℕ) : ZMod R) := by linear_combination -hstep2
        exact absurd hpos2 (hneg_ne _ _)
    cases b₁ <;> cases b₂
    · rfl
    · simp only [shift, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h.symm hstep_ne_neg
    · simp only [shift, Bool.false_eq_true, ↓reduceIte] at h
      exact absurd h hstep_ne_neg
    · rfl
  let G := ggCyclicGraph m t s ht σ η
  have hgen_inj : ∀ u, Function.Injective (fun idx ↦ gen idx u) := fun u idx₁ idx₂ h ↦ by
    have h2 : u.2 + shift idx₁ = u.2 + shift idx₂ := by
      have h' := congrArg Prod.snd h
      cases hb₁ : idx₁.2 <;> cases hb₂ : idx₂.2 <;>
        (simp only [gen, shift, hb₁, hb₂, sub_eq_add_neg, ↓reduceIte, Bool.false_eq_true] at h' ⊢;
          exact h')
    exact hshift_inj (add_left_cancel h2)
  have hneigh : ∀ u, G.neighborFinset u = Finset.univ.image (fun idx ↦ gen idx u) := fun u ↦ by
    ext v
    rw [G.mem_neighborFinset, Finset.mem_image]
    constructor
    · rintro ⟨idx, h⟩; exact ⟨idx, Finset.mem_univ _, h⟩
    · rintro ⟨idx, _, h⟩; exact ⟨idx, h⟩
  have hreg : G.IsRegularOfDegree d := fun u ↦ by
    rw [← G.card_neighborFinset_eq_degree, hneigh u,
      Finset.card_image_of_injective _ (hgen_inj u), Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    dsimp [d, M]; ring
  have hmulVec : ∀ (g : (ZMod m × ZMod m) × ZMod R → ℝ) (u : (ZMod m × ZMod m) × ZMod R),
      (G.adjMatrix ℝ *ᵥ g) u = ∑ idx : (Fin k × Fin s) × Bool, g (gen idx u) := fun g u ↦ by
    rw [adjMatrix_mulVec_apply, hneigh u, Finset.sum_image (fun idx₁ _ idx₂ _ h ↦ hgen_inj u h)]
  have hk_pos_nat : 0 < k := by
    dsimp [k]
    have : 2 ≤ 8 ^ t := le_trans (by decide : 2 ≤ 8 ^ 1) (Nat.pow_le_pow_right (by decide) ht_pos)
    omega
  refine isSpectralExpander_of_mulVec_norm_le (by positivity) (by
    change ε * (d : ℝ) < (d : ℝ)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by dsimp [d, M]; positivity
    nlinarith) hreg fun g hg ↦ ?_
  let gHat : ZMod R → ZMod m × ZMod m → ℂ := fun ξ p ↦
    ∑ z : ZMod R, (g (p, z) : ℂ) * star (zExp R (ξ * z))
  let AgHat : ZMod R → ZMod m × ZMod m → ℂ := fun ξ p ↦
    ∑ z : ZMod R, ((G.adjMatrix ℝ *ᵥ g) (p, z) : ℂ) * star (zExp R (ξ * z))
  let c : Fin k → ZMod R → ℂ := fun j ξ ↦ ∑ i : Fin s, zExp R (ξ * step (j, i))
  have hAg_eq : ∀ ξ p, AgHat ξ p = ∑ j : Fin k,
      (c j ξ * gHat ξ (ggPowPerm m t (wordOf j) p) +
        star (c j ξ) * gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)) := by
    intro ξ p
    have hlhs_rw : AgHat ξ p = ∑ j : Fin k, ∑ i : Fin s,
        (∑ z : ZMod R, (g (gen ((j, i), true) (p, z)) : ℂ) * star (zExp R (ξ * z)) +
          ∑ z : ZMod R, (g (gen ((j, i), false) (p, z)) : ℂ) * star (zExp R (ξ * z))) := by
      dsimp [AgHat]
      simp_rw [hmulVec]
      push_cast
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      simp_rw [add_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    rw [hlhs_rw]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : ∀ i : Fin s,
        (∑ z : ZMod R, (g (gen ((j, i), true) (p, z)) : ℂ) * star (zExp R (ξ * z))) =
          zExp R (ξ * step (j, i)) * gHat ξ (ggPowPerm m t (wordOf j) p) := fun i ↦ by
      have hshift_sum : (∑ z : ZMod R, (g (ggPowPerm m t (wordOf j) p, z + step (j, i)) : ℂ) *
            star (zExp R (ξ * z))) =
          ∑ z' : ZMod R, (g (ggPowPerm m t (wordOf j) p, z') : ℂ) *
            star (zExp R (ξ * (z' - step (j, i)))) := by
        simpa [add_sub_cancel_right] using
          Equiv.sum_comp (Equiv.addRight (step (j, i))) (fun z' ↦
            (g (ggPowPerm m t (wordOf j) p, z') : ℂ) * star (zExp R (ξ * (z' - step (j, i)))))
      simp only [gen, ↓reduceIte]
      rw [hshift_sum]
      simp_rw [mul_sub, zExp_sub, star_mul', star_star]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ by ring
    have hneg : ∀ i : Fin s,
        (∑ z : ZMod R, (g (gen ((j, i), false) (p, z)) : ℂ) * star (zExp R (ξ * z))) =
          star (zExp R (ξ * step (j, i))) * gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p) :=
      fun i ↦ by
      have hshift_sum : (∑ z : ZMod R, (g (ggPowPerm m t (ggPowInv t (wordOf j)) p,
            z - step (j, i)) : ℂ) * star (zExp R (ξ * z))) =
          ∑ z' : ZMod R, (g (ggPowPerm m t (ggPowInv t (wordOf j)) p, z') : ℂ) *
            star (zExp R (ξ * (z' + step (j, i)))) := by
        simpa [sub_add_cancel] using
          Equiv.sum_comp (Equiv.subRight (step (j, i))) (fun z' ↦
            (g (ggPowPerm m t (ggPowInv t (wordOf j)) p, z') : ℂ) *
              star (zExp R (ξ * (z' + step (j, i)))))
      simp only [gen, Bool.false_eq_true, ↓reduceIte]
      rw [hshift_sum]
      simp_rw [mul_add, zExp_add, star_mul']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ by ring
    have hsum_pos : (∑ i : Fin s, ∑ z : ZMod R,
        (g (gen ((j, i), true) (p, z)) : ℂ) * star (zExp R (ξ * z))) =
        c j ξ * gHat ξ (ggPowPerm m t (wordOf j) p) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hpos i, ← Finset.sum_mul]
    have hsum_neg : (∑ i : Fin s, ∑ z : ZMod R,
        (g (gen ((j, i), false) (p, z)) : ℂ) * star (zExp R (ξ * z))) =
        star (c j ξ) * gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hneg i, ← Finset.sum_mul]
      simp only [c, star_sum]
    calc ∑ i : Fin s, (∑ z : ZMod R, (g (gen ((j, i), true) (p, z)) : ℂ) * star (zExp R (ξ * z)) +
          ∑ z : ZMod R, (g (gen ((j, i), false) (p, z)) : ℂ) * star (zExp R (ξ * z)))
        = (∑ i : Fin s, ∑ z : ZMod R,
            (g (gen ((j, i), true) (p, z)) : ℂ) * star (zExp R (ξ * z))) +
          ∑ i : Fin s, ∑ z : ZMod R,
            (g (gen ((j, i), false) (p, z)) : ℂ) * star (zExp R (ξ * z)) :=
          Finset.sum_add_distrib
      _ = c j ξ * gHat ξ (ggPowPerm m t (wordOf j) p) +
          star (c j ξ) * gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p) := by
          rw [hsum_pos, hsum_neg]
  have hslice_bound : ∀ ξ : ZMod R,
      ∑ p : ZMod m × ZMod m, ‖AgHat ξ p‖ ^ 2 ≤
        (ε * (d : ℝ)) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      have hc0 : ∀ j : Fin k, c j 0 = (s : ℂ) := fun j ↦ by
        simp [c, zExp_zero]
      have hAg0 : ∀ p, AgHat 0 p = (s : ℂ) * ggPowOp m t (gHat 0) p := fun p ↦ by
        rw [hAg_eq]
        simp_rw [hc0, star_natCast]
        have hword_bij : (∑ j : Fin k, (gHat 0 (ggPowPerm m t (wordOf j) p) +
              gHat 0 (ggPowPerm m t (ggPowInv t (wordOf j)) p))) =
            ggPowOp m t (gHat 0) p := by
          let H := ggHalfWords t
          let H' := H.image (ggPowInv t)
          have hdisj : Disjoint H H' := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            rcases Finset.mem_image.mp hw2 with ⟨u, hu, rfl⟩
            simp only [H, ggHalfWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hu
            rw [ggPowInv_ggPowInv] at hw1
            exact lt_asymm hw1 hu
          have hunion : H ∪ H' = Finset.univ := by
            ext w
            simp only [Finset.mem_union, Finset.mem_univ, iff_true]
            rcases lt_trichotomy (Fintype.equivFin (Fin t → Fin 8) w)
                (Fintype.equivFin (Fin t → Fin 8) (ggPowInv t w)) with hlt | heq | hgt
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
            · exact absurd ((Fintype.equivFin (Fin t → Fin 8)).injective heq).symm
                (ggPowInv_ne_self_of_odd ht w)
            · refine Or.inr (Finset.mem_image.mpr ⟨ggPowInv t w, ?_, ggPowInv_ggPowInv t w⟩)
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simpa [ggPowInv_ggPowInv] using hgt⟩
          let eH : Fin k ≃ ↥H :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_ggHalfWords ht])).symm
          have hsum1 : ∑ j : Fin k, gHat 0 (ggPowPerm m t (wordOf j) p) =
              ∑ w ∈ H, gHat 0 (ggPowPerm m t w p) := by
            rw [← Finset.sum_coe_sort H, ← Equiv.sum_comp eH]
          have hsum2 : ∑ j : Fin k, gHat 0 (ggPowPerm m t (ggPowInv t (wordOf j)) p) =
              ∑ w ∈ H', gHat 0 (ggPowPerm m t w p) := by
            rw [Finset.sum_image (fun u₁ _ u₂ _ hu ↦ (ggPowInv t).injective hu),
              ← Finset.sum_coe_sort H, ← Equiv.sum_comp eH]
          rw [Finset.sum_add_distrib, hsum1, hsum2, ← Finset.sum_union hdisj, hunion, ggPowOp_def]
        rw [← hword_bij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hg0_sum : ∑ p : ZMod m × ZMod m, gHat 0 p = 0 := by
        simp only [gHat, zero_mul, zExp_zero, star_one, mul_one]
        rw [← Fintype.sum_prod_type (f := fun v ↦ (g v : ℂ)), ← Complex.ofReal_sum, hg,
          Complex.ofReal_zero]
      have hpow_bd := ggPowOp_norm_sq_le (t := t) hg0_sum
      have hrat : (s : ℝ) * (199 / 25 : ℝ) ^ t ≤ ε * (d : ℝ) := by
        have h199 : (199 / 25 : ℝ) = 8 * (199 / 200 : ℝ) := by norm_num
        have h0 : (0 : ℝ) ≤ (8 : ℝ) ^ t * (s : ℝ) := by positivity
        rw [h199, mul_pow, hd_eq]
        push_cast
        calc (s : ℝ) * ((8 : ℝ) ^ t * (199 / 200 : ℝ) ^ t)
            ≤ (s : ℝ) * ((8 : ℝ) ^ t * (ε / 2)) := by gcongr
          _ = (ε / 2) * ((8 : ℝ) ^ t * (s : ℝ)) := by ring
          _ ≤ ε * ((8 : ℝ) ^ t * (s : ℝ)) := by nlinarith [h0]
      calc ∑ p : ZMod m × ZMod m, ‖AgHat 0 p‖ ^ 2
          = (s : ℝ) ^ 2 * ∑ p : ZMod m × ZMod m, ‖ggPowOp m t (gHat 0) p‖ ^ 2 := by
              simp_rw [hAg0, norm_mul, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
        _ ≤ (s : ℝ) ^ 2 * (((199 / 25 : ℝ) ^ 2) ^ t * ∑ p : ZMod m × ZMod m, ‖gHat 0 p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hpow_bd (sq_nonneg _)
        _ = ((s : ℝ) * (199 / 25 : ℝ) ^ t) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat 0 p‖ ^ 2 := by
              rw [← pow_mul, mul_comm 2 t, pow_mul, mul_pow]; ring
        _ ≤ (ε * (d : ℝ)) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat 0 p‖ ^ 2 := by
              gcongr
    · have hc_bound : ∀ j : Fin k, ‖c j ξ‖ ≤ (ε / 2) * (s : ℝ) := fun j ↦
        (hfourier j ξ hξ).le
      have hpt : ∀ p : ZMod m × ZMod m, ‖AgHat ξ p‖ ^ 2 ≤
          ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 *
            ∑ j : Fin k, (‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
              ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) := by
        intro p
        rw [hAg_eq]
        let α : Fin k × Bool → ℂ := fun jb ↦ if jb.2 then c jb.1 ξ else star (c jb.1 ξ)
        let h : Fin k × Bool → ℂ := fun jb ↦
          if jb.2 then gHat ξ (ggPowPerm m t (wordOf jb.1) p)
          else gHat ξ (ggPowPerm m t (ggPowInv t (wordOf jb.1)) p)
        have hrew : (∑ j : Fin k, (c j ξ * gHat ξ (ggPowPerm m t (wordOf j) p) +
              star (c j ξ) * gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p))) =
            ∑ jb : Fin k × Bool, α jb * h jb := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Fintype.sum_bool]; simp [α, h]
        rw [hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Bool))
          (fun jb ↦ ‖α jb‖) (fun jb ↦ ‖h jb‖)
        have hnorm_sum : ‖∑ jb : Fin k × Bool, α jb * h jb‖ ^ 2 ≤
            (∑ jb : Fin k × Bool, ‖α jb‖ * ‖h jb‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin k × Bool))
            fun jb ↦ α jb * h jb
        have hα_sum : ∑ jb : Fin k × Bool, ‖α jb‖ ^ 2 ≤
            ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 := by
          calc ∑ jb : Fin k × Bool, ‖α jb‖ ^ 2
              ≤ ∑ _jb : Fin k × Bool, ((ε / 2) * (s : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum fun jb _ ↦ ?_
                have hjb : ‖α jb‖ ≤ (ε / 2) * (s : ℝ) := by
                  cases hb : jb.2 <;> simp [α, hb, hc_bound jb.1]
                exact pow_le_pow_left₀ (norm_nonneg _) hjb 2
            _ = ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  Fintype.card_bool, nsmul_eq_mul, mul_comm k 2]
        have hh_sum : ∑ jb : Fin k × Bool, ‖h jb‖ ^ 2 =
            ∑ j : Fin k, (‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
              ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Fintype.sum_bool]; simp [h]
        calc ‖∑ jb : Fin k × Bool, α jb * h jb‖ ^ 2
            ≤ (∑ jb : Fin k × Bool, ‖α jb‖ * ‖h jb‖) ^ 2 := hnorm_sum
          _ ≤ (∑ jb : Fin k × Bool, ‖α jb‖ ^ 2) * (∑ jb : Fin k × Bool, ‖h jb‖ ^ 2) := hcs
          _ ≤ (((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2) *
                ∑ j : Fin k, (‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
                  ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) := by
              rw [← hh_sum]
              exact mul_le_mul_of_nonneg_right hα_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      calc ∑ p : ZMod m × ZMod m, ‖AgHat ξ p‖ ^ 2
          ≤ ∑ p : ZMod m × ZMod m, ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 *
              ∑ j : Fin k, (‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
                ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) :=
              Finset.sum_le_sum fun p _ ↦ hpt p
        _ = ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 *
              ∑ j : Fin k, (∑ p : ZMod m × ZMod m, ‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
                ∑ p : ZMod m × ZMod m, ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_add_distrib
        _ = ((2 * k : ℕ) : ℝ) * ((ε / 2) * (s : ℝ)) ^ 2 *
              (((2 * k : ℕ) : ℝ) * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2) := by
              have hbij : ∀ j : Fin k,
                  (∑ p : ZMod m × ZMod m, ‖gHat ξ (ggPowPerm m t (wordOf j) p)‖ ^ 2 +
                    ∑ p : ZMod m × ZMod m, ‖gHat ξ (ggPowPerm m t (ggPowInv t (wordOf j)) p)‖ ^ 2) =
                  2 * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 := fun j ↦ by
                rw [Equiv.sum_comp (ggPowPerm m t (wordOf j)) (fun p ↦ ‖gHat ξ p‖ ^ 2),
                  Equiv.sum_comp (ggPowPerm m t (ggPowInv t (wordOf j)))
                    (fun p ↦ ‖gHat ξ p‖ ^ 2)]
                ring
              simp_rw [hbij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
        _ = ((ε / 2) * (d : ℝ)) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 := by
              dsimp [d, M]; push_cast; ring
        _ ≤ (ε * (d : ℝ)) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 := by
              gcongr
              have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
              nlinarith
  have hpl_lhs : ∑ ξ : ZMod R, ∑ p : ZMod m × ZMod m, ‖AgHat ξ p‖ ^ 2 =
      (R : ℝ) * ∑ u : (ZMod m × ZMod m) × ZMod R, ((G.adjMatrix ℝ *ᵥ g) u) ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpl := zExp_plancherel R (fun z ↦ ((G.adjMatrix ℝ *ᵥ g) (p, z) : ℂ))
    simpa only [AgHat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hpl
  have hpl_rhs : ∑ ξ : ZMod R, ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 =
      (R : ℝ) * ∑ u : (ZMod m × ZMod m) × ZMod R, g u ^ 2 := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpl := zExp_plancherel R (fun z ↦ (g (p, z) : ℂ))
    simpa only [gHat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hpl
  have htot : (R : ℝ) * ∑ u : (ZMod m × ZMod m) × ZMod R, ((G.adjMatrix ℝ *ᵥ g) u) ^ 2 ≤
      (R : ℝ) * ((ε * (d : ℝ)) ^ 2 * ∑ u : (ZMod m × ZMod m) × ZMod R, g u ^ 2) := by
    calc (R : ℝ) * ∑ u : (ZMod m × ZMod m) × ZMod R, ((G.adjMatrix ℝ *ᵥ g) u) ^ 2
        = ∑ ξ : ZMod R, ∑ p : ZMod m × ZMod m, ‖AgHat ξ p‖ ^ 2 := hpl_lhs.symm
      _ ≤ ∑ ξ : ZMod R, (ε * (d : ℝ)) ^ 2 * ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 :=
          Finset.sum_le_sum fun ξ _ ↦ hslice_bound ξ
      _ = (ε * (d : ℝ)) ^ 2 * ∑ ξ : ZMod R, ∑ p : ZMod m × ZMod m, ‖gHat ξ p‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = (ε * (d : ℝ)) ^ 2 * ((R : ℝ) * ∑ u : (ZMod m × ZMod m) × ZMod R, g u ^ 2) := by
          rw [hpl_rhs]
      _ = (R : ℝ) * ((ε * (d : ℝ)) ^ 2 * ∑ u : (ZMod m × ZMod m) × ZMod R, g u ^ 2) := by ring
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne R))
  exact le_of_mul_le_mul_left htot hR_pos

private lemma exists_isSpectralExpander_family_aux {ε δ : ℝ} (d₀ : ℕ) (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ (d : ℕ), max 1 d₀ ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, ((1 - δ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧
        ∃ G : SimpleGraph (Fin n), G.IsSpectralExpander d (ε * (d : ℝ)) := by
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_lt : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have htend : Filter.Tendsto (fun t : ℕ ↦ (199 / 200 : ℝ) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨t₀, ht₀⟩ := (htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 2))).exists
  let t : ℕ := 2 * (max t₀ d₀) + 1
  have ht_odd : t % 2 = 1 := by omega
  have ht_pos : 1 ≤ t := by omega
  have ht_ge_d₀ : d₀ ≤ t := by omega
  have ht_eps : (199 / 200 : ℝ) ^ t ≤ ε₀ / 2 := by
    have hmono : (199 / 200 : ℝ) ^ t ≤ (199 / 200 : ℝ) ^ t₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hmono.trans (le_of_lt ht₀)
  obtain ⟨s, hs4, σ, η, hfourier⟩ :=
    exists_perm_and_signs_fourier_bound (k := 8 ^ t / 2) (by
      have : 2 ≤ 8 ^ t := le_trans (by decide : 2 ≤ 8 ^ 1) (Nat.pow_le_pow_right (by decide) ht_pos)
      omega) (by positivity : 0 < ε₀ / 2)
  have hs1 : 1 ≤ s := by omega
  let k : ℕ := 8 ^ t / 2
  let M : ℕ := k * s
  let R : ℕ := 2 * M + 1
  let d : ℕ := 2 * M
  have hk_pos : 1 ≤ k := by
    have : 2 ≤ 8 ^ t := le_trans (by decide : 2 ≤ 8 ^ 1) (Nat.pow_le_pow_right (by decide) ht_pos)
    omega
  have hd_pos : 1 ≤ d := by
    have : 1 ≤ M := Nat.mul_pos hk_pos hs1
    omega
  have hd_ge_d₀ : d₀ ≤ d := by
    have h2t : 2 ^ t ≤ 8 ^ t := Nat.pow_le_pow_left (by decide) t
    have htwo_k : 2 * k = 8 ^ t :=
      Nat.mul_div_cancel' (dvd_trans (by decide) (dvd_pow_self 8 (by omega)))
    have hd_eq : d = 8 ^ t * s := by dsimp [d, M]; rw [← htwo_k]; ring
    have hd_ge_8t : 8 ^ t ≤ d := by rw [hd_eq]; exact Nat.le_mul_of_pos_right _ hs1
    exact ht_ge_d₀.trans ((Nat.lt_two_pow_self (n := t)).le.trans (h2t.trans hd_ge_8t))
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((2 : ℝ) / δ)
  let m₁ : ℕ := max 1 m₀
  let N₀ : ℕ := m₁ ^ 2 * R
  refine ⟨d, max_le hd_pos hd_ge_d₀, N₀, fun N hN ↦ ?_⟩
  let m : ℕ := Nat.sqrt (N / R)
  have hR_pos : 0 < R := by omega
  have hm₁_sq : m₁ ^ 2 ≤ N / R := (Nat.le_div_iff_mul_le hR_pos).mpr hN
  have hm_ge : m₁ ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hm₁_sq)
  have hm_pos : 1 ≤ m := le_trans (le_max_left 1 m₀) hm_ge
  have hm_gt : (2 : ℝ) / δ < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_trans (le_max_right 1 m₀) hm_ge))
  have : NeZero m := ⟨by omega⟩
  let n : ℕ := m ^ 2 * R
  have hn_le : n ≤ N := by
    have hm_sq : m ^ 2 ≤ N / R := Nat.sqrt_le' (N / R)
    exact (Nat.le_div_iff_mul_le hR_pos).mp hm_sq
  have hn_ge : (1 - δ) * (N : ℝ) ≤ (n : ℝ) := by
    have hm1_sq : N / R < (m + 1) ^ 2 := Nat.lt_succ_sqrt' (N / R)
    have hN_lt : N < (m + 1) ^ 2 * R := by
      have : N / R * R + N % R = N := Nat.div_add_mod' N R
      have : N % R < R := Nat.mod_lt N hR_pos
      have : N / R + 1 ≤ (m + 1) ^ 2 := hm1_sq
      nlinarith
    have hm2_le : ((m + 1 : ℝ) ^ 2) * (1 - δ) ≤ (m : ℝ) ^ 2 := by
      have hdm : (2 : ℝ) < δ * (m : ℝ) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hδ0).mp hm_gt
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith [sq_nonneg ((m : ℝ) - 1)]
    have hN_r : (N : ℝ) ≤ ((m + 1 : ℝ) ^ 2) * (R : ℝ) := by exact_mod_cast hN_lt.le
    calc (1 - δ) * (N : ℝ)
        ≤ (1 - δ) * (((m + 1 : ℝ) ^ 2) * (R : ℝ)) :=
          mul_le_mul_of_nonneg_left hN_r (by linarith)
      _ = (((m + 1 : ℝ) ^ 2) * (1 - δ)) * (R : ℝ) := by ring
      _ ≤ ((m : ℝ) ^ 2) * (R : ℝ) := mul_le_mul_of_nonneg_right hm2_le (by positivity)
      _ = (n : ℝ) := by dsimp [n]; push_cast; ring
  let V := (ZMod m × ZMod m) × ZMod R
  have hcardV : Fintype.card V = n := by
    simp [V, n, Fintype.card_prod, ZMod.card, sq, mul_assoc]
  let eV : V ≃ Fin n := Fintype.equivFinOfCardEq hcardV
  let G₀ := ggCyclicGraph m t s ht_odd σ η
  have hG₀ : G₀.IsSpectralExpander d (ε₀ * (d : ℝ)) :=
    ggCyclicGraph_isSpectralExpander ht_odd ht_pos hs1 hε₀_pos hε₀_lt ht_eps σ η hfourier
  let G : SimpleGraph (Fin n) := G₀.map eV.toEmbedding
  have hiso : G₀ ≃g G :=
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        change (G₀.map eV.toEmbedding).Adj (eV.toEmbedding u) (eV.toEmbedding v) ↔ G₀.Adj u v
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨u', v', huv', hu', hv'⟩
          rw [← eV.toEmbedding.injective hu', ← eV.toEmbedding.injective hv']
          exact huv'
        · intro huv
          exact ⟨u, v, huv, rfl, rfl⟩ }
  have hG : G.IsSpectralExpander d (ε₀ * (d : ℝ)) :=
    (Iso.isSpectralExpander_iff (d := d) (μ := ε₀ * (d : ℝ)) hiso).mp hG₀
  exact ⟨n, ⟨hn_ge, by exact_mod_cast hn_le⟩, G,
    hG.mono (mul_le_mul_of_nonneg_right hε₀_le (Nat.cast_nonneg d))⟩

/-- Unconditional existence of constant-degree spectral expanders: for every `ε > 0` and
`δ ∈ (0, 1)`, there exist a degree `d ≥ 1` and a threshold `N₀` such that every integer `N ≥ N₀`
admits a `(d, ε * d)`-spectral expander on `n` vertices with `(1 - δ) * N ≤ n ≤ N`. -/
theorem exists_isSpectralExpander_family {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (d : ℕ), 1 ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, ((1 - δ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧
        ∃ G : SimpleGraph (Fin n), G.IsSpectralExpander d (ε * (d : ℝ)) := by
  obtain ⟨d, hd, N₀, hfam⟩ := exists_isSpectralExpander_family_aux 1 hε hδ0 hδ1
  exact ⟨d, (le_max_left 1 1).trans hd, N₀, hfam⟩

/-- Unconditional existence of constant-degree spectral expanders with prescribed minimum degree
`d₀ ≤ d`: for every `d₀ : ℕ`, `ε > 0`, and `δ ∈ (0, 1)`, there exist `d ≥ max 1 d₀` and `N₀`
such that every `N ≥ N₀` admits a `(d, ε * d)`-spectral expander on `n` vertices with
`(1 - δ) * N ≤ n ≤ N`. -/
theorem exists_isSpectralExpander_family_ge (d₀ : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ (d : ℕ), 1 ≤ d ∧ d₀ ≤ d ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ n : ℕ, ((1 - δ) * (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) ∧
        ∃ G : SimpleGraph (Fin n), G.IsSpectralExpander d (ε * (d : ℝ)) := by
  obtain ⟨d, hd, N₀, hfam⟩ := exists_isSpectralExpander_family_aux d₀ hε hδ0 hδ1
  exact ⟨d, (le_max_left 1 d₀).trans hd, (le_max_right 1 d₀).trans hd, N₀, hfam⟩

end ExpanderFamilyConstruction

/-! ### 3. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive and negative witness for
`SimpleGraph.isSpectralExpander_of_mulVec_norm_le` on `Fin 3`. -/
theorem isSpectralExpander_of_mulVec_norm_le_witness :
    ((⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 1) ∧
      ¬ ((⊤ : SimpleGraph (Fin 3)).IsSpectralExpander 2 0) := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := fun v ↦ by
    fin_cases v <;> decide
  have hcontr : ∀ g : Fin 3 → ℝ, (∑ v : Fin 3, g v = 0) →
      ∑ v : Fin 3, (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ g) v) ^ 2 ≤
        (1 : ℝ) ^ 2 * ∑ v : Fin 3, g v ^ 2 := fun g hg ↦ by
    have heig : ∀ v : Fin 3,
        ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ *ᵥ g) v = -g v := fun v ↦ by
      rw [adjMatrix_mulVec_apply, SimpleGraph.neighborFinset_eq_filter]
      rw [Fin.sum_univ_three] at hg
      fin_cases v <;> simp [Finset.sum_filter, Fin.sum_univ_three] <;> linarith
    simp_rw [heig, neg_sq, one_pow, one_mul, le_rfl]
  exact ⟨isSpectralExpander_of_mulVec_norm_le (G := (⊤ : SimpleGraph (Fin 3)))
    (d := 2) (μ := 1) (by norm_num) (by norm_num) hreg hcontr,
    fun h ↦ not_isSpectralExpander_top_fin_three (h.mono (by norm_num))⟩

/-- Concrete non-vacuity witness instantiating `SimpleGraph.exists_isSpectralExpander_family` at
`ε = 1 / 2` and `δ = 1 / 2`. -/
theorem exists_isSpectralExpander_family_witness :
    ∃ (d n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ d ∧ 1 ≤ n ∧ G.IsSpectralExpander d ((1 / 2 : ℝ) * (d : ℝ)) := by
  obtain ⟨d, hd, N₀, hfam⟩ :=
    exists_isSpectralExpander_family (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
  obtain ⟨n, ⟨hn_ge, _⟩, G, hG⟩ := hfam (max 2 N₀) (le_max_right 2 N₀)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by
      have : (2 : ℝ) ≤ (max 2 N₀ : ℕ) := by exact_mod_cast le_max_left 2 N₀
      linarith
    exact_mod_cast this
  exact ⟨d, n, G, hd, hn1, hG⟩

end Witnesses

end SimpleGraph
