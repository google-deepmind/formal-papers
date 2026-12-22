module

public import PaperLib.Combinatorics.PointPlaneIncidence.KleinProjection
public import PaperLib.Combinatorics.PointPlaneIncidence.SurfaceIncidence

import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Proof of Rudnev's Point–Plane Incidence Theorem

This module proves the balanced bipartite skew-line incidence theorem over algebraically closed
fields of large characteristic (`card_meets_balanced_skew_lines_le`) by combining:

* parameter counting (`LineSurface.exists_homogeneous_vanishesOnLine`),
* irreducible homogeneous factorization (`LineSurface.exists_irreducible_factors_of_isHomogeneous`),
* cross-component and pairwise-intersection line bounds
  (`LineSurface.card_meets_of_not_vanishesOnLine_le`,
  `BertiniSlice.card_lines_on_surface_inter_le`),
* the degree `1`, degree `2`, and degree `≥ 3` irreducible surface bounds
  (`LineSurface.card_meets_deg_one_le`, `LineSurface.card_meets_deg_two_le`,
  `SurfaceIncidence.card_meets_deg_ge_three_le`).

Applying `KleinProjection.rudnev_of_balanced_skew_lines` with `M₀ = 5000` and `C₀ = 200000` then
yields `Projectivization.rudnev_point_plane_incidence_orthogonal` over arbitrary fields `F`.
-/

open scoped Finset

namespace Projectivization

universe u

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ s, f i ^ m ≤ (∑ i ∈ s, f i) ^ m := by
  have hterm : ∀ i ∈ s, f i ^ m ≤ f i * (∑ j ∈ s, f j) ^ (m - 1) := fun i hi ↦ by
    have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    calc f i ^ m = f i * f i ^ (m - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hm]
      _ ≤ f i * (∑ j ∈ s, f j) ^ (m - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
  calc ∑ i ∈ s, f i ^ m
      ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ (m - 1) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ (m - 1) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i ∈ s, f i) ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]

/-- Double-counting lines of a family `ℒ` distributed across irreducible factors `G` of total
degree `≤ D`. -/
private lemma sum_card_on_factors_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {D : ℕ} (hcharD : p = 0 ∨ D < p)
    (G : Finset (MvPolynomial (Fin 4) K))
    (hG_irr : ∀ g ∈ G, Irreducible g ∧ g.IsHomogeneous g.totalDegree ∧ 1 ≤ g.totalDegree)
    (hG_ndvd : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ g₁ ∣ g₂)
    (hG_sum : ∑ g ∈ G, g.totalDegree ≤ D)
    (ℒ : Finset (ProjLine K))
    [∀ g : MvPolynomial (Fin 4) K, DecidablePred fun L : ProjLine K ↦ VanishesOnLine g L] :
    (∑ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L} ≤ #ℒ + D ^ 2) ∧
    (∑ g ∈ G, g.totalDegree * #{L ∈ ℒ | VanishesOnLine g L} ≤ D * #ℒ + D ^ 3) := by
  classical
  let ℒ_uniq : MvPolynomial (Fin 4) K → Finset (ProjLine K) := fun g ↦
    ℒ.filter fun L ↦ VanishesOnLine g L ∧ ∀ g' ∈ G, g' ≠ g → ¬ VanishesOnLine g' L
  let ℒ_mult : MvPolynomial (Fin 4) K → Finset (ProjLine K) := fun g ↦
    ℒ.filter fun L ↦ VanishesOnLine g L ∧ ∃ g' ∈ G, g' ≠ g ∧ VanishesOnLine g' L
  have huniq_disj : (G : Set (MvPolynomial (Fin 4) K)).PairwiseDisjoint ℒ_uniq := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (ℒ_uniq g₁) (ℒ_uniq g₂)
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    simp only [ℒ_uniq, Finset.mem_filter] at hL1 hL2
    exact hL1.2.2 g₂ hg₂ hne.symm hL2.2.1
  have huniq_sum : ∑ g ∈ G, #(ℒ_uniq g) ≤ #ℒ := by
    rw [← Finset.card_biUnion huniq_disj]
    refine Finset.card_le_card fun L hL ↦ ?_
    obtain ⟨g, _, hLg⟩ := Finset.mem_biUnion.mp hL
    exact (Finset.mem_filter.mp hLg).1
  have hmult_le : ∀ g ∈ G, #(ℒ_mult g) ≤ g.totalDegree * D := by
    intro g hg
    obtain ⟨hg_irr, hg_hom, hg_pos⟩ := hG_irr g hg
    have hg_le_D : g.totalDegree ≤ D :=
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hcov : ℒ_mult g ⊆ (G.erase g).biUnion
        (fun g' ↦ ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L) := by
      intro L hL
      simp only [ℒ_mult, Finset.mem_filter] at hL
      obtain ⟨g', hg'G, hne, hvg'⟩ := hL.2.2
      exact Finset.mem_biUnion.mpr ⟨g', Finset.mem_erase.mpr ⟨hne, hg'G⟩,
        Finset.mem_filter.mpr ⟨hL.1, hL.2.1, hvg'⟩⟩
    calc #(ℒ_mult g)
        ≤ #((G.erase g).biUnion
            (fun g' ↦ ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L)) :=
          Finset.card_le_card hcov
      _ ≤ ∑ g' ∈ G.erase g, #{L ∈ ℒ | VanishesOnLine g L ∧ VanishesOnLine g' L} :=
          Finset.card_biUnion_le
      _ ≤ ∑ g' ∈ G.erase g, g.totalDegree * g'.totalDegree := by
          refine Finset.sum_le_sum fun g' hg' ↦ ?_
          have hne : g' ≠ g := (Finset.mem_erase.mp hg').1
          have hg'G : g' ∈ G := (Finset.mem_erase.mp hg').2
          exact card_lines_on_surface_inter_le hg_pos (hcharD.imp id fun h ↦ by omega)
            hg_hom hg_irr (hG_irr g' hg'G).2.1 (hG_ndvd g hg g' hg'G hne.symm)
            (ℒ.filter fun L ↦ VanishesOnLine g L ∧ VanishesOnLine g' L)
            (fun L hL ↦ (Finset.mem_filter.mp hL).2)
      _ = g.totalDegree * ∑ g' ∈ G.erase g, g'.totalDegree := (Finset.mul_sum _ _ _).symm
      _ ≤ g.totalDegree * ∑ g' ∈ G, g'.totalDegree :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset (Finset.erase_subset g G))
      _ ≤ g.totalDegree * D := Nat.mul_le_mul_left _ hG_sum
  have hsplit : ∀ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L} ≤ #(ℒ_uniq g) + g.totalDegree * D := by
    intro g hg
    have hsub : {L ∈ ℒ | VanishesOnLine g L} ⊆ ℒ_uniq g ∪ ℒ_mult g := by
      intro L hL
      rw [Finset.mem_filter] at hL
      by_cases hex : ∃ g' ∈ G, g' ≠ g ∧ VanishesOnLine g' L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL.1, hL.2, hex⟩)
      · push Not at hex
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL.1, hL.2, hex⟩)
    calc #{L ∈ ℒ | VanishesOnLine g L}
        ≤ #(ℒ_uniq g ∪ ℒ_mult g) := Finset.card_le_card hsub
      _ ≤ #(ℒ_uniq g) + #(ℒ_mult g) := Finset.card_union_le _ _
      _ ≤ #(ℒ_uniq g) + g.totalDegree * D := Nat.add_le_add_left (hmult_le g hg) _
  constructor
  · calc ∑ g ∈ G, #{L ∈ ℒ | VanishesOnLine g L}
        ≤ ∑ g ∈ G, (#(ℒ_uniq g) + g.totalDegree * D) := Finset.sum_le_sum hsplit
      _ = (∑ g ∈ G, #(ℒ_uniq g)) + (∑ g ∈ G, g.totalDegree) * D := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ #ℒ + D * D := Nat.add_le_add huniq_sum (Nat.mul_le_mul_right D hG_sum)
      _ = #ℒ + D ^ 2 := by ring
  · have hdeg_le : ∀ g ∈ G, g.totalDegree ≤ D := fun g hg ↦
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hsum_sq : ∑ g ∈ G, g.totalDegree ^ 2 ≤ D ^ 2 :=
      (sum_pow_le_pow_sum G (fun g ↦ g.totalDegree) (by omega)).trans
        (Nat.pow_le_pow_left hG_sum 2)
    calc ∑ g ∈ G, g.totalDegree * #{L ∈ ℒ | VanishesOnLine g L}
        ≤ ∑ g ∈ G, g.totalDegree * (#(ℒ_uniq g) + g.totalDegree * D) :=
          Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_left _ (hsplit g hg)
      _ = (∑ g ∈ G, g.totalDegree * #(ℒ_uniq g)) +
            (∑ g ∈ G, g.totalDegree ^ 2) * D := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun g _ ↦ by ring
      _ ≤ (∑ g ∈ G, D * #(ℒ_uniq g)) + D ^ 2 * D :=
          Nat.add_le_add
            (Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_right _ (hdeg_le g hg))
            (Nat.mul_le_mul_right D hsum_sq)
      _ = D * (∑ g ∈ G, #(ℒ_uniq g)) + D ^ 3 := by rw [← Finset.mul_sum]; ring
      _ ≤ D * #ℒ + D ^ 3 := Nat.add_le_add_right (Nat.mul_le_mul_left D huniq_sum) _

private theorem card_meets_balanced_skew_lines_le
    (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (𝒜 ℬ : Finset (ProjLine K)) (k : ℕ)
    (hBA : #ℬ ≤ #𝒜) (hchar : p = 0 ∨ 5000 * #𝒜 < p ^ 2)
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (hcommon : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ →
      ∀ [DecidablePred fun L : ProjLine K ↦ L.Meets M₁ ∧ L.Meets M₂],
      #{L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂} ≤ k)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    (#{x ∈ 𝒜 ×ˢ ℬ | x.1.Meets x.2} : ℝ) ≤
      (200000 : ℝ) * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ) + (k : ℝ) * (#𝒜 : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos #𝒜 with hA0 | hApos
  · have hB0 : #ℬ = 0 := Nat.le_zero.mp (hBA.trans_eq hA0)
    rw [Finset.card_eq_zero.mp hA0, Finset.card_eq_zero.mp hB0]
    simp
  let D : ℕ := Nat.sqrt (12 * #𝒜) + 1
  have hD_sq_gt : 12 * #𝒜 < D ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (12 * #𝒜)
    simpa [D, sq] using hlt
  have hD_sq_le : D ^ 2 ≤ 26 * #𝒜 := by
    set s := Nat.sqrt (12 * #𝒜)
    have hs2 : s ^ 2 ≤ 12 * #𝒜 := by simpa [sq] using Nat.sqrt_le (12 * #𝒜)
    have h2s : 2 * s ≤ s ^ 2 + 1 := by
      cases s with
      | zero => simp
      | succ m => nlinarith
    have hD2 : D ^ 2 = s ^ 2 + 2 * s + 1 := by dsimp only [D]; ring
    omega
  have hchar10D : p = 0 ∨ 10 * D < p := by
    rcases hchar with rfl | hlt
    · exact Or.inl rfl
    · right
      by_contra hle
      push Not at hle
      have hsq : p ^ 2 ≤ (10 * D) ^ 2 := Nat.pow_le_pow_left hle 2
      have h100 : (10 * D) ^ 2 = 100 * D ^ 2 := by ring
      omega
  have hparam : 6 * #(𝒜 ∪ ℬ) < (D + 3) * (D + 2) := by
    have hu : #(𝒜 ∪ ℬ) ≤ 2 * #𝒜 := (Finset.card_union_le 𝒜 ℬ).trans (by omega)
    have hD2_lt : D ^ 2 < (D + 3) * (D + 2) := by nlinarith
    omega
  obtain ⟨f, hf0, hfD, hf_van⟩ := exists_homogeneous_vanishesOnLine (𝒜 ∪ ℬ) D hparam
  obtain ⟨G, hG_irr, hG_ndvd, hG_sum, hG_cov⟩ :=
    exists_irreducible_factors_of_isHomogeneous D f hf0 hfD
  let I_all := (𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2
  let I_same := I_all.filter fun x ↦ ∃ g ∈ G, VanishesOnLine g x.1 ∧ VanishesOnLine g x.2
  let I_cross := I_all.filter fun x ↦ ∀ g ∈ G, ¬ (VanishesOnLine g x.1 ∧ VanishesOnLine g x.2)
  have hI_split : #I_all ≤ #I_same + #I_cross := by
    have hsub : I_all ⊆ I_same ∪ I_cross := by
      intro x hx
      by_cases h : ∃ g ∈ G, VanishesOnLine g x.1 ∧ VanishesOnLine g x.2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx, fun g hg hvg ↦ h ⟨g, hg, hvg⟩⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Cross-component bound: `#I_cross ≤ D * #𝒜`.
  have hM_cov : ∀ M : ℬ, ∃ g ∈ G, VanishesOnLine g M.val := fun M ↦
    hG_cov M.val (hf_van M.val (Finset.mem_union_right 𝒜 M.property))
  choose gOf hgOf_mem hgOf_van using hM_cov
  have hI_cross_le : #I_cross ≤ D * #𝒜 := by
    have hsum_L : #I_cross =
        ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)} := by
      have hfilt : I_cross = (𝒜 ×ˢ ℬ).filter
          (fun x ↦ x.1.Meets x.2 ∧ ∀ g ∈ G, ¬ (VanishesOnLine g x.1 ∧ VanishesOnLine g x.2)) := by
        ext x; simp [I_cross, I_all, and_assoc]
      rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun M _ ↦ by dsimp only; split_ifs <;> rfl
    rw [hsum_L]
    calc ∑ L ∈ 𝒜, #{M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)}
        ≤ ∑ _L ∈ 𝒜, D := by
          refine Finset.sum_le_sum fun L _ ↦ ?_
          let ℬ_L := {M ∈ ℬ | L.Meets M ∧ ∀ g ∈ G, ¬ (VanishesOnLine g L ∧ VanishesOnLine g M)}
          let G_notL := G.filter fun g ↦ ¬ VanishesOnLine g L
          have hcov_L : ℬ_L ⊆ G_notL.biUnion
              (fun g ↦ {M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M}) := by
            intro M hM
            simp only [ℬ_L, Finset.mem_filter] at hM
            let g := gOf ⟨M, hM.1⟩
            have hgG : g ∈ G := hgOf_mem ⟨M, hM.1⟩
            have hgv : VanishesOnLine g M := hgOf_van ⟨M, hM.1⟩
            have hnv : ¬ VanishesOnLine g L := fun hL ↦ hM.2.2 g hgG ⟨hL, hgv⟩
            exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hgG, hnv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hM.1, hgv⟩, hM.2.1⟩⟩
          calc #ℬ_L
              ≤ #(G_notL.biUnion
                  (fun g ↦ {M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M})) :=
                Finset.card_le_card hcov_L
            _ ≤ ∑ g ∈ G_notL, #{M ∈ ℬ.filter (fun M ↦ VanishesOnLine g M) | L.Meets M} :=
                Finset.card_biUnion_le
            _ ≤ ∑ g ∈ G_notL, g.totalDegree := by
                refine Finset.sum_le_sum fun g hg ↦ ?_
                rw [Finset.mem_filter] at hg
                exact card_meets_of_not_vanishesOnLine_le (hG_irr g hg.1).2.1 hg.2
                  (ℬ.filter fun M ↦ VanishesOnLine g M)
                  (fun M₁ hM₁ M₂ hM₂ ↦
                    hℬ_skew M₁ (Finset.mem_filter.mp hM₁).1 M₂ (Finset.mem_filter.mp hM₂).1)
                  (fun M hM ↦ (Finset.mem_filter.mp hM).2)
            _ ≤ ∑ g ∈ G, g.totalDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ G)
            _ ≤ D := hG_sum
      _ = #𝒜 * D := by simp
      _ = D * #𝒜 := Nat.mul_comm _ _
  -- Same-component bound via degree 1, degree 2, and degree `≥ 3` surface bounds.
  let 𝒜_on : MvPolynomial (Fin 4) K → Finset (ProjLine K) :=
    fun g ↦ 𝒜.filter fun L ↦ VanishesOnLine g L
  let ℬ_on : MvPolynomial (Fin 4) K → Finset (ProjLine K) :=
    fun g ↦ ℬ.filter fun M ↦ VanishesOnLine g M
  have hI_same_cov : I_same ⊆ G.biUnion
      (fun g ↦ (𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ x.1.Meets x.2) := by
    intro ⟨L, M⟩ hx
    simp only [I_same, I_all, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨g, hgG, hvL, hvM⟩ := hx.2
    exact Finset.mem_biUnion.mpr ⟨g, hgG, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx.1.1.1, hvL⟩,
        Finset.mem_filter.mpr ⟨hx.1.1.2, hvM⟩⟩, hx.1.2⟩⟩
  have hcomp_bound : ∀ g ∈ G,
      #((𝒜_on g ×ˢ ℬ_on g).filter fun x ↦ x.1.Meets x.2) ≤
        400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
          k * #(ℬ_on g) + #(𝒜_on g) := by
    intro g hg
    obtain ⟨hg_irr, hg_hom, hg_pos⟩ := hG_irr g hg
    have hg_le_D : g.totalDegree ≤ D :=
      (Finset.single_le_sum (f := fun h : MvPolynomial (Fin 4) K ↦ h.totalDegree)
        (fun _ _ ↦ Nat.zero_le _) hg).trans hG_sum
    have hA_sk : ∀ L₁ ∈ 𝒜_on g, ∀ L₂ ∈ 𝒜_on g, L₁ ≠ L₂ → ¬ L₁.Meets L₂ :=
      fun L₁ h1 L₂ h2 ↦ h𝒜_skew L₁ (Finset.mem_filter.mp h1).1 L₂ (Finset.mem_filter.mp h2).1
    have hB_sk : ∀ M₁ ∈ ℬ_on g, ∀ M₂ ∈ ℬ_on g, M₁ ≠ M₂ → ¬ M₁.Meets M₂ :=
      fun M₁ h1 M₂ h2 ↦ hℬ_skew M₁ (Finset.mem_filter.mp h1).1 M₂ (Finset.mem_filter.mp h2).1
    have hA_v : ∀ L ∈ 𝒜_on g, VanishesOnLine g L := fun L h ↦ (Finset.mem_filter.mp h).2
    have hB_v : ∀ M ∈ ℬ_on g, VanishesOnLine g M := fun M h ↦ (Finset.mem_filter.mp h).2
    by_cases h1 : g.totalDegree = 1
    · have hbd := card_meets_deg_one_le hg_irr.ne_zero (h1 ▸ hg_hom) (𝒜_on g) (ℬ_on g)
        hA_sk hB_sk hA_v hB_v
      have hpow : 1 ≤ g.totalDegree ^ 3 := by rw [h1]; norm_num
      omega
    · by_cases h2 : g.totalDegree = 2
      · have hcomm_g : ∀ M₁ ∈ ℬ_on g, ∀ M₂ ∈ ℬ_on g, M₁ ≠ M₂ →
            ∀ [DecidablePred fun L : ProjLine K ↦ L.Meets M₁ ∧ L.Meets M₂],
              #{L ∈ 𝒜_on g | L.Meets M₁ ∧ L.Meets M₂} ≤ k := by
          intro M₁ hM₁ M₂ hM₂ hne _
          have hsub : {L ∈ 𝒜_on g | L.Meets M₁ ∧ L.Meets M₂} ⊆
              {L ∈ 𝒜 | L.Meets M₁ ∧ L.Meets M₂} := fun L hL ↦ by
            rw [Finset.mem_filter] at hL ⊢
            exact ⟨(Finset.mem_filter.mp hL.1).1, hL.2⟩
          exact (Finset.card_le_card hsub).trans
            (hcommon M₁ (Finset.mem_filter.mp hM₁).1 M₂ (Finset.mem_filter.mp hM₂).1 hne)
        have hbd := card_meets_deg_two_le (h2 ▸ hg_hom) hg_irr (𝒜_on g) (ℬ_on g) k
          hB_sk hA_v hB_v hcomm_g
        omega
      · have hge3 : 3 ≤ g.totalDegree := by omega
        have hchar_g : p = 0 ∨ 10 * g.totalDegree < p := hchar10D.imp id fun h ↦ by omega
        have hbd := card_meets_deg_ge_three_le hge3 hchar_g hg_hom hg_irr (𝒜_on g) (ℬ_on g)
          hA_sk hB_sk hA_v hB_v
        omega
  obtain ⟨hsumA1, hsumA_deg⟩ :=
    sum_card_on_factors_le (hchar10D.imp id fun h ↦ by omega) G hG_irr hG_ndvd hG_sum 𝒜
  obtain ⟨hsumB1, hsumB_deg⟩ :=
    sum_card_on_factors_le (hchar10D.imp id fun h ↦ by omega) G hG_irr hG_ndvd hG_sum ℬ
  have hsum_cube : ∑ g ∈ G, g.totalDegree ^ 3 ≤ D ^ 3 :=
    (sum_pow_le_pow_sum G (fun g ↦ g.totalDegree) (by omega)).trans
      (Nat.pow_le_pow_left hG_sum 3)
  have hI_same_le : #I_same ≤
      800 * D * #𝒜 + 1200 * D ^ 3 + k * (#𝒜 + D ^ 2) + (#𝒜 + D ^ 2) := by
    have h1 : #I_same ≤ ∑ g ∈ G,
        (400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
          k * #(ℬ_on g) + #(𝒜_on g)) :=
      ((Finset.card_le_card hI_same_cov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum hcomp_bound)
    have hexp : ∑ g ∈ G,
          (400 * (g.totalDegree * (#(𝒜_on g) + #(ℬ_on g)) + g.totalDegree ^ 3) +
            k * #(ℬ_on g) + #(𝒜_on g)) =
        400 * ((∑ g ∈ G, g.totalDegree * #(𝒜_on g)) +
            (∑ g ∈ G, g.totalDegree * #(ℬ_on g)) + (∑ g ∈ G, g.totalDegree ^ 3)) +
          k * (∑ g ∈ G, #(ℬ_on g)) + (∑ g ∈ G, #(𝒜_on g)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp] at h1
    have hB1' : ∑ g ∈ G, #(ℬ_on g) ≤ #𝒜 + D ^ 2 := hsumB1.trans (Nat.add_le_add_right hBA _)
    have hBdeg' : ∑ g ∈ G, g.totalDegree * #(ℬ_on g) ≤ D * #𝒜 + D ^ 3 :=
      hsumB_deg.trans (Nat.add_le_add_right (Nat.mul_le_mul_left D hBA) _)
    nlinarith [h1, hsumA1, hsumA_deg, hB1', hBdeg', hsum_cube]
  have hI_nat : #I_all ≤ 801 * D * #𝒜 + 1200 * D ^ 3 + k * (#𝒜 + D ^ 2) + (#𝒜 + D ^ 2) := by
    nlinarith [hI_split, hI_same_le, hI_cross_le]
  -- Convert the natural-number bound to `ℝ` with `D ≤ 6 * √(#𝒜)`.
  have hA_real_ge1 : (1 : ℝ) ≤ (#𝒜 : ℝ) := by exact_mod_cast hApos
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (#𝒜 : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA_real_ge1
  have hD_sq_real : (D : ℝ) ^ 2 ≤ 26 * (#𝒜 : ℝ) := by exact_mod_cast hD_sq_le
  have hD_real : (D : ℝ) ≤ 6 * Real.sqrt (#𝒜 : ℝ) := by
    have h1 : (D : ℝ) ^ 2 ≤ (6 * Real.sqrt (#𝒜 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg #𝒜)]
      nlinarith
    have hnn : 0 ≤ 6 * Real.sqrt (#𝒜 : ℝ) := by positivity
    nlinarith [sq_nonneg ((D : ℝ) - 6 * Real.sqrt (#𝒜 : ℝ)),
      Nat.cast_nonneg (α := ℝ) D, hnn]
  have hD_cube_real : (D : ℝ) ^ 3 ≤ 156 * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ)) := by
    have h1 : (D : ℝ) ^ 3 = (D : ℝ) ^ 2 * (D : ℝ) := by ring
    rw [h1]
    have h2 : (D : ℝ) ^ 2 * (D : ℝ) ≤ (26 * (#𝒜 : ℝ)) * (6 * Real.sqrt (#𝒜 : ℝ)) :=
      mul_le_mul hD_sq_real hD_real (Nat.cast_nonneg D) (by positivity)
    linarith
  have hI_real : (#I_all : ℝ) ≤
      801 * (D : ℝ) * (#𝒜 : ℝ) + 1200 * (D : ℝ) ^ 3 +
        (k : ℝ) * ((#𝒜 : ℝ) + (D : ℝ) ^ 2) + ((#𝒜 : ℝ) + (D : ℝ) ^ 2) := by
    exact_mod_cast hI_nat
  have hA_le_Asqrt : (#𝒜 : ℝ) ≤ (#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg #𝒜) hsqrt_ge1
  have hterm1 : 801 * (D : ℝ) * (#𝒜 : ℝ) ≤ 4806 * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ)) := by
    nlinarith [hD_real, Nat.cast_nonneg (α := ℝ) #𝒜]
  have hterm2 : 1200 * (D : ℝ) ^ 3 ≤ 187200 * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ)) := by
    linarith [hD_cube_real]
  have hterm3 : (k : ℝ) * ((#𝒜 : ℝ) + (D : ℝ) ^ 2) ≤ 27 * ((k : ℝ) * (#𝒜 : ℝ)) := by
    have hle : (#𝒜 : ℝ) + (D : ℝ) ^ 2 ≤ 27 * (#𝒜 : ℝ) := by linarith [hD_sq_real]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hterm4 : (#𝒜 : ℝ) + (D : ℝ) ^ 2 ≤ 27 * ((#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ)) := by
    nlinarith [hD_sq_real, hA_le_Asqrt]
  have hsqrt_nn : 0 ≤ (#𝒜 : ℝ) * Real.sqrt (#𝒜 : ℝ) := by positivity
  have hkA_nn : 0 ≤ (k : ℝ) * (#𝒜 : ℝ) := by positivity
  change (#I_all : ℝ) ≤ _
  linarith

/-- **Rudnev's point–plane incidence theorem** in orthogonal-pair form over arbitrary fields
`F : Type u`, obtained by reducing via `KleinProjection.rudnev_of_balanced_skew_lines` to the
algebraically closed balanced skew-line incidence bound `card_meets_balanced_skew_lines_le`. -/
public theorem rudnev_point_plane_incidence_orthogonal :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u) [Field F] (p : ℕ) [CharP F p]
        (P Q : Finset (Projectivization F (Fin 4 → F))) (k : ℕ),
        #P ≤ #Q → (p ≠ 0 → #P < p ^ 2) →
        (∀ L : Finset (Projectivization F (Fin 4 → F)), L ⊆ P →
          IsCollinear (L : Set (Projectivization F (Fin 4 → F))) → #L ≤ k) →
        ∀ [DecidablePred fun x : Projectivization F (Fin 4 → F) ×
            Projectivization F (Fin 4 → F) ↦ x.1.orthogonal x.2],
          (#{x ∈ P ×ˢ Q | x.1.orthogonal x.2} : ℝ) ≤
            C * ((#Q : ℝ) * Real.sqrt (#P : ℝ) + (k : ℝ) * (#Q : ℝ)) :=
  rudnev_of_balanced_skew_lines 5000 (by norm_num) 200000 (by norm_num)
    card_meets_balanced_skew_lines_le

end Projectivization
