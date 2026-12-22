/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.FolnerDensity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Bochner.DiscreteGroup
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# The Bogoliouboff–Følner Difference-Set Theorem

This module proves the Bogoliouboff–Følner difference-set theorem on countable abelian groups: if
`A ⊆ G` has strictly positive sequential upper Banach density, then `A - A` contains `B \ Z` for a
Bohr neighborhood `B` of `0` and a set `Z` of zero sequential upper Banach density, and
consequently `(A - A) - (A - A)` is a Bohr neighborhood of `0`.

## Main results

* `PaperLib.AddCommGroup.exists_symmetric_isBohrNbhdAt_zero_add_subset`: symmetric sum-set
  refinement for Bohr neighborhoods of `0`.
* `PaperLib.AddCommGroup.bogoliubov_folner_part1`: if `0 < AddGroup.folnerUpperBanachDensity G A`,
  then `A - A` contains `B \ Z` for a Bohr neighborhood `B` of `0` and a set `Z` of density `0`.
* `PaperLib.AddCommGroup.bogoliubov_folner_part2`: if `0 < AddGroup.folnerUpperBanachDensity G A`,
  then `(A - A) - (A - A)` is a Bohr neighborhood of `0`.
* Concrete examples on `ℤ`:
  `PaperLib.AddCommGroup.exists_bohrNbhdAt_zero_sdiff_sub_even_int`,
  `PaperLib.AddCommGroup.isBohrNbhdAt_zero_sub_sub_even_int`,
  `PaperLib.AddCommGroup.isBohrNbhdAt_zero_even_int`,
  `PaperLib.AddCommGroup.exists_symmetric_isBohrNbhdAt_zero_add_subset_even_int`,
  `PaperLib.AddCommGroup.not_folnerUpperBanachDensity_pos_singleton_zero_int`,
  `PaperLib.AddCommGroup.not_isBohrNbhdAt_zero_sub_sub_singleton_zero_int`, and
  `PaperLib.AddCommGroup.not_exists_bohrNbhdAt_zero_sdiff_sub_singleton_zero_int`.

## References

* E. Følner, *Generalization of a theorem of Bogoliouboff to topological groups. With an appendix
  on Banach mean values in nonabelian groups*, Mathematica Scandinavica **2** (1954), 5–18,
  `doi:10.7146/math.scand.a-10389`.
* W. Rudin, *Fourier Analysis on Groups*, John Wiley & Sons, New York, 1990,
  `doi:10.1002/9781118165621`.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* John T. Griesmer, *Bohr topology and difference sets for some abelian groups*,
  arXiv:1608.01014 (2016) (source licensed under CC BY 4.0).

## Tags

Bogoliouboff–Følner, Bogoliubov–Følner, difference set, Bohr neighborhood, Følner sequence,
Banach density, Pontryagin duality, Bochner theorem
-/

public section

open ComplexConjugate Filter MeasureTheory Set TopologicalSpace AddCommGroup AddGroup
open scoped ComplexOrder Pointwise Topology symmDiff

namespace PaperLib.AddCommGroup

section SymmetricRefinement

/-- Every Bohr neighborhood `B` of `0` in an abelian group contains `W + W` for some symmetric
Bohr neighborhood `W` of `0` satisfying `-W = W`. -/
theorem exists_symmetric_isBohrNbhdAt_zero_add_subset {G : Type*} [AddCommGroup G]
    {B : Set G} (hB : IsBohrNbhdAt 0 B) :
    ∃ W : Set G, IsBohrNbhdAt 0 W ∧ (-W = W) ∧ W + W ⊆ B := by
  have hB' : Bohr.toBohr '' B ∈ 𝓝 (0 : Bohr G) := by
    simpa [isBohrNbhdAt_iff, map_zero] using hB
  have hadd : (fun p : Bohr G × Bohr G ↦ p.1 + p.2) ⁻¹' (Bohr.toBohr '' B) ∈
      𝓝 ((0 : Bohr G), (0 : Bohr G)) :=
    (continuous_add.continuousAt (x := ((0 : Bohr G), (0 : Bohr G)))).preimage_mem_nhds
      (by simpa using hB')
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hadd
  obtain ⟨V₁, hV₁, V₂, hV₂, hprod⟩ := hadd
  let V₀ : Set (Bohr G) := V₁ ∩ V₂
  have hV₀ : V₀ ∈ 𝓝 (0 : Bohr G) := Filter.inter_mem hV₁ hV₂
  have hnegV₀ : -V₀ ∈ 𝓝 (0 : Bohr G) :=
    (continuous_neg.continuousAt (x := (0 : Bohr G))).preimage_mem_nhds (by simpa using hV₀)
  let V : Set (Bohr G) := V₀ ∩ (-V₀)
  have hV : V ∈ 𝓝 (0 : Bohr G) := Filter.inter_mem hV₀ hnegV₀
  let W : Set G := Bohr.toBohr ⁻¹' V
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [isBohrNbhdAt_iff, map_zero, Bohr.toBohr.surjective.image_preimage V]; exact hV
  · ext g; simp only [W, V, Set.mem_neg, Set.mem_preimage, Set.mem_inter_iff, map_neg, neg_neg]
    tauto
  · rintro z ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨b, hb, hbz⟩ :=
      (by rw [map_add]; exact hprod (Set.mk_mem_prod hw₁.1.1 hw₂.1.2) :
        Bohr.toBohr (w₁ + w₂) ∈ Bohr.toBohr '' B)
    change w₁ + w₂ ∈ B; rw [← Bohr.toBohr.injective hbz]; exact hb

end SymmetricRefinement

section Helpers

private lemma autocorrelation_isPositiveDefiniteSub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) {N : ℝ} (hN : 0 ≤ N) :
    TauCeti.IsPositiveDefiniteSub
      (fun g : G ↦ (((S.filter (fun x ↦ x - g ∈ S)).card : ℝ) / N : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro m c v
  let W : Finset G := (Finset.univ : Finset (Fin m)).biUnion fun i ↦ S.image fun x ↦ x - v i
  have hcard : ∀ i j : Fin m,
      (((S.filter (fun x ↦ x - (v i - v j) ∈ S)).card : ℝ) : ℂ) =
        ∑ z ∈ W, (if z + v i ∈ S then (1 : ℂ) else 0) *
          conj (if z + v j ∈ S then (1 : ℂ) else 0) := fun i j ↦ by
    have hbij :
        (S.filter (fun x ↦ x - (v i - v j) ∈ S)).card =
          (W.filter (fun z ↦ z + v i ∈ S ∧ z + v j ∈ S)).card := by
      refine Finset.card_bij (fun x _ ↦ x - v i) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨x, hx.1, rfl⟩⟩, ?_, ?_⟩
        · simpa [sub_add_cancel] using hx.1
        · have heq : x - v i + v j = x - (v i - v j) := by abel
          rw [heq]; exact hx.2
      · intro x₁ _ x₂ _ hx
        exact sub_left_injective hx
      · intro z hz
        rw [Finset.mem_filter] at hz
        refine ⟨z + v i, Finset.mem_filter.2 ⟨hz.2.1, ?_⟩, add_sub_cancel_right z (v i)⟩
        have heq : (z + v i) - (v i - v j) = z + v j := by abel
        rw [heq]; exact hz.2.2
    have hsum : ∑ z ∈ W, (if z + v i ∈ S then (1 : ℂ) else 0) *
          conj (if z + v j ∈ S then (1 : ℂ) else 0) =
        ((W.filter (fun z ↦ z + v i ∈ S ∧ z + v j ∈ S)).card : ℂ) := by
      have hterm : ∀ z ∈ W, (if z + v i ∈ S then (1 : ℂ) else 0) *
            conj (if z + v j ∈ S then (1 : ℂ) else 0) =
          if z + v i ∈ S ∧ z + v j ∈ S then (1 : ℂ) else 0 := fun z _ ↦ by
        by_cases h1 : z + v i ∈ S <;> by_cases h2 : z + v j ∈ S <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]; exact_mod_cast hbij
  have hquad :
      ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) *
          ((((S.filter (fun x ↦ x - (v i - v j) ∈ S)).card : ℝ) / N : ℝ) : ℂ) =
        ((N⁻¹ * ∑ z ∈ W,
          ‖∑ i : Fin m, c i * (if z + v i ∈ S then (1 : ℂ) else 0)‖ ^ 2 : ℝ) : ℂ) := by
    have hsplit :
        ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) *
            ((((S.filter (fun x ↦ x - (v i - v j) ∈ S)).card : ℝ) / N : ℝ) : ℂ) =
          (N⁻¹ : ℂ) * ∑ z ∈ W, (∑ i : Fin m, c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
            conj (∑ j : Fin m, c j * (if z + v j ∈ S then (1 : ℂ) else 0)) := by
      calc ∑ i : Fin m, ∑ j : Fin m, c i * conj (c j) *
              ((((S.filter (fun x ↦ x - (v i - v j) ∈ S)).card : ℝ) / N : ℝ) : ℂ)
          = ∑ i : Fin m, ∑ j : Fin m, (N⁻¹ : ℂ) * (c i * conj (c j) * ∑ z ∈ W,
              (if z + v i ∈ S then (1 : ℂ) else 0) *
                conj (if z + v j ∈ S then (1 : ℂ) else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [Complex.ofReal_div, hcard i j]; ring
        _ = (N⁻¹ : ℂ) * ∑ i : Fin m, ∑ j : Fin m, ∑ z ∈ W,
              (c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
                conj (c j * (if z + v j ∈ S then (1 : ℂ) else 0)) := by
            simp_rw [← Finset.mul_sum]
            refine congrArg ((N⁻¹ : ℂ) * ·)
              (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ ↦ by rw [map_mul]; ring
        _ = (N⁻¹ : ℂ) * ∑ z ∈ W, ∑ i : Fin m, ∑ j : Fin m,
              (c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
                conj (c j * (if z + v j ∈ S then (1 : ℂ) else 0)) := by
            congr 1
            trans ∑ i : Fin m, ∑ z ∈ W, ∑ j : Fin m,
                (c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
                  conj (c j * (if z + v j ∈ S then (1 : ℂ) else 0))
            · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
        _ = (N⁻¹ : ℂ) * ∑ z ∈ W, (∑ i : Fin m, c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
              conj (∑ j : Fin m, c j * (if z + v j ∈ S then (1 : ℂ) else 0)) := by
            congr 1
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    rw [hsplit]
    have hnorm : ∀ z ∈ W, (∑ i : Fin m, c i * (if z + v i ∈ S then (1 : ℂ) else 0)) *
          conj (∑ j : Fin m, c j * (if z + v j ∈ S then (1 : ℂ) else 0)) =
        ((‖∑ i : Fin m, c i * (if z + v i ∈ S then (1 : ℂ) else 0)‖ ^ 2 : ℝ) : ℂ) := fun z _ ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hnorm]; push_cast; rfl
  simp_rw [← Complex.ofReal_div]
  rw [hquad, Complex.nonneg_iff]
  exact ⟨mul_nonneg (inv_nonneg.2 hN) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    (Complex.ofReal_im _).symm⟩

private lemma card_sub_finset_div_tendsto_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {Φ : ℕ → Finset G} (hΦ : AddGroup.IsFolnerSeq Φ) {F : Finset G} (hF : F.Nonempty) :
    Tendsto (fun n ↦ (((((Φ n) ×ˢ F).image (fun p : G × G ↦ p.1 - p.2)).card : ℝ) /
      ((Φ n).card : ℝ))) atTop (𝓝 1) := by
  let D : ℕ → Finset G := fun n ↦ ((Φ n) ×ˢ F).image (fun p : G × G ↦ p.1 - p.2)
  obtain ⟨h₀, hh₀⟩ := hF
  have hlow : ∀ n, (1 : ℝ) ≤ ((D n).card : ℝ) / ((Φ n).card : ℝ) := fun n ↦ by
    have hsub : (-h₀) +ᵥ Φ n ⊆ D n := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_vadd_finset.1 hw
      exact Finset.mem_image.2
        ⟨(x, h₀), Finset.mem_product.2 ⟨hx, hh₀⟩, by simp [vadd_eq_add]; abel⟩
    have hle : (Φ n).card ≤ (D n).card := by
      simpa [Finset.card_vadd_finset] using Finset.card_le_card hsub
    exact (one_le_div (Nat.cast_pos.2 (hΦ.nonempty n).card_pos)).2 (by exact_mod_cast hle)
  have hup : ∀ n, ((D n).card : ℝ) / ((Φ n).card : ℝ) ≤
      1 + ∑ h ∈ F, ((((h₀ - h) +ᵥ Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ) := fun n ↦ by
    have hsplit : D n ⊆ ((-h₀) +ᵥ Φ n) ∪
        F.biUnion (fun h ↦ ((-h) +ᵥ Φ n) \ ((-h₀) +ᵥ Φ n)) := fun w hw ↦ by
      obtain ⟨⟨x, h⟩, hxh, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hxΦ, hhF⟩ := Finset.mem_product.1 hxh
      by_cases hw₀ : x - h ∈ (-h₀) +ᵥ Φ n
      · exact Finset.mem_union_left _ hw₀
      · refine Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨h, hhF, Finset.mem_sdiff.2 ⟨?_, hw₀⟩⟩)
        exact Finset.mem_vadd_finset.2 ⟨x, hxΦ, by simp [vadd_eq_add]; abel⟩
    have hcard_sdiff : ∀ h : G,
        (((-h) +ᵥ Φ n) \ ((-h₀) +ᵥ Φ n)).card ≤ (((h₀ - h) +ᵥ Φ n) ∆ Φ n).card := fun h ↦ by
      have heq : ((-h) +ᵥ Φ n) \ ((-h₀) +ᵥ Φ n) = (-h₀) +ᵥ (((h₀ - h) +ᵥ Φ n) \ Φ n) := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
          exact ⟨x + (h₀ - h), ⟨⟨x, hx, by abel⟩, fun hxΦ ↦ hnot ⟨x + (h₀ - h), hxΦ, by abel⟩⟩,
            by abel⟩
        · rintro ⟨y, ⟨⟨x, hx, rfl⟩, hyΦ⟩, rfl⟩
          exact ⟨⟨x, hx, by abel⟩, fun ⟨z, hz, hz_eq⟩ ↦ hyΦ ((add_left_cancel hz_eq).symm ▸ hz)⟩
      rw [heq, Finset.card_vadd_finset, Finset.symmDiff_def]
      exact Finset.card_le_card Finset.subset_union_left
    have hcard_le : (D n).card ≤ (Φ n).card + ∑ h ∈ F, (((h₀ - h) +ᵥ Φ n) ∆ Φ n).card :=
      (Finset.card_le_card hsplit).trans <| (Finset.card_union_le _ _).trans <| by
        rw [Finset.card_vadd_finset]
        exact Nat.add_le_add_left (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun h _ ↦ hcard_sdiff h)) _
    have hpos : (0 : ℝ) < ((Φ n).card : ℝ) := Nat.cast_pos.2 (hΦ.nonempty n).card_pos
    rw [div_le_iff₀ hpos, add_mul, one_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun h _ ↦ div_mul_cancel₀ _ hpos.ne']
    exact_mod_cast hcard_le
  have hsum_zero : Tendsto (fun n ↦ 1 + ∑ h ∈ F,
      ((((h₀ - h) +ᵥ Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n ↦ ∑ h ∈ F, ((((h₀ - h) +ᵥ Φ n) ∆ Φ n).card : ℝ) / ((Φ n).card : ℝ))
        atTop (𝓝 0) := by simpa using tendsto_finsetSum F fun h _ ↦ hΦ.tendsto (h₀ - h)
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero hlow hup

private lemma cauchy_schwarz_folner_autocorrelation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (An Φn F : Finset G) (hAn : An ⊆ Φn) (hF : F.Nonempty) (hΦn : Φn.Nonempty) :
    let D : Finset G := (Φn ×ˢ F).image (fun p : G × G ↦ p.1 - p.2)
    ((Φn.card : ℝ) / (D.card : ℝ)) * (((An.card : ℝ) / (Φn.card : ℝ)) ^ 2) ≤
      ((F.card : ℝ) ^ (-2 : ℤ)) * ∑ h₁ ∈ F, ∑ h₂ ∈ F,
        (((An.filter (fun x ↦ x - (h₁ - h₂) ∈ An)).card : ℝ) / (Φn.card : ℝ)) := by
  intro D
  let S : G → ℝ := fun w ↦ ∑ h ∈ F, (if w + h ∈ An then (1 : ℝ) else 0)
  have hsum1 : ∑ w ∈ D, S w = (F.card : ℝ) * (An.card : ℝ) := by
    dsimp [S]; rw [Finset.sum_comm]
    have hterm : ∀ h ∈ F, ∑ w ∈ D, (if w + h ∈ An then (1 : ℝ) else 0) = (An.card : ℝ) := by
      intro h hhF
      have hbij : (D.filter (fun w ↦ w + h ∈ An)).card = An.card := by
        refine Finset.card_bij (fun w _ ↦ w + h) (fun _ hw ↦ (Finset.mem_filter.1 hw).2)
          (fun _ _ _ _ hw ↦ add_right_cancel hw) fun a ha ↦ ⟨a - h, Finset.mem_filter.2
            ⟨Finset.mem_image.2 ⟨(a, h), Finset.mem_product.2 ⟨hAn ha, hhF⟩, rfl⟩,
              by simpa using ha⟩, sub_add_cancel a h⟩
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbij
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ w ∈ D, (S w) ^ 2 = ∑ h₁ ∈ F, ∑ h₂ ∈ F,
      ((An.filter (fun x ↦ x - (h₁ - h₂) ∈ An)).card : ℝ) := by
    have hsq : ∀ w ∈ D, (S w) ^ 2 = ∑ h₁ ∈ F, ∑ h₂ ∈ F,
        (if w + h₁ ∈ An ∧ w + h₂ ∈ An then (1 : ℝ) else 0) := fun w _ ↦ by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
      by_cases h1 : w + h₁ ∈ An <;> by_cases h2 : w + h₂ ∈ An <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    have hbij : (D.filter (fun w ↦ w + h₁ ∈ An ∧ w + h₂ ∈ An)).card =
        (An.filter (fun x ↦ x - (h₁ - h₂) ∈ An)).card := by
      refine Finset.card_bij (fun w _ ↦ w + h₁) ?_ (fun _ _ _ _ hw ↦ add_right_cancel hw) ?_
      · intro w hw; rw [Finset.mem_filter] at hw
        refine Finset.mem_filter.2 ⟨hw.2.1, ?_⟩
        rw [show (w + h₁) - (h₁ - h₂) = w + h₂ by abel]; exact hw.2.2
      · intro x hx; rw [Finset.mem_filter] at hx
        refine ⟨x - h₁, Finset.mem_filter.2 ⟨Finset.mem_image.2
          ⟨(x, h₁), Finset.mem_product.2 ⟨hAn hx.1, hh₁⟩, rfl⟩,
          by simpa using hx.1, ?_⟩, sub_add_cancel x h₁⟩
        rw [show (x - h₁) + h₂ = x - (h₁ - h₂) by abel]; exact hx.2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hbij
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ ↦ (1 : ℝ)) S
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hsum1, hsum2] at hcs
  have hDpos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.2 ((hΦn.product hF).image _).card_pos
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.card_pos
  have hΦpos : (0 : ℝ) < (Φn.card : ℝ) := Nat.cast_pos.2 hΦn.card_pos
  let X : ℝ := ∑ h₁ ∈ F, ∑ h₂ ∈ F, ((An.filter (fun x ↦ x - (h₁ - h₂) ∈ An)).card : ℝ)
  have hcs' : ((F.card : ℝ) * (An.card : ℝ)) ^ 2 ≤ (D.card : ℝ) * X := hcs
  have hsum_div :
      (∑ h₁ ∈ F, ∑ h₂ ∈ F, (((An.filter (fun x ↦ x - (h₁ - h₂) ∈ An)).card : ℝ) /
        (Φn.card : ℝ))) = X / (Φn.card : ℝ) := by
    dsimp [X]; simp_rw [← Finset.sum_div]
  rw [zpow_neg, show ((F.card : ℝ) ^ (2 : ℤ)) = (F.card : ℝ) ^ 2 from by norm_cast, hsum_div]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (D.card : ℝ) * (Φn.card : ℝ) *
    (F.card : ℝ) ^ 2)
  calc ((Φn.card : ℝ) / (D.card : ℝ)) * (((An.card : ℝ) / (Φn.card : ℝ)) ^ 2) *
        ((D.card : ℝ) * (Φn.card : ℝ) * (F.card : ℝ) ^ 2)
      = ((F.card : ℝ) * (An.card : ℝ)) ^ 2 := by
        field_simp [hDpos.ne', hΦpos.ne']
    _ ≤ (D.card : ℝ) * X := hcs'
    _ = (((F.card : ℝ) ^ 2)⁻¹ * (X / (Φn.card : ℝ))) *
        ((D.card : ℝ) * (Φn.card : ℝ) * (F.card : ℝ) ^ 2) := by
        field_simp [hFpos.ne', hΦpos.ne']

private noncomputable def folnerCharAvg {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Ψ : ℕ → Finset G) (m : ℕ) (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  ((Ψ m).card : ℂ)⁻¹ * ∑ g ∈ Ψ m, (χ (Multiplicative.ofAdd g) : ℂ)

private lemma continuous_folnerCharAvg {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Ψ : ℕ → Finset G) (m : ℕ) : Continuous (folnerCharAvg Ψ m) :=
  continuous_const.mul (continuous_finsetSum _ fun g _ ↦
    TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd g))

private lemma norm_folnerCharAvg_le_one {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {Ψ : ℕ → Finset G} (hΨ : AddGroup.IsFolnerSeq Ψ) (m : ℕ)
    (χ : PontryaginDual (Multiplicative G)) : ‖folnerCharAvg Ψ m χ‖ ≤ 1 := by
  have hsum_le : ‖∑ g ∈ Ψ m, (χ (Multiplicative.ofAdd g) : ℂ)‖ ≤ ((Ψ m).card : ℝ) :=
    (norm_sum_le _ _).trans_eq (by simp)
  have hpos : (0 : ℝ) < ((Ψ m).card : ℝ) := Nat.cast_pos.2 (hΨ.nonempty m).card_pos
  rw [folnerCharAvg, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

private lemma tendsto_folner_avg_character {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {Ψ : ℕ → Finset G} (hΨ : AddGroup.IsFolnerSeq Ψ) (χ : PontryaginDual (Multiplicative G)) :
    Tendsto (fun m ↦ folnerCharAvg Ψ m χ) atTop
      (𝓝 (Set.indicator {(1 : PontryaginDual (Multiplicative G))} (fun _ ↦ (1 : ℂ)) χ)) := by
  classical
  by_cases hχ : χ = 1
  · have hval :
        Set.indicator {(1 : PontryaginDual (Multiplicative G))} (fun _ ↦ (1 : ℂ)) χ = 1 :=
      Set.indicator_of_mem (by simp [hχ]) _
    rw [hval]
    subst hχ
    simp only [folnerCharAvg, PontryaginDual.one_apply, Circle.coe_one, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    exact tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ ↦
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).2 (hΨ.nonempty m).card_pos.ne')
  · rw [Set.indicator_of_notMem (by simp [hχ])]
    have hex : ∃ g₀ : G, χ (Multiplicative.ofAdd g₀) ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hχ (PontryaginDual.ext fun m ↦ by simpa using hall m.toAdd)
    obtain ⟨g₀, hg₀⟩ := hex
    let c : ℂ := (χ (Multiplicative.ofAdd g₀) : ℂ) - 1
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hg₀ (Circle.coe_injective h))
    have hnorm_le : ∀ m : ℕ, ‖folnerCharAvg Ψ m χ‖ ≤
        ‖c‖⁻¹ * ((((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) / ((Ψ m).card : ℝ)) := fun m ↦ by
      let f : G → ℂ := fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ)
      have hshift : (χ (Multiplicative.ofAdd g₀) : ℂ) * ∑ g ∈ Ψ m, f g =
          ∑ y ∈ g₀ +ᵥ Ψ m, f y := by
        rw [Finset.mul_sum, Finset.vadd_finset_def]
        simp_rw [vadd_eq_add]
        rw [Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
        exact Finset.sum_congr rfl fun g _ ↦ by simp only [f, ofAdd_add, map_mul, Circle.coe_mul]
      have hdiff : c * ∑ g ∈ Ψ m, f g =
          ∑ y ∈ (g₀ +ᵥ Ψ m) \ Ψ m, f y - ∑ y ∈ Ψ m \ (g₀ +ᵥ Ψ m), f y := by
        rw [sub_mul, one_mul, hshift]
        have h1 := Finset.sum_inter_add_sum_sdiff (g₀ +ᵥ Ψ m) (Ψ m) f
        have h2 := Finset.sum_inter_add_sum_sdiff (Ψ m) (g₀ +ᵥ Ψ m) f
        rw [Finset.inter_comm (Ψ m) (g₀ +ᵥ Ψ m)] at h2
        linear_combination -h1 + h2
      have hbound_sum : ‖c * ∑ g ∈ Ψ m, f g‖ ≤ (((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) := by
        rw [hdiff]
        have hb1 : ‖∑ y ∈ (g₀ +ᵥ Ψ m) \ Ψ m, f y‖ ≤ (((g₀ +ᵥ Ψ m) \ Ψ m).card : ℝ) :=
          (norm_sum_le _ _).trans_eq (by simp [f])
        have hb2 : ‖∑ y ∈ Ψ m \ (g₀ +ᵥ Ψ m), f y‖ ≤ ((Ψ m \ (g₀ +ᵥ Ψ m)).card : ℝ) :=
          (norm_sum_le _ _).trans_eq (by simp [f])
        calc ‖∑ y ∈ (g₀ +ᵥ Ψ m) \ Ψ m, f y - ∑ y ∈ Ψ m \ (g₀ +ᵥ Ψ m), f y‖
            ≤ ‖∑ y ∈ (g₀ +ᵥ Ψ m) \ Ψ m, f y‖ + ‖∑ y ∈ Ψ m \ (g₀ +ᵥ Ψ m), f y‖ :=
              norm_sub_le _ _
          _ ≤ (((g₀ +ᵥ Ψ m) \ Ψ m).card : ℝ) + ((Ψ m \ (g₀ +ᵥ Ψ m)).card : ℝ) :=
              add_le_add hb1 hb2
          _ = (((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) := by
              rw [Finset.symmDiff_def,
                Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add]
      have hmul : ‖c‖ * ‖folnerCharAvg Ψ m χ‖ ≤
          ((((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) / ((Ψ m).card : ℝ)) := by
        rw [folnerCharAvg, norm_mul, norm_inv, Complex.norm_natCast, ← mul_assoc, mul_comm ‖c‖,
          mul_assoc, ← norm_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hbound_sum (inv_nonneg.2 (Nat.cast_nonneg _))
      calc ‖folnerCharAvg Ψ m χ‖ = ‖c‖⁻¹ * (‖c‖ * ‖folnerCharAvg Ψ m χ‖) :=
            (inv_mul_cancel_left₀ hc_pos.ne' _).symm
        _ ≤ ‖c‖⁻¹ * ((((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) / ((Ψ m).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hc_pos.le)
    have hupper : Tendsto (fun m ↦ ‖c‖⁻¹ * ((((g₀ +ᵥ Ψ m) ∆ Ψ m).card : ℝ) / ((Ψ m).card : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hΨ.tendsto g₀)
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hupper)

private lemma coe_eval_ofAdd_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) (h₁ h₂ : G) :
    (χ (Multiplicative.ofAdd (h₁ - h₂)) : ℂ) =
      (χ (Multiplicative.ofAdd h₁) : ℂ) * star (χ (Multiplicative.ofAdd h₂) : ℂ) := by
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) (show χ (Multiplicative.ofAdd (h₁ - h₂)) =
    χ (Multiplicative.ofAdd h₁) * (χ (Multiplicative.ofAdd h₂))⁻¹ by
      rw [ofAdd_sub, map_div, div_eq_mul_inv])
  rw [hcoe, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]

private lemma coe_eval_mul_inv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ₁ χ₂ : PontryaginDual (Multiplicative G)) (g : G) :
    ((χ₁ * χ₂⁻¹) (Multiplicative.ofAdd g) : ℂ) =
      (χ₁ (Multiplicative.ofAdd g) : ℂ) * star (χ₂ (Multiplicative.ofAdd g) : ℂ) := by
  have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) (show (χ₁ * χ₂⁻¹) (Multiplicative.ofAdd g) =
    χ₁ (Multiplicative.ofAdd g) * (χ₂ (Multiplicative.ofAdd g))⁻¹ by
      rw [PontryaginDual.mul_apply, PontryaginDual.inv_apply])
  rw [hcoe, Circle.coe_mul, Circle.coe_inv_eq_conj, RCLike.star_def]

private lemma sq_le_measure_singleton_one {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {Φ : ℕ → Finset G} (hΦ : AddGroup.IsFolnerSeq Φ) {φ : G → ℝ} {α : ℝ}
    {μ : FiniteMeasure (PontryaginDual (Multiplicative G))}
    (hφ_sub : ∀ m, α ^ 2 ≤ ((Φ m).card : ℝ) ^ (-2 : ℤ) *
      ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂))
    (hμ : μ.pontryaginMeasureTransform = fun g ↦ (φ g : ℂ)) :
    α ^ 2 ≤ μ.toMeasure.real {1} := by
  -- Step 1: Express the Følner average of `φ(h₁ - h₂)` as `∫ ‖folnerCharAvg Φ m χ‖^2 dμ`
  have hT_int : ∀ m, α ^ 2 ≤ ∫ χ, ‖folnerCharAvg Φ m χ‖ ^ 2 ∂μ.toMeasure := fun m ↦ by
    have hint_prod : ∀ h₁ h₂ : G,
        Integrable (fun χ : PontryaginDual (Multiplicative G) ↦
          (χ (Multiplicative.ofAdd h₁) : ℂ) * star (χ (Multiplicative.ofAdd h₂) : ℂ))
          μ.toMeasure := fun h₁ h₂ ↦
      (integrable_const (1 : ℝ)).mono'
        ((TauCeti.PontryaginDual.continuous_coe_eval_const _).mul (continuous_star.comp
          (TauCeti.PontryaginDual.continuous_coe_eval_const _))).aestronglyMeasurable
        (.of_forall fun χ ↦ by simp)
    have heq_sub : ∀ h₁ h₂ : G,
        (φ (h₁ - h₂) : ℂ) =
          ∫ χ, (χ (Multiplicative.ofAdd h₁) : ℂ) *
            star (χ (Multiplicative.ofAdd h₂) : ℂ) ∂μ.toMeasure := fun h₁ h₂ ↦ by
      have h := congrFun hμ (h₁ - h₂)
      rw [FiniteMeasure.pontryaginMeasureTransform_apply] at h
      rw [← h]
      exact integral_congr_ae (.of_forall fun χ ↦ coe_eval_ofAdd_sub χ h₁ h₂)
    have hsum_c :
        ((((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂) : ℝ) : ℂ) =
          ((∫ χ, ‖folnerCharAvg Φ m χ‖ ^ 2 ∂μ.toMeasure : ℝ) : ℂ) := by
      have hL : ((((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂) : ℝ) : ℂ) =
          ∫ χ, folnerCharAvg Φ m χ * star (folnerCharAvg Φ m χ) ∂μ.toMeasure := by
        calc ((((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂) : ℝ) : ℂ)
            = ((Φ m).card : ℂ)⁻¹ * ((Φ m).card : ℂ)⁻¹ * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m,
                ∫ χ, (χ (Multiplicative.ofAdd h₁) : ℂ) *
                  star (χ (Multiplicative.ofAdd h₂) : ℂ) ∂μ.toMeasure := by
              simp_rw [← heq_sub]; push_cast; rw [zpow_neg, zpow_two, mul_inv, mul_assoc]
          _ = ((Φ m).card : ℂ)⁻¹ * ((Φ m).card : ℂ)⁻¹ *
                ∫ χ, ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m,
                  (χ (Multiplicative.ofAdd h₁) : ℂ) *
                    star (χ (Multiplicative.ofAdd h₂) : ℂ) ∂μ.toMeasure := by
              congr 1
              rw [integral_finsetSum _ fun h₁ _ ↦
                integrable_finsetSum _ fun h₂ _ ↦ hint_prod h₁ h₂]
              refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
              rw [integral_finsetSum _ fun h₂ _ ↦ hint_prod h₁ h₂]
          _ = ∫ χ, ((Φ m).card : ℂ)⁻¹ * ((Φ m).card : ℂ)⁻¹ *
                ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m,
                  (χ (Multiplicative.ofAdd h₁) : ℂ) *
                    star (χ (Multiplicative.ofAdd h₂) : ℂ) ∂μ.toMeasure := by
              rw [← integral_const_mul]
          _ = ∫ χ, folnerCharAvg Φ m χ * star (folnerCharAvg Φ m χ) ∂μ.toMeasure := by
              refine integral_congr_ae (.of_forall fun χ ↦ ?_)
              dsimp only [folnerCharAvg]
              trans ((Φ m).card : ℂ)⁻¹ * ((Φ m).card : ℂ)⁻¹ *
                  ((∑ h₁ ∈ Φ m, (χ (Multiplicative.ofAdd h₁) : ℂ)) *
                    (∑ h₂ ∈ Φ m, star (χ (Multiplicative.ofAdd h₂) : ℂ)))
              · congr 1
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun h₁ _ ↦ (Finset.mul_sum ..).symm
              · rw [RCLike.star_def, map_mul, map_inv₀, Complex.conj_natCast, map_sum]; ring
      rw [hL, show (fun χ ↦ folnerCharAvg Φ m χ * star (folnerCharAvg Φ m χ)) =
        fun χ ↦ ((‖folnerCharAvg Φ m χ‖ ^ 2 : ℝ) : ℂ) from funext fun χ ↦ by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      exact integral_complex_ofReal
    exact (Complex.ofReal_injective hsum_c) ▸ hφ_sub m
  -- Step 2: Pass to the limit via dominated convergence as `folnerCharAvg Φ m → 1_{1}`
  have htend : Tendsto (fun m ↦ ∫ χ, ‖folnerCharAvg Φ m χ‖ ^ 2 ∂μ.toMeasure) atTop
      (𝓝 (∫ χ, Set.indicator {1} (fun _ ↦ (1 : ℝ)) χ ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((continuous_folnerCharAvg Φ m).norm.pow 2).aestronglyMeasurable)
      (integrable_const (1 : ℝ)) (fun m ↦ .of_forall fun χ ↦ ?_) (.of_forall fun χ ↦ ?_)
    · simpa [Real.norm_of_nonneg (sq_nonneg _)] using
        pow_le_one₀ (n := 2) (norm_nonneg _) (norm_folnerCharAvg_le_one hΦ m χ)
    · have ht := (tendsto_folner_avg_character hΦ χ).norm.pow 2
      have hind : (‖Set.indicator {(1 : PontryaginDual (Multiplicative G))} (fun _ ↦ (1 : ℂ))
          χ‖ ^ 2 : ℝ) = Set.indicator {1} (fun _ ↦ (1 : ℝ)) χ := by
        by_cases hχ : χ = 1 <;> simp [hχ]
      exact hind ▸ ht
  have hind : ∫ χ, Set.indicator {1} (fun _ ↦ (1 : ℝ)) χ ∂μ.toMeasure = μ.toMeasure.real {1} := by
    rw [integral_indicator (measurableSet_singleton 1), setIntegral_const, smul_eq_mul, mul_one]
  rw [hind] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hT_int)

private lemma countable_atoms_finiteMeasure {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : FiniteMeasure X) :
    ({x : X | μ.toMeasure {x} ≠ 0}).Countable := by
  have heq : {x : X | μ.toMeasure {x} ≠ 0} =
      ⋃ n : ℕ, {x : X | 1 / ((n : ℝ) + 1) ≤ μ.toMeasure.real {x}} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ hx ↦ ?_⟩
    · obtain ⟨n, hn⟩ :=
        exists_nat_one_div_lt (ENNReal.toReal_pos hx (measure_ne_top μ.toMeasure {x}))
      exact ⟨n, hn.le⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [MeasureTheory.measureReal_def, hx, ENNReal.toReal_zero] at hn; linarith
  rw [heq]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have hInf : {x : X | 1 / ((n : ℝ) + 1) ≤ μ.toMeasure.real {x}}.Infinite := hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (((n : ℝ) + 1) * μ.toMeasure.real Set.univ)
  obtain ⟨F, hFsub, hFcard⟩ := hInf.exists_subset_card_eq N
  have hsum : ∑ x ∈ F, μ.toMeasure.real {x} = μ.toMeasure.real (F : Set X) := by
    have hmeas : ∑ x ∈ F, μ.toMeasure {x} = μ.toMeasure (F : Set X) := by
      have := MeasureTheory.measure_biUnion_finset (μ := μ.toMeasure) (s := F)
        (f := fun x ↦ ({x} : Set X)) (fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy)
        fun x _ ↦ measurableSet_singleton x
      have hU : (⋃ b ∈ F, ({b} : Set X)) = (F : Set X) := by ext x; simp
      exact (hU ▸ this).symm
    simp_rw [MeasureTheory.measureReal_def, ← hmeas,
      ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ.toMeasure {x}]
  have hle1 : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ x ∈ F, μ.toMeasure.real {x} :=
    (show (F.card : ℝ) * (1 / ((n : ℝ) + 1)) = ∑ _x ∈ F, (1 / ((n : ℝ) + 1) : ℝ) by
      rw [Finset.sum_const, nsmul_eq_mul]).trans_le (Finset.sum_le_sum fun x hx ↦ hFsub hx)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hN_le : (N : ℝ) ≤ ((n : ℝ) + 1) * μ.toMeasure.real Set.univ := by
    rw [← hFcard]
    calc (F.card : ℝ) = ((F.card : ℝ) * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) := by
          field_simp [hpos.ne']
      _ ≤ μ.toMeasure.real Set.univ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right
          (hle1.trans (hsum ▸ measureReal_mono (Set.subset_univ _))) hpos.le
      _ = ((n : ℝ) + 1) * μ.toMeasure.real Set.univ := mul_comm _ _
  linarith

private lemma isBohrNbhdAt_zero_of_finset_pontryaginDual {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] (F : Finset (PontryaginDual (Multiplicative G))) {ε : ℝ} (hε : 0 < ε) :
    IsBohrNbhdAt (0 : G) {g : G | ∀ χ ∈ F, ‖(χ (Multiplicative.ofAdd g) : ℂ) - 1‖ < ε} := by
  let toAddChar : PontryaginDual (Multiplicative G) → (G →+ UnitAddCircle) := fun χ ↦
    { toFun := fun g ↦
        TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul (χ (Multiplicative.ofAdd g)))
      map_zero' := by simp only [ofAdd_zero, map_one]; rw [ofMul_one, map_zero]
      map_add' := fun x y ↦ by
        rw [ofAdd_add, map_mul]
        exact map_add TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm _ _ }
  let evalC : PontryaginDual (Multiplicative G) → Bohr G → ℂ := fun χ x ↦
    ((Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
      (toAddChar χ (Bohr.ofBohr x))) : Circle) : ℂ)
  have hevalC_cont : ∀ χ, Continuous (evalC χ) := fun χ ↦
    continuous_subtypeVal.comp (continuous_toMul.comp
      (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.continuous.comp
        (Bohr.continuous_character (toAddChar χ))))
  have hevalC_toBohr : ∀ χ (g : G), evalC χ (Bohr.toBohr g) = (χ (Multiplicative.ofAdd g) : ℂ) :=
    fun χ g ↦ by
      simp only [evalC, Bohr.ofBohr_toBohr, toAddChar, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.apply_symm_apply]; rfl
  let U : Set (Bohr G) := ⋂ χ ∈ F, {x : Bohr G | ‖evalC χ x - 1‖ < ε}
  rw [isBohrNbhdAt_iff_exists_isOpen]
  refine ⟨U, isOpen_biInter_finset fun χ _ ↦ isOpen_Iio.preimage
    ((hevalC_cont χ).sub continuous_const).norm, ?_, ?_⟩
  · simp only [U, map_zero, Set.mem_iInter, Set.mem_ofPred_eq]
    intro χ _
    rw [← Bohr.toBohr.map_zero, hevalC_toBohr, ofAdd_zero, map_one, Circle.coe_one, sub_self,
      norm_zero]; exact hε
  · intro g hg
    simp only [U, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq] at hg
    exact fun χ hχF ↦ by simpa [hevalC_toBohr χ g] using hg χ hχF

private lemma tendsto_folner_avg_normSq_transform_zero {G : Type*} [AddCommGroup G]
    [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (μc : FiniteMeasure (PontryaginDual (Multiplicative G))) (hμc : ∀ χ, μc.toMeasure {χ} = 0)
    {Ψ : ℕ → Finset G} (hΨ : AddGroup.IsFolnerSeq Ψ) :
    Tendsto (fun m ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2)
      atTop (𝓝 0) := by
  classical
  have _ : Countable (Multiplicative G) := inferInstanceAs (Countable G)
  have _ : SecondCountableTopology (Multiplicative G) := inferInstance
  have _ : PolishSpace (PontryaginDual (Multiplicative G)) :=
    TauCeti.instPolishSpacePontryaginDual
  let ν : Measure (PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G)) :=
    μc.toMeasure.prod μc.toMeasure
  -- Step 1: Expand `‖μc.pontryaginMeasureTransform g‖^2` and average via Fubini on `μc ⊗ μc`
  have hnorm_sq : ∀ g : G, ((‖μc.pontryaginMeasureTransform g‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
        ((p.1 * p.2⁻¹) (Multiplicative.ofAdd g) : ℂ) ∂ν := fun g ↦ by
    have hconj_int : star (μc.pontryaginMeasureTransform g) =
        ∫ χ : PontryaginDual (Multiplicative G),
          star (χ (Multiplicative.ofAdd g) : ℂ) ∂μc.toMeasure := by
      rw [FiniteMeasure.pontryaginMeasureTransform_apply, Complex.star_def, integral_conj]
    calc ((‖μc.pontryaginMeasureTransform g‖ ^ 2 : ℝ) : ℂ)
        = μc.pontryaginMeasureTransform g * star (μc.pontryaginMeasureTransform g) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = (∫ χ₁ : PontryaginDual (Multiplicative G),
              (χ₁ (Multiplicative.ofAdd g) : ℂ) ∂μc.toMeasure) *
            (∫ χ₂ : PontryaginDual (Multiplicative G),
              star (χ₂ (Multiplicative.ofAdd g) : ℂ) ∂μc.toMeasure) := by
          rw [hconj_int, FiniteMeasure.pontryaginMeasureTransform_apply]
      _ = ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
            (p.1 (Multiplicative.ofAdd g) : ℂ) * star (p.2 (Multiplicative.ofAdd g) : ℂ) ∂ν := by
          rw [← MeasureTheory.integral_prod_mul]
      _ = ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
            ((p.1 * p.2⁻¹) (Multiplicative.ofAdd g) : ℂ) ∂ν :=
          integral_congr_ae (.of_forall fun p ↦ (coe_eval_mul_inv p.1 p.2 g).symm)
  have havg_eq : ∀ m : ℕ,
      (((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2 : ℂ) =
        ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
          folnerCharAvg Ψ m (p.1 * p.2⁻¹) ∂ν := fun m ↦ by
    have hint_p : ∀ g : G, Integrable (fun p : PontryaginDual (Multiplicative G) ×
          PontryaginDual (Multiplicative G) ↦
        ((p.1 * p.2⁻¹) (Multiplicative.ofAdd g) : ℂ)) ν := fun g ↦
      (integrable_const (1 : ℝ)).mono'
        ((TauCeti.PontryaginDual.continuous_coe_eval_const (Multiplicative.ofAdd g)).comp
          (continuous_fst.mul continuous_snd.inv)).aestronglyMeasurable
        (.of_forall fun p ↦ by simp)
    calc (((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2 : ℂ)
        = ((Ψ m).card : ℂ)⁻¹ * ∑ g ∈ Ψ m,
            ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
              ((p.1 * p.2⁻¹) (Multiplicative.ofAdd g) : ℂ) ∂ν := by
          push_cast; simp_rw [← hnorm_sq]; push_cast; rfl
      _ = ((Ψ m).card : ℂ)⁻¹ *
            ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
              ∑ g ∈ Ψ m, ((p.1 * p.2⁻¹) (Multiplicative.ofAdd g) : ℂ) ∂ν := by
          rw [integral_finsetSum _ fun g _ ↦ hint_p g]
      _ = ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
            folnerCharAvg Ψ m (p.1 * p.2⁻¹) ∂ν := by rw [← integral_const_mul]; rfl
  -- Step 2: Vanish the diagonal integral using atomlessness of `μc`
  have hdiag_int :
      ∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
        (if p.1 = p.2 then (1 : ℂ) else 0) ∂ν = 0 := by
    have hint_diag :
        Integrable (fun p : PontryaginDual (Multiplicative G) ×
            PontryaginDual (Multiplicative G) ↦ (if p.1 = p.2 then (1 : ℂ) else 0)) ν := by
      rw [show (fun p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G) ↦
          (if p.1 = p.2 then (1 : ℂ) else 0)) =
        Set.indicator (Set.diagonal (PontryaginDual (Multiplicative G))) (fun _ ↦ (1 : ℂ)) from
          funext fun p ↦ by simp [Set.indicator, Set.mem_diagonal_iff]]
      exact (integrable_const (1 : ℂ)).indicator
        (isClosed_diagonal (X := PontryaginDual (Multiplicative G))).measurableSet
    rw [MeasureTheory.integral_prod _ hint_diag]
    have hzero_inner : ∀ χ₁ : PontryaginDual (Multiplicative G),
        (∫ χ₂ : PontryaginDual (Multiplicative G),
          (if χ₁ = χ₂ then (1 : ℂ) else 0) ∂μc.toMeasure) = 0 := fun χ₁ ↦ by
      rw [show (fun χ₂ : PontryaginDual (Multiplicative G) ↦
            (if χ₁ = χ₂ then (1 : ℂ) else 0)) = Set.indicator {χ₁} (fun _ ↦ (1 : ℂ)) from
          funext fun χ₂ ↦ by simp [Set.indicator, eq_comm],
        integral_indicator (measurableSet_singleton χ₁), setIntegral_const,
        MeasureTheory.measureReal_def, hμc χ₁, ENNReal.toReal_zero, zero_smul]
    simp [hzero_inner]
  -- Step 3: Apply dominated convergence and take real parts
  have htend_c :
      Tendsto (fun m ↦ ∫ p : PontryaginDual (Multiplicative G) ×
          PontryaginDual (Multiplicative G), folnerCharAvg Ψ m (p.1 * p.2⁻¹) ∂ν)
        atTop (𝓝 0) := by
    rw [← hdiag_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ ((continuous_folnerCharAvg Ψ m).comp
        (continuous_fst.mul continuous_snd.inv)).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun m ↦ .of_forall fun p ↦ norm_folnerCharAvg_le_one hΨ m (p.1 * p.2⁻¹))
      (.of_forall fun p ↦ ?_)
    have hpt :
        Set.indicator {(1 : PontryaginDual (Multiplicative G))} (fun _ ↦ (1 : ℂ))
          (p.1 * p.2⁻¹) = if p.1 = p.2 then (1 : ℂ) else 0 := by
      by_cases h : p.1 = p.2 <;> simp [h, mul_inv_eq_one]
    exact hpt ▸ tendsto_folner_avg_character hΨ (p.1 * p.2⁻¹)
  have heq_re :
      (fun m ↦ ((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2) =
      fun m ↦ (∫ p : PontryaginDual (Multiplicative G) × PontryaginDual (Multiplicative G),
        folnerCharAvg Ψ m (p.1 * p.2⁻¹) ∂ν).re := by
    funext m
    have hm := havg_eq m
    push_cast at hm
    rw [← Complex.ofReal_re
      (((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2)]
    congr 1; push_cast; exact hm
  rw [heq_re]
  exact Complex.continuous_re.continuousAt.tendsto.comp htend_c

private lemma folnerUpperBanachDensity_zero_of_atomless_transform {G : Type*} [AddCommGroup G]
    [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    (μc : FiniteMeasure (PontryaginDual (Multiplicative G))) (hμc : ∀ χ, μc.toMeasure {χ} = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    AddGroup.folnerUpperBanachDensity G {g : G | δ ≤ ‖μc.pontryaginMeasureTransform g‖} = 0 := by
  classical
  let Z : Set G := {g : G | δ ≤ ‖μc.pontryaginMeasureTransform g‖}
  have hseq_zero : ∀ {Ψ : ℕ → Finset G}, AddGroup.IsFolnerSeq Ψ →
      Tendsto (fun m ↦ ((Z ∩ (Ψ m : Set G)).ncard : ℝ) / ((Ψ m).card : ℝ)) atTop (𝓝 0) := by
    intro Ψ hΨ
    have hmarkov : ∀ m : ℕ, ((Z ∩ (Ψ m : Set G)).ncard : ℝ) / ((Ψ m).card : ℝ) ≤
        (δ ^ 2)⁻¹ * (((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2) := by
      intro m
      have hfilt : (Z ∩ (Ψ m : Set G)).ncard = ((Ψ m).filter (· ∈ Z)).card := by
        rw [← Set.ncard_coe_finset, Finset.coe_filter]; congr 1; ext x; simp [Set.inter_comm]
      have hcard_le : ((Z ∩ (Ψ m : Set G)).ncard : ℝ) * δ ^ 2 ≤
          ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2 := by
        rw [hfilt]
        calc (((Ψ m).filter (· ∈ Z)).card : ℝ) * δ ^ 2
            = ∑ _g ∈ (Ψ m).filter (· ∈ Z), δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ g ∈ (Ψ m).filter (· ∈ Z), ‖μc.pontryaginMeasureTransform g‖ ^ 2 :=
              Finset.sum_le_sum fun g hg ↦ pow_le_pow_left₀ hδ.le (Finset.mem_filter.1 hg).2 2
          _ ≤ ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                sq_nonneg _
      have hpos : (0 : ℝ) < ((Ψ m).card : ℝ) := Nat.cast_pos.2 (hΨ.nonempty m).card_pos
      have hδ2 : (0 : ℝ) < δ ^ 2 := sq_pos_of_pos hδ
      calc ((Z ∩ (Ψ m : Set G)).ncard : ℝ) / ((Ψ m).card : ℝ)
          = (δ ^ 2)⁻¹ * (((Ψ m).card : ℝ)⁻¹ * (((Z ∩ (Ψ m : Set G)).ncard : ℝ) * δ ^ 2)) := by
            field_simp [hpos.ne', hδ2.ne']
        _ ≤ (δ ^ 2)⁻¹ * (((Ψ m).card : ℝ)⁻¹ * ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.2 hpos.le))
              (inv_nonneg.2 hδ2.le)
    have htend_mul : Tendsto (fun m ↦ (δ ^ 2)⁻¹ * (((Ψ m).card : ℝ)⁻¹ *
        ∑ g ∈ Ψ m, ‖μc.pontryaginMeasureTransform g‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ((δ ^ 2)⁻¹ : ℝ))).mul
        (tendsto_folner_avg_normSq_transform_zero μc hμc hΨ)
    exact squeeze_zero (fun _ ↦ by positivity) hmarkov htend_mul
  refine le_antisymm ?_ (AddGroup.folnerUpperBanachDensity_nonneg Z)
  rw [AddGroup.folnerUpperBanachDensity_def]
  refine Real.sSup_nonpos fun r ⟨Ψ, hΨ, hr⟩ ↦ ?_
  rw [hr, AddGroup.seqUpperDensity_def, (hseq_zero hΨ).limsup_eq]

private lemma exists_bohrNbhdAt_sdiff_pos_of_measure_singleton_one {G : Type*} [AddCommGroup G]
    [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {φ : G → ℝ} {α : ℝ} (hα : 0 < α)
    (μ : FiniteMeasure (PontryaginDual (Multiplicative G)))
    (hμ : μ.pontryaginMeasureTransform = fun g ↦ (φ g : ℂ))
    (hμ_one : α ^ 2 ≤ μ.toMeasure.real {1}) :
    ∃ B Z : Set G, IsBohrNbhdAt 0 B ∧ AddGroup.folnerUpperBanachDensity G Z = 0 ∧
      ∀ g ∈ B \ Z, 0 < φ g := by
  classical
  -- Step 1: Enumerate the countable atom set `Λ` of `μ` and pick a finite exhaustion `F`
  let Λ : Set (PontryaginDual (Multiplicative G)) := {χ | μ.toMeasure {χ} ≠ 0}
  have hΛ_count : Λ.Countable := countable_atoms_finiteMeasure μ
  have h1_mem_Λ : (1 : PontryaginDual (Multiplicative G)) ∈ Λ := by
    intro h0
    have h1 : μ.toMeasure.real {1} = 0 := by simp [h0]
    nlinarith [sq_pos_of_pos hα]
  have hΛ_meas : MeasurableSet Λ := hΛ_count.measurableSet
  obtain ⟨e, he⟩ := hΛ_count.exists_eq_range ⟨1, h1_mem_Λ⟩
  let Fk : ℕ → Finset (PontryaginDual (Multiplicative G)) := fun k ↦
    insert 1 ((Finset.range k).image e)
  have hFk_sub : ∀ k, (Fk k : Set (PontryaginDual (Multiplicative G))) ⊆ Λ := fun k χ hχ ↦ by
    rcases Finset.mem_insert.1 hχ with rfl | hmem
    · exact h1_mem_Λ
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hmem; exact he ▸ ⟨i, rfl⟩
  have hFk_mono : Monotone (fun k ↦ (Fk k : Set (PontryaginDual (Multiplicative G)))) := by
    intro a b hab χ hχ
    rcases Finset.mem_insert.1 hχ with rfl | hmem
    · exact Finset.mem_coe.2 (Finset.mem_insert_self 1 _)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hmem
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hab), rfl⟩))
  have hFk_iUnion : (⋃ k : ℕ, (Fk k : Set (PontryaginDual (Multiplicative G)))) = Λ := by
    refine Set.eq_of_subset_of_subset (Set.iUnion_subset hFk_sub) fun χ hχ ↦ ?_
    obtain ⟨k, rfl⟩ := he ▸ hχ
    exact Set.mem_iUnion.2 ⟨k + 1, Finset.mem_coe.2 (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), rfl⟩))⟩
  have hFk_tendsto : Tendsto (fun k ↦ μ.toMeasure.real
      (Λ \ (Fk k : Set (PontryaginDual (Multiplicative G))))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ μ.toMeasure (Fk k : Set (PontryaginDual (Multiplicative G))))
        atTop (𝓝 (μ.toMeasure Λ)) :=
      hFk_iUnion ▸ MeasureTheory.tendsto_measure_iUnion_atTop hFk_mono
    have ht2 : Tendsto (fun k ↦ μ.toMeasure.real (Fk k : Set (PontryaginDual (Multiplicative G))))
        atTop (𝓝 (μ.toMeasure.real Λ)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ.toMeasure Λ)).comp ht1
    simp_rw [fun k ↦ measureReal_sdiff (hFk_sub k) (Finset.finite_toSet _).measurableSet
      (measure_ne_top μ.toMeasure Λ)]
    simpa [sub_self] using (tendsto_const_nhds (x := μ.toMeasure.real Λ)).sub ht2
  obtain ⟨k, hk_tail⟩ :=
    (hFk_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α ^ 2 / 4))).exists
  let F := Fk k
  have hF1 : (1 : PontryaginDual (Multiplicative G)) ∈ F := Finset.mem_insert_self 1 _
  have hFsub : (F : Set (PontryaginDual (Multiplicative G))) ⊆ Λ := hFk_sub k
  -- Step 2: Define the Bohr neighborhood `B` from `F` and exceptional set `Z` from `μc`
  let B : Set G := {g : G | ∀ χ ∈ F, ‖(χ (Multiplicative.ofAdd g) : ℂ) - 1‖ < 1 / 4}
  let μc : FiniteMeasure (PontryaginDual (Multiplicative G)) :=
    ⟨μ.toMeasure.restrict Λᶜ, inferInstance⟩
  let Z : Set G := {g : G | α ^ 2 / 4 ≤ ‖μc.pontryaginMeasureTransform g‖}
  refine ⟨B, Z, isBohrNbhdAt_zero_of_finset_pontryaginDual F (by norm_num), ?_, ?_⟩
  · refine folnerUpperBanachDensity_zero_of_atomless_transform μc (fun χ ↦ ?_) (by positivity)
    change μ.toMeasure.restrict Λᶜ {χ} = 0
    rw [Measure.restrict_apply (measurableSet_singleton χ)]
    by_cases hχΛ : χ ∈ Λ
    · rw [Set.singleton_inter_eq_empty.2 (Set.notMem_compl_iff.2 hχΛ), measure_empty]
    · have h0 : μ.toMeasure {χ} = 0 := by by_contra hne; exact hχΛ hne
      exact le_antisymm ((measure_mono Set.inter_subset_left).trans h0.le) bot_le
  · -- Step 3: Lower-bound `φ g` on `B \ Z` by splitting `μ` across `F`, `Λ \ F`, and `Λᶜ`
    intro g ⟨hgB, hgZ⟩
    have hgZ' : ‖μc.pontryaginMeasureTransform g‖ < α ^ 2 / 4 := by simpa [Z] using hgZ
    have hsplit_all :
        (φ g : ℂ) = ∫ χ in Λ, (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure +
          μc.pontryaginMeasureTransform g := by
      have h1 := (congrFun hμ g).symm
      rw [FiniteMeasure.pontryaginMeasureTransform_apply, ← integral_add_compl hΛ_meas
        (TauCeti.PontryaginDual.integrable_coe_eval (Multiplicative.ofAdd g))] at h1
      rw [FiniteMeasure.pontryaginMeasureTransform_apply]; exact h1
    have hsplit_Λ : ∫ χ in Λ, (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure =
        ∫ χ in (F : Set (PontryaginDual (Multiplicative G))),
            (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure +
          ∫ χ in Λ \ (F : Set (PontryaginDual (Multiplicative G))),
            (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure := by
      have hint_g := TauCeti.PontryaginDual.integrable_coe_eval (μ := μ.toMeasure)
        (Multiplicative.ofAdd g)
      rw [← setIntegral_union disjoint_sdiff_self_right
        (hΛ_meas.diff (Finset.finite_toSet F).measurableSet) hint_g.integrableOn
        hint_g.integrableOn, Set.union_sdiff_cancel hFsub]
    have hF_re : (3 / 4 : ℝ) * α ^ 2 ≤
        (∫ χ in (F : Set (PontryaginDual (Multiplicative G))),
          (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure).re := by
      have hint_F : IntegrableOn
          (fun χ : PontryaginDual (Multiplicative G) ↦ (χ (Multiplicative.ofAdd g) : ℂ))
          (F : Set (PontryaginDual (Multiplicative G))) μ.toMeasure :=
        (TauCeti.PontryaginDual.integrable_coe_eval (Multiplicative.ofAdd g)).integrableOn
      have hre_int : (∫ χ in (F : Set (PontryaginDual (Multiplicative G))),
          (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure).re =
          ∫ χ in (F : Set (PontryaginDual (Multiplicative G))),
            ((χ (Multiplicative.ofAdd g) : ℂ)).re ∂μ.toMeasure := (integral_re hint_F).symm
      rw [hre_int]
      have hre_ge : ∀ χ ∈ (F : Set (PontryaginDual (Multiplicative G))),
          (3 / 4 : ℝ) ≤ ((χ (Multiplicative.ofAdd g) : ℂ)).re := fun χ hχF ↦ by
        have hre_abs : |((χ (Multiplicative.ofAdd g) : ℂ)).re - 1| ≤
            ‖(χ (Multiplicative.ofAdd g) : ℂ) - 1‖ := by
          simpa [Complex.sub_re, Complex.one_re] using
            Complex.abs_re_le_norm ((χ (Multiplicative.ofAdd g) : ℂ) - 1)
        linarith [abs_le.1 (hre_abs.trans (hgB χ hχF).le)]
      have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ.toMeasure _))
        hint_F.re (Finset.finite_toSet F).measurableSet hre_ge
      dsimp only [RCLike.re_to_complex] at hmono
      rw [setIntegral_const, smul_eq_mul] at hmono
      have hF_mass := hμ_one.trans (measureReal_mono (Set.singleton_subset_iff.2 hF1))
      linarith [mul_le_mul_of_nonneg_left hF_mass (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have htail_norm : ‖∫ χ in Λ \ (F : Set (PontryaginDual (Multiplicative G))),
          (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure‖ < α ^ 2 / 4 := by
      have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := μ.toMeasure)
        (s := Λ \ (F : Set (PontryaginDual (Multiplicative G))))
        (f := fun χ : PontryaginDual (Multiplicative G) ↦ (χ (Multiplicative.ofAdd g) : ℂ))
        (C := 1) (measure_lt_top μ.toMeasure _) fun χ _ ↦ (Circle.norm_coe _).le
      rw [one_mul] at hnorm_le; exact hnorm_le.trans_lt hk_tail
    have htail_re : -(α ^ 2 / 4) < (∫ χ in Λ \ (F : Set (PontryaginDual (Multiplicative G))),
        (χ (Multiplicative.ofAdd g) : ℂ) ∂μ.toMeasure).re := by
      linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt htail_norm)).1]
    have hμc_re : -(α ^ 2 / 4) < (μc.pontryaginMeasureTransform g).re := by
      linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hgZ')).1]
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    rw [show φ g = (φ g : ℂ).re from rfl, hsplit_all, Complex.add_re, hsplit_Λ, Complex.add_re]
    linarith

end Helpers

section MainTheorems

/-- **Bogoliouboff–Følner Difference-Set Theorem (Part 1)**: if a subset `A` of a countable
abelian group `G` has strictly positive sequential upper Banach density, then `A - A` contains
`B \ Z` for some Bohr neighborhood `B` of `0` and some subset `Z` of sequential upper Banach
density `0`. -/
theorem bogoliubov_folner_part1 {G : Type*} [AddCommGroup G] [Countable G] {A : Set G}
    (hA : 0 < AddGroup.folnerUpperBanachDensity G A) :
    ∃ B Z : Set G,
      IsBohrNbhdAt 0 B ∧ AddGroup.folnerUpperBanachDensity G Z = 0 ∧ B \ Z ⊆ A - A := by
  classical
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  have _ : Countable (Multiplicative G) := inferInstanceAs (Countable G)
  borelize (PontryaginDual (Multiplicative G))
  -- Step 1: Extract a Følner sequence realizing `α = folnerUpperBanachDensity G A`
  set α : ℝ := AddGroup.folnerUpperBanachDensity G A
  obtain ⟨Φ, hΦ, hΦ_lim⟩ :=
    exists_isFolnerSeq_tendsto_density_eq_folnerUpperBanachDensity (G := G) A
  let An : ℕ → Finset G := fun n ↦ (Φ n).filter (· ∈ A)
  have hAn_sub : ∀ n, An n ⊆ Φ n := fun n ↦ Finset.filter_subset _ _
  have hAn_card : ∀ n, ((A ∩ (Φ n : Set G)).ncard : ℝ) = ((An n).card : ℝ) := fun n ↦ by
    rw [show A ∩ (Φ n : Set G) = ((An n : Finset G) : Set G) from by
      ext x; simp [An, Set.mem_inter_iff, and_comm], Set.ncard_coe_finset]
  -- Step 2: Form normalized autocorrelations `φn` and extract a pointwise limit `φ`
  let φn : ℕ → G → ℝ := fun n g ↦
    (((An n).filter (fun x ↦ x - g ∈ An n)).card : ℝ) / ((Φ n).card : ℝ)
  have hφn_01 : ∀ n g, φn n g ∈ Set.Icc (0 : ℝ) 1 := fun n g ↦
    ⟨by positivity, (div_le_one (Nat.cast_pos.2 (hΦ.nonempty n).card_pos)).2
      (by exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (hAn_sub n)))⟩
  obtain ⟨ψ, -, r, hr_mono, hr_lim⟩ := isCompact_univ.isSeqCompact
    (fun n ↦ Set.mem_univ (fun g ↦ ⟨φn n g, hφn_01 n g⟩ : G → Set.Icc (0 : ℝ) 1))
  let φ : G → ℝ := fun g ↦ (ψ g).val
  have hφ_lim : ∀ g : G, Tendsto (fun k ↦ φn (r k) g) atTop (𝓝 (φ g)) := fun g ↦
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.1 hr_lim) g)
  have hφ_pos_mem : ∀ g : G, 0 < φ g → g ∈ A - A := fun g hg ↦ by
    obtain ⟨k, hk⟩ := ((hφ_lim g).eventually (lt_mem_nhds hg)).exists
    have hnum_pos : 0 < ((An (r k)).filter (fun x ↦ x - g ∈ An (r k))).card := by
      by_contra h0; have hcard0 : ((An (r k)).filter (fun x ↦ x - g ∈ An (r k))).card = 0 := by
        omega
      simp [φn, hcard0] at hk
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hnum_pos
    rw [Finset.mem_filter] at hx
    exact Set.mem_sub.2 ⟨x, (Finset.mem_filter.1 hx.1).2, x - g, (Finset.mem_filter.1 hx.2).2,
      sub_sub_cancel x g⟩
  -- Step 3: Represent `φ` via Bochner's theorem and lower-bound its Følner averages
  have hφ_pd : TauCeti.IsPositiveDefiniteSub (fun g ↦ (φ g : ℂ)) := by
    refine TauCeti.IsPositiveDefiniteSub.of_tendsto (F := fun k g ↦ (φn (r k) g : ℂ))
      (l := (atTop : Filter ℕ)) (Eventually.of_forall fun k ↦ ?_) fun g ↦
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hφ_lim g)
    simpa only [φn, Complex.ofReal_div] using
      autocorrelation_isPositiveDefiniteSub (An (r k)) (Nat.cast_nonneg ((Φ (r k)).card))
  obtain ⟨μ, -, hμ⟩ :=
    (TauCeti.isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq
      (fun g ↦ (φ g : ℂ))).1 hφ_pd
  have hφ_sub : ∀ m : ℕ,
      α ^ 2 ≤ ((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂) := fun m ↦ by
    have hbound : ∀ k : ℕ, (((Φ (r k)).card : ℝ) /
          ((((Φ (r k)) ×ˢ Φ m).image (fun p : G × G ↦ p.1 - p.2)).card : ℝ)) *
          ((((An (r k)).card : ℝ) / ((Φ (r k)).card : ℝ)) ^ 2) ≤
          ((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φn (r k) (h₁ - h₂) :=
      fun k ↦ cauchy_schwarz_folner_autocorrelation (An (r k)) (Φ (r k)) (Φ m)
        (hAn_sub (r k)) (hΦ.nonempty m) (hΦ.nonempty (r k))
    have hD_inv : Tendsto (fun k ↦ ((Φ (r k)).card : ℝ) /
        ((((Φ (r k)) ×ˢ Φ m).image (fun p : G × G ↦ p.1 - p.2)).card : ℝ)) atTop (𝓝 1) := by
      simpa [inv_div] using ((card_sub_finset_div_tendsto_one hΦ
        (hΦ.nonempty m)).comp hr_mono.tendsto_atTop).inv₀ one_ne_zero
    have hA_lim : Tendsto (fun k ↦ ((An (r k)).card : ℝ) / ((Φ (r k)).card : ℝ)) atTop (𝓝 α) :=
      (hΦ_lim.comp hr_mono.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_def]; rw [hAn_card]
    have hL_lim : Tendsto (fun k ↦ (((Φ (r k)).card : ℝ) /
          ((((Φ (r k)) ×ˢ Φ m).image (fun p : G × G ↦ p.1 - p.2)).card : ℝ)) *
          ((((An (r k)).card : ℝ) / ((Φ (r k)).card : ℝ)) ^ 2)) atTop (𝓝 (α ^ 2)) := by
      simpa using hD_inv.mul (hA_lim.pow 2)
    have hR_lim : Tendsto (fun k ↦ ((Φ m).card : ℝ) ^ (-2 : ℤ) *
          ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φn (r k) (h₁ - h₂)) atTop
        (𝓝 (((Φ m).card : ℝ) ^ (-2 : ℤ) * ∑ h₁ ∈ Φ m, ∑ h₂ ∈ Φ m, φ (h₁ - h₂))) :=
      tendsto_const_nhds.mul
        (tendsto_finsetSum (Φ m) fun h₁ _ ↦ tendsto_finsetSum (Φ m) fun h₂ _ ↦ hφ_lim _)
    exact le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall hbound)
  -- Step 4: Conclude from `α^2 ≤ μ {1}`
  obtain ⟨B, Z, hB, hZ, hBZ⟩ := exists_bohrNbhdAt_sdiff_pos_of_measure_singleton_one hA μ hμ
    (sq_le_measure_singleton_one hΦ hφ_sub hμ)
  exact ⟨B, Z, hB, hZ, fun g hg ↦ hφ_pos_mem g (hBZ g hg)⟩

/-- **Bogoliouboff–Følner Difference-Set Theorem (Part 2)**: if a subset `A` of a countable
abelian group `G` has strictly positive sequential upper Banach density, then `(A - A) - (A - A)`
is a Bohr neighborhood of `0`. -/
theorem bogoliubov_folner_part2 {G : Type*} [AddCommGroup G] [Countable G] {A : Set G}
    (hA : 0 < AddGroup.folnerUpperBanachDensity G A) :
    IsBohrNbhdAt 0 ((A - A) - (A - A)) := by
  obtain ⟨B, Z, hB, hZ, hBZ⟩ := bogoliubov_folner_part1 hA
  obtain ⟨W, hW, -, hWW⟩ := exists_symmetric_isBohrNbhdAt_zero_add_subset hB
  refine hW.mono fun w hwW ↦ ?_
  have hW_pos := IsBohrNbhd.folnerUpperBanachDensity_pos ⟨0, hW⟩
  have hnot_cov : ¬ W ⊆ Z ∪ ((-w) +ᵥ Z) := by
    intro hcov
    have hle := (AddGroup.folnerUpperBanachDensity_mono hcov).trans
      (folnerUpperBanachDensity_union_le Z ((-w) +ᵥ Z))
    rw [AddGroup.folnerUpperBanachDensity_vadd_set, hZ, add_zero] at hle; linarith
  rw [Set.not_subset] at hnot_cov
  obtain ⟨y, hyW, hy_not⟩ := hnot_cov
  rw [Set.mem_union, not_or] at hy_not
  exact Set.mem_sub.2 ⟨w + y, hBZ ⟨hWW ⟨w, hwW, y, hyW, rfl⟩, fun hm ↦
    hy_not.2 (Set.mem_vadd_set.2 ⟨w + y, hm, by simp [vadd_eq_add]⟩)⟩,
    y, hBZ ⟨hWW ⟨0, hW.mem, y, hyW, zero_add y⟩, hy_not.1⟩, add_sub_cancel_right w y⟩

end MainTheorems

section Examples

/-- Applying Part 1 of the Bogoliouboff–Følner theorem to the even integers
`E = {n : ℤ | Even n}` produces a Bohr neighborhood `B` of `0` and a density-`0` set `Z` such that
`B \ Z ⊆ E - E`. -/
theorem exists_bohrNbhdAt_zero_sdiff_sub_even_int :
    ∃ B Z : Set ℤ, IsBohrNbhdAt 0 B ∧ AddGroup.folnerUpperBanachDensity ℤ Z = 0 ∧
      B \ Z ⊆ ({n : ℤ | Even n} : Set ℤ) - {n : ℤ | Even n} :=
  bogoliubov_folner_part1 folnerUpperBanachDensity_even_int_pos

/-- For `E = {n : ℤ | Even n}`, `(E - E) - (E - E)` is a Bohr neighborhood of `0` in `ℤ`. -/
theorem isBohrNbhdAt_zero_sub_sub_even_int :
    IsBohrNbhdAt (0 : ℤ) ((({n : ℤ | Even n} : Set ℤ) - {n : ℤ | Even n}) -
      (({n : ℤ | Even n} : Set ℤ) - {n : ℤ | Even n})) :=
  bogoliubov_folner_part2 folnerUpperBanachDensity_even_int_pos

/-- The set `{n : ℤ | Even n}` is a Bohr neighborhood of `0` in `ℤ`, deduced from
`bogoliubov_folner_part2`. -/
theorem isBohrNbhdAt_zero_even_int : IsBohrNbhdAt (0 : ℤ) {n : ℤ | Even n} :=
  (bogoliubov_folner_part2 folnerUpperBanachDensity_even_int_pos).mono <| by
    rintro _ ⟨_, ⟨_, ha, _, hb, rfl⟩, _, ⟨_, hc, _, hd, rfl⟩, rfl⟩
    exact (ha.sub hb).sub (hc.sub hd)

/-- Symmetric sum-set refinement of the Bohr neighborhood `{n : ℤ | Even n}` at `0` in `ℤ`. -/
theorem exists_symmetric_isBohrNbhdAt_zero_add_subset_even_int :
    ∃ W : Set ℤ, IsBohrNbhdAt 0 W ∧ (-W = W) ∧ W + W ⊆ {n : ℤ | Even n} :=
  exists_symmetric_isBohrNbhdAt_zero_add_subset isBohrNbhdAt_zero_even_int

/-- The singleton `{0} : Set ℤ` fails the density positivity hypothesis
`0 < AddGroup.folnerUpperBanachDensity ℤ {0}`. -/
theorem not_folnerUpperBanachDensity_pos_singleton_zero_int :
    ¬ 0 < AddGroup.folnerUpperBanachDensity ℤ ({0} : Set ℤ) := by
  rw [folnerUpperBanachDensity_singleton_zero_int]; norm_num

/-- For `A = {0} : Set ℤ` (which has density `0`), `(A - A) - (A - A)` is not a Bohr neighborhood
of `0`. -/
theorem not_isBohrNbhdAt_zero_sub_sub_singleton_zero_int :
    ¬ IsBohrNbhdAt (0 : ℤ) ((({0} : Set ℤ) - {0}) - (({0} : Set ℤ) - {0})) := by
  intro h; rw [show (({0} : Set ℤ) - {0}) - (({0} : Set ℤ) - {0}) = {0} from by ext x; simp] at h
  have hpos := IsBohrNbhd.folnerUpperBanachDensity_pos ⟨0, h⟩
  rw [folnerUpperBanachDensity_singleton_zero_int] at hpos; exact lt_irrefl 0 hpos

/-- For `A = {0} : Set ℤ`, the conclusion of `bogoliubov_folner_part1` fails. -/
theorem not_exists_bohrNbhdAt_zero_sdiff_sub_singleton_zero_int :
    ¬ ∃ B Z : Set ℤ, IsBohrNbhdAt 0 B ∧ AddGroup.folnerUpperBanachDensity ℤ Z = 0 ∧
      B \ Z ⊆ ({0} : Set ℤ) - {0} := by
  rintro ⟨B, Z, hB, hZ, hBZ⟩
  have hsub : B ⊆ Z ∪ ({0} : Set ℤ) := fun b hb ↦ by
    by_cases hbZ : b ∈ Z
    · exact Or.inl hbZ
    · obtain ⟨x, hx, y, hy, hxy⟩ := hBZ ⟨hb, hbZ⟩
      rw [Set.mem_singleton_iff] at hx hy; exact Or.inr (by simp [← hxy, hx, hy])
  have hle := (AddGroup.folnerUpperBanachDensity_mono hsub).trans
    (folnerUpperBanachDensity_union_le Z {0})
  rw [hZ, folnerUpperBanachDensity_singleton_zero_int, add_zero] at hle
  have hpos := IsBohrNbhd.folnerUpperBanachDensity_pos ⟨0, hB⟩; linarith

end Examples

end PaperLib.AddCommGroup
