/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Chessboard
public import PaperLib.AlgebraicTopology.SimplicialComplex.ChessboardHomology
public import PaperLib.AlgebraicTopology.SpectralSequence.MayerVietoris

import Mathlib.Algebra.Homology.ShortComplex.Exact
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Second Homology Vanishing for Chessboard Complexes and Star-Cover Nerves

This module establishes the vanishing of the second singular homology $H_2(\lvert \Delta_{m, k}
\rvert; R)$ of chessboard complexes for all $m \ge 4$, $k \ge 4$ with $m + k \ge 11$ over any
unital ring $R$, together with the underlying Čech row-zero vanishing criterion and nerve homology
identifications.

1. **Čech row-zero vanishing from low-dimensional intersection connectivity**: for any open cover
   `U : ι → Opens X` indexed by a linearly ordered type `ι` with minimum element `i₀`, if every
   `(n + 2)`-fold intersection `U_s` is path-connected and every `(n + 3)`-fold intersection
   containing `i₀` is nonempty, an explicit cone contracting homotopy on `cechRowComplex U R 0`
   proves `IsZero ((cechRowComplex U R 0).homology (n + 1))` without requiring path-connectedness
    of higher intersections (`AlgebraicTopology.isZero_cechRowComplex_zero_homology_succ`).
2. **Complete-skeleton homology vanishing and the star-cover nerve**: any abstract simplicial
   complex `K` on a nonempty vertex type whose `d`-skeleton coincides with `(⊤).skeleton d` has
   vanishing `q`-th singular homology for every `1 ≤ q < d`
   (`AbstractSimplicialComplex.isZero_singularHomology_of_skeleton_eq_top`). For the argmax
   closed-star open cover `chessboardStarOpenCover m k hm j₀` of the star-cover subcomplex
   `chessboardStarCoverSubcomplex m k hm j₀` (`2 ≤ m`, `2 ≤ k`), the open-cover nerve equals
   `(⊤ : AbstractSimplicialComplex (Fin m)).skeleton (m - 2)`, giving vanishing of `H_q(|N(U)|; R)`
   for all `1 ≤ q` with `q + 2 < m` (in particular `q = 1, 2` for `m ≥ 5`), and the Čech bottom row
   satisfies `E²_{1, 0} = 0` (`4 ≤ m, 3 ≤ k, 8 ≤ m + k`) and `E²_{2, 0} = 0`
   (`5 ≤ m, 3 ≤ k, 9 ≤ m + k`).
3. **Vanishing of $H_2(\lvert \Delta_{m, k} \rvert; R)$**: combining skeletal homology invariance
   with `AlgebraicTopology.cech_H2_eq_zero_of_rowZero_H2_zero`, contractibility of star
   neighborhoods, vanishing of $H_1(\lvert \Delta_{m - 2,\, k - 1} \rvert; R)$, and transpose
   symmetry proves `H_2(|chessboardComplex m k|; R) = 0` for all `4 ≤ m`, `4 ≤ k`, and
   `11 ≤ m + k` over every ring `R`
   (`AbstractSimplicialComplex.isZero_singularHomology_two_chessboardComplex`), with
   corresponding second Betti number vanishing over every division ring.

## Main declarations

- `AlgebraicTopology.isZero_cechRowComplex_zero_homology_succ`: general cone-contraction vanishing
  of `E²_{n + 1, 0} = H_{n + 1}(cechRowComplex U R 0)` from `(n + 2)`-fold path-connectedness and
  `(n + 3)`-fold nonemptiness.
- `AbstractSimplicialComplex.isCone_top`,
  `AbstractSimplicialComplex.contractibleSpace_realization_top`,
  `AbstractSimplicialComplex.isZero_singularHomology_of_skeleton_eq_top`: contractibility of the
  full simplex `⊤` and low-degree homology vanishing for complexes with complete `d`-skeleton.
- `AbstractSimplicialComplex.chessboardStarOpenCover`,
  `AbstractSimplicialComplex.openCoverNerve_chessboardStarOpenCover_eq_skeleton_top`,
  `AbstractSimplicialComplex.isZero_singularHomology_openCoverNerve_chessboardStarOpenCover`,
  `AbstractSimplicialComplex.isZero_cechRowComplex_zero_homology_one_chessboardStarOpenCover`,
  `AbstractSimplicialComplex.isZero_cechRowComplex_zero_homology_two_chessboardStarOpenCover`:
  open-cover nerve identification and Čech bottom-row vanishing for the chessboard star cover.
- `AbstractSimplicialComplex.isZero_singularHomology_two_chessboardComplex`,
  `AbstractSimplicialComplex.bettiNumber_two_chessboardComplexLex_eq_zero`,
  `AbstractSimplicialComplex.bettiNumber_two_realization_chessboardComplex_eq_zero`:
  vanishing of $H_2(\lvert \Delta_{m, k} \rvert; R)$ and $\beta_2(\lvert \Delta_{m, k} \rvert;
  \mathbb{F})$ for $m \ge 4$, $k \ge 4$, and $m + k \ge 11$.

## References

* Nicholas Wawrykow, *Homology Generators and Relations for the Ordered Configuration Space of a
  Star Graph*, arXiv:2401.13821 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology ComplexShape TauCeti
open scoped Finset

universe u v

/-! ### 1. Čech row-zero vanishing via cone contracting homotopies -/

namespace AlgebraicTopology

section CechRowZeroVanishing

variable {X : TopCat.{v}} {ι : Type v} [LinearOrder ι] (U : ι → Opens X) (R : Type v) [Ring R]

private lemma singularHomology_map_eq_homologyMap {Y Z : TopCat.{v}} (f : Y ⟶ Z) (q : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map f ≫
        eqToHom (singularHomology_obj_eq R Z q) =
      eqToHom (singularHomology_obj_eq R Y q) ≫
        HomologicalComplex.homologyMap
          (((singularChainComplexFunctor (ModuleCat.{v} R)).obj (ModuleCat.of R R)).map f) q := by
  change HomologicalComplex.homologyMap _ q ≫ eqToHom rfl =
    eqToHom rfl ≫ HomologicalComplex.homologyMap _ q
  simp

private def rowSummandι (p q : ℕ) (s : {s : Finset ι // #s = p + 1}) :
    ((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat X).obj (s.val.inf U)) ⟶
      (cechRowComplex U R q).X p :=
  eqToHom (singularHomology_obj_eq R ((Opens.toTopCat X).obj (s.val.inf U)) q) ≫
    HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R) s) q ≫
    eqToHom (HomologicalComplex₂.rowHomologyComplex_X
      (cechDoubleComplex U (ModuleCat.of R R)) q p).symm

private def isColimitRowCofan (p q : ℕ) :
    IsColimit (Cofan.mk ((cechRowComplex U R q).X p) (rowSummandι U R p q)) :=
  IsColimit.ofIsoColimit
    (isColimitCofanMkObjOfIsColimit
      (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) q)
      (fun s : {s : Finset ι // #s = p + 1} ↦
        (cechSingularChains U (ModuleCat.of R R)).obj (op s.val)) _
      (isColimitCechDoubleComplexCofan U (ModuleCat.of R R) p))
    (Cocone.ext (eqToIso (HomologicalComplex₂.rowHomologyComplex_X
      (cechDoubleComplex U (ModuleCat.of R R)) q p).symm) fun j ↦ by
      change HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R) j.as) q ≫
          eqToHom (HomologicalComplex₂.rowHomologyComplex_X
            (cechDoubleComplex U (ModuleCat.of R R)) q p).symm =
        eqToHom rfl ≫ _
      simp)

private lemma rowSummandι_comp_d (p q : ℕ) (s : {s : Finset ι // #s = p + 1 + 1}) :
    rowSummandι U R (p + 1) q s ≫ (cechRowComplex U R q).d (p + 1) p =
      ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
        (((singularHomologyFunctor (ModuleCat.{v} R) q).obj (ModuleCat.of R R)).map
            ((Opens.toTopCat X).map
              (homOfLE (Finset.inf_mono (f := U) (s.val.erase_subset i.val)))) ≫
          rowSummandι U R p q
            ⟨s.val.erase i,
              by rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩) := by
  simp only [rowSummandι, HomologicalComplex₂.rowHomologyComplex_d,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← HomologicalComplex.homologyMap_comp_assoc, ι_cechDoubleComplex_d]
  have hmap :
      HomologicalComplex.homologyMap
          (∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (cechSingularChains U (ModuleCat.of R R)).map (homOfLE (s.val.erase_subset i.val)).op ≫
              cechDoubleComplexι U (ModuleCat.of R R)
                ⟨s.val.erase i, by
                  rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩) q =
        ∑ i : s.val, ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
          (HomologicalComplex.homologyMap
              ((cechSingularChains U (ModuleCat.of R R)).map
                (homOfLE (s.val.erase_subset i.val)).op) q ≫
            HomologicalComplex.homologyMap (cechDoubleComplexι U (ModuleCat.of R R)
              ⟨s.val.erase i, by
                rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩)
              q) := by
    change (HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (down ℕ) q).map _ = _
    rw [Functor.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Functor.map_zsmul, Functor.map_comp]; rfl
  rw [hmap, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc, ← Category.assoc (eqToHom _),
    ← singularHomology_map_eq_homologyMap R
      ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U) (s.val.erase_subset i.val)))) q,
    Category.assoc]

private lemma section_comp_rowSummandι_congr (p : ℕ) {t₁ t₂ : {t : Finset ι // #t = p + 1}}
    (ht : t₁ = t₂) (x₁ : (Opens.toTopCat X).obj (t₁.val.inf U))
    (x₂ : (Opens.toTopCat X).obj (t₂.val.inf U))
    [PathConnectedSpace ((Opens.toTopCat X).obj (t₂.val.inf U))] :
    singularHomology₀Section (ModuleCat.of R R) x₁ ≫ rowSummandι U R p 0 t₁ =
      singularHomology₀Section (ModuleCat.of R R) x₂ ≫ rowSummandι U R p 0 t₂ := by
  subst ht
  rw [singularHomology₀Section_eq_of_pathConnectedSpace (ModuleCat.of R R) x₁ x₂]

private lemma isZero_homology_of_homotopy {C : ChainComplex (ModuleCat.{v} R) ℕ} (n : ℕ)
    (h₁ : C.X (n + 1) ⟶ C.X (n + 2)) (h₀ : C.X n ⟶ C.X (n + 1))
    (hh : h₁ ≫ C.d (n + 2) (n + 1) + C.d (n + 1) n ≫ h₀ = 𝟙 (C.X (n + 1))) :
    IsZero (C.homology (n + 1)) := by
  have hprev : (down ℕ).prev (n + 1) = n + 2 := (down ℕ).prev_eq' rfl
  have hnext : (down ℕ).next (n + 1) = n := (down ℕ).next_eq' rfl
  let S := C.sc' (n + 2) (n + 1) n
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_epi_toCycles]
    have hsec : (S.iCycles ≫ h₁) ≫ S.toCycles = 𝟙 S.cycles := by
      rw [← cancel_mono S.iCycles, Category.assoc, Category.assoc, ShortComplex.toCycles_i,
        Category.id_comp]
      change S.iCycles ≫ h₁ ≫ C.d (n + 2) (n + 1) = S.iCycles
      have hg : S.iCycles ≫ C.d (n + 1) n = 0 := S.iCycles_g
      calc
        S.iCycles ≫ h₁ ≫ C.d (n + 2) (n + 1) =
            S.iCycles ≫ (h₁ ≫ C.d (n + 2) (n + 1) + C.d (n + 1) n ≫ h₀) := by
          rw [Preadditive.comp_add, reassoc_of% hg, zero_comp, add_zero]
        _ = S.iCycles := by rw [hh]; exact Category.comp_id S.iCycles
    have : IsSplitEpi S.toCycles := ⟨⟨{ section_ := S.iCycles ≫ h₁, id := hsec }⟩⟩
    infer_instance
  have hzero : IsZero S.homology := (ShortComplex.exact_iff_isZero_homology S).mp hS
  exact hzero.of_iso (ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n hprev hnext))

/-- **Cone-contraction vanishing for `E²_{n + 1, 0}` of the Čech–singular double complex.**
Let `U : ι → Opens X` be an open family indexed by a linearly ordered type `ι` with minimum element
`i₀`. If every `(n + 2)`-fold intersection `⋂ i ∈ s, U i` is path-connected and every `(n + 3)`-fold
intersection containing `i₀` is nonempty, then `(cechRowComplex U R 0).homology (n + 1)`
vanishes. -/
theorem isZero_cechRowComplex_zero_homology_succ {n : ℕ} (i₀ : ι) (hi₀ : ∀ j : ι, i₀ ≤ j)
    (hconn : ∀ s : Finset ι, #s = n + 2 → PathConnectedSpace ↥((s.inf U : Opens X) : Set X))
    (hne : ∀ s : Finset ι, #s = n + 3 → i₀ ∈ s → ((s.inf U : Opens X) : Set X).Nonempty) :
    IsZero ((cechRowComplex U R 0).homology (n + 1)) := by
  let pt₂ : ∀ s : Finset ι, #s = n + 2 → (Opens.toTopCat X).obj (s.inf U) := fun s hs ↦
    @Classical.arbitrary ((Opens.toTopCat X).obj (s.inf U)) (hconn s hs).nonempty
  let pt₃ : ∀ s : Finset ι, #s = n + 3 → i₀ ∈ s → (Opens.toTopCat X).obj (s.inf U) :=
    fun s hs hi ↦ ⟨(hne s hs hi).some, (hne s hs hi).some_mem⟩
  let h₀_comp : ∀ t : {t : Finset ι // #t = n + 1},
      ((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (t.val.inf U)) ⟶
        (cechRowComplex U R 0).X (n + 1) := fun t ↦
    if ht : i₀ ∈ t.val then 0
    else
      have hcard : #(insert i₀ t.val) = n + 2 := by rw [Finset.card_insert_of_notMem ht, t.property]
      ((Opens.toTopCat X).obj (t.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
        singularHomology₀Section (ModuleCat.of R R) (pt₂ (insert i₀ t.val) hcard) ≫
        rowSummandι U R (n + 1) 0 ⟨insert i₀ t.val, hcard⟩
  let h₁_comp : ∀ s : {s : Finset ι // #s = n + 2},
      ((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).obj
          ((Opens.toTopCat X).obj (s.val.inf U)) ⟶
        (cechRowComplex U R 0).X (n + 2) := fun s ↦
    if hs : i₀ ∈ s.val then 0
    else
      have hcard : #(insert i₀ s.val) = n + 3 := by rw [Finset.card_insert_of_notMem hs, s.property]
      ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
        singularHomology₀Section (ModuleCat.of R R)
          (pt₃ (insert i₀ s.val) hcard (Finset.mem_insert_self i₀ s.val)) ≫
        rowSummandι U R (n + 2) 0 ⟨insert i₀ s.val, hcard⟩
  let h₀ : (cechRowComplex U R 0).X n ⟶ (cechRowComplex U R 0).X (n + 1) :=
    Cofan.IsColimit.desc (isColimitRowCofan U R n 0) h₀_comp
  let h₁ : (cechRowComplex U R 0).X (n + 1) ⟶ (cechRowComplex U R 0).X (n + 2) :=
    Cofan.IsColimit.desc (isColimitRowCofan U R (n + 1) 0) h₁_comp
  have hh₀ : ∀ t, rowSummandι U R n 0 t ≫ h₀ = h₀_comp t := fun t ↦ by
    have h := Cofan.IsColimit.fac (isColimitRowCofan U R n 0) h₀_comp t
    rwa [cofan_mk_inj] at h
  have hh₁ : ∀ s, rowSummandι U R (n + 1) 0 s ≫ h₁ = h₁_comp s := fun s ↦ by
    have h := Cofan.IsColimit.fac (isColimitRowCofan U R (n + 1) 0) h₁_comp s
    rwa [cofan_mk_inj] at h
  refine isZero_homology_of_homotopy R n h₁ h₀ ?_
  refine Cofan.IsColimit.hom_ext (isColimitRowCofan U R (n + 1) 0) _ _ fun s ↦ ?_
  rw [cofan_mk_inj]
  change rowSummandι U R (n + 1) 0 s ≫ _ = rowSummandι U R (n + 1) 0 s ≫ 𝟙 _
  rw [Category.comp_id, Preadditive.comp_add, ← Category.assoc, hh₁ s,
    ← Category.assoc, rowSummandι_comp_d, Preadditive.sum_comp]
  have : PathConnectedSpace ((Opens.toTopCat X).obj (s.val.inf U)) := hconn s.val s.property
  have hlt_i0 : ∀ t : Finset ι, #{j ∈ t | j < i₀} = 0 := fun t ↦ by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ ↦ not_lt.mpr (hi₀ j)
  by_cases hs : i₀ ∈ s.val
  · have h1_zero : h₁_comp s = 0 := dite_eq_left hs
    rw [h1_zero, zero_comp, zero_add]
    let i0s : s.val := ⟨i₀, hs⟩
    rw [Finset.sum_eq_single i0s]
    · rw [hlt_i0 s.val, pow_zero, one_zsmul, Category.assoc, hh₀]
      have hnot : i₀ ∉ s.val.erase i₀ := Finset.notMem_erase i₀ s.val
      change ((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map _ ≫
          h₀_comp ⟨s.val.erase i₀, _⟩ = _
      dsimp only [h₀_comp]
      rw [dite_eq_right hnot, ← Category.assoc, singularHomologyMap_singularHomology₀ε]
      have heq : (⟨insert i₀ (s.val.erase i₀), by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hs, s.property,
            Nat.add_sub_cancel]⟩ : {t : Finset ι // #t = n + 2}) = s :=
        Subtype.ext (Finset.insert_erase hs)
      rw [section_comp_rowSummandι_congr U R (n + 1) heq _ (pt₂ s.val s.property), ← Category.assoc,
        singularHomology₀ε_singularHomology₀Section, Category.id_comp]
    · intro i _ hi
      have hmem : i₀ ∈ s.val.erase i.val :=
        Finset.mem_erase.mpr ⟨fun heq ↦ hi (Subtype.ext heq.symm), hs⟩
      rw [Preadditive.zsmul_comp, Category.assoc, hh₀]
      change _ • (_ ≫ h₀_comp ⟨s.val.erase i.val, _⟩) = 0
      dsimp only [h₀_comp]
      rw [dite_eq_left hmem, comp_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i0s) h
  · have hcard' : #(insert i₀ s.val) = n + 3 := by rw [Finset.card_insert_of_notMem hs, s.property]
    let s' : {t : Finset ι // #t = n + 3} := ⟨insert i₀ s.val, hcard'⟩
    have h1_eq : h₁_comp s =
        ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
          singularHomology₀Section (ModuleCat.of R R)
            (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
          rowSummandι U R (n + 2) 0 s' := dite_eq_right hs
    rw [h1_eq, Category.assoc, Category.assoc, rowSummandι_comp_d, Preadditive.comp_sum,
      Preadditive.comp_sum]
    let i0' : s'.val := ⟨i₀, Finset.mem_insert_self i₀ s.val⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0')]
    have hlead :
        ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            singularHomology₀Section (ModuleCat.of R R)
              (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
            (((-1 : ℤ) ^ #{j ∈ s'.val | j < i0'.val}) •
              (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                  ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                    (s'.val.erase_subset i0'.val)))) ≫
                rowSummandι U R (n + 1) 0 ⟨s'.val.erase i0'.val, by
                  rw [Finset.card_erase_of_mem i0'.property, s'.property]; omega⟩)) =
          rowSummandι U R (n + 1) 0 s := by
      rw [hlt_i0 s'.val, pow_zero, one_zsmul, ← Category.assoc (singularHomology₀Section _ _),
        singularHomology₀Section_naturality]
      have heq : (⟨s'.val.erase i0'.val, by
          rw [Finset.card_erase_of_mem i0'.property, s'.property]; omega⟩ :
            {t : Finset ι // #t = n + 2}) = s :=
        Subtype.ext (Finset.erase_insert hs)
      rw [section_comp_rowSummandι_congr U R (n + 1) heq _ (pt₂ s.val s.property), ← Category.assoc,
        singularHomology₀ε_singularHomology₀Section, Category.id_comp]
    rw [hlead, add_assoc (rowSummandι U R (n + 1) 0 s)]
    suffices hcancel :
        (∑ x ∈ Finset.univ.erase i0',
          ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            singularHomology₀Section (ModuleCat.of R R)
              (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
            (((-1 : ℤ) ^ #{j ∈ s'.val | j < x.val}) •
              (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                  ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                    (s'.val.erase_subset x.val)))) ≫
                rowSummandι U R (n + 1) 0 ⟨s'.val.erase x.val, by
                  rw [Finset.card_erase_of_mem x.property, s'.property]; omega⟩))) +
        (∑ i : s.val,
          (((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                  (s.val.erase_subset i.val)))) ≫
              rowSummandι U R n 0 ⟨s.val.erase i.val, by
                rw [Finset.card_erase_of_mem i.property, s.property,
                  Nat.add_sub_cancel]⟩)) ≫ h₀) = 0 by
      rw [hcancel, add_zero]
    let e : s.val → s'.val := fun i ↦ ⟨i.val, Finset.mem_insert_of_mem i.property⟩
    have hsum_eq :
        ∑ x ∈ Finset.univ.erase i0',
          ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            singularHomology₀Section (ModuleCat.of R R)
              (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
            (((-1 : ℤ) ^ #{j ∈ s'.val | j < x.val}) •
              (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                  ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                    (s'.val.erase_subset x.val)))) ≫
                rowSummandι U R (n + 1) 0 ⟨s'.val.erase x.val, by
                  rw [Finset.card_erase_of_mem x.property, s'.property]; omega⟩)) =
        ∑ i : s.val,
          ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            singularHomology₀Section (ModuleCat.of R R)
              (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
            (((-1 : ℤ) ^ #{j ∈ s'.val | j < (e i).val}) •
              (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                  ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                    (s'.val.erase_subset (e i).val)))) ≫
                rowSummandι U R (n + 1) 0 ⟨s'.val.erase (e i).val, by
                  rw [Finset.card_erase_of_mem (e i).property, s'.property]; omega⟩)) := by
      symm
      refine Finset.sum_nbij e ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ by have h' : i.val = i₀ := congrArg Subtype.val h; exact hs (h' ▸ i.property),
            Finset.mem_univ _⟩
      · intro a _ b _ h
        exact Subtype.ext (congrArg (Subtype.val : s'.val → ι) h)
      · intro x hx
        have hne_i0 : x.val ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        exact ⟨⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hne_i0⟩, Finset.mem_univ _,
          Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_ne : i.val ≠ i₀ := fun h ↦ hs (h ▸ i.property)
    have hi0_lt : i₀ < i.val := lt_of_le_of_ne (hi₀ i.val) hi_ne.symm
    have hfilt : {j ∈ s'.val | j < i.val} = insert i₀ {j ∈ s.val | j < i.val} := by
      ext j
      simp only [s', Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hlt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hlt⟩
      · rintro (rfl | ⟨hj, hlt⟩)
        · exact ⟨Or.inl rfl, hi0_lt⟩
        · exact ⟨Or.inr hj, hlt⟩
    have hcard_lt : #{j ∈ s'.val | j < (e i).val} = #{j ∈ s.val | j < i.val} + 1 := by
      change #{j ∈ s'.val | j < i.val} = _
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hs])]
    have hnot : i₀ ∉ s.val.erase i.val := fun h ↦ hs (Finset.mem_of_mem_erase h)
    have hcard_t : #(insert i₀ (s.val.erase i.val)) = n + 2 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem i.property, s.property,
        Nat.add_sub_cancel]
    have heq_t :
        (⟨s'.val.erase (e i).val, by
            rw [Finset.card_erase_of_mem (e i).property, s'.property]; omega⟩ :
            {t : Finset ι // #t = n + 2}) =
          ⟨insert i₀ (s.val.erase i.val), hcard_t⟩ :=
      Subtype.ext (Finset.erase_insert_of_ne hi_ne.symm)
    have : PathConnectedSpace ((Opens.toTopCat X).obj ((insert i₀ (s.val.erase i.val)).inf U)) :=
      hconn (insert i₀ (s.val.erase i.val)) hcard_t
    have hterm1 :
        ((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
            singularHomology₀Section (ModuleCat.of R R)
              (pt₃ s'.val s'.property (Finset.mem_insert_self i₀ s.val)) ≫
            (((-1 : ℤ) ^ #{j ∈ s'.val | j < (e i).val}) •
              (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                  ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                    (s'.val.erase_subset (e i).val)))) ≫
                rowSummandι U R (n + 1) 0 ⟨s'.val.erase (e i).val, by
                  rw [Finset.card_erase_of_mem (e i).property, s'.property]; omega⟩)) =
          - (((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
              singularHomology₀Section (ModuleCat.of R R)
                (pt₂ (insert i₀ (s.val.erase i.val)) hcard_t) ≫
              rowSummandι U R (n + 1) 0 ⟨insert i₀ (s.val.erase i.val), hcard_t⟩)) := by
      rw [hcard_lt, pow_succ, mul_neg_one, neg_zsmul, Preadditive.comp_neg, Preadditive.comp_neg,
        Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      congr 2
      rw [← Category.assoc (singularHomology₀Section _ _), singularHomology₀Section_naturality,
        section_comp_rowSummandι_congr U R (n + 1) heq_t _
          (pt₂ (insert i₀ (s.val.erase i.val)) hcard_t)]
    have hterm2 :
        (((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map
                ((Opens.toTopCat X).map (homOfLE (Finset.inf_mono (f := U)
                  (s.val.erase_subset i.val)))) ≫
              rowSummandι U R n 0 ⟨s.val.erase i.val, by
                rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]⟩)) ≫ h₀ =
          ((-1 : ℤ) ^ #{j ∈ s.val | j < i.val}) •
            (((Opens.toTopCat X).obj (s.val.inf U)).singularHomology₀ε (ModuleCat.of R R) ≫
              singularHomology₀Section (ModuleCat.of R R)
                (pt₂ (insert i₀ (s.val.erase i.val)) hcard_t) ≫
              rowSummandι U R (n + 1) 0 ⟨insert i₀ (s.val.erase i.val), hcard_t⟩) := by
      rw [Preadditive.zsmul_comp, Category.assoc, hh₀]
      congr 1
      change ((singularHomologyFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R R)).map _ ≫
          h₀_comp ⟨s.val.erase i.val, _⟩ = _
      dsimp only [h₀_comp]
      rw [dite_eq_right hnot, ← Category.assoc, singularHomologyMap_singularHomology₀ε]
    rw [hterm1, hterm2, neg_add_cancel]

end CechRowZeroVanishing

end AlgebraicTopology

/-! ### 2. Complete-skeleton homology vanishing and the chessboard star-cover nerve -/

namespace AbstractSimplicialComplex

section CompleteSkeleton

/-- On any nonempty vertex set, the full abstract simplicial complex `⊤` is a cone with apex
`v₀`. -/
theorem isCone_top {ι : Type u} [DecidableEq ι] (v₀ : ι) :
    PreAbstractSimplicialComplex.IsCone
      (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex v₀ :=
  ⟨(⊤ : AbstractSimplicialComplex ι).singleton_mem v₀, fun σ _ ↦ Finset.insert_nonempty v₀ σ⟩

/-- On any nonempty vertex set, the geometric realization of the full abstract simplicial complex
`⊤` is contractible. -/
theorem contractibleSpace_realization_top {ι : Type u} [Nonempty ι] :
    ContractibleSpace (Realization (⊤ : AbstractSimplicialComplex ι)) := by
  classical
  exact contractibleSpace_realization_of_isCone (isCone_top (Classical.arbitrary ι))

/-- **Low-degree homology vanishing from a complete `d`-skeleton.** If `K` is an abstract
simplicial complex on a nonempty vertex type whose `d`-skeleton coincides with `(⊤).skeleton d`,
then `H_q(|K|; R) = 0` for every ring `R` and every `1 ≤ q < d`. -/
theorem isZero_singularHomology_of_skeleton_eq_top {ι : Type u} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {d q : ℕ}
    (hsk : K.skeleton d = (⊤ : AbstractSimplicialComplex ι).skeleton d)
    (hq1 : 1 ≤ q) (hqd : q < d) (R : Type u) [Ring R] :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization K))) := by
  classical
  have : ContractibleSpace (TopCat.of (Realization (⊤ : AbstractSimplicialComplex ι))) :=
    contractibleSpace_realization_top
  have htop :
      IsZero (((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (⊤ : AbstractSimplicialComplex ι)))) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) _ (by omega)
  let e : ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (⊤ : AbstractSimplicialComplex ι))) :=
    (singularHomologySkeletonIso K R hqd).symm ≪≫
      eqToIso (congrArg
        (fun L ↦ ((singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
          (TopCat.of (Realization L))) hsk) ≪≫
      singularHomologySkeletonIso (⊤ : AbstractSimplicialComplex ι) R hqd
  exact htop.of_iso e

end CompleteSkeleton

section ChessboardStarCover

/-- The argmax regular open cover of `Realization (chessboardStarCoverSubcomplex m k hm j₀)`
associated to the closed stars of the vertices `(i, j₀)` (`i : Fin m`). -/
def chessboardStarOpenCover (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) :
    Fin m → Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm j₀))) :=
  fun i ↦ ⟨(chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds (chessboardStarVerts m k j₀ i),
    (chessboardStarCoverSubcomplex m k hm j₀).isOpen_argmaxOpenNhds _⟩

/-- Definitional equation for `AbstractSimplicialComplex.chessboardStarOpenCover`. -/
theorem chessboardStarOpenCover_def (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) (i : Fin m) :
    chessboardStarOpenCover m k hm j₀ i =
      ⟨(chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds (chessboardStarVerts m k j₀ i),
        (chessboardStarCoverSubcomplex m k hm j₀).isOpen_argmaxOpenNhds _⟩ := by rfl

@[simp]
theorem coe_chessboardStarOpenCover (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) (i : Fin m) :
    ((chessboardStarOpenCover m k hm j₀ i :
        Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm j₀)))) :
      Set (Realization (chessboardStarCoverSubcomplex m k hm j₀))) =
      (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds (chessboardStarVerts m k j₀ i) := by
  rw [chessboardStarOpenCover_def]
  rfl

private lemma coe_finset_inf_chessboardStarOpenCover (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k)
    (s : Finset (Fin m)) :
    (((s.inf (chessboardStarOpenCover m k hm j₀) :
        Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm j₀)))) :
      Set (Realization (chessboardStarCoverSubcomplex m k hm j₀)))) =
      ⋂ i ∈ s, (chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
        (chessboardStarVerts m k j₀ i) := by
  ext x
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply]
  refine forall₂_congr fun i _ ↦ ?_
  rw [chessboardStarOpenCover_def]
  rfl

/-- Every member of `chessboardStarOpenCover m k hm j₀` is nonempty. -/
theorem nonempty_chessboardStarOpenCover (m k : ℕ) (hm : 2 ≤ m) (j₀ : Fin k) (i : Fin m) :
    ((chessboardStarOpenCover m k hm j₀ i :
        Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm j₀)))) :
      Set (Realization (chessboardStarCoverSubcomplex m k hm j₀))).Nonempty := by
  have : ContractibleSpace ↥((chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)) :=
    contractibleSpace_argmaxOpenNhds_chessboardStarVerts m k hm j₀ i
  obtain ⟨x⟩ := (inferInstance :
    Nonempty ↥((chessboardStarCoverSubcomplex m k hm j₀).argmaxOpenNhds
      (chessboardStarVerts m k j₀ i)))
  exact ⟨x.val, x.property⟩

/-- **Exact nerve identification for the chessboard star cover.** Whenever `2 ≤ m` and `2 ≤ k`, the
nerve of `chessboardStarOpenCover m k hm j₀` equals the `(m - 2)`-skeleton of the full simplex
`⊤` on `Fin m` (i.e., the boundary `∂Δ^{m - 1}` of the `(m - 1)`-simplex). -/
theorem openCoverNerve_chessboardStarOpenCover_eq_skeleton_top {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (j₀ : Fin k) :
    openCoverNerve (chessboardStarOpenCover m k hm j₀)
        (nonempty_chessboardStarOpenCover m k hm j₀) =
      (⊤ : AbstractSimplicialComplex (Fin m)).skeleton (m - 2) := by
  apply SetLike.ext
  intro s
  rw [mem_openCoverNerve, mem_skeleton, coe_finset_inf_chessboardStarOpenCover]
  constructor
  · rintro ⟨hsne, hne⟩
    refine ⟨hsne, ?_⟩
    by_contra hgt
    have hcard_m : s.card = m :=
      le_antisymm (by simpa using Finset.card_le_univ s) (by omega)
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hcard_m)
    subst huniv
    have hs2 : 2 ≤ (Finset.univ : Finset (Fin m)).card := by simpa using hm
    let L := chessboardStarCoverSubcomplex m k hm j₀
    rw [L.argmaxOpenNhds_biInter_finset Finset.univ (chessboardStarVerts m k j₀),
      L.argmaxOpenNhds_nonempty_iff_nonempty, biInter_chessboardStarVerts_eq j₀ hs2] at hne
    obtain ⟨v, hv, _⟩ := hne
    exact hv (Finset.mem_univ v.1)
  · rintro ⟨hsne, hcard⟩
    refine ⟨hsne, ?_⟩
    by_cases h1 : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      have hne := nonempty_chessboardStarOpenCover m k hm j₀ i
      rw [coe_chessboardStarOpenCover] at hne
      simpa using hne
    · have hs2 : 2 ≤ s.card := by
        have := Finset.card_pos.mpr hsne
        omega
      exact nonempty_biInter_argmaxOpenNhds_chessboardStarVerts hm j₀ hs2 (by omega) hk

/-- **Vanishing of low-degree singular homology of the star-cover nerve.** For all `2 ≤ m`,
`2 ≤ k`, `1 ≤ q`, and `q + 2 < m` (in particular, `q = 1, 2` whenever `5 ≤ m`), the `q`-th
singular homology of the geometric realization of the nerve of `chessboardStarOpenCover` vanishes
over every ring `R`. -/
theorem isZero_singularHomology_openCoverNerve_chessboardStarOpenCover {m k q : ℕ} (hm : 2 ≤ m)
    (hk : 2 ≤ k) (hq1 : 1 ≤ q) (hqm : q + 2 < m) (j₀ : Fin k) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) q).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (openCoverNerve (chessboardStarOpenCover m k hm j₀)
        (nonempty_chessboardStarOpenCover m k hm j₀))))) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hsk :
      (openCoverNerve (chessboardStarOpenCover m k hm j₀)
          (nonempty_chessboardStarOpenCover m k hm j₀)).skeleton (m - 2) =
        (⊤ : AbstractSimplicialComplex (Fin m)).skeleton (m - 2) := by
    rw [openCoverNerve_chessboardStarOpenCover_eq_skeleton_top hm hk j₀]
    apply SetLike.ext
    intro s
    simp
  exact isZero_singularHomology_of_skeleton_eq_top hsk hq1 (by omega) R

/-- **Čech bottom-row `E²_{1, 0}` vanishing for the chessboard star cover.** Whenever `4 ≤ m`,
`3 ≤ k`, and `8 ≤ m + k` (in particular, `5 ≤ m` and `4 ≤ k`), the degree-`1` homology of
`AlgebraicTopology.cechRowComplex (chessboardStarOpenCover m k hm j₀) R 0` vanishes over every
ring `R`. -/
theorem isZero_cechRowComplex_zero_homology_one_chessboardStarOpenCover {m k : ℕ} (hm : 2 ≤ m)
    (hm4 : 4 ≤ m) (hk3 : 3 ≤ k) (hmk : 8 ≤ m + k) (j₀ : Fin k) (R : Type) [Ring R] :
    IsZero ((AlgebraicTopology.cechRowComplex (chessboardStarOpenCover m k hm j₀) R 0).homology
      1) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  refine AlgebraicTopology.isZero_cechRowComplex_zero_homology_succ
    (chessboardStarOpenCover m k hm j₀) R (n := 0) i₀
    (fun j ↦ Fin.mk_le_mk.mpr (Nat.zero_le j.val)) ?_ ?_
  · intro s hs
    rw [coe_finset_inf_chessboardStarOpenCover]
    exact isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_biInter_argmaxOpenNhds_chessboardStarVerts hm j₀ (by omega)
        (by omega) (by omega) (by omega))
  · intro s hs _
    rw [coe_finset_inf_chessboardStarOpenCover]
    exact nonempty_biInter_argmaxOpenNhds_chessboardStarVerts hm j₀ (by omega) (by omega) (by omega)

/-- **Čech bottom-row `E²_{2, 0}` vanishing for the chessboard star cover.** Whenever `5 ≤ m`,
`3 ≤ k`, and `9 ≤ m + k` (in particular, `5 ≤ m` and `4 ≤ k`), the degree-`2` homology of
`AlgebraicTopology.cechRowComplex (chessboardStarOpenCover m k hm j₀) R 0` vanishes over every
ring `R`. -/
theorem isZero_cechRowComplex_zero_homology_two_chessboardStarOpenCover {m k : ℕ} (hm : 2 ≤ m)
    (hm5 : 5 ≤ m) (hk3 : 3 ≤ k) (hmk : 9 ≤ m + k) (j₀ : Fin k) (R : Type) [Ring R] :
    IsZero ((AlgebraicTopology.cechRowComplex (chessboardStarOpenCover m k hm j₀) R 0).homology
      2) := by
  let i₀ : Fin m := ⟨0, by omega⟩
  refine AlgebraicTopology.isZero_cechRowComplex_zero_homology_succ
    (chessboardStarOpenCover m k hm j₀) R (n := 1) i₀
    (fun j ↦ Fin.mk_le_mk.mpr (Nat.zero_le j.val)) ?_ ?_
  · intro s hs
    rw [coe_finset_inf_chessboardStarOpenCover]
    exact isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_biInter_argmaxOpenNhds_chessboardStarVerts hm j₀ (by omega)
        (by omega) (by omega) (by omega))
  · intro s hs _
    rw [coe_finset_inf_chessboardStarOpenCover]
    exact nonempty_biInter_argmaxOpenNhds_chessboardStarVerts hm j₀ (by omega) (by omega) (by omega)

end ChessboardStarCover

/-! ### 3. Vanishing of `H₂(|Δ_{m, k}|; R)` for `m ≥ 4`, `k ≥ 4`, and `m + k ≥ 11` -/

section SecondHomologyVanishing

private theorem isZero_singularHomology_two_chessboardComplex_of_five_le {m k : ℕ} (hm : 5 ≤ m)
    (hk : 4 ≤ k) (hmk : 11 ≤ m + k) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex m k)))) := by
  have hm2 : 2 ≤ m := by omega
  let j₀ : Fin k := ⟨0, by omega⟩
  let U := chessboardStarOpenCover m k hm2 j₀
  have hcover : ⋃ i : Fin m,
      ((U i : Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm2 j₀)))) :
        Set (Realization (chessboardStarCoverSubcomplex m k hm2 j₀))) = Set.univ :=
    iUnion_argmaxOpenNhds_chessboardStarVerts_eq_univ m k hm2 j₀
  have hU2 : ∀ i : Fin m,
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat _).obj (U i))) := fun i ↦ by
    have : ContractibleSpace ((Opens.toTopCat _).obj (U i)) :=
      contractibleSpace_argmaxOpenNhds_chessboardStarVerts m k hm2 j₀ i
    exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) _
      (by omega)
  have hU11 : ∀ i j : Fin m, i < j →
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
        ((Opens.toTopCat _).obj (U i ⊓ U j))) := fun i j hij ↦ by
    have hpair_card : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij.ne
    have hset :
        ((U i ⊓ U j : Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm2 j₀)))) :
          Set (Realization (chessboardStarCoverSubcomplex m k hm2 j₀))) =
          ⋂ a ∈ ({i, j} : Finset (Fin m)),
            (chessboardStarCoverSubcomplex m k hm2 j₀).argmaxOpenNhds
              (chessboardStarVerts m k j₀ a) := by
      have hinf : ({i, j} : Finset (Fin m)).inf U = U i ⊓ U j := by
        rw [Finset.inf_insert, Finset.inf_singleton]
      rw [← hinf, coe_finset_inf_chessboardStarOpenCover]
    let e : ContinuousMap.HomotopyEquiv ↥((U i ⊓ U j :
        Opens (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm2 j₀)))) :
        Set (Realization (chessboardStarCoverSubcomplex m k hm2 j₀)))
        (Realization (chessboardComplex (m - ({i, j} : Finset (Fin m)).card) (k - 1))) :=
      (Homeomorph.setCongr hset).toHomotopyEquiv.trans
        (biInterArgmaxOpenNhdsChessboardStarVertsHomotopyEquiv hm2 j₀ (by omega))
    have h1 :
        IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
          (TopCat.of (Realization (chessboardComplex (m - ({i, j} : Finset (Fin m)).card)
            (k - 1))))) :=
      isZero_singularHomology_one_chessboardComplex (by omega) (by omega) (by omega) R
    exact h1.of_iso (e.singularHomologyIso (ModuleCat.of R R) 1)
  have h20 : IsZero ((AlgebraicTopology.cechRowComplex U R 0).homology 2) :=
    isZero_cechRowComplex_zero_homology_two_chessboardStarOpenCover hm2 hm (by omega) (by omega)
      j₀ R
  have hst :
      IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (chessboardStarCoverSubcomplex m k hm2 j₀)))) :=
    AlgebraicTopology.cech_H2_eq_zero_of_rowZero_H2_zero U R hcover hU2 hU11 h20
  exact hst.of_iso
    (chessboardStarCoverSubcomplexSingularHomologyIso (d := 3) (q := 2) hm2 (by omega)
      (by omega) j₀ R).symm

/-- **Second singular homology vanishing for chessboard complexes.** For all `m, k : ℕ` satisfying
`4 ≤ m`, `4 ≤ k`, and `11 ≤ m + k` (equivalently `(k = 4 ∧ 7 ≤ m) ∨ (k = 5 ∧ 6 ≤ m) ∨
(k = 6 ∧ 5 ≤ m) ∨ (7 ≤ k ∧ 4 ≤ m)`) and every ring `R : Type`, the second singular homology
`H₂(|chessboardComplex m k|; R)` vanishes. -/
theorem isZero_singularHomology_two_chessboardComplex {m k : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k)
    (hmk : 11 ≤ m + k) (R : Type) [Ring R] :
    IsZero (((singularHomologyFunctor.{0} (ModuleCat.{0} R) 2).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (chessboardComplex m k)))) := by
  by_cases hm5 : 5 ≤ m
  · exact isZero_singularHomology_two_chessboardComplex_of_five_le hm5 hk hmk R
  · exact (isZero_singularHomology_two_chessboardComplex_of_five_le (by omega) hm (by omega)
      R).of_iso (chessboardTransposeSingularHomologyIso m k (ModuleCat.of R R) 2)

/-- **Second Betti number vanishing for chessboard complexes.** Whenever `4 ≤ m`, `4 ≤ k`, and
`11 ≤ m + k`, `(chessboardComplexLex m k).bettiNumber 𝔽 2 = 0` over every division ring
`𝔽 : Type`. -/
theorem bettiNumber_two_chessboardComplexLex_eq_zero {m k : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k)
    (hmk : 11 ≤ m + k) (𝔽 : Type) [DivisionRing 𝔽] :
    (chessboardComplexLex m k).bettiNumber 𝔽 2 = 0 := by
  have hz : IsZero
      ((TauCeti.orderedSimplicialChainComplex (chessboardComplexLex m k) 𝔽).homology 2) :=
    (isZero_singularHomology_two_chessboardComplex hm hk hmk 𝔽).of_iso
      (chessboardSingularHomologyIsoOrdered m k 𝔽 2).symm
  have : Subsingleton
      ((TauCeti.orderedSimplicialChainComplex (chessboardComplexLex m k) 𝔽).homology 2) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  have : Subsingleton ((chessboardComplexLex m k).SimplicialHomology 𝔽 2) :=
    ((chessboardComplexLex m k).orderedSimplicialChainComplexHomologyEquiv 𝔽 2).symm.toEquiv
      |>.subsingleton
  rw [bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- The second singular Betti number of `Realization (chessboardComplex m k)` vanishes whenever
`4 ≤ m`, `4 ≤ k`, and `11 ≤ m + k`. -/
theorem bettiNumber_two_realization_chessboardComplex_eq_zero {m k : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k)
    (hmk : 11 ≤ m + k) (𝔽 : Type) [DivisionRing 𝔽] :
    TauCeti.bettiNumber 𝔽 (Realization (chessboardComplex m k)) 2 = 0 := by
  rw [TauCeti.bettiNumber_def,
    (chessboardSingularHomologyIsoOrdered m k 𝔽 2).toLinearEquiv.finrank_eq,
    finrank_orderedSimplicialChainComplex_homology,
    bettiNumber_two_chessboardComplexLex_eq_zero hm hk hmk 𝔽]

end SecondHomologyVanishing

end AbstractSimplicialComplex
