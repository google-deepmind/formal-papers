module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Separation.Connected
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Topology.ConnectedComponents

/-!
# The Fenchel–Bunt–Eggleston Connected Carathéodory Theorem

This module formalizes the connected refinement of Carathéodory's theorem (Fenchel 1929; Bunt 1934;
Hanner–Rådström 1951; Eggleston 1958): in a finite-dimensional real normed space $E$ of dimension
$d = \dim_{\mathbb{R}} E \ge 1$, every point in the convex hull of a connected (or more generally,
$\le d$-component) subset $s \subseteq E$ is a convex combination of at most $d$ points of $s$.

## Main declarations

- **Component separation of minimal $(d + 1)$-simplices**:
  `Convex.exists_affineIndependent_pos_convex_span_connectedComponentIn_ne`: if
  $p \in \mathrm{conv}(s)$ cannot be represented by $\le d$ points of $s$, then $p$ is a strictly
  positive convex combination of an affinely independent $(d + 1)$-tuple $v_0, \dots, v_d \in s$
  whose vertices lie in pairwise distinct connected components of $s$.
- **Connected and component-bounded Carathéodory theorems**:
  `Convex.exists_finset_card_le_finrank_mem_convexHull_of_enatCard_connectedComponents_le`,
  `Convex.exists_finset_card_le_finrank_mem_convexHull_of_isPreconnected`,
  `Convex.exists_fin_le_finrank_convex_combination_of_isPreconnected`.
- **Conic / nonnegative-combination corollaries**:
  `Convex.exists_fin_le_finrank_nonneg_smul_sum_of_isPreconnected`,
  `Convex.exists_fin_le_finrank_nonneg_smul_of_isPreconnected`,
  `Convex.exists_fin_le_finrank_mem_pointedCone_hull_of_isPreconnected`.
- **Positive and sharpness witnesses**:
  `Convex.zero_mem_convexHull_sphere_euclideanFinTwo`,
  `Convex.pair_neg_one_one_convexHull_connectedComponents`,
  `Convex.not_exists_finset_card_le_one_zero_mem_convexHull_pair`,
  `Convex.exists_centered_simplex_sharpness`,
  `Convex.not_exists_finset_card_le_finrank_mem_convexHull_finZero`.

## References

* Renjie Chen, Nanxi Zhang, Bo Jiang, *Tensor nuclear norm minimization with linear
  constraints*, arXiv:2609.33219 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Set

namespace Convex

/-! ### 1. Component separation of minimal `(d + 1)`-simplices -/

section ComponentSeparation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma notMem_connectedComponentIn_zero_of_minimal {s : Set E}
    (hd : 1 ≤ Module.finrank ℝ E)
    (hmin : ∀ t : Finset E, (t : Set E) ⊆ s → t.card ≤ Module.finrank ℝ E →
      (0 : E) ∉ convexHull ℝ (t : Set E))
    {v : Fin (Module.finrank ℝ E + 1) → E} {w : Fin (Module.finrank ℝ E + 1) → ℝ}
    (hv_mem : ∀ i, v i ∈ s) (hv_aff : AffineIndependent ℝ v)
    (hw_pos : ∀ i, 0 < w i) (hw_zero : ∑ i, w i • v i = 0) (j : Fin (Module.finrank ℝ E)) :
    v j.succ ∉ connectedComponentIn s (v 0) := by
  classical
  let d := Module.finrank ℝ E
  let b : Fin d → E := fun k ↦ v k.succ
  have hv0_eq : v 0 = ∑ k : Fin d, (-(w k.succ / w 0)) • b k := by
    have hsum : w 0 • v 0 + ∑ k : Fin d, w k.succ • b k = 0 := by
      simpa [b, Fin.sum_univ_succ] using hw_zero
    have hw0_ne : w 0 ≠ 0 := (hw_pos 0).ne'
    calc
      v 0 = (w 0)⁻¹ • (w 0 • v 0) := by rw [smul_smul, inv_mul_cancel₀ hw0_ne, one_smul]
      _ = (w 0)⁻¹ • (-∑ k : Fin d, w k.succ • b k) := by rw [eq_neg_of_add_eq_zero_left hsum]
      _ = ∑ k : Fin d, (-(w k.succ / w 0)) • b k := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, neg_smul, div_eq_inv_mul]
  have hv_mem_span : ∀ i : Fin (d + 1), v i ∈ Submodule.span ℝ (Set.range b) := by
    refine Fin.cases ?_ (fun k ↦ Submodule.subset_span (Set.mem_range_self k))
    rw [hv0_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
  have hvec_top : vectorSpan ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hv_aff.finrank_vectorSpan (Fintype.card_fin (d + 1)))
  have htop_le_span : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    rw [← hvec_top, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨ia, rfl⟩, _, ⟨ib, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (hv_mem_span ia) (hv_mem_span ib)
  let B : Module.Basis (Fin d) ℝ E :=
    _root_.basisOfTopLeSpanOfCardEqFinrank b htop_le_span (Fintype.card_fin d)
  let φ : E →L[ℝ] (Fin d → ℝ) := B.equivFun.toLinearMap.toContinuousLinearMap
  have hφ_apply : ∀ x, x = ∑ k : Fin d, φ x k • b k := fun x ↦ by
    have hB : ⇑B = b := coe_basisOfTopLeSpanOfCardEqFinrank b htop_le_span (Fintype.card_fin d)
    simpa [φ, hB] using (B.sum_equivFun x).symm
  have hφ_b : ∀ k m : Fin d, φ (b k) m = if k = m then 1 else 0 := fun k m ↦ by
    have hB : ⇑B = b := coe_basisOfTopLeSpanOfCardEqFinrank b htop_le_span (Fintype.card_fin d)
    have hbk : b k = B k := congrFun hB.symm k
    rw [hbk]
    change B.equivFun (B k) m = if k = m then 1 else 0
    simp
  have hφ_v0 : ∀ k : Fin d, φ (v 0) k < 0 := fun k ↦ by
    have hcoeff : φ (v 0) k = -(w k.succ / w 0) := by
      have hlin : φ (v 0) = ∑ m : Fin d, (-(w m.succ / w 0)) • φ (b m) := by
        conv_lhs => rw [hv0_eq]
        simp [map_sum, map_smul]
      rw [hlin, Finset.sum_apply]
      simp [hφ_b]
    rw [hcoeff]
    exact neg_lt_zero.mpr (div_pos (hw_pos k.succ) (hw_pos 0))
  let U : Set E := {x : E | ∀ k : Fin d, φ x k < 0}
  let V : Set E := {x : E | ∃ k : Fin d, 0 < φ x k}
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ k : Fin d, {x : E | φ x k < 0} := by ext x; simp [U]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_lt ((continuous_apply k).comp φ.continuous) continuous_const
  have hV_open : IsOpen V := by
    have hV_eq : V = ⋃ k : Fin d, {x : E | 0 < φ x k} := by ext x; simp [V]
    rw [hV_eq]
    exact isOpen_iUnion fun k ↦
      isOpen_lt continuous_const ((continuous_apply k).comp φ.continuous)
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun x hxU ⟨k, hkV⟩ ↦
    not_lt_of_gt (hxU k) hkV
  have hs_sub : s ⊆ U ∪ V := fun x hx ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hle : ∀ k : Fin d, φ x k ≤ 0 := fun k ↦
      not_lt.mp fun hk ↦ hnot.2 ⟨k, hk⟩
    have hge : ∃ k : Fin d, 0 ≤ φ x k := by
      by_contra! hlt
      exact hnot.1 hlt
    obtain ⟨k, hk_ge⟩ := hge
    have hxk_zero : φ x k = 0 := le_antisymm (hle k) hk_ge
    let t : Finset E := insert x ((Finset.univ.erase k).image b)
    have ht_sub : (t : Set E) ⊆ s := by
      intro y hy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy_img
      · exact hx
      · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy_img
        exact hv_mem m.succ
    have ht_card : t.card ≤ d := by
      have hcard_erase : (Finset.univ.erase k : Finset (Fin d)).card = d - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      calc
        t.card ≤ ((Finset.univ.erase k).image b).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.univ.erase k).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (d - 1) + 1 := by rw [hcard_erase]
        _ = d := Nat.sub_add_cancel hd
    let ι := Option ↥(Finset.univ.erase k)
    let pt : ι → E := Option.elim' x (fun m ↦ b m.val)
    let wt : ι → ℝ := Option.elim' 1 (fun m ↦ -φ x m.val)
    have hwt_nn : ∀ a : ι, 0 ≤ wt a := by
      rintro (_ | m)
      · exact zero_le_one
      · exact neg_nonneg.mpr (hle m.val)
    let M : ℝ := ∑ a : ι, wt a
    have hM_pos : 0 < M := by
      have h1 : (1 : ℝ) ≤ M := by
        calc
          (1 : ℝ) = wt none := rfl
          _ ≤ ∑ a : ι, wt a := Finset.single_le_sum (fun a _ ↦ hwt_nn a) (Finset.mem_univ none)
      linarith
    have hsum_zero : ∑ a : ι, wt a • pt a = 0 := by
      rw [Fintype.sum_option]
      simp only [wt, pt, Option.elim'_none, Option.elim'_some, one_smul]
      have hsum_erase : ∑ m : ↥(Finset.univ.erase k), (-φ x m.val) • b m.val =
          ∑ m ∈ Finset.univ.erase k, (-φ x m) • b m :=
        Finset.sum_coe_sort (Finset.univ.erase k) (fun m ↦ (-φ x m) • b m)
      rw [hsum_erase]
      have hx_repr : x = ∑ m ∈ Finset.univ.erase k, φ x m • b m := by
        conv_lhs => rw [hφ_apply x]
        rw [← Finset.add_sum_erase Finset.univ (fun m ↦ φ x m • b m) (Finset.mem_univ k),
          hxk_zero, zero_smul, zero_add]
      calc
        x + ∑ m ∈ Finset.univ.erase k, (-φ x m) • b m
            = ∑ m ∈ Finset.univ.erase k, φ x m • b m +
              ∑ m ∈ Finset.univ.erase k, (-φ x m) • b m := by rw [← hx_repr]
        _ = ∑ m ∈ Finset.univ.erase k, (φ x m + -φ x m) • b m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ (add_smul _ _ _).symm
        _ = 0 := by simp
    have h0_mem : (0 : E) ∈ convexHull ℝ (t : Set E) := by
      refine mem_convexHull_of_exists_fintype (fun a ↦ wt a / M) pt
        (fun a ↦ div_nonneg (hwt_nn a) hM_pos.le) ?_ (fun a ↦ ?_) ?_
      · simp_rw [div_eq_mul_inv, ← Finset.sum_mul, show ∑ a : ι, wt a = M from rfl]
        exact mul_inv_cancel₀ hM_pos.ne'
      · rcases a with _ | m
        · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)
          exact Finset.mem_image_of_mem b m.property
      · simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hsum_zero, smul_zero]
    exact hmin t ht_sub ht_card h0_mem
  have hcomp_sub_U : connectedComponentIn s (v 0) ⊆ U :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open hV_open hUV_disj
      ((connectedComponentIn_subset s (v 0)).trans hs_sub)
      ⟨v 0, mem_connectedComponentIn (hv_mem 0), hφ_v0⟩
  have hvj_V : v j.succ ∈ V := ⟨j, by
    have hj_eq : v j.succ = b j := rfl
    rw [hj_eq, hφ_b j j]
    simp⟩
  intro hmem
  exact Set.disjoint_left.mp hUV_disj (hcomp_sub_U hmem) hvj_V

private lemma connectedComponentIn_ne_of_minimal_zero {s : Set E}
    (hmin : ∀ t : Finset E, (t : Set E) ⊆ s → t.card ≤ Module.finrank ℝ E →
      (0 : E) ∉ convexHull ℝ (t : Set E))
    {v : Fin (Module.finrank ℝ E + 1) → E} {w : Fin (Module.finrank ℝ E + 1) → ℝ}
    (hv_mem : ∀ i, v i ∈ s) (hv_aff : AffineIndependent ℝ v)
    (hw_pos : ∀ i, 0 < w i) (hw_zero : ∑ i, w i • v i = 0) :
    ∀ i j : Fin (Module.finrank ℝ E + 1), i ≠ j →
      connectedComponentIn s (v i) ≠ connectedComponentIn s (v j) := by
  let d := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · intro i j hij
    exact absurd (Fin.ext (by omega) : i = j) hij
  · intro i j hij heq
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 i
    let v' : Fin (d + 1) → E := v ∘ σ
    let w' : Fin (d + 1) → ℝ := w ∘ σ
    have hv'_aff : AffineIndependent ℝ v' := hv_aff.comp_embedding σ.toEmbedding
    have hw'_zero : ∑ k, w' k • v' k = 0 := by
      simpa [v', w'] using (Equiv.sum_comp σ (fun k ↦ w k • v k)).trans hw_zero
    have hk_ne : σ.symm j ≠ 0 := fun h ↦ hij (by
      have hj : j = σ 0 := (Equiv.symm_apply_eq σ).mp h
      rw [hj]
      simp [σ])
    obtain ⟨m, hm⟩ := Fin.eq_succ_of_ne_zero hk_ne
    have hvm_eq : v' m.succ = v j := by
      simp [v', ← hm, Equiv.apply_symm_apply]
    have hv0_eq : v' 0 = v i := by simp [v', σ]
    have hmem_vj : v' m.succ ∈ connectedComponentIn s (v' 0) := by
      rw [hvm_eq, hv0_eq, heq]
      exact mem_connectedComponentIn (hv_mem j)
    exact notMem_connectedComponentIn_zero_of_minimal hd1 hmin
      (fun k ↦ hv_mem (σ k)) hv'_aff (fun k ↦ hw_pos (σ k)) hw'_zero m hmem_vj

/-- **Component separation of minimal `(d + 1)`-simplices** (Hanner–Rådström 1951): if
`p ∈ convexHull ℝ s` does not lie in the convex hull of any `t : Finset E` contained in `s` with
`t.card ≤ Module.finrank ℝ E`, then `p` is a strictly positive convex combination of an affinely
independent `(Module.finrank ℝ E + 1)`-tuple of points of `s` lying in pairwise distinct connected
components of `s`. -/
theorem exists_affineIndependent_pos_convex_span_connectedComponentIn_ne
    {s : Set E} {p : E} (hp : p ∈ convexHull ℝ s)
    (hmin : ∀ t : Finset E, (t : Set E) ⊆ s → t.card ≤ Module.finrank ℝ E →
      p ∉ convexHull ℝ (t : Set E)) :
    ∃ (v : Fin (Module.finrank ℝ E + 1) → E) (w : Fin (Module.finrank ℝ E + 1) → ℝ),
      (∀ i, v i ∈ s) ∧ AffineIndependent ℝ v ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • v i = p ∧
        ∀ i j, i ≠ j → connectedComponentIn s (v i) ≠ connectedComponentIn s (v j) := by
  classical
  let d := Module.finrank ℝ E
  obtain ⟨ι, _, z, w₀, hzs, hz_aff, hw₀_pos, hw₀_sum, hw₀_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hp
  have hcard_le : Fintype.card ι ≤ d + 1 :=
    hz_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hcard_ge : d + 1 ≤ Fintype.card ι := by
    by_contra! hlt
    let t : Finset E := Finset.univ.image z
    have ht_sub : (t : Set E) ⊆ s := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hzs (Set.mem_range_self i)
    have ht_card : t.card ≤ d := by
      calc
        t.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq (Finset.card_univ)
        _ ≤ d := Nat.lt_succ_iff.mp hlt
    have hp_t : p ∈ convexHull ℝ (t : Set E) := by
      refine mem_convexHull_of_exists_fintype w₀ z (fun i ↦ (hw₀_pos i).le) hw₀_sum
        (fun i ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i))) hw₀_eq
    exact hmin t ht_sub ht_card hp_t
  have hcard_eq : Fintype.card ι = d + 1 := le_antisymm hcard_le hcard_ge
  let e : Fin (d + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard_eq).symm
  let v : Fin (d + 1) → E := z ∘ e
  let w : Fin (d + 1) → ℝ := w₀ ∘ e
  have hv_mem : ∀ i, v i ∈ s := fun i ↦ hzs (Set.mem_range_self (e i))
  have hv_aff : AffineIndependent ℝ v := hz_aff.comp_embedding e.toEmbedding
  have hw_pos : ∀ i, 0 < w i := fun i ↦ hw₀_pos (e i)
  have hw_sum : ∑ i, w i = 1 := (Equiv.sum_comp e w₀).trans hw₀_sum
  have hw_eq : ∑ i, w i • v i = p := (Equiv.sum_comp e (fun i ↦ w₀ i • z i)).trans hw₀_eq
  refine ⟨v, w, hv_mem, hv_aff, hw_pos, hw_sum, hw_eq, ?_⟩
  let ψ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  let s' : Set E := ψ '' s
  let v' : Fin (d + 1) → E := ψ ∘ v
  have hv'_mem : ∀ i, v' i ∈ s' := fun i ↦ ⟨v i, hv_mem i, rfl⟩
  have hv'_aff : AffineIndependent ℝ v' :=
    (ψ.toAffineEquiv.affineIndependent_iff).mpr hv_aff
  have hw_zero' : ∑ i, w i • v' i = 0 := by
    have hlin : ∀ i, v' i = v i - p := fun i ↦ by
      change -p +ᵥ v i = v i - p
      rw [vadd_eq_add, sub_eq_neg_add]
    simp_rw [hlin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, hw_eq, one_smul,
      sub_self]
  have hmin' : ∀ t : Finset E, (t : Set E) ⊆ s' → t.card ≤ d →
      (0 : E) ∉ convexHull ℝ (t : Set E) := by
    intro t ht_sub ht_card h0_mem
    let t₀ : Finset E := t.image ψ.symm
    have ht₀_sub : (t₀ : Set E) ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨x₀, hx₀, hy_eq⟩ := ht_sub hy
      simpa [← hy_eq] using hx₀
    have ht₀_card : t₀.card ≤ d := Finset.card_image_le.trans ht_card
    have hp_t₀ : p ∈ convexHull ℝ (t₀ : Set E) := by
      have himg : (t₀ : Set E) = ψ.symm.toAffineEquiv.toAffineMap '' (t : Set E) := by
        simp [t₀]
      rw [himg, ← ψ.symm.toAffineEquiv.toAffineMap.image_convexHull]
      refine ⟨0, h0_mem, ?_⟩
      change ψ.symm 0 = p
      exact ψ.symm_apply_eq.mpr (by change 0 = -p +ᵥ p; simp)
    exact hmin t₀ ht₀_sub ht₀_card hp_t₀
  have hsep' := connectedComponentIn_ne_of_minimal_zero hmin' hv'_mem hv'_aff hw_pos hw_zero'
  intro i j hij hcc
  apply hsep' i j hij
  have hs' : s' = ψ.toHomeomorph '' s := rfl
  have hvi : v' i = ψ.toHomeomorph (v i) := rfl
  have hvj : v' j = ψ.toHomeomorph (v j) := rfl
  rw [hs', hvi, hvj, ← ψ.toHomeomorph.image_connectedComponentIn (hv_mem i),
    ← ψ.toHomeomorph.image_connectedComponentIn (hv_mem j)]
  exact congrArg (ψ.toHomeomorph '' ·) hcc

end ComponentSeparation

/-! ### 2. The Fenchel–Bunt–Eggleston Connected Carathéodory Theorem -/

section ConnectedCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Connected Carathéodory Theorem (Component-Count Form)** (Fenchel 1929; Bunt 1934;
Hanner–Rådström 1951; Eggleston 1958): if `s : Set E` has at most `Module.finrank ℝ E` connected
components (`ENat.card (ConnectedComponents s) ≤ (Module.finrank ℝ E : ENat)`), then every
`p ∈ convexHull ℝ s` lies in `convexHull ℝ (t : Set E)` for a finite subset `t : Finset E` of `s`
with `t.card ≤ Module.finrank ℝ E`. -/
theorem exists_finset_card_le_finrank_mem_convexHull_of_enatCard_connectedComponents_le
    {s : Set E} {p : E}
    (hs : ENat.card (ConnectedComponents s) ≤ (Module.finrank ℝ E : ENat))
    (hp : p ∈ convexHull ℝ s) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧ t.card ≤ Module.finrank ℝ E ∧
      p ∈ convexHull ℝ (t : Set E) := by
  by_contra! hmin
  obtain ⟨v, _, hv_mem, _, _, _, _, hsep⟩ :=
    exists_affineIndependent_pos_convex_span_connectedComponentIn_ne hp hmin
  let f : Fin (Module.finrank ℝ E + 1) → ConnectedComponents s :=
    fun i ↦ ConnectedComponents.mk ⟨v i, hv_mem i⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hcc : connectedComponentIn s (v i) = connectedComponentIn s (v j) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (hv_mem i) (hv_mem j)).mp hij
    exact hsep i j hne hcc
  have hle : (Module.finrank ℝ E + 1 : ENat) ≤ (Module.finrank ℝ E : ENat) := by
    calc
      (Module.finrank ℝ E + 1 : ENat)
          = ENat.card (Fin (Module.finrank ℝ E + 1)) := by
            rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      _ ≤ ENat.card (ConnectedComponents s) := ENat.card_le_card_of_injective hf_inj
      _ ≤ (Module.finrank ℝ E : ENat) := hs
  have hle_nat : Module.finrank ℝ E + 1 ≤ Module.finrank ℝ E := by exact_mod_cast hle
  omega

/-- **Fenchel–Bunt–Eggleston Connected Carathéodory Theorem**: in a nontrivial finite-dimensional
real normed space `E`, every point `p ∈ convexHull ℝ s` of a preconnected set `s : Set E` lies in
`convexHull ℝ (t : Set E)` for a finite subset `t : Finset E` of `s` with
`t.card ≤ Module.finrank ℝ E`. -/
theorem exists_finset_card_le_finrank_mem_convexHull_of_isPreconnected [Nontrivial E]
    {s : Set E} (hs : IsPreconnected s) {p : E} (hp : p ∈ convexHull ℝ s) :
    ∃ t : Finset E, (t : Set E) ⊆ s ∧ t.card ≤ Module.finrank ℝ E ∧
      p ∈ convexHull ℝ (t : Set E) := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hs_card : ENat.card (ConnectedComponents s) ≤ (Module.finrank ℝ E : ENat) := by
    have hle1 : ENat.card (ConnectedComponents s) ≤ 1 := ENat.card_le_one
    have h1_le : (1 : ENat) ≤ (Module.finrank ℝ E : ENat) := by
      exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E) : 0 < Module.finrank ℝ E)
    exact hle1.trans h1_le
  exact exists_finset_card_le_finrank_mem_convexHull_of_enatCard_connectedComponents_le hs_card hp

/-- **Connected Carathéodory Theorem (Indexed Convex Combination Form)**: in a nontrivial
finite-dimensional real normed space `E`, every point `p ∈ convexHull ℝ s` of a preconnected set
`s : Set E` is a convex combination of `k ≤ Module.finrank ℝ E` points of `s`. -/
theorem exists_fin_le_finrank_convex_combination_of_isPreconnected [Nontrivial E]
    {s : Set E} (hs : IsPreconnected s) {p : E} (hp : p ∈ convexHull ℝ s) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E) (v : Fin k → E) (w : Fin k → ℝ),
      (∀ i, v i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = p := by
  classical
  obtain ⟨t, ht_sub, ht_card, ht_mem⟩ :=
    exists_finset_card_le_finrank_mem_convexHull_of_isPreconnected hs hp
  rw [t.convexHull_eq] at ht_mem
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_cm⟩ := ht_mem
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let v : Fin t.card → E := fun i ↦ (e i : E)
  let w : Fin t.card → ℝ := fun i ↦ w₀ (v i)
  refine ⟨t.card, ht_card, v, w, fun i ↦ ht_sub (e i).property, fun i ↦ hw₀_nn _
      (e i).property, ?_, ?_⟩
  · calc
      ∑ i : Fin t.card, w i = ∑ x : t, w₀ x := Equiv.sum_comp e (fun x : t ↦ w₀ x)
      _ = ∑ x ∈ t, w₀ x := Finset.sum_coe_sort t w₀
      _ = 1 := hw₀_sum
  · calc
      ∑ i : Fin t.card, w i • v i
          = ∑ x : t, w₀ x • (x : E) := Equiv.sum_comp e (fun x : t ↦ w₀ x • (x : E))
      _ = ∑ x ∈ t, w₀ x • x := Finset.sum_coe_sort t (fun x ↦ w₀ x • x)
      _ = t.centerMass w₀ id := (t.centerMass_eq_of_sum_1 id hw₀_sum).symm
      _ = p := hw₀_cm

/-- **Connected Carathéodory Theorem (Scaled Nonnegative-Combination Form)**: in a nontrivial
finite-dimensional real normed space `E`, if `s : Set E` is preconnected, `0 ≤ c`, and either
`c = 0` or `p ∈ convexHull ℝ s`, then `c • p` is a nonnegative combination of
`k ≤ Module.finrank ℝ E` points of `s` with weights summing to `c`. -/
theorem exists_fin_le_finrank_nonneg_smul_sum_of_isPreconnected [Nontrivial E]
    {s : Set E} (hs : IsPreconnected s) {c : ℝ} (hc : 0 ≤ c) {p : E}
    (hp : c = 0 ∨ p ∈ convexHull ℝ s) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E) (v : Fin k → E) (w : Fin k → ℝ),
      (∀ i, v i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = c ∧ ∑ i, w i • v i = c • p := by
  rcases hp with rfl | hp
  · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp, by simp⟩
  · obtain ⟨k, hk, v, w₀, hv_mem, hw₀_nn, hw₀_sum, hw₀_eq⟩ :=
      exists_fin_le_finrank_convex_combination_of_isPreconnected hs hp
    refine ⟨k, hk, v, fun i ↦ c * w₀ i, hv_mem, fun i ↦ mul_nonneg hc (hw₀_nn i), ?_, ?_⟩
    · rw [← Finset.mul_sum, hw₀_sum, mul_one]
    · simp_rw [mul_smul, ← Finset.smul_sum, hw₀_eq]

/-- **Connected Carathéodory Theorem (Unweighted Scaled Form, All Dimensions)**: in any
finite-dimensional real normed space `E` (including `Module.finrank ℝ E = 0`), if `s : Set E` is
preconnected, `0 ≤ c`, and either `c = 0` or `p ∈ convexHull ℝ s`, then `c • p` is a nonnegative
combination of `k ≤ Module.finrank ℝ E` points of `s`. -/
theorem exists_fin_le_finrank_nonneg_smul_of_isPreconnected
    {s : Set E} (hs : IsPreconnected s) {c : ℝ} (hc : 0 ≤ c) {p : E}
    (hp : c = 0 ∨ p ∈ convexHull ℝ s) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E) (v : Fin k → E) (w : Fin k → ℝ),
      (∀ i, v i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = c • p := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by simp [Subsingleton.elim (c • p) 0]⟩
  · obtain ⟨k, hk, v, w, hv, hw, -, hsum⟩ :=
      exists_fin_le_finrank_nonneg_smul_sum_of_isPreconnected hs hc hp
    exact ⟨k, hk, v, w, hv, hw, hsum⟩

/-- **Conic Connected Carathéodory Theorem**: in any finite-dimensional real normed space `E`
(including `Module.finrank ℝ E = 0`), every point `x` in the pointed conical hull
`PointedCone.hull ℝ s` of a preconnected set `s : Set E` is a nonnegative linear combination of
`k ≤ Module.finrank ℝ E` points of `s`. -/
theorem exists_fin_le_finrank_mem_pointedCone_hull_of_isPreconnected
    {s : Set E} (hs : IsPreconnected s) {x : E} (hx : x ∈ PointedCone.hull ℝ s) :
    ∃ (k : ℕ) (_ : k ≤ Module.finrank ℝ E) (v : Fin k → E) (w : Fin k → ℝ),
      (∀ i, v i ∈ s) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i • v i = x := by
  rw [PointedCone.mem_hull_set] at hx
  obtain ⟨f, hf_supp, hf_nn, hf_sum⟩ := hx
  let c : ℝ := ∑ y ∈ f.support, f y
  have hc_nn : 0 ≤ c := Finset.sum_nonneg fun y _ ↦ hf_nn y
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hf_zero : ∀ y ∈ f.support, f y = 0 := fun y hy ↦ by
      have hle : f y ≤ c := Finset.single_le_sum (fun z _ ↦ hf_nn z) hy
      linarith [hf_nn y]
    have hx0 : x = 0 := by
      rw [← hf_sum, Finsupp.sum]
      exact Finset.sum_eq_zero fun y hy ↦ by simp [hf_zero y hy]
    refine ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    simp [hx0]
  · let p : E := c⁻¹ • x
    have hp_mem : p ∈ convexHull ℝ s := by
      have hp_cm : f.support.centerMass f id = p := by
        simp [Finset.centerMass, c, p, ← hf_sum, Finsupp.sum]
      rw [← hp_cm]
      exact f.support.centerMass_mem_convexHull (fun y _ ↦ hf_nn y) hc_pos
        (fun y hy ↦ hf_supp hy)
    have hx_eq : c • p = x := by
      simp [p, smul_smul, mul_inv_cancel₀ hc_pos.ne']
    simpa [hx_eq] using
      exists_fin_le_finrank_nonneg_smul_of_isPreconnected hs hc_nn (Or.inr hp_mem)

end ConnectedCaratheodory

/-! ### 3. Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma enatCard_connectedComponents_finset {X : Type*} [TopologicalSpace X] [T1Space X]
    (s : Finset X) :
    ENat.card (ConnectedComponents (s : Set X)) = s.card := by
  have : DiscreteTopology ↥(s : Set X) := @Finite.instDiscreteTopology _ _ _ s.finite_toSet
  have hbij : Function.Bijective
      (ConnectedComponents.mk : ↥(s : Set X) → ConnectedComponents (s : Set X)) := by
    refine ⟨fun x y hxy ↦ ?_, ConnectedComponents.surjective_coe⟩
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_singleton,
      connectedComponent_eq_singleton] at hxy
    exact Set.singleton_eq_singleton_iff.mp hxy
  rw [ENat.card_congr (Equiv.ofBijective _ hbij).symm, ENat.card_eq_coe_fintype_card]
  simp

/-- **Positive witness on the unit circle**: in `EuclideanSpace ℝ (Fin 2)`, the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is preconnected and contains `0` in its convex
hull, and the two antipodal points `{e₀, -e₀}` of cardinality `2 = Module.finrank ℝ _` witness
`0 ∈ convexHull ℝ {e₀, -e₀}`. -/
theorem zero_mem_convexHull_sphere_euclideanFinTwo :
    IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        convexHull ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
        -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 2))).card =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ
        ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          -EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let t : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, -e₀}
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [he₀_norm]
  have hne₀_mem : -e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simp [he₀_norm]
  have ht_sub : (t : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx1
    · exact he₀_mem
    · rw [Finset.mem_singleton.mp hx1]; exact hne₀_mem
  have he₀_ne : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [e₀] at h0
    linarith
  have ht_card : t.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [Finset.card_pair he₀_ne, finrank_euclideanSpace_fin]
  have h0_t : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hcomb : ((2⁻¹ : ℝ) • e₀ + (2⁻¹ : ℝ) • (-e₀)) = 0 := by simp [smul_neg]
    refine hcomb ▸ (convex_convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 2)))) ?_ ?_
      (by norm_num) (by norm_num) (by norm_num)
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  dsimp only [t, e₀] at ht_sub ht_card h0_t
  rw [Finset.coe_insert, Finset.coe_singleton] at ht_sub h0_t
  exact ⟨isPreconnected_sphere hrank 0 1, convexHull_mono ht_sub h0_t, ht_sub, ht_card, h0_t⟩

/-- **1D disconnected two-point sharpness witness**: in `ℝ`, the pair `{-1, 1}` is disconnected
with `2 = Module.finrank ℝ ℝ + 1` connected components and satisfies `0 ∈ convexHull ℝ {-1, 1}`. -/
theorem pair_neg_one_one_convexHull_connectedComponents :
    (0 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) ∧
      ¬ IsPreconnected ({-1, 1} : Set ℝ) ∧
      ENat.card (ConnectedComponents ({-1, 1} : Set ℝ)) = Module.finrank ℝ ℝ + 1 := by
  have h0_mem : (0 : ℝ) ∈ convexHull ℝ ({-1, 1} : Set ℝ) := by
    have hcomb : (2⁻¹ : ℝ) • (-1 : ℝ) + (2⁻¹ : ℝ) • (1 : ℝ) = 0 := by norm_num
    exact hcomb ▸ (convex_convexHull ℝ ({-1, 1} : Set ℝ))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  let s : Finset ℝ := {-1, 1}
  have hs_coe : (s : Set ℝ) = {-1, 1} := by simp [s]
  have hs_nontriv : (s : Set ℝ).Nontrivial :=
    ⟨-1, by simp [s], 1, by simp [s], by norm_num⟩
  have hnot_pre : ¬ IsPreconnected ({-1, 1} : Set ℝ) := fun h ↦
    s.finite_toSet.not_infinite ((hs_coe ▸ h).infinite_of_nontrivial hs_nontriv)
  have hcard_cc : ENat.card (ConnectedComponents ({-1, 1} : Set ℝ)) =
      Module.finrank ℝ ℝ + 1 := by
    rw [← hs_coe, enatCard_connectedComponents_finset, Finset.card_pair (by norm_num),
      Module.finrank_self]
    norm_num
  exact ⟨h0_mem, hnot_pre, hcard_cc⟩

/-- **Sharpness in dimension `1`**: no subset `t : Finset ℝ` of `{-1, 1}` of cardinality at most
`1 = Module.finrank ℝ ℝ` contains `0` in its convex hull. -/
theorem not_exists_finset_card_le_one_zero_mem_convexHull_pair :
    ¬ ∃ t : Finset ℝ, (t : Set ℝ) ⊆ ({-1, 1} : Set ℝ) ∧ t.card ≤ 1 ∧
      (0 : ℝ) ∈ convexHull ℝ (t : Set ℝ) := by
  rintro ⟨t, ht_sub, ht_card, h0_mem⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_card with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, convexHull_empty] at h0_mem
    exact h0_mem
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at h0_mem
    have ha_mem : a ∈ ({-1, 1} : Set ℝ) := ht_sub (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha_mem
    rcases ha_mem with rfl | rfl <;> norm_num at h0_mem

/-- **General `d`-dimensional simplex sharpness witness**: for every `d ≥ 1`, translating the
standard `d`-simplex in `EuclideanSpace ℝ (Fin d)` so its centroid sits at `0` produces a
`(d + 1)`-element finite set `s` that is disconnected with `d + 1` connected components, satisfies
`0 ∈ convexHull ℝ (s : Set _)`, and admits no subset `t ⊆ s` of size `t.card ≤ d` with
`0 ∈ convexHull ℝ (t : Set _)`. -/
theorem exists_centered_simplex_sharpness {d : ℕ} (hd : 1 ≤ d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
      s.card = d + 1 ∧
      ¬ IsPreconnected (s : Set (EuclideanSpace ℝ (Fin d))) ∧
      ENat.card (ConnectedComponents (s : Set (EuclideanSpace ℝ (Fin d)))) = d + 1 ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∀ t : Finset (EuclideanSpace ℝ (Fin d)),
        (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ (s : Set (EuclideanSpace ℝ (Fin d))) →
        t.card ≤ d →
        (0 : EuclideanSpace ℝ (Fin d)) ∉ convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  let c : EuclideanSpace ℝ (Fin d) :=
    Finset.univ.centroid ℝ (Affine.Simplex.stdEuclideanVertices d)
  let ψ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)
  let u : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    ψ ∘ Affine.Simplex.stdEuclideanVertices d
  have hu_aff : AffineIndependent ℝ u :=
    (ψ.affineIndependent_iff).mpr (Affine.Simplex.stdEuclideanSimplex d).independent
  let s : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image u
  have hs_card : s.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hu_aff.injective, Finset.card_univ, Fintype.card_fin]
  have hs_coe : (s : Set (EuclideanSpace ℝ (Fin d))) = Set.range u := by simp [s]
  have hcent_zero : Finset.univ.centroid ℝ u = 0 := by
    have hsum1 := Finset.sum_centroidWeights_eq_one_of_nonempty ℝ
      (Finset.univ : Finset (Fin (d + 1))) Finset.univ_nonempty
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, u, ψ,
      Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, smul_add,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg]
    have hc_eq : c = (((d + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin (d + 1),
        Affine.Simplex.stdEuclideanVertices d i := by
      dsimp only [c]
      rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum1]
      simp [Finset.centroidWeights_apply, ← Finset.smul_sum]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg,
      ← Nat.cast_smul_eq_nsmul ℝ (d + 1), smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), one_smul, ← hc_eq,
      neg_add_cancel]
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈
      intrinsicInterior ℝ (convexHull ℝ (Set.range u)) :=
    hcent_zero ▸ hu_aff.centroid_mem_intrinsicInterior_convexHull
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hs_coe]
    exact intrinsicInterior_subset h0_int
  have hcc_card : ENat.card (ConnectedComponents (s : Set (EuclideanSpace ℝ (Fin d)))) = d + 1 := by
    rw [enatCard_connectedComponents_finset, hs_card, Nat.cast_add, Nat.cast_one]
  have hnot_pre : ¬ IsPreconnected (s : Set (EuclideanSpace ℝ (Fin d))) := by
    have hs_nontriv : (s : Set (EuclideanSpace ℝ (Fin d))).Nontrivial := by
      have h2 : 1 < s.card := by omega
      exact Finset.one_lt_card_iff_nontrivial.mp h2
    exact fun h ↦ s.finite_toSet.not_infinite (h.infinite_of_nontrivial hs_nontriv)
  refine ⟨s, hs_card, hnot_pre, hcc_card, h0_mem, fun t ht_sub ht_card h0_t ↦ ?_⟩
  let A : Set (Fin (d + 1)) := u ⁻¹' (t : Set (EuclideanSpace ℝ (Fin d)))
  have ht_img : (t : Set (EuclideanSpace ℝ (Fin d))) ⊆ u '' A := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht_sub hx))
    exact ⟨i, hx, rfl⟩
  have hA_univ : A = Set.univ :=
    hu_aff.eq_univ_of_mem_intrinsicInterior_convexHull h0_int (convexHull_mono ht_img h0_t)
  have hs_sub_t : s ⊆ t := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact show i ∈ A by rw [hA_univ]; trivial
  have : d + 1 ≤ d := hs_card ▸ (Finset.card_le_card hs_sub_t).trans ht_card
  omega

/-- **Dimension-zero sharpness witness**: in `EuclideanSpace ℝ (Fin 0)` (where
`Module.finrank ℝ _ = 0`), `{0}` is preconnected and contains `0` in its convex hull, yet no subset
of cardinality at most `0` contains `0` in its convex hull, showing that `[Nontrivial E]` cannot be
dropped from `Convex.exists_finset_card_le_finrank_mem_convexHull_of_isPreconnected`. -/
theorem not_exists_finset_card_le_finrank_mem_convexHull_finZero :
    IsPreconnected ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
      (0 : EuclideanSpace ℝ (Fin 0)) ∈
        convexHull ℝ ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
      ¬ ∃ t : Finset (EuclideanSpace ℝ (Fin 0)),
        (t : Set (EuclideanSpace ℝ (Fin 0))) ⊆ ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
        t.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) ∧
        (0 : EuclideanSpace ℝ (Fin 0)) ∈
          convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 0))) := by
  refine ⟨isPreconnected_singleton, subset_convexHull ℝ _ (Set.mem_singleton 0), ?_⟩
  rintro ⟨t, -, ht_card, h0_mem⟩
  rw [finrank_euclideanSpace_fin, Nat.le_zero, Finset.card_eq_zero] at ht_card
  subst ht_card
  simp at h0_mem

end Witnesses

end Convex
