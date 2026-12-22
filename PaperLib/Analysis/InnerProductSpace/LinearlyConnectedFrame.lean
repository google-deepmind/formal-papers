module

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import TauCeti.LinearAlgebra.Projection

/-!
# Linearly Connected Finite Frames and Direct-Sum Decompositions

Riesz inner-product interpolation on finite linearly independent families, orthogonal separation
from finite spans, linearly connected index pairs and linearly connected finite families
(Pehlivan, Han, and Mohapatra, 2013), matroid circuit equivalence and transitivity, linearly
connected direct-sum decompositions with continuous component projections, canonical existence of
the linearly connected decomposition for any finite spanning family of nonzero vectors, and
concrete single-component and two-component frame witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* Inner-product interpolation and finite-span separation:
  `LinearIndependent.exists_inner_eq`, `LinearIndependent.exists_inner_right_eq`,
  `FiniteFrame.exists_inner_eq_zero_and_inner_eq`,
  `FiniteFrame.exists_inner_left_eq_zero_and_inner_eq`,
  `FiniteFrame.IsFrame.span_range_eq_top`.
* Pairwise and global linear connectedness:
  `FiniteFrame.IsLinearlyConnectedPair`, `FiniteFrame.isLinearlyConnectedPair_def`,
  `FiniteFrame.isLinearlyConnectedPair_iff`, `FiniteFrame.isLinearlyConnectedPair_self_iff`,
  `FiniteFrame.IsLinearlyConnectedPair.ne_zero_left`,
  `FiniteFrame.IsLinearlyConnectedPair.ne_zero_right`,
  `FiniteFrame.IsLinearlyConnectedPair.symm`, `FiniteFrame.IsLinearlyConnectedPair.trans`,
  `FiniteFrame.isLinearlyConnectedPair_comp_equiv_iff`,
  `FiniteFrame.IsLinearlyConnectedPair.map_injective`,
  `FiniteFrame.isLinearlyConnectedPair_map_injective_iff`,
  `FiniteFrame.IsLinearlyConnectedPair.map_linearEquiv`,
  `FiniteFrame.isLinearlyConnectedPair_map_linearEquiv_iff`,
  `FiniteFrame.IsLinearlyConnected`, `FiniteFrame.isLinearlyConnected_def`,
  `FiniteFrame.isLinearlyConnected_iff`, `FiniteFrame.IsLinearlyConnected.ne_zero`,
  `FiniteFrame.isLinearlyConnected_comp_equiv_iff`,
  `FiniteFrame.IsLinearlyConnected.map_injective`,
  `FiniteFrame.isLinearlyConnected_map_injective_iff`,
  `FiniteFrame.IsLinearlyConnected.map_linearEquiv`,
  `FiniteFrame.isLinearlyConnected_map_linearEquiv_iff`.
* Linearly connected direct-sum decompositions and canonical existence:
  `FiniteFrame.LinearlyConnectedDecomp`, `FiniteFrame.LinearlyConnectedDecomp.subspace`,
  `FiniteFrame.LinearlyConnectedDecomp.subspace_def`,
  `FiniteFrame.LinearlyConnectedDecomp.mem_subspace_of_mem_part`,
  `FiniteFrame.LinearlyConnectedDecomp.existsUnique_part`,
  `FiniteFrame.LinearlyConnectedDecomp.indexOf`,
  `FiniteFrame.LinearlyConnectedDecomp.mem_part_indexOf`,
  `FiniteFrame.LinearlyConnectedDecomp.indexOf_eq_iff`,
  `FiniteFrame.LinearlyConnectedDecomp.sum_eq_sum_part`,
  `FiniteFrame.LinearlyConnectedDecomp.sum_eq_sum_part_coe`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM`,
  `FiniteFrame.LinearlyConnectedDecomp.sum_coe_componentCLM`,
  `FiniteFrame.LinearlyConnectedDecomp.sum_subtypeL_componentCLM`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM_coe_same`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM_subtypeL_same`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM_coe_of_ne`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM_subtypeL_of_ne`,
  `FiniteFrame.LinearlyConnectedDecomp.componentCLM_apply_mem`,
  `FiniteFrame.exists_linearlyConnectedDecomp_of_span_eq_top`,
  `FiniteFrame.IsFrame.exists_linearlyConnectedDecomp`.
* Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`:
  `FiniteFrame.connectedFrameFinThree`, `FiniteFrame.isFrame_connectedFrameFinThree`,
  `FiniteFrame.isLinearlyConnected_connectedFrameFinThree`,
  `FiniteFrame.splitFrameFinThree`, `FiniteFrame.isFrame_splitFrameFinThree`,
  `FiniteFrame.not_isLinearlyConnected_splitFrameFinThree`,
  `FiniteFrame.splitFrameFinThreeDecomp`.

## References

* Shankhadeep Mondal, Deguang Han, R. N. Mohapatra, *Optimal K dual frames and pairs in the
  presence of erasures*, arXiv:2508.01964 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped InnerProductSpace InnerProduct

/-! ### Riesz Inner-Product Interpolation on Finite Linearly Independent Families -/

namespace LinearIndependent

section Interpolation

variable {𝕜 E κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Finite κ]

/-- Given a finite linearly independent family `v : κ → E` in an inner product space over `𝕜`
and arbitrary target scalars `α : κ → 𝕜`, there exists a vector `h` in `span 𝕜 (range v)` such
that `⟪v i, h⟫_𝕜 = α i` for every `i : κ`. -/
theorem exists_inner_eq {v : κ → E} (hv : LinearIndependent 𝕜 v) (α : κ → 𝕜) :
    ∃ h ∈ Submodule.span 𝕜 (Set.range v), ∀ i : κ, ⟪v i, h⟫_𝕜 = α i := by
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let b : Module.Basis κ 𝕜 W := Module.Basis.span hv
  let φ : W →ₗ[𝕜] 𝕜 := b.constr 𝕜 fun i ↦ star (α i)
  let y : W := (InnerProductSpace.toDual 𝕜 W).symm φ.toContinuousLinearMap
  refine ⟨(y : E), y.property, fun i ↦ ?_⟩
  have hyb : ⟪(y : E), v i⟫_𝕜 = star (α i) := by
    have h1 : ⟪y, b i⟫_𝕜 = φ.toContinuousLinearMap (b i) := by
      have happ := DFunLike.congr_fun
        ((InnerProductSpace.toDual 𝕜 W).apply_symm_apply φ.toContinuousLinearMap) (b i)
      exact happ
    have h2 : (b i : E) = v i := congrArg Subtype.val (Module.Basis.span_apply hv i)
    calc
      ⟪(y : E), v i⟫_𝕜 = ⟪(y : E), (b i : E)⟫_𝕜 := by rw [h2]
      _ = ⟪y, b i⟫_𝕜 := rfl
      _ = φ (b i) := h1
      _ = star (α i) := b.constr_basis 𝕜 (fun j ↦ star (α j)) i
  rw [← inner_conj_symm, hyb, starRingEnd_apply, star_star]

/-- Given a finite linearly independent family `v : κ → E` in an inner product space over `𝕜`
and arbitrary target scalars `α : κ → 𝕜`, there exists a vector `h` in `span 𝕜 (range v)` such
that `⟪h, v i⟫_𝕜 = α i` for every `i : κ`. -/
theorem exists_inner_right_eq {v : κ → E} (hv : LinearIndependent 𝕜 v) (α : κ → 𝕜) :
    ∃ h ∈ Submodule.span 𝕜 (Set.range v), ∀ i : κ, ⟪h, v i⟫_𝕜 = α i := by
  obtain ⟨h, hh, hα⟩ := hv.exists_inner_eq fun i ↦ star (α i)
  refine ⟨h, hh, fun i ↦ ?_⟩
  have h1 := congrArg star (hα i)
  simpa [inner_conj_symm] using h1

end Interpolation

end LinearIndependent

namespace FiniteFrame

/-! ### Orthogonal Separation from Finite Spans -/

section Separation

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `x` does not lie in the span of `{F l | l ∈ S}` for a finite index set `S : Finset ι`,
then for every scalar `β : 𝕜` there exists `v : E` orthogonal to `F l` for all `l ∈ S` satisfying
`⟪v, x⟫_𝕜 = β`. -/
theorem exists_inner_eq_zero_and_inner_eq {F : ι → E} {S : Finset ι} {x : E}
    (hx : x ∉ Submodule.span 𝕜 (F '' (S : Set ι))) (β : 𝕜) :
    ∃ v : E, (∀ l ∈ S, ⟪v, F l⟫_𝕜 = 0) ∧ ⟪v, x⟫_𝕜 = β := by
  let W : Submodule 𝕜 E := Submodule.span 𝕜 (F '' (S : Set ι))
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (S.finite_toSet.image F)
  have : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  let p : E := W.starProjection x
  have hp_mem : p ∈ W := by
    rw [show p = W.starProjection x from rfl, Submodule.starProjection_apply]
    exact (W.orthogonalProjectionOnto x).property
  let u : E := x - p
  have hu_orth : u ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have hu_ne : u ≠ 0 := fun hu0 ↦ hx (sub_eq_zero.mp hu0 ▸ hp_mem)
  have hux : ⟪u, x⟫_𝕜 = ⟪u, u⟫_𝕜 := by
    have hdecomp : x = u + p := (sub_add_cancel x p).symm
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, (W.mem_orthogonal' u).mp hu_orth p hp_mem, add_zero]
  have hux_ne : ⟪u, x⟫_𝕜 ≠ 0 := hux ▸ inner_self_ne_zero.mpr hu_ne
  refine ⟨star (β / ⟪u, x⟫_𝕜) • u, fun l hl ↦ ?_, ?_⟩
  · have hFl : F l ∈ W := Submodule.subset_span ⟨l, hl, rfl⟩
    rw [inner_smul_left, (W.mem_orthogonal' u).mp hu_orth (F l) hFl, mul_zero]
  · rw [inner_smul_left, starRingEnd_apply, star_star, div_mul_cancel₀ β hux_ne]

/-- Conjugate-flipped finite-span separation: if `x ∉ span 𝕜 (F '' S)`, then for every `β : 𝕜`
there exists `v : E` such that `⟪F l, v⟫_𝕜 = 0` for all `l ∈ S` and `⟪x, v⟫_𝕜 = β`. -/
theorem exists_inner_left_eq_zero_and_inner_eq {F : ι → E} {S : Finset ι} {x : E}
    (hx : x ∉ Submodule.span 𝕜 (F '' (S : Set ι))) (β : 𝕜) :
    ∃ v : E, (∀ l ∈ S, ⟪F l, v⟫_𝕜 = 0) ∧ ⟪x, v⟫_𝕜 = β := by
  obtain ⟨v, hv0, hvx⟩ := exists_inner_eq_zero_and_inner_eq hx (star β)
  refine ⟨v, fun l hl ↦ ?_, ?_⟩
  · simpa [inner_conj_symm] using congrArg star (hv0 l hl)
  · simpa [inner_conj_symm] using congrArg star hvx

/-- Every finite frame spans the ambient inner product space, without completeness or
finite-dimensionality assumptions on `E`. -/
theorem IsFrame.span_range_eq_top [Fintype ι] {F : ι → E} (hF : IsFrame 𝕜 F) :
    Submodule.span 𝕜 (Set.range F) = ⊤ := by
  obtain ⟨A, _, hAB⟩ := hF
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hx' : x ∉ Submodule.span 𝕜 (F '' ((Finset.univ : Finset ι) : Set ι)) := by
    simpa using hx
  obtain ⟨v, hv0, hvx⟩ := exists_inner_left_eq_zero_and_inner_eq hx' 1
  have hv_ne : v ≠ 0 := by
    intro hv_zero
    rw [hv_zero, inner_zero_right] at hvx
    exact zero_ne_one hvx
  have hpos : 0 < A * ‖v‖ ^ 2 := mul_pos hAB.pos_lower (pow_pos (norm_pos_iff.mpr hv_ne) 2)
  have hle := hAB.lower_bound v
  have hsum0 : ∑ i : ι, ‖⟪F i, v⟫_𝕜‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hv0 i (Finset.mem_univ i), norm_zero, zero_pow two_ne_zero]
  linarith

end Separation

/-! ### Finite Circuit Helpers (No `DecidableEq` in Signatures) -/

section CircuitHelpers

variable {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
/-- A finite subset `C : Finset ι` is a circuit (minimal linearly dependent index set) of `F`. -/
private def IsCircuit (F : ι → E) (C : Finset ι) : Prop :=
  ¬ LinearIndependent 𝕜 (fun r : ↥C ↦ F r.val) ∧
    ∀ D : Finset ι, D ⊂ C → LinearIndependent 𝕜 (fun r : ↥D ↦ F r.val)

private lemma linearIndependent_subset_finset {F : ι → E} {A B : Finset ι} (hAB : A ⊆ B)
    (hB : LinearIndependent 𝕜 (fun r : ↥B ↦ F r.val)) :
    LinearIndependent 𝕜 (fun r : ↥A ↦ F r.val) :=
  hB.comp (fun r : ↥A ↦ ⟨r.val, hAB r.property⟩) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma exists_isCircuit_subset {F : ι → E} {D : Finset ι}
    (hD : ¬ LinearIndependent 𝕜 (fun r : ↥D ↦ F r.val)) :
    ∃ C ⊆ D, IsCircuit 𝕜 F C := by
  induction hcard : D.card using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hmin : ∀ D' : Finset ι, D' ⊂ D → LinearIndependent 𝕜 (fun r : ↥D' ↦ F r.val)
    · exact ⟨D, Finset.Subset.refl D, hD, hmin⟩
    · push Not at hmin
      obtain ⟨D', hD'sub, hD'dep⟩ := hmin
      obtain ⟨C, hCD', hC⟩ := ih D'.card (hcard ▸ Finset.card_lt_card hD'sub) hD'dep rfl
      exact ⟨C, hCD'.trans hD'sub.subset, hC⟩

private lemma IsCircuit.exists_relation {F : ι → E} {C : Finset ι} (hC : IsCircuit 𝕜 F C) :
    ∃ w : ι → 𝕜, (∀ l ∈ C, w l ≠ 0) ∧ (∀ l ∉ C, w l = 0) ∧ ∑ l ∈ C, w l • F l = 0 := by
  classical
  have hdep := hC.1
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg_sum, r₀, hgr₀⟩ := hdep
  let w : ι → 𝕜 := fun l ↦ if hl : l ∈ C then g ⟨l, hl⟩ else 0
  have hw_out : ∀ l ∉ C, w l = 0 := fun l hl ↦ dite_eq_right hl
  have hw_sum : ∑ l ∈ C, w l • F l = 0 := by
    rw [← Finset.sum_attach C (fun l ↦ w l • F l)]
    rw [Finset.univ_eq_attach] at hg_sum
    rw [← hg_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hwr : w r.val = g r := dite_eq_left r.property
    rw [hwr]
  refine ⟨w, fun x hx ↦ ?_, hw_out, hw_sum⟩
  intro hwx
  let D : Finset ι := C.erase x
  have hD_li : LinearIndependent 𝕜 (fun r : ↥D ↦ F r.val) := hC.2 D (Finset.erase_ssubset hx)
  have hD_sum : ∑ r : ↥D, w r.val • F r.val = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach D (fun l ↦ w l • F l)]
    have hsplit := Finset.add_sum_erase C (fun l ↦ w l • F l) hx
    rw [hwx, zero_smul, zero_add, hw_sum] at hsplit
    exact hsplit
  have hD_zero := Fintype.linearIndependent_iff.mp hD_li (fun r ↦ w r.val) hD_sum
  have hwr₀ : w r₀.val = g r₀ := dite_eq_left r₀.property
  by_cases hr₀ : r₀.val = x
  · exact hgr₀ (hwr₀.symm.trans (hr₀ ▸ hwx))
  · have hmem : r₀.val ∈ D := Finset.mem_erase.mpr ⟨hr₀, r₀.property⟩
    exact hgr₀ (hwr₀.symm.trans (hD_zero ⟨r₀.val, hmem⟩))

private lemma exists_linIndep_repr_of_mem_span {F : ι → E} {P : Finset ι} {y : E}
    (hy : y ∈ Submodule.span 𝕜 (F '' (P : Set ι))) :
    ∃ (T : Finset ι) (α : ι → 𝕜),
      T ⊆ P ∧ LinearIndependent 𝕜 (fun r : ↥T ↦ F r.val) ∧
      (∀ l ∈ T, α l ≠ 0) ∧ y = ∑ l ∈ T, α l • F l := by
  classical
  have hex : ∃ (T : Finset ι) (α : ι → 𝕜), T ⊆ P ∧ y = ∑ l ∈ T, α l • F l := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, hi, rfl⟩
      have hiP : i ∈ P := Finset.mem_coe.mp hi
      exact ⟨P, fun l ↦ if l = i then 1 else 0, Finset.Subset.refl P, by simp [hiP]⟩
    · exact ⟨∅, 0, Finset.empty_subset P, by simp⟩
    · rintro u v _ _ ⟨T₁, α₁, hT₁, rfl⟩ ⟨T₂, α₂, hT₂, rfl⟩
      refine ⟨T₁ ∪ T₂, fun l ↦ (if l ∈ T₁ then α₁ l else 0) + (if l ∈ T₂ then α₂ l else 0),
        Finset.union_subset hT₁ hT₂, ?_⟩
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun l _ hl ↦ by simp [hl])]
        exact Finset.sum_congr rfl fun l hl ↦ by simp [hl]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun l _ hl ↦ by simp [hl])]
        exact Finset.sum_congr rfl fun l hl ↦ by simp [hl]
    · rintro c u _ ⟨T, α, hT, rfl⟩
      refine ⟨T, fun l ↦ c * α l, hT, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (mul_smul c (α l) (F l)).symm
  obtain ⟨T₀, α₀, hT₀, hy₀⟩ := hex
  induction hcard : T₀.card using Nat.strong_induction_on generalizing T₀ α₀ with
  | _ n ih =>
    by_cases hzero : ∃ m ∈ T₀, α₀ m = 0
    · obtain ⟨m, hm, hαm⟩ := hzero
      have hy' : y = ∑ l ∈ T₀.erase m, α₀ l • F l := by
        have hsplit := Finset.add_sum_erase T₀ (fun l ↦ α₀ l • F l) hm
        rw [hαm, zero_smul, zero_add] at hsplit
        exact hy₀.trans hsplit.symm
      exact ih (T₀.erase m).card (hcard ▸ Finset.card_erase_lt_of_mem hm) (T₀.erase m) α₀
        ((Finset.erase_subset m T₀).trans hT₀) hy' rfl
    · push Not at hzero
      by_cases hli : LinearIndependent 𝕜 (fun r : ↥T₀ ↦ F r.val)
      · exact ⟨T₀, α₀, hT₀, hli, hzero, hy₀⟩
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨g, hg_sum, r₀, hgr₀⟩ := hli
        let m : ι := r₀.val
        have hm : m ∈ T₀ := r₀.property
        let β : ι → 𝕜 := fun l ↦ if hl : l ∈ T₀ then g ⟨l, hl⟩ else 0
        have hβm : β m ≠ 0 := by
          have : β m = g r₀ := dite_eq_left hm
          exact this ▸ hgr₀
        have hβ_sum : ∑ l ∈ T₀, β l • F l = 0 := by
          rw [← Finset.sum_attach T₀ (fun l ↦ β l • F l)]
          rw [Finset.univ_eq_attach] at hg_sum
          rw [← hg_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hβr : β r.val = g r := dite_eq_left r.property
          rw [hβr]
        let α' : ι → 𝕜 := fun l ↦ α₀ l - (α₀ m / β m) * β l
        have hα'm : α' m = 0 := by simp [α', div_mul_cancel₀ (α₀ m) hβm]
        have hy' : y = ∑ l ∈ T₀.erase m, α' l • F l := by
          have htot : ∑ l ∈ T₀, α' l • F l = y := by
            simp_rw [α', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
              hβ_sum, smul_zero, sub_zero, hy₀]
          have hsplit := Finset.add_sum_erase T₀ (fun l ↦ α' l • F l) hm
          rw [hα'm, zero_smul, zero_add] at hsplit
          exact htot.symm.trans hsplit.symm
        exact ih (T₀.erase m).card (hcard ▸ Finset.card_erase_lt_of_mem hm) (T₀.erase m) α'
          ((Finset.erase_subset m T₀).trans hT₀) hy' rfl

end CircuitHelpers

/-! ### Pairwise and Global Linear Connectedness -/

section LinearConnectedness

variable {𝕜 E E' ι ι' : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup E'] [Module 𝕜 E'] [DecidableEq ι] [DecidableEq ι']

variable (𝕜) in
/-- Two indices `i` and `j` are linearly connected with respect to `F : ι → E` over `𝕜` if there
exist a finite index set `S : Finset ι` avoiding `i` and `j`, a nonzero scalar `c : 𝕜`, and
coefficients `coeff : ι → 𝕜` nonzero on `S` such that `F` restricted to `insert j S` is linearly
independent over `𝕜` and `F i = c • F j + ∑ l ∈ S, coeff l • F l`. -/
@[expose]
def IsLinearlyConnectedPair (F : ι → E) (i j : ι) : Prop :=
  ∃ (S : Finset ι) (c : 𝕜) (coeff : ι → 𝕜),
    i ∉ S ∧ j ∉ S ∧ c ≠ 0 ∧ (∀ l ∈ S, coeff l ≠ 0) ∧
    LinearIndependent 𝕜 (fun r : ↥(insert j S) ↦ F r.val) ∧
    F i = c • F j + ∑ l ∈ S, coeff l • F l

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsLinearlyConnectedPair`. -/
theorem isLinearlyConnectedPair_def (F : ι → E) (i j : ι) :
    IsLinearlyConnectedPair 𝕜 F i j =
      (∃ (S : Finset ι) (c : 𝕜) (coeff : ι → 𝕜),
        i ∉ S ∧ j ∉ S ∧ c ≠ 0 ∧ (∀ l ∈ S, coeff l ≠ 0) ∧
        LinearIndependent 𝕜 (fun r : ↥(insert j S) ↦ F r.val) ∧
        F i = c • F j + ∑ l ∈ S, coeff l • F l) := rfl

/-- Characterization of `FiniteFrame.IsLinearlyConnectedPair`. -/
@[simp, grind =]
theorem isLinearlyConnectedPair_iff {F : ι → E} {i j : ι} :
    IsLinearlyConnectedPair 𝕜 F i j ↔
      ∃ (S : Finset ι) (c : 𝕜) (coeff : ι → 𝕜),
        i ∉ S ∧ j ∉ S ∧ c ≠ 0 ∧ (∀ l ∈ S, coeff l ≠ 0) ∧
        LinearIndependent 𝕜 (fun r : ↥(insert j S) ↦ F r.val) ∧
        F i = c • F j + ∑ l ∈ S, coeff l • F l := Iff.rfl

/-- If `(i, j)` is a linearly connected pair for `F`, then `F j ≠ 0`. -/
theorem IsLinearlyConnectedPair.ne_zero_right {F : ι → E} {i j : ι}
    (h : IsLinearlyConnectedPair 𝕜 F i j) : F j ≠ 0 := by
  obtain ⟨S, _, _, _, _, _, _, hli, _⟩ := h
  exact hli.ne_zero ⟨j, Finset.mem_insert_self j S⟩

/-- If `(i, j)` is a linearly connected pair for `F`, then `F i ≠ 0`. -/
theorem IsLinearlyConnectedPair.ne_zero_left {F : ι → E} {i j : ι}
    (h : IsLinearlyConnectedPair 𝕜 F i j) : F i ≠ 0 := by
  obtain ⟨S, c, coeff, _, hjS, hc, _, hli, hFi⟩ := h
  intro hFi0
  let g : ↥(insert j S) → 𝕜 := fun r ↦ if r.val = j then c else coeff r.val
  have hsum : ∑ r : ↥(insert j S), g r • F r.val = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (insert j S)
      (fun l ↦ (if l = j then c else coeff l) • F l), Finset.sum_insert hjS, ite_eq_left rfl]
    have hS : ∑ l ∈ S, (if l = j then c else coeff l) • F l = ∑ l ∈ S, coeff l • F l :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [ite_eq_right (fun hlj : l = j ↦ hjS (hlj ▸ hl))]
    rw [hS, ← hFi, hFi0]
  have hj0 := Fintype.linearIndependent_iff.mp hli g hsum ⟨j, Finset.mem_insert_self j S⟩
  have hgj : g ⟨j, Finset.mem_insert_self j S⟩ = c := ite_eq_left rfl
  exact hc (hgj ▸ hj0)

/-- An index `i` is linearly connected to itself if and only if `F i ≠ 0`. -/
@[grind =]
theorem isLinearlyConnectedPair_self_iff {F : ι → E} {i : ι} :
    IsLinearlyConnectedPair 𝕜 F i i ↔ F i ≠ 0 := by
  refine ⟨IsLinearlyConnectedPair.ne_zero_left, fun hFi ↦ ?_⟩
  refine ⟨∅, 1, 0, Finset.notMem_empty i, Finset.notMem_empty i, one_ne_zero, by simp, ?_, by simp⟩
  let u : Unique ↥(insert i (∅ : Finset ι)) :=
    { default := ⟨i, Finset.mem_insert_self i ∅⟩
      uniq := fun r ↦ Subtype.ext (by simpa using r.property) }
  exact @linearIndependent_unique_iff _ _ _ _ _ _ _ _ _ u |>.mpr hFi

private lemma isLinearlyConnectedPair_iff_exists_isCircuit {F : ι → E} {i j : ι} (hij : i ≠ j) :
    IsLinearlyConnectedPair 𝕜 F i j ↔ ∃ C : Finset ι, IsCircuit 𝕜 F C ∧ i ∈ C ∧ j ∈ C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, hiC, hjC⟩ ↦ ?_⟩
  · obtain ⟨S, c, coeff, hiS, hjS, hc, hcoeff, hli, hFi⟩ := h
    let C : Finset ι := insert i (insert j S)
    have hiC : i ∈ C := Finset.mem_insert_self i _
    have hjC : j ∈ C := Finset.mem_insert_of_mem (Finset.mem_insert_self j S)
    have hijS : i ∉ insert j S := by simp [hij, hiS]
    have hC_dep : ¬ LinearIndependent 𝕜 (fun r : ↥C ↦ F r.val) := by
      intro hC_li
      let w : ι → 𝕜 := fun l ↦ if l = i then -1 else if l = j then c else coeff l
      have hw_sum : ∑ r : ↥C, w r.val • F r.val = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach C (fun l ↦ w l • F l),
          Finset.sum_insert hijS, Finset.sum_insert hjS]
        have hwi : w i = -1 := ite_eq_left rfl
        have hwj : w j = c := by simp [w, hij.symm]
        have hwS : ∑ l ∈ S, w l • F l = ∑ l ∈ S, coeff l • F l :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hli' : l ≠ i := fun h ↦ hiS (h ▸ hl)
            have hlj' : l ≠ j := fun h ↦ hjS (h ▸ hl)
            simp [w, hli', hlj']
        rw [hwi, hwj, hwS, neg_one_smul, ← hFi, neg_add_cancel]
      have hwi0 := Fintype.linearIndependent_iff.mp hC_li (fun r ↦ w r.val) hw_sum ⟨i, hiC⟩
      simp [w] at hwi0
    refine ⟨C, ⟨hC_dep, fun D hDC ↦ ?_⟩, hiC, hjC⟩
    by_contra hD_dep
    obtain ⟨C', hC'D, hC'⟩ := exists_isCircuit_subset hD_dep
    have hC'C : C' ⊆ C := hC'D.trans hDC.subset
    have hiC' : i ∈ C' := by
      by_contra hiC'
      have hsub : C' ⊆ insert j S := fun l hl ↦ by
        rcases Finset.mem_insert.mp (hC'C hl) with rfl | hmem
        · exact False.elim (hiC' hl)
        · exact hmem
      exact hC'.1 (linearIndependent_subset_finset hsub hli)
    obtain ⟨u, hu_ne, _, hu_sum⟩ := hC'.exists_relation
    have hui : u i ≠ 0 := hu_ne i hiC'
    have hsub_erase : C'.erase i ⊆ insert j S := fun l hl ↦ by
      obtain ⟨hli', hlC'⟩ := Finset.mem_erase.mp hl
      rcases Finset.mem_insert.mp (hC'C hlC') with rfl | hmem
      · exact False.elim (hli' rfl)
      · exact hmem
    have hFi_u : F i = ∑ l ∈ C'.erase i, (-(u i)⁻¹ * u l) • F l := by
      have hsplit := Finset.add_sum_erase C' (fun l ↦ u l • F l) hiC'
      rw [hu_sum] at hsplit
      have h1 : u i • F i = -∑ l ∈ C'.erase i, u l • F l := eq_neg_of_add_eq_zero_left hsplit
      have h2 := congrArg ((u i)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hui, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, ← neg_smul, neg_mul]
    let g₁ : ι → 𝕜 := fun l ↦ if l = j then c else coeff l
    let g₂ : ι → 𝕜 := fun l ↦ if l ∈ C'.erase i then -(u i)⁻¹ * u l else 0
    have hg₁ : F i = ∑ l ∈ insert j S, g₁ l • F l := by
      rw [Finset.sum_insert hjS, show g₁ j = c from ite_eq_left rfl, hFi]
      congr 1
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlj : l ≠ j := fun h ↦ hjS (h ▸ hl)
      rw [show g₁ l = coeff l from ite_eq_right hlj]
    have hg₂ : F i = ∑ l ∈ insert j S, g₂ l • F l := by
      rw [hFi_u, ← Finset.sum_subset hsub_erase]
      · refine Finset.sum_congr rfl fun l hl ↦ by
          rw [show g₂ l = -(u i)⁻¹ * u l from ite_eq_left hl]
      · intro l _ hl_not
        rw [show g₂ l = 0 from ite_eq_right hl_not, zero_smul]
    have hdiff : ∑ r : ↥(insert j S), (g₁ r.val - g₂ r.val) • F r.val = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (insert j S) (fun l ↦ (g₁ l - g₂ l) • F l)]
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hg₁, ← hg₂, sub_self]
    have hall_eq := Fintype.linearIndependent_iff.mp hli (fun r ↦ g₁ r.val - g₂ r.val) hdiff
    have hsupp : insert j S ⊆ C'.erase i := fun l hl ↦ by
      by_contra hl_not
      have heq : g₁ l - g₂ l = 0 := hall_eq ⟨l, hl⟩
      have hg₂0 : g₂ l = 0 := ite_eq_right hl_not
      rw [hg₂0, sub_zero] at heq
      rcases Finset.mem_insert.mp hl with rfl | hlS
      · exact hc (by simpa [g₁] using heq)
      · have hlj : l ≠ j := fun h ↦ hjS (h ▸ hlS)
        exact hcoeff l hlS (by simpa [g₁, hlj] using heq)
    have hCC' : C ⊆ C' := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact hiC'
      · exact Finset.erase_subset i C' (hsupp hl')
    exact hDC.not_subset (hCC'.trans hC'D)
  · obtain ⟨w, hw_ne, _, hw_sum⟩ := hC.exists_relation
    let S : Finset ι := (C.erase i).erase j
    have hj_er : j ∈ C.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjC⟩
    have hins : insert j S = C.erase i := Finset.insert_erase hj_er
    have hiS : i ∉ S := fun hiS ↦ (Finset.mem_erase.mp (Finset.erase_subset j _ hiS)).1 rfl
    have hjS : j ∉ S := Finset.notMem_erase j _
    have hwi : w i ≠ 0 := hw_ne i hiC
    have hwj : w j ≠ 0 := hw_ne j hjC
    refine ⟨S, -(w i)⁻¹ * w j, fun l ↦ -(w i)⁻¹ * w l, hiS, hjS,
      mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hwi)) hwj,
      fun l hl ↦ mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hwi))
        (hw_ne l (Finset.erase_subset i C (Finset.erase_subset j _ hl))), ?_, ?_⟩
    · exact linearIndependent_subset_finset hins.subset
        (hC.2 (C.erase i) (Finset.erase_ssubset hiC))
    · have hsplit1 := Finset.add_sum_erase C (fun l ↦ w l • F l) hiC
      have hsplit2 := Finset.add_sum_erase (C.erase i) (fun l ↦ w l • F l) hj_er
      rw [hw_sum] at hsplit1
      have h1 : w i • F i = -(w j • F j + ∑ l ∈ S, w l • F l) := by
        have h1' : w i • F i = -∑ l ∈ C.erase i, w l • F l := eq_neg_of_add_eq_zero_left hsplit1
        rw [h1', ← hsplit2]
      have h2 := congrArg ((w i)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hwi, smul_neg, smul_add, neg_add, Finset.smul_sum,
        ← Finset.sum_neg_distrib] at h2
      rw [h2]
      congr 1
      · rw [smul_smul, ← neg_smul, neg_mul]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only
        rw [smul_smul, ← neg_smul, neg_mul]

private lemma strong_circuit_elimination {F : ι → E} {C₁ C₂ : Finset ι}
    (hC₁ : IsCircuit 𝕜 F C₁) (hC₂ : IsCircuit 𝕜 F C₂) {e f : ι}
    (he₁ : e ∈ C₁) (he₂ : e ∈ C₂) (hf₁ : f ∈ C₁) (hf₂ : f ∉ C₂) :
    ∃ C₃ ⊆ (C₁ ∪ C₂).erase e, IsCircuit 𝕜 F C₃ ∧ f ∈ C₃ := by
  induction hcard : (C₁ ∪ C₂).card using Nat.strong_induction_on generalizing C₁ C₂ e f with
  | _ n ih =>
    obtain ⟨w₁, hw₁_ne, hw₁_out, hw₁_sum⟩ := hC₁.exists_relation
    obtain ⟨w₂, hw₂_ne, hw₂_out, hw₂_sum⟩ := hC₂.exists_relation
    let U : Finset ι := (C₁ ∪ C₂).erase e
    have hef : f ≠ e := fun h ↦ hf₂ (h ▸ he₂)
    have hfU : f ∈ U := Finset.mem_erase.mpr ⟨hef, Finset.mem_union_left C₂ hf₁⟩
    have hU_dep : ¬ LinearIndependent 𝕜 (fun r : ↥U ↦ F r.val) := by
      intro hU_li
      let w : ι → 𝕜 := fun l ↦ w₂ e * w₁ l - w₁ e * w₂ l
      have hw₁_U : ∑ l ∈ C₁ ∪ C₂, w₁ l • F l = 0 := by
        rw [← Finset.sum_subset Finset.subset_union_left
          (fun l _ hl ↦ by rw [hw₁_out l hl, zero_smul]), hw₁_sum]
      have hw₂_U : ∑ l ∈ C₁ ∪ C₂, w₂ l • F l = 0 := by
        rw [← Finset.sum_subset Finset.subset_union_right
          (fun l _ hl ↦ by rw [hw₂_out l hl, zero_smul]), hw₂_sum]
      have hwe : w e = 0 := by simp [w, mul_comm]
      have hw_sum : ∑ r : ↥U, w r.val • F r.val = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach U (fun l ↦ w l • F l)]
        change ∑ l ∈ (C₁ ∪ C₂).erase e, w l • F l = 0
        have hsplit := Finset.add_sum_erase (C₁ ∪ C₂) (fun l ↦ w l • F l)
          (Finset.mem_union_left C₂ he₁)
        rw [hwe, zero_smul, zero_add] at hsplit
        rw [hsplit]
        simp_rw [w, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hw₁_U, hw₂_U,
          smul_zero, sub_self]
      have hwf0 := Fintype.linearIndependent_iff.mp hU_li (fun r ↦ w r.val) hw_sum ⟨f, hfU⟩
      have hwf_ne : w f ≠ 0 := by
        simp only [w, hw₂_out f hf₂, mul_zero, sub_zero]
        exact mul_ne_zero (hw₂_ne e he₂) (hw₁_ne f hf₁)
      exact hwf_ne hwf0
    obtain ⟨C₀, hC₀U, hC₀⟩ := exists_isCircuit_subset hU_dep
    by_cases hfC₀ : f ∈ C₀
    · exact ⟨C₀, hC₀U, hC₀, hfC₀⟩
    · have heC₀ : e ∉ C₀ := fun he ↦ (Finset.mem_erase.mp (hC₀U he)).1 rfl
      have hnot_sub₁ : ¬ C₀ ⊆ C₁ := fun hsub ↦ by
        have hss : C₀ ⊂ C₁ := ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ heC₀ (h ▸ he₁)⟩
        exact hC₀.1 (hC₁.2 C₀ hss)
      obtain ⟨g, hgC₀, hgC₁⟩ := Finset.not_subset.mp hnot_sub₁
      have hgC₂ : g ∈ C₂ := by
        rcases Finset.mem_union.mp (Finset.erase_subset e _ (hC₀U hgC₀)) with hg1 | hg2
        · exact False.elim (hgC₁ hg1)
        · exact hg2
      have hlt₁ : (C₂ ∪ C₀).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · exact Finset.union_subset Finset.subset_union_right
            (hC₀U.trans (Finset.erase_subset e _))
        · intro heq
          have hf_mem : f ∈ C₂ ∪ C₀ := heq ▸ Finset.mem_union_left C₂ hf₁
          rcases Finset.mem_union.mp hf_mem with hf2 | hf0
          · exact hf₂ hf2
          · exact hfC₀ hf0
      obtain ⟨C₂', hC₂'sub, hC₂', heC₂'⟩ :=
        ih (C₂ ∪ C₀).card hlt₁ hC₂ hC₀ hgC₂ hgC₀ he₂ heC₀ rfl
      have hfC₂' : f ∉ C₂' := fun hf' ↦ by
        rcases Finset.mem_union.mp (Finset.erase_subset g _ (hC₂'sub hf')) with hf2 | hf0
        · exact hf₂ hf2
        · exact hfC₀ hf0
      have hlt₂ : (C₁ ∪ C₂').card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · refine Finset.union_subset Finset.subset_union_left ?_
          exact hC₂'sub.trans ((Finset.erase_subset g _).trans
            (Finset.union_subset Finset.subset_union_right
              (hC₀U.trans (Finset.erase_subset e _))))
        · intro heq
          have hg_mem : g ∈ C₁ ∪ C₂' := heq ▸ Finset.mem_union_right C₁ hgC₂
          rcases Finset.mem_union.mp hg_mem with hg1 | hg2'
          · exact hgC₁ hg1
          · exact (Finset.mem_erase.mp (hC₂'sub hg2')).1 rfl
      obtain ⟨C₃, hC₃sub, hC₃, hfC₃⟩ :=
        ih (C₁ ∪ C₂').card hlt₂ hC₁ hC₂' he₁ heC₂' hf₁ hfC₂' rfl
      refine ⟨C₃, hC₃sub.trans (Finset.erase_subset_erase e ?_), hC₃, hfC₃⟩
      exact Finset.union_subset Finset.subset_union_left
        (hC₂'sub.trans ((Finset.erase_subset g _).trans
          (Finset.union_subset Finset.subset_union_right
            (hC₀U.trans (Finset.erase_subset e _)))))

private lemma exists_isCircuit_trans {F : ι → E} {C₁ C₂ : Finset ι}
    (hC₁ : IsCircuit 𝕜 F C₁) (hC₂ : IsCircuit 𝕜 F C₂) {i k : ι}
    (hi : i ∈ C₁) (hk : k ∈ C₂) (hinter : (C₁ ∩ C₂).Nonempty) :
    ∃ C ⊆ C₁ ∪ C₂, IsCircuit 𝕜 F C ∧ i ∈ C ∧ k ∈ C := by
  induction hcard : (C₁ ∪ C₂).card using Nat.strong_induction_on generalizing C₁ C₂ with
  | _ n ih =>
    by_cases hi₂ : i ∈ C₂
    · exact ⟨C₂, Finset.subset_union_right, hC₂, hi₂, hk⟩
    by_cases hk₁ : k ∈ C₁
    · exact ⟨C₁, Finset.subset_union_left, hC₁, hi, hk₁⟩
    obtain ⟨j, hj⟩ := hinter
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_inter.mp hj
    obtain ⟨C₃, hC₃sub, hC₃, hi₃⟩ := strong_circuit_elimination hC₁ hC₂ hj₁ hj₂ hi hi₂
    have hUcomm : C₂ ∪ C₁ = C₁ ∪ C₂ := Finset.union_comm C₂ C₁
    obtain ⟨C₄, hC₄sub', hC₄, hk₄⟩ := strong_circuit_elimination hC₂ hC₁ hj₂ hj₁ hk hk₁
    have hC₄sub : C₄ ⊆ (C₁ ∪ C₂).erase j := hUcomm ▸ hC₄sub'
    by_cases hinter₃₄ : (C₃ ∩ C₄).Nonempty
    · have hsub₃₄ : C₃ ∪ C₄ ⊆ C₁ ∪ C₂ :=
        (Finset.union_subset hC₃sub hC₄sub).trans (Finset.erase_subset j _)
      have hlt₃₄ : (C₃ ∪ C₄).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub₃₄, fun heq ↦ ?_⟩)
        have hj_mem : j ∈ C₃ ∪ C₄ := heq ▸ Finset.mem_union_left C₂ hj₁
        exact (Finset.mem_erase.mp (Finset.union_subset hC₃sub hC₄sub hj_mem)).1 rfl
      obtain ⟨C, hCsub, hC, hiC, hkC⟩ := ih (C₃ ∪ C₄).card hlt₃₄ hC₃ hC₄ hi₃ hk₄ hinter₃₄ rfl
      exact ⟨C, hCsub.trans hsub₃₄, hC, hiC, hkC⟩
    · have hj₃ : j ∉ C₃ := fun hj' ↦ (Finset.mem_erase.mp (hC₃sub hj')).1 rfl
      have hnot₃₁ : ¬ C₃ ⊆ C₁ := fun hsub ↦
        hC₃.1 (hC₁.2 C₃ (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hj₃ (h ▸ hj₁)⟩))
      obtain ⟨m, hm₃, hm₁⟩ := Finset.not_subset.mp hnot₃₁
      have hm₂ : m ∈ C₂ := by
        rcases Finset.mem_union.mp (Finset.erase_subset j _ (hC₃sub hm₃)) with hm1 | hm2
        · exact False.elim (hm₁ hm1)
        · exact hm2
      have hinter₃₂ : (C₃ ∩ C₂).Nonempty := ⟨m, Finset.mem_inter.mpr ⟨hm₃, hm₂⟩⟩
      have hj₄ : j ∉ C₄ := fun hj' ↦ (Finset.mem_erase.mp (hC₄sub hj')).1 rfl
      have hnot₄₂ : ¬ C₄ ⊆ C₂ := fun hsub ↦
        hC₄.1 (hC₂.2 C₄ (ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hj₄ (h ▸ hj₂)⟩))
      obtain ⟨a, ha₄, ha₂⟩ := Finset.not_subset.mp hnot₄₂
      have ha₁ : a ∈ C₁ := by
        rcases Finset.mem_union.mp (Finset.erase_subset j _ (hC₄sub ha₄)) with ha1 | ha2
        · exact ha1
        · exact False.elim (ha₂ ha2)
      have ha₃ : a ∉ C₃ := fun ha₃ ↦ hinter₃₄ ⟨a, Finset.mem_inter.mpr ⟨ha₃, ha₄⟩⟩
      have hsub₃₂ : C₃ ∪ C₂ ⊆ C₁ ∪ C₂ :=
        Finset.union_subset (hC₃sub.trans (Finset.erase_subset j _)) Finset.subset_union_right
      have hlt₃₂ : (C₃ ∪ C₂).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub₃₂, fun heq ↦ ?_⟩)
        have ha_mem : a ∈ C₃ ∪ C₂ := heq ▸ Finset.mem_union_left C₂ ha₁
        rcases Finset.mem_union.mp ha_mem with ha3 | ha2
        · exact ha₃ ha3
        · exact ha₂ ha2
      obtain ⟨C, hCsub, hC, hiC, hkC⟩ := ih (C₃ ∪ C₂).card hlt₃₂ hC₃ hC₂ hi₃ hk hinter₃₂ rfl
      exact ⟨C, hCsub.trans hsub₃₂, hC, hiC, hkC⟩

/-- Symmetry of pairwise linear connectedness. -/
theorem IsLinearlyConnectedPair.symm {F : ι → E} {i j : ι}
    (h : IsLinearlyConnectedPair 𝕜 F i j) : IsLinearlyConnectedPair 𝕜 F j i := by
  rcases eq_or_ne i j with rfl | hij
  · exact h
  · obtain ⟨C, hC, hiC, hjC⟩ := (isLinearlyConnectedPair_iff_exists_isCircuit hij).mp h
    exact (isLinearlyConnectedPair_iff_exists_isCircuit hij.symm).mpr ⟨C, hC, hjC, hiC⟩

/-- Transitivity of pairwise linear connectedness. -/
theorem IsLinearlyConnectedPair.trans {F : ι → E} {i j k : ι}
    (hij : IsLinearlyConnectedPair 𝕜 F i j) (hjk : IsLinearlyConnectedPair 𝕜 F j k) :
    IsLinearlyConnectedPair 𝕜 F i k := by
  rcases eq_or_ne i j with rfl | hne_ij
  · exact hjk
  rcases eq_or_ne j k with rfl | hne_jk
  · exact hij
  rcases eq_or_ne i k with rfl | hne_ik
  · exact isLinearlyConnectedPair_self_iff.mpr hij.ne_zero_left
  obtain ⟨C₁, hC₁, hi₁, hj₁⟩ := (isLinearlyConnectedPair_iff_exists_isCircuit hne_ij).mp hij
  obtain ⟨C₂, hC₂, hj₂, hk₂⟩ := (isLinearlyConnectedPair_iff_exists_isCircuit hne_jk).mp hjk
  obtain ⟨C, _, hC, hiC, hkC⟩ :=
    exists_isCircuit_trans hC₁ hC₂ hi₁ hk₂ ⟨j, Finset.mem_inter.mpr ⟨hj₁, hj₂⟩⟩
  exact (isLinearlyConnectedPair_iff_exists_isCircuit hne_ik).mpr ⟨C, hC, hiC, hkC⟩

private lemma IsLinearlyConnectedPair.of_comp_equiv (σ : ι' ≃ ι) {F : ι → E} {i j : ι'}
    (h : IsLinearlyConnectedPair 𝕜 (F ∘ σ) i j) :
    IsLinearlyConnectedPair 𝕜 F (σ i) (σ j) := by
  obtain ⟨S, c, coeff, hiS, hjS, hc, hcoeff, hli, hFi⟩ := h
  let S' : Finset ι := S.map σ.toEmbedding
  refine ⟨S', c, coeff ∘ σ.symm, by simp [S', hiS], by simp [S', hjS], hc, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨r, hr, hrl⟩ := Finset.mem_map.mp hl
    have : σ.symm l = r := by simpa using congrArg σ.symm hrl.symm
    simpa [this] using hcoeff r hr
  · let e : ↥(insert (σ j) S') ≃ ↥(insert j S) :=
      { toFun := fun r ↦ ⟨σ.symm r.val, by
          rcases Finset.mem_insert.mp r.property with hr | hr
          · exact Finset.mem_insert.mpr (Or.inl (by simp [hr]))
          · obtain ⟨a, ha, ha_eq⟩ := Finset.mem_map.mp hr
            have : σ.symm r.val = a := by simpa using congrArg σ.symm ha_eq.symm
            exact Finset.mem_insert.mpr (Or.inr (this ▸ ha))⟩
        invFun := fun r ↦ ⟨σ r.val, by
          rcases Finset.mem_insert.mp r.property with hr | hr
          · exact Finset.mem_insert.mpr (Or.inl (congrArg σ hr))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_map_of_mem σ.toEmbedding hr))⟩
        left_inv := fun r ↦ Subtype.ext (σ.apply_symm_apply r.val)
        right_inv := fun r ↦ Subtype.ext (σ.symm_apply_apply r.val) }
    have hcomp : (fun r : ↥(insert (σ j) S') ↦ F r.val) =
        (fun r : ↥(insert j S) ↦ (F ∘ σ) r.val) ∘ e := by
      ext r; simp [e]
    rw [hcomp]
    exact hli.comp e e.injective
  · simpa [S', Finset.sum_map] using hFi

/-- Pairwise linear connectedness is invariant under reindexing along an equivalence `σ : ι' ≃ ι`.
-/
theorem isLinearlyConnectedPair_comp_equiv_iff (σ : ι' ≃ ι) {F : ι → E} {i j : ι'} :
    IsLinearlyConnectedPair 𝕜 (F ∘ σ) i j ↔ IsLinearlyConnectedPair 𝕜 F (σ i) (σ j) := by
  refine ⟨IsLinearlyConnectedPair.of_comp_equiv σ, fun h ↦ ?_⟩
  have h' : IsLinearlyConnectedPair 𝕜 ((F ∘ σ) ∘ σ.symm) (σ i) (σ j) := by
    convert h using 2
    ext x
    simp
  simpa using h'.of_comp_equiv σ.symm

/-- Injective linear maps preserve pairwise linear connectedness. -/
theorem IsLinearlyConnectedPair.map_injective {T : E →ₗ[𝕜] E'} (hT : Function.Injective T)
    {F : ι → E} {i j : ι} (h : IsLinearlyConnectedPair 𝕜 F i j) :
    IsLinearlyConnectedPair 𝕜 (fun l ↦ T (F l)) i j := by
  obtain ⟨S, c, coeff, hiS, hjS, hc, hcoeff, hli, hFi⟩ := h
  refine ⟨S, c, coeff, hiS, hjS, hc, hcoeff, ?_, ?_⟩
  · exact (LinearMap.linearIndependent_iff T (LinearMap.ker_eq_bot.mpr hT)).mpr hli
  · simpa [map_add, map_smul, map_sum] using congrArg T hFi

/-- Pairwise linear connectedness is invariant under injective linear maps. -/
theorem isLinearlyConnectedPair_map_injective_iff {T : E →ₗ[𝕜] E'} (hT : Function.Injective T)
    {F : ι → E} {i j : ι} :
    IsLinearlyConnectedPair 𝕜 (fun l ↦ T (F l)) i j ↔ IsLinearlyConnectedPair 𝕜 F i j := by
  refine ⟨fun h ↦ ?_, IsLinearlyConnectedPair.map_injective hT⟩
  obtain ⟨S, c, coeff, hiS, hjS, hc, hcoeff, hli, hFi⟩ := h
  refine ⟨S, c, coeff, hiS, hjS, hc, hcoeff, ?_, ?_⟩
  · exact (LinearMap.linearIndependent_iff T (LinearMap.ker_eq_bot.mpr hT)).mp hli
  · apply hT
    simpa [map_add, map_smul, map_sum] using hFi

/-- Linear equivalences preserve pairwise linear connectedness. -/
theorem IsLinearlyConnectedPair.map_linearEquiv (L : E ≃ₗ[𝕜] E') {F : ι → E} {i j : ι}
    (h : IsLinearlyConnectedPair 𝕜 F i j) :
    IsLinearlyConnectedPair 𝕜 (fun l ↦ L (F l)) i j :=
  h.map_injective L.injective

/-- Pairwise linear connectedness is invariant under linear equivalences. -/
theorem isLinearlyConnectedPair_map_linearEquiv_iff (L : E ≃ₗ[𝕜] E') {F : ι → E} {i j : ι} :
    IsLinearlyConnectedPair 𝕜 (fun l ↦ L (F l)) i j ↔ IsLinearlyConnectedPair 𝕜 F i j :=
  isLinearlyConnectedPair_map_injective_iff L.injective

variable (𝕜) in
/-- A family `F : ι → E` is linearly connected over `𝕜` if every pair of indices `(i, j)` in `ι`
is linearly connected with respect to `F`. -/
@[expose]
def IsLinearlyConnected (F : ι → E) : Prop :=
  ∀ i j : ι, IsLinearlyConnectedPair 𝕜 F i j

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsLinearlyConnected`. -/
theorem isLinearlyConnected_def (F : ι → E) :
    IsLinearlyConnected 𝕜 F = ∀ i j : ι, IsLinearlyConnectedPair 𝕜 F i j := rfl

/-- Characterization of `FiniteFrame.IsLinearlyConnected`. -/
@[simp, grind =]
theorem isLinearlyConnected_iff {F : ι → E} :
    IsLinearlyConnected 𝕜 F ↔ ∀ i j : ι, IsLinearlyConnectedPair 𝕜 F i j := Iff.rfl

/-- Every vector in a linearly connected family is nonzero. -/
theorem IsLinearlyConnected.ne_zero {F : ι → E} (h : IsLinearlyConnected 𝕜 F) (i : ι) :
    F i ≠ 0 :=
  isLinearlyConnectedPair_self_iff.mp (h i i)

/-- Global linear connectedness is invariant under reindexing along an equivalence `σ : ι' ≃ ι`.
-/
theorem isLinearlyConnected_comp_equiv_iff (σ : ι' ≃ ι) {F : ι → E} :
    IsLinearlyConnected 𝕜 (F ∘ σ) ↔ IsLinearlyConnected 𝕜 F := by
  refine ⟨fun h i j ↦ ?_,
    fun h i j ↦ (isLinearlyConnectedPair_comp_equiv_iff σ).mpr (h (σ i) (σ j))⟩
  simpa using (isLinearlyConnectedPair_comp_equiv_iff σ).mp (h (σ.symm i) (σ.symm j))

/-- Injective linear maps preserve global linear connectedness. -/
theorem IsLinearlyConnected.map_injective {T : E →ₗ[𝕜] E'} (hT : Function.Injective T)
    {F : ι → E} (h : IsLinearlyConnected 𝕜 F) :
    IsLinearlyConnected 𝕜 (fun l ↦ T (F l)) :=
  fun i j ↦ (h i j).map_injective hT

/-- Global linear connectedness is invariant under injective linear maps. -/
theorem isLinearlyConnected_map_injective_iff {T : E →ₗ[𝕜] E'} (hT : Function.Injective T)
    {F : ι → E} :
    IsLinearlyConnected 𝕜 (fun l ↦ T (F l)) ↔ IsLinearlyConnected 𝕜 F :=
  forall₂_congr fun _ _ ↦ isLinearlyConnectedPair_map_injective_iff hT

/-- Linear equivalences preserve global linear connectedness. -/
theorem IsLinearlyConnected.map_linearEquiv (L : E ≃ₗ[𝕜] E') {F : ι → E}
    (h : IsLinearlyConnected 𝕜 F) :
    IsLinearlyConnected 𝕜 (fun l ↦ L (F l)) :=
  h.map_injective L.injective

/-- Global linear connectedness is invariant under linear equivalences. -/
theorem isLinearlyConnected_map_linearEquiv_iff (L : E ≃ₗ[𝕜] E') {F : ι → E} :
    IsLinearlyConnected 𝕜 (fun l ↦ L (F l)) ↔ IsLinearlyConnected 𝕜 F :=
  isLinearlyConnected_map_injective_iff L.injective

end LinearConnectedness

/-! ### Linearly Connected Direct-Sum Decompositions and Component Projections -/

section Decomposition

/-- Decomposition of a finite family `F : ι → E` into nonempty pairwise-disjoint linearly
connected sub-families whose spans form an internal direct sum of `E`. -/
structure LinearlyConnectedDecomp (𝕜 : Type*) (κ : Type*) [RCLike 𝕜]
    {E ι : Type*} [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (F : ι → E) where
  /-- Indexing family of finite parts partitioning `ι`. -/
  part : κ → Finset ι
  /-- Every part in the decomposition is nonempty. -/
  part_nonempty : ∀ j : κ, (part j).Nonempty
  /-- Distinct parts are disjoint. -/
  pairwiseDisjoint : (Set.univ : Set κ).PairwiseDisjoint part
  /-- The parts cover `Finset.univ : Finset ι`. -/
  biUnion_part : Finset.univ.biUnion part = Finset.univ
  /-- Each restricted sub-family is linearly connected. -/
  isLinearlyConnected_part : ∀ j : κ, IsLinearlyConnected 𝕜 (fun i : ↥(part j) ↦ F i.val)
  /-- The component subspaces `span (F '' part j)` form an internal direct sum of `E`. -/
  isInternal : DirectSum.IsInternal (fun j : κ ↦ Submodule.span 𝕜 (F '' (part j : Set ι)))

namespace LinearlyConnectedDecomp

section ModuleAPI

variable {𝕜 κ E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {F : ι → E}

/-- The `j`-th component subspace `span 𝕜 (F '' part j)` of a linearly connected decomposition. -/
@[expose]
def subspace (D : LinearlyConnectedDecomp 𝕜 κ F) (j : κ) : Submodule 𝕜 E :=
  Submodule.span 𝕜 (F '' (D.part j : Set ι))

/-- Definitional equation for `LinearlyConnectedDecomp.subspace`. -/
theorem subspace_def (D : LinearlyConnectedDecomp 𝕜 κ F) (j : κ) :
    D.subspace j = Submodule.span 𝕜 (F '' (D.part j : Set ι)) := rfl

/-- Every vector indexed by `i ∈ D.part j` belongs to `D.subspace j`. -/
theorem mem_subspace_of_mem_part (D : LinearlyConnectedDecomp 𝕜 κ F) {i : ι} {j : κ}
    (hi : i ∈ D.part j) : F i ∈ D.subspace j :=
  Submodule.subset_span ⟨i, hi, rfl⟩

/-- Every index `i : ι` belongs to a unique part `D.part j` of the decomposition. -/
theorem existsUnique_part (D : LinearlyConnectedDecomp 𝕜 κ F) (i : ι) :
    ∃! j : κ, i ∈ D.part j := by
  have hi : i ∈ Finset.univ.biUnion D.part := by
    rw [D.biUnion_part]
    exact Finset.mem_univ i
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_contra hkj
  have hdisj := D.pairwiseDisjoint (Set.mem_univ k) (Set.mem_univ j) hkj
  exact Finset.disjoint_left.mp hdisj hk hj

/-- The unique component index `j : κ` whose part `D.part j` contains `i`. -/
def indexOf (D : LinearlyConnectedDecomp 𝕜 κ F) (i : ι) : κ :=
  (D.existsUnique_part i).choose

/-- Every index `i` belongs to `D.part (D.indexOf i)`. -/
@[simp]
theorem mem_part_indexOf (D : LinearlyConnectedDecomp 𝕜 κ F) (i : ι) :
    i ∈ D.part (D.indexOf i) :=
  (D.existsUnique_part i).choose_spec.1

/-- `D.indexOf i = j` holds if and only if `i ∈ D.part j`. -/
theorem indexOf_eq_iff (D : LinearlyConnectedDecomp 𝕜 κ F) {i : ι} {j : κ} :
    D.indexOf i = j ↔ i ∈ D.part j :=
  ⟨fun h ↦ h ▸ D.mem_part_indexOf i, fun hj ↦ ((D.existsUnique_part i).choose_spec.2 j hj).symm⟩

/-- Splitting a finite sum over `ι` along the disjoint parts `D.part j`. -/
theorem sum_eq_sum_part {M : Type*} [AddCommMonoid M]
    (D : LinearlyConnectedDecomp 𝕜 κ F) (g : ι → M) :
    (∑ i : ι, g i) = ∑ j : κ, ∑ i ∈ D.part j, g i := by
  rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦
    D.pairwiseDisjoint (Set.mem_univ j₁) (Set.mem_univ j₂) hne), D.biUnion_part]

/-- Splitting a finite sum over `ι` into subtype sums over `D.part j`. -/
theorem sum_eq_sum_part_coe {M : Type*} [AddCommMonoid M]
    (D : LinearlyConnectedDecomp 𝕜 κ F) (g : ι → M) :
    (∑ i : ι, g i) = ∑ j : κ, ∑ i : ↥(D.part j), g i.val := by
  rw [D.sum_eq_sum_part]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.univ_eq_attach, Finset.sum_attach (D.part j) g]

end ModuleAPI

section ProjectionAPI

variable {𝕜 κ E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {F : ι → E}

/-- Continuous linear direct-sum projection from `E` onto the `j`-th component subspace
`D.subspace j` along `⨆ k ≠ j, D.subspace k`. -/
def componentCLM (D : LinearlyConnectedDecomp 𝕜 κ F) (j : κ) : E →L[𝕜] D.subspace j :=
  (TauCeti.internalProjection (Q := D.subspace) D.isInternal.submodule_iSupIndep
    D.isInternal.submodule_iSup_eq_top j).toContinuousLinearMap

/-- The direct-sum component projections of `D` reconstruct every vector `x : E`. -/
@[simp]
theorem sum_coe_componentCLM (D : LinearlyConnectedDecomp 𝕜 κ F) (x : E) :
    ∑ j : κ, (D.componentCLM j x : E) = x :=
  TauCeti.sum_coe_internalProjection (Q := D.subspace) D.isInternal.submodule_iSupIndep
    D.isInternal.submodule_iSup_eq_top x

/-- The direct-sum component projections of `D` composed with `subtypeL` sum to the identity. -/
theorem sum_subtypeL_componentCLM (D : LinearlyConnectedDecomp 𝕜 κ F) (x : E) :
    ∑ j : κ, (D.subspace j).subtypeL (D.componentCLM j x) = x :=
  D.sum_coe_componentCLM x

/-- `D.componentCLM j` acts as the identity on coerced elements of `D.subspace j`. -/
@[simp]
theorem componentCLM_coe_same (D : LinearlyConnectedDecomp 𝕜 κ F) (j : κ)
    (y : D.subspace j) :
    D.componentCLM j (y : E) = y :=
  TauCeti.internalProjection_apply (Q := D.subspace) D.isInternal.submodule_iSupIndep
    D.isInternal.submodule_iSup_eq_top y

/-- `D.componentCLM j` acts as the identity on `(D.subspace j).subtypeL y`. -/
theorem componentCLM_subtypeL_same (D : LinearlyConnectedDecomp 𝕜 κ F) (j : κ)
    (y : D.subspace j) :
    D.componentCLM j ((D.subspace j).subtypeL y) = y :=
  D.componentCLM_coe_same j y

/-- `D.componentCLM j` vanishes on coerced elements of `D.subspace k` for `j ≠ k`. -/
@[simp]
theorem componentCLM_coe_of_ne (D : LinearlyConnectedDecomp 𝕜 κ F) {j k : κ}
    (hjk : j ≠ k) (y : D.subspace k) :
    D.componentCLM j (y : E) = 0 :=
  TauCeti.internalProjection_apply_of_ne (Q := D.subspace) D.isInternal.submodule_iSupIndep
    D.isInternal.submodule_iSup_eq_top hjk.symm y

/-- `D.componentCLM j` vanishes on `(D.subspace k).subtypeL y` for `j ≠ k`. -/
theorem componentCLM_subtypeL_of_ne (D : LinearlyConnectedDecomp 𝕜 κ F) {j k : κ}
    (hjk : j ≠ k) (y : D.subspace k) :
    D.componentCLM j ((D.subspace k).subtypeL y) = 0 :=
  D.componentCLM_coe_of_ne hjk y

/-- Evaluating `D.componentCLM j` on a vector `x ∈ D.subspace j` returns `⟨x, hx⟩`. -/
theorem componentCLM_apply_mem (D : LinearlyConnectedDecomp 𝕜 κ F) {j : κ} {x : E}
    (hx : x ∈ D.subspace j) :
    D.componentCLM j x = ⟨x, hx⟩ :=
  TauCeti.internalProjection_apply_of_mem (Q := D.subspace) D.isInternal.submodule_iSupIndep
    D.isInternal.submodule_iSup_eq_top hx

end ProjectionAPI

end LinearlyConnectedDecomp

/-! ### Canonical Existence of Linearly Connected Decompositions -/

section Existence

/-- **Pehlivan--Han--Mohapatra Linearly Connected Decomposition Theorem**: every finite spanning
family `F : ι → E` of nonzero vectors admits a decomposition into nonempty pairwise-disjoint
linearly connected sub-families whose spans form an internal direct sum of `E`. -/
theorem exists_linearlyConnectedDecomp_of_span_eq_top {𝕜 E ι : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hspan : Submodule.span 𝕜 (Set.range F) = ⊤) (hne : ∀ i : ι, F i ≠ 0) :
    ∃ J : ℕ, Nonempty (LinearlyConnectedDecomp 𝕜 (Fin J) F) := by
  classical
  let s : Setoid ι :=
    { r := IsLinearlyConnectedPair 𝕜 F
      iseqv :=
        { refl := fun i ↦ isLinearlyConnectedPair_self_iff.mpr (hne i)
          symm := IsLinearlyConnectedPair.symm
          trans := IsLinearlyConnectedPair.trans } }
  let J : ℕ := Fintype.card (Quotient s)
  let e : Fin J ≃ Quotient s := (Fintype.equivFin (Quotient s)).symm
  let part : Fin J → Finset ι := fun j ↦ Finset.univ.filter fun i : ι ↦ Quotient.mk s i = e j
  have hmem_part : ∀ {j : Fin J} {i : ι}, i ∈ part j ↔ Quotient.mk s i = e j := by
    simp [part]
  have hpart_nonempty : ∀ j : Fin J, (part j).Nonempty := fun j ↦ by
    obtain ⟨i, hi⟩ := Quotient.exists_rep (e j)
    exact ⟨i, hmem_part.mpr hi⟩
  have hdisj : (Set.univ : Set (Fin J)).PairwiseDisjoint part := fun j₁ _ j₂ _ hne_j ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne_j (e.injective ((hmem_part.mp hi₁).symm.trans (hmem_part.mp hi₂)))
  have hbiUnion : Finset.univ.biUnion part = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨e.symm (Quotient.mk s i), hmem_part.mpr (e.apply_symm_apply _).symm⟩
  have hconn : ∀ j : Fin J, IsLinearlyConnected 𝕜 (fun i : ↥(part j) ↦ F i.val) := fun j a b ↦ by
    rcases eq_or_ne a b with rfl | hab_ne
    · exact isLinearlyConnectedPair_self_iff.mpr (hne a.val)
    have ha_eq : Quotient.mk s a.val = e j := hmem_part.mp a.property
    have hb_eq : Quotient.mk s b.val = e j := hmem_part.mp b.property
    have hab : IsLinearlyConnectedPair 𝕜 F a.val b.val := Quotient.exact (ha_eq.trans hb_eq.symm)
    have hab_val : a.val ≠ b.val := fun h ↦ hab_ne (Subtype.ext h)
    obtain ⟨S, c, coeff, haS, hbS, hc, hcoeff, hli, hFa⟩ := hab
    have hS_part : ∀ l ∈ S, l ∈ part j := fun l hl ↦ by
      have hli_sub : IsLinearlyConnectedPair 𝕜 F a.val l := by
        let S₀ : Finset ι := insert b.val (S.erase l)
        have haS₀ : a.val ∉ S₀ := by
          simp only [S₀, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨hab_val, fun _ h ↦ haS h⟩
        have hlS₀ : l ∉ S₀ := by
          simp only [S₀, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          exact ⟨fun h ↦ hbS (h ▸ hl), fun h _ ↦ h rfl⟩
        have hins_eq : insert l S₀ = insert b.val S := by
          ext x
          simp only [S₀, Finset.mem_insert, Finset.mem_erase]
          by_cases hxl : x = l
          · subst hxl; simp [hl]
          · simp [hxl]
        refine ⟨S₀, coeff l, fun x ↦ if x = b.val then c else coeff x, haS₀, hlS₀,
          hcoeff l hl, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · simp [hc]
          · obtain ⟨_, hxS⟩ := Finset.mem_erase.mp hx'
            have hxb : x ≠ b.val := fun h ↦ hbS (h ▸ hxS)
            simp [hxb, hcoeff x hxS]
        · exact linearIndependent_subset_finset hins_eq.subset hli
        · have hb_not_er : b.val ∉ S.erase l := fun h ↦ hbS (Finset.erase_subset l S h)
          rw [Finset.sum_insert hb_not_er]
          dsimp only
          rw [ite_eq_left rfl]
          have hsum_er : ∑ x ∈ S.erase l, (if x = b.val then c else coeff x) • F x =
              ∑ x ∈ S.erase l, coeff x • F x :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hxb : x ≠ b.val := fun h ↦ hbS (h ▸ Finset.erase_subset l S hx)
              rw [ite_eq_right hxb]
          rw [hsum_er, hFa]
          have hsplit := Finset.add_sum_erase S (fun x ↦ coeff x • F x) hl
          rw [← hsplit]
          abel
      have hal : Quotient.mk s a.val = Quotient.mk s l := Quotient.sound hli_sub
      exact hmem_part.mpr (hal.symm.trans ha_eq)
    let S' : Finset ↥(part j) := (part j).attach.filter fun r ↦ r.val ∈ S
    have hmem_S' : ∀ r : ↥(part j), r ∈ S' ↔ r.val ∈ S := by simp [S']
    refine ⟨S', c, fun r ↦ coeff r.val, mt (hmem_S' a).mp haS, mt (hmem_S' b).mp hbS,
      hc, fun r hr ↦ hcoeff r.val ((hmem_S' r).mp hr), ?_, ?_⟩
    · refine hli.comp (fun r : ↥(insert b S') ↦ ⟨r.val.val, ?_⟩)
        (fun r₁ r₂ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      rcases Finset.mem_insert.mp r.property with hrb | hr
      · rw [hrb]
        exact Finset.mem_insert_self b.val S
      · exact Finset.mem_insert_of_mem ((hmem_S' r.val).mp hr)
    · change F a.val = c • F b.val + ∑ r ∈ S', coeff r.val • F r.val
      rw [hFa]
      congr 1
      refine (Finset.sum_bij (fun (r : ↥(part j)) _ ↦ r.val)
        (fun r hr ↦ (hmem_S' r).mp hr)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun l hl ↦ ⟨⟨l, hS_part l hl⟩, (hmem_S' ⟨l, hS_part l hl⟩).mpr hl, rfl⟩)
        (fun _ _ ↦ rfl)).symm
  let Q : Fin J → Submodule 𝕜 E := fun j ↦ Submodule.span 𝕜 (F '' (part j : Set ι))
  have hQ_top : ⨆ j : Fin J, Q j = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let j : Fin J := e.symm (Quotient.mk s i)
    have hi : i ∈ part j := hmem_part.mpr (e.apply_symm_apply _).symm
    exact Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨i, hi, rfl⟩)
  have hQ_zero : ∀ v : Fin J → E, (∀ j, v j ∈ Q j) → ∑ j : Fin J, v j = 0 → ∀ j, v j = 0 := by
    intro v hv hsum j₀
    by_contra hvj₀
    have hexT : ∀ j : Fin J, ∃ (T : Finset ι) (α : ι → 𝕜),
        T ⊆ part j ∧ LinearIndependent 𝕜 (fun r : ↥T ↦ F r.val) ∧
        (∀ l ∈ T, α l ≠ 0) ∧ v j = ∑ l ∈ T, α l • F l :=
      fun j ↦ exists_linIndep_repr_of_mem_span (hv j)
    choose T α hT_sub hT_li hα_ne hv_eq using hexT
    have hT_disj : (Set.univ : Set (Fin J)).PairwiseDisjoint T :=
      fun j₁ hj₁ j₂ hj₂ hne_j ↦ (hdisj hj₁ hj₂ hne_j).mono (hT_sub j₁) (hT_sub j₂)
    have hTj₀_ne : (T j₀).Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      exact hvj₀ (by simp [hv_eq j₀, h_emp])
    obtain ⟨i₀, hi₀⟩ := hTj₀_ne
    let U : Finset ι := Finset.univ.biUnion T
    let idx : ι → Fin J := fun i ↦ e.symm (Quotient.mk s i)
    have hidx : ∀ {j : Fin J} {i : ι}, i ∈ part j → idx i = j := fun {j i} hi ↦ by
      simp [idx, hmem_part.mp hi]
    let γ : ι → 𝕜 := fun i ↦ α (idx i) i
    have hU_dep : ¬ LinearIndependent 𝕜 (fun r : ↥U ↦ F r.val) := by
      intro hU_li
      have hγ_sum : ∑ r : ↥U, γ r.val • F r.val = 0 := by
        rw [Finset.univ_eq_attach, Finset.sum_attach U (fun i ↦ γ i • F i),
          Finset.sum_biUnion (fun j₁ _ j₂ _ hne_j ↦
            hT_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne_j)]
        have h1 : ∑ j : Fin J, ∑ i ∈ T j, γ i • F i = ∑ j : Fin J, v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hv_eq j]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [show γ i = α j i from congrFun (congrArg α (hidx (hT_sub j hi))) i]
        rw [h1, hsum]
      have hi₀U : i₀ ∈ U := Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hi₀⟩
      have hγ0 := Fintype.linearIndependent_iff.mp hU_li (fun r ↦ γ r.val) hγ_sum ⟨i₀, hi₀U⟩
      have hγ_eq : γ i₀ = α j₀ i₀ := congrFun (congrArg α (hidx (hT_sub j₀ hi₀))) i₀
      exact hα_ne j₀ i₀ hi₀ (hγ_eq ▸ hγ0)
    obtain ⟨C, hCU, hC⟩ := exists_isCircuit_subset hU_dep
    have hC_ne : C.Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty] at h_emp
      subst h_emp
      exact hC.1 linearIndependent_empty_type
    obtain ⟨a, haC⟩ := hC_ne
    obtain ⟨j₁, _, haT⟩ := Finset.mem_biUnion.mp (hCU haC)
    have hnot_sub : ¬ C ⊆ T j₁ := fun hsub ↦
      hC.1 (linearIndependent_subset_finset hsub (hT_li j₁))
    obtain ⟨b, hbC, hb_not⟩ := Finset.not_subset.mp hnot_sub
    obtain ⟨j₂, _, hbT⟩ := Finset.mem_biUnion.mp (hCU hbC)
    have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hb_not (h ▸ hbT)
    have hab_ne : a ≠ b := fun h ↦ hb_not (h ▸ haT)
    have hab_conn : IsLinearlyConnectedPair 𝕜 F a b :=
      (isLinearlyConnectedPair_iff_exists_isCircuit hab_ne).mpr ⟨C, hC, haC, hbC⟩
    have hq_eq : Quotient.mk s a = Quotient.mk s b := Quotient.sound hab_conn
    have hej₁ : Quotient.mk s a = e j₁ := hmem_part.mp (hT_sub j₁ haT)
    have hej₂ : Quotient.mk s b = e j₂ := hmem_part.mp (hT_sub j₂ hbT)
    exact hj₁₂ (e.injective (hej₁.symm.trans (hq_eq.trans hej₂)))
  have hQ_indep : iSupIndep Q := by
    rw [iSupIndep_def]
    intro j₀
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx₀, hx_rest⟩
    have hmem_sum : ∀ p : Submodule 𝕜 E,
        (∀ k ≠ j₀, Q k ≤ p) → x ∈ p := fun p hp ↦
      (iSup₂_le hp) hx_rest
    let S_sub : Submodule 𝕜 E :=
      { carrier := {z | ∃ u : Fin J → E, (∀ k, u k ∈ Q k) ∧ u j₀ = 0 ∧ z = ∑ k : Fin J, u k}
        add_mem' := by
          rintro _ _ ⟨u₁, hu₁, hu₁0, rfl⟩ ⟨u₂, hu₂, hu₂0, rfl⟩
          exact ⟨fun k ↦ u₁ k + u₂ k, fun k ↦ (Q k).add_mem (hu₁ k) (hu₂ k),
            by simp [hu₁0, hu₂0], Finset.sum_add_distrib.symm⟩
        zero_mem' := ⟨0, fun k ↦ (Q k).zero_mem, rfl, by simp⟩
        smul_mem' := by
          rintro c _ ⟨u, hu, hu0, rfl⟩
          exact ⟨fun k ↦ c • u k, fun k ↦ (Q k).smul_mem c (hu k),
            by simp [hu0], Finset.smul_sum⟩ }
    have hxS : x ∈ S_sub := by
      refine hmem_sum S_sub fun k hk y hy ↦ ?_
      refine ⟨fun m ↦ if m = k then y else 0, fun m ↦ ?_, ite_eq_right hk.symm, by simp⟩
      by_cases hmk : m = k
      · subst hmk; simpa using hy
      · simp [hmk]
    obtain ⟨u, hu, huj₀, hxu⟩ := hxS
    let v : Fin J → E := fun k ↦ if k = j₀ then -x else u k
    have hv_mem : ∀ k : Fin J, v k ∈ Q k := fun k ↦ by
      by_cases hk : k = j₀
      · subst hk; simpa [v] using (Q k).neg_mem hx₀
      · simpa [v, hk] using hu k
    have hv_sum : ∑ k : Fin J, v k = 0 := by
      have hsplit1 := Finset.add_sum_erase Finset.univ v (Finset.mem_univ j₀)
      have hsplit2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j₀)
      rw [huj₀, zero_add] at hsplit2
      have her : ∑ k ∈ Finset.univ.erase j₀, v k = ∑ k ∈ Finset.univ.erase j₀, u k :=
        Finset.sum_congr rfl fun k hk ↦ ite_eq_right (Finset.mem_erase.mp hk).1
      have hvj₀ : v j₀ = -x := ite_eq_left rfl
      rw [← hsplit1, hvj₀, her, hsplit2, ← hxu, neg_add_cancel]
    have hv0 := hQ_zero v hv_mem hv_sum j₀
    simpa [v] using hv0
  have hisInternal : DirectSum.IsInternal Q :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Q).mpr ⟨hQ_indep, hQ_top⟩
  exact ⟨J, ⟨⟨part, hpart_nonempty, hdisj, hbiUnion, hconn, hisInternal⟩⟩⟩

/-- Every finite frame of nonzero vectors on an inner product space admits a linearly connected
direct-sum decomposition. -/
theorem IsFrame.exists_linearlyConnectedDecomp {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [Fintype ι] [DecidableEq ι] {F : ι → E} (hF : IsFrame 𝕜 F) (hne : ∀ i : ι, F i ≠ 0) :
    ∃ J : ℕ, Nonempty (LinearlyConnectedDecomp 𝕜 (Fin J) F) :=
  exists_linearlyConnectedDecomp_of_span_eq_top hF.span_range_eq_top hne

end Existence

end Decomposition

/-! ### Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Three-element linearly connected frame `(e₀, e₁, e₀ + e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def connectedFrameFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![1, 1]

/-- Three-element two-component frame `(e₀, e₀, e₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def splitFrameFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, 1]

private lemma norm_sq_eucFinTwo (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `connectedFrameFinThree` is a finite frame on `EuclideanSpace ℝ (Fin 2)` with bounds `(1, 3)`.
-/
theorem isFrame_connectedFrameFinThree : IsFrame ℝ connectedFrameFinThree := by
  refine HasBounds.isFrame (A := 1) (B := 3) ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ i : Fin 3, ‖⟪connectedFrameFinThree i, x⟫_ℝ‖ ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [connectedFrameFinThree, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [hsum, norm_sq_eucFinTwo]
  exact ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩

/-- `connectedFrameFinThree = (e₀, e₁, e₀ + e₁)` is linearly connected over `ℝ`. -/
theorem isLinearlyConnected_connectedFrameFinThree :
    IsLinearlyConnected ℝ connectedFrameFinThree := by
  have hne : ∀ i : Fin 3, connectedFrameFinThree i ≠ 0 := by
    intro i
    fin_cases i
    · intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      norm_num [connectedFrameFinThree] at h0
    · intro h
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      norm_num [connectedFrameFinThree] at h1
    · intro h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      norm_num [connectedFrameFinThree] at h0
  have h01 : IsLinearlyConnectedPair ℝ connectedFrameFinThree 0 1 := by
    refine ⟨{2}, -1, fun _ ↦ 1, by decide, by decide, by norm_num, by simp, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg r
      let p : Finset (Fin 3) := insert 1 {2}
      let r1 : ↥p := ⟨1, by decide⟩
      let r2 : ↥p := ⟨2, by decide⟩
      have huniv : (Finset.univ : Finset ↥p) = {r1, r2} := by decide
      change ∑ i : ↥p, g i • connectedFrameFinThree i.val = 0 at hg
      rw [huniv, Finset.sum_pair (by decide)] at hg
      have eq0 : g r2 = 0 := by
        have h0 := congrFun (congrArg WithLp.ofLp hg) 0
        norm_num [r1, r2, connectedFrameFinThree] at h0
        linarith
      have eq1 : g r1 = 0 := by
        have h1 := congrFun (congrArg WithLp.ofLp hg) 1
        norm_num [r1, r2, connectedFrameFinThree, eq0] at h1
        linarith
      have hmem : r ∈ ({r1, r2} : Finset ↥p) := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_insert.mp hmem with rfl | hr2
      · exact eq1
      · rw [Finset.mem_singleton.mp hr2]
        exact eq0
    · ext k
      fin_cases k <;> simp [connectedFrameFinThree]
  have h12 : IsLinearlyConnectedPair ℝ connectedFrameFinThree 1 2 := by
    refine ⟨{0}, 1, fun _ ↦ -1, by decide, by decide, by norm_num, by simp, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg r
      let p : Finset (Fin 3) := insert 2 {0}
      let r2 : ↥p := ⟨2, by decide⟩
      let r0 : ↥p := ⟨0, by decide⟩
      have huniv : (Finset.univ : Finset ↥p) = {r2, r0} := by decide
      change ∑ i : ↥p, g i • connectedFrameFinThree i.val = 0 at hg
      rw [huniv, Finset.sum_pair (by decide)] at hg
      have eq2 : g r2 = 0 := by
        have h1 := congrFun (congrArg WithLp.ofLp hg) 1
        norm_num [r2, r0, connectedFrameFinThree] at h1
        linarith
      have eq0 : g r0 = 0 := by
        have h0 := congrFun (congrArg WithLp.ofLp hg) 0
        norm_num [r2, r0, connectedFrameFinThree, eq2] at h0
        linarith
      have hmem : r ∈ ({r2, r0} : Finset ↥p) := huniv ▸ Finset.mem_univ r
      rcases Finset.mem_insert.mp hmem with rfl | hr0
      · exact eq2
      · rw [Finset.mem_singleton.mp hr0]
        exact eq0
    · ext k
      fin_cases k <;> simp [connectedFrameFinThree]
  have h02 : IsLinearlyConnectedPair ℝ connectedFrameFinThree 0 2 := h01.trans h12
  intro i j
  fin_cases i <;> fin_cases j
  · exact isLinearlyConnectedPair_self_iff.mpr (hne 0)
  · exact h01
  · exact h02
  · exact h01.symm
  · exact isLinearlyConnectedPair_self_iff.mpr (hne 1)
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact isLinearlyConnectedPair_self_iff.mpr (hne 2)

/-- `splitFrameFinThree = (e₀, e₀, e₁)` is a finite frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isFrame_splitFrameFinThree : IsFrame ℝ splitFrameFinThree := by
  refine HasBounds.isFrame (A := 1) (B := 2) ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
  have hsum : ∑ i : Fin 3, ‖⟪splitFrameFinThree i, x⟫_ℝ‖ ^ 2 = 2 * x 0 ^ 2 + x 1 ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [splitFrameFinThree, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    ring
  rw [hsum, norm_sq_eucFinTwo]
  exact ⟨by nlinarith [sq_nonneg (x 0)], by nlinarith [sq_nonneg (x 1)]⟩

/-- `splitFrameFinThree = (e₀, e₀, e₁)` is not linearly connected over `ℝ`. -/
theorem not_isLinearlyConnected_splitFrameFinThree :
    ¬ IsLinearlyConnected ℝ splitFrameFinThree := by
  intro hconn
  obtain ⟨S, c, _, h2S, h0S, _, _, hli, h2⟩ := hconn 2 0
  have h1S : (1 : Fin 3) ∉ S := by
    intro h1
    let r0 : ↥(insert (0 : Fin 3) S) := ⟨0, Finset.mem_insert_self 0 S⟩
    let r1 : ↥(insert (0 : Fin 3) S) := ⟨1, Finset.mem_insert_of_mem h1⟩
    have heq : splitFrameFinThree r0.val = splitFrameFinThree r1.val := rfl
    have hinj : r0 = r1 := hli.injective heq
    have hval : (0 : Fin 3) = 1 := congrArg Subtype.val hinj
    exact absurd hval (by decide)
  have hS_emp : S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    fin_cases x
    · exact h0S
    · exact h1S
    · exact h2S
  rw [hS_emp, Finset.sum_empty, add_zero] at h2
  have hcoord := congrFun (congrArg WithLp.ofLp h2) 1
  norm_num [splitFrameFinThree] at hcoord

private def splitPart : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}

/-- Explicit two-component linearly connected direct-sum decomposition of
`splitFrameFinThree = (e₀, e₀, e₁)` into parts `{0, 1}` and `{2}`. -/
def splitFrameFinThreeDecomp : LinearlyConnectedDecomp ℝ (Fin 2) splitFrameFinThree where
  part := splitPart
  part_nonempty j := by fin_cases j <;> decide
  pairwiseDisjoint j₁ _ j₂ _ hne := by
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  biUnion_part := by decide
  isLinearlyConnected_part j := by
    fin_cases j
    · change IsLinearlyConnected ℝ (fun i : ↥({0, 1} : Finset (Fin 3)) ↦ splitFrameFinThree i.val)
      intro a b
      have ha0 : splitFrameFinThree a.val = WithLp.toLp 2 ![1, 0] := by
        rcases Finset.mem_insert.mp a.property with ha0 | ha1
        · rw [ha0]; rfl
        · rw [Finset.mem_singleton.mp ha1]; rfl
      have hb0 : splitFrameFinThree b.val = WithLp.toLp 2 ![1, 0] := by
        rcases Finset.mem_insert.mp b.property with hb0 | hb1
        · rw [hb0]; rfl
        · rw [Finset.mem_singleton.mp hb1]; rfl
      have hne_b : splitFrameFinThree b.val ≠ 0 := by
        intro h
        have h0 := congrFun (congrArg WithLp.ofLp (hb0.symm.trans h)) 0
        norm_num at h0
      refine ⟨∅, 1, 0, Finset.notMem_empty a, Finset.notMem_empty b, one_ne_zero, by simp, ?_, ?_⟩
      · let u : Unique ↥(insert b (∅ : Finset ↥({0, 1} : Finset (Fin 3)))) :=
          { default := ⟨b, Finset.mem_insert_self b ∅⟩
            uniq := fun r ↦ Subtype.ext (by simpa using r.property) }
        exact @linearIndependent_unique_iff _ _ _ _ _ _ _ _ _ u |>.mpr hne_b
      · simp [ha0, hb0]
    · change IsLinearlyConnected ℝ (fun i : ↥({2} : Finset (Fin 3)) ↦ splitFrameFinThree i.val)
      intro a b
      have ha2 : a.val = 2 := Finset.mem_singleton.mp a.property
      have hb2 : b.val = 2 := Finset.mem_singleton.mp b.property
      have hab : a = b := Subtype.ext (ha2.trans hb2.symm)
      subst hab
      refine isLinearlyConnectedPair_self_iff.mpr ?_
      rw [ha2]
      intro h
      have h1 := congrFun (congrArg WithLp.ofLp h) 1
      norm_num [splitFrameFinThree] at h1
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have hP0 : splitFrameFinThree '' (splitPart 0 : Set (Fin 3)) = {WithLp.toLp 2 ![1, 0]} := by
      ext x
      simp only [splitPart, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton, splitFrameFinThree]
      simp
    have hP1 : splitFrameFinThree '' (splitPart 1 : Set (Fin 3)) = {WithLp.toLp 2 ![0, 1]} := by
      ext x
      simp [splitPart, splitFrameFinThree]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_def]
      intro j
      fin_cases j
      · change Disjoint (Submodule.span ℝ (splitFrameFinThree '' (splitPart 0 : Set (Fin 3))))
          (⨆ k ≠ (0 : Fin 2),
            Submodule.span ℝ (splitFrameFinThree '' (splitPart k : Set (Fin 3))))
        have hsup : (⨆ k ≠ (0 : Fin 2),
            Submodule.span ℝ (splitFrameFinThree '' (splitPart k : Set (Fin 3)))) =
            Submodule.span ℝ {WithLp.toLp 2 ![0, 1]} := by
          apply le_antisymm
          · refine iSup₂_le fun k hk ↦ ?_
            fin_cases k
            · exact False.elim (hk rfl)
            · exact le_of_eq (congrArg (Submodule.span ℝ) hP1)
          · rw [← hP1]
            exact le_iSup₂_of_le 1 (by decide) le_rfl
        rw [disjoint_iff, Submodule.eq_bot_iff, hP0, hsup]
        rintro x ⟨hx0, hx1⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx0
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx1
        have hc0 := congrFun (congrArg WithLp.ofLp hb) 0
        norm_num at hc0
        simp [hc0]
      · change Disjoint (Submodule.span ℝ (splitFrameFinThree '' (splitPart 1 : Set (Fin 3))))
          (⨆ k ≠ (1 : Fin 2),
            Submodule.span ℝ (splitFrameFinThree '' (splitPart k : Set (Fin 3))))
        have hsup : (⨆ k ≠ (1 : Fin 2),
            Submodule.span ℝ (splitFrameFinThree '' (splitPart k : Set (Fin 3)))) =
            Submodule.span ℝ {WithLp.toLp 2 ![1, 0]} := by
          apply le_antisymm
          · refine iSup₂_le fun k hk ↦ ?_
            fin_cases k
            · exact le_of_eq (congrArg (Submodule.span ℝ) hP0)
            · exact False.elim (hk rfl)
          · rw [← hP0]
            exact le_iSup₂_of_le 0 (by decide) le_rfl
        rw [disjoint_iff, Submodule.eq_bot_iff, hP1, hsup]
        rintro x ⟨hx1, hx0⟩
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx1
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx0
        have hc1 := congrFun (congrArg WithLp.ofLp ha) 1
        norm_num at hc1
        simp [hc1]
    · rw [eq_top_iff]
      intro x _
      have hx : x = x 0 • WithLp.toLp 2 ![1, 0] + x 1 • WithLp.toLp 2 ![0, 1] := by
        ext k
        fin_cases k <;> simp
      rw [hx]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.mem_iSup_of_mem (0 : Fin 2) ?_
        rw [hP0]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · refine Submodule.mem_iSup_of_mem (1 : Fin 2) ?_
        rw [hP1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

end Witnesses

end FiniteFrame
