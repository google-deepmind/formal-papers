module

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.BinomialTail
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Convex.Strong.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Helly Support Sets and Finite-Sample Convex Scenario Counting

Convex-geometric foundations bridging arbitrary finite-dimensional convex scenario programs to
Boolean interval partitions and hypergeometric scenario tails in namespace
`PaperLib.ChanceConstrained`:

- **Finite-curve avoidance on product cubes
  (`PaperLib.ChanceConstrained.exists_forall_ne_coordGraph`)**: for any infinite parameter set `I`,
  dimension `M : ℕ`, and finite family `G` of coordinate graphs in `I ^ M`, there exists
  `ε : Fin M → I` simultaneously avoiding every coordinate graph.
- **Helly support sets and uniqueness transfer
  (`PaperLib.ChanceConstrained.exists_finset_card_le_finrank_isMinOn`,
  `PaperLib.ChanceConstrained.eq_of_isMinOn_of_subset`)**: any minimizer `zstar` of a convex
  objective `J₀` over `Z ∩ ⋂ j ∈ W, K j` in a finite-dimensional real vector space `E` remains a
  minimizer over a subfamily `I₀ ⊆ W` of cardinality `#I₀ ≤ Module.finrank ℝ E`, and uniqueness on
  `I₀` transfers to `W`.
- **Multisample propagation from `(d + 1)`-tuples
  (`PaperLib.ChanceConstrained.existsUnique_isMinOn_of_forall_tuple`,
  `PaperLib.ChanceConstrained.exists_finset_card_le_finrank_of_forall_tuple`)**: if every
  `N₀`-tuple (`Module.finrank ℝ E + 1 ≤ N₀`) from a family of convex constraints admits a unique
  minimizer of `J₀`, then every nonempty finite subfamily admits a unique minimizer together with
  a support subset of cardinality at most `Module.finrank ℝ E`.
- **Finite-sample hypergeometric scenario violation bound
  (`PaperLib.ChanceConstrained.ncard_violation_ge_le_hypergeomScenarioTail`)**: via polytope
  restriction, lower-semicontinuous simplex convex roof construction, strict quadratic
  regularization, closed constraint thickening, finite-curve avoidance, and intersection closure of
  minimal active support sets, at most `PaperLib.ChanceConstrained.hypergeomScenarioTail M N d k`
  subsets of size `N` incur `k` or more empirical constraint violations on an `M`-scenario pool.

## Main results

- `PaperLib.ChanceConstrained.exists_forall_ne_coordGraph`
- `PaperLib.ChanceConstrained.exists_finset_card_le_finrank_isMinOn`
- `PaperLib.ChanceConstrained.eq_of_isMinOn_of_subset`
- `PaperLib.ChanceConstrained.exists_finset_card_le_finrank_of_forall_tuple`
- `PaperLib.ChanceConstrained.existsUnique_isMinOn_of_forall_tuple`
- `PaperLib.ChanceConstrained.ncard_violation_ge_le_hypergeomScenarioTail`

## References

- G. Calafiore and M. C. Campi, *Uncertain convex programs: randomized solutions and confidence
  levels*, Math. Program. 102, 25–46 (2004), DOI: 10.1007/s10107-003-0499-y.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: 10.1515/9781400873173.
* Francesco Micheli, John Lygeros, *Scenario-based Stochastic MPC for systems with uncertain
  dynamics*, arXiv:2207.12517 (2022) (source licensed under CC BY 4.0).
-/

open Set
open scoped Finset Topology

namespace PaperLib.ChanceConstrained

public section HellySupport

/-! ### Finite-curve avoidance on product cubes -/

/-- Finite-curve avoidance on product cubes: given an infinite set `I`, a dimension `M : ℕ`, and a
finite family `G` of coordinate graphs `ε (j γ) = φ γ (fun r ↦ ε r.1)` in `Fin M → I`, there
exists a point `ε : Fin M → I` avoiding all coordinate graphs simultaneously. -/
theorem exists_forall_ne_coordGraph
    {I : Type*} [Infinite I] {M : ℕ} {G : Type*} [Finite G]
    (j : G → Fin M) (φ : ∀ γ : G, ({r : Fin M // r ≠ j γ} → I) → I) :
    ∃ ε : Fin M → I, ∀ γ : G, ε (j γ) ≠ φ γ (fun r ↦ ε r.val) := by
  classical
  have := Fintype.ofFinite G
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨Fin.elim0, fun γ ↦ Fin.elim0 (j γ)⟩
  · obtain ⟨F, hF_card⟩ := Infinite.exists_subset_card_eq I (Fintype.card G + 1)
    let K := Fintype.card G
    let bad : G → Finset (Fin M → F) := fun γ ↦
      Finset.univ.filter fun q ↦ (q (j γ)).val = φ γ (fun r ↦ (q r.val).val)
    have hbad_le : ∀ γ : G, #(bad γ) ≤ (K + 1) ^ (M - 1) := by
      intro γ
      let proj : (Fin M → F) → ({r : Fin M // r ≠ j γ} → F) := fun q r ↦ q r.val
      have hinj : Set.InjOn proj (bad γ : Set (Fin M → F)) := by
        intro q₁ hq₁ q₂ hq₂ hproj
        simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        funext r
        by_cases hr : r = j γ
        · have harg : (fun s : {s : Fin M // s ≠ j γ} ↦ (q₁ s.val).val) =
              fun s : {s : Fin M // s ≠ j γ} ↦ (q₂ s.val).val :=
            funext fun s ↦ congr_arg Subtype.val (congr_fun hproj s)
          rw [hr]
          exact Subtype.ext (hq₁.trans ((congr_arg (φ γ) harg).trans hq₂.symm))
        · exact congr_fun hproj ⟨r, hr⟩
      have hcard_proj : #(bad γ) ≤ #(Finset.univ : Finset ({r : Fin M // r ≠ j γ} → F)) :=
        Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
      have hcompl := Fintype.card_subtype_compl (fun r : Fin M ↦ r = j γ)
      simp only [Fintype.card_fin, Fintype.card_subtype_eq] at hcompl
      have hcard_cod :
          #(Finset.univ : Finset ({r : Fin M // r ≠ j γ} → F)) = (K + 1) ^ (M - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hF_card, hcompl]
      exact hcard_proj.trans_eq hcard_cod
    let badAll : Finset (Fin M → F) := Finset.univ.biUnion bad
    have hbadAll_lt : #badAll < #(Finset.univ : Finset (Fin M → F)) := by
      have hle : #badAll ≤ K * (K + 1) ^ (M - 1) := by
        calc
          #badAll ≤ ∑ γ : G, #(bad γ) := Finset.card_biUnion_le
          _ ≤ ∑ _γ : G, (K + 1) ^ (M - 1) := Finset.sum_le_sum fun γ _ ↦ hbad_le γ
          _ = K * (K + 1) ^ (M - 1) := by simp [K]
      have huniv : #(Finset.univ : Finset (Fin M → F)) = (K + 1) * (K + 1) ^ (M - 1) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hF_card, Fintype.card_fin]
        conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
      rw [huniv]
      exact hle.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K)
        (pow_pos (Nat.succ_pos K) (M - 1)))
    obtain ⟨q, -, hq_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadAll_lt
    exact ⟨fun r ↦ (q r).val, fun γ hEq ↦ hq_notMem (Finset.mem_biUnion.mpr
      ⟨γ, Finset.mem_univ γ, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEq⟩⟩)⟩

/-! ### Helly support sets and multisample uniqueness propagation -/

/-- Helly support bound: if `zstar` minimizes a convex function `J₀` over `Z ∩ ⋂ j ∈ W, K j` in a
finite-dimensional real vector space `E`, where `Z` and each `K j` (`j ∈ W`) are convex, then
there exists a subset `I₀ ⊆ W` of cardinality `#I₀ ≤ Module.finrank ℝ E` such that `zstar` still
minimizes `J₀` over `Z ∩ ⋂ j ∈ I₀, K j`. -/
theorem exists_finset_card_le_finrank_isMinOn
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {Z : Set E} (hZ : Convex ℝ Z) {J₀ : E → ℝ} (hJ₀ : ConvexOn ℝ Z J₀)
    {ι : Type*} (W : Finset ι) {K : ι → Set E} (hK : ∀ j ∈ W, Convex ℝ (K j))
    {zstar : E} (hz_mem : zstar ∈ Z ∩ ⋂ j ∈ W, K j)
    (hz_min : IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) zstar) :
    ∃ I₀ ⊆ W, #I₀ ≤ Module.finrank ℝ E ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ I₀, K j) zstar := by
  classical
  let F : Option ι → Set E
    | none => {z ∈ Z | J₀ z < J₀ zstar}
    | some j => K j
  let s : Finset (Option ι) := insert none (W.map Function.Embedding.some)
  have hF_conv : ∀ o ∈ s, Convex ℝ (F o) := by
    intro o ho
    rcases o with _ | j
    · intro x hx y hy a b ha hb hab
      refine ⟨hZ hx.1 hy.1 ha hb hab, ?_⟩
      have hconv := hJ₀.2 hx.1 hy.1 ha hb hab
      simp only [smul_eq_mul] at hconv
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hy.2]
      · have hlt1 : a * J₀ x < a * J₀ zstar := mul_lt_mul_of_pos_left hx.2 ha_pos
        have hle2 : b * J₀ y ≤ b * J₀ zstar := mul_le_mul_of_nonneg_left hy.2.le hb
        have hsum : a * J₀ zstar + b * J₀ zstar = J₀ zstar := by linear_combination J₀ zstar * hab
        linarith
    · simp only [s, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, false_or] at ho
      exact hK j ho
  have hs_not_nonempty : ¬ (⋂ o ∈ s, F o).Nonempty := by
    rintro ⟨z, hz⟩
    have hz_none : z ∈ F none := Set.mem_iInter₂.mp hz none (Finset.mem_insert_self _ _)
    have hz_W : z ∈ Z ∩ ⋂ j ∈ W, K j := ⟨hz_none.1, Set.mem_iInter₂.mpr fun j hj ↦
      Set.mem_iInter₂.mp hz (some j)
        (Finset.mem_insert_of_mem (Finset.mem_map_of_mem Function.Embedding.some hj))⟩
    exact (hz_min hz_W).not_gt hz_none.2
  have hex : ∃ I ⊆ s, #I ≤ Module.finrank ℝ E + 1 ∧ ¬ (⋂ o ∈ I, F o).Nonempty := by
    by_contra hAll
    push Not at hAll
    exact hs_not_nonempty (Convex.helly_theorem' hF_conv fun I hIs hIc ↦ hAll I hIs hIc)
  obtain ⟨I, hIs, hIcard, hIempty⟩ := hex
  have hnone : none ∈ I := by
    by_contra hnone_notMem
    refine hIempty ⟨zstar, Set.mem_iInter₂.mpr fun o ho ↦ ?_⟩
    rcases o with _ | j
    · exact (hnone_notMem ho).elim
    · have hos := hIs ho
      simp only [s, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, false_or] at hos
      exact Set.mem_iInter₂.mp hz_mem.2 j hos
  let I₀ : Finset ι := W.filter fun j ↦ some j ∈ I
  have hI_eq : insert none (I₀.map Function.Embedding.some) = I := by
    ext o
    rcases o with _ | j
    · simp [hnone]
    · simp only [I₀, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, Finset.mem_filter,
        false_or, and_iff_right_iff_imp]
      intro hjI
      have hos := hIs hjI
      simp only [s, Finset.mem_insert, reduceCtorEq, Finset.mem_map,
        Function.Embedding.some_apply, Option.some.injEq, exists_eq_right, false_or] at hos
      exact hos
  have hcard_I₀ : #I₀ ≤ Module.finrank ℝ E := by
    have hnone_map : none ∉ I₀.map Function.Embedding.some := by simp
    have hcard_ins : #(insert none (I₀.map Function.Embedding.some)) = #I₀ + 1 := by
      rw [Finset.card_insert_of_notMem hnone_map, Finset.card_map]
    rw [hI_eq] at hcard_ins; omega
  refine ⟨I₀, Finset.filter_subset _ W, hcard_I₀, isMinOn_iff.mpr fun z hz ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  refine hIempty ⟨z, ?_⟩
  rw [← hI_eq]
  refine Set.mem_iInter₂.mpr fun o ho ↦ ?_
  rcases o with _ | j
  · exact ⟨hz.1, hlt⟩
  · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map, Function.Embedding.some_apply,
      Option.some.injEq, exists_eq_right, false_or] at ho
    exact Set.mem_iInter₂.mp hz.2 j ho

/-- Uniqueness transfer from a support subfamily: if `I₀ ⊆ W`, `zstar` is feasible on `W` and
uniquely minimizes `J₀` over `Z ∩ ⋂ j ∈ I₀, K j`, then any minimizer `z` of `J₀` over
`Z ∩ ⋂ j ∈ W, K j` equals `zstar`. -/
theorem eq_of_isMinOn_of_subset
    {E : Type*} {Z : Set E} {J₀ : E → ℝ} {ι : Type*} {I₀ W : Finset ι} {K : ι → Set E}
    (hIW : I₀ ⊆ W) {zstar : E} (hzstar_mem : zstar ∈ Z ∩ ⋂ j ∈ W, K j)
    (hzstar_min : IsMinOn J₀ (Z ∩ ⋂ j ∈ I₀, K j) zstar)
    (huniq : ∀ y ∈ Z ∩ ⋂ j ∈ I₀, K j, IsMinOn J₀ (Z ∩ ⋂ j ∈ I₀, K j) y → y = zstar)
    {z : E} (hz_mem : z ∈ Z ∩ ⋂ j ∈ W, K j)
    (hz_min : IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z) :
    z = zstar :=
  huniq z ⟨hz_mem.1, Set.biInter_subset_biInter_left hIW hz_mem.2⟩
    fun _ hy ↦ (hz_min hzstar_mem).trans (hzstar_min hy)

/-- Surjective padding helper: if every `N₀`-tuple (`1 ≤ N₀`) from `Kset` admits a unique
minimizer of `J₀` over `Z ∩ ⋂ r, C r`, then every nonempty `Finset` `J` with `#J ≤ N₀` and
`K j ∈ Kset` admits a unique minimizer over `Z ∩ ⋂ j ∈ J, K j`. -/
private lemma existsUnique_isMinOn_of_card_le
    {E : Type*} {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {Z : Set E} {J₀ : E → ℝ} {Kset : Set (Set E)}
    (htuple : ∀ C : Fin N₀ → Set E, (∀ r, C r ∈ Kset) →
      ∃! z, z ∈ Z ∩ (⋂ r : Fin N₀, C r) ∧ IsMinOn J₀ (Z ∩ ⋂ r : Fin N₀, C r) z)
    {ι : Type*} {J : Finset ι} (hJ : J.Nonempty) (hJcard : #J ≤ N₀)
    {K : ι → Set E} (hKJ : ∀ j ∈ J, K j ∈ Kset) :
    ∃! z, z ∈ Z ∩ (⋂ j ∈ J, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ J, K j) z := by
  obtain ⟨j₀, hj₀⟩ := hJ
  let e : Fin #J ≃ J := J.equivFin.symm
  let f : Fin N₀ → ι := fun r ↦ if hr : r.val < #J then (e ⟨r.val, hr⟩).val else j₀
  have hf_mem : ∀ r : Fin N₀, f r ∈ J := fun r ↦ by
    dsimp only [f]
    split_ifs with hr
    · exact (e ⟨r.val, hr⟩).property
    · exact hj₀
  have hf_surj : ∀ j ∈ J, ∃ r : Fin N₀, f r = j := fun j hj ↦ by
    let k : Fin #J := e.symm ⟨j, hj⟩
    have hkN : k.val < N₀ := lt_of_lt_of_le k.isLt
      (hJcard.trans_eq (Nat.add_sub_of_le hN₀).symm |>.trans (by omega))
    exact ⟨⟨k.val, hkN⟩, by simp [f, k.isLt, k]⟩
  have hinter : (⋂ r : Fin N₀, K (f r)) = ⋂ j ∈ J, K j := by
    ext x; simp only [Set.mem_iInter]
    exact ⟨fun hx j hj ↦ let ⟨r, hr⟩ := hf_surj j hj; hr ▸ hx r, fun hx r ↦ hx (f r) (hf_mem r)⟩
  simpa only [hinter] using htuple (fun r ↦ K (f r)) fun r ↦ hKJ (f r) (hf_mem r)

/-- Propagation of feasibility, uniqueness, and Helly support from `N₀`-tuples
(`Module.finrank ℝ E + 1 ≤ N₀`) to arbitrary nonempty finite constraint families `W`: there exists
a support subset `I₀ ⊆ W` of cardinality `#I₀ ≤ Module.finrank ℝ E` (nonempty whenever
`1 ≤ Module.finrank ℝ E`) together with a point `zstar` that uniquely minimizes `J₀` over
`Z ∩ ⋂ j ∈ W, K j` (and simultaneously uniquely minimizes `J₀` over `Z ∩ ⋂ j ∈ I₀, K j` when
`I₀.Nonempty`). -/
theorem exists_finset_card_le_finrank_of_forall_tuple
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {N₀ : ℕ} (hN₀ : Module.finrank ℝ E + 1 ≤ N₀)
    {Z : Set E} (hZ : Convex ℝ Z) {J₀ : E → ℝ} (hJ₀ : ConvexOn ℝ Z J₀)
    {Kset : Set (Set E)} (hKset : ∀ C ∈ Kset, Convex ℝ C)
    (htuple : ∀ C : Fin N₀ → Set E, (∀ r, C r ∈ Kset) →
      ∃! z, z ∈ Z ∩ (⋂ r : Fin N₀, C r) ∧ IsMinOn J₀ (Z ∩ ⋂ r : Fin N₀, C r) z)
    {ι : Type*} {W : Finset ι} (hW : W.Nonempty)
    {K : ι → Set E} (hKW : ∀ j ∈ W, K j ∈ Kset) :
    ∃ I₀ ⊆ W, #I₀ ≤ Module.finrank ℝ E ∧ (1 ≤ Module.finrank ℝ E → I₀.Nonempty) ∧
      ∃ zstar,
        zstar ∈ Z ∩ (⋂ j ∈ W, K j) ∧
        IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) zstar ∧
        IsMinOn J₀ (Z ∩ ⋂ j ∈ I₀, K j) zstar ∧
        (∀ z ∈ Z ∩ ⋂ j ∈ W, K j, IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z → z = zstar) ∧
        (I₀.Nonempty →
          ∀ z ∈ Z ∩ ⋂ j ∈ I₀, K j, IsMinOn J₀ (Z ∩ ⋂ j ∈ I₀, K j) z → z = zstar) := by
  classical
  have h1N₀ : 1 ≤ N₀ := (Nat.le_add_left 1 _).trans hN₀
  let d := Module.finrank ℝ E
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd0
    obtain ⟨j₀, hj₀⟩ := hW
    obtain ⟨z₀, ⟨hz₀_mem, -⟩, -⟩ := existsUnique_isMinOn_of_card_le h1N₀ htuple
      (Finset.singleton_nonempty j₀) (by simp [h1N₀])
      (fun j hj ↦ hKW j (Finset.mem_singleton.mp hj ▸ hj₀))
    have hz₀_W : z₀ ∈ Z ∩ ⋂ j ∈ W, K j := by
      refine ⟨hz₀_mem.1, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
      obtain ⟨zj, ⟨hzj_mem, -⟩, -⟩ := existsUnique_isMinOn_of_card_le h1N₀ htuple
        (Finset.singleton_nonempty j) (by simp [h1N₀])
        (fun i hi ↦ hKW i (Finset.mem_singleton.mp hi ▸ hj))
      exact hsub.elim z₀ zj ▸ Set.mem_iInter₂.mp hzj_mem.2 j (Finset.mem_singleton_self j)
    refine ⟨∅, Finset.empty_subset W, by simp, fun h1 ↦ (by omega : False).elim, z₀, hz₀_W,
      fun y _ ↦ (hsub.elim y z₀ ▸ le_rfl), fun y _ ↦ (hsub.elim y z₀ ▸ le_rfl),
      fun y _ _ ↦ hsub.elim y z₀, fun hne ↦ (Finset.not_nonempty_empty hne).elim⟩
  · have hsmall : ∀ {J : Finset ι}, J ⊆ W → J.Nonempty → #J ≤ N₀ →
        ∃! z, z ∈ Z ∩ (⋂ j ∈ J, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ J, K j) z :=
      fun hJW hJ hJc ↦ existsUnique_isMinOn_of_card_le h1N₀ htuple hJ hJc
        (fun j hj ↦ hKW j (hJW hj))
    let S : Finset (Finset ι) := W.powerset.filter fun I ↦ I.Nonempty ∧ #I ≤ d
    obtain ⟨j_init, hj_init⟩ := hW
    have hS_ne : S.Nonempty := ⟨{j_init}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hj_init),
        Finset.singleton_nonempty j_init, by simp; omega⟩⟩
    have hS_small : ∀ I ∈ S,
        ∃! z, z ∈ Z ∩ (⋂ j ∈ I, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ I, K j) z := fun I hI ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_powerset] at hI
      exact hsmall hI.1 hI.2.1 (hI.2.2.trans ((Nat.le_succ d).trans hN₀))
    let zSol : ∀ I, I ∈ S → E := fun I hI ↦ (hS_small I hI).choose
    have hzSol_spec : ∀ I (hI : I ∈ S),
        (zSol I hI ∈ Z ∩ (⋂ j ∈ I, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ I, K j) (zSol I hI)) ∧
        ∀ y, y ∈ Z ∩ (⋂ j ∈ I, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ I, K j) y → y = zSol I hI :=
      fun I hI ↦ (hS_small I hI).choose_spec
    obtain ⟨⟨Istar, hIstar⟩, -, hIstar_max⟩ :=
      S.attach.exists_max_image (fun I ↦ J₀ (zSol I.val I.property))
        (Finset.attach_nonempty_iff.mpr hS_ne)
    let zstar := zSol Istar hIstar
    have hIstar_props := Finset.mem_filter.mp hIstar
    have hIstar_W : Istar ⊆ W := Finset.mem_powerset.mp hIstar_props.1
    have hzstar_Istar := (hzSol_spec Istar hIstar).1
    have hzstar_uniq_Istar := (hzSol_spec Istar hIstar).2
    have hzstar_W_mem : zstar ∈ Z ∩ ⋂ j ∈ W, K j := by
      refine ⟨hzstar_Istar.1.1, Set.mem_iInter₂.mpr fun j₀ hj₀ ↦ ?_⟩
      let J := insert j₀ Istar
      have hJW : J ⊆ W := Finset.insert_subset hj₀ hIstar_W
      have hJ_card : #J ≤ N₀ :=
        (Finset.card_insert_le j₀ Istar).trans
          (Nat.add_le_add_right hIstar_props.2.2 1 |>.trans hN₀)
      obtain ⟨zJ, ⟨hzJ_mem, hzJ_min⟩, -⟩ := hsmall hJW (Finset.insert_nonempty j₀ Istar) hJ_card
      obtain ⟨I₀, hI₀J, hI₀_card, hzJ_min_I₀⟩ :=
        exists_finset_card_le_finrank_isMinOn hZ hJ₀ J
          (fun j hj ↦ hKset (K j) (hKW j (hJW hj))) hzJ_mem hzJ_min
      let I₁ : Finset ι := if I₀.Nonempty then I₀ else {j₀}
      have hI₁J : I₁ ⊆ J := by
        dsimp only [I₁]
        split_ifs
        · exact hI₀J
        · simp [J]
      have hI₀I₁ : I₀ ⊆ I₁ := by
        dsimp only [I₁]
        split_ifs with hne
        · exact Subset.rfl
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hI₁_ne : I₁.Nonempty := by
        dsimp only [I₁]
        split_ifs with hne
        · exact hne
        · exact Finset.singleton_nonempty j₀
      have hI₁_card : #I₁ ≤ d := by
        dsimp only [I₁]
        split_ifs
        · exact hI₀_card
        · simp; omega
      have hI₁S : I₁ ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hI₁J.trans hJW), hI₁_ne, hI₁_card⟩
      have hzJ_eq_I₁ : zJ = zSol I₁ hI₁S := (hzSol_spec I₁ hI₁S).2 zJ
        ⟨⟨hzJ_mem.1, Set.biInter_subset_biInter_left hI₁J hzJ_mem.2⟩,
          hzJ_min_I₀.of_subset
            (Set.inter_subset_inter_right Z (Set.biInter_subset_biInter_left hI₀I₁))⟩
      have hJ₀_le : J₀ zJ ≤ J₀ zstar :=
        hzJ_eq_I₁ ▸ hIstar_max ⟨I₁, hI₁S⟩ (Finset.mem_attach _ _)
      have hzJ_eq_zstar : zJ = zstar := hzstar_uniq_Istar zJ
        ⟨⟨hzJ_mem.1, Set.biInter_subset_biInter_left (Finset.subset_insert j₀ Istar) hzJ_mem.2⟩,
          fun _ hy ↦ hJ₀_le.trans (hzstar_Istar.2 hy)⟩
      exact hzJ_eq_zstar ▸ Set.mem_iInter₂.mp hzJ_mem.2 j₀ (Finset.mem_insert_self j₀ Istar)
    have hzstar_W_min : IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) zstar :=
      hzstar_Istar.2.of_subset
        (Set.inter_subset_inter_right Z (Set.biInter_subset_biInter_left hIstar_W))
    refine ⟨Istar, hIstar_W, hIstar_props.2.2, fun _ ↦ hIstar_props.2.1, zstar, hzstar_W_mem,
      hzstar_W_min, hzstar_Istar.2, ?_,
      fun _ z hz_mem hz_min ↦ hzstar_uniq_Istar z ⟨hz_mem, hz_min⟩⟩
    exact fun z hz_mem hz_min ↦ eq_of_isMinOn_of_subset hIstar_W hzstar_W_mem hzstar_Istar.2
      (fun y hy_mem hy_min ↦ hzstar_uniq_Istar y ⟨hy_mem, hy_min⟩) hz_mem hz_min

/-- Propagation of feasibility and uniqueness from `N₀`-tuples (`Module.finrank ℝ E + 1 ≤ N₀`):
if every `N₀`-tuple of constraints from a convex family `Kset` admits a unique minimizer of `J₀`
over `Z ∩ ⋂ r, C r`, then every nonempty finite family `(K j)_{j ∈ W}` from `Kset` admits a
unique minimizer of `J₀` over `Z ∩ ⋂ j ∈ W, K j`. -/
theorem existsUnique_isMinOn_of_forall_tuple
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {N₀ : ℕ} (hN₀ : Module.finrank ℝ E + 1 ≤ N₀)
    {Z : Set E} (hZ : Convex ℝ Z) {J₀ : E → ℝ} (hJ₀ : ConvexOn ℝ Z J₀)
    {Kset : Set (Set E)} (hKset : ∀ C ∈ Kset, Convex ℝ C)
    (htuple : ∀ C : Fin N₀ → Set E, (∀ r, C r ∈ Kset) →
      ∃! z, z ∈ Z ∩ (⋂ r : Fin N₀, C r) ∧ IsMinOn J₀ (Z ∩ ⋂ r : Fin N₀, C r) z)
    {ι : Type*} {W : Finset ι} (hW : W.Nonempty)
    {K : ι → Set E} (hKW : ∀ j ∈ W, K j ∈ Kset) :
    ∃! z, z ∈ Z ∩ (⋂ j ∈ W, K j) ∧ IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z := by
  obtain ⟨_, _, _, _, zstar, hz_mem, hz_min, _, hz_uniq, -⟩ :=
    exists_finset_card_le_finrank_of_forall_tuple hN₀ hZ hJ₀ hKset htuple hW hKW
  exact ⟨zstar, ⟨hz_mem, hz_min⟩, fun z hz ↦ hz_uniq z hz.1 hz.2⟩

end HellySupport

/-! ### Simplex convex roof on finite-vertex polytopes -/

section SimplexRoof

private def simplexWeights {F : Type*} (V : Finset F) : Set (V → ℝ) :=
  {w : V → ℝ | (∀ v : V, 0 ≤ w v) ∧ ∑ v : V, w v = 1}

private def simplexLinearCost {F : Type*} (V : Finset F) (J₀ : F → ℝ) (w : V → ℝ) : ℝ :=
  ∑ v : V, w v * J₀ v.val

private lemma isCompact_simplexWeights {F : Type*} (V : Finset F) :
    IsCompact (simplexWeights V) := by
  have hsum_cont : Continuous (fun w : V → ℝ ↦ ∑ v : V, w v) := by fun_prop
  have heq : simplexWeights V =
      (⋂ v : V, {w : V → ℝ | 0 ≤ w v}) ∩ {w : V → ℝ | ∑ v : V, w v = 1} := by
    ext w; simp [simplexWeights]
  have hclosed : IsClosed (simplexWeights V) :=
    heq ▸ (isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)).inter
      (isClosed_eq hsum_cont continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : V → ℝ)) (b := 1))
    hclosed fun w hw ↦ ⟨fun v ↦ hw.1 v, fun v ↦ ?_⟩
  simpa only [Pi.one_apply, ← hw.2] using
    Finset.single_le_sum (fun u _ ↦ hw.1 u) (Finset.mem_univ v)

private lemma continuous_simplexLinearCost {F : Type*} (V : Finset F) (J₀ : F → ℝ) :
    Continuous (simplexLinearCost V J₀) := by
  unfold simplexLinearCost; fun_prop

section NormedRoof

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def simplexBarycenter (V : Finset F) (w : V → ℝ) : F :=
  ∑ v : V, w v • v.val

private noncomputable def simplexRoof (V : Finset F) (J₀ : F → ℝ) (z : F) : ℝ :=
  sInf (simplexLinearCost V J₀ '' {w ∈ simplexWeights V | simplexBarycenter V w = z})

private lemma continuous_simplexBarycenter (V : Finset F) :
    Continuous (simplexBarycenter V) := by
  unfold simplexBarycenter; fun_prop

private lemma mem_convexHull_iff_exists_simplexWeights {V : Finset F} {z : F} :
    z ∈ convexHull ℝ (V : Set F) ↔
      ∃ w ∈ simplexWeights V, simplexBarycenter V w = z := by
  classical
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w', hw'₀, hw'₁, hw'z⟩
    refine ⟨fun v ↦ w' v.val, ⟨fun v ↦ hw'₀ v.val v.property, ?_⟩, ?_⟩
    · simpa only [Finset.univ_eq_attach] using (V.sum_attach w').trans hw'₁
    · simpa only [simplexBarycenter, Finset.univ_eq_attach] using
        (V.sum_attach fun y ↦ w' y • y).trans hw'z
  · rintro ⟨w, ⟨hw₀, hw₁⟩, hwz⟩
    let w' : F → ℝ := fun y ↦ if hy : y ∈ V then w ⟨y, hy⟩ else 0
    refine ⟨w', fun y hy ↦ by simp [w', hy, hw₀ ⟨y, hy⟩], ?_, ?_⟩
    · rw [← V.sum_attach]
      have hsum : ∑ v ∈ V.attach, w' v.val = ∑ v : V, w v := by
        rw [← Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [w', v.property]
      exact hsum.trans hw₁
    · rw [← V.sum_attach]
      have hsum : ∑ v ∈ V.attach, w' v.val • v.val = simplexBarycenter V w := by
        rw [simplexBarycenter, ← Finset.univ_eq_attach]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [w', v.property]
      exact hsum.trans hwz

private lemma exists_simplexWeights_eq_simplexRoof {V : Finset F} {J₀ : F → ℝ} {z : F}
    (hz : z ∈ convexHull ℝ (V : Set F)) :
    ∃ w₀ ∈ simplexWeights V, simplexBarycenter V w₀ = z ∧
      simplexRoof V J₀ z = simplexLinearCost V J₀ w₀ ∧
      ∀ w ∈ simplexWeights V, simplexBarycenter V w = z →
        simplexLinearCost V J₀ w₀ ≤ simplexLinearCost V J₀ w := by
  let fiber : Set (V → ℝ) := {w ∈ simplexWeights V | simplexBarycenter V w = z}
  have hne : fiber.Nonempty := mem_convexHull_iff_exists_simplexWeights.mp hz
  have hcomp : IsCompact fiber :=
    (isCompact_simplexWeights V).inter_right
      (isClosed_singleton.preimage (continuous_simplexBarycenter V))
  obtain ⟨w₀, hw₀, hw₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_simplexLinearCost V J₀).continuousOn
  have hleast : IsLeast (simplexLinearCost V J₀ '' fiber) (simplexLinearCost V J₀ w₀) :=
    ⟨Set.mem_image_of_mem _ hw₀, by rintro _ ⟨w, hw, rfl⟩; exact hw₀_min hw⟩
  exact ⟨w₀, hw₀.1, hw₀.2, hleast.csInf_eq, fun w hw₁ hw₂ ↦ hw₀_min ⟨hw₁, hw₂⟩⟩

private lemma simplexRoof_le_of_mem_fiber {V : Finset F} {J₀ : F → ℝ} {z : F}
    {w : V → ℝ} (hw : w ∈ simplexWeights V) (hb : simplexBarycenter V w = z) :
    simplexRoof V J₀ z ≤ simplexLinearCost V J₀ w := by
  obtain ⟨w₀, -, -, hEq, hle⟩ := exists_simplexWeights_eq_simplexRoof (J₀ := J₀)
    (mem_convexHull_iff_exists_simplexWeights.mpr ⟨w, hw, hb⟩)
  exact hEq.trans_le (hle w hw hb)

private lemma convexOn_simplexRoof (V : Finset F) (J₀ : F → ℝ) :
    ConvexOn ℝ (convexHull ℝ (V : Set F)) (simplexRoof V J₀) := by
  refine ⟨convex_convexHull ℝ (V : Set F), fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain ⟨wx, hwx, hbx, hEqx, -⟩ := exists_simplexWeights_eq_simplexRoof (J₀ := J₀) hx
  obtain ⟨wy, hwy, hby, hEqy, -⟩ := exists_simplexWeights_eq_simplexRoof (J₀ := J₀) hy
  let w : V → ℝ := a • wx + b • wy
  have hw : w ∈ simplexWeights V := ⟨fun v ↦ add_nonneg (mul_nonneg ha (hwx.1 v))
      (mul_nonneg hb (hwy.1 v)), by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hwx.2, hwy.2, mul_one, hab]⟩
  have hbary : simplexBarycenter V w = a • x + b • y := by
    calc
      simplexBarycenter V w = ∑ v : V, (a • wx v • v.val + b • wy v • v.val) :=
        Finset.sum_congr rfl fun v _ ↦ by
          simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
      _ = a • simplexBarycenter V wx + b • simplexBarycenter V wy := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]; rfl
      _ = a • x + b • y := by rw [hbx, hby]
  have hcost : simplexLinearCost V J₀ w = a • simplexRoof V J₀ x + b • simplexRoof V J₀ y := by
    rw [hEqx, hEqy]
    simp only [w, simplexLinearCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      ∑ v : V, (a * wx v + b * wy v) * J₀ v.val
        = ∑ v : V, (a * (wx v * J₀ v.val) + b * (wy v * J₀ v.val)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = a * (∑ v : V, wx v * J₀ v.val) + b * (∑ v : V, wy v * J₀ v.val) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact (simplexRoof_le_of_mem_fiber hw hbary).trans_eq hcost

private lemma lowerSemicontinuousOn_simplexRoof (V : Finset F) (J₀ : F → ℝ) :
    LowerSemicontinuousOn (simplexRoof V J₀) (convexHull ℝ (V : Set F)) := by
  let P : Set F := convexHull ℝ (V : Set F)
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro c
  refine ⟨P ∩ simplexRoof V J₀ ⁻¹' Set.Iic c, ?_, by ext x; simp only [P, Set.mem_inter_iff]; tauto⟩
  have heq : P ∩ simplexRoof V J₀ ⁻¹' Set.Iic c =
      simplexBarycenter V '' (simplexWeights V ∩ simplexLinearCost V J₀ ⁻¹' Set.Iic c) := by
    ext z; constructor
    · rintro ⟨hzP, hzc⟩
      obtain ⟨w₀, hw₀, hb₀, hEq₀, -⟩ := exists_simplexWeights_eq_simplexRoof (J₀ := J₀) hzP
      exact ⟨w₀, ⟨hw₀, hEq₀.symm.trans_le hzc⟩, hb₀⟩
    · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
      exact ⟨mem_convexHull_iff_exists_simplexWeights.mpr ⟨w, hw, rfl⟩,
        (simplexRoof_le_of_mem_fiber hw rfl).trans hwc⟩
  rw [heq]
  exact (((isCompact_simplexWeights V).inter_right
    (isClosed_Iic.preimage (continuous_simplexLinearCost V J₀))).image
      (continuous_simplexBarycenter V)).isClosed

private lemma le_simplexRoof_of_convexOn {V : Finset F} {Z : Set F} {J₀ : F → ℝ}
    (hJ₀ : ConvexOn ℝ Z J₀) (hVZ : (V : Set F) ⊆ Z) {z : F}
    (hz : z ∈ convexHull ℝ (V : Set F)) :
    J₀ z ≤ simplexRoof V J₀ z := by
  obtain ⟨w₀, hw₀, hb₀, hEq₀, -⟩ := exists_simplexWeights_eq_simplexRoof (J₀ := J₀) hz
  calc
    J₀ z = J₀ (∑ v : V, w₀ v • v.val) := by rw [← hb₀, simplexBarycenter]
    _ ≤ ∑ v : V, w₀ v * J₀ v.val := by
        simpa only [smul_eq_mul] using
          hJ₀.map_sum_le (t := Finset.univ) (fun v _ ↦ hw₀.1 v) hw₀.2 (fun v _ ↦ hVZ v.property)
    _ = simplexRoof V J₀ z := by rw [hEq₀, simplexLinearCost]

private lemma simplexRoof_eq_of_mem {V : Finset F} {Z : Set F} {J₀ : F → ℝ}
    (hJ₀ : ConvexOn ℝ Z J₀) (hVZ : (V : Set F) ⊆ Z) {v : F} (hv : v ∈ V) :
    simplexRoof V J₀ v = J₀ v := by
  classical
  refine le_antisymm ?_ (le_simplexRoof_of_convexOn hJ₀ hVZ (subset_convexHull ℝ (V : Set F) hv))
  let v₀ : V := ⟨v, hv⟩
  let w : V → ℝ := Pi.single v₀ 1
  have hw : w ∈ simplexWeights V := ⟨fun u ↦ by
      by_cases h : u = v₀
      · subst h; simp [w]
      · simp [w, Pi.single_eq_of_ne h],
    by rw [Fintype.sum_eq_single v₀ (fun u hu ↦ by simp [w, Pi.single_eq_of_ne hu])]; simp [w]⟩
  have hb : simplexBarycenter V w = v := by
    rw [simplexBarycenter, Fintype.sum_eq_single v₀
      (fun u hu ↦ by simp [w, Pi.single_eq_of_ne hu])]
    simp [w, v₀]
  have hcost : simplexLinearCost V J₀ w = J₀ v := by
    rw [simplexLinearCost, Fintype.sum_eq_single v₀
      (fun u hu ↦ by simp [w, Pi.single_eq_of_ne hu])]
    simp [w, v₀]
  exact (simplexRoof_le_of_mem_fiber hw hb).trans_eq hcost

end NormedRoof

end SimplexRoof

/-! ### Quadratic regularization and closed constraint thickening -/

section Regularization

section NormedReg

variable {F : Type*} [NormedAddCommGroup F]

private def quadReg (Jhat : F → ℝ) (δ : ℝ) (z : F) : ℝ :=
  Jhat z + δ * ‖z‖ ^ 2

private lemma lowerSemicontinuousOn_quadReg {P : Set F} {Jhat : F → ℝ}
    (hJhat : LowerSemicontinuousOn Jhat P) (δ : ℝ) :
    LowerSemicontinuousOn (quadReg Jhat δ) P :=
  hJhat.add (by fun_prop : Continuous fun z : F ↦ δ * ‖z‖ ^ 2).continuousOn.lowerSemicontinuousOn

private lemma exists_pos_forall_dist_quadReg_lt
    {P C : Set F} {Jhat : F → ℝ} (hJhat_lsc : LowerSemicontinuousOn Jhat P)
    (hCP : C ⊆ P) (hC_comp : IsCompact C) {z₀ : F} (hz₀_mem : z₀ ∈ C)
    (hz₀_min : IsMinOn Jhat C z₀) (hz₀_uniq : ∀ z ∈ C, IsMinOn Jhat C z → z = z₀)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ z ∈ C, IsMinOn (quadReg Jhat δ) C z → dist z z₀ < η := by
  let K : Set F := C ∩ (Metric.ball z₀ η)ᶜ
  have hK_comp : IsCompact K := hC_comp.inter_right Metric.isOpen_ball.isClosed_compl
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨1, zero_lt_one, fun _ _ _ z hzC _ ↦ ?_⟩
    by_contra hnot
    have hzK : z ∈ K := ⟨hzC, hnot⟩
    rw [hK_empty] at hzK; exact hzK
  · obtain ⟨w, hwK, hw_min⟩ :=
      (hJhat_lsc.mono (Set.inter_subset_left.trans hCP)).exists_isMinOn hK_ne hK_comp
    have hw_ne : w ≠ z₀ := fun h ↦ hwK.2 (h ▸ Metric.mem_ball_self hη)
    have hlt_w : Jhat z₀ < Jhat w := lt_of_le_of_ne (hz₀_min hwK.1) fun hEq ↦
      hw_ne (hz₀_uniq w hwK.1 fun _ hy ↦ hEq.symm.trans_le (hz₀_min hy))
    let gap := Jhat w - Jhat z₀
    have hgap : 0 < gap := sub_pos.mpr hlt_w
    have hdenom : 0 < ‖z₀‖ ^ 2 + 1 := by positivity
    let δ₀ := (gap / 2) / (‖z₀‖ ^ 2 + 1)
    have hδ₀ : 0 < δ₀ := div_pos (half_pos hgap) hdenom
    refine ⟨δ₀, hδ₀, fun δ _ hδ_le z hzC hz_min ↦ ?_⟩
    by_contra hnot
    have hJw_le : Jhat w ≤ Jhat z := hw_min ⟨hzC, hnot⟩
    have hδ_bound : δ * ‖z₀‖ ^ 2 < gap := by
      calc
        δ * ‖z₀‖ ^ 2 ≤ δ₀ * (‖z₀‖ ^ 2 + 1) :=
          mul_le_mul hδ_le (by linarith) (sq_nonneg _) hδ₀.le
        _ = gap / 2 := div_mul_cancel₀ (gap / 2) hdenom.ne'
        _ < gap := half_lt_self hgap
    have hz_sq : 0 ≤ δ * ‖z‖ ^ 2 := by positivity
    have hreg_lt : quadReg Jhat δ z₀ < quadReg Jhat δ z := by dsimp only [quadReg]; linarith
    exact (hz_min hz₀_mem).not_gt hreg_lt

private def thickenedPolytope (P S : Set F) (r : ℝ) : Set F :=
  {z ∈ P | Metric.infDist z S ≤ r}

private lemma isCompact_thickenedPolytope {P S : Set F} (hP_comp : IsCompact P) (r : ℝ) :
    IsCompact (thickenedPolytope P S r) :=
  hP_comp.inter_right (isClosed_Iic.preimage (Metric.continuous_infDist_pt S))

private lemma isClosed_thickenedPolytope {P S : Set F} (hP_comp : IsCompact P) (r : ℝ) :
    IsClosed (thickenedPolytope P S r) :=
  (isCompact_thickenedPolytope hP_comp r).isClosed

end NormedReg

section NormedSpaceReg

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma convexOn_infDist_of_isCompact {S : Set F} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) :
    ConvexOn ℝ Set.univ (fun z : F ↦ Metric.infDist z S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨sx, hsx, hdx⟩ := hS_comp.exists_infDist_eq_dist hS_ne x
  obtain ⟨sy, hsy, hdy⟩ := hS_comp.exists_infDist_eq_dist hS_ne y
  calc
    Metric.infDist (a • x + b • y) S
      ≤ dist (a • x + b • y) (a • sx + b • sy) :=
        Metric.infDist_le_dist_of_mem (hS_conv hsx hsy ha hb hab)
    _ = ‖a • (x - sx) + b • (y - sy)‖ := by rw [dist_eq_norm]; congr 1; module
    _ ≤ ‖a • (x - sx)‖ + ‖b • (y - sy)‖ := norm_add_le _ _
    _ = a • Metric.infDist x S + b • Metric.infDist y S := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          hdx, hdy, dist_eq_norm, dist_eq_norm, smul_eq_mul, smul_eq_mul]

private lemma convex_thickenedPolytope {P S : Set F} (hP_conv : Convex ℝ P)
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) (r : ℝ) :
    Convex ℝ (thickenedPolytope P S r) :=
  ((convexOn_infDist_of_isCompact hS_comp hS_conv hS_ne).subset (Set.subset_univ P)
    hP_conv).convex_le r

private lemma exists_pos_forall_dist_thickened_lt
    {G : Type*} [PseudoMetricSpace G]
    {M : ℕ} {P : Set G} (hP_comp : IsCompact P)
    {Pj : Fin M → Set G} (hPj_closed : ∀ j, IsClosed (Pj j)) (hPj_ne : ∀ j, (Pj j).Nonempty)
    {J₁ : G → ℝ} (hJ₁_lsc : LowerSemicontinuousOn J₁ P)
    (A : Finset (Fin M)) {z₁ : G}
    (hz₁_uniq : ∀ z ∈ P ∩ ⋂ j ∈ A, Pj j, J₁ z ≤ J₁ z₁ → z = z₁)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ > 0, ∀ z ∈ P, J₁ z ≤ J₁ z₁ →
      (∀ j ∈ A, Metric.infDist z (Pj j) ≤ r₀) → dist z z₁ < η := by
  let S : Set G := (P ∩ J₁ ⁻¹' Set.Iic (J₁ z₁)) ∩ (Metric.ball z₁ η)ᶜ
  have hS_comp : IsCompact S :=
    (hJ₁_lsc.isCompact_inter_preimage_Iic hP_comp (J₁ z₁)).inter_right
      Metric.isOpen_ball.isClosed_compl
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun z hzP hzJ _ ↦ ?_⟩
    by_contra hnot
    have hzS : z ∈ S := ⟨⟨hzP, hzJ⟩, hnot⟩
    rw [hS_empty] at hzS; exact hzS
  · let g : G → ℝ := fun z ↦ ∑ j ∈ A, Metric.infDist z (Pj j)
    have hg_cont : Continuous g := by
      have hterm : ∀ j, Continuous (fun z : G ↦ Metric.infDist z (Pj j)) :=
        fun j ↦ Metric.continuous_infDist_pt (Pj j)
      dsimp only [g]; fun_prop
    obtain ⟨w, hwS, hw_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
    have hgw_pos : 0 < g w := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg) fun hzero ↦ ?_
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
        fun _ _ ↦ Metric.infDist_nonneg).mp hzero.symm
      have hw_mem : w ∈ P ∩ ⋂ j ∈ A, Pj j := ⟨hwS.1.1, Set.mem_iInter₂.mpr fun j hj ↦
        ((hPj_closed j).mem_iff_infDist_zero (hPj_ne j)).mpr (hall_zero j hj)⟩
      exact hwS.2 (hz₁_uniq w hw_mem hwS.1.2 ▸ Metric.mem_ball_self hη)
    have hdenom : 0 < (#A : ℝ) + 1 := by positivity
    let r₀ := g w / ((#A : ℝ) + 1)
    refine ⟨r₀, div_pos hgw_pos hdenom, fun z hzP hzJ hdist ↦ ?_⟩
    by_contra hnot
    have hgw_le : g w ≤ g z := hw_min ⟨⟨hzP, hzJ⟩, hnot⟩
    have hgz_lt : g z < g w := by
      calc
        g z ≤ ∑ _j ∈ A, r₀ := Finset.sum_le_sum hdist
        _ = (#A : ℝ) * r₀ := by simp
        _ < ((#A : ℝ) + 1) * r₀ := by
            have hr₀ : 0 < r₀ := div_pos hgw_pos hdenom
            nlinarith
        _ = g w := mul_div_cancel₀ (g w) hdenom.ne'
    exact hgw_le.not_gt hgz_lt

private lemma eq_of_isMinOn_erase_of_infDist_lt
    {M : ℕ} {P : Set F} (hP_conv : Convex ℝ P)
    {Pj : Fin M → Set F} (hPj_comp : ∀ i, IsCompact (Pj i))
    (hPj_conv : ∀ i, Convex ℝ (Pj i)) (hPj_ne : ∀ i, (Pj i).Nonempty)
    {r : Fin M → ℝ} {J₁ : F → ℝ} (hJ₁_strict : StrictConvexOn ℝ P J₁)
    {B : Finset (Fin M)} {j : Fin M} {zbar z' : F}
    (hzbar_mem : zbar ∈ P ∩ ⋂ i ∈ B, thickenedPolytope P (Pj i) (r i))
    (hzbar_min : IsMinOn J₁ (P ∩ ⋂ i ∈ B, thickenedPolytope P (Pj i) (r i)) zbar)
    (hslack : Metric.infDist zbar (Pj j) < r j)
    (hz'_mem : z' ∈ P ∩ ⋂ i ∈ B.erase j, thickenedPolytope P (Pj i) (r i))
    (hz'_min : IsMinOn J₁ (P ∩ ⋂ i ∈ B.erase j, thickenedPolytope P (Pj i) (r i)) z') :
    z' = zbar := by
  classical
  by_contra hne
  have hJ_le : J₁ z' ≤ J₁ zbar := hz'_min
    ⟨hzbar_mem.1, Set.biInter_subset_biInter_left (Finset.erase_subset j B) hzbar_mem.2⟩
  let gap := r j - Metric.infDist zbar (Pj j)
  have hgap : 0 < gap := sub_pos.mpr hslack
  have hdenom : 0 < ‖z' - zbar‖ + 1 := by positivity
  let t : ℝ := min (1 / 2) (gap / (‖z' - zbar‖ + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgap hdenom)
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
  let zt : F := (1 - t) • zbar + t • z'
  have hzt_P : zt ∈ P := hP_conv hzbar_mem.1 hz'_mem.1 h1t_pos.le ht_pos.le hsum_t
  have hdist_zt : dist zt zbar ≤ gap := by
    have hdiff : zt - zbar = t • (z' - zbar) := by dsimp only [zt]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc
      t * ‖z' - zbar‖ ≤ (gap / (‖z' - zbar‖ + 1)) * (‖z' - zbar‖ + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (norm_nonneg _) (div_pos hgap hdenom).le
      _ = gap := div_mul_cancel₀ gap hdenom.ne'
  have hzt_j : zt ∈ thickenedPolytope P (Pj j) (r j) := by
    refine ⟨hzt_P, ?_⟩
    have hlip : Metric.infDist zt (Pj j) ≤ Metric.infDist zbar (Pj j) + dist zt zbar :=
      Metric.infDist_le_infDist_add_dist
    linarith
  have hzt_B : zt ∈ P ∩ ⋂ i ∈ B, thickenedPolytope P (Pj i) (r i) := by
    refine ⟨hzt_P, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
    by_cases hij : i = j
    · exact hij ▸ hzt_j
    · exact (convex_thickenedPolytope hP_conv (hPj_comp i) (hPj_conv i) (hPj_ne i) (r i))
        (Set.mem_iInter₂.mp hzbar_mem.2 i hi)
        (Set.mem_iInter₂.mp hz'_mem.2 i (Finset.mem_erase.mpr ⟨hij, hi⟩))
        h1t_pos.le ht_pos.le hsum_t
  have hstrict := hJ₁_strict.2 hzbar_mem.1 hz'_mem.1 (Ne.symm hne) h1t_pos ht_pos hsum_t
  simp only [smul_eq_mul] at hstrict
  have hJ_lt : J₁ zt < J₁ zbar := by
    calc
      J₁ zt < (1 - t) * J₁ zbar + t * J₁ z' := hstrict
      _ ≤ (1 - t) * J₁ zbar + t * J₁ zbar :=
          add_le_add_right (mul_le_mul_of_nonneg_left hJ_le ht_pos.le) _
      _ = J₁ zbar := by ring
  exact (hzbar_min hzt_B).not_gt hJ_lt

end NormedSpaceReg

section InnerProductReg

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma strictConvexOn_quadReg {P : Set F} {Jhat : F → ℝ} (hJhat : ConvexOn ℝ P Jhat)
    {δ : ℝ} (hδ : 0 < δ) :
    StrictConvexOn ℝ P (quadReg Jhat δ) := by
  have hstrong : StrongConvexOn P (2 * δ) (quadReg Jhat δ) := by
    rw [strongConvexOn_iff_convex]
    exact hJhat.congr fun _ _ ↦ by simp only [quadReg]; ring
  exact hstrong.strictConvexOn (by positivity)

private lemma existsUnique_isMinOn_quadReg {P C : Set F} {Jhat : F → ℝ}
    (hJhat_conv : ConvexOn ℝ P Jhat) (hJhat_lsc : LowerSemicontinuousOn Jhat P)
    {δ : ℝ} (hδ : 0 < δ) (hCP : C ⊆ P) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_ne : C.Nonempty) :
    ∃! z, z ∈ C ∧ IsMinOn (quadReg Jhat δ) C z := by
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    ((lowerSemicontinuousOn_quadReg hJhat_lsc δ).mono hCP).exists_isMinOn hC_ne hC_comp
  have hstrict := (strictConvexOn_quadReg hJhat_conv hδ).subset hCP hC_conv
  exact ⟨z₀, ⟨hz₀_mem, hz₀_min⟩, fun z hz ↦ hstrict.eq_of_isMinOn hz.2 hz₀_min hz.1 hz₀_mem⟩

end InnerProductReg

end Regularization

/-! ### Support-family intersection closure and hypergeometric violation bound -/

section EuclideanCore

private lemma infinite_Ioo {a b : ℝ} (hab : a < b) : Infinite (Set.Ioo a b) := by
  let f : ℕ → Set.Ioo a b := fun n ↦
    ⟨a + (b - a) / ((n : ℝ) + 2),
      by
        have hpos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hab) (by positivity)
        linarith,
      by
        have hlt := div_lt_self (sub_pos.mpr hab) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
        linarith⟩
  refine Infinite.of_injective f fun n₁ n₂ hEq ↦ ?_
  have hval := congr_arg Subtype.val hEq
  dsimp only [f] at hval
  have hsub : (b - a) / ((n₁ : ℝ) + 2) = (b - a) / ((n₂ : ℝ) + 2) := by linarith
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hd1 : ((n₁ : ℝ) + 2) ≠ 0 := by positivity
  have hd2 : ((n₂ : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hba, hd1, hd2] at hsub
  exact Nat.cast_injective (by linarith : (n₁ : ℝ) = (n₂ : ℝ))

private lemma inf'_mem_of_inter_closed
    {α : Type*} [DecidableEq α] {S : Finset (Finset α)} (hS : S.Nonempty)
    (h_inter : ∀ {B₁ B₂}, B₁ ∈ S → B₂ ∈ S → B₁ ∩ B₂ ∈ S) :
    S.inf' hS id ∈ S := by
  suffices ∀ (T : Finset (Finset α)) (hT : T.Nonempty), T ⊆ S → T.inf' hT id ∈ S from
    this S hS Subset.rfl
  intro T
  induction T using Finset.cons_induction with
  | empty => intro hT _; exact (Finset.not_nonempty_empty hT).elim
  | cons a U ha ih =>
    intro _ hsub
    have haS : a ∈ S := hsub (Finset.mem_cons_self a U)
    rcases U.eq_empty_or_nonempty with rfl | hU
    · simpa using haS
    · rw [Finset.inf'_cons hU]
      exact h_inter haS (ih hU ((Finset.subset_cons ha).trans hsub))

/-- Active support intersection closure and Boolean interval-partition counting for a thickened,
strictly convex program satisfying coordinate-graph avoidance. -/
private lemma ncard_violation_ge_le_of_strictConvex_avoidance
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP_conv : Convex ℝ P)
    {Pj : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    (hPj_comp : ∀ j, IsCompact (Pj j)) (hPj_conv : ∀ j, Convex ℝ (Pj j))
    (hPj_ne : ∀ j, (Pj j).Nonempty)
    {r : Fin M → ℝ} {J₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hJ₁_strict : StrictConvexOn ℝ P J₁)
    {zt : Finset (Fin M) → EuclideanSpace ℝ (Fin d)}
    (hzt_mem : ∀ W, zt W ∈ P ∩ ⋂ i ∈ W, thickenedPolytope P (Pj i) (r i))
    (hzt_min : ∀ W, IsMinOn J₁ (P ∩ ⋂ i ∈ W, thickenedPolytope P (Pj i) (r i)) (zt W))
    (hzt_uniq : ∀ W y, y ∈ P ∩ ⋂ i ∈ W, thickenedPolytope P (Pj i) (r i) →
      IsMinOn J₁ (P ∩ ⋂ i ∈ W, thickenedPolytope P (Pj i) (r i)) y → y = zt W)
    (havoid : ∀ (B : Finset (Fin M)) (j : Fin M), #B ≤ d → j ∉ B →
      Metric.infDist (zt B) (Pj j) ≠ r j)
    {K : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {zstar : Finset (Fin M) → EuclideanSpace ℝ (Fin d)}
    (hviol_preserved : ∀ A ∈ (Finset.univ : Finset (Fin M)).powersetCard N, ∀ j : Fin M,
      zstar A ∉ K j → zt A ∉ thickenedPolytope P (Pj j) (r j)) :
    {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zstar A ∉ K j}.ncard}.ncard ≤
      hypergeomScenarioTail M N d k := by
  classical
  let K' : Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ thickenedPolytope P (Pj i) (r i)
  let Ftilde : Finset (Fin M) → Set (EuclideanSpace ℝ (Fin d)) := fun W ↦ P ∩ ⋂ i ∈ W, K' i
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  let FW : Finset (Fin M) → Finset (Finset (Fin M)) :=
    fun W ↦ W.powerset.filter fun B ↦ #B ≤ d ∧ zt B = zt W
  have hFW_ne : ∀ W : Finset (Fin M), (FW W).Nonempty := fun W ↦ by
    obtain ⟨B, hBW, hB_card, hB_min⟩ :=
      exists_finset_card_le_finrank_isMinOn hP_conv hJ₁_strict.convexOn W
        (fun i _ ↦ convex_thickenedPolytope hP_conv (hPj_comp i) (hPj_conv i) (hPj_ne i) (r i))
        (hzt_mem W) (hzt_min W)
    rw [hfinrank] at hB_card
    have hEq := hzt_uniq B (zt W)
      ⟨(hzt_mem W).1, Set.biInter_subset_biInter_left hBW (hzt_mem W).2⟩ hB_min
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBW, hB_card, hEq.symm⟩⟩
  have hFW_inter : ∀ (W : Finset (Fin M)) {B₁ B₂ : Finset (Fin M)},
      B₁ ∈ FW W → B₂ ∈ FW W → B₁ ∩ B₂ ∈ FW W := by
    intro W B₁ B₂ hB₁
    suffices ∀ (m : ℕ) (B₂ : Finset (Fin M)), #(B₂ \ B₁) = m → B₂ ∈ FW W → B₁ ∩ B₂ ∈ FW W from
      this #(B₂ \ B₁) B₂ rfl
    intro m
    induction m with
    | zero =>
      intro B₂ hm hB₂
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
      rwa [Finset.inter_eq_right.mpr hsub]
    | succ m ih =>
      intro B₂ hm hB₂
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < #(B₂ \ B₁))
      rw [Finset.mem_sdiff] at hj
      have hB₁p := Finset.mem_filter.mp hB₁
      have hB₂p := Finset.mem_filter.mp hB₂
      have hle_r : Metric.infDist (zt W) (Pj j) ≤ r j := by
        have hm₂ : zt B₂ ∈ Ftilde B₂ := hzt_mem B₂
        rw [hB₂p.2.2] at hm₂
        exact (Set.mem_iInter₂.mp hm₂.2 j hj.1).2
      have hslack : Metric.infDist (zt W) (Pj j) < r j :=
        lt_of_le_of_ne hle_r (hB₁p.2.2 ▸ havoid B₁ j hB₁p.2.1 hj.2)
      have herase_eq : zt (B₂.erase j) = zt W :=
        eq_of_isMinOn_erase_of_infDist_lt hP_conv hPj_comp hPj_conv hPj_ne hJ₁_strict
          (hB₂p.2.2 ▸ hzt_mem B₂) (hB₂p.2.2 ▸ hzt_min B₂) hslack
          (hzt_mem (B₂.erase j)) (hzt_min (B₂.erase j))
      have herase_FW : B₂.erase j ∈ FW W := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j B₂).trans (Finset.mem_powerset.mp hB₂p.1)),
          Finset.card_erase_le.trans hB₂p.2.1, herase_eq⟩
      have hsdiff_er : (B₂.erase j) \ B₁ = (B₂ \ B₁).erase j := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard_er : #((B₂.erase j) \ B₁) = m := by
        rw [hsdiff_er, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hj), hm]; omega
      have hinter_er : B₁ ∩ B₂.erase j = B₁ ∩ B₂ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun hxj ↦ hj.2 (hxj ▸ h.1), h.2⟩⟩
      exact hinter_er ▸ ih (B₂.erase j) hcard_er herase_FW
  let botSet : Finset (Fin M) → Finset (Fin M) := fun W ↦ (FW W).inf' (hFW_ne W) id
  let topSet : Finset (Fin M) → Finset (Fin M) := fun W ↦ Finset.univ.filter fun i ↦ zt W ∈ K' i
  have hbot_mem_FW : ∀ W, botSet W ∈ FW W :=
    fun W ↦ inf'_mem_of_inter_closed (hFW_ne W) fun h1 h2 ↦ hFW_inter W h1 h2
  have h_mem : ∀ W, botSet W ⊆ W ∧ W ⊆ topSet W := fun W ↦
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp (hbot_mem_FW W)).1, fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, Set.mem_iInter₂.mp (hzt_mem W).2 i hi⟩⟩
  have h_card : ∀ W, #(botSet W) ≤ d := fun W ↦ (Finset.mem_filter.mp (hbot_mem_FW W)).2.1
  have h_interval : ∀ U W, botSet W ⊆ U → U ⊆ topSet W →
      botSet U = botSet W ∧ topSet U = topSet W := by
    intro U W hBU hUS
    have hbotW_eq : zt (botSet W) = zt W := (Finset.mem_filter.mp (hbot_mem_FW W)).2.2
    have hztW_U : zt W ∈ Ftilde U :=
      ⟨(hzt_mem W).1, Set.mem_iInter₂.mpr fun i hi ↦ (Finset.mem_filter.mp (hUS hi)).2⟩
    have hztW_min_U : IsMinOn J₁ (Ftilde U) (zt W) :=
      (hbotW_eq ▸ hzt_min (botSet W)).of_subset
        (Set.inter_subset_inter_right P (Set.biInter_subset_biInter_left hBU))
    have hztU_eq : zt U = zt W := (hzt_uniq U (zt W) hztW_U hztW_min_U).symm
    have hbotW_in_FWU : botSet W ∈ FW U := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hBU, h_card W, hbotW_eq.trans hztU_eq.symm⟩
    have hp := Finset.mem_filter.mp (hFW_inter U (hbot_mem_FW U) hbotW_in_FWU)
    have hinter_FWW : botSet U ∩ botSet W ∈ FW W := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_right.trans (h_mem W).1),
        hp.2.1, hp.2.2.trans hztU_eq⟩
    exact ⟨Finset.Subset.antisymm (Finset.inf'_le id hbotW_in_FWU)
      ((Finset.inf'_le id hinter_FWW).trans Finset.inter_subset_left),
      by ext i; simp [topSet, hztU_eq]⟩
  let As : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard N
  let targetFinset : Finset (Finset (Fin M)) := As.filter fun A ↦ k ≤ M - #(topSet A)
  have hsub_target :
      {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zstar A ∉ K j}.ncard} ⊆
        (targetFinset : Set (Finset (Fin M))) := by
    rintro A ⟨hAN, hkA⟩
    have hA_As : A ∈ As := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAN⟩
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hA_As, hkA.trans ?_⟩)
    let violA : Finset (Fin M) := Finset.univ.filter fun j ↦ zstar A ∉ K j
    have hset : {j : Fin M | zstar A ∉ K j} = (violA : Set (Fin M)) := by ext j; simp [violA]
    have hviol_sub : violA ⊆ Finset.univ \ topSet A := fun j hj ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, fun htop ↦ hviol_preserved A hA_As j
        (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp htop).2⟩
    rw [hset, Set.ncard_coe_finset]
    exact (Finset.card_le_card hviol_sub).trans_eq (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin])
  exact (Set.ncard_le_ncard hsub_target targetFinset.finite_toSet).trans
    ((Set.ncard_coe_finset targetFinset).le.trans
      (card_powersetCard_compl_topSet_ge_le hd hdN hNM hk h_mem h_card h_interval))

/-- Constraint thickening and curve avoidance on `(0, ηbar)^M` for a quadratically regularized
polytope program `(P, Pj, Jhat, δ, η)`. -/
private lemma ncard_violation_ge_le_of_quadReg_sep
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {P : Set (EuclideanSpace ℝ (Fin d))} (hP_conv : Convex ℝ P) (hP_comp : IsCompact P)
    (hP_ne : P.Nonempty)
    {Pj : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    (hPj_comp : ∀ j, IsCompact (Pj j)) (hPj_conv : ∀ j, Convex ℝ (Pj j))
    (hPj_ne : ∀ j, (Pj j).Nonempty)
    (hW_feas : ∀ W : Finset (Fin M), W.Nonempty → ∃ v ∈ P, ∀ i ∈ W, v ∈ Pj i)
    {Jhat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hJhat_conv : ConvexOn ℝ P Jhat) (hJhat_lsc : LowerSemicontinuousOn Jhat P)
    {δ η : ℝ} (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    {K : Fin M → Set (EuclideanSpace ℝ (Fin d))}
    {zstar : Finset (Fin M) → EuclideanSpace ℝ (Fin d)}
    {z₁ : ∀ A, A ∈ (Finset.univ : Finset (Fin M)).powersetCard N → EuclideanSpace ℝ (Fin d)}
    (hz₁_mem : ∀ A (hA : A ∈ (Finset.univ : Finset (Fin M)).powersetCard N),
      z₁ A hA ∈ P ∩ ⋂ j ∈ A, Pj j)
    (hz₁_min : ∀ A (hA : A ∈ (Finset.univ : Finset (Fin M)).powersetCard N),
      IsMinOn (quadReg Jhat δ) (P ∩ ⋂ j ∈ A, Pj j) (z₁ A hA))
    (hz₁_uniq : ∀ A (hA : A ∈ (Finset.univ : Finset (Fin M)).powersetCard N) (y),
      y ∈ P ∩ ⋂ j ∈ A, Pj j → IsMinOn (quadReg Jhat δ) (P ∩ ⋂ j ∈ A, Pj j) y → y = z₁ A hA)
    (hz₁_sep : ∀ A (hA : A ∈ (Finset.univ : Finset (Fin M)).powersetCard N) (j : Fin M),
      zstar A ∉ K j → 2 * η < Metric.infDist (z₁ A hA) (Pj j)) :
    {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zstar A ∉ K j}.ncard}.ncard ≤
      hypergeomScenarioTail M N d k := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  let As : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard N
  have hAs_nonempty : As.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hNM
  let J₁ : F → ℝ := quadReg Jhat δ
  have hJ₁_strict : StrictConvexOn ℝ P J₁ := strictConvexOn_quadReg hJhat_conv hδ_pos
  have hJ₁_lsc : LowerSemicontinuousOn J₁ P := lowerSemicontinuousOn_quadReg hJhat_lsc δ
  have hr_per_A : ∀ A (hA : A ∈ As), ∃ rA > 0, ∀ z ∈ P, J₁ z ≤ J₁ (z₁ A hA) →
      (∀ j ∈ A, Metric.infDist z (Pj j) ≤ rA) → dist z (z₁ A hA) < η := fun A hA ↦
    exists_pos_forall_dist_thickened_lt hP_comp (fun j ↦ (hPj_comp j).isClosed) hPj_ne hJ₁_lsc A
      (fun z hz hle ↦ hz₁_uniq A hA z hz fun _ hy ↦ hle.trans (hz₁_min A hA hy)) hη_pos
  let rfn : ∀ A, A ∈ As → ℝ := fun A hA ↦ (hr_per_A A hA).choose
  let ηbar : ℝ :=
    min (η / 2)
      (As.attach.inf' (Finset.attach_nonempty_iff.mpr hAs_nonempty) fun A ↦ rfn A.val A.property)
  have hηbar_pos : 0 < ηbar :=
    lt_min (half_pos hη_pos)
      ((Finset.lt_inf'_iff _).mpr fun A _ ↦ (hr_per_A A.val A.property).choose_spec.1)
  have hηbar_lt_η : ηbar < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  let I := Set.Ioo (0 : ℝ) ηbar
  have _ : Infinite I := infinite_Ioo hηbar_pos
  let Ftilde : (Fin M → I) → Finset (Fin M) → Set F :=
    fun ε W ↦ P ∩ ⋂ i ∈ W, thickenedPolytope P (Pj i) (ε i).val
  have hztilde_ex : ∀ (ε : Fin M → I) (W : Finset (Fin M)),
      ∃! z, z ∈ Ftilde ε W ∧ IsMinOn J₁ (Ftilde ε W) z := by
    intro ε W
    have hcomp : IsCompact (Ftilde ε W) :=
      hP_comp.inter_right (isClosed_biInter fun i _ ↦ isClosed_thickenedPolytope hP_comp (ε i).val)
    have hconv : Convex ℝ (Ftilde ε W) :=
      hP_conv.inter (convex_iInter₂ fun i _ ↦
        convex_thickenedPolytope hP_conv (hPj_comp i) (hPj_conv i) (hPj_ne i) (ε i).val)
    have hne : (Ftilde ε W).Nonempty := by
      rcases W.eq_empty_or_nonempty with rfl | hW
      · simpa [Ftilde] using hP_ne
      · obtain ⟨v, hvP, hvW⟩ := hW_feas W hW
        refine ⟨v, hvP, Set.mem_iInter₂.mpr fun i hi ↦ ⟨hvP, ?_⟩⟩
        rw [Metric.infDist_zero_of_mem (hvW i hi)]
        exact (ε i).property.1.le
    exact existsUnique_isMinOn_quadReg hJhat_conv hJhat_lsc hδ_pos Set.inter_subset_left
      hcomp hconv hne
  let ztilde : (Fin M → I) → Finset (Fin M) → F := fun ε W ↦ (hztilde_ex ε W).choose
  have hztilde_spec : ∀ (ε : Fin M → I) (W : Finset (Fin M)),
      (ztilde ε W ∈ Ftilde ε W ∧ IsMinOn J₁ (Ftilde ε W) (ztilde ε W)) ∧
      ∀ y, y ∈ Ftilde ε W ∧ IsMinOn J₁ (Ftilde ε W) y → y = ztilde ε W :=
    fun ε W ↦ (hztilde_ex ε W).choose_spec
  have hztilde_congr : ∀ {ε₁ ε₂ : Fin M → I} {B : Finset (Fin M)},
      (∀ i ∈ B, ε₁ i = ε₂ i) → ztilde ε₁ B = ztilde ε₂ B := by
    intro ε₁ ε₂ B hEq
    have hF_eq : Ftilde ε₁ B = Ftilde ε₂ B := by
      ext z; simp only [Ftilde, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_right fun _ ↦ forall₂_congr fun i hi ↦ by rw [hEq i hi]
    exact (hztilde_spec ε₂ B).2 (ztilde ε₁ B) (hF_eq ▸ (hztilde_spec ε₁ B).1)
  let G := {p : Finset (Fin M) × Fin M // #p.1 ≤ d ∧ p.2 ∉ p.1}
  let c₀ : I := ⟨ηbar / 2, half_pos hηbar_pos, half_lt_self hηbar_pos⟩
  let extEps : ∀ (γ : G), ({r : Fin M // r ≠ γ.val.2} → I) → Fin M → I :=
    fun γ rest r ↦ if hr : r = γ.val.2 then c₀ else rest ⟨r, hr⟩
  let φ : ∀ γ : G, ({r : Fin M // r ≠ γ.val.2} → I) → I := fun γ rest ↦
    let dval := Metric.infDist (ztilde (extEps γ rest) γ.val.1) (Pj γ.val.2)
    if hdval : dval ∈ Set.Ioo (0 : ℝ) ηbar then ⟨dval, hdval⟩ else c₀
  obtain ⟨ε, hε_avoid⟩ := exists_forall_ne_coordGraph (fun γ : G ↦ γ.val.2) φ
  have havoid : ∀ (B : Finset (Fin M)) (j : Fin M), #B ≤ d → j ∉ B →
      Metric.infDist (ztilde ε B) (Pj j) ≠ (ε j).val := by
    intro B j hBd hjB hEq
    let γ : G := ⟨(B, j), hBd, hjB⟩
    have hcongr : ztilde (extEps γ (fun r ↦ ε r.val)) B = ztilde ε B :=
      hztilde_congr fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hjB (h ▸ hi)
        simp [extEps, γ, hij]
    have hdval_mem : Metric.infDist (ztilde (extEps γ (fun r ↦ ε r.val)) B) (Pj j) ∈
        Set.Ioo (0 : ℝ) ηbar := by rw [hcongr, hEq]; exact (ε j).property
    refine hε_avoid γ (Subtype.ext ?_)
    simp only [φ, γ, hdval_mem, ↓reduceDIte]; rw [hcongr, hEq]
  refine ncard_violation_ge_le_of_strictConvex_avoidance hd hdN hNM hk hP_conv
    hPj_comp hPj_conv hPj_ne hJ₁_strict
    (fun W ↦ (hztilde_spec ε W).1.1) (fun W ↦ (hztilde_spec ε W).1.2)
    (fun W y hy hm ↦ (hztilde_spec ε W).2 y ⟨hy, hm⟩) havoid
    fun A hA j hnotK hmemK' ↦ ?_
  have h2η := hz₁_sep A hA j hnotK
  have hz₁_F : z₁ A hA ∈ Ftilde ε A := ⟨(hz₁_mem A hA).1, Set.mem_iInter₂.mpr fun i hi ↦
    ⟨(hz₁_mem A hA).1, by
      rw [Metric.infDist_zero_of_mem (Set.mem_iInter₂.mp (hz₁_mem A hA).2 i hi)]
      exact (ε i).property.1.le⟩⟩
  have hrA_le : ∀ i ∈ A, Metric.infDist (ztilde ε A) (Pj i) ≤ rfn A hA := fun i hi ↦ by
    have hi_mem := Set.mem_iInter₂.mp (hztilde_spec ε A).1.1.2 i hi
    have hηbar_rA : ηbar ≤ rfn A hA := (min_le_right _ _).trans
      (Finset.inf'_le (fun B : {B // B ∈ As} ↦ rfn B.val B.property) (Finset.mem_attach As ⟨A, hA⟩))
    exact hi_mem.2.trans ((ε i).property.2.le.trans hηbar_rA)
  have hdist_zt : dist (ztilde ε A) (z₁ A hA) < η :=
    (hr_per_A A hA).choose_spec.2 (ztilde ε A) (hztilde_spec ε A).1.1.1
      ((hztilde_spec ε A).1.2 hz₁_F) hrA_le
  have htri : Metric.infDist (z₁ A hA) (Pj j) ≤
      Metric.infDist (ztilde ε A) (Pj j) + dist (ztilde ε A) (z₁ A hA) := by
    simpa only [dist_comm] using
      Metric.infDist_le_infDist_add_dist (x := z₁ A hA) (y := ztilde ε A) (s := Pj j)
  have hε_lt : (ε j).val < η := (ε j).property.2.trans hηbar_lt_η
  have hle_ε : Metric.infDist (ztilde ε A) (Pj j) ≤ (ε j).val := hmemK'.2
  linarith

/-- Euclidean-space core of the finite-sample hypergeometric scenario violation bound. -/
private lemma ncard_violation_ge_le_hypergeomScenarioTail_euclidean
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZ : Convex ℝ Z)
    {J₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hJ₀ : ConvexOn ℝ Z J₀)
    {K : Fin M → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ j, Convex ℝ (K j))
    {zstar : Finset (Fin M) → EuclideanSpace ℝ (Fin d)}
    (hz_mem : ∀ W : Finset (Fin M), W.Nonempty → zstar W ∈ Z ∩ ⋂ j ∈ W, K j)
    (hz_min : ∀ W : Finset (Fin M), W.Nonempty →
      IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) (zstar W))
    (hz_uniq : ∀ W : Finset (Fin M), W.Nonempty →
      ∀ z ∈ Z ∩ ⋂ j ∈ W, K j, IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z → z = zstar W) :
    {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zstar A ∉ K j}.ncard}.ncard ≤
      hypergeomScenarioTail M N d k := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (hdN.trans hNM)
  let V : Finset F := (Finset.univ.filter Finset.Nonempty).image zstar
  have hVZ : (V : Set F) ⊆ Z := fun v hv ↦ by
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact (hz_mem W (Finset.mem_filter.mp hW).2).1
  let P : Set F := convexHull ℝ (V : Set F)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (V : Set F)
  have hP_comp : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hzstar_mem_V : ∀ {W : Finset (Fin M)}, W.Nonempty → zstar W ∈ V :=
    fun hW ↦ Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩, rfl⟩
  have hP_ne : P.Nonempty :=
    ⟨zstar {⟨0, hM_pos⟩}, subset_convexHull ℝ (V : Set F)
      (hzstar_mem_V (Finset.singleton_nonempty _))⟩
  have hPZ : P ⊆ Z := convexHull_min hVZ hZ
  let Vj : Fin M → Finset F := fun j ↦ V.filter fun v ↦ v ∈ K j
  let Pj : Fin M → Set F := fun j ↦ convexHull ℝ (Vj j : Set F)
  have hPj_sub_K : ∀ j, Pj j ⊆ K j := fun j ↦
    convexHull_min (fun _ hv ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2) (hK j)
  have hPj_conv : ∀ j, Convex ℝ (Pj j) := fun j ↦ convex_convexHull ℝ (Vj j : Set F)
  have hPj_comp : ∀ j, IsCompact (Pj j) := fun j ↦ (Vj j).finite_toSet.isCompact_convexHull ℝ
  have hzstar_mem_Pj_iff : ∀ {W : Finset (Fin M)} (hW : W.Nonempty) (j : Fin M),
      zstar W ∈ Pj j ↔ zstar W ∈ K j := fun hW j ↦
    ⟨fun h ↦ hPj_sub_K j h,
      fun h ↦ subset_convexHull ℝ (Vj j : Set F) (Finset.mem_filter.mpr ⟨hzstar_mem_V hW, h⟩)⟩
  have hPj_ne : ∀ j, (Pj j).Nonempty := fun j ↦
    ⟨zstar {j}, (hzstar_mem_Pj_iff (Finset.singleton_nonempty j) j).mpr
      (Set.mem_iInter₂.mp (hz_mem {j} (Finset.singleton_nonempty j)).2 j
        (Finset.mem_singleton_self j))⟩
  let Jhat : F → ℝ := simplexRoof V J₀
  have hJhat_conv : ConvexOn ℝ P Jhat := convexOn_simplexRoof V J₀
  have hJhat_lsc : LowerSemicontinuousOn Jhat P := lowerSemicontinuousOn_simplexRoof V J₀
  let CP : Finset (Fin M) → Set F := fun W ↦ P ∩ ⋂ j ∈ W, Pj j
  have hCP_comp : ∀ W, IsCompact (CP W) :=
    fun W ↦ hP_comp.inter_right (isClosed_biInter fun j _ ↦ (hPj_comp j).isClosed)
  have hCP_conv : ∀ W, Convex ℝ (CP W) :=
    fun W ↦ hP_conv.inter (convex_iInter₂ fun j _ ↦ hPj_conv j)
  have hzstar_CP_mem : ∀ {W : Finset (Fin M)}, W.Nonempty → zstar W ∈ CP W := fun {W} hW ↦
    ⟨subset_convexHull ℝ (V : Set F) (hzstar_mem_V hW), Set.mem_iInter₂.mpr fun j hj ↦
      (hzstar_mem_Pj_iff hW j).mpr (Set.mem_iInter₂.mp (hz_mem W hW).2 j hj)⟩
  have hzstar_CP_min : ∀ {W : Finset (Fin M)}, W.Nonempty → IsMinOn Jhat (CP W) (zstar W) :=
    fun {W} hW ↦ isMinOn_iff.mpr fun z hz ↦ by
      dsimp only [Jhat]
      rw [simplexRoof_eq_of_mem hJ₀ hVZ (hzstar_mem_V hW)]
      exact (hz_min W hW ⟨hPZ hz.1, Set.mem_iInter₂.mpr fun j hj ↦
        hPj_sub_K j (Set.mem_iInter₂.mp hz.2 j hj)⟩).trans
          (le_simplexRoof_of_convexOn hJ₀ hVZ hz.1)
  have hzstar_CP_uniq : ∀ {W : Finset (Fin M)}, W.Nonempty →
      ∀ z ∈ CP W, IsMinOn Jhat (CP W) z → z = zstar W := by
    intro W hW z hz hz_min_hat
    have hle : J₀ z ≤ J₀ (zstar W) :=
      (le_simplexRoof_of_convexOn hJ₀ hVZ hz.1).trans
        ((hz_min_hat (hzstar_CP_mem hW)).trans_eq (simplexRoof_eq_of_mem hJ₀ hVZ (hzstar_mem_V hW)))
    exact hz_uniq W hW z ⟨hPZ hz.1, Set.mem_iInter₂.mpr fun j hj ↦
      hPj_sub_K j (Set.mem_iInter₂.mp hz.2 j hj)⟩ fun _ hy ↦ hle.trans (hz_min W hW hy)
  let As : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard N
  have hAs_ne_mem : ∀ {A}, A ∈ As → A.Nonempty := fun hA ↦ by
    rw [Finset.mem_powersetCard] at hA; exact Finset.card_pos.mp (by omega)
  let violPairs : Finset (Finset (Fin M) × Fin M) :=
    (As ×ˢ Finset.univ).filter fun p ↦ zstar p.1 ∉ Pj p.2
  let η : ℝ := if hvp : violPairs.Nonempty then
      (violPairs.inf' hvp fun p ↦ Metric.infDist (zstar p.1) (Pj p.2)) / 3 else 1
  have hη_pos : 0 < η := by
    dsimp only [η]; split_ifs with hvp
    · refine div_pos ((Finset.lt_inf'_iff hvp).mpr fun p hp ↦ ?_) (by norm_num)
      exact ((hPj_comp p.2).isClosed.notMem_iff_infDist_pos (hPj_ne p.2)).mp
        (Finset.mem_filter.mp hp).2
    · exact zero_lt_one
  have hη_sep : ∀ A ∈ As, ∀ j : Fin M, zstar A ∉ Pj j →
      3 * η ≤ Metric.infDist (zstar A) (Pj j) := by
    intro A hA j hnot
    have hp : (A, j) ∈ violPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, Finset.mem_univ j⟩, hnot⟩
    have hvp : violPairs.Nonempty := ⟨(A, j), hp⟩
    have hη_eq : η = (violPairs.inf' hvp fun p ↦ Metric.infDist (zstar p.1) (Pj p.2)) / 3 := by
      simp [η, hvp]
    have hle := Finset.inf'_le (fun p : Finset (Fin M) × Fin M ↦
      Metric.infDist (zstar p.1) (Pj p.2)) hp
    linarith
  have hδ_per_A : ∀ A ∈ As, ∃ δA > 0, ∀ δ, 0 < δ → δ ≤ δA →
      ∀ z ∈ CP A, IsMinOn (quadReg Jhat δ) (CP A) z → dist z (zstar A) < η := fun A hA ↦
    exists_pos_forall_dist_quadReg_lt hJhat_lsc Set.inter_subset_left (hCP_comp A)
      (hzstar_CP_mem (hAs_ne_mem hA)) (hzstar_CP_min (hAs_ne_mem hA))
      (hzstar_CP_uniq (hAs_ne_mem hA)) hη_pos
  have hAs_nonempty : As.Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hNM
  let δfn : ∀ A, A ∈ As → ℝ := fun A hA ↦ (hδ_per_A A hA).choose
  let δ : ℝ :=
    As.attach.inf' (Finset.attach_nonempty_iff.mpr hAs_nonempty) fun A ↦ δfn A.val A.property
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff _).mpr fun A _ ↦ (hδ_per_A A.val A.property).choose_spec.1
  have hz₁_ex : ∀ A ∈ As, ∃! z, z ∈ CP A ∧ IsMinOn (quadReg Jhat δ) (CP A) z := fun A hA ↦
    existsUnique_isMinOn_quadReg hJhat_conv hJhat_lsc hδ_pos Set.inter_subset_left (hCP_comp A)
      (hCP_conv A) ⟨zstar A, hzstar_CP_mem (hAs_ne_mem hA)⟩
  let z₁ : ∀ A, A ∈ As → F := fun A hA ↦ (hz₁_ex A hA).choose
  have hz₁_spec : ∀ A (hA : A ∈ As),
      (z₁ A hA ∈ CP A ∧ IsMinOn (quadReg Jhat δ) (CP A) (z₁ A hA)) ∧
      ∀ y, y ∈ CP A ∧ IsMinOn (quadReg Jhat δ) (CP A) y → y = z₁ A hA :=
    fun A hA ↦ (hz₁_ex A hA).choose_spec
  refine ncard_violation_ge_le_of_quadReg_sep hd hdN hNM hk hP_conv hP_comp hP_ne
    hPj_comp hPj_conv hPj_ne
    (fun W hW ↦ ⟨zstar W, (hzstar_CP_mem hW).1,
      fun i hi ↦ Set.mem_iInter₂.mp (hzstar_CP_mem hW).2 i hi⟩)
    hJhat_conv hJhat_lsc hδ_pos hη_pos
    (fun A hA ↦ (hz₁_spec A hA).1.1) (fun A hA ↦ (hz₁_spec A hA).1.2)
    (fun A hA y hy hm ↦ (hz₁_spec A hA).2 y ⟨hy, hm⟩) fun A hA j hnotK ↦ ?_
  have hnotPj : zstar A ∉ Pj j := fun h ↦ hnotK ((hzstar_mem_Pj_iff (hAs_ne_mem hA) j).mp h)
  have hδ_le : δ ≤ δfn A hA :=
    Finset.inf'_le (fun B : {B // B ∈ As} ↦ δfn B.val B.property) (Finset.mem_attach As ⟨A, hA⟩)
  have hdist : dist (z₁ A hA) (zstar A) < η :=
    (hδ_per_A A hA).choose_spec.2 δ hδ_pos hδ_le (z₁ A hA)
      (hz₁_spec A hA).1.1 (hz₁_spec A hA).1.2
  have h3η := hη_sep A hA j hnotPj
  have htri : Metric.infDist (zstar A) (Pj j) ≤
      Metric.infDist (z₁ A hA) (Pj j) + dist (z₁ A hA) (zstar A) := by
    simpa only [dist_comm] using
      Metric.infDist_le_infDist_add_dist (x := zstar A) (y := z₁ A hA) (s := Pj j)
  linarith

end EuclideanCore

public section ViolationBound

/-- Finite-sample hypergeometric scenario violation bound: in a `d`-dimensional real vector space
`E` (`1 ≤ d ≤ N ≤ M`, `1 ≤ k`), if `Z` and `K 0, ..., K (M - 1)` are convex subsets of `E`, `J₀`
is convex on `Z`, and every nonempty subset `W ⊆ Fin M` admits a unique minimizer `zstar W` of
`J₀` over `Z ∩ ⋂ j ∈ W, K j`, then at most `hypergeomScenarioTail M N d k` subsets `A` of
cardinality `N` satisfy `k ≤ {j : Fin M | zstar A ∉ K j}.ncard`. -/
theorem ncard_violation_ge_le_hypergeomScenarioTail
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {M N d k : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) (hNM : N ≤ M) (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = d)
    {Z : Set E} (hZ : Convex ℝ Z) {J₀ : E → ℝ} (hJ₀ : ConvexOn ℝ Z J₀)
    {K : Fin M → Set E} (hK : ∀ j, Convex ℝ (K j))
    {zstar : Finset (Fin M) → E}
    (hz_mem : ∀ W : Finset (Fin M), W.Nonempty → zstar W ∈ Z ∩ ⋂ j ∈ W, K j)
    (hz_min : ∀ W : Finset (Fin M), W.Nonempty →
      IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) (zstar W))
    (hz_uniq : ∀ W : Finset (Fin M), W.Nonempty →
      ∀ z ∈ Z ∩ ⋂ j ∈ W, K j, IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) z → z = zstar W) :
    {A : Finset (Fin M) | #A = N ∧ k ≤ {j : Fin M | zstar A ∉ K j}.ncard}.ncard ≤
      hypergeomScenarioTail M N d k := by
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofFinrankEq E (EuclideanSpace ℝ (Fin d)) (by simp [hdim])
  let Z' : Set (EuclideanSpace ℝ (Fin d)) := e.symm ⁻¹' Z
  let J₀' : EuclideanSpace ℝ (Fin d) → ℝ := J₀ ∘ e.symm
  let K' : Fin M → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ e.symm ⁻¹' K j
  let zstar' : Finset (Fin M) → EuclideanSpace ℝ (Fin d) := fun W ↦ e (zstar W)
  have hZ' : Convex ℝ Z' := hZ.linear_preimage e.symm.toLinearMap
  have hJ₀' : ConvexOn ℝ Z' J₀' := hJ₀.comp_linearMap e.symm.toLinearMap
  have hK' : ∀ j, Convex ℝ (K' j) := fun j ↦ (hK j).linear_preimage e.symm.toLinearMap
  have hz'_mem : ∀ W : Finset (Fin M), W.Nonempty → zstar' W ∈ Z' ∩ ⋂ j ∈ W, K' j := fun W hW ↦
    ⟨by simpa [Z', zstar'] using (hz_mem W hW).1, Set.mem_iInter₂.mpr fun j hj ↦
      by simpa [K', zstar'] using Set.mem_iInter₂.mp (hz_mem W hW).2 j hj⟩
  have hz'_min : ∀ W : Finset (Fin M), W.Nonempty →
      IsMinOn J₀' (Z' ∩ ⋂ j ∈ W, K' j) (zstar' W) := fun W hW y hy ↦ by
    simpa [J₀', zstar'] using hz_min W hW
      ⟨hy.1, Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hy.2 j hj⟩
  have hz'_uniq : ∀ W : Finset (Fin M), W.Nonempty →
      ∀ y ∈ Z' ∩ ⋂ j ∈ W, K' j, IsMinOn J₀' (Z' ∩ ⋂ j ∈ W, K' j) y → y = zstar' W := by
    intro W hW y hy hy_min
    have hyE : e.symm y ∈ Z ∩ ⋂ j ∈ W, K j :=
      ⟨hy.1, Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hy.2 j hj⟩
    have hyE_min : IsMinOn J₀ (Z ∩ ⋂ j ∈ W, K j) (e.symm y) := isMinOn_iff.mpr fun x hx ↦ by
      have hx' : e x ∈ Z' ∩ ⋂ j ∈ W, K' j := ⟨by simpa [Z'] using hx.1,
        Set.mem_iInter₂.mpr fun j hj ↦ by simpa [K'] using Set.mem_iInter₂.mp hx.2 j hj⟩
      simpa [J₀'] using isMinOn_iff.mp hy_min (e x) hx'
    simpa [zstar'] using congr_arg e (hz_uniq W hW (e.symm y) hyE hyE_min)
  simpa [K', zstar'] using ncard_violation_ge_le_hypergeomScenarioTail_euclidean
    hd hdN hNM hk hZ' hJ₀' hK' hz'_mem hz'_min hz'_uniq

end ViolationBound

end PaperLib.ChanceConstrained
