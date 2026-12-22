module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.EarDecomposition

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Derived Matroid of a Linear Representation

This module develops the Longyear / Oxley–Wang derived matroid of a linear representation of a
matroid over a field `F`, establishing uniqueness of circuit dependency vectors up to nonzero
scalar multiples, independence of the derived matroid from the choice of circuit dependency
vectors, independence of circuit families with private elements, the dual-rank formula
`r(N) = r(M^*)`, restriction compatibility, and the isomorphism between the derived matroid of any
representation of `U_{1,n}` (`Matroid.unif 1 n`) and the graphic cycle matroid of the complete
graph `K_n` (`(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid`).

## Main declarations

* `Matroid.circuitVector`, `Matroid.circuitVector_support`,
  `Matroid.circuitVector_linearCombination_eq_zero`, `Matroid.circuitVector_unique_smul`:
  canonical circuit dependency vector in `α →₀ F` of a circuit of `vectorMatroid F v E` and its
  uniqueness up to `Fˣ`-scaling.
* `Matroid.derivedMatroid`, `Matroid.derivedMatroid_ground`, `Matroid.derivedMatroid_indep_iff`,
  `Matroid.derivedMatroid_independent_of_choice`: the derived matroid on ground set
  `{C | (vectorMatroid F v E).IsCircuit C}` and invariance under unit-scaled choices of circuit
  dependency vectors.
* `Matroid.derivedMatroid_indep_of_forall_exists_unique_mem`: a family of circuits in which each
  circuit has an element belonging to no other circuit of the family is independent in
  `derivedMatroid F v E`.
* `Matroid.derivedMatroid_rank_eq_dual_rank`, `Matroid.derivedMatroid_rank_eq_ncard_sub_rank`,
  `Matroid.derivedMatroid_restrict`, `Matroid.derivedMatroid_restrict_sUnion`: dual-rank identity
  `(derivedMatroid F v E).rank = (vectorMatroid F v E)✶.rank` for finite `E` and restriction
  compatibility `derivedMatroid F v R = (derivedMatroid F v E) ↾ {C | M.IsCircuit C ∧ C ⊆ R}`.
* `Matroid.unifOneCircuitEquivCompleteGraphEdge`,
  `Matroid.derivedMatroidUnifOneIsoCycleMatroidCompleteGraph`,
  `Matroid.derivedMatroid_unif_one_iso_cycleMatroid_completeGraph`: isomorphism between the derived
  matroid of any `F`-representation of `unif 1 n` and the cycle matroid of `K_n`.
* `Matroid.derivedMatroid_unif_one_three_zmod_two`, `Matroid.derivedMatroid_unif_one_three_rat`,
  `Matroid.derivedMatroid_unif_one_four_rat`: concrete witnesses on `unif 1 3` and `unif 1 4` over
  `ZMod 2` and `ℚ`.

## References

* Zach Walsh, *A new matroid lift construction and an application to group-labeled graphs*,
  arXiv:2104.08257 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Submodule
open scoped Graph Matroid

namespace Matroid

/-! ### 1. Circuit Dependency Vectors and Uniqueness up to Nonzero Scalar Multiples -/

section CircuitVector

variable {α : Type*} (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Every circuit `C` of `vectorMatroid F v E` admits a finitely supported dependency vector
`c : α →₀ F` with `(↑c.support : Set α) = C` and `Finsupp.linearCombination F v c = 0`. -/
theorem vectorMatroid_exists_finsupp_of_isCircuit {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) :
    ∃ c : α →₀ F, (↑c.support : Set α) = C ∧ Finsupp.linearCombination F v c = 0 := by
  classical
  have hCfin : C.Finite := vectorMatroid_finite_of_isCircuit hC
  obtain ⟨f, hf_mem, _, hsum⟩ :=
    vectorMatroid_exists_sum_eq_zero_of_isCircuit (C := hCfin.toFinset)
      (by rwa [hCfin.coe_toFinset])
  let c : α →₀ F := Finsupp.onFinset hCfin.toFinset (fun a ↦ if a ∈ C then f a else 0)
    (fun a ha ↦ by
      by_contra hnot
      exact ha (ite_eq_right (hCfin.mem_toFinset.not.mp hnot)))
  have hsupp_eq : c.support = hCfin.toFinset := by
    ext a
    simp only [c, Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq, ite_eq_right_iff,
      Classical.not_imp, Set.Finite.mem_toFinset]
    exact ⟨And.left, fun haC ↦ ⟨haC, hf_mem a (hCfin.mem_toFinset.mpr haC)⟩⟩
  refine ⟨c, ?_, ?_⟩
  · rw [hsupp_eq, hCfin.coe_toFinset]
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, hsupp_eq, ← hsum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    simp [c, hCfin.mem_toFinset.mp ha]

/-- Canonical full-support linear dependency vector `c : α →₀ F` of a subset `C : Set α` with
respect to `v : α → V` on ground set `E`: when `C` is a circuit of `vectorMatroid F v E`,
`circuitVector F v E C` has support equal to `C` and satisfies
`Finsupp.linearCombination F v (circuitVector F v E C) = 0`; otherwise it defaults to `0`. -/
noncomputable def circuitVector (v : α → V) (E C : Set α) : α →₀ F :=
  @dite _ ((vectorMatroid F v E).IsCircuit C) (Classical.propDecidable _)
    (fun hC ↦ (vectorMatroid_exists_finsupp_of_isCircuit F hC).choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Matroid.circuitVector`. -/
theorem circuitVector_def (v : α → V) (E C : Set α) :
    circuitVector F v E C =
      @dite _ ((vectorMatroid F v E).IsCircuit C) (Classical.propDecidable _)
        (fun hC ↦ (vectorMatroid_exists_finsupp_of_isCircuit F hC).choose) (fun _ ↦ 0) :=
  rfl

variable {F}

/-- Off the circuits of `vectorMatroid F v E`, `circuitVector F v E C` defaults to `0`. -/
@[simp]
theorem circuitVector_of_not_isCircuit {v : α → V} {E C : Set α}
    (hC : ¬ (vectorMatroid F v E).IsCircuit C) :
    circuitVector F v E C = 0 := by
  rw [circuitVector_def, dite_eq_right hC]

/-- Defining specification of `circuitVector`: for every circuit `C` of `vectorMatroid F v E`,
`circuitVector F v E C` has support `C` and maps to `0` under `Finsupp.linearCombination F v`. -/
theorem circuitVector_spec {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) :
    (↑(circuitVector F v E C).support : Set α) = C ∧
      Finsupp.linearCombination F v (circuitVector F v E C) = 0 := by
  rw [circuitVector_def, dite_eq_left hC]
  exact (vectorMatroid_exists_finsupp_of_isCircuit F hC).choose_spec

/-- As a subset of `α`, the support of `circuitVector F v E C` for a circuit `C` equals `C`. -/
@[simp, grind =]
theorem coe_support_circuitVector {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) :
    (↑(circuitVector F v E C).support : Set α) = C :=
  (circuitVector_spec hC).1

/-- Explicit `Finset` support of `circuitVector F v E C` for a circuit `C`. -/
theorem circuitVector_support {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) (hCfin : C.Finite := hC.finite) :
    (circuitVector F v E C).support = hCfin.toFinset := by
  rw [← Finset.coe_inj, coe_support_circuitVector hC, hCfin.coe_toFinset]

/-- Membership in `(circuitVector F v E C).support` for a circuit `C` is equivalent to `x ∈ C`. -/
theorem mem_support_circuitVector_iff {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) {x : α} :
    x ∈ (circuitVector F v E C).support ↔ x ∈ C := by
  rw [← Finset.mem_coe, coe_support_circuitVector hC]

/-- Coordinate nonvanishing of `circuitVector F v E C` for a circuit `C` characterizes `x ∈ C`. -/
theorem circuitVector_apply_ne_zero_iff {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) {x : α} :
    circuitVector F v E C x ≠ 0 ↔ x ∈ C := by
  rw [← Finsupp.mem_support_iff, mem_support_circuitVector_iff hC]

/-- Coordinate vanishing of `circuitVector F v E C` outside a circuit `C`. -/
theorem circuitVector_apply_eq_zero_iff {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) {x : α} :
    circuitVector F v E C x = 0 ↔ x ∉ C := by
  rw [← not_iff_not, not_not]
  exact circuitVector_apply_ne_zero_iff hC

/-- For every circuit `C` of `vectorMatroid F v E`, `circuitVector F v E C ≠ 0`. -/
theorem circuitVector_ne_zero {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) :
    circuitVector F v E C ≠ 0 := by
  obtain ⟨e, heC⟩ := hC.nonempty
  intro h0
  exact (circuitVector_apply_ne_zero_iff hC).mpr heC (by simp [h0])

/-- `Finsupp.linearCombination F v` vanishes on `circuitVector F v E C` for every `C` (both on
circuits and off circuits). -/
@[simp, grind =]
theorem circuitVector_linearCombination_eq_zero (v : α → V) (E C : Set α) :
    Finsupp.linearCombination F v (circuitVector F v E C) = 0 := by
  by_cases hC : (vectorMatroid F v E).IsCircuit C
  · exact (circuitVector_spec hC).2
  · simp [circuitVector_of_not_isCircuit hC]

/-- **Uniqueness of Circuit Dependency Vectors up to `Fˣ`-Scaling**: if `C` is a circuit of
`vectorMatroid F v E` and `c : α →₀ F` is any nonzero vector supported in `C` satisfying
`Finsupp.linearCombination F v c = 0`, then `c = (u : F) • circuitVector F v E C` for a unique unit
`u : Fˣ`. -/
theorem circuitVector_unique_smul {v : α → V} {E C : Set α}
    (hC : (vectorMatroid F v E).IsCircuit C) {c : α →₀ F} (hc_ne : c ≠ 0)
    (hsupp : (↑c.support : Set α) ⊆ C) (hcomb : Finsupp.linearCombination F v c = 0) :
    ∃! u : Fˣ, c = (u : F) • circuitVector F v E C := by
  classical
  obtain ⟨e₀, he₀_supp⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  have he₀C : e₀ ∈ C := hsupp he₀_supp
  have hc₀_ne : c e₀ ≠ 0 := Finsupp.mem_support_iff.mp he₀_supp
  have hcv₀_ne : circuitVector F v E C e₀ ≠ 0 :=
    (circuitVector_apply_ne_zero_iff hC).mpr he₀C
  let u₀ : Fˣ := Units.mk0 (c e₀) hc₀_ne * (Units.mk0 (circuitVector F v E C e₀) hcv₀_ne)⁻¹
  have hu₀_val : (u₀ : F) * circuitVector F v E C e₀ = c e₀ := by
    simp [u₀, hcv₀_ne]
  refine ⟨u₀, ?_, fun u hu ↦ ?_⟩
  · let d : α →₀ F := c - (u₀ : F) • circuitVector F v E C
    suffices hd0 : d = 0 from sub_eq_zero.mp hd0
    have hd_e₀ : d e₀ = 0 := by simp [d, hu₀_val]
    have hd_supp : (↑d.support : Set α) ⊆ C \ {e₀} := by
      intro x hx
      have hx_ne : d x ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hx_ne_e₀ : x ≠ e₀ := fun hxe ↦ hx_ne (hxe ▸ hd_e₀)
      refine ⟨?_, hx_ne_e₀⟩
      by_contra hxC
      have hc_x : c x = 0 := Finsupp.notMem_support_iff.mp fun hxs ↦ hxC (hsupp hxs)
      have hcv_x : circuitVector F v E C x = 0 := (circuitVector_apply_eq_zero_iff hC).mpr hxC
      exact hx_ne (by simp [d, hc_x, hcv_x])
    have hd_comb : Finsupp.linearCombination F v d = 0 := by
      simp [d, map_sub, map_smul, hcomb, circuitVector_linearCombination_eq_zero]
    have hli : LinearIndepOn F v (C \ {e₀}) := (hC.sdiff_singleton_indep he₀C).2
    by_contra hd_ne
    obtain ⟨x₁, hx₁_supp⟩ := Finsupp.support_nonempty_iff.mpr hd_ne
    let _ : Fintype ↑(C \ {e₀}) := (hC.finite.sdiff).fintype
    have hd_sub_map : d.support ⊆ Finset.univ.map ⟨Subtype.val, Subtype.val_injective⟩ :=
      fun a ha ↦ Finset.mem_map.mpr ⟨⟨a, hd_supp ha⟩, Finset.mem_univ _, rfl⟩
    have hsum0 : ∑ z : ↑(C \ {e₀}), d z.val • v z.val = 0 := by
      have h1 : d.sum (fun i a ↦ a • v i) = 0 := by
        rwa [Finsupp.linearCombination_apply] at hd_comb
      rw [Finsupp.sum_of_support_subset d hd_sub_map (fun i a ↦ a • v i)
        (fun _ _ ↦ zero_smul F _)] at h1
      simpa using h1
    have hx₁_zero := linearIndependent_iff'.mp hli Finset.univ (fun z ↦ d z.val) hsum0
      ⟨x₁, hd_supp hx₁_supp⟩ (Finset.mem_univ _)
    exact (Finsupp.mem_support_iff.mp hx₁_supp) hx₁_zero
  · apply Units.ext
    have heval := congr_arg (fun f : α →₀ F ↦ f e₀) hu
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heval
    exact mul_right_cancel₀ hcv₀_ne (heval.symm.trans hu₀_val.symm)

end CircuitVector

/-! ### 2. The Longyear / Oxley–Wang Derived Matroid and Choice Invariance -/

section DerivedMatroid

variable {α : Type*} (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

private lemma linearIndependent_of_exists_unit_smul {ι W : Type*} [AddCommGroup W] [Module F W]
    {f g : ι → W} (h : ∀ i, ∃ u : Fˣ, g i = (u : F) • f i) (hf : LinearIndependent F f) :
    LinearIndependent F g := by
  classical
  choose u hu using h
  rw [linearIndependent_iff'] at hf ⊢
  intro s c hsum i hi
  have hsum' : ∑ j ∈ s, (c j * (u j : F)) • f j = 0 := by
    convert hsum using 2 with j _; rw [hu j, smul_smul]
  exact (mul_eq_zero.mp (hf s (fun j ↦ c j * (u j : F)) hsum' i hi)).resolve_right
    (Units.ne_zero (u i))

private lemma vectorMatroid_eq_of_exists_unit_smul_field {β W : Type*} [AddCommGroup W] [Module F W]
    {v₁ v₂ : β → W} {E : Set β} (h : ∀ a ∈ E, ∃ u : Fˣ, v₂ a = (u : F) • v₁ a) :
    vectorMatroid F v₂ E = vectorMatroid F v₁ E := by
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [vectorMatroid_ground] at hIE
  rw [vectorMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun h₂ ↦ linearIndependent_of_exists_unit_smul F (fun x ↦ ?_) h₂,
    fun h₁ ↦ linearIndependent_of_exists_unit_smul F (fun x ↦ h x.val (hIE x.property)) h₁⟩
  obtain ⟨u, hu⟩ := h x.val (hIE x.property)
  exact ⟨u⁻¹, by rw [hu, smul_smul, Units.inv_mul, one_smul]⟩

/-- The Longyear / Oxley–Wang *derived matroid* of a linear representation `v : α → V` of
`M = vectorMatroid F v E` over a field `F`, defined as the vector matroid on ground set
`{C | (vectorMatroid F v E).IsCircuit C}` represented by `circuitVector F v E`. -/
noncomputable def derivedMatroid (v : α → V) (E : Set α) : Matroid (Set α) :=
  vectorMatroid F (circuitVector F v E) {C | (vectorMatroid F v E).IsCircuit C}

/-- Definitional unfolding of `Matroid.derivedMatroid`. -/
theorem derivedMatroid_def (v : α → V) (E : Set α) :
    derivedMatroid F v E =
      vectorMatroid F (circuitVector F v E) {C | (vectorMatroid F v E).IsCircuit C} :=
  rfl

/-- The ground set of `derivedMatroid F v E` is `{C | (vectorMatroid F v E).IsCircuit C}`. -/
@[simp, grind =]
theorem derivedMatroid_ground (v : α → V) (E : Set α) :
    (derivedMatroid F v E).E = {C | (vectorMatroid F v E).IsCircuit C} :=
  rfl

/-- Every derived matroid over `F` is finitary. -/
instance instFinitaryDerivedMatroid (v : α → V) (E : Set α) : Finitary (derivedMatroid F v E) := by
  rw [derivedMatroid_def]; infer_instance

/-- Every derived matroid over `F` is `F`-representable. -/
theorem derivedMatroid_isRepresentableOver (v : α → V) (E : Set α) :
    (derivedMatroid F v E).IsRepresentableOver F :=
  vectorMatroid_isRepresentableOver F (circuitVector F v E) _

variable {F}

/-- Independence characterization in `derivedMatroid F v E`: a set of subsets `𝒞` is independent
if and only if every `C ∈ 𝒞` is a circuit of `vectorMatroid F v E` and the corresponding family of
circuit vectors is `F`-linearly independent. -/
@[simp, grind =]
theorem derivedMatroid_indep_iff {v : α → V} {E : Set α} {𝒞 : Set (Set α)} :
    (derivedMatroid F v E).Indep 𝒞 ↔
      𝒞 ⊆ {C | (vectorMatroid F v E).IsCircuit C} ∧
        LinearIndependent F (fun C : 𝒞 ↦ circuitVector F v E C.val) :=
  Iff.rfl

/-- **Invariance of the Derived Matroid under Choice of Circuit Dependency Vectors**: for any
family `w : Set α → (α →₀ F)` assigning to each circuit `C` of `vectorMatroid F v E` a nonzero
vector `w C` supported in `C` with `Finsupp.linearCombination F v (w C) = 0`, the vector matroid of
`w` on `{C | (vectorMatroid F v E).IsCircuit C}` equals `derivedMatroid F v E`. -/
theorem derivedMatroid_independent_of_choice {v : α → V} {E : Set α}
    (w : Set α → (α →₀ F))
    (hw_ne : ∀ ⦃C⦄, (vectorMatroid F v E).IsCircuit C → w C ≠ 0)
    (hw_supp : ∀ ⦃C⦄, (vectorMatroid F v E).IsCircuit C → (↑(w C).support : Set α) ⊆ C)
    (hw_comb : ∀ ⦃C⦄, (vectorMatroid F v E).IsCircuit C → Finsupp.linearCombination F v (w C) = 0) :
    vectorMatroid F w {C | (vectorMatroid F v E).IsCircuit C} = derivedMatroid F v E := by
  rw [derivedMatroid_def]
  exact vectorMatroid_eq_of_exists_unit_smul_field F fun C hC ↦
    let ⟨u, hu, _⟩ := circuitVector_unique_smul hC (hw_ne hC) (hw_supp hC) (hw_comb hC)
    ⟨u, hu⟩

/-- **Independence of Circuit Families with Private Elements**: if `𝒞'` is a family of circuits of
`vectorMatroid F v E` such that every `C ∈ 𝒞'` contains an element belonging to no other circuit in
`𝒞'`, then `𝒞'` is independent in `derivedMatroid F v E`. -/
theorem derivedMatroid_indep_of_forall_exists_unique_mem {v : α → V} {E : Set α}
    {𝒞' : Set (Set α)} (h𝒞' : 𝒞' ⊆ {C | (vectorMatroid F v E).IsCircuit C})
    (huniq : ∀ C ∈ 𝒞', ∃ e ∈ C, ∀ C' ∈ 𝒞', C' ≠ C → e ∉ C') :
    (derivedMatroid F v E).Indep 𝒞' := by
  classical
  rw [derivedMatroid_indep_iff]
  refine ⟨h𝒞', linearIndependent_iff'.mpr fun s g hsum C₀ hC₀s ↦ ?_⟩
  obtain ⟨e, heC₀, he_notMem⟩ := huniq C₀.val C₀.property
  have heval : ∑ C ∈ s, g C * circuitVector F v E C.val e = 0 := by
    have h0 := congr_arg (FunLike.evalLinearMap F (α →₀ F) e) hsum
    simpa [map_sum] using h0
  rw [Finset.sum_eq_single C₀] at heval
  · exact (mul_eq_zero.mp heval).resolve_right
      ((circuitVector_apply_ne_zero_iff (h𝒞' C₀.property)).mpr heC₀)
  · intro C _ hCC₀
    have he_not : e ∉ C.val := he_notMem C.val C.property (Subtype.coe_ne_coe.mpr hCC₀)
    simp [(circuitVector_apply_eq_zero_iff (h𝒞' C.property)).mpr he_not]
  · intro hnot; exact (hnot hC₀s).elim

/-! ### 3. Dual-Rank Formula and Restriction Compatibility -/

/-- When the ground set `E` is finite, `derivedMatroid F v E` is a finite matroid. -/
theorem derivedMatroid_finite_of_finite {v : α → V} {E : Set α} (hE : E.Finite) :
    (derivedMatroid F v E).Finite :=
  ⟨hE.finite_subsets.subset fun _ hC ↦ hC.subset_ground⟩

/-- **Oxley–Wang Rank Formula for the Derived Matroid**: for any finite ground set `E`, the rank of
`derivedMatroid F v E` equals the dual rank `(vectorMatroid F v E)✶.rank`. -/
theorem derivedMatroid_rank_eq_dual_rank {v : α → V} {E : Set α} (hE : E.Finite) :
    (derivedMatroid F v E).rank = (vectorMatroid F v E)✶.rank := by
  classical
  set M := vectorMatroid F v E
  have hMfin : M.Finite := ⟨hE⟩
  have hNfin : (derivedMatroid F v E).Finite := derivedMatroid_finite_of_finite hE
  refine le_antisymm ?_ ?_
  · -- Upper bound: every circuitVector restricted to E lies in ker(linearCombination on E).
    let _ : Fintype E := hE.fintype
    let res : (α →₀ F) →ₗ[F] (E →₀ F) :=
      Finsupp.lsubtypeDomain (R := F) (M := F) E
    let L : (E →₀ F) →ₗ[F] V := Finsupp.linearCombination F (fun x : E ↦ v x.val)
    let K := LinearMap.ker L
    let Circuits := {C : Set α | M.IsCircuit C}
    have hmemK : ∀ C ∈ Circuits, res (circuitVector F v E C) ∈ K := by
      intro C hC
      rw [LinearMap.mem_ker]
      have hmap : Finsupp.mapDomain Subtype.val (res (circuitVector F v E C)) =
          circuitVector F v E C := by
        ext a
        by_cases ha : a ∈ E
        · let aE : E := ⟨a, ha⟩
          exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective
            (res (circuitVector F v E C)) aE
        · rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨x, hx⟩, rfl⟩; exact ha hx)]
          exact ((circuitVector_apply_eq_zero_iff hC).mpr fun haC ↦ ha (hC.subset_ground haC)).symm
      have h0 := circuitVector_linearCombination_eq_zero (F := F) v E C
      rw [← hmap, Finsupp.linearCombination_mapDomain] at h0
      exact h0
    let W := span F (circuitVector F v E '' Circuits)
    have hres_inj_on_W : ∀ u ∈ W, res u = 0 → u = 0 := by
      intro u hu hres0
      have hsupp_W : ∀ w ∈ W, (↑w.support : Set α) ⊆ E := fun w hw ↦
        Submodule.span_induction
          (fun _ hx ↦ by
            obtain ⟨C, hC, rfl⟩ := hx
            rw [coe_support_circuitVector hC]; exact hC.subset_ground)
          (by simp)
          (fun x y _ _ hx hy a ha ↦
            (Finset.mem_union.mp (Finsupp.support_add ha)).elim (fun h ↦ hx h) (fun h ↦ hy h))
          (fun c x _ hx a ha ↦ hx (Finsupp.support_smul ha)) hw
      ext a
      by_cases ha : a ∈ E
      · exact congr_arg (fun f : E →₀ F ↦ f ⟨a, ha⟩) hres0
      · exact Finsupp.notMem_support_iff.mp fun has ↦ ha (hsupp_W u hu has)
    let φ : W →ₗ[F] K :=
      LinearMap.codRestrict K (res.comp W.subtype) fun w ↦ by
        change res w.val ∈ K
        exact Submodule.span_induction (p := fun u _ ↦ res u ∈ K)
          (fun _ hx ↦ by obtain ⟨C, hC, rfl⟩ := hx; exact hmemK C hC)
          (by simp)
          (fun x y _ _ hx hy ↦ by rw [map_add]; exact K.add_mem hx hy)
          (fun c x _ hx ↦ by rw [map_smul]; exact K.smul_mem c hx) w.property
    have hφ_inj : Injective φ := fun w₁ w₂ hw ↦ by
      apply Subtype.ext
      rw [← sub_eq_zero]
      refine hres_inj_on_W (w₁.val - w₂.val) (W.sub_mem w₁.property w₂.property) ?_
      have hw' : res w₁.val = res w₂.val := congr_arg Subtype.val hw
      simp [hw']
    have hW_fin : Module.Finite F W :=
      Module.Finite.span_of_finite F ((hNfin.ground_finite).image (circuitVector F v E))
    have hN_rk : (derivedMatroid F v E).rank = Module.finrank F W := by
      rw [derivedMatroid_def, vectorMatroid_rank_eq_finrank]
    have hrangeL : LinearMap.range L = span F (v '' E) := by
      rw [Finsupp.range_linearCombination]
      congr 1; ext y; simp
    have hM_fin_span : Module.Finite F ↥(span F (v '' E)) :=
      Module.Finite.span_of_finite F (hE.image v)
    have hM_rk : M.rank = Module.finrank F ↥(span F (v '' E)) :=
      vectorMatroid_rank_eq_finrank F v E
    have hker_rk : Module.finrank F ↥(LinearMap.range L) + Module.finrank F K = E.ncard := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L
      rwa [Module.finrank_finsupp_self, ← toFinset_card, ← ncard_eq_toFinset_card' E] at h1
    have hdual_rk : M.rank + M✶.rank = E.ncard := by
      simpa [show M.E = E from rfl] using M.rank_add_dual_rank
    have hle : Module.finrank F W ≤ Module.finrank F K :=
      LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [hrangeL, ← hM_rk] at hker_rk
    omega
  · -- Lower bound: fundamental circuits of a base B of M give M✶.rank independent elements.
    obtain ⟨B, hB⟩ := M.exists_isBase
    let f : α → Set α := fun e ↦ M.fundCircuit e B
    let 𝒞' : Set (Set α) := f '' (E \ B)
    have hf_circ : ∀ e ∈ E \ B, M.IsCircuit (f e) := fun e he ↦
      hB.indep.fundCircuit_isCircuit (by rw [hB.closure_eq]; exact he.1) he.2
    have h𝒞'_sub : 𝒞' ⊆ {C | M.IsCircuit C} := by
      rintro _ ⟨e, he, rfl⟩; exact hf_circ e he
    have hf_injOn : InjOn f (E \ B) := by
      intro e₁ he₁ e₂ _ heq
      by_contra hne
      have he₁_mem : e₁ ∈ f e₂ := heq ▸ M.mem_fundCircuit e₁ B
      have hsub := M.fundCircuit_subset_insert e₂ B he₁_mem
      exact he₁.2 (hsub.resolve_left hne)
    have h𝒞'_indep : (derivedMatroid F v E).Indep 𝒞' := by
      refine derivedMatroid_indep_of_forall_exists_unique_mem h𝒞'_sub ?_
      rintro _ ⟨e, he, rfl⟩
      refine ⟨e, M.mem_fundCircuit e B, ?_⟩
      rintro _ ⟨e', _, rfl⟩ hne he_mem
      have hee' : e ≠ e' := fun h ↦ hne (congr_arg f h.symm)
      exact he.2 ((M.fundCircuit_subset_insert e' B he_mem).resolve_left hee')
    have hcard_𝒞' : 𝒞'.ncard = (E \ B).ncard := hf_injOn.ncard_image
    have hB_dual : M✶.IsBase (E \ B) := hB.compl_isBase_dual
    have hdual_card : (E \ B).ncard = M✶.rank := hB_dual.ncard_eq_rank
    calc M✶.rank
      _ = 𝒞'.ncard := by rw [hcard_𝒞', hdual_card]
      _ = (derivedMatroid F v E).rk 𝒞' := h𝒞'_indep.rk_eq_ncard.symm
      _ ≤ (derivedMatroid F v E).rank := (derivedMatroid F v E).rk_le_rank 𝒞'

/-- Explicit cardinality-minus-rank form of `derivedMatroid_rank_eq_dual_rank`: when `E` is finite,
`(derivedMatroid F v E).rank = E.ncard - (vectorMatroid F v E).rank`. -/
theorem derivedMatroid_rank_eq_ncard_sub_rank {v : α → V} {E : Set α} (hE : E.Finite) :
    (derivedMatroid F v E).rank = E.ncard - (vectorMatroid F v E).rank := by
  have hfin : (vectorMatroid F v E).Finite := ⟨hE⟩
  have hsum := (vectorMatroid F v E).rank_add_dual_rank
  rw [vectorMatroid_ground] at hsum
  rw [derivedMatroid_rank_eq_dual_rank hE]
  omega

/-- **Restriction Compatibility of the Derived Matroid**: for every `R ⊆ E`, the derived matroid of
`v` on `R` coincides with the restriction of `derivedMatroid F v E` to the circuits of
`vectorMatroid F v E` contained in `R`. -/
theorem derivedMatroid_restrict {v : α → V} {E R : Set α} (hR : R ⊆ E) :
    derivedMatroid F v R =
      (derivedMatroid F v E) ↾ {C | (vectorMatroid F v E).IsCircuit C ∧ C ⊆ R} := by
  have hcirc_iff : ∀ {C : Set α},
      (vectorMatroid F v R).IsCircuit C ↔ (vectorMatroid F v E).IsCircuit C ∧ C ⊆ R := by
    intro C
    rw [← vectorMatroid_restrict F v hR]
    exact restrict_isCircuit_iff (hR := hR)
  have hground : {C | (vectorMatroid F v R).IsCircuit C} =
      {C | (vectorMatroid F v E).IsCircuit C ∧ C ⊆ R} :=
    Set.ext fun _ ↦ hcirc_iff
  have hsub : {C | (vectorMatroid F v E).IsCircuit C ∧ C ⊆ R} ⊆
      {C | (vectorMatroid F v E).IsCircuit C} := fun _ h ↦ h.1
  rw [derivedMatroid_def F v E, vectorMatroid_restrict F (circuitVector F v E) hsub, ← hground]
  exact (derivedMatroid_independent_of_choice (v := v) (E := R) (circuitVector F v E)
    (fun _ hC ↦ circuitVector_ne_zero (hcirc_iff.mp hC).1)
    (fun _ hC ↦ (coe_support_circuitVector (hcirc_iff.mp hC).1).subset)
    (fun C _ ↦ circuitVector_linearCombination_eq_zero v E C)).symm

/-- Union-of-circuits specialization of `derivedMatroid_restrict`: for any family of circuits
`𝒞' ⊆ {C | (vectorMatroid F v E).IsCircuit C}`, `derivedMatroid F v (⋃₀ 𝒞')` equals the restriction
of `derivedMatroid F v E` to `{C | (vectorMatroid F v E).IsCircuit C ∧ C ⊆ ⋃₀ 𝒞'}`. -/
theorem derivedMatroid_restrict_sUnion {v : α → V} {E : Set α} {𝒞' : Set (Set α)}
    (h𝒞' : 𝒞' ⊆ {C | (vectorMatroid F v E).IsCircuit C}) :
    derivedMatroid F v (⋃₀ 𝒞') =
      (derivedMatroid F v E) ↾ {C | (vectorMatroid F v E).IsCircuit C ∧ C ⊆ ⋃₀ 𝒞'} :=
  derivedMatroid_restrict (sUnion_subset fun _ hC ↦ (h𝒞' hC).subset_ground)

end DerivedMatroid

/-! ### 4. Derived Matroid of $U_{1,n}$ and the Graphic Matroid $M(K_n)$ -/

section UniformOneCompleteGraph

private lemma sym2_setOf_mem_injective {β : Type*} :
    Injective (fun e : Sym2 β ↦ {x : β | x ∈ e}) := by
  intro e₁ e₂ h
  induction e₁ with | mk a b => ?_
  induction e₂ with | mk c d => ?_
  have hab : ∀ z, z = a ∨ z = b ↔ z = c ∨ z = d := fun z ↦ by
    simpa [Sym2.mem_iff] using Set.ext_iff.mp h z
  have ha : a = c ∨ a = d := (hab a).mp (Or.inl rfl)
  have hb : b = c ∨ b = d := (hab b).mp (Or.inr rfl)
  have hc : c = a ∨ c = b := (hab c).mpr (Or.inl rfl)
  have hd : d = a ∨ d = b := (hab d).mpr (Or.inr rfl)
  rw [Sym2.eq_iff]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; exact ⟨rfl, (hd.elim Eq.symm Eq.symm)⟩
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left; exact ⟨(hc.elim Eq.symm Eq.symm), rfl⟩

private lemma sym2_mem_top_edgeSet_iff_encard_eq_two {β : Type*} {e : Sym2 β} :
    e ∈ (⊤ : SimpleGraph β).edgeSet ↔ {x : β | x ∈ e}.encard = 2 := by
  induction e with | mk a b => ?_
  have hset : {x : β | x ∈ s(a, b)} = ({a, b} : Set β) := by
    ext z; simp [Sym2.mem_iff]
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, hset]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, encard_pair hab]

/-- Every edge of `Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))` has a `2`-element endpoint set,
forming a circuit of `unif 1 n` ($U_{1,n}$). -/
theorem isCircuit_unif_one_of_mem_completeGraph_edgeSet {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)))) :
    (unif 1 n).IsCircuit {x : Fin n | x ∈ e} := by
  rw [unif_isCircuit_iff]
  have he' : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by simpa using he
  rw [sym2_mem_top_edgeSet_iff_encard_eq_two.mp he']; norm_num

/-- Mapping each edge of $K_n$ to its `2`-element endpoint set is a bijection onto the circuits of
`unif 1 n`. -/
theorem bijective_completeGraph_edge_to_unif_one_circuit (n : ℕ) :
    Bijective (fun e : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ↦
      (⟨{x : Fin n | x ∈ e.val}, isCircuit_unif_one_of_mem_completeGraph_edgeSet e.property⟩ :
        {C : Set (Fin n) | (unif 1 n).IsCircuit C})) :=
  ⟨fun _ _ h ↦ Subtype.ext (sym2_setOf_mem_injective (Subtype.mk.inj h)),
    fun ⟨C, hC⟩ ↦ by
      have hcard : C.encard = 2 := by
        have h := unif_isCircuit_iff.mp hC; norm_num at h; exact h
      obtain ⟨a, b, hab, rfl⟩ := encard_eq_two.mp hcard
      refine ⟨⟨s(a, b), by simp [hab]⟩, Subtype.ext ?_⟩
      ext x; simp [Sym2.mem_iff]⟩

/-- Canonical bijection between the circuits of `unif 1 n` (the `2`-element subsets of `Fin n`)
and the edges `E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)))` of the complete graph $K_n$. -/
noncomputable def unifOneCircuitEquivCompleteGraphEdge (n : ℕ) :
    {C : Set (Fin n) | (unif 1 n).IsCircuit C} ≃
      E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) :=
  (Equiv.ofBijective _ (bijective_completeGraph_edge_to_unif_one_circuit n)).symm

/-- Applying `(unifOneCircuitEquivCompleteGraphEdge n).symm` to an edge `e` of $K_n$ yields its
`2`-element endpoint set `{x : Fin n | x ∈ e.1}`. -/
@[simp]
theorem coe_unifOneCircuitEquivCompleteGraphEdge_symm_apply {n : ℕ}
    (e : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n)))) :
    ((unifOneCircuitEquivCompleteGraphEdge n).symm e : Set (Fin n)) = {x : Fin n | x ∈ e.val} :=
  rfl

private lemma ofSimpleGraph_top_restrict_eq {β : Type*} {J : Set (Sym2 β)}
    (hJ : J ⊆ E(Graph.ofSimpleGraph (⊤ : SimpleGraph β))) :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph β)).restrict J =
      Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet J) := by
  ext x y
  · simp
  · rename_i e
    simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
      mem_sdiff]
    refine ⟨fun ⟨heJ, rfl, he_top⟩ ↦ ⟨rfl, heJ, SimpleGraph.not_isDiag_of_mem_edgeSet _ he_top⟩,
      fun ⟨rfl, heJ, _⟩ ↦ ⟨heJ, rfl, by simpa using hJ heJ⟩⟩

/-- Key independence equivalence for `derivedMatroidUnifOneIsoCycleMatroidCompleteGraph`:
transporting a subset `I` of circuits of `vectorMatroid F v Set.univ` (`= unif 1 n`) to edge set
`J` of $K_n$ identifies independence in `derivedMatroid F v Set.univ` with forest independence in
$M(K_n)$. -/
theorem derivedMatroid_unif_one_indep_iff_cycleMatroid
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    {v : Fin n → V} (hv : unif 1 n = vectorMatroid F v Set.univ)
    (hE₁ : ∀ C : Set (Fin n), C ∈ (derivedMatroid F v Set.univ).E ↔
      C ∈ {C : Set (Fin n) | (unif 1 n).IsCircuit C})
    (hE₂ : ∀ e : Sym2 (Fin n),
      e ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ↔
        e ∈ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.E)
    (I : Set (derivedMatroid F v Set.univ).E) :
    (derivedMatroid F v Set.univ).Indep ((↑) '' I) ↔
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.Indep
        ((↑) '' (((Equiv.subtypeEquivRight hE₁).trans
          ((unifOneCircuitEquivCompleteGraphEdge n).trans
            (Equiv.subtypeEquivRight hE₂))) '' I)) := by
  let G : Graph (Fin n) (Sym2 (Fin n)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))
  let eqvCirc : (derivedMatroid F v Set.univ).E ≃ G.cycleMatroid.E :=
    (Equiv.subtypeEquivRight hE₁).trans
      ((unifOneCircuitEquivCompleteGraphEdge n).trans (Equiv.subtypeEquivRight hE₂))
  change (derivedMatroid F v Set.univ).Indep ((↑) '' I) ↔
    G.cycleMatroid.Indep ((↑) '' (eqvCirc '' I))
  have hv_ne : ∀ i : Fin n, v i ≠ 0 := fun i h0 ↦ by
    have hind : (unif 1 n).Indep {i} := by simp
    rw [hv, vectorMatroid_indep_iff_linearIndepOn] at hind
    exact hind.2.ne_zero (mem_singleton i) h0
  let J : Set (Sym2 (Fin n)) := (↑) '' (eqvCirc '' I)
  have hJE : J ⊆ E(G) := by
    rintro _ ⟨⟨e, he⟩, _, rfl⟩; exact G.cycleMatroid_ground ▸ he
  let pairSet : Sym2 (Fin n) → Set (Fin n) := fun e ↦ {x : Fin n | x ∈ e}
  have hpair_eq : ∀ x : (derivedMatroid F v Set.univ).E, pairSet (eqvCirc x).val = x.val :=
      fun x ↦ by
    let x' : {C : Set (Fin n) | (unif 1 n).IsCircuit C} := ⟨x.val, (hE₁ x.val).mp x.property⟩
    have hsymm := congr_arg Subtype.val
      ((unifOneCircuitEquivCompleteGraphEdge n).symm_apply_apply x')
    exact hsymm
  have hpair_img : ((↑) '' I : Set (Set (Fin n))) = pairSet '' J := by
    ext C
    constructor
    · rintro ⟨x, hxI, rfl⟩
      exact ⟨(eqvCirc x).val, ⟨eqvCirc x, ⟨x, hxI, rfl⟩, rfl⟩, hpair_eq x⟩
    · rintro ⟨_, ⟨_, ⟨x, hxI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, hxI, (hpair_eq x).symm⟩
  have hI_sub : ((↑) '' I : Set (Set (Fin n))) ⊆
      {C | (vectorMatroid F v Set.univ).IsCircuit C} := by
    rintro _ ⟨x, _, rfl⟩; exact x.property
  rw [derivedMatroid_indep_iff, G.cycleMatroid_indep_iff, and_iff_right hI_sub,
    and_iff_right (show (↑) '' (eqvCirc '' I) ⊆ E(G) from hJE),
    show G.restrict ((↑) '' (eqvCirc '' I)) = G.restrict J from rfl,
    ofSimpleGraph_top_restrict_eq hJE, Graph.isForest_ofSimpleGraph_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hJ_emp : J = ∅ := eq_empty_of_forall_notMem fun e heJ ↦ by
      have _ : e ∈ (⊤ : SimpleGraph (Fin 0)).edgeSet := hJE heJ
      induction e with | mk a _ => exact Fin.elim0 a
    have hI_emp : IsEmpty ↑((↑) '' I : Set (Set (Fin 0))) := by
      rw [hpair_img, hJ_emp, image_empty]; infer_instance
    exact iff_of_true linearIndependent_empty_type (fun u _ _ ↦ Fin.elim0 u)
  · let i₀ : Fin n := ⟨0, hn_pos⟩
    have hex_scale : ∀ i : Fin n, ∃ a : Fˣ, v i = (a : F) • v i₀ := by
      intro i
      by_cases hi : i = i₀
      · exact ⟨1, by simp [hi]⟩
      · have hi' : i₀ ≠ i := Ne.symm hi
        have hdep : ¬ LinearIndepOn F v {i₀, i} := by
          intro hli
          have hind : (unif 1 n).Indep {i₀, i} := by
            rw [hv]; exact ⟨subset_univ _, hli⟩
          rw [unif_indep_iff, encard_pair hi'] at hind
          norm_num at hind
        rw [linearIndepOn_pair_iff v hi' (hv_ne i₀)] at hdep
        push Not at hdep
        obtain ⟨c, hc⟩ := hdep
        have hc_ne : c ≠ 0 := fun h0 ↦ hv_ne i (by rw [← hc, h0, zero_smul])
        exact ⟨Units.mk0 c hc_ne, hc.symm⟩
    choose α_unit hα_unit using hex_scale
    constructor
    · intro hli u p hp
      have hp_ne : p.edges ≠ [] := by
        cases p with
        | nil => exact (hp.not_nil .nil).elim
        | cons _ _ => simp
      have hp_nodup : p.edges.Nodup := hp.edges_nodup
      let pot : Fin n → (Fin n →₀ F) := fun x ↦
        Finsupp.single x ((α_unit x)⁻¹ : Fˣ)
      have hstep : ∀ {x y : Fin n} (hadj : (SimpleGraph.fromEdgeSet J).Adj x y),
          s(x, y) ∈ J ∧ ∃ u_xy : Fˣ,
            pot y - pot x = (u_xy : F) • circuitVector F v Set.univ (pairSet s(x, y)) := by
        intro x y hadj
        have hxy_ne : x ≠ y := hadj.ne
        have hsJ : s(x, y) ∈ J := by
          have hm : s(x, y) ∈ (SimpleGraph.fromEdgeSet J).edgeSet := hadj
          rw [SimpleGraph.edgeSet_fromEdgeSet] at hm; exact hm.1
        have hcirc : (vectorMatroid F v Set.univ).IsCircuit (pairSet s(x, y)) := by
          rw [← hv, unif_isCircuit_iff]
          have he_top : s(x, y) ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hJE hsJ
          rw [sym2_mem_top_edgeSet_iff_encard_eq_two.mp he_top]; norm_num
        let c_xy : Fin n →₀ F := pot y - pot x
        have hc_ne : c_xy ≠ 0 := by
          intro h0
          have hy_val : c_xy y = 0 := by rw [h0]; rfl
          simp [c_xy, pot, hxy_ne.symm] at hy_val
        have hc_supp : (↑c_xy.support : Set (Fin n)) ⊆ pairSet s(x, y) := by
          intro z hz
          by_contra hz_not
          simp only [pairSet, mem_ofPred_eq, Sym2.mem_iff, not_or] at hz_not
          have hz0 : c_xy z = 0 := by simp [c_xy, pot, hz_not.1, hz_not.2]
          exact (Finsupp.mem_support_iff.mp hz) hz0
        have hc_comb : Finsupp.linearCombination F v c_xy = 0 := by
          simp only [c_xy, pot, map_sub, Finsupp.linearCombination_single]
          rw [hα_unit y, hα_unit x, smul_smul, smul_smul]
          have hy1 : (((α_unit y)⁻¹ : Fˣ) : F) * (α_unit y : F) = 1 := Units.inv_mul (α_unit y)
          have hx1 : (((α_unit x)⁻¹ : Fˣ) : F) * (α_unit x : F) = 1 := Units.inv_mul (α_unit x)
          rw [hy1, hx1, sub_self]
        obtain ⟨u_xy, hu_xy, _⟩ := circuitVector_unique_smul hcirc hc_ne hc_supp hc_comb
        exact ⟨hsJ, u_xy, hu_xy⟩
      have hwalk_sum : ∀ {x y : Fin n} (q : (SimpleGraph.fromEdgeSet J).Walk x y),
          q.edges.Nodup →
          ∃ coeff : Sym2 (Fin n) → F,
            (∀ e ∈ q.edges, coeff e ≠ 0) ∧
            pot y - pot x =
              ∑ e ∈ q.edges.toFinset, coeff e • circuitVector F v Set.univ (pairSet e) := by
        intro x y q
        induction q with
        | nil =>
          intro _
          exact ⟨0, by simp, by simp⟩
        | @cons x z y hadj q' ih =>
          intro hnodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
          obtain ⟨hnot_mem, hnodup'⟩ := hnodup
          obtain ⟨coeff', hcoeff'_ne, hsum'⟩ := ih hnodup'
          obtain ⟨_, u_xz, hu_xz⟩ := hstep hadj
          classical
          let coeff : Sym2 (Fin n) → F := fun e ↦ if e = s(x, z) then (u_xz : F) else coeff' e
          refine ⟨coeff, ?_, ?_⟩
          · intro e he
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he'
            · simp [coeff]
            · have hne : e ≠ s(x, z) := fun h ↦ hnot_mem (h ▸ he')
              simp [coeff, hne, hcoeff'_ne e he']
          · rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
              Finset.sum_insert (List.mem_toFinset.not.mpr hnot_mem)]
            have hrest :
                ∑ e ∈ q'.edges.toFinset, coeff e • circuitVector F v Set.univ (pairSet e) =
                  ∑ e ∈ q'.edges.toFinset, coeff' e • circuitVector F v Set.univ (pairSet e) :=
              Finset.sum_congr rfl fun e he ↦ by
                have hne : e ≠ s(x, z) := fun h ↦ hnot_mem (h ▸ List.mem_toFinset.mp he)
                simp [coeff, hne]
            have hhead : coeff s(x, z) = (u_xz : F) := by simp [coeff]
            rw [hhead, hrest, ← hu_xz, ← hsum']
            abel
      obtain ⟨coeff, hcoeff_ne, hsum_u⟩ := hwalk_sum p hp_nodup
      rw [sub_self] at hsum_u
      obtain ⟨e₀, he₀_mem⟩ := List.exists_mem_of_ne_nil p.edges hp_ne
      have heJ : ∀ e ∈ p.edges.toFinset, e ∈ J := fun e he ↦ by
        have hm := p.edges_subset_edgeSet (List.mem_toFinset.mp he)
        rw [SimpleGraph.edgeSet_fromEdgeSet] at hm; exact hm.1
      let emb : J → ↑((↑) '' I : Set (Set (Fin n))) := fun e ↦
        ⟨pairSet e.val, by rw [hpair_img]; exact ⟨e.val, e.property, rfl⟩⟩
      have hemb_inj : Injective emb := fun e₁ e₂ h ↦
        Subtype.ext (sym2_setOf_mem_injective (Subtype.mk.inj h))
      have hli_J : LinearIndependent F (fun e : J ↦ circuitVector F v Set.univ (pairSet e.val)) :=
        hli.comp emb hemb_inj
      classical
      let sJ : Finset J := p.edges.toFinset.attach.map
        ⟨fun e ↦ ⟨e.val, heJ e.val e.property⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hsum_sJ : ∑ x ∈ sJ, coeff x.val • circuitVector F v Set.univ (pairSet x.val) = 0 := by
        rw [Finset.sum_map]
        exact (Finset.sum_attach p.edges.toFinset
          (fun d ↦ coeff d • circuitVector F v Set.univ (pairSet d))).trans hsum_u.symm
      have he₀_sJ : (⟨e₀, heJ e₀ (List.mem_toFinset.mpr he₀_mem)⟩ : J) ∈ sJ :=
        Finset.mem_map.mpr ⟨⟨e₀, List.mem_toFinset.mpr he₀_mem⟩, Finset.mem_attach _ _, rfl⟩
      exact hcoeff_ne e₀ he₀_mem
        (linearIndependent_iff'.mp hli_J sJ (fun x ↦ coeff x.val) hsum_sJ _ he₀_sJ)
    · intro hacyc
      let eqvJI : J ≃ ↑((↑) '' I : Set (Set (Fin n))) :=
        Equiv.ofBijective
          (fun e ↦ ⟨pairSet e.val, by rw [hpair_img]; exact ⟨e.val, e.property, rfl⟩⟩)
          ⟨fun e₁ e₂ h ↦ Subtype.ext (sym2_setOf_mem_injective (Subtype.mk.inj h)),
            fun ⟨C, hC⟩ ↦ by
              rw [hpair_img] at hC
              obtain ⟨e, heJ, rfl⟩ := hC
              exact ⟨⟨e, heJ⟩, rfl⟩⟩
      rw [← linearIndependent_equiv eqvJI]
      classical
      rw [linearIndependent_iff']
      intro s g hsum e₀ he₀s
      by_contra hg0
      let K_edges : Set (Sym2 (Fin n)) :=
        {x | ∃ e ∈ s.filter (fun e : J ↦ g e ≠ 0), e.val = x}
      have hK_sub_J : K_edges ⊆ J := by rintro _ ⟨e, _, rfl⟩; exact e.property
      have hK_acyc : (SimpleGraph.fromEdgeSet K_edges).IsAcyclic :=
        hacyc.anti (SimpleGraph.fromEdgeSet_mono hK_sub_J)
      have he₀K : e₀.val ∈ K_edges := ⟨e₀, Finset.mem_filter.mpr ⟨he₀s, hg0⟩, rfl⟩
      let HK : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet K_edges
      let VK : Set (Fin n) := {x : Fin n | ∃ e ∈ K_edges, x ∈ e}
      have hVK_ne : Nonempty VK := by
        induction hx : e₀.val with | mk a b => ?_
        exact ⟨⟨a, e₀.val, he₀K, hx ▸ Sym2.mem_mk_left a b⟩⟩
      have hHK_ind_acyc : (HK.induce VK).IsAcyclic := hK_acyc.induce VK
      obtain ⟨w, hw_deg⟩ := hHK_ind_acyc.exists_degree_le_one
      obtain ⟨_, he₁K, hw_e₁⟩ := w.property
      obtain ⟨e₁, he₁_filt, rfl⟩ := he₁K
      have he₁_s : e₁ ∈ s := (Finset.mem_filter.mp he₁_filt).1
      have hge₁_ne : g e₁ ≠ 0 := (Finset.mem_filter.mp he₁_filt).2
      have huniq_e₁ : ∀ e' ∈ s.filter (fun e : J ↦ g e ≠ 0), w.val ∈ e'.val → e' = e₁ := by
        intro e' he'_filt hw_e'
        have he'K : e'.val ∈ K_edges := ⟨e', he'_filt, rfl⟩
        have find_other : ∀ (ed : Sym2 (Fin n)), ed ∈ K_edges → w.val ∈ ed →
            ∃ u : VK, ed = s(w.val, u.val) ∧ (HK.induce VK).Adj w u := by
          intro ed hedK hwed
          have hed_top : ed ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hJE (hK_sub_J hedK)
          induction ed with | mk a b => ?_
          rcases Sym2.mem_iff.mp hwed with rfl | rfl
          · refine ⟨⟨b, s(w.val, b), hedK, Sym2.mem_mk_right w.val b⟩, rfl, ?_⟩
            change HK.Adj w.val b
            rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
            exact ⟨hedK, SimpleGraph.not_isDiag_of_mem_edgeSet _ hed_top⟩
          · refine ⟨⟨a, s(a, w.val), hedK, Sym2.mem_mk_left a w.val⟩, Sym2.eq_swap, ?_⟩
            change HK.Adj w.val a
            rw [← SimpleGraph.mem_edgeSet, Sym2.eq_swap, SimpleGraph.edgeSet_fromEdgeSet]
            exact ⟨hedK, SimpleGraph.not_isDiag_of_mem_edgeSet _ hed_top⟩
        obtain ⟨u₁, hu₁_eq, hu₁_adj⟩ := find_other e₁.val ⟨e₁, he₁_filt, rfl⟩ hw_e₁
        obtain ⟨u', hu'_eq, hu'_adj⟩ := find_other e'.val he'K hw_e'
        have hu₁_mem : u₁ ∈ (HK.induce VK).neighborFinset w :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hu₁_adj
        have hu'_mem : u' ∈ (HK.induce VK).neighborFinset w :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hu'_adj
        have hcard_le : ((HK.induce VK).neighborFinset w).card ≤ 1 := hw_deg
        have hu_eq : u' = u₁ := Finset.card_le_one.mp hcard_le u' hu'_mem u₁ hu₁_mem
        apply Subtype.ext
        rw [hu'_eq, hu₁_eq, hu_eq]
      have heval : ∑ e ∈ s, g e * circuitVector F v Set.univ (pairSet e.val) w.val = 0 := by
        have h0 : ∑ e ∈ s, g e * circuitVector F v Set.univ (eqvJI e).val w.val = 0 := by
          simpa [map_sum] using congr_arg (FunLike.evalLinearMap F (Fin n →₀ F) w.val) hsum
        exact h0
      rw [Finset.sum_eq_single e₁] at heval
      · have hcirc₁ : (vectorMatroid F v Set.univ).IsCircuit (pairSet e₁.val) := by
          rw [← hv, unif_isCircuit_iff]
          have he₁_top : e₁.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hJE e₁.property
          rw [sym2_mem_top_edgeSet_iff_encard_eq_two.mp he₁_top]; norm_num
        have hcv_ne : circuitVector F v Set.univ (pairSet e₁.val) w.val ≠ 0 :=
          (circuitVector_apply_ne_zero_iff hcirc₁).mpr hw_e₁
        exact mul_ne_zero hge₁_ne hcv_ne heval
      · intro e hes he_ne
        by_cases hge : g e = 0
        · simp [hge]
        · have hw_not : w.val ∉ pairSet e.val := fun hwe ↦
            he_ne (huniq_e₁ e (Finset.mem_filter.mpr ⟨hes, hge⟩) hwe)
          have hcirc_e : (vectorMatroid F v Set.univ).IsCircuit (pairSet e.val) := by
            rw [← hv, unif_isCircuit_iff]
            have he_top : e.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := hJE e.property
            rw [sym2_mem_top_edgeSet_iff_encard_eq_two.mp he_top]; norm_num
          simp [(circuitVector_apply_eq_zero_iff hcirc_e).mpr hw_not]
      · intro hnot; exact (hnot he₁_s).elim

/-- Bundled isomorphism (`Matroid.Iso`) between the derived matroid `derivedMatroid F v Set.univ`
of any `F`-representation `v : Fin n → V` of `unif 1 n` ($U_{1,n}$) and the graphic cycle matroid
`(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid` of the complete graph $K_n$. -/
noncomputable def derivedMatroidUnifOneIsoCycleMatroidCompleteGraph
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    {v : Fin n → V} (hv : unif 1 n = vectorMatroid F v Set.univ) :
    (derivedMatroid F v Set.univ).Iso
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid :=
  let hE₁ : ∀ C : Set (Fin n), C ∈ (derivedMatroid F v Set.univ).E ↔
      C ∈ {C : Set (Fin n) | (unif 1 n).IsCircuit C} := fun C ↦ by
    rw [derivedMatroid_ground, mem_ofPred_eq, mem_ofPred_eq, ← hv]
  let hE₂ : ∀ e : Sym2 (Fin n),
      e ∈ E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))) ↔
        e ∈ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid.E :=
    fun _ ↦ (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid_ground.symm ▸ Iff.rfl
  Iso.ofForallIndep
    ((Equiv.subtypeEquivRight hE₁).trans
      ((unifOneCircuitEquivCompleteGraphEdge n).trans (Equiv.subtypeEquivRight hE₂)))
    (derivedMatroid_unif_one_indep_iff_cycleMatroid hv hE₁ hE₂)

/-- **Oxley–Wang Theorem for $U_{1,n}$**: for every natural number `n` and every linear
representation `v : Fin n → V` of `unif 1 n` over a field `F`, the derived matroid
`derivedMatroid F v Set.univ` is isomorphic (`Matroid.IsIso`) to the cycle matroid of the complete
graph $K_n$. -/
theorem derivedMatroid_unif_one_iso_cycleMatroid_completeGraph
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {n : ℕ}
    {v : Fin n → V} (hv : unif 1 n = vectorMatroid F v Set.univ) :
    (derivedMatroid F v Set.univ).IsIso
      (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin n))).cycleMatroid :=
  ⟨derivedMatroidUnifOneIsoCycleMatroidCompleteGraph hv⟩

end UniformOneCompleteGraph

/-! ### 5. Concrete Witnesses and Representation-Dependence of the Derived Matroid -/

section Witnesses

private lemma unif_one_eq_vectorMatroid_const {F : Type*} [DivisionRing F] (n : ℕ) :
    unif 1 n = vectorMatroid F (fun _ : Fin n ↦ (1 : F)) Set.univ := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [unif_indep_iff, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ I)]
  rcases I.eq_empty_or_nonempty with rfl | ⟨x, hxI⟩
  · simp [linearIndepOn_empty]
  · by_cases hsub : I ⊆ {x}
    · have hIx : I = {x} := Subset.antisymm hsub (singleton_subset_iff.mpr hxI)
      subst hIx
      exact iff_of_true (by simp) (LinearIndepOn.singleton (one_ne_zero : (1 : F) ≠ 0))
    · obtain ⟨y, hyI, hyx_mem⟩ := not_subset.mp hsub
      have hyx : y ≠ x := mem_singleton_iff.not.mp hyx_mem
      have hpair : {x, y} ⊆ I := pair_subset hxI hyI
      have hgt : ¬ I.encard ≤ 1 := fun hle ↦ by
        have h2 : (2 : ℕ∞) ≤ 1 := (encard_pair hyx.symm ▸ encard_mono hpair).trans hle
        norm_num at h2
      have hnot_li : ¬ LinearIndepOn F (fun _ : Fin n ↦ (1 : F)) {x, y} := by
        rw [linearIndepOn_pair_iff _ hyx.symm one_ne_zero]
        push Not
        exact ⟨1, one_smul F 1⟩
      exact iff_of_false hgt (fun hli ↦ hnot_li (hli.mono hpair))

/-- Concrete witness on `unif 1 3` over `ZMod 2`: the constant representation `fun _ ↦ 1` realizes
`unif 1 3`, its derived matroid has rank `2` and is isomorphic to `M(K_3)`. -/
theorem derivedMatroid_unif_one_three_zmod_two :
    let v : Fin 3 → ZMod 2 := fun _ ↦ 1
    unif 1 3 = vectorMatroid (ZMod 2) v Set.univ ∧
      (derivedMatroid (ZMod 2) v Set.univ).rank = 2 ∧
      (derivedMatroid (ZMod 2) v Set.univ).IsIso
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).cycleMatroid := by
  dsimp only
  have hv := unif_one_eq_vectorMatroid_const (F := ZMod 2) 3
  refine ⟨hv, ?_, derivedMatroid_unif_one_iso_cycleMatroid_completeGraph hv⟩
  rw [derivedMatroid_rank_eq_ncard_sub_rank finite_univ, ← hv, unif_rank_eq]
  simp

/-- Concrete witness on `unif 1 3` over `ℚ`: the constant representation `fun _ ↦ 1` realizes
`unif 1 3`, its derived matroid has rank `2` and is isomorphic to `M(K_3)`. -/
theorem derivedMatroid_unif_one_three_rat :
    let v : Fin 3 → ℚ := fun _ ↦ 1
    unif 1 3 = vectorMatroid ℚ v Set.univ ∧
      (derivedMatroid ℚ v Set.univ).rank = 2 ∧
      (derivedMatroid ℚ v Set.univ).IsIso
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))).cycleMatroid := by
  dsimp only
  have hv := unif_one_eq_vectorMatroid_const (F := ℚ) 3
  refine ⟨hv, ?_, derivedMatroid_unif_one_iso_cycleMatroid_completeGraph hv⟩
  rw [derivedMatroid_rank_eq_ncard_sub_rank finite_univ, ← hv, unif_rank_eq]
  simp

/-- Concrete witness on `unif 1 4` over `ℚ`: the constant representation `fun _ ↦ 1` realizes
`unif 1 4`, its derived matroid has rank `3` (`= (unif 1 4)✶.rank`), and it is isomorphic to
`M(K_4)`. -/
theorem derivedMatroid_unif_one_four_rat :
    let v : Fin 4 → ℚ := fun _ ↦ 1
    unif 1 4 = vectorMatroid ℚ v Set.univ ∧
      (derivedMatroid ℚ v Set.univ).rank = 3 ∧
      (derivedMatroid ℚ v Set.univ).IsIso
        (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 4))).cycleMatroid := by
  dsimp only
  have hv := unif_one_eq_vectorMatroid_const (F := ℚ) 4
  refine ⟨hv, ?_, derivedMatroid_unif_one_iso_cycleMatroid_completeGraph hv⟩
  rw [derivedMatroid_rank_eq_ncard_sub_rank finite_univ, ← hv, unif_rank_eq]
  simp

end Witnesses

end Matroid
