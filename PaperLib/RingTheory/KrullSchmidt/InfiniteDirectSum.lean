module

public import PaperLib.RingTheory.KrullSchmidt.ExchangeProperty
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.LinearAlgebra.Projection
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Infinite Direct Sums: Azumaya's Exchange Lemma and Decomposition Theorem

This module extends Krull–Schmidt–Azumaya decomposition theory from finite direct sums to arbitrary
(possibly uncountable) direct sums of modules:

1. **Azumaya's exchange lemma for arbitrary direct sums**: when `M ≃ₗ[A] ⨁ i, G i` and `IsCompl N S`
   with `IsLocalRing (Module.End A N)`, examining the finite support of `eM x₀` for `0 ≠ x₀ ∈ N`
   yields an index `i₀` whose coordinate projection splits `N` onto a direct summand of `G i₀`
   (`Module.exists_isUnit_projection_of_directSum`,
   `Module.exists_isCompl_directSummand_of_directSum`).
   When `G i₀` is indecomposable, `N ≃ₗ[A] G i₀` and `N` exchanges with the `i₀`-th internal
   summand (`Module.exists_linearEquiv_and_isCompl_of_directSum`,
   `Module.exists_linearEquiv_and_isCompl_biSup_ne_of_iSupIndep`). Iterating yields finite-subset
   exchange (`Module.exists_embedding_linearEquiv_and_isCompl_of_iSupIndep`,
   `Module.exists_embedding_linearEquiv_and_isCompl_of_directSum`).
2. **Azumaya's Decomposition Theorem (Anderson–Fuller 12.6)**: if
   `(⨁ i : ι, G i) ≃ₗ[A] ⨁ k : κ, H k` with `∀ i, IsLocalRing (Module.End A (G i))` and
   `∀ k, TauCeti.IsIndecomposableModule A (H k)` (arbitrary index types `ι`, `κ`), then every `H k`
   is isomorphic to some `G i` (hence has local endomorphism ring), every isomorphism type `X`
   occurs with the same cardinal multiplicity on both sides
   (`Module.cardinal_lift_eq_of_infinite_directSum`, `Module.cardinal_eq_of_infinite_directSum`),
   and there exists a bijection `σ : ι ≃ κ` with `∀ i, Nonempty (G i ≃ₗ[A] H (σ i))`
   (`Module.exists_equiv_linearEquiv_of_infinite_directSumEquiv`,
   `Module.exists_equiv_linearEquiv_of_infinite_directSum_of_isLocalRing_end`,
   `Module.exists_equiv_linearEquiv_of_infinite_iSupIndep_of_isLocalRing_end`).

For countably generated modules, Kaplansky's decomposition lemma, and the
Crawley–Jónsson–Warfield theorem, see `PaperLib.RingTheory.KrullSchmidt.CrawleyJonssonWarfield`.

## Main declarations

* `Module.exists_isUnit_projection_of_directSum`,
  `Module.exists_isCompl_directSummand_of_directSum`,
  `Module.exists_linearEquiv_and_isCompl_of_directSum`,
  `Module.exists_linearEquiv_and_isCompl_biSup_ne_of_iSupIndep`,
  `Module.exists_embedding_linearEquiv_and_isCompl_of_iSupIndep`,
  `Module.exists_embedding_linearEquiv_and_isCompl_of_directSum`: Azumaya's exchange lemma and
  finite-subset exchange for arbitrary direct sums.
* `Module.exists_linearEquiv_of_infinite_directSum`,
  `Module.isLocalRing_end_of_infinite_directSum`,
  `Module.cardinal_lift_eq_of_infinite_directSum`, `Module.cardinal_eq_of_infinite_directSum`,
  `Module.exists_equiv_linearEquiv_of_infinite_directSumEquiv`,
  `Module.exists_equiv_linearEquiv_of_infinite_directSum_of_isLocalRing_end`,
  `Module.exists_equiv_linearEquiv_of_infinite_iSupIndep_of_isLocalRing_end`: Azumaya's
  decomposition theorem (AF 12.6) for arbitrary direct sums.

## References

* Jesús Efrén Pérez Terrazas, Luis Fernando Tzec Poot, *A second note on homological systems*,
  arXiv:2401.10069 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Module

open DirectSum Cardinal

universe u v v' w x y z

/-! ### Azumaya's exchange lemma for arbitrary direct sums -/

section InfiniteExchange

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

private lemma directSum_sum_support_apply {ι : Type w} [DecidableEq ι]
    {G : ι → Type y} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ (i : ι) (x : G i), Decidable (x ≠ 0)] (eM : M ≃ₗ[A] ⨁ i, G i) (m : M) :
    ∑ i ∈ (eM m).support,
      eM.symm (DirectSum.lof A ι G i (DirectSum.component A ι G i (eM m))) = m := by
  have hsum : ∑ i ∈ (eM m).support,
      DirectSum.lof A ι G i (DirectSum.component A ι G i (eM m)) = eM m :=
    DirectSum.sum_support_of (eM m)
  rw [← map_sum, hsum, eM.symm_apply_apply]

/-- **Azumaya's exchange lemma (projection unit form)** for an arbitrary direct sum: if
`eM : M ≃ₗ[A] ⨁ i, G i`, `IsCompl N S`, and `Module.End A N` is local, then picking any nonzero
`x₀ ∈ N` and looking at the finite support of `eM x₀`, some coordinate endomorphism
`p_N ∘ ι_{G i₀} ∘ π_{G i₀} ∘ ι_N` is a unit in `Module.End A N`. -/
theorem exists_isUnit_projection_of_directSum {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i)
    {N S : Submodule A M} (hNS : IsCompl N S) [IsLocalRing (Module.End A N)] :
    ∃ i₀ : ι,
      IsUnit ((N.projectionOnto S hNS ∘ₗ eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i₀) ∘ₗ
        (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap ∘ₗ N.subtype)) := by
  classical
  have : Nontrivial N := TauCeti.nontrivial_of_nontrivial_end (R := A)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : N)
  let F : Finset ι := (eM (x₀ : M)).support
  let f : ι → Module.End A N := fun i ↦
    (N.projectionOnto S hNS ∘ₗ eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i) ∘ₗ
      (DirectSum.component A ι G i ∘ₗ eM.toLinearMap ∘ₗ N.subtype)
  by_contra! hnonunit
  let g : Module.End A N := ∑ i ∈ F, f i
  have hg_nonunit : ¬ IsUnit g :=
    (IsLocalRing.nonunitsAddSubmonoid (Module.End A N)).sum_mem fun i _ ↦ hnonunit i
  have hunit : IsUnit ((1 : Module.End A N) - g) :=
    (IsLocalRing.isUnit_or_isUnit_one_sub_self g).resolve_left hg_nonunit
  have hgx₀ : g x₀ = x₀ := by
    rw [LinearMap.sum_apply]
    have hsum : ∑ i ∈ F, eM.symm (DirectSum.lof A ι G i
        (DirectSum.component A ι G i (eM (x₀ : M)))) = (x₀ : M) :=
      directSum_sum_support_apply eM (x₀ : M)
    have hp : N.projectionOnto S hNS (∑ i ∈ F, eM.symm (DirectSum.lof A ι G i
        (DirectSum.component A ι G i (eM (x₀ : M))))) = x₀ := by
      rw [hsum, Submodule.projectionOnto_apply_left]
    simpa only [map_sum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.subtype_apply, f] using hp
  have hzero : ((1 : Module.End A N) - g) x₀ = 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self, hgx₀, sub_self]
  have hinj : Function.Injective ((1 : Module.End A N) - g) :=
    ((Module.End.isUnit_iff _).mp hunit).1
  exact hx₀ (hinj (hzero.trans (map_zero ((1 : Module.End A N) - g)).symm))

/-- **Azumaya's exchange lemma (general summand form)**: if `eM : M ≃ₗ[A] ⨁ i, G i`,
`IsCompl N S`, and `Module.End A N` is local (without assuming the `G i` are indecomposable), then
`N` is isomorphic to a direct summand `K` of `G i₀` for some `i₀ : ι`, and `N` exchanges with `K`
inside `M`. -/
theorem exists_isCompl_directSummand_of_directSum {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i)
    {N S : Submodule A M} (hNS : IsCompl N S) [IsLocalRing (Module.End A N)] :
    ∃ (i₀ : ι) (K C₀ : Submodule A (G i₀)), IsCompl K C₀ ∧ Nonempty (N ≃ₗ[A] K) ∧
      IsCompl N (C₀.map (eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i₀) ⊔
        LinearMap.ker (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap)) := by
  obtain ⟨i₀, hu⟩ := exists_isUnit_projection_of_directSum eM hNS
  let pN : M →ₗ[A] N := N.projectionOnto S hNS
  let π₀ : M →ₗ[A] G i₀ := DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap
  let q₀ : G i₀ →ₗ[A] M := eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i₀
  have hπq : ∀ y : G i₀, π₀ (q₀ y) = y := fun y ↦ by simp [π₀, q₀]
  let u : Module.End A N := (pN ∘ₗ q₀) ∘ₗ (π₀ ∘ₗ N.subtype)
  have hbij : Function.Bijective u := (Module.End.isUnit_iff u).mp hu
  let uEquiv : N ≃ₗ[A] N := LinearEquiv.ofBijective u hbij
  let α : N →ₗ[A] G i₀ := π₀ ∘ₗ N.subtype
  let β : G i₀ →ₗ[A] N := uEquiv.symm.toLinearMap ∘ₗ pN ∘ₗ q₀
  have hβα : ∀ n : N, β (α n) = n := fun n ↦ by
    change uEquiv.symm (u n) = n
    exact uEquiv.symm_apply_apply n
  have hαinj : Function.Injective α := Function.LeftInverse.injective hβα
  let K : Submodule A (G i₀) := LinearMap.range α
  let C₀ : Submodule A (G i₀) := LinearMap.ker β
  have hKC : IsCompl K C₀ := by
    refine ⟨Submodule.disjoint_def.mpr ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun y ↦ ?_)⟩
    · rintro _ ⟨n, rfl⟩ hy
      rw [(hβα n).symm.trans (LinearMap.mem_ker.mp hy), map_zero]
    · have hyker : y - α (β y) ∈ C₀ := by
        rw [LinearMap.mem_ker, map_sub, hβα, sub_self]
      simpa only [add_sub_cancel] using
        Submodule.add_mem_sup (LinearMap.mem_range_self α (β y)) hyker
  refine ⟨i₀, K, C₀, hKC, ⟨LinearEquiv.ofInjective α hαinj⟩, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxN hsum
    obtain ⟨_, ⟨c, hc, rfl⟩, k, hk, hck⟩ := Submodule.mem_sup.mp hsum
    have hπ : π₀ x = c := by
      rw [← hck, map_add, hπq, LinearMap.mem_ker.mp hk, add_zero]
    have hc' : α ⟨x, hxN⟩ = c := hπ
    have hn0 : (⟨x, hxN⟩ : N) = 0 := by
      rw [← hβα ⟨x, hxN⟩, hc', LinearMap.mem_ker.mp hc]
    exact congrArg Subtype.val hn0
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro m
    let y : G i₀ := π₀ m
    let n : N := β y
    have hm1 : m - q₀ y ∈ LinearMap.ker π₀ := by
      rw [LinearMap.mem_ker, map_sub, hπq, sub_self]
    have hn1 : (n : M) - q₀ (α n) ∈ LinearMap.ker π₀ := by
      rw [LinearMap.mem_ker, map_sub, hπq]
      exact sub_self (α n)
    have hc : y - α n ∈ C₀ := by
      rw [LinearMap.mem_ker, map_sub, hβα, sub_self]
    have hdecomp : m = (n : M) + (q₀ (y - α n) + ((m - q₀ y) - ((n : M) - q₀ (α n)))) := by
      rw [map_sub]
      abel
    rw [hdecomp]
    let S₁ : Submodule A M := C₀.map (eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i₀)
    let S₂ : Submodule A M := LinearMap.ker (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap)
    have hmem1 : q₀ (y - α n) ∈ S₁ := ⟨y - α n, hc, rfl⟩
    have hmem2 : (m - q₀ y) - ((n : M) - q₀ (α n)) ∈ S₂ := (LinearMap.ker π₀).sub_mem hm1 hn1
    have hmem12 : q₀ (y - α n) + ((m - q₀ y) - ((n : M) - q₀ (α n))) ∈ S₁ ⊔ S₂ :=
      Submodule.add_mem_sup hmem1 hmem2
    exact Submodule.add_mem_sup n.property hmem12

/-- **Azumaya's exchange lemma** for an arbitrary direct sum of indecomposable modules: if
`eM : M ≃ₗ[A] ⨁ i, G i`, `∀ i, TauCeti.IsIndecomposableModule A (G i)`, `IsCompl N S`, and
`Module.End A N` is local, then `N ≃ₗ[A] G i₀` for some `i₀ : ι` and `N` complements
`LinearMap.ker (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap)` in `M`. -/
theorem exists_linearEquiv_and_isCompl_of_directSum {ι : Type w} {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i)
    (hGind : ∀ i, TauCeti.IsIndecomposableModule A (G i)) {N S : Submodule A M}
    (hNS : IsCompl N S) [IsLocalRing (Module.End A N)] :
    ∃ i₀ : ι, Nonempty (N ≃ₗ[A] G i₀) ∧
      IsCompl N (LinearMap.ker (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap)) := by
  classical
  have : Nontrivial N := TauCeti.nontrivial_of_nontrivial_end (R := A)
  obtain ⟨i₀, hu⟩ := exists_isUnit_projection_of_directSum eM hNS
  let pN : M →ₗ[A] N := N.projectionOnto S hNS
  let π₀ : M →ₗ[A] G i₀ := DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap
  let q₀ : G i₀ →ₗ[A] M := eM.symm.toLinearMap ∘ₗ DirectSum.lof A ι G i₀
  have hbij : Function.Bijective (π₀ ∘ₗ N.subtype) :=
    (hGind i₀).bijective_of_bijective_comp (g := pN ∘ₗ q₀) ((Module.End.isUnit_iff _).mp hu)
  refine ⟨i₀, ⟨LinearEquiv.ofBijective _ hbij⟩, ?_, ?_⟩
  · exact LinearMap.injective_domRestrict_iff.mp hbij.1
  · refine (LinearMap.surjective_domRestrict_iff ?_).mp hbij.2
    intro y
    exact ⟨q₀ y, by simp [q₀]⟩

private lemma ker_component_comp_eq_biSup_ne {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (eM : M ≃ₗ[A] ⨁ i, G i) (i₀ : ι) :
    LinearMap.ker (DirectSum.component A ι G i₀ ∘ₗ eM.toLinearMap) =
      ⨆ j, ⨆ (_ : j ≠ i₀),
        (LinearMap.range (DirectSum.lof A ι G j)).map eM.symm.toLinearMap := by
  classical
  refine le_antisymm ?_ ?_
  · intro m hm
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hm
    rw [← directSum_sum_support_apply eM m]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hne : j ≠ i₀ := by
      rintro rfl
      exact DFinsupp.mem_support_iff.mp hj hm
    exact Submodule.mem_iSup_of_mem j <| Submodule.mem_iSup_of_mem hne
      ⟨DirectSum.lof A ι G j (DirectSum.component A ι G j (eM m)), ⟨_, rfl⟩, rfl⟩
  · refine iSup_le fun j ↦ iSup_le fun hj y hy ↦ ?_
    rcases hy with ⟨_, ⟨x, rfl⟩, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, ← DirectSum.apply_eq_component, DirectSum.lof_eq_of]
    exact DirectSum.of_eq_of_ne _ _ _ hj.symm

/-- **Azumaya's exchange lemma (internal `iSupIndep` form)** for an arbitrary index type `ι`
(without `[Finite ι]`): if `Q : ι → Submodule A M` is an internal direct sum of indecomposable
submodules and `IsCompl N S` with `IsLocalRing (Module.End A N)`, then `N ≃ₗ[A] Q i₀` for some
`i₀ : ι` and `IsCompl N (⨆ j, ⨆ (_ : j ≠ i₀), Q j)`. -/
theorem exists_linearEquiv_and_isCompl_biSup_ne_of_iSupIndep {ι : Type w}
    {Q : ι → Submodule A M} (hQi : iSupIndep Q) (hQt : ⨆ i, Q i = ⊤)
    (hQind : ∀ i, TauCeti.IsIndecomposableModule A (Q i)) {N S : Submodule A M}
    (hNS : IsCompl N S) [IsLocalRing (Module.End A N)] :
    ∃ i₀ : ι, Nonempty (N ≃ₗ[A] Q i₀) ∧ IsCompl N (⨆ j, ⨆ (_ : j ≠ i₀), Q j) := by
  classical
  have hInt : DirectSum.IsInternal Q :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Q).mpr ⟨hQi, hQt⟩
  let eM : M ≃ₗ[A] ⨁ i, Q i := (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) hInt).symm
  obtain ⟨i₀, he, hcompl⟩ := exists_linearEquiv_and_isCompl_of_directSum eM hQind hNS
  have hker : LinearMap.ker (DirectSum.component A ι (fun i ↦ Q i) i₀ ∘ₗ eM.toLinearMap) =
      ⨆ j, ⨆ (_ : j ≠ i₀), Q j := by
    rw [ker_component_comp_eq_biSup_ne]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    ext m
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      change DirectSum.coeLinearMap Q (DirectSum.lof A ι (fun i ↦ Q i) j y) ∈ Q j
      rw [DirectSum.coeLinearMap_lof]
      exact y.property
    · intro hm
      refine ⟨DirectSum.lof A ι (fun i ↦ Q i) j ⟨m, hm⟩, ⟨⟨m, hm⟩, rfl⟩, ?_⟩
      change DirectSum.coeLinearMap Q (DirectSum.lof A ι (fun i ↦ Q i) j ⟨m, hm⟩) = m
      rw [DirectSum.coeLinearMap_lof]
  exact ⟨i₀, he, hker ▸ hcompl⟩

/-- **Finite-subset exchange (internal `iSupIndep` form)**: given two internal direct-sum
decompositions `(P i)_{i : ι}` (with local endomorphism rings) and `(Q k)_{k : κ}` (into
indecomposable summands) of `M`, every finite subset `F : Finset ι` admits an injection `σ : F ↪ κ`
with `P i ≃ₗ[A] Q (σ i)` for all `i ∈ F` and `IsCompl (⨆ i ∈ F, P i) (⨆ k ∉ Set.range σ, Q k)`. -/
theorem exists_embedding_linearEquiv_and_isCompl_of_iSupIndep {ι : Type w} {κ : Type x}
    {P : ι → Submodule A M} (hPi : iSupIndep P) (hPt : ⨆ i, P i = ⊤)
    (hPloc : ∀ i, IsLocalRing (Module.End A (P i)))
    {Q : κ → Submodule A M} (hQi : iSupIndep Q) (hQt : ⨆ k, Q k = ⊤)
    (hQind : ∀ k, TauCeti.IsIndecomposableModule A (Q k)) (F : Finset ι) :
    ∃ σ : F ↪ κ, (∀ i : F, Nonempty (P i.val ≃ₗ[A] Q (σ i))) ∧
      IsCompl (⨆ i ∈ F, P i) (⨆ k ∉ Set.range σ, Q k) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    let σ₀ : (∅ : Finset ι) ↪ κ :=
      ⟨fun i ↦ False.elim (Finset.notMem_empty i.val i.property),
        fun a ↦ False.elim (Finset.notMem_empty a.val a.property)⟩
    refine ⟨σ₀, fun i ↦ False.elim (Finset.notMem_empty i.val i.property), ?_⟩
    have hU : (⨆ i ∈ (∅ : Finset ι), P i) = ⊥ := by simp
    have hV : (⨆ k ∉ Set.range σ₀, Q k) = ⊤ := by
      rw [← hQt]
      refine le_antisymm (iSup_le fun k ↦ iSup_le fun _ ↦ le_iSup Q k) (iSup_le fun k ↦ ?_)
      refine le_iSup_of_le k (le_iSup_of_le ?_ le_rfl)
      rintro ⟨⟨i, hi⟩, -⟩
      exact Finset.notMem_empty i hi
    rw [hU, hV]
    exact isCompl_bot_top
  | @insert i₀ F' hi₀ ih =>
    obtain ⟨σ', hσ'e, hUV⟩ := ih
    let U : Submodule A M := ⨆ i ∈ F', P i
    let V : Submodule A M := ⨆ k ∉ Set.range σ', Q k
    change IsCompl U V at hUV
    let R : Submodule A M := ⨆ i, ⨆ (_ : i ≠ i₀), P i
    have hPR : IsCompl (P i₀) R := hPi.isCompl_biSup_ne hPt i₀
    have hUR : U ≤ R := iSup_le fun i ↦ iSup_le fun hi ↦
      le_iSup_of_le i (le_iSup_of_le (fun h ↦ hi₀ (h ▸ hi)) le_rfl)
    let πV : M →ₗ[A] V := V.projectionOnto U hUV.symm
    have hkerπV : LinearMap.ker πV = U := Submodule.ker_projectionOnto hUV.symm
    let P'₀ : Submodule A V := (P i₀).map πV
    let R' : Submodule A V := R.map πV
    have hinjP' : Function.Injective (πV.domRestrict (P i₀)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro p hp
      have hpU : (p : M) ∈ U := hkerπV ▸ LinearMap.mem_ker.mp hp
      exact Subtype.ext (Submodule.disjoint_def.mp hPR.disjoint p p.property (hUR hpU))
    have heP' : P i₀ ≃ₗ[A] P'₀ :=
      (LinearEquiv.ofInjective _ hinjP').trans (LinearEquiv.ofEq _ _ (by ext v; simp [P'₀]))
    have : IsLocalRing (Module.End A P'₀) :=
      have := hPloc i₀
      heP'.conjRingEquiv.isLocalRing
    have hPR' : IsCompl P'₀ R' := by
      refine ⟨Submodule.disjoint_def.mpr ?_,
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)⟩
      · rintro _ ⟨p, hp, rfl⟩ ⟨r, hr, hpr⟩
        have hsub : p - r ∈ U :=
          hkerπV ▸ LinearMap.mem_ker.mpr (by rw [map_sub, hpr, sub_self])
        have hpR : p ∈ R := by
          rw [show p = (p - r) + r by abel]
          exact R.add_mem (hUR hsub) hr
        rw [Submodule.disjoint_def.mp hPR.disjoint p hp hpR, map_zero]
      · obtain ⟨p, hp, r, hr, hpr⟩ :=
          Submodule.mem_sup.mp (hPR.sup_eq_top.symm ▸ (Submodule.mem_top : (v : M) ∈ ⊤))
        have hv : πV p + πV r = v := by
          rw [← map_add, hpr, Submodule.projectionOnto_apply_left]
        exact hv ▸ Submodule.add_mem_sup ⟨p, hp, rfl⟩ ⟨r, hr, rfl⟩
    let sκ : Set κ := (Set.range σ')ᶜ
    have hVint : DirectSum.IsInternal fun k : sκ ↦ (Q k.val).comap V.subtype :=
      DirectSum.isInternal_biSup_submodule_of_iSupIndep sκ (hQi.comp Subtype.val_injective)
    have hVi := hVint.submodule_iSupIndep
    have hVt := hVint.submodule_iSup_eq_top
    let Q' : sκ → Submodule A V := fun k ↦ (Q k.val).comap V.subtype
    have hQle : ∀ k : sκ, Q k.val ≤ V := fun k ↦
      le_iSup_of_le k.val (le_iSup_of_le k.property le_rfl)
    have hQQ' : ∀ k : sκ, Q k.val ≃ₗ[A] Q' k := fun k ↦
      (Submodule.comapSubtypeEquivOfLe (hQle k)).symm
    have hQ'ind : ∀ k : sκ, TauCeti.IsIndecomposableModule A (Q' k) := fun k ↦
      (hQind k.val).of_linearEquiv (hQQ' k)
    obtain ⟨k₀, ⟨heV⟩, hcomplV⟩ :=
      exists_linearEquiv_and_isCompl_biSup_ne_of_iSupIndep hVi hVt hQ'ind hPR'
    let σFun : ↥(insert i₀ F') → κ := fun i ↦
      if hi : i.val = i₀ then k₀.val
      else σ' ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hi⟩
    have hσInj : Function.Injective σFun := by
      intro a b hab
      dsimp only [σFun] at hab
      split_ifs at hab with ha hb hb
      · exact Subtype.ext (ha.trans hb.symm)
      · exact False.elim (k₀.property ⟨_, hab.symm⟩)
      · exact False.elim (k₀.property ⟨_, hab⟩)
      · have hinj : (⟨a.val, (Finset.mem_insert.mp a.property).resolve_left ha⟩ : ↥F') =
            ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left hb⟩ := σ'.injective hab
        exact Subtype.ext (congrArg (Subtype.val : ↥F' → ι) hinj)
    let σ : ↥(insert i₀ F') ↪ κ := ⟨σFun, hσInj⟩
    have hrangeσ : Set.range σ = insert k₀.val (Set.range σ') := by
      ext k
      simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩
        change σFun ⟨i, hi⟩ = k₀.val ∨ _
        dsimp only [σFun]
        split_ifs with h
        · exact Or.inl rfl
        · refine Or.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩, ?_⟩
          simp [σ, σFun, h]
      · rintro (rfl | ⟨⟨i, hi⟩, rfl⟩)
        · exact ⟨⟨i₀, Finset.mem_insert_self i₀ F'⟩, by simp [σ, σFun]⟩
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
          have hmem : σ ⟨i, Finset.mem_insert_of_mem hi⟩ = σ' ⟨i, hi⟩ := by
            simp [σ, σFun, hne]
          exact ⟨⟨i, Finset.mem_insert_of_mem hi⟩, hmem⟩
    let W : Submodule A M := ⨆ k ∉ Set.range σ, Q k
    have hWsub : (⨆ j, ⨆ (_ : j ≠ k₀), Q' j).map V.subtype = W := by
      rw [Submodule.map_iSup]
      refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun k ↦ iSup_le fun hk ↦ ?_)
      · rw [Submodule.map_iSup]
        refine iSup_le fun hj ↦ ?_
        have hjk : j.val ∉ Set.range σ := by
          rw [hrangeσ, Set.mem_insert_iff, not_or]
          exact ⟨fun heq ↦ hj (Subtype.ext heq), j.property⟩
        refine le_trans (Submodule.map_comap_le _ _)
          (le_iSup_of_le j.val (le_iSup_of_le hjk le_rfl))
      · have hks : k ∉ Set.range σ' := fun h ↦
          hk (hrangeσ ▸ Set.mem_insert_of_mem k₀.val h)
        have hkne : (⟨k, hks⟩ : sκ) ≠ k₀ := fun h ↦
          hk (hrangeσ ▸ Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
        refine le_iSup_of_le ⟨k, hks⟩ ?_
        rw [Submodule.map_iSup]
        refine le_iSup_of_le hkne ?_
        rw [Submodule.map_comap_subtype, inf_of_le_right (hQle ⟨k, hks⟩)]
    have hWle : W ≤ V := by
      rw [← hWsub]
      exact Submodule.map_subtype_le _ _
    have hWcomap : W.comap V.subtype = ⨆ j, ⨆ (_ : j ≠ k₀), Q' j := by
      apply Submodule.map_injective_of_injective V.injective_subtype
      rw [Submodule.map_comap_subtype, inf_of_le_right hWle, hWsub]
    refine ⟨σ, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      dsimp only
      by_cases h : i = i₀
      · have hσ : σ ⟨i, hi⟩ = k₀.val := by simp [σ, σFun, h]
        rw [hσ]
        exact ⟨(LinearEquiv.ofEq _ _ (congrArg P h)).trans
          (heP'.trans (heV.trans (hQQ' k₀).symm))⟩
      · have hσ : σ ⟨i, hi⟩ = σ' ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩ := by
          simp [σ, σFun, h]
        rw [hσ]
        exact hσ'e ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
    · rw [Submodule.disjoint_def]
      rintro x hxPU hxW
      have hxV : x ∈ V := hWle hxW
      have hxW' : ⟨x, hxV⟩ ∈ W.comap V.subtype := hxW
      rw [hWcomap] at hxW'
      have hxPU' : x ∈ P i₀ ⊔ U := by
        simpa only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, U] using hxPU
      obtain ⟨p, hp, u, hu, hpu⟩ := Submodule.mem_sup.mp hxPU'
      have hπx : πV x = ⟨x, hxV⟩ := Submodule.projectionOnto_apply_of_mem_left hUV.symm hxV
      have hπu : πV u = 0 := by
        rw [← LinearMap.mem_ker, hkerπV]
        exact hu
      have hxP' : ⟨x, hxV⟩ ∈ P'₀ := by
        rw [← hπx, ← hpu, map_add, hπu, add_zero]
        exact ⟨p, hp, rfl⟩
      have hx0 : (⟨x, hxV⟩ : V) = 0 :=
        Submodule.disjoint_def.mp hcomplV.disjoint _ hxP' hxW'
      exact congrArg Subtype.val hx0
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro m
      obtain ⟨u₁, hu₁, v, hv, huv⟩ :=
        Submodule.mem_sup.mp (hUV.sup_eq_top.symm ▸ (Submodule.mem_top : m ∈ ⊤))
      have hVtop : (⟨v, hv⟩ : V) ∈ P'₀ ⊔ (⨆ j, ⨆ (_ : j ≠ k₀), Q' j) :=
        hcomplV.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨_, ⟨p, hp, rfl⟩, w, hw, hpw⟩ := Submodule.mem_sup.mp hVtop
      let u₂ : M := U.projection V hUV p
      have hu₂ : u₂ ∈ U := Submodule.projection_apply_mem hUV p
      have hpproj : u₂ + (πV p : M) = p := Submodule.projection_add_projection_eq_self hUV p
      have hwW : (w : M) ∈ W := hWsub ▸ ⟨w, hw, rfl⟩
      have hv_eq : v = (πV p : M) + (w : M) := congrArg Subtype.val hpw.symm
      have hm_eq : m = (p + (u₁ - u₂)) + (w : M) := by
        calc m = u₁ + v := huv.symm
          _ = u₁ + ((πV p : M) + (w : M)) := by rw [hv_eq]
          _ = (u₂ + (πV p : M) + (u₁ - u₂)) + (w : M) := by abel
          _ = (p + (u₁ - u₂)) + (w : M) := by rw [hpproj]
      have hpU : p + (u₁ - u₂) ∈ ⨆ i ∈ insert i₀ F', P i := by
        rw [show (⨆ i ∈ insert i₀ F', P i) = P i₀ ⊔ U by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, U]]
        exact Submodule.add_mem_sup hp (U.sub_mem hu₁ hu₂)
      exact hm_eq ▸ Submodule.add_mem_sup hpU hwW

private lemma iSupIndep_range_lof {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] :
    iSupIndep fun i ↦ LinearMap.range (DirectSum.lof A ι G i) := by
  intro i
  rw [Submodule.disjoint_def]
  rintro x ⟨b, rfl⟩ hx
  have hle : (⨆ j, ⨆ (_ : j ≠ i), LinearMap.range (DirectSum.lof A ι G j)) ≤
      LinearMap.ker (DirectSum.component A ι G i) := by
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    rw [LinearMap.range_le_ker_iff]
    simp [DirectSum.component_comp_lof, hj]
  have hb : b = 0 := by simpa using hle hx
  rw [hb, map_zero]

private lemma iSup_range_lof_map_eq_top {ι : Type w} [DecidableEq ι] {G : ι → Type y}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (e : M ≃ₗ[A] ⨁ i, G i) :
    (⨆ i, (LinearMap.range (DirectSum.lof A ι G i)).map e.symm.toLinearMap) = ⊤ := by
  have htop : ⨆ i, LinearMap.range (DirectSum.lof A ι G i) = ⊤ := DFinsupp.iSup_range_lsingle
  rw [← Submodule.map_iSup, htop, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr e.symm.surjective

/-- **Finite-subset exchange (external direct-sum form)**: given `eG : M ≃ₗ[A] ⨁ i, G i` and
`eH : M ≃ₗ[A] ⨁ k, H k` (arbitrary `ι, κ`) with local endomorphism rings on `G i` and
indecomposable `H k`, any finite subset `F : Finset ι` embeds via `σ : F ↪ κ` with
`G i ≃ₗ[A] H (σ i)` and internal direct-sum complementation in `M`. -/
theorem exists_embedding_linearEquiv_and_isCompl_of_directSum {ι : Type w} {κ : Type x}
    [DecidableEq ι] [DecidableEq κ]
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (eG : M ≃ₗ[A] ⨁ i, G i) (eH : M ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k)) (F : Finset ι) :
    ∃ σ : F ↪ κ, (∀ i : F, Nonempty (G i.val ≃ₗ[A] H (σ i))) ∧
      IsCompl (⨆ i ∈ F, (LinearMap.range (DirectSum.lof A ι G i)).map eG.symm.toLinearMap)
        (⨆ k ∉ Set.range σ, (LinearMap.range (DirectSum.lof A κ H k)).map eH.symm.toLinearMap) := by
  let P : ι → Submodule A M := fun i ↦
    (LinearMap.range (DirectSum.lof A ι G i)).map eG.symm.toLinearMap
  let Q : κ → Submodule A M := fun k ↦
    (LinearMap.range (DirectSum.lof A κ H k)).map eH.symm.toLinearMap
  have hPi : iSupIndep P := LinearMap.iSupIndep_map _ eG.symm.injective iSupIndep_range_lof
  have hPt : ⨆ i, P i = ⊤ := iSup_range_lof_map_eq_top eG
  have hGP : ∀ i, G i ≃ₗ[A] P i := fun i ↦
    (LinearEquiv.ofInjective (DirectSum.lof A ι G i) DFinsupp.single_injective).trans
      (Submodule.equivMapOfInjective _ eG.symm.injective _)
  have hPloc : ∀ i, IsLocalRing (Module.End A (P i)) := fun i ↦
    have := hGloc i
    (hGP i).conjRingEquiv.isLocalRing
  have hQi : iSupIndep Q := LinearMap.iSupIndep_map _ eH.symm.injective iSupIndep_range_lof
  have hQt : ⨆ k, Q k = ⊤ := iSup_range_lof_map_eq_top eH
  have hHQ : ∀ k, H k ≃ₗ[A] Q k := fun k ↦
    (LinearEquiv.ofInjective (DirectSum.lof A κ H k) DFinsupp.single_injective).trans
      (Submodule.equivMapOfInjective _ eH.symm.injective _)
  have hQind : ∀ k, TauCeti.IsIndecomposableModule A (Q k) := fun k ↦
    (hHind k).of_linearEquiv (hHQ k)
  obtain ⟨σ, hσ, hcompl⟩ :=
    exists_embedding_linearEquiv_and_isCompl_of_iSupIndep hPi hPt hPloc hQi hQt hQind F
  exact ⟨σ, fun i ↦ ⟨(hGP i.val).trans ((hσ i).some.trans (hHQ (σ i)).symm)⟩, hcompl⟩

end InfiniteExchange

/-! ### Azumaya's decomposition theorem (Anderson–Fuller 12.6) -/

section AzumayaInfinite

variable {A : Type u} [Ring A]

/-- If `(⨁ i : ι, G i) ≃ₗ[A] ⨁ k : κ, H k` where every `G i` has a local endomorphism ring and
every `H k` is indecomposable, then every `H k` is isomorphic to `G i` for some `i : ι`. -/
theorem exists_linearEquiv_of_infinite_directSum {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k)) (k : κ) :
    ∃ i : ι, Nonempty (H k ≃ₗ[A] G i) := by
  classical
  have := (hHind k).nontrivial
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H k)
  let x₀ : ⨁ i, G i := e.symm (DirectSum.lof A κ H k y₀)
  let F : Finset ι := x₀.support
  obtain ⟨σ, hσ, hcompl⟩ :=
    exists_embedding_linearEquiv_and_isCompl_of_directSum (LinearEquiv.refl A _) e hGloc hHind F
  have hk_range : k ∈ Set.range σ := by
    by_contra hk
    have hxF : x₀ ∈ ⨆ i ∈ F, (LinearMap.range (DirectSum.lof A ι G i)).map
        (LinearEquiv.refl A (⨁ i, G i)).toLinearMap := by
      rw [← DirectSum.sum_support_of x₀]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem i <|
        Submodule.mem_iSup_of_mem hi ⟨DirectSum.lof A ι G i (x₀ i), ⟨x₀ i, rfl⟩, rfl⟩
    have hxV : x₀ ∈ ⨆ k' ∉ Set.range σ,
        (LinearMap.range (DirectSum.lof A κ H k')).map e.symm.toLinearMap :=
      Submodule.mem_iSup_of_mem k <| Submodule.mem_iSup_of_mem hk
        ⟨DirectSum.lof A κ H k y₀, ⟨y₀, rfl⟩, rfl⟩
    have hx0 : x₀ = 0 := Submodule.disjoint_def.mp hcompl.disjoint x₀ hxF hxV
    have hy0 : DirectSum.lof A κ H k y₀ = 0 := by simpa [x₀] using congrArg e hx0
    exact hy₀ (DFinsupp.single_injective (hy0.trans (map_zero (DirectSum.lof A κ H k)).symm))
  obtain ⟨i, hi⟩ := hk_range
  obtain ⟨e_i⟩ := hσ i
  rw [hi] at e_i
  exact ⟨i.val, ⟨e_i.symm⟩⟩

/-- In the situation of `Module.exists_linearEquiv_of_infinite_directSum`, every summand `H k` also
has a local endomorphism ring. -/
theorem isLocalRing_end_of_infinite_directSum {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k)) (k : κ) :
    IsLocalRing (Module.End A (H k)) := by
  obtain ⟨i, ⟨eh⟩⟩ := exists_linearEquiv_of_infinite_directSum e hGloc hHind k
  have := hGloc i
  exact eh.symm.conjRingEquiv.isLocalRing

private lemma equiv_of_finite_directSum_subtype {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k))
    {X : Type v'} [AddCommGroup X] [Module A X]
    (hfin : Finite {i : ι // Nonempty (G i ≃ₗ[A] X)}) :
    Nonempty ({i : ι // Nonempty (G i ≃ₗ[A] X)} ≃ {k : κ // Nonempty (H k ≃ₗ[A] X)}) := by
  classical
  have hSetFin : ({i : ι | Nonempty (G i ≃ₗ[A] X)} : Set ι).Finite :=
    Set.finite_coe_iff.mpr hfin
  let F : Finset ι := hSetFin.toFinset
  have hF_mem : ∀ i : ι, i ∈ F ↔ Nonempty (G i ≃ₗ[A] X) := fun i ↦ by
    simp [F]
  obtain ⟨σ, hσ, hcompl⟩ :=
    exists_embedding_linearEquiv_and_isCompl_of_directSum (LinearEquiv.refl A _) e hGloc hHind F
  let P : ι → Submodule A (⨁ i, G i) := fun i ↦
    (LinearMap.range (DirectSum.lof A ι G i)).map (LinearEquiv.refl A _).toLinearMap
  let Q : κ → Submodule A (⨁ i, G i) := fun k ↦
    (LinearMap.range (DirectSum.lof A κ H k)).map e.symm.toLinearMap
  let U : Submodule A (⨁ i, G i) := ⨆ i ∈ F, P i
  let U' : Submodule A (⨁ i, G i) := ⨆ i ∉ F, P i
  let V : Submodule A (⨁ i, G i) := ⨆ k ∉ Set.range σ, Q k
  have hPi : iSupIndep P :=
    LinearMap.iSupIndep_map _ (LinearEquiv.refl A _).injective iSupIndep_range_lof
  have hPt : ⨆ i, P i = ⊤ := iSup_range_lof_map_eq_top (LinearEquiv.refl A _)
  have hUU' : IsCompl U U' := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxU hxU' ↦ ?_, codisjoint_iff.mpr ?_⟩
    · have hle1 : U ≤ ⨅ i, ⨅ (_ : i ∉ F), LinearMap.ker (DirectSum.component A ι G i) := by
        refine iSup_le fun j ↦ iSup_le fun hj ↦ le_iInf fun i ↦ le_iInf fun hi ↦ ?_
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        rw [LinearMap.mem_ker, ← DirectSum.apply_eq_component, LinearEquiv.refl_toLinearMap,
          LinearMap.id_apply, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne j i m (fun h ↦ hi (h ▸ hj))
      have hle2 : U' ≤ ⨅ i, ⨅ (_ : i ∈ F), LinearMap.ker (DirectSum.component A ι G i) := by
        refine iSup_le fun j ↦ iSup_le fun hj ↦ le_iInf fun i ↦ le_iInf fun hi ↦ ?_
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        rw [LinearMap.mem_ker, ← DirectSum.apply_eq_component, LinearEquiv.refl_toLinearMap,
          LinearMap.id_apply, DirectSum.lof_eq_of]
        exact DirectSum.of_eq_of_ne j i m (fun h ↦ hj (h ▸ hi))
      ext i
      by_cases hi : i ∈ F
      · exact LinearMap.mem_ker.mp
          ((hle2.trans (iInf_le_of_le i (iInf_le _ hi))) hxU')
      · exact LinearMap.mem_ker.mp
          ((hle1.trans (iInf_le_of_le i (iInf_le _ hi))) hxU)
    · rw [eq_top_iff, ← hPt]
      refine iSup_le fun i ↦ ?_
      by_cases hi : i ∈ F
      · exact le_sup_of_le_left (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
      · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
  have hVU' : V ≃ₗ[A] U' :=
    (Submodule.quotientEquivOfIsCompl U V hcompl).symm.trans
      (Submodule.quotientEquivOfIsCompl U U' hUU')
  have hK_range : ∀ k : κ, Nonempty (H k ≃ₗ[A] X) → k ∈ Set.range σ := by
    intro k ⟨hkX⟩
    by_contra hk
    let sκ : Set κ := (Set.range σ)ᶜ
    have hVint : DirectSum.IsInternal fun k' : sκ ↦ (Q k'.val).comap V.subtype :=
      DirectSum.isInternal_biSup_submodule_of_iSupIndep sκ <|
        (LinearMap.iSupIndep_map _ e.symm.injective iSupIndep_range_lof).comp
          Subtype.val_injective
    let sι : Set ι := (F : Set ι)ᶜ
    have hU'int : DirectSum.IsInternal fun i : sι ↦ (P i.val).comap U'.subtype :=
      DirectSum.isInternal_biSup_submodule_of_iSupIndep sι (hPi.comp Subtype.val_injective)
    let eV : V ≃ₗ[A] ⨁ k' : sκ, (Q k'.val).comap V.subtype :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hVint).symm
    let eU' : U' ≃ₗ[A] ⨁ i : sι, (P i.val).comap U'.subtype :=
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hU'int).symm
    have hQle : ∀ k' : sκ, Q k'.val ≤ V := fun k' ↦
      le_iSup_of_le k'.val (le_iSup_of_le k'.property le_rfl)
    have hPle : ∀ i : sι, P i.val ≤ U' := fun i ↦
      le_iSup_of_le i.val (le_iSup_of_le i.property le_rfl)
    let hQkEquiv : H k ≃ₗ[A] (Q k).comap V.subtype :=
      ((LinearEquiv.ofInjective (DirectSum.lof A κ H k) DFinsupp.single_injective).trans
        (Submodule.equivMapOfInjective _ e.symm.injective _)).trans
        (Submodule.comapSubtypeEquivOfLe (hQle ⟨k, hk⟩)).symm
    have hPiEquiv : ∀ i : sι, G i.val ≃ₗ[A] (P i.val).comap U'.subtype := fun i ↦
      ((LinearEquiv.ofInjective (DirectSum.lof A ι G i.val) DFinsupp.single_injective).trans
        (Submodule.equivMapOfInjective _ (LinearEquiv.refl A _).injective _)).trans
        (Submodule.comapSubtypeEquivOfLe (hPle i)).symm
    have hP'loc : ∀ i : sι, IsLocalRing (Module.End A ((P i.val).comap U'.subtype)) := fun i ↦
      have := hGloc i.val
      (hPiEquiv i).conjRingEquiv.isLocalRing
    have hVind : ∀ k' : sκ, TauCeti.IsIndecomposableModule A ((Q k'.val).comap V.subtype) := by
      intro k'
      have hQ' : H k'.val ≃ₗ[A] (Q k'.val).comap V.subtype :=
        ((LinearEquiv.ofInjective (DirectSum.lof A κ H k'.val) DFinsupp.single_injective).trans
          (Submodule.equivMapOfInjective _ e.symm.injective _)).trans
          (Submodule.comapSubtypeEquivOfLe (hQle k')).symm
      exact (hHind k'.val).of_linearEquiv hQ'
    let eComp : (⨁ i : sι, ↥((P i.val).comap U'.subtype)) ≃ₗ[A]
        ⨁ k' : sκ, ↥((Q k'.val).comap V.subtype) :=
      eU'.symm.trans (hVU'.symm.trans eV)
    obtain ⟨i₀, ⟨hi₀⟩⟩ := exists_linearEquiv_of_infinite_directSum (A := A)
      (G := fun i : sι ↦ ↥((P i.val).comap U'.subtype))
      (H := fun k' : sκ ↦ ↥((Q k'.val).comap V.subtype))
      eComp hP'loc (fun k' ↦ hVind k') (⟨k, hk⟩ : sκ)
    exact i₀.property
      ((hF_mem i₀.val).mpr ⟨(hPiEquiv i₀).trans (hi₀.symm.trans (hQkEquiv.symm.trans hkX))⟩)
  refine ⟨Equiv.ofBijective
    (fun i : {i : ι // Nonempty (G i ≃ₗ[A] X)} ↦
      ⟨σ ⟨i.val, (hF_mem i.val).mpr i.property⟩,
        ⟨(hσ ⟨i.val, (hF_mem i.val).mpr i.property⟩).some.symm.trans i.property.some⟩⟩)
    ⟨fun a b hab ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
  · have hσeq : (⟨a.val, (hF_mem a.val).mpr a.property⟩ : ↥F) =
        ⟨b.val, (hF_mem b.val).mpr b.property⟩ :=
      σ.injective (congrArg Subtype.val hab)
    exact Subtype.ext (congrArg (Subtype.val : ↥F → ι) hσeq)
  · obtain ⟨⟨i, hi⟩, hσi⟩ := hK_range k hk
    exact ⟨⟨i, (hF_mem i).mp hi⟩, Subtype.ext hσi⟩

private lemma cardinal_le_of_infinite {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k))
    {X : Type v'} [AddCommGroup X] [Module A X]
    (hinf : Infinite {i : ι // Nonempty (G i ≃ₗ[A] X)}) :
    Cardinal.lift.{w, x} (Cardinal.mk {k : κ // Nonempty (H k ≃ₗ[A] X)}) ≤
      Cardinal.lift.{x, w} (Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[A] X)}) := by
  classical
  let I_X := {i : ι // Nonempty (G i ≃ₗ[A] X)}
  let K_X := {k : κ // Nonempty (H k ≃ₗ[A] X)}
  obtain ⟨i_ref⟩ := (inferInstance : Nonempty I_X)
  have : IsLocalRing (Module.End A X) :=
    have := hGloc i_ref.val
    i_ref.property.some.conjRingEquiv.isLocalRing
  have : Nontrivial X := TauCeti.nontrivial_of_nontrivial_end (R := A)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let φ : ∀ i : I_X, X ≃ₗ[A] G i.val := fun i ↦ i.property.some.symm
  let S : I_X → Set K_X := fun i ↦
    {k : K_X | DirectSum.component A κ H k.val (e (DirectSum.lof A ι G i.val (φ i x₀))) ≠ 0}
  have hSfin : ∀ i : I_X, (S i).Finite := by
    intro i
    let z := e (DirectSum.lof A ι G i.val (φ i x₀))
    have hsub : S i ⊆ {k : K_X | k.val ∈ z.support} := fun k hk ↦
      DFinsupp.mem_support_iff.mpr hk
    exact ((z.support.finite_toSet).preimage Subtype.val_injective.injOn).subset hsub
  have hcover : (⋃ i : I_X, S i) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun k ↦ Set.mem_iUnion.mpr ?_
    have hHloc : IsLocalRing (Module.End A (H k.val)) :=
      isLocalRing_end_of_infinite_directSum e hGloc hHind k.val
    have hGind : ∀ i, TauCeti.IsIndecomposableModule A (G i) := fun i ↦
      have := hGloc i
      TauCeti.isIndecomposableModule_of_isLocalRing_end
    let qk : H k.val →ₗ[A] ⨁ i, G i := e.symm.toLinearMap ∘ₗ DirectSum.lof A κ H k.val
    let πk : (⨁ i, G i) →ₗ[A] H k.val := DirectSum.component A κ H k.val ∘ₗ e.toLinearMap
    let N : Submodule A (⨁ i, G i) := LinearMap.range qk
    let S_sub : Submodule A (⨁ i, G i) := LinearMap.ker πk
    have hπqk : ∀ y : H k.val, πk (qk y) = y := fun y ↦ by simp [πk, qk]
    have hNS : IsCompl N S_sub := by
      refine ⟨Submodule.disjoint_def.mpr ?_,
        codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)⟩
      · rintro _ ⟨y, rfl⟩ hy
        rw [(hπqk y).symm.trans (LinearMap.mem_ker.mp hy), map_zero]
      · have hv : v - qk (πk v) ∈ S_sub := by
          rw [LinearMap.mem_ker, map_sub, hπqk, sub_self]
        simpa only [add_sub_cancel] using
          Submodule.add_mem_sup (LinearMap.mem_range_self qk (πk v)) hv
    let eN : H k.val ≃ₗ[A] N := LinearEquiv.ofInjective qk (Function.LeftInverse.injective hπqk)
    have : IsLocalRing (Module.End A N) := eN.conjRingEquiv.isLocalRing
    obtain ⟨i, hu⟩ := exists_isUnit_projection_of_directSum (LinearEquiv.refl A (⨁ i, G i)) hNS
    let pN := N.projectionOnto S_sub hNS
    let fN : Module.End A N :=
      (pN ∘ₗ DirectSum.lof A ι G i) ∘ₗ (DirectSum.component A ι G i ∘ₗ N.subtype)
    let fH : Module.End A (H k.val) :=
      (πk ∘ₗ DirectSum.lof A ι G i) ∘ₗ (DirectSum.component A ι G i ∘ₗ qk)
    have hconj : ∀ y : H k.val, eN (fH y) = fN (eN y) := by
      intro y
      apply Subtype.ext
      let w : ⨁ i, G i := DirectSum.lof A ι G i (DirectSum.component A ι G i (qk y))
      have hw : w - qk (πk w) ∈ S_sub := by
        rw [LinearMap.mem_ker, map_sub, hπqk, sub_self]
      have hleft : pN (qk (πk w)) = ⟨qk (πk w), ⟨πk w, rfl⟩⟩ :=
        Submodule.projectionOnto_apply_of_mem_left hNS ⟨πk w, rfl⟩
      have hright : pN (w - qk (πk w)) = 0 := Submodule.projectionOnto_apply_of_mem_right hNS hw
      have hsum : qk (πk w) + (w - qk (πk w)) = w := add_sub_cancel _ _
      change qk (πk w) = (pN w : ⨁ i, G i)
      conv_rhs => rw [← hsum, map_add, hleft, hright, add_zero]
    have hcomp_bij : Function.Bijective fH := by
      have hfN_bij : Function.Bijective fN := (Module.End.isUnit_iff _).mp hu
      have hcomp : Function.Bijective (eN.toLinearMap ∘ₗ fH) := by
        rw [show (eN.toLinearMap ∘ₗ fH : H k.val →ₗ[A] N) = fN ∘ₗ eN.toLinearMap from
          LinearMap.ext hconj]
        exact hfN_bij.comp eN.bijective
      exact (eN.bijective.of_comp_iff' _).mp hcomp
    have : Nontrivial (H k.val) := TauCeti.nontrivial_of_nontrivial_end (R := A) (M := H k.val)
    have hbij1 : Function.Bijective (DirectSum.component A ι G i ∘ₗ qk) :=
      (hGind i).bijective_of_bijective_comp hcomp_bij
    have hbij2 : Function.Bijective (πk ∘ₗ DirectSum.lof A ι G i) :=
      ⟨fun a b hab ↦ by
        obtain ⟨y₁, hy₁⟩ := hbij1.2 a
        obtain ⟨y₂, hy₂⟩ := hbij1.2 b
        have hcomp : fH y₁ = fH y₂ := by
          change (πk ∘ₗ DirectSum.lof A ι G i) ((DirectSum.component A ι G i ∘ₗ qk) y₁) =
            (πk ∘ₗ DirectSum.lof A ι G i) ((DirectSum.component A ι G i ∘ₗ qk) y₂)
          rw [hy₁, hy₂, hab]
        rw [← hy₁, ← hy₂, hcomp_bij.1 hcomp],
      fun z ↦ by
        obtain ⟨y, hy⟩ := hcomp_bij.2 z
        exact ⟨(DirectSum.component A ι G i ∘ₗ qk) y, hy⟩⟩
    have hi_mem : Nonempty (G i ≃ₗ[A] X) :=
      ⟨(LinearEquiv.ofBijective _ hbij1).symm.trans k.property.some⟩
    refine ⟨⟨i, hi_mem⟩, ?_⟩
    change (πk ∘ₗ DirectSum.lof A ι G i) (φ ⟨i, hi_mem⟩ x₀) ≠ 0
    intro hzero
    have harg : φ ⟨i, hi_mem⟩ x₀ = 0 := hbij2.1 (hzero.trans (map_zero _).symm)
    exact hx₀ ((φ ⟨i, hi_mem⟩).injective (harg.trans (map_zero _).symm))
  have hle_iUnion : Cardinal.lift.{w, x} (Cardinal.mk K_X) ≤
      Cardinal.lift.{w, x} (Cardinal.mk (⋃ i : I_X, S i)) := by
    rw [hcover, Cardinal.mk_univ]
  have hle_mul : Cardinal.lift.{w, x} (Cardinal.mk (⋃ i : I_X, S i)) ≤
      Cardinal.lift.{x, w} (Cardinal.mk I_X) *
        ⨆ i : I_X, Cardinal.lift.{w, x} (Cardinal.mk (S i)) :=
    Cardinal.mk_iUnion_le_lift S
  have hsup_le : (⨆ i : I_X, Cardinal.lift.{w, x} (Cardinal.mk (S i))) ≤ ℵ₀ := by
    refine ciSup_le' fun i ↦ ?_
    have : Finite (S i) := hSfin i
    exact (Cardinal.lift_lt_aleph0.mpr (Cardinal.mk_lt_aleph0 (S i))).le
  have hmul_le : Cardinal.lift.{x, w} (Cardinal.mk I_X) *
      (⨆ i : I_X, Cardinal.lift.{w, x} (Cardinal.mk (S i))) ≤
      Cardinal.lift.{x, w} (Cardinal.mk I_X) * ℵ₀ :=
    mul_le_mul' le_rfl hsup_le
  have hinf_lift : ℵ₀ ≤ Cardinal.lift.{x, w} (Cardinal.mk I_X) :=
    Cardinal.aleph0_le_lift.mpr (Cardinal.aleph0_le_mk I_X)
  have hmul_eq : Cardinal.lift.{x, w} (Cardinal.mk I_X) * ℵ₀ =
      Cardinal.lift.{x, w} (Cardinal.mk I_X) :=
    Cardinal.mul_aleph0_eq hinf_lift
  exact hle_iUnion.trans (hle_mul.trans (hmul_le.trans_eq hmul_eq))

/-- **Azumaya's Decomposition Theorem (Anderson–Fuller 12.6, lifted cardinal form)**: if
`(⨁ i : ι, G i) ≃ₗ[A] ⨁ k : κ, H k` where every `G i` has a local endomorphism ring and every
`H k` is indecomposable, then for any `A`-module `X`, the cardinalities of indices isomorphic to
`X` agree on both sides. -/
theorem cardinal_lift_eq_of_infinite_directSum {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k))
    (X : Type v') [AddCommGroup X] [Module A X] :
    Cardinal.lift.{x, w} (Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[A] X)}) =
      Cardinal.lift.{w, x} (Cardinal.mk {k : κ // Nonempty (H k ≃ₗ[A] X)}) := by
  have hHloc : ∀ k, IsLocalRing (Module.End A (H k)) :=
    isLocalRing_end_of_infinite_directSum e hGloc hHind
  have hGind : ∀ i, TauCeti.IsIndecomposableModule A (G i) := fun i ↦
    have := hGloc i
    TauCeti.isIndecomposableModule_of_isLocalRing_end
  by_cases hIfin : Finite {i : ι // Nonempty (G i ≃ₗ[A] X)}
  · obtain ⟨eqv⟩ := equiv_of_finite_directSum_subtype e hGloc hHind hIfin
    exact Cardinal.lift_mk_eq'.mpr ⟨eqv⟩
  by_cases hKfin : Finite {k : κ // Nonempty (H k ≃ₗ[A] X)}
  · obtain ⟨eqv⟩ := equiv_of_finite_directSum_subtype e.symm hHloc hGind hKfin
    exact (Cardinal.lift_mk_eq'.mpr ⟨eqv⟩).symm
  have : Infinite {i : ι // Nonempty (G i ≃ₗ[A] X)} := not_finite_iff_infinite.mp hIfin
  have : Infinite {k : κ // Nonempty (H k ≃ₗ[A] X)} := not_finite_iff_infinite.mp hKfin
  exact le_antisymm
    (cardinal_le_of_infinite e.symm hHloc hGind ‹_›)
    (cardinal_le_of_infinite e hGloc hHind ‹_›)

/-- **Azumaya's Decomposition Theorem (same-universe cardinal form)**: when `ι, κ : Type w`,
`Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[A] X)} = Cardinal.mk {k : κ // Nonempty (H k ≃ₗ[A] X)}`. -/
theorem cardinal_eq_of_infinite_directSum {ι κ : Type w}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k))
    (X : Type v') [AddCommGroup X] [Module A X] :
    Cardinal.mk {i : ι // Nonempty (G i ≃ₗ[A] X)} =
      Cardinal.mk {k : κ // Nonempty (H k ≃ₗ[A] X)} := by
  simpa only [Cardinal.lift_id] using
    cardinal_lift_eq_of_infinite_directSum e hGloc hHind X

private lemma azumaya_fiber_equiv {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k))
    {I₀ : Type w} {K₀ : Type x} (X : Type v') [AddCommGroup X] [Module A X]
    (eI : I₀ ≃ {i : ι // Nonempty (G i ≃ₗ[A] X)})
    (eK : K₀ ≃ {k : κ // Nonempty (H k ≃ₗ[A] X)}) :
    Nonempty (I₀ ≃ K₀) := by
  have hcard := cardinal_lift_eq_of_infinite_directSum e hGloc hHind X
  rw [← Cardinal.mk_congr eI, ← Cardinal.mk_congr eK] at hcard
  exact Cardinal.lift_mk_eq'.mp hcard

/-- **Azumaya's Decomposition Theorem (Anderson–Fuller 12.6, bijection form)**: if
`(⨁ i : ι, G i) ≃ₗ[A] ⨁ k : κ, H k` where every `G i` has a local endomorphism ring and every
`H k` is indecomposable, then there exists a bijection `σ : ι ≃ κ` such that
`G i ≃ₗ[A] H (σ i)` for every `i : ι`. -/
theorem exists_equiv_linearEquiv_of_infinite_directSumEquiv {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (e : (⨁ i, G i) ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (G i ≃ₗ[A] H (σ i)) := by
  classical
  let rel : ι ⊕ κ → ι ⊕ κ → Prop := fun a b ↦ match a, b with
    | Sum.inl i, Sum.inl i' => Nonempty (G i ≃ₗ[A] G i')
    | Sum.inl i, Sum.inr k => Nonempty (G i ≃ₗ[A] H k)
    | Sum.inr k, Sum.inl i => Nonempty (H k ≃ₗ[A] G i)
    | Sum.inr k, Sum.inr k' => Nonempty (H k ≃ₗ[A] H k')
  have hrel_equiv : Equivalence rel := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i | k) <;> exact ⟨LinearEquiv.refl A _⟩
    · rintro (i | k) (i' | k') ⟨e'⟩ <;> exact ⟨e'.symm⟩
    · rintro (i | k) (i' | k') (i'' | k'') ⟨e₁⟩ ⟨e₂⟩ <;> exact ⟨e₁.trans e₂⟩
  let S : Setoid (ι ⊕ κ) := ⟨rel, hrel_equiv⟩
  let Q := Quotient S
  let I_c : Q → Type w := fun c ↦ {i : ι // Quotient.mk S (Sum.inl i) = c}
  let K_c : Q → Type x := fun c ↦ {k : κ // Quotient.mk S (Sum.inr k) = c}
  have hfiber : ∀ c : Q, Nonempty (I_c c ≃ K_c c) := by
    intro c
    have hout : Quotient.mk S (Quot.out c) = c := Quot.out_eq c
    rcases h : Quot.out c with i₀ | k₀
    · rw [h] at hout
      exact azumaya_fiber_equiv e hGloc hHind (G i₀)
        ⟨fun i ↦ ⟨i.val, show rel (Sum.inl i.val) (Sum.inl i₀) from
            h ▸ Quotient.exact (i.property.trans hout.symm)⟩,
          fun i ↦ ⟨i.val,
            (Quotient.sound (show rel (Sum.inl i.val) (Sum.inl i₀) from i.property)).trans
              hout⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        ⟨fun k ↦ ⟨k.val, show rel (Sum.inr k.val) (Sum.inl i₀) from
            h ▸ Quotient.exact (k.property.trans hout.symm)⟩,
          fun k ↦ ⟨k.val,
            (Quotient.sound (show rel (Sum.inr k.val) (Sum.inl i₀) from k.property)).trans
              hout⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [h] at hout
      exact azumaya_fiber_equiv e hGloc hHind (H k₀)
        ⟨fun i ↦ ⟨i.val, show rel (Sum.inl i.val) (Sum.inr k₀) from
            h ▸ Quotient.exact (i.property.trans hout.symm)⟩,
          fun i ↦ ⟨i.val,
            (Quotient.sound (show rel (Sum.inl i.val) (Sum.inr k₀) from i.property)).trans
              hout⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        ⟨fun k ↦ ⟨k.val, show rel (Sum.inr k.val) (Sum.inr k₀) from
            h ▸ Quotient.exact (k.property.trans hout.symm)⟩,
          fun k ↦ ⟨k.val,
            (Quotient.sound (show rel (Sum.inr k.val) (Sum.inr k₀) from k.property)).trans
              hout⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqI : ι ≃ Σ c : Q, I_c c :=
    { toFun := fun i ↦ ⟨Quotient.mk S (Sum.inl i), ⟨i, rfl⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  let eqK : (Σ c : Q, K_c c) ≃ κ :=
    { toFun := fun p ↦ p.2.val
      invFun := fun k ↦ ⟨Quotient.mk S (Sum.inr k), ⟨k, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  let σ : ι ≃ κ := (eqI.trans (Equiv.sigmaCongrRight fun c ↦ (hfiber c).some)).trans eqK
  refine ⟨σ, fun i ↦ ?_⟩
  have hmk : Quotient.mk S (Sum.inl i) = Quotient.mk S (Sum.inr (σ i)) :=
    ((hfiber (Quotient.mk S (Sum.inl i))).some ⟨i, rfl⟩).property.symm
  exact Quotient.exact hmk

/-- **Azumaya's Decomposition Theorem (ambient module form)**: if `M ≃ₗ[A] ⨁ i : ι, G i` and
`M ≃ₗ[A] ⨁ k : κ, H k` where every `G i` has a local endomorphism ring and every `H k` is
indecomposable, then `∃ σ : ι ≃ κ, ∀ i, Nonempty (G i ≃ₗ[A] H (σ i))`. -/
theorem exists_equiv_linearEquiv_of_infinite_directSum_of_isLocalRing_end
    {M : Type v} [AddCommGroup M] [Module A M] {ι : Type w} {κ : Type x}
    {G : ι → Type y} {H : κ → Type z}
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ k, AddCommGroup (H k)] [∀ k, Module A (H k)]
    (eG : M ≃ₗ[A] ⨁ i, G i) (eH : M ≃ₗ[A] ⨁ k, H k)
    (hGloc : ∀ i, IsLocalRing (Module.End A (G i)))
    (hHind : ∀ k, TauCeti.IsIndecomposableModule A (H k)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (G i ≃ₗ[A] H (σ i)) :=
  exists_equiv_linearEquiv_of_infinite_directSumEquiv (eG.symm.trans eH) hGloc hHind

/-- **Azumaya's Decomposition Theorem (internal `iSupIndep` form)**: if `(P i)_{i : ι}` and
`(Q k)_{k : κ}` are internal direct-sum decompositions of `M` where every `P i` has a local
endomorphism ring and every `Q k` is indecomposable, then
`∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≃ₗ[A] Q (σ i))`. -/
theorem exists_equiv_linearEquiv_of_infinite_iSupIndep_of_isLocalRing_end
    {M : Type v} [AddCommGroup M] [Module A M] {ι : Type w} {κ : Type x}
    {P : ι → Submodule A M} {Q : κ → Submodule A M}
    (hPi : iSupIndep P) (hPt : ⨆ i, P i = ⊤)
    (hPloc : ∀ i, IsLocalRing (Module.End A (P i)))
    (hQi : iSupIndep Q) (hQt : ⨆ k, Q k = ⊤)
    (hQind : ∀ k, TauCeti.IsIndecomposableModule A (Q k)) :
    ∃ σ : ι ≃ κ, ∀ i, Nonempty (P i ≃ₗ[A] Q (σ i)) := by
  classical
  have hPInt : DirectSum.IsInternal P :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top P).mpr ⟨hPi, hPt⟩
  have hQInt : DirectSum.IsInternal Q :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top Q).mpr ⟨hQi, hQt⟩
  exact exists_equiv_linearEquiv_of_infinite_directSum_of_isLocalRing_end
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hPInt).symm
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) hQInt).symm hPloc hQind

end AzumayaInfinite

end Module
