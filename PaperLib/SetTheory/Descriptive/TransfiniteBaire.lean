module

public import PaperLib.SetTheory.Descriptive.SelivanovHierarchy
public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Data.Set.BoolIndicator
public import Mathlib.Topology.Connected.PathConnected

import PaperLib.SetTheory.Descriptive.BaireOne
import PaperLib.SetTheory.Descriptive.BorelUniformization
import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Transfinite Baire Function Hierarchy and the Lebesgue–Hausdorff–Banach Theorem

This module formalizes Baire's transfinite hierarchy of pointclasses `Descriptive.IsBaireClass ξ f`
indexed by ordinals `ξ`, proves its closure laws and forward
$\boldsymbol{\Sigma}^0_{\xi + 1}$-measurability into pseudometrizable targets, establishes the
Transfinite Lebesgue–Hausdorff–Banach Theorem (`2 ≤ ξ`) from pseudometrizable domains into separable
path-connected metrizable targets (Kuratowski; Kaczynski, 1967) with its closed-sandwich corollary,
and gives concrete class-$2$ and disconnected-target sharpness witnesses on `ℝ` and `Bool`.

## Main declarations

- `Descriptive.IsBaireClass`, `Descriptive.isBaireClass_zero_iff`,
  `Descriptive.isBaireClass_iff_of_one_le`, `Descriptive.isBaireClass_one_iff`,
  `Continuous.isBaireClass`, `Descriptive.isBaireClass_const`, `Descriptive.IsBaireClass.mono`,
  `Descriptive.IsBaireClass.comp_continuous`, `Continuous.comp_isBaireClass`,
  `Descriptive.IsBaireClass.domRestrict`, `Homeomorph.isBaireClass_comp_iff`,
  `Homeomorph.comp_isBaireClass_iff`, `Descriptive.IsBaireClass.isSelivanovSigma0_preimage`,
  `Descriptive.isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion`,
  `Descriptive.exists_delta0_approx_of_isSelivanovDelta0_succ`.
- `Descriptive.isBaireClass_of_forall_isOpen_isSelivanovSigma0_preimage`,
  `Descriptive.isBaireClass_iff_forall_isOpen_isSelivanovSigma0_preimage`,
  `Descriptive.isBaireClass_of_forall_isOpen_exists_isSelivanovSigma0_subset_preimage_closure`.
- `Descriptive.isBaireClass_two_indicator_rat_range`,
  `Descriptive.not_isBaireClass_one_indicator_rat_range`,
  `Descriptive.eq_const_of_isBaireClass_of_preconnectedSpace_bool`,
  `Descriptive.isSelivanovSigma0_preimage_boolIndicator_singleton_zero`,
  `Descriptive.not_isBaireClass_boolIndicator_singleton_zero`.

## References

* Connor Paul Wilson, *On the Baire class of $n$-dimensional boundary functions*,
  arXiv:2101.12580 (2021) (source licensed under CC BY 4.0).
-/

open Filter Function Metric Set TopologicalSpace Topology

namespace Descriptive

open PaperLib.Descriptive

/-! ### Transfinite Baire classes and basic closure properties -/

section BasicAPI

universe u v w z

/-- Transfinite Baire hierarchy $\mathcal{B}_\xi(X, Y)$ of maps `f : X → Y` between topological
spaces, indexed by ordinals `ξ : Ordinal`:
- At `ξ = 0`, `IsBaireClass 0 f` holds iff `Continuous f`.
- For `1 ≤ ξ`, `IsBaireClass ξ f` holds iff `f` is the pointwise limit of a sequence `g : ℕ → X → Y`
  with `IsBaireClass (η n) (g n)` for ordinals `η n < ξ`. -/
public inductive IsBaireClass {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] :
    Ordinal.{z} → (X → Y) → Prop where
  | zero {f : X → Y} (hf : Continuous f) : IsBaireClass 0 f
  | limit {ξ : Ordinal.{z}} (hξ : 1 ≤ ξ) (η : ℕ → Ordinal.{z}) (g : ℕ → X → Y)
      (hη : ∀ n, η n < ξ) (hg : ∀ n, IsBaireClass (η n) (g n))
      {f : X → Y} (hf : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
      IsBaireClass ξ f

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

@[simp, grind =] public theorem isBaireClass_zero_iff {f : X → Y} :
    IsBaireClass (0 : Ordinal.{z}) f ↔ Continuous f :=
  ⟨fun | .zero hf => hf | .limit hξ .. => absurd hξ (by simp), .zero⟩

/-- For `1 ≤ ξ`, `IsBaireClass ξ f` holds iff `f` is a sequential pointwise limit of maps in
strictly lower Baire classes. -/
public theorem isBaireClass_iff_of_one_le {ξ : Ordinal.{z}} (hξ : 1 ≤ ξ) {f : X → Y} :
    IsBaireClass ξ f ↔ ∃ (η : ℕ → Ordinal.{z}) (g : ℕ → X → Y), (∀ n, η n < ξ) ∧
      (∀ n, IsBaireClass (η n) (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  refine ⟨fun h ↦ ?_, fun ⟨η, g, hη, hg, hf⟩ ↦ .limit hξ η g hη hg hf⟩
  cases h with
  | zero => exact absurd hξ (by simp)
  | limit _ η g hη hg hf => exact ⟨η, g, hη, hg, hf⟩

@[simp, grind =] public theorem isBaireClass_one_iff {f : X → Y} :
    IsBaireClass (1 : Ordinal.{z}) f ↔ _root_.IsBaireClassOne f := by
  rw [isBaireClass_iff_of_one_le le_rfl, _root_.isBaireClassOne_iff]
  refine ⟨fun ⟨η, g, hη, hg, hf⟩ ↦ ⟨g, fun n ↦ ?_, hf⟩,
    fun ⟨g, hg, hf⟩ ↦ ⟨fun _ ↦ 0, g, fun _ ↦ zero_lt_one, fun n ↦ .zero (hg n), hf⟩⟩
  exact isBaireClass_zero_iff.mp (Order.lt_one_iff.mp (hη n) ▸ hg n)

/-- Monotonicity of `IsBaireClass ξ` in the ordinal index `ξ`. -/
public theorem IsBaireClass.mono {ξ ζ : Ordinal.{z}} {f : X → Y}
    (hf : IsBaireClass ξ f) (h : ξ ≤ ζ) : IsBaireClass ζ f := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact hf
  · exact .limit (Order.one_le_iff_pos.mpr (lt_of_le_of_lt zero_le hlt))
      (fun _ ↦ ξ) (fun _ ↦ f) (fun _ ↦ hlt) (fun _ ↦ hf) (fun _ ↦ tendsto_const_nhds)

/-- Every continuous map belongs to `IsBaireClass ξ` for every ordinal `ξ`. -/
public theorem _root_.Continuous.isBaireClass {f : X → Y} (hf : Continuous f) (ξ : Ordinal.{z}) :
    IsBaireClass ξ f := (IsBaireClass.zero hf).mono zero_le

/-- Every constant map belongs to `IsBaireClass ξ` for every ordinal `ξ`. -/
@[simp] public theorem isBaireClass_const {ξ : Ordinal.{z}} {y : Y} :
    IsBaireClass ξ (fun _ : X ↦ y) := continuous_const.isBaireClass ξ

/-- Precomposing an `IsBaireClass ξ` map with a continuous map preserves `IsBaireClass ξ`. -/
public theorem IsBaireClass.comp_continuous {f : Y → Z} {g : X → Y} {ξ : Ordinal.{z}}
    (hf : IsBaireClass ξ f) (hg : Continuous g) : IsBaireClass ξ (f ∘ g) := by
  induction hf with
  | zero hfc => exact .zero (hfc.comp hg)
  | limit hξ η h hη _ hlim ih => exact .limit hξ η (fun n ↦ h n ∘ g) hη ih fun x ↦ hlim (g x)

/-- Postcomposing an `IsBaireClass ξ` map with a continuous map preserves `IsBaireClass ξ`. -/
public theorem _root_.Continuous.comp_isBaireClass {g : Y → Z} {f : X → Y} {ξ : Ordinal.{z}}
    (hg : Continuous g) (hf : IsBaireClass ξ f) : IsBaireClass ξ (g ∘ f) := by
  induction hf with
  | zero hfc => exact .zero (hg.comp hfc)
  | @limit _ hξ η h hη _ f' hlim ih =>
    exact .limit hξ η (fun n ↦ g ∘ h n) hη ih fun x ↦ (hg.tendsto (f' x)).comp (hlim x)

/-- Restricting the domain of an `IsBaireClass ξ` map to any subset preserves `IsBaireClass ξ`. -/
public theorem IsBaireClass.domRestrict {f : X → Y} {ξ : Ordinal.{z}}
    (hf : IsBaireClass ξ f) (s : Set X) : IsBaireClass ξ (s.domRestrict f) :=
  hf.comp_continuous continuous_subtypeVal

@[simp, grind =] public theorem _root_.Homeomorph.isBaireClass_comp_iff (e : Y ≃ₜ Z)
    {ξ : Ordinal.{z}} {f : X → Y} : IsBaireClass ξ (e ∘ f) ↔ IsBaireClass ξ f :=
  ⟨fun h ↦ by simpa [← Function.comp_assoc] using e.symm.continuous.comp_isBaireClass h,
    fun h ↦ e.continuous.comp_isBaireClass h⟩

@[simp, grind =] public theorem _root_.Homeomorph.comp_isBaireClass_iff (e : X ≃ₜ Y)
    {ξ : Ordinal.{z}} {f : Y → Z} : IsBaireClass ξ (f ∘ e) ↔ IsBaireClass ξ f :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_continuous e.symm.continuous,
    fun h ↦ h.comp_continuous e.continuous⟩

end BasicAPI

/-! ### Pseudometrizable $\boldsymbol{\Sigma}^0_\alpha$ bridge and Borel measurability -/

section BorelMeasurability

universe u v

private lemma two_le_iff_one_lt {α : Ordinal} : (2 : Ordinal) ≤ α ↔ 1 < α := by
  rw [show (2 : Ordinal) = 1 + 1 by norm_num, Order.add_one_le_iff]

/-- On any pseudometrizable space `X` and any ordinal `α ≥ 2`, `IsSelivanovSigma0 α s` holds if and
only if `s` is a countable union of lower-level `IsSelivanovPi0` sets. -/
public theorem isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion {X : Type u} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {α : Ordinal} (hα : 2 ≤ α) {s : Set X} :
    IsSelivanovSigma0 α s ↔
      ∃ (β : ℕ → Ordinal) (P : ℕ → Set X),
        (∀ n, 1 ≤ β n ∧ β n < α) ∧ (∀ n, IsSelivanovPi0 (β n) (P n)) ∧ s = ⋃ n, P n := by
  refine ⟨fun hs ↦ ?_, fun ⟨β, P, hβ, hP, hs⟩ ↦
    hs ▸ IsSelivanovSigma0.iUnion_nat fun n ↦ (hP n).isSelivanovSigma0_of_lt (hβ n).2⟩
  induction α using WellFoundedLT.induction generalizing s with
  | ind α ih =>
    obtain ⟨γ, A, B, hγ, hA, hB, hs_eq⟩ := (isSelivanovSigma0_iff_of_two_le hα).mp hs
    have hpiece (i : ℕ) :
        ∃ R : ℕ → Set X, (∀ j, IsSelivanovPi0 (γ i) (R j)) ∧ A i \ B i = ⋃ j, R j := by
      rcases eq_or_lt_of_le (hA i).one_le with hγ1 | hγgt
      · have hAo : IsOpen (A i) := isSelivanovSigma0_one_iff.mp (hγ1 ▸ hA i)
        have hBo : IsOpen (B i) := isSelivanovSigma0_one_iff.mp (hγ1 ▸ hB i)
        obtain ⟨F, hFc, hAeq⟩ :=
          isBoldfaceSigma0_two_iff_exists_isClosed.mp hAo.isBoldfaceSigma0_two
        refine ⟨fun j ↦ F j ∩ (B i)ᶜ, fun j ↦ ?_, by rw [hAeq]; ext x; simp [mem_iUnion]⟩
        rw [← hγ1]; exact ((hFc j).inter hBo.isClosed_compl).isSelivanovPi0_one
      · obtain ⟨δ, Q, hδ, hQ, hAeq⟩ := ih (γ i) (hγ i) (two_le_iff_one_lt.mpr hγgt) (hA i)
        exact ⟨fun j ↦ Q j ∩ (B i)ᶜ, fun j ↦
          ((hQ j).mono (le_of_lt (hδ j).2)).inter (isSelivanovPi0_compl_iff.mpr (hB i)),
          by rw [hAeq]; ext x; simp [mem_iUnion]⟩
    choose R hR hReq using hpiece
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    refine ⟨fun k ↦ γ (e k).1, fun k ↦ R (e k).1 (e k).2,
      fun k ↦ ⟨(hA (e k).1).one_le, hγ (e k).1⟩, fun k ↦ hR (e k).1 (e k).2, ?_⟩
    rw [hs_eq]; ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun ⟨k, hx⟩ ↦ ⟨(e k).1, ?_⟩⟩
    · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hReq i ▸ hx)
      exact ⟨e.symm (i, j), by simpa using hxj⟩
    · rw [hReq (e k).1, mem_iUnion]; exact ⟨(e k).2, hx⟩

/-- Forward $\boldsymbol{\Sigma}^0_{\xi + 1}$-measurability of transfinite Baire-class maps: for any
topological space `X`, any pseudometrizable space `Y`, any `f : X → Y` satisfying
`IsBaireClass ξ f`, and any open set `U ⊆ Y`, the preimage `f ⁻¹' U` belongs to
`IsSelivanovSigma0 (ξ + 1)`. -/
public theorem IsBaireClass.isSelivanovSigma0_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {ξ : Ordinal} {f : X → Y} (hf : IsBaireClass ξ f) {U : Set Y} (hU : IsOpen U) :
    IsSelivanovSigma0 (ξ + 1) (f ⁻¹' U) := by
  induction hf generalizing U with
  | zero hfc => rw [zero_add]; exact isSelivanovSigma0_one_iff.mpr (hU.preimage hfc)
  | @limit ξ hξ η g hη _ f' hlim ih =>
    let _ : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
    have h1ξ1 : (1 : Ordinal) ≤ ξ + 1 := le_trans hξ le_self_add
    rcases eq_empty_or_nonempty Uᶜ with hUc | hUc
    · rw [compl_empty_iff.mp hUc, preimage_univ]; exact IsSelivanovSigma0.univ h1ξ1
    · let F : ℕ → Set Y := fun k ↦ {y : Y | ((k : ℝ) + 1)⁻¹ ≤ infDist y Uᶜ}
      have hFc (k : ℕ) : IsClosed (F k) := isClosed_le continuous_const (continuous_infDist_pt Uᶜ)
      let P : ℕ → Set X := fun k ↦ ⋂ m ∈ Ici k, g m ⁻¹' F k
      have hP (k : ℕ) : IsSelivanovPi0 ξ (P k) :=
        IsSelivanovPi0.biInter (Set.to_countable _) hξ fun m _ ↦
          (isSelivanovPi0_iff.mpr (ih m (hFc k).isOpen_compl)).mono
            (Order.add_one_le_iff.mpr (hη m))
      have heq : f' ⁻¹' U = ⋃ k : ℕ, P k := by
        refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · have hpos : 0 < infDist (f' x) Uᶜ :=
            (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (notMem_compl_iff.mpr hx)
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
          have hinf : Tendsto (fun m ↦ infDist (g m x) Uᶜ) atTop (𝓝 (infDist (f' x) Uᶜ)) :=
            ((continuous_infDist_pt Uᶜ).tendsto (f' x)).comp (hlim x)
          obtain ⟨M, hM⟩ := eventually_atTop.mp
            (hinf.eventually (Ioi_mem_nhds (half_lt_self hpos)))
          refine mem_iUnion.mpr ⟨max n M, mem_iInter₂.mpr fun m hm ↦ ?_⟩
          have hle_cast : (n : ℝ) + 1 ≤ ((max n M : ℕ) : ℝ) + 1 := by gcongr; exact le_max_left n M
          have hnk : (((max n M : ℕ) : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) hle_cast
          have h1 : ((n : ℝ) + 1)⁻¹ < infDist (f' x) Uᶜ / 2 := by simpa [one_div] using hn
          exact (hnk.trans h1.le).trans (hM m (le_trans (le_max_right n M) hm)).le
        · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
          have hinf : Tendsto (fun m ↦ infDist (g m x) Uᶜ) atTop (𝓝 (infDist (f' x) Uᶜ)) :=
            ((continuous_infDist_pt Uᶜ).tendsto (f' x)).comp (hlim x)
          have hle : ((k : ℝ) + 1)⁻¹ ≤ infDist (f' x) Uᶜ :=
            ge_of_tendsto hinf (eventually_atTop.mpr ⟨k, fun m hm ↦ mem_iInter₂.mp hk m hm⟩)
          exact notMem_compl_iff.mp ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr
            (lt_of_lt_of_le (by positivity) hle))
      rw [heq]
      exact IsSelivanovSigma0.iUnion_nat fun k ↦
        (hP k).isSelivanovSigma0_of_lt (Order.lt_add_one_iff.mpr le_rfl)

/-! ### Stabilizing $\boldsymbol{\Delta}^0_{\eta + 1}$ approximations and step maps -/

private lemma isSelivanovDelta0_biUnion_finset {X : Type u} [TopologicalSpace X] {ι : Type*}
    (I : Finset ι) {α : Ordinal} (hα : 1 ≤ α) {f : ι → Set X}
    (hf : ∀ i ∈ I, IsSelivanovDelta0 α (f i)) : IsSelivanovDelta0 α (⋃ i ∈ I, f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [IsSelivanovDelta0.empty hα]
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSelivanovDelta0_biInter_finset {X : Type u} [TopologicalSpace X] {ι : Type*}
    (I : Finset ι) {α : Ordinal} (hα : 1 ≤ α) {f : ι → Set X}
    (hf : ∀ i ∈ I, IsSelivanovDelta0 α (f i)) : IsSelivanovDelta0 α (⋂ i ∈ I, f i) := by
  classical
  induction I using Finset.induction with
  | empty => simp [IsSelivanovDelta0.univ hα]
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Stabilizing Lower-Level Ambiguous Approximation Lemma**: on any pseudometrizable space `X`,
for every ordinal `ξ ≥ 2` and every `B : Set X` satisfying `IsSelivanovDelta0 (ξ + 1) B`, there
exist ordinals `η : ℕ → Ordinal` with `1 ≤ η N < ξ` and sets `D : ℕ → Set X` satisfying
`IsSelivanovDelta0 (η N + 1) (D N)` whose membership stabilizes pointwise to `B` at every `x : X`.
-/
public theorem exists_delta0_approx_of_isSelivanovDelta0_succ {X : Type u} [TopologicalSpace X]
    [PseudoMetrizableSpace X] {ξ : Ordinal} (hξ : 2 ≤ ξ) {B : Set X}
    (hB : IsSelivanovDelta0 (ξ + 1) B) :
    ∃ (η : ℕ → Ordinal) (D : ℕ → Set X),
      (∀ N, 1 ≤ η N ∧ η N < ξ) ∧
    (∀ N, IsSelivanovDelta0 (η N + 1) (D N)) ∧ ∀ x, ∀ᶠ N in atTop, (x ∈ D N ↔ x ∈ B) := by
  classical
  have hξ1 : (2 : Ordinal) ≤ ξ + 1 := le_trans hξ le_self_add
  obtain ⟨γ₁, P, hγ₁, hP₀, hBeq⟩ :=
    (isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion hξ1).mp hB.isSelivanovSigma0
  obtain ⟨γ₂, Q, hγ₂, hQ₀, hBceq⟩ :=
    (isSelivanovSigma0_iff_exists_isSelivanovPi0_iUnion hξ1).mp hB.isSelivanovPi0
  choose β₁ A₁ A₂ hβ₁ hA₁ hA₂ hPceq using fun j ↦ (isSelivanovSigma0_iff_of_two_le hξ).mp
    (isSelivanovPi0_iff.mp ((hP₀ j).mono (Order.lt_add_one_iff.mp (hγ₁ j).2)))
  choose β₂ C₁ C₂ hβ₂ hC₁ hC₂ hQceq using fun j ↦ (isSelivanovSigma0_iff_of_two_le hξ).mp
    (isSelivanovPi0_iff.mp ((hQ₀ j).mono (Order.lt_add_one_iff.mp (hγ₂ j).2)))
  let I : ℕ → Finset (ℕ × ℕ) := fun N ↦ Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hIne (N : ℕ) : (I N).Nonempty := ⟨(0, 0), by simp [I]⟩
  let η : ℕ → Ordinal := fun N ↦ (I N).sup' (hIne N) fun p ↦ max 1 (max (β₁ p.1 p.2) (β₂ p.1 p.2))
  have hη_bounds (N : ℕ) : 1 ≤ η N ∧ η N < ξ :=
    ⟨le_trans (le_max_left _ _) (Finset.le_sup'
        (f := fun p : ℕ × ℕ ↦ max 1 (max (β₁ p.1 p.2) (β₂ p.1 p.2))) (by simp [I] : (0, 0) ∈ I N)),
      (Finset.sup'_lt_iff (hIne N)).mpr fun p _ ↦
        max_lt (two_le_iff_one_lt.mp hξ) (max_lt (hβ₁ p.1 p.2) (hβ₂ p.1 p.2))⟩
  let Spos : ℕ → ℕ → Set X := fun j N ↦ ⋂ r ∈ Finset.range (N + 1), (A₁ j r \ A₂ j r)ᶜ
  let Sneg : ℕ → ℕ → Set X := fun j N ↦ ⋂ r ∈ Finset.range (N + 1), (C₁ j r \ C₂ j r)ᶜ
  have hS_delta (N j : ℕ) (hj : j ∈ Finset.range (N + 1)) :
      IsSelivanovDelta0 (η N + 1) (Spos j N) ∧ IsSelivanovDelta0 (η N + 1) (Sneg j N) := by
    have h1 : (1 : Ordinal) ≤ η N + 1 := le_trans (hη_bounds N).1 le_self_add
    have hlt : η N < η N + 1 := Order.lt_add_one_iff.mpr le_rfl
    refine ⟨isSelivanovDelta0_biInter_finset _ h1 fun r hr ↦ ?_,
      isSelivanovDelta0_biInter_finset _ h1 fun r hr ↦ ?_⟩
    · have hle : β₁ j r ≤ η N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ max 1 (max (β₁ p.1 p.2) (β₂ p.1 p.2)))
          (Finset.mem_product.mpr ⟨hj, hr⟩ : (j, r) ∈ I N))
      exact (((hA₁ j r).mono hle).isSelivanovDelta0_of_lt hlt).sdiff
        (((hA₂ j r).mono hle).isSelivanovDelta0_of_lt hlt) |>.compl
    · have hle : β₂ j r ≤ η N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ max 1 (max (β₁ p.1 p.2) (β₂ p.1 p.2)))
          (Finset.mem_product.mpr ⟨hj, hr⟩ : (j, r) ∈ I N))
      exact (((hC₁ j r).mono hle).isSelivanovDelta0_of_lt hlt).sdiff
        (((hC₂ j r).mono hle).isSelivanovDelta0_of_lt hlt) |>.compl
  let D : ℕ → Set X := fun N ↦ ⋃ j ∈ Finset.range (N + 1),
    ((Spos j N \ Sneg j N) \ ⋃ i ∈ Finset.range j, (Spos i N ∪ Sneg i N))
  have hD_delta (N : ℕ) : IsSelivanovDelta0 (η N + 1) (D N) := by
    have h1 : (1 : Ordinal) ≤ η N + 1 := le_trans (hη_bounds N).1 le_self_add
    refine isSelivanovDelta0_biUnion_finset (Finset.range (N + 1)) h1 fun j hj ↦ ?_
    refine ((hS_delta N j hj).1.sdiff (hS_delta N j hj).2).sdiff
      (isSelivanovDelta0_biUnion_finset (Finset.range j) h1 fun i hi ↦ ?_)
    have hiN := Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    exact (hS_delta N i hiN).1.union (hS_delta N i hiN).2
  refine ⟨η, D, hη_bounds, hD_delta, fun x ↦ ?_⟩
  have hP_sub (j N : ℕ) {z : X} (hz : z ∈ P j) : z ∈ Spos j N :=
    mem_iInter₂.mpr fun r _ hm ↦ (hPceq j ▸ mem_iUnion.mpr ⟨r, hm⟩ : z ∈ (P j)ᶜ) hz
  have hQ_sub (j N : ℕ) {z : X} (hz : z ∈ Q j) : z ∈ Sneg j N :=
    mem_iInter₂.mpr fun r _ hm ↦ (hQceq j ▸ mem_iUnion.mpr ⟨r, hm⟩ : z ∈ (Q j)ᶜ) hz
  have hev_not_pos {j : ℕ} (hxP : x ∉ P j) : ∀ᶠ N in atTop, x ∉ Spos j N := by
    have hxc : x ∈ (P j)ᶜ := hxP; rw [hPceq j, mem_iUnion] at hxc; obtain ⟨r, hr⟩ := hxc
    filter_upwards [eventually_ge_atTop r] with N hNr hxS using
      mem_iInter₂.mp hxS r (Finset.mem_range.mpr (Nat.lt_succ_of_le hNr)) hr
  have hev_not_neg {j : ℕ} (hxQ : x ∉ Q j) : ∀ᶠ N in atTop, x ∉ Sneg j N := by
    have hxc : x ∈ (Q j)ᶜ := hxQ; rw [hQceq j, mem_iUnion] at hxc; obtain ⟨r, hr⟩ := hxc
    filter_upwards [eventually_ge_atTop r] with N hNr hxS using
      mem_iInter₂.mp hxS r (Finset.mem_range.mpr (Nat.lt_succ_of_le hNr)) hr
  have hex : ∃ j : ℕ, x ∈ P j ∪ Q j := by
    by_cases hxB : x ∈ B
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hBeq ▸ hxB); exact ⟨j, Or.inl hj⟩
    · have hxBc : x ∈ Bᶜ := hxB; rw [hBceq, mem_iUnion] at hxBc
      obtain ⟨j, hj⟩ := hxBc; exact ⟨j, Or.inr hj⟩
  let j₀ : ℕ := Nat.find hex
  have hev_lt : ∀ᶠ N in atTop, ∀ i ∈ Finset.range j₀, x ∉ Spos i N ∪ Sneg i N := by
    rw [eventually_all_finset]; intro i hi
    have hnot : x ∉ P i ∪ Q i := Nat.find_min hex (Finset.mem_range.mp hi)
    filter_upwards [hev_not_pos fun h ↦ hnot (Or.inl h),
      hev_not_neg fun h ↦ hnot (Or.inr h)] with N h1 h2 hm using hm.elim h1 h2
  by_cases hxB : x ∈ B
  · have hxnotQ : x ∉ Q j₀ := fun hQ0 ↦ (hBceq ▸ mem_iUnion.mpr ⟨j₀, hQ0⟩ : x ∈ Bᶜ) hxB
    have hxP₀ : x ∈ P j₀ := (Nat.find_spec hex).resolve_right hxnotQ
    filter_upwards [eventually_ge_atTop j₀, hev_lt, hev_not_neg hxnotQ] with N hjN hlt hnotNeg
    simp only [hxB, iff_true]
    refine mem_iUnion₂.mpr ⟨j₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hjN),
      ⟨hP_sub j₀ N hxP₀, hnotNeg⟩, fun hxU ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU; exact hlt i hi hxi
  · have hxQ₀ : x ∈ Q j₀ := (Nat.find_spec hex).resolve_left fun hP0 ↦
      hxB (hBeq ▸ mem_iUnion.mpr ⟨j₀, hP0⟩)
    filter_upwards [eventually_ge_atTop j₀, hev_lt] with N hjN hlt
    simp only [hxB, iff_false]; intro hxD
    obtain ⟨j, _, ⟨hxSpos, hxnotSneg⟩, hxnotPrev⟩ := mem_iUnion₂.mp hxD
    rcases lt_trichotomy j j₀ with hlt_j | rfl | hgt_j
    · exact hlt j (Finset.mem_range.mpr hlt_j) (Or.inl hxSpos)
    · exact hxnotSneg (hQ_sub j₀ N hxQ₀)
    · exact hxnotPrev (mem_iUnion₂.mpr
        ⟨j₀, Finset.mem_range.mpr hgt_j, Or.inr (hQ_sub j₀ N hxQ₀)⟩)

private lemma exists_continuous_interp_fin {Y : Type v} [TopologicalSpace Y]
    [PathConnectedSpace Y] :
    ∀ (K : ℕ) (z : Fin (K + 1) → Y),
      ∃ α : ℝ → Y, Continuous α ∧ ∀ i : Fin (K + 1), α (i : ℝ) = z i
  | 0, z => ⟨fun _ ↦ z 0, continuous_const, fun i ↦ by rw [Fin.eq_zero i]⟩
  | K + 1, z => by
    obtain ⟨α₀, hα₀c, hα₀⟩ := exists_continuous_interp_fin K (fun i ↦ z i.castSucc)
    let γ : Path (z (Fin.last K).castSucc) (z (Fin.last (K + 1))) :=
      (PathConnectedSpace.joined _ _).somePath
    let α : ℝ → Y := fun t ↦ if t ≤ (K : ℝ) then α₀ t else γ.extend (t - (K : ℝ))
    have hcont : Continuous α := by
      refine continuous_if_le continuous_id continuous_const hα₀c.continuousOn
        (γ.extend.continuous.comp (continuous_id.sub continuous_const)).continuousOn fun t ht ↦ ?_
      have hlast : α₀ (K : ℝ) = z (Fin.last K).castSucc := hα₀ (Fin.last K)
      simp [ht, hlast]
    refine ⟨α, hcont, fun i ↦ Fin.lastCases (by simp [α, Fin.val_last]) (fun j ↦ ?_) i⟩
    have hle : ((j : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Fin.is_le j
    simpa [α, Fin.val_castSucc, hle] using hα₀ j

private lemma isBaireClassOne_indicator_of_isSelivanovDelta0_two {X : Type u}
    [TopologicalSpace X] [PseudoMetrizableSpace X] {D : Set X}
    (hD : IsSelivanovDelta0 2 D) (c : ℝ) :
    _root_.IsBaireClassOne (D.indicator fun _ ↦ c) := by
  have heq : (D.indicator fun _ ↦ c) = (fun b : Bool ↦ if b then c else 0) ∘ D.boolIndicator := by
    ext x; by_cases hx : x ∈ D
    · simp [hx, (D.mem_iff_boolIndicator x).mp hx]
    · simp [hx, (D.notMem_iff_boolIndicator x).mp hx]
  rw [heq, ← isBaireOne_iff_isBaireClassOne_real]
  exact continuous_of_discreteTopology.comp_isBaireOne (isBaireOne_boolIndicator_iff.mpr
    ((isSelivanovDelta0_natCast_iff_isBoldfaceDelta0 (n := 2) (by omega)).mp hD))

private lemma exists_disjoint_fin_cover_of_delta0 {X : Type u} [TopologicalSpace X]
    {α : Ordinal} (hα : 1 ≤ α) {K : ℕ} (D : Fin (K + 1) → Set X)
    (hD : ∀ i, IsSelivanovDelta0 α (D i)) :
    ∃ Q : Fin (K + 1) → Set X,
      (∀ i, IsSelivanovDelta0 α (Q i)) ∧ Pairwise (Disjoint on Q) ∧ (⋃ i, Q i = univ) ∧
      (∀ {x : X} {P : Fin (K + 1) → Set X}, Pairwise (Disjoint on P) →
        (∀ i, x ∈ D i ↔ x ∈ P i) → ∀ i₀, x ∈ P i₀ → x ∈ Q i₀) := by
  classical
  let A : Fin (K + 1) → Set X := fun i ↦ if i = Fin.last K then univ else D i
  have hA (i : Fin (K + 1)) : IsSelivanovDelta0 α (A i) := by
    dsimp only [A]; split_ifs; exacts [IsSelivanovDelta0.univ hα, hD i]
  let Q : Fin (K + 1) → Set X := fun i ↦ A i \ ⋃ j ∈ Finset.univ.filter (· < i), A j
  refine ⟨Q, fun i ↦ (hA i).sdiff (isSelivanovDelta0_biUnion_finset _ hα fun j _ ↦ hA j),
    fun i₁ i₂ hne ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_, eq_univ_of_forall fun x ↦ ?_,
    fun {x P} hdisj hiff i₀ hxi₀ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hx₂.2 (mem_iUnion₂.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx₁.1⟩)
    · exact hx₁.2 (mem_iUnion₂.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hx₂.1⟩)
  · let S : Finset (Fin (K + 1)) := Finset.univ.filter fun i ↦ x ∈ A i
    have hSne : S.Nonempty := ⟨Fin.last K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [A]⟩⟩
    refine mem_iUnion.mpr ⟨S.min' hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, ?_⟩
    intro hxU; obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
    exact not_lt_of_ge (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
      (Finset.mem_filter.mp hj).2
  · refine ⟨by dsimp only [A]; split_ifs; exacts [mem_univ x, (hiff i₀).mpr hxi₀], fun hxU ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU
    have hjlt : j < i₀ := (Finset.mem_filter.mp hj).2
    have hjne : j ≠ Fin.last K := fun h ↦ not_le_of_gt hjlt (h ▸ Fin.le_last i₀)
    have hxjD : x ∈ D j := by simpa only [A, hjne, ↓reduceIte] using hxj
    exact disjoint_left.mp (hdisj hjlt.ne) ((hiff j).mp hxjD) hxi₀

private lemma isBaireClass_of_finite_isSelivanovDelta0_partition {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    {η : Ordinal} (hη : 1 ≤ η) {K : ℕ} {P : Fin (K + 1) → Set X} {z : Fin (K + 1) → Y} {f : X → Y}
    (hP : ∀ i, IsSelivanovDelta0 (η + 1) (P i))
    (hdisj : Pairwise (Disjoint on P)) (hcov : ⋃ i, P i = univ)
    (hf : ∀ i, ∀ x ∈ P i, f x = z i) :
    IsBaireClass η f := by
  classical
  induction η using WellFoundedLT.induction generalizing K P z f with
  | ind η ih =>
    rcases eq_or_lt_of_le hη with rfl | hlt
    · obtain ⟨α, hαc, hα⟩ := exists_continuous_interp_fin K z
      let u : X → ℝ := fun x ↦ ∑ i : Fin (K + 1), (P i).indicator (fun _ ↦ (i : ℝ)) x
      have hu_b1 : _root_.IsBaireClassOne u := by
        dsimp only [u]
        induction (Finset.univ : Finset (Fin (K + 1))) using Finset.induction_on with
        | empty => simp
        | insert i s hi ihs =>
          simp_rw [Finset.sum_insert hi]
          exact (isBaireClassOne_indicator_of_isSelivanovDelta0_two
            ((show (1 : Ordinal) + 1 = 2 by norm_num) ▸ hP i) (i : ℝ)).add ihs
      have hfeq : f = α ∘ u := by
        ext x; obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
        have hueq : u x = (i₀ : ℝ) := by
          dsimp only [u]; rw [Finset.sum_eq_single i₀]
          · exact indicator_of_mem hxi₀ _
          · exact fun i _ hii₀ ↦ indicator_of_notMem (disjoint_left.mp (hdisj hii₀.symm) hxi₀) _
          · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
        rw [Function.comp_apply, hueq, hα i₀, hf i₀ x hxi₀]
      rw [hfeq]; exact hαc.comp_isBaireClass (isBaireClass_one_iff.mpr hu_b1)
    · choose ηi Di hηi hDi hDiev using fun i ↦
        exists_delta0_approx_of_isSelivanovDelta0_succ (two_le_iff_one_lt.mpr hlt) (hP i)
      let γ : ℕ → Ordinal := fun N ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ηi i N)
      have hγ_bounds (N : ℕ) : 1 ≤ γ N ∧ γ N < η :=
        ⟨le_trans (hηi 0 N).1 (Finset.le_sup' (f := fun i ↦ ηi i N) (Finset.mem_univ 0)),
          (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ (hηi i N).2⟩
      have hDi_γ (N : ℕ) (i : Fin (K + 1)) : IsSelivanovDelta0 (γ N + 1) (Di i N) :=
        (hDi i N).mono (add_le_add_left
          (Finset.le_sup' (f := fun j ↦ ηi j N) (Finset.mem_univ i)) 1)
      choose Q hQ_delta hQ_disj hQ_cov hQ_mem using fun N ↦
        exists_disjoint_fin_cover_of_delta0 (le_trans (hγ_bounds N).1 le_self_add)
          (fun i ↦ Di i N) (hDi_γ N)
      have hexQ (N : ℕ) (x : X) : ∃ i : Fin (K + 1), x ∈ Q N i :=
        mem_iUnion.mp (hQ_cov N ▸ mem_univ x)
      let g : ℕ → X → Y := fun N x ↦ z (Classical.choose (hexQ N x))
      have hg_val (N : ℕ) (i : Fin (K + 1)) (x : X) (hx : x ∈ Q N i) : g N x = z i :=
        congrArg z (by_contra fun hne ↦
          disjoint_left.mp (hQ_disj N hne) (Classical.choose_spec (hexQ N x)) hx)
      refine .limit hη γ g (fun N ↦ (hγ_bounds N).2)
        (fun N ↦ ih (γ N) (hγ_bounds N).2 (hγ_bounds N).1 (hQ_delta N)
          (hQ_disj N) (hQ_cov N) (hg_val N)) fun x ↦ ?_
      obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_all.mpr fun i ↦ hDiev i x] with N hN
      rw [hg_val N i₀ x (hQ_mem N hdisj hN i₀ hxi₀), hf i₀ x hxi₀]

/-! ### Transfinite Lebesgue–Hausdorff–Banach Theorem for path-connected targets -/

private lemma prefix_trichotomy {α : Type*} :
    ∀ u₁ u₂ : List α, u₁ = u₂ ∨ (∃ k ∈ u₂, u₁ ++ [k] <+: u₂) ∨ (∃ k ∈ u₁, u₂ ++ [k] <+: u₁) ∨
      ∃ p k₁ k₂, k₁ ≠ k₂ ∧ p ++ [k₁] <+: u₁ ∧ p ++ [k₂] <+: u₂
  | [], [] => Or.inl rfl
  | [], k :: w => Or.inr (Or.inl ⟨k, List.mem_cons_self, ⟨w, rfl⟩⟩)
  | a :: v₁, [] => Or.inr (Or.inr (Or.inl ⟨a, List.mem_cons_self, ⟨v₁, rfl⟩⟩))
  | a :: v₁, b :: v₂ => by
    by_cases hab : a = b
    · subst hab
      rcases prefix_trichotomy v₁ v₂ with rfl | ⟨k, hk, hp⟩ | ⟨k, hk, hp⟩ | ⟨p, k₁, k₂, h, h₁, h₂⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, List.mem_cons_of_mem a hk, List.cons_prefix_cons.mpr ⟨rfl, hp⟩⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨k, List.mem_cons_of_mem a hk, List.cons_prefix_cons.mpr ⟨rfl, hp⟩⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a :: p, k₁, k₂, h,
          List.cons_prefix_cons.mpr ⟨rfl, h₁⟩, List.cons_prefix_cons.mpr ⟨rfl, h₂⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨[], a, b, hab, ⟨v₁, rfl⟩, ⟨v₂, rfl⟩⟩))

private lemma suffix_trichotomy {α : Type*} (τ₁ τ₂ : List α) :
    τ₁ = τ₂ ∨ (∃ k ∈ τ₂, (k :: τ₁) <:+ τ₂) ∨ (∃ k ∈ τ₁, (k :: τ₂) <:+ τ₁) ∨
      ∃ σ k₁ k₂, k₁ ≠ k₂ ∧ (k₁ :: σ) <:+ τ₁ ∧ (k₂ :: σ) <:+ τ₂ := by
  rcases prefix_trichotomy τ₁.reverse τ₂.reverse with heq | ⟨k, hk, hp⟩ | ⟨k, hk, hp⟩ |
    ⟨p, k₁, k₂, hne, hp₁, hp₂⟩
  · exact Or.inl (List.reverse_injective heq)
  · exact Or.inr (Or.inl ⟨k, List.mem_reverse.mp hk,
      List.reverse_prefix.mp (by simpa using hp : (k :: τ₁).reverse <+: τ₂.reverse)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, List.mem_reverse.mp hk,
      List.reverse_prefix.mp (by simpa using hp : (k :: τ₂).reverse <+: τ₁.reverse)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p.reverse, k₁, k₂, hne,
      List.reverse_prefix.mp (by simpa using hp₁ : (k₁ :: p.reverse).reverse <+: τ₁.reverse),
      List.reverse_prefix.mp (by simpa using hp₂ : (k₂ :: p.reverse).reverse <+: τ₂.reverse)⟩))

private def wordsUpTo (N : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d + 1 => insert [] ((Finset.range N ×ˢ wordsUpTo N d).image fun p ↦ p.1 :: p.2)

private lemma mem_wordsUpTo_iff (N d : ℕ) (σ : List ℕ) :
    σ ∈ wordsUpTo N d ↔ σ.length ≤ d ∧ ∀ k ∈ σ, k < N := by
  induction d generalizing σ with
  | zero => cases σ <;> simp [wordsUpTo]
  | succ d ih =>
    cases σ with
    | nil => simp [wordsUpTo]
    | cons k ρ =>
      simp only [wordsUpTo, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, Prod.exists, List.cons.injEq, List.length_cons,
        Nat.add_le_add_iff_right, List.mem_cons, forall_eq_or_imp]
      refine ⟨fun ⟨a, b, ⟨ha, hb⟩, hk, hρ⟩ ↦ ?_, fun ⟨hlen, hk, hall⟩ ↦
        ⟨k, ρ, ⟨hk, (ih ρ).mpr ⟨hlen, hall⟩⟩, rfl, rfl⟩⟩
      subst hk; subst hρ; exact ⟨((ih b).mp hb).1, ha, ((ih b).mp hb).2⟩

private def treeTilde {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ) : List ℕ → Set X
  | [] => univ
  | k :: ρ => treeTilde D_cell N ρ ∩ (D_cell (k :: ρ) N \ ⋃ j ∈ Finset.range k, D_cell (j :: ρ) N)

private def treeLeaf {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ) (σ : List ℕ) : Set X :=
  if σ.length < N then treeTilde D_cell N σ \ ⋃ k ∈ Finset.range N, treeTilde D_cell N (k :: σ)
  else treeTilde D_cell N σ

private lemma treeLeaf_sub_tilde {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ)
    (σ : List ℕ) : treeLeaf D_cell N σ ⊆ treeTilde D_cell N σ := by
  dsimp only [treeLeaf]; split_ifs; exacts [sdiff_subset, Subset.rfl]

private lemma treeTilde_suffix_sub {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ) :
    ∀ {σ τ : List ℕ}, σ <:+ τ → treeTilde D_cell N τ ⊆ treeTilde D_cell N σ := by
  rintro σ τ ⟨w, rfl⟩; induction w with
  | nil => exact Subset.rfl
  | cons k w ih => exact inter_subset_left.trans ih

private lemma treeLeaf_cov_sub {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ) :
    ∀ (rem : ℕ) (σ : List ℕ), σ ∈ wordsUpTo N N → N - σ.length ≤ rem →
      ∀ x ∈ treeTilde D_cell N σ, ∃ τ ∈ wordsUpTo N N, σ <:+ τ ∧ x ∈ treeLeaf D_cell N τ := by
  intro rem; induction rem with
  | zero =>
    intro σ hσ hrem x hx
    have hlen : ¬ σ.length < N := by have := ((mem_wordsUpTo_iff N N σ).mp hσ).1; omega
    exact ⟨σ, hσ, List.suffix_refl σ, by simp only [treeLeaf, hlen, ↓reduceIte]; exact hx⟩
  | succ r ih =>
    intro σ hσ hrem x hx
    by_cases hlt : σ.length < N
    · by_cases hxchild : x ∈ ⋃ k ∈ Finset.range N, treeTilde D_cell N (k :: σ)
      · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxchild
        have hkσW : k :: σ ∈ wordsUpTo N N := (mem_wordsUpTo_iff N N (k :: σ)).mpr
          ⟨Nat.succ_le_of_lt hlt, List.forall_mem_cons.mpr
            ⟨Finset.mem_range.mp hk, ((mem_wordsUpTo_iff N N σ).mp hσ).2⟩⟩
        obtain ⟨τ, hτW, hτsuf, hxτ⟩ :=
          ih (k :: σ) hkσW (by simp only [List.length_cons]; omega) x hxk
        exact ⟨τ, hτW, List.IsSuffix.trans ⟨[k], rfl⟩ hτsuf, hxτ⟩
      · refine ⟨σ, hσ, List.suffix_refl σ, ?_⟩
        simp only [treeLeaf, hlt, ↓reduceIte]; exact ⟨hx, hxchild⟩
    · exact ⟨σ, hσ, List.suffix_refl σ, by simp only [treeLeaf, hlt, ↓reduceIte]; exact hx⟩

private lemma treeLeaf_disjoint {X : Type u} (D_cell : List ℕ → ℕ → Set X) (N : ℕ)
    {τ₁ τ₂ : List ℕ} (hτ₁ : τ₁ ∈ wordsUpTo N N) (hτ₂ : τ₂ ∈ wordsUpTo N N) (hne : τ₁ ≠ τ₂) :
    Disjoint (treeLeaf D_cell N τ₁) (treeLeaf D_cell N τ₂) := by
  rw [disjoint_left]; intro x hx₁ hx₂
  have hstep {a b : List ℕ} (hb : b ∈ wordsUpTo N N) {k : ℕ} (hk : k ∈ b)
      (hsuf : (k :: a) <:+ b) (ha : x ∈ treeLeaf D_cell N a) (hbx : x ∈ treeLeaf D_cell N b) :
      False := by
    have hb' := (mem_wordsUpTo_iff N N b).mp hb
    have hlen : a.length < N :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((List.IsSuffix.length_le hsuf).trans hb'.1)
    simp only [treeLeaf, hlen, ↓reduceIte] at ha
    exact ha.2 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (hb'.2 k hk),
      treeTilde_suffix_sub D_cell N hsuf (treeLeaf_sub_tilde D_cell N b hbx)⟩)
  rcases suffix_trichotomy τ₁ τ₂ with rfl | ⟨k, hk, hsuf⟩ | ⟨k, hk, hsuf⟩ |
    ⟨σ, k₁, k₂, hkne, hsuf₁, hsuf₂⟩
  · exact hne rfl
  · exact hstep hτ₂ hk hsuf hx₁ hx₂
  · exact hstep hτ₁ hk hsuf hx₂ hx₁
  · have h₁ := treeTilde_suffix_sub D_cell N hsuf₁ (treeLeaf_sub_tilde D_cell N τ₁ hx₁)
    have h₂ := treeTilde_suffix_sub D_cell N hsuf₂ (treeLeaf_sub_tilde D_cell N τ₂ hx₂)
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · exact h₂.2.2 (mem_iUnion₂.mpr ⟨k₁, Finset.mem_range.mpr hlt, h₁.2.1⟩)
    · exact h₁.2.2 (mem_iUnion₂.mpr ⟨k₂, Finset.mem_range.mpr hgt, h₂.2.1⟩)

private lemma exists_partition_tree {X : Type u} {Y : Type v} [TopologicalSpace X]
    [MetricSpace Y] {ξ : Ordinal} (hξ : 2 ≤ ξ) {f : X → Y}
    (hf : ∀ U : Set Y, IsOpen U → IsSelivanovSigma0 (ξ + 1) (f ⁻¹' U))
    {y : ℕ → Y} (hy : DenseRange y) :
    ∃ cell : List ℕ → Set X,
      cell [] = univ ∧ (∀ σ, IsSelivanovDelta0 (ξ + 1) (cell σ)) ∧
      (∀ k ρ, cell (k :: ρ) ⊆ cell ρ ∩ f ⁻¹' ball (y k) (((ρ.length : ℝ) + 1)⁻¹)) ∧
      (∀ ρ, Pairwise (Disjoint on fun k : ℕ ↦ cell (k :: ρ))) ∧
      (∀ ρ, (⋃ k : ℕ, cell (k :: ρ)) = cell ρ) := by
  classical
  have hξ1_two : (2 : Ordinal) ≤ ξ + 1 := le_trans hξ le_self_add
  have hξ1_one : (1 : Ordinal) ≤ ξ + 1 := le_trans (by norm_num) hξ1_two
  have hsplit (m : ℕ) (S : Set X) :
      ∃ C_star : ℕ → Set X, IsSelivanovDelta0 (ξ + 1) S →
        (∀ k, IsSelivanovDelta0 (ξ + 1) (C_star k)) ∧
        (∀ k, C_star k ⊆ S ∩ f ⁻¹' ball (y k) (((m : ℝ) + 1)⁻¹)) ∧
        Pairwise (Disjoint on C_star) ∧ (⋃ k, C_star k) = S := by
    by_cases hS : IsSelivanovDelta0 (ξ + 1) S
    · have hC (k : ℕ) : IsSelivanovSigma0 (ξ + 1) (S ∩ f ⁻¹' ball (y k) (((m : ℝ) + 1)⁻¹)) :=
        hS.isSelivanovSigma0.inter (hf _ isOpen_ball)
      obtain ⟨C_star, hCs, hsub, hdisj, hunion⟩ :=
        exists_isSelivanovSigma0_reduction_nat hξ1_two hC
      have hcov : (⋃ k : ℕ, S ∩ f ⁻¹' ball (y k) (((m : ℝ) + 1)⁻¹)) = S := by
        refine Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left) fun x hxS ↦ ?_
        obtain ⟨k, hk⟩ := hy.mem_nhds
          (ball_mem_nhds (f x) (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹))
        refine mem_iUnion.mpr ⟨k, hxS, ?_⟩
        rw [mem_preimage, mem_ball, dist_comm]; exact mem_ball.mp hk
      rw [hcov] at hunion
      refine ⟨C_star, fun _ ↦ ⟨fun k ↦ ⟨hCs k, isSelivanovPi0_iff.mpr ?_⟩, hsub, hdisj, hunion⟩⟩
      have hcompl_eq : (C_star k)ᶜ = Sᶜ ∪ ⋃ j ∈ ({k}ᶜ : Set ℕ), C_star j := by
        ext x; simp only [mem_compl_iff, mem_union, mem_iUnion, mem_singleton_iff]
        refine ⟨fun hnot ↦ ?_, fun h hxCk ↦ h.elim (fun hxSc ↦ hxSc (hsub k hxCk).1)
          fun ⟨j, hjk, hxj⟩ ↦ disjoint_left.mp (hdisj hjk) hxj hxCk⟩
        by_cases hxS : x ∈ S
        · obtain ⟨j, hxj⟩ := mem_iUnion.mp (hunion.symm ▸ hxS)
          exact Or.inr ⟨j, fun hjk ↦ hnot (hjk ▸ hxj), hxj⟩
        · exact Or.inl hxS
      rw [hcompl_eq]
      exact (isSelivanovPi0_iff.mp hS.isSelivanovPi0).union
        (IsSelivanovSigma0.biUnion (Set.to_countable _) hξ1_one fun j _ ↦ hCs j)
    · exact ⟨fun _ ↦ ∅, fun h ↦ absurd h hS⟩
  choose children hchildren using hsplit
  let cell : List ℕ → Set X := fun σ ↦ List.rec univ (fun k ρ prev ↦ children ρ.length prev k) σ
  have hcell_delta : ∀ σ : List ℕ, IsSelivanovDelta0 (ξ + 1) (cell σ) := by
    intro σ; induction σ with
    | nil => exact IsSelivanovDelta0.univ hξ1_one
    | cons k ρ ih => exact (hchildren ρ.length (cell ρ) ih).1 k
  exact ⟨cell, rfl, hcell_delta,
    fun k ρ ↦ (hchildren ρ.length (cell ρ) (hcell_delta ρ)).2.1 k,
    fun ρ ↦ (hchildren ρ.length (cell ρ) (hcell_delta ρ)).2.2.1,
    fun ρ ↦ (hchildren ρ.length (cell ρ) (hcell_delta ρ)).2.2.2⟩

private lemma treeLeaf_isSelivanovDelta0 {X : Type u} [TopologicalSpace X]
    {D_cell : List ℕ → ℕ → Set X} {N : ℕ} {α : Ordinal} (hα : 1 ≤ α)
    (hD : ∀ {ρ}, ρ ∈ wordsUpTo N N → IsSelivanovDelta0 α (D_cell ρ N))
    {σ : List ℕ} (hσ : σ ∈ wordsUpTo N N) :
    IsSelivanovDelta0 α (treeLeaf D_cell N σ) := by
  have htilde : ∀ τ : List ℕ, τ ∈ wordsUpTo N N → IsSelivanovDelta0 α (treeTilde D_cell N τ) := by
    intro τ; induction τ with
    | nil => intro _; exact IsSelivanovDelta0.univ hα
    | cons k ρ ih =>
      intro hm
      obtain ⟨hlen, hall⟩ := (mem_wordsUpTo_iff N N (k :: ρ)).mp hm
      have hkN : k < N := hall k List.mem_cons_self
      have hρN : ∀ j ∈ ρ, j < N := fun j hj ↦ hall j (List.mem_cons_of_mem k hj)
      refine (ih ((mem_wordsUpTo_iff N N ρ).mpr ⟨le_of_lt hlen, hρN⟩)).inter
        ((hD hm).sdiff (isSelivanovDelta0_biUnion_finset _ hα fun j hj ↦ ?_))
      exact hD ((mem_wordsUpTo_iff N N (j :: ρ)).mpr
        ⟨hlen, List.forall_mem_cons.mpr ⟨lt_trans (Finset.mem_range.mp hj) hkN, hρN⟩⟩)
  dsimp only [treeLeaf]; split_ifs with hlt
  · refine (htilde σ hσ).sdiff (isSelivanovDelta0_biUnion_finset (Finset.range N) hα fun k hk ↦ ?_)
    exact htilde (k :: σ) ((mem_wordsUpTo_iff N N (k :: σ)).mpr
      ⟨Nat.succ_le_of_lt hlt, List.forall_mem_cons.mpr
        ⟨Finset.mem_range.mp hk, ((mem_wordsUpTo_iff N N σ).mp hσ).2⟩⟩)
  · exact htilde σ hσ

/-- **Transfinite Lebesgue–Hausdorff–Banach Theorem (reverse direction)**: for any pseudometrizable
space `X`, any separable path-connected metrizable space `Y`, any ordinal `ξ ≥ 2`, and any map
`f : X → Y` such that `f ⁻¹' U` belongs to `IsSelivanovSigma0 (ξ + 1)` for every open `U ⊆ Y`, `f`
belongs to `IsBaireClass ξ`. -/
public theorem isBaireClass_of_forall_isOpen_isSelivanovSigma0_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] [PathConnectedSpace Y]
    {ξ : Ordinal} (hξ : 2 ≤ ξ) {f : X → Y}
    (hf : ∀ U : Set Y, IsOpen U → IsSelivanovSigma0 (ξ + 1) (f ⁻¹' U)) :
    IsBaireClass ξ f := by
  classical
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨y, hy⟩ := exists_dense_seq Y
  obtain ⟨cell, hcell_nil, hcell_delta, hcell_sub, hcell_disj, hcell_union⟩ :=
    exists_partition_tree hξ hf hy
  have hcell_suffix_sub : ∀ {σ τ : List ℕ}, σ <:+ τ → cell τ ⊆ cell σ := by
    rintro σ τ ⟨w, rfl⟩; induction w with
    | nil => exact Subset.rfl
    | cons k w ih => exact ((hcell_sub k (w ++ σ)).trans inter_subset_left).trans ih
  have happrox_cell (ρ : List ℕ) : ∃ (η_c : ℕ → Ordinal) (D_c : ℕ → Set X),
      (∀ N, 1 ≤ η_c N ∧ η_c N < ξ) ∧ (∀ N, IsSelivanovDelta0 (η_c N + 1) (D_c N)) ∧
      (∀ x, ∀ᶠ N in atTop, (x ∈ D_c N ↔ x ∈ cell ρ)) ∧ (cell ρ = ∅ → ∀ N, D_c N = ∅) := by
    by_cases hemp : cell ρ = ∅
    · exact ⟨fun _ ↦ 1, fun _ ↦ ∅, fun _ ↦ ⟨le_rfl, two_le_iff_one_lt.mp hξ⟩,
        fun _ ↦ IsSelivanovDelta0.empty (by norm_num),
        fun _ ↦ Eventually.of_forall fun _ ↦ by simp [hemp], fun _ _ ↦ rfl⟩
    · obtain ⟨η_c, D_c, hη_c, hD_c, hev⟩ :=
        exists_delta0_approx_of_isSelivanovDelta0_succ hξ (hcell_delta ρ)
      exact ⟨η_c, D_c, hη_c, hD_c, hev, fun h ↦ absurd h hemp⟩
  choose η_cell D_cell hη_cell hD_cell hD_cell_ev hD_cell_empty using happrox_cell
  let sample : List ℕ → Y := fun ρ ↦ if hne : (cell ρ).Nonempty then f hne.some else y 0
  let W : ℕ → Finset (List ℕ) := fun N ↦ wordsUpTo N N
  have hnil_W (N : ℕ) : [] ∈ W N := (mem_wordsUpTo_iff N N []).mpr ⟨Nat.zero_le N, by simp⟩
  let γ : ℕ → Ordinal := fun N ↦ (W N).sup' ⟨[], hnil_W N⟩ fun ρ ↦ η_cell ρ N
  have hγ_bounds (N : ℕ) : 1 ≤ γ N ∧ γ N < ξ :=
    ⟨le_trans (hη_cell [] N).1 (Finset.le_sup' (f := fun ρ ↦ η_cell ρ N) (hnil_W N)),
      (Finset.sup'_lt_iff ⟨[], hnil_W N⟩).mpr fun ρ _ ↦ (hη_cell ρ N).2⟩
  have hleaf_delta (N : ℕ) {σ : List ℕ} (hσ : σ ∈ W N) :
      IsSelivanovDelta0 (γ N + 1) (treeLeaf D_cell N σ) :=
    treeLeaf_isSelivanovDelta0 (le_trans (hγ_bounds N).1 le_self_add)
      (fun {ρ} hρ ↦ (hD_cell ρ N).mono
        (add_le_add_left (Finset.le_sup' (f := fun τ ↦ η_cell τ N) hρ) 1)) hσ
  have hf_step (N : ℕ) :
      ∃ gN : X → Y, IsBaireClass (γ N) gN ∧
        ∀ τ ∈ W N, ∀ x ∈ treeLeaf D_cell N τ, gN x = sample τ := by
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨[], hnil_W N⟩)
    let e : Fin (K + 1) ≃ {τ // τ ∈ W N} := (Finset.equivFinOfCardEq hK).symm
    let P_fin : Fin (K + 1) → Set X := fun i ↦ treeLeaf D_cell N (e i).val
    let z_fin : Fin (K + 1) → Y := fun i ↦ sample (e i).val
    have hP_disj : Pairwise (Disjoint on P_fin) := fun i₁ i₂ hne ↦
      treeLeaf_disjoint D_cell N (e i₁).property (e i₂).property fun heq ↦ hne (e.injective
          (Subtype.ext heq))
    have hP_cov : ⋃ i, P_fin i = univ := eq_univ_of_forall fun x ↦ by
      obtain ⟨τ, hτW, -, hxτ⟩ :=
        treeLeaf_cov_sub D_cell N N [] (hnil_W N) (Nat.sub_le N _) x (mem_univ x)
      exact mem_iUnion.mpr ⟨e.symm ⟨τ, hτW⟩, by simpa [P_fin] using hxτ⟩
    have hex_fin (x : X) : ∃ i : Fin (K + 1), x ∈ P_fin i :=
      mem_iUnion.mp (hP_cov ▸ mem_univ x)
    let gN : X → Y := fun x ↦ z_fin (Classical.choose (hex_fin x))
    have hgN_val (i : Fin (K + 1)) (x : X) (hx : x ∈ P_fin i) : gN x = z_fin i :=
      congrArg z_fin (by_contra fun hne ↦
        disjoint_left.mp (hP_disj hne) (Classical.choose_spec (hex_fin x)) hx)
    refine ⟨gN, isBaireClass_of_finite_isSelivanovDelta0_partition (hγ_bounds N).1
      (fun i ↦ hleaf_delta N (e i).property) hP_disj hP_cov hgN_val, fun τ hτW x hxτ ↦ ?_⟩
    simpa [z_fin] using hgN_val (e.symm ⟨τ, hτW⟩) x (by simpa [P_fin] using hxτ)
  choose g hg_baire hg_val using hf_step
  refine .limit (le_trans (by norm_num) hξ) γ g (fun N ↦ (hγ_bounds N).2) hg_baire fun x ↦ ?_
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
  have hMε : 2 * (((M : ℝ) + 1)⁻¹) < ε := by
    have h1 : ((M : ℝ) + 1)⁻¹ < ε / 2 := by simpa [one_div] using hM
    linarith
  have htrue_path (d : ℕ) :
      ∃ σ : List ℕ, σ.length = d ∧ x ∈ cell σ ∧
        ∀ᶠ N in atTop, σ ∈ W N ∧ x ∈ treeTilde D_cell N σ := by
    induction d with
    | zero =>
      exact ⟨[], rfl, hcell_nil ▸ mem_univ x, Eventually.of_forall fun N ↦ ⟨hnil_W N, mem_univ x⟩⟩
    | succ d ih =>
      obtain ⟨σ, hσlen, hxσ, hevσ⟩ := ih
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcell_union σ ▸ hxσ)
      have hev_lt : ∀ᶠ N in atTop, ∀ j ∈ Finset.range k, x ∉ D_cell (j :: σ) N := by
        rw [eventually_all_finset]; intro j hj
        have hxnot : x ∉ cell (j :: σ) := fun hxj ↦
          disjoint_left.mp (hcell_disj σ (Finset.mem_range.mp hj).ne) hxj hxk
        filter_upwards [hD_cell_ev (j :: σ) x] with N hN hm using hxnot (hN.mp hm)
      refine ⟨k :: σ, by simp [hσlen], hxk, ?_⟩
      filter_upwards [hevσ, hD_cell_ev (k :: σ) x, hev_lt,
        eventually_ge_atTop (max (d + 1) (k + 1))] with N ⟨hσW, hxtilde⟩ hDk hlt hNge
      have hkN : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_right _ _).trans hNge)
      have hdN : (k :: σ).length ≤ N := by
        simp only [List.length_cons, hσlen]; exact (le_max_left _ _).trans hNge
      refine ⟨(mem_wordsUpTo_iff N N (k :: σ)).mpr
        ⟨hdN, List.forall_mem_cons.mpr ⟨hkN, ((mem_wordsUpTo_iff N N σ).mp hσW).2⟩⟩,
        hxtilde, hDk.mpr hxk, fun hxU ↦ ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxU; exact hlt j hj hxj
  obtain ⟨σM, hσM_len, hxσM, hevM⟩ := htrue_path (M + 1)
  cases σM with
  | nil => simp at hσM_len
  | cons kM ρM =>
    have hρM_len : ρM.length = M := by simpa using hσM_len
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hevM
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨τ, hτW, hsuf, hxleaf⟩ :=
      treeLeaf_cov_sub D_cell N N (kM :: ρM) (hN₀ N hN).1 (Nat.sub_le N _) x (hN₀ N hN).2
    cases τ with
    | nil => have hle := List.IsSuffix.length_le hsuf; simp at hle
    | cons kτ ρτ =>
      have hxDτ : x ∈ D_cell (kτ :: ρτ) N := (treeLeaf_sub_tilde D_cell N (kτ :: ρτ) hxleaf).2.1
      have hcell_ne : (cell (kτ :: ρτ)).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        exact (hD_cell_empty (kτ :: ρτ) hemp N ▸ hxDτ : x ∈ (∅ : Set X))
      have hdist_z : dist (f hcell_ne.some) (y kM) < ((M : ℝ) + 1)⁻¹ := by
        have hm := (hcell_sub kM ρM (hcell_suffix_sub hsuf hcell_ne.some_mem)).2
        rwa [hρM_len, mem_preimage, mem_ball] at hm
      have hdist_x : dist (f x) (y kM) < ((M : ℝ) + 1)⁻¹ := by
        have hm := (hcell_sub kM ρM hxσM).2; rwa [hρM_len, mem_preimage, mem_ball] at hm
      have hsample_eq : sample (kτ :: ρτ) = f hcell_ne.some := by
        simp only [sample, hcell_ne, ↓reduceDIte]
      rw [hg_val N (kτ :: ρτ) hτW x hxleaf, hsample_eq]
      linarith [dist_triangle_right (f hcell_ne.some) (f x) (y kM)]

/-- **Transfinite Lebesgue–Hausdorff–Banach Theorem for Separable Path-Connected Metrizable
Targets** (Kuratowski; Kaczynski 1967): for any pseudometrizable space `X`, any separable
path-connected metrizable space `Y`, any ordinal `ξ ≥ 2`, and any map `f : X → Y`, `f` belongs to
`IsBaireClass ξ` if and only if `f ⁻¹' U` belongs to `IsSelivanovSigma0 (ξ + 1)` for every open
subset `U ⊆ Y`. -/
public theorem isBaireClass_iff_forall_isOpen_isSelivanovSigma0_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] [PathConnectedSpace Y]
    {ξ : Ordinal} (hξ : 2 ≤ ξ) {f : X → Y} :
    IsBaireClass ξ f ↔ ∀ U : Set Y, IsOpen U → IsSelivanovSigma0 (ξ + 1) (f ⁻¹' U) :=
  ⟨fun hf _ hU ↦ hf.isSelivanovSigma0_preimage hU,
    isBaireClass_of_forall_isOpen_isSelivanovSigma0_preimage hξ⟩

/-- **Closed-Sandwich Criterion for `IsBaireClass ξ` (`2 ≤ ξ`)**: if `X` is pseudometrizable, `Y`
is separable, path-connected, and metrizable, `ξ ≥ 2`, and for every open `U ⊆ Y` there exists an
`IsSelivanovSigma0 (ξ + 1)` set `T ⊆ X` with `f ⁻¹' U ⊆ T ⊆ f ⁻¹' closure U`, then
`IsBaireClass ξ f`. -/
public theorem isBaireClass_of_forall_isOpen_exists_isSelivanovSigma0_subset_preimage_closure
    {X : Type u} {Y : Type v} [TopologicalSpace X] [PseudoMetrizableSpace X]
    [TopologicalSpace Y] [SeparableSpace Y] [MetrizableSpace Y] [PathConnectedSpace Y]
    {ξ : Ordinal} (hξ : 2 ≤ ξ) {f : X → Y}
    (hf : ∀ U : Set Y, IsOpen U →
      ∃ T : Set X, IsSelivanovSigma0 (ξ + 1) T ∧ f ⁻¹' U ⊆ T ∧ T ⊆ f ⁻¹' closure U) :
    IsBaireClass ξ f := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have _ : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  obtain ⟨B, hBc, -, hBbasis⟩ := TopologicalSpace.exists_countable_basis Y
  have hξ1 : (1 : Ordinal) ≤ ξ + 1 := le_trans (by norm_num) (le_trans hξ le_self_add)
  refine isBaireClass_of_forall_isOpen_isSelivanovSigma0_preimage hξ fun W hW ↦ ?_
  let I : Set (Set Y) := {U ∈ B | closure U ⊆ W}
  have _ : Countable I := (hBc.mono (sep_subset B _)).to_subtype
  choose T hT hUsub hTsub using fun U : I ↦ hf U.val (hBbasis.isOpen U.property.1)
  have hW_eq : f ⁻¹' W = ⋃ U : I, T U := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun U ↦
      (hTsub U).trans (preimage_mono U.property.2))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (f x) hx
    obtain ⟨U, hUB, hfxU, hUball⟩ :=
      hBbasis.exists_subset_of_mem_open (mem_ball_self (half_pos hε)) isOpen_ball
    have hcl : closure U ⊆ W :=
      (closure_mono hUball).trans (closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball (half_lt_self hε)).trans hball))
    exact mem_iUnion.mpr ⟨⟨U, hUB, hcl⟩, hUsub ⟨U, hUB, hcl⟩ hfxU⟩
  rw [hW_eq]; exact IsSelivanovSigma0.iUnion hξ1 hT

end BorelMeasurability

/-! ### Concrete class-$2$ and disconnected-target sharpness witnesses -/

section Witnesses

universe u w

/-- Dirichlet's rational indicator `Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 : ℝ → ℝ` belongs to
Baire class `2` (`IsBaireClass 2`). -/
public theorem isBaireClass_two_indicator_rat_range :
    IsBaireClass (2 : Ordinal.{w}) (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) := by
  classical
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  have hsingle (k : ℕ) : _root_.IsBaireClassOne (Set.indicator {(e k : ℝ)} (1 : ℝ → ℝ)) := by
    have hcomp : Set.indicator {(e k : ℝ)} (1 : ℝ → ℝ) =
        (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) ∘ fun x : ℝ ↦ x - (e k : ℝ) := by
      ext x; by_cases hx : x = (e k : ℝ) <;> simp [hx, sub_eq_zero]
    exact hcomp ▸ isBaireClassOne_indicator_singleton_zero.comp_continuous
      (continuous_id.sub continuous_const)
  let g : ℕ → ℝ → ℝ := fun n x ↦
    ∑ k ∈ Finset.range n, Set.indicator {(e k : ℝ)} (1 : ℝ → ℝ) x
  have hgb1 (n : ℕ) : IsBaireClass (1 : Ordinal.{w}) (g n) := by
    rw [isBaireClass_one_iff]; dsimp only [g]
    induction Finset.range n using Finset.induction_on with
    | empty => simp
    | insert k s hk ih => simp_rw [Finset.sum_insert hk]; exact (hsingle k).add ih
  refine .limit (by norm_num) (fun _ ↦ 1) g (fun _ ↦ by norm_num) hgb1 fun x ↦ ?_
  by_cases hxq : x ∈ Set.range ((↑) : ℚ → ℝ)
  · obtain ⟨q, rfl⟩ := hxq
    rw [indicator_of_mem (mem_range_self q)]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (e.symm q + 1)] with n hn
    dsimp only [g]; rw [eq_comm, Finset.sum_eq_single (e.symm q)]
    · simp
    · intro k _ hkk₀
      exact indicator_of_notMem
        (fun h ↦ hkk₀ (e.injective (by simpa using Rat.cast_injective h.symm))) _
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hn) hnot
  · have hzero (n : ℕ) : g n x = 0 := Finset.sum_eq_zero fun k _ ↦
      indicator_of_notMem (by rintro rfl; exact hxq (mem_range_self (e k))) _
    simp [hzero, indicator_of_notMem hxq]

/-- Dirichlet's rational indicator `Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 : ℝ → ℝ` does not
belong to Baire class `1` (`¬ IsBaireClass 1`). -/
public theorem not_isBaireClass_one_indicator_rat_range :
    ¬ IsBaireClass (1 : Ordinal.{w}) (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) :=
  fun h ↦ not_isBaireClassOne_indicator_rat_range (isBaireClass_one_iff.mp h)

/-- On any preconnected topological space `X`, every `Bool`-valued map belonging to any transfinite
Baire class `IsBaireClass ξ` is constant. -/
public theorem eq_const_of_isBaireClass_of_preconnectedSpace_bool {X : Type u} [TopologicalSpace X]
    [PreconnectedSpace X] {ξ : Ordinal.{w}} {f : X → Bool} (hf : IsBaireClass ξ f) :
    ∃ b : Bool, f = fun _ : X ↦ b := by
  have hconst : ∀ x y : X, f x = f y := by
    induction hf with
    | zero hfc => intro x y; exact hfc.isConst_of_preconnectedSpace x y
    | limit _ _ g _ _ hlim ih =>
      exact fun x y ↦ tendsto_nhds_unique (hlim x) ((funext fun n ↦ ih n x y) ▸ hlim y)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨false, funext fun x ↦ hX.elim x⟩
  · exact ⟨f x₀, funext fun x ↦ hconst x x₀⟩

/-- For every ordinal `ξ ≥ 1` and every subset `U ⊆ Bool`, the preimage of `U` under the singleton
Boolean indicator `({(0 : ℝ)} : Set ℝ).boolIndicator : ℝ → Bool` belongs to
`IsSelivanovSigma0 (ξ + 1)`. -/
public theorem isSelivanovSigma0_preimage_boolIndicator_singleton_zero {ξ : Ordinal} (hξ : 1 ≤ ξ)
    (U : Set Bool) :
    IsSelivanovSigma0 (ξ + 1) (({(0 : ℝ)} : Set ℝ).boolIndicator ⁻¹' U) := by
  have h2 : (2 : Ordinal) ≤ ξ + 1 :=
    (show (2 : Ordinal) = 1 + 1 by norm_num) ▸ add_le_add_left hξ 1
  have h0_delta : IsSelivanovDelta0 (ξ + 1) ({(0 : ℝ)} : Set ℝ) :=
    (isSelivanovDelta0_two_singleton (0 : ℝ)).mono h2
  rcases Set.preimage_boolIndicator ({(0 : ℝ)} : Set ℝ) U with hU | hU | hU | hU <;> rw [hU]
  · exact IsSelivanovSigma0.univ (le_trans (by norm_num) h2)
  · exact h0_delta.isSelivanovSigma0
  · exact h0_delta.isSelivanovPi0
  · exact IsSelivanovSigma0.empty (le_trans (by norm_num) h2)

/-- **Sharpness of `[PathConnectedSpace Y]` for Transfinite Lebesgue–Hausdorff–Banach**: although
`({(0 : ℝ)} : Set ℝ).boolIndicator : ℝ → Bool` is $\boldsymbol{\Sigma}^0_{\xi + 1}$-measurable for
every `ξ ≥ 1`, it belongs to `IsBaireClass ξ` for no ordinal `ξ`. -/
public theorem not_isBaireClass_boolIndicator_singleton_zero (ξ : Ordinal.{w}) :
    ¬ IsBaireClass ξ (({(0 : ℝ)} : Set ℝ).boolIndicator) := by
  intro hf; obtain ⟨b, hb⟩ := eq_const_of_isBaireClass_of_preconnectedSpace_bool hf
  have h0 := (({(0 : ℝ)} : Set ℝ).mem_iff_boolIndicator 0).mp rfl
  have h1 := (({(0 : ℝ)} : Set ℝ).notMem_iff_boolIndicator 1).mp one_ne_zero
  have heq : (({(0 : ℝ)} : Set ℝ).boolIndicator) 0 = (({(0 : ℝ)} : Set ℝ).boolIndicator) 1 := by
    rw [hb]
  rw [h0, h1] at heq; exact Bool.noConfusion heq

end Witnesses

end Descriptive
