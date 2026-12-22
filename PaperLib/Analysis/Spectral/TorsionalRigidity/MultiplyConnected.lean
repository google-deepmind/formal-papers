/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import PaperLib.Analysis.Spectral.TorsionalRigidity.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.GraphFlattening.Basic
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Calculus.GraphFlattening.Extension
import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
import TauCeti.Analysis.Calculus.GraphFlattening.Volume
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Torsional Rigidity of Multiply Connected Domains

Variational theory of Saint-Venant torsional rigidity on bounded multiply connected domains
`Ω = G \ ⋃ i, closure (holes i) ⊆ ℝ^d` (`d : ℕ`), directly on canonical `TauCeti.W1p0 volume G 2`
carriers following Pólya–Weinstein (1950) and Buonocore (1989).

## Main declarations

* **Multiply connected domains**: `holeUnion`, `multiplyConnectedSet`, `multiplyConnectedOpen`,
  `IsMultiplyConnectedDomain`, `volume_frontier_eq_zero_of_isLipschitzDomain`,
  `volume_closure_eq_of_isLipschitzDomain`, `IsMultiplyConnectedDomain.volume_holeUnion_eq_sum`,
  `IsMultiplyConnectedDomain.volume_multiplyConnectedSet_add_holeUnion`.
* **Admissible Sobolev subspace**: `IsConstOnHoles`, `constOnHolesSubmodule`,
  `isClosed_constOnHolesSubmodule`, Stampacchia lattice/truncation closure (`posPart`,
  `posPartAbove`, `negPart`, `abs`, `sup`, `inf`, `min_const`), `gradient_ae_eq_zero_on_hole`.
* **Multiply-connected torsional rigidity**: `mcTorsionRayleigh`, `mcTorsionalRigidity`,
  `IsMcTorsionStressFunction`, `existsUnique_isMcTorsionStressFunction`, `mcTorsionStressFunction`,
  `mcTorsionStressFunction_ae_nonneg`, `dirichletEnergy_mcTorsionStressFunction`,
  `mcTorsionalRigidity_eq_torsionPairing`, `mcTorsionalRigidity_eq_dirichletEnergy`,
  `mcTorsionalRigidity_eq_sSup_rayleigh`, `four_mul_mcTorsionalRigidity_empty_holes`,
  `four_mul_mcTorsionalRigidity_le_torsionalRigidity`.
* **Weighted rigidity**: `weightedEnergy`, `weightedMcTorsionRayleigh`,
  `weightedMcTorsionalRigidity`, `weightedMcTorsionalRigidity_one_eq_mcTorsionalRigidity`,
  `weightedMcTorsionalRigidity_anti_matrix`.
* **Concentric annulus & witnesses**: `annulusTorsionProfile`, `annulusTorsionStressFunction`,
  `isMcTorsionStressFunction_annulusTorsionStressFunction`,
  `mcTorsionalRigidity_concentricAnnulus`, `mcTorsionalRigidity_concentricAnnulus_volume`,
  `mcTorsionalRigidity_planarAnnulus`, `isMultiplyConnectedDomain_concentricAnnulus`,
  `mcTorsionalRigidity_planarAnnulus_one_two`.

## References

* Vincenzo Amato, Luca Barbato, *On the stability of the annulus for the torsion of multiply
  connected domains*, arXiv:2506.07592 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

private theorem eventuallyEq_of_measure_eq {α β : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := by
  rw [hμ]; exact h

private theorem eventually_of_measure_eq {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ : Measure α} (hμ : μ₁ = μ₂) {p : α → Prop} (h : ∀ᵐ x ∂μ₂, p x) : ∀ᵐ x ∂μ₁, p x := by
  rw [hμ]; exact h

/-! ### Multiply Connected Domains and Measure of Holes -/

section MultiplyConnectedDomain

variable {d m : ℕ}

/-- The closed union `⋃ i, closure (holes i)` of the closed holes of a multiply connected domain. -/
def holeUnion (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ i, closure (holes i : Set (EuclideanSpace ℝ (Fin d)))

/-- The open multiply connected set `G \ ⋃ i, closure (holes i)`. -/
def multiplyConnectedSet (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  (G : Set (EuclideanSpace ℝ (Fin d))) \ holeUnion holes

theorem holeUnion_def (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    holeUnion holes = ⋃ i, closure (holes i : Set (EuclideanSpace ℝ (Fin d))) := by rfl
theorem multiplyConnectedSet_def (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    multiplyConnectedSet G holes = (G : Set (EuclideanSpace ℝ (Fin d))) \ holeUnion holes := by rfl
@[simp, grind =] theorem mem_holeUnion {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ holeUnion holes ↔ ∃ i : Fin m, x ∈ closure (holes i : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [holeUnion_def]
@[simp, grind =] theorem mem_multiplyConnectedSet {G : Opens (EuclideanSpace ℝ (Fin d))}
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ multiplyConnectedSet G holes ↔
      x ∈ (G : Set (EuclideanSpace ℝ (Fin d))) ∧ x ∉ holeUnion holes := by rfl
@[simp] theorem holeUnion_finZero (holes : Fin 0 → Opens (EuclideanSpace ℝ (Fin d))) :
    holeUnion holes = ∅ := by ext x; simp
@[simp] theorem multiplyConnectedSet_finZero (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin 0 → Opens (EuclideanSpace ℝ (Fin d))) :
    multiplyConnectedSet G holes = (G : Set (EuclideanSpace ℝ (Fin d))) := by
  simp [multiplyConnectedSet_def]

/-- The union of finitely many closed holes is closed. -/
theorem isClosed_holeUnion (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (holeUnion holes) := isClosed_iUnion_of_finite fun _ ↦ isClosed_closure
/-- The union of finitely many closed holes is Borel measurable. -/
theorem measurableSet_holeUnion (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet (holeUnion holes) := (isClosed_holeUnion holes).measurableSet
/-- Removing finitely many closed holes from an open set `G` yields an open set. -/
theorem isOpen_multiplyConnectedSet (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsOpen (multiplyConnectedSet G holes) := G.isOpen.sdiff (isClosed_holeUnion holes)

/-- The multiply connected open domain `G \ ⋃ i, closure (holes i)` bundled as an `Opens`. -/
def multiplyConnectedOpen (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨multiplyConnectedSet G holes, isOpen_multiplyConnectedSet G holes⟩

theorem multiplyConnectedOpen_def (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    multiplyConnectedOpen G holes =
      ⟨multiplyConnectedSet G holes, isOpen_multiplyConnectedSet G holes⟩ := by rfl
@[simp, grind =] theorem coe_multiplyConnectedOpen (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    (multiplyConnectedOpen G holes : Set (EuclideanSpace ℝ (Fin d))) =
      multiplyConnectedSet G holes := by rfl
theorem multiplyConnectedSet_subset (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    multiplyConnectedSet G holes ⊆ (G : Set (EuclideanSpace ℝ (Fin d))) := sdiff_subset
theorem isBounded_multiplyConnectedSet {G : Opens (EuclideanSpace ℝ (Fin d))}
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    Bornology.IsBounded (multiplyConnectedSet G holes) :=
  hG.subset (multiplyConnectedSet_subset G holes)

/-- Predicate stating that `(G, holes)` forms a **bounded Lipschitz multiply connected domain**
in `ℝ^d`: both `G` and every `holes i` are bounded Lipschitz domains, each `closure (holes i)` is
contained in `G`, and distinct closed holes are pairwise disjoint. -/
def IsMultiplyConnectedDomain (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : Prop :=
  Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))) ∧
    (G : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) ∧
    (∀ i, Bornology.IsBounded (holes i : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (∀ i, (holes i : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) ∧
    (∀ i, closure (holes i : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (G : Set (EuclideanSpace ℝ (Fin d)))) ∧
    Pairwise fun i j ↦ Disjoint (closure (holes i : Set (EuclideanSpace ℝ (Fin d))))
      (closure (holes j : Set (EuclideanSpace ℝ (Fin d))))

@[simp, grind =]
theorem isMultiplyConnectedDomain_iff (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsMultiplyConnectedDomain G holes ↔
      Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))) ∧
        (G : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) ∧
        (∀ i, Bornology.IsBounded (holes i : Set (EuclideanSpace ℝ (Fin d)))) ∧
        (∀ i, (holes i : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
          (EuclideanSpace ℝ (Fin (d - 1)))) ∧
        (∀ i, closure (holes i : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (G : Set (EuclideanSpace ℝ (Fin d)))) ∧
        Pairwise fun i j ↦ Disjoint (closure (holes i : Set (EuclideanSpace ℝ (Fin d))))
          (closure (holes j : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

namespace IsMultiplyConnectedDomain

variable {G : Opens (EuclideanSpace ℝ (Fin d))} {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}

theorem isBounded_outer (h : IsMultiplyConnectedDomain G holes) :
    Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))) := h.1
theorem isLipschitzDomain_outer (h : IsMultiplyConnectedDomain G holes) :
    (G : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) :=
  h.2.1
theorem isBounded_hole (h : IsMultiplyConnectedDomain G holes) (i : Fin m) :
    Bornology.IsBounded (holes i : Set (EuclideanSpace ℝ (Fin d))) := h.2.2.1 i
theorem isLipschitzDomain_hole (h : IsMultiplyConnectedDomain G holes) (i : Fin m) :
    (holes i : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))) := h.2.2.2.1 i
theorem closure_hole_subset (h : IsMultiplyConnectedDomain G holes) (i : Fin m) :
    closure (holes i : Set (EuclideanSpace ℝ (Fin d))) ⊆ (G : Set (EuclideanSpace ℝ (Fin d))) :=
  h.2.2.2.2.1 i
theorem pairwise_disjoint_closure (h : IsMultiplyConnectedDomain G holes) :
    Pairwise fun i j ↦ Disjoint (closure (holes i : Set (EuclideanSpace ℝ (Fin d))))
      (closure (holes j : Set (EuclideanSpace ℝ (Fin d)))) := h.2.2.2.2.2
theorem hole_subset (h : IsMultiplyConnectedDomain G holes) (i : Fin m) : holes i ≤ G :=
  subset_closure.trans (h.closure_hole_subset i)
theorem holeUnion_subset (h : IsMultiplyConnectedDomain G holes) :
    holeUnion holes ⊆ (G : Set (EuclideanSpace ℝ (Fin d))) := iUnion_subset h.closure_hole_subset

end IsMultiplyConnectedDomain

/-- **Null boundary of a bounded Lipschitz domain**: the topological frontier of any bounded
Lipschitz domain in `ℝ^d` has Lebesgue measure zero. -/
theorem volume_frontier_eq_zero_of_isLipschitzDomain {U : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded U)
    (hU : U.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1)))) : volume (frontier U) = 0 := by
  obtain ⟨_, k, e, γ, h, r, hchart, hcover⟩ := hU.exists_finite_cover_of_isBounded hb
  have hsub : frontier U ⊆ ⋃ i : Fin k, frontier U ∩ e i ⁻¹' normalCylinder (h i) (r i) :=
    fun x hx ↦ let ⟨i, hi⟩ := mem_iUnion.1 (hcover hx); mem_iUnion.2 ⟨i, hx, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have himg : e i '' (frontier U ∩ e i ⁻¹' normalCylinder (h i) (r i)) ⊆
      {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | z.fst = γ i z.snd} := by
    rw [image_inter_preimage, (hchart i).image_frontier_inter_normalCylinder]
    exact inter_subset_left
  have hgraph : volume {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | z.fst = γ i z.snd} =
      0 := by
    let Φ := graphFlattening (γ i) (hchart i).lipschitzWith.continuous
    have hmp := measurePreserving_graphFlattening (γ i) (hchart i).lipschitzWith.continuous
    have hpre : Φ ⁻¹' {z | z.fst = 0} = {z | z.fst = γ i z.snd} := by
      rw [← graphFlattening_image_eq (γ i) (hchart i).lipschitzWith.continuous, Φ.preimage_image]
    rw [← hpre, hmp.measure_preimage
      (isClosed_eq (WithLp.continuous_fst 2 ℝ _) continuous_const).measurableSet.nullMeasurableSet]
    exact Measure.addHaar_setOf_fst_eq (E := EuclideanSpace ℝ (Fin (d - 1))) volume 0
  rw [← (e i).injective.preimage_image (frontier U ∩ e i ⁻¹' normalCylinder (h i) (r i))]
  exact measure_mono_null (preimage_mono himg)
    ((e i).measurePreserving.quasiMeasurePreserving.preimage_null hgraph)

/-- The closure of a bounded Lipschitz domain has the same Lebesgue measure as the domain itself. -/
theorem volume_closure_eq_of_isLipschitzDomain {U : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded U) (hU : U.IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1)))) :
    volume (closure U) = volume U := by
  rw [closure_eq_self_union_frontier]
  exact le_antisymm ((measure_union_le U (frontier U)).trans (by
      rw [volume_frontier_eq_zero_of_isLipschitzDomain hb hU, add_zero]))
    (measure_mono subset_union_left)

/-- For pairwise disjoint closed holes, `|holeUnion| = ∑ i, |closure (holes i)|`. -/
theorem volume_holeUnion_eq_sum_closure {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise fun i j ↦ Disjoint (closure (holes i : Set (EuclideanSpace ℝ (Fin d))))
      (closure (holes j : Set (EuclideanSpace ℝ (Fin d))))) :
    volume (holeUnion holes) =
      ∑ i : Fin m, volume (closure (holes i : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [holeUnion_def, measure_iUnion hdisj (fun _ ↦ isClosed_closure.measurableSet), tsum_fintype]

/-- For a bounded Lipschitz multiply connected domain, `|holeUnion| = ∑ i, |holes i|`. -/
theorem IsMultiplyConnectedDomain.volume_holeUnion_eq_sum
    {G : Opens (EuclideanSpace ℝ (Fin d))} {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (h : IsMultiplyConnectedDomain G holes) :
    volume (holeUnion holes) = ∑ i : Fin m, volume (holes i : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [volume_holeUnion_eq_sum_closure h.pairwise_disjoint_closure]
  exact Finset.sum_congr rfl fun i _ ↦
    volume_closure_eq_of_isLipschitzDomain (h.isBounded_hole i) (h.isLipschitzDomain_hole i)

/-- The Lebesgue measure of the holes does not exceed that of the outer domain `G`. -/
theorem IsMultiplyConnectedDomain.volume_holeUnion_le
    {G : Opens (EuclideanSpace ℝ (Fin d))} {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (h : IsMultiplyConnectedDomain G holes) :
    volume (holeUnion holes) ≤ volume (G : Set (EuclideanSpace ℝ (Fin d))) :=
  measure_mono h.holeUnion_subset

/-- Additive decomposition `|G \ ⋃ closure(holes i)| + |⋃ closure(holes i)| = |G|`. -/
theorem IsMultiplyConnectedDomain.volume_multiplyConnectedSet_add_holeUnion
    {G : Opens (EuclideanSpace ℝ (Fin d))} {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (h : IsMultiplyConnectedDomain G holes) :
    volume (multiplyConnectedSet G holes) + volume (holeUnion holes) =
      volume (G : Set (EuclideanSpace ℝ (Fin d))) := by
  have hadd := measure_inter_add_sdiff (μ := volume) (G : Set (EuclideanSpace ℝ (Fin d)))
    (measurableSet_holeUnion holes)
  rw [inter_eq_right.2 h.holeUnion_subset, add_comm] at hadd; exact hadd

/-- Real-valued volume formula `|G \ ⋃ closure(holes i)| = |G| - |⋃ closure(holes i)|`. -/
theorem IsMultiplyConnectedDomain.volume_real_multiplyConnectedSet
    {G : Opens (EuclideanSpace ℝ (Fin d))} {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}
    (h : IsMultiplyConnectedDomain G holes) :
    volume.real (multiplyConnectedSet G holes) =
      volume.real (G : Set (EuclideanSpace ℝ (Fin d))) - volume.real (holeUnion holes) := by
  have hG_fin : volume (G : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ :=
    h.isBounded_outer.measure_lt_top.ne
  have hsum := congrArg ENNReal.toReal h.volume_multiplyConnectedSet_add_holeUnion
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hG_fin (measure_mono (multiplyConnectedSet_subset G
    holes))) (ne_top_of_le_ne_top hG_fin h.volume_holeUnion_le)] at hsum
  simp only [Measure.real_def]; linarith

end MultiplyConnectedDomain

/-! ### Admissible Sobolev Subspace of Functions Constant on Each Hole -/

section ConstOnHoles

variable {d m : ℕ} {G : Opens (EuclideanSpace ℝ (Fin d))}
  {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}

/-- Predicate asserting that `u ∈ W^{1,2}_0(G)` is almost everywhere constant on each hole. -/
def IsConstOnHoles (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) : Prop :=
  ∀ i : Fin m, ∃ c : ℝ,
    ∀ᵐ x ∂volume.restrict (holes i : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume G 2) x = c

@[simp, grind =]
theorem isConstOnHoles_iff (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) :
    IsConstOnHoles G holes u ↔
      ∀ i : Fin m, ∃ c : ℝ,
        ∀ᵐ x ∂volume.restrict (holes i : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value (u : W1p volume G 2) x = c := by rfl

theorem isConstOnHoles_of_finZero (holes : Fin 0 → Opens (EuclideanSpace ℝ (Fin d)))
    (u : W1p0 volume G 2) : IsConstOnHoles G holes u := fun i ↦ Fin.elim0 i

private def lpConstOnHolesSubmodule (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))))) where
  carrier := {f | ∀ i : Fin m, ∃ c : ℝ,
    ∀ᵐ x ∂volume.restrict ((holes i : Set (EuclideanSpace ℝ (Fin d))) ∩
      (G : Set (EuclideanSpace ℝ (Fin d)))), f x = c}
  zero_mem' _ := ⟨0, ae_restrict_of_ae_restrict_of_subset inter_subset_right
    (Lp.coeFn_zero ℝ 2 _)⟩
  add_mem' {f g} hf hg i := by
    obtain ⟨c₁, hc₁⟩ := hf i; obtain ⟨c₂, hc₂⟩ := hg i
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (Lp.coeFn_add f g),
      hc₁, hc₂] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  smul_mem' r {f} hf i := by
    obtain ⟨c, hc⟩ := hf i
    refine ⟨r * c, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (Lp.coeFn_smul r f),
      hc] with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private theorem isClosed_lpConstOnHolesSubmodule (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (lpConstOnHolesSubmodule G holes :
      Set (Lp ℝ 2 (volume.restrict (G : Set (EuclideanSpace ℝ (Fin d)))))) := by
  refine IsSeqClosed.isClosed fun seq f hseq hlim ↦ ?_
  obtain ⟨ns, _, hae_G⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  intro i
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    (holes i : Set (EuclideanSpace ℝ (Fin d))) ∩ (G : Set (EuclideanSpace ℝ (Fin d)))
  by_cases hvol : volume S = 0
  · refine ⟨0, ?_⟩; rw [Filter.Eventually, ae_eq_bot.2 (by simp [hvol])]; trivial
  · have : (ae (volume.restrict S)).NeBot := ae_neBot.2 (by simp [hvol])
    choose c hc using fun k : ℕ ↦ hseq (ns k) i
    have hcomb : ∀ᵐ x ∂volume.restrict S,
        (∀ k, seq (ns k) x = c k) ∧ Tendsto (fun k ↦ seq (ns k) x) atTop (𝓝 (f x)) :=
      (ae_all_iff.2 hc).and (ae_restrict_of_ae_restrict_of_subset inter_subset_right hae_G)
    obtain ⟨x₀, hx₀_eq, hx₀_lim⟩ := hcomb.exists
    have hc_lim : Tendsto c atTop (𝓝 (f x₀)) := by simpa only [hx₀_eq] using hx₀_lim
    refine ⟨f x₀, ?_⟩
    filter_upwards [hcomb] with x ⟨hx_eq, hx_lim⟩
    exact tendsto_nhds_unique (by simpa only [hx_eq] using hx_lim) hc_lim

private abbrev ConstOnHolesOn (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) : Prop :=
  ∀ i : Fin m, ∃ c : ℝ,
    ∀ᵐ x ∂volume.restrict ((holes i : Set (EuclideanSpace ℝ (Fin d))) ∩
      (G : Set (EuclideanSpace ℝ (Fin d)))), W1p.value (u : W1p volume G 2) x = c

private theorem zero_mem_constOnHoles (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : ConstOnHolesOn G holes 0 := by
  have h0 := (lpConstOnHolesSubmodule G holes).zero_mem
  rwa [← map_zero (W1p0.valueL (mu := volume) (Omega := G) (p := 2)), W1p0.valueL_apply] at h0

private theorem add_mem_constOnHoles {u v : W1p0 volume G 2} (hu : ConstOnHolesOn G holes u)
    (hv : ConstOnHolesOn G holes v) : ConstOnHolesOn G holes (u + v) := by
  have hadd := (lpConstOnHolesSubmodule G holes).add_mem
    (by rwa [W1p0.valueL_apply] : W1p0.valueL u ∈ lpConstOnHolesSubmodule G holes)
    (by rwa [W1p0.valueL_apply] : W1p0.valueL v ∈ lpConstOnHolesSubmodule G holes)
  rwa [← map_add, W1p0.valueL_apply] at hadd

private theorem smul_mem_constOnHoles (r : ℝ) {u : W1p0 volume G 2}
    (hu : ConstOnHolesOn G holes u) : ConstOnHolesOn G holes (r • u) := by
  have hsmul := (lpConstOnHolesSubmodule G holes).smul_mem r
    (by rwa [W1p0.valueL_apply] : W1p0.valueL u ∈ lpConstOnHolesSubmodule G holes)
  rwa [← map_smul, W1p0.valueL_apply] at hsmul

/-- The admissible Sobolev subspace of `W^{1,2}_0(G)` consisting of functions constant almost
everywhere on each `holes i ∩ G`. When `∀ i, holes i ≤ G`, membership is equivalent to
`IsConstOnHoles G holes`. -/
def constOnHolesSubmodule (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (W1p0 volume G 2) where
  carrier := {u : W1p0 volume G 2 | ∀ i : Fin m, ∃ c : ℝ,
    ∀ᵐ x ∂volume.restrict ((holes i : Set (EuclideanSpace ℝ (Fin d))) ∩
      (G : Set (EuclideanSpace ℝ (Fin d)))), W1p.value (u : W1p volume G 2) x = c}
  zero_mem' := zero_mem_constOnHoles G holes
  add_mem' := add_mem_constOnHoles
  smul_mem' := smul_mem_constOnHoles

theorem mem_constOnHolesSubmodule_iff (u : W1p0 volume G 2) :
    u ∈ constOnHolesSubmodule G holes ↔ ∀ i : Fin m, ∃ c : ℝ,
      ∀ᵐ x ∂volume.restrict ((holes i : Set (EuclideanSpace ℝ (Fin d))) ∩
        (G : Set (EuclideanSpace ℝ (Fin d)))), W1p.value (u : W1p volume G 2) x = c := by rfl
theorem mem_constOnHolesSubmodule_iff_isConstOnHoles (hsub : ∀ i, holes i ≤ G)
    (u : W1p0 volume G 2) : u ∈ constOnHolesSubmodule G holes ↔ IsConstOnHoles G holes u := by
  simp only [mem_constOnHolesSubmodule_iff, isConstOnHoles_iff]
  exact forall_congr' fun i ↦ by rw [inter_eq_left.2 (hsub i)]
@[simp] theorem constOnHolesSubmodule_finZero (holes : Fin 0 → Opens (EuclideanSpace ℝ (Fin d))) :
    constOnHolesSubmodule G holes = ⊤ := eq_top_iff.2 fun _ _ i ↦ Fin.elim0 i

/-- **Closedness of `constOnHolesSubmodule`**: the subspace of `W^{1,2}_0(G)` functions constant
almost everywhere on each hole is closed in the `W^{1,2}_0(G)` topology. -/
theorem isClosed_constOnHolesSubmodule (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (constOnHolesSubmodule G holes : Set (W1p0 volume G 2)) := by
  have heq : (constOnHolesSubmodule G holes : Set (W1p0 volume G 2)) =
      (W1p0.valueL (mu := volume) (Omega := G) (p := 2)) ⁻¹'
        (lpConstOnHolesSubmodule G holes : Set _) := by
    ext u; simp only [SetLike.mem_coe, mem_preimage, mem_constOnHolesSubmodule_iff,
      W1p0.valueL_apply]; rfl
  rw [heq]
  exact (isClosed_lpConstOnHolesSubmodule G holes).preimage
    (W1p0.valueL (mu := volume) (Omega := G) (p := 2)).continuous

/-- `constOnHolesSubmodule G holes` is complete (a Hilbert subspace of `W^{1,2}_0(G)`). -/
theorem completeSpace_constOnHolesSubmodule (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (constOnHolesSubmodule G holes) :=
  (isClosed_constOnHolesSubmodule G holes).completeSpace_coe

private theorem mem_constOnHolesSubmodule_of_ae_comp {u w : W1p0 volume G 2} (f : ℝ → ℝ)
    (hu : u ∈ constOnHolesSubmodule G holes)
    (hw : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (w : W1p volume G 2) x = f (W1p.value (u : W1p volume G 2) x)) :
    w ∈ constOnHolesSubmodule G holes := by
  intro i; obtain ⟨c, hc⟩ := hu i; refine ⟨f c, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hw, hc] with x hx hxc
  rw [hx, hxc]

private theorem mem_constOnHolesSubmodule_of_ae_comp₂ {u v w : W1p0 volume G 2}
    (f : ℝ → ℝ → ℝ) (hu : u ∈ constOnHolesSubmodule G holes)
    (hv : v ∈ constOnHolesSubmodule G holes)
    (hw : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (w : W1p volume G 2) x =
        f (W1p.value (u : W1p volume G 2) x) (W1p.value (v : W1p volume G 2) x)) :
    w ∈ constOnHolesSubmodule G holes := by
  intro i; obtain ⟨c₁, hc₁⟩ := hu i; obtain ⟨c₂, hc₂⟩ := hv i; refine ⟨f c₁ c₂, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hw, hc₁, hc₂]
    with x hx h1 h2; rw [hx, h1, h2]

/-- Positive part `u⁺` preserves `constOnHolesSubmodule G holes`. -/
theorem posPart_mem_constOnHolesSubmodule {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.posPart (by norm_num) (u : W1p volume G 2),
      W1p.posPart_mem_w1p0Submodule (by norm_num) u.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp (fun t ↦ max t 0) hu
    (W1p.value_posPart (by norm_num) (u : W1p volume G 2) ▸ Lp.coeFn_posPart _)
/-- Shifted positive truncation `(u - k)⁺` (`0 ≤ k`) preserves `constOnHolesSubmodule G holes`. -/
theorem posPartAbove_mem_constOnHolesSubmodule {k : ℝ} (hk : 0 ≤ k) {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.posPartAbove (by norm_num) hk (u : W1p volume G 2),
      W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hk u.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp (fun t ↦ max (t - k) 0) hu
    (W1p.value_posPartAbove_ae (by norm_num) hk (u : W1p volume G 2))
/-- Negative part `u⁻` preserves `constOnHolesSubmodule G holes`. -/
theorem negPart_mem_constOnHolesSubmodule {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.negPart (by norm_num) (u : W1p volume G 2),
      W1p.negPart_mem_w1p0Submodule (by norm_num) u.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp (fun t ↦ max (-t) 0) hu
    (W1p.value_negPart_ae (by norm_num) (u : W1p volume G 2))
/-- Pointwise modulus `|u|` preserves `constOnHolesSubmodule G holes`. -/
theorem abs_mem_constOnHolesSubmodule {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.abs (by norm_num) (u : W1p volume G 2),
      W1p.abs_mem_w1p0Submodule (by norm_num) u.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp abs hu (W1p.value_abs_ae (by norm_num) (u : W1p volume G 2))
/-- Pointwise supremum `u ⊔ v` preserves `constOnHolesSubmodule G holes`. -/
theorem sup_mem_constOnHolesSubmodule {u v : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) (hv : v ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.sup (by norm_num) (u : W1p volume G 2) (v : W1p volume G 2),
      W1p.sup_mem_w1p0Submodule (by norm_num) u.property v.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp₂ max hu hv
    (W1p.value_sup_ae (by norm_num) (u : W1p volume G 2) (v : W1p volume G 2))
/-- Pointwise infimum `u ⊓ v` preserves `constOnHolesSubmodule G holes`. -/
theorem inf_mem_constOnHolesSubmodule {u v : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) (hv : v ∈ constOnHolesSubmodule G holes) :
    (⟨W1p.inf (by norm_num) (u : W1p volume G 2) (v : W1p volume G 2),
      W1p.inf_mem_w1p0Submodule (by norm_num) u.property v.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  mem_constOnHolesSubmodule_of_ae_comp₂ min hu hv
    (W1p.value_inf_ae (by norm_num) (u : W1p volume G 2) (v : W1p volume G 2))
/-- Upper truncation `min u k = u - (u - k)⁺` (`0 ≤ k`) preserves `constOnHolesSubmodule`. -/
theorem min_const_mem_constOnHolesSubmodule {k : ℝ} (hk : 0 ≤ k) {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    u - (⟨W1p.posPartAbove (by norm_num) hk (u : W1p volume G 2),
      W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hk u.property⟩ : W1p0 volume G 2) ∈
      constOnHolesSubmodule G holes :=
  (constOnHolesSubmodule G holes).sub_mem hu (posPartAbove_mem_constOnHolesSubmodule hk hu)

private theorem real_sub_max_sub_zero (t k : ℝ) : t - max (t - k) 0 = min t k := by
  rcases le_or_gt t k with hle | hlt
  · rw [max_eq_right (sub_nonpos.2 hle), sub_zero, min_eq_left hle]
  · rw [max_eq_left (sub_nonneg.2 hlt.le), sub_sub_cancel, min_eq_right hlt.le]

/-- Almost-everywhere value of the upper truncation `u - (u - k)⁺` is `min (u x) k`. -/
theorem value_sub_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p0 volume G 2) :
    ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value ((u - (⟨W1p.posPartAbove (by norm_num) hk (u : W1p volume G 2),
        W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hk u.property⟩ : W1p0 volume G 2) :
        W1p0 volume G 2) : W1p volume G 2) x = min (W1p.value (u : W1p volume G 2) x) k := by
  let w : W1p0 volume G 2 := ⟨W1p.posPartAbove (by norm_num) hk (u : W1p volume G 2),
    W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hk u.property⟩
  have hsub : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value ((u - w : W1p0 volume G 2) : W1p volume G 2) x =
        W1p.value (u : W1p volume G 2) x - W1p.value (w : W1p volume G 2) x := by
    rw [← W1p0.valueL_apply, map_sub, W1p0.valueL_apply, W1p0.valueL_apply]
    exact (Lp.coeFn_sub _ _).mono fun _ hx ↦ hx
  filter_upwards [hsub, W1p.value_posPartAbove_ae (by norm_num) hk (u : W1p volume G 2)]
    with x hx hpos
  exact hx.trans ((congrArg (W1p.value (u : W1p volume G 2) x - ·) hpos).trans
    (real_sub_max_sub_zero _ k))

/-- **Vanishing of the weak gradient on each hole**: any `u ∈ constOnHolesSubmodule G holes` has
`∇u = 0` almost everywhere on `holes i` (provided `holes i ≤ G`). -/
theorem gradient_ae_eq_zero_on_hole {i : Fin m} (hsub : holes i ≤ G) {u : W1p0 volume G 2}
    (hu : u ∈ constOnHolesSubmodule G holes) :
    ∀ᵐ x ∂volume.restrict (holes i : Set (EuclideanSpace ℝ (Fin d))),
      W1p.gradient (u : W1p volume G 2) x = 0 := by
  obtain ⟨c, hc⟩ := hu i
  rw [inter_eq_left.2 hsub] at hc
  filter_upwards [hc, ae_restrict_of_ae_restrict_of_subset hsub
    (W1p.gradient_ae_eq_zero_on_level_set (by norm_num) (u : W1p volume G 2) c)] with x hx hgx
  exact hgx hx

end ConstOnHoles

/-! ### Multiply Connected Torsional Rigidity and Weak Stress Function -/

section McTorsionalRigidity

variable {d m : ℕ} {G : Opens (EuclideanSpace ℝ (Fin d))}
  {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}

/-- The Rayleigh quotient `(∫_G u)² / ∫_G ‖∇u‖²` for multiply-connected torsion. -/
def mcTorsionRayleigh (G : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) : ℝ :=
  (torsionPairing u) ^ 2 / dirichletEnergy u

theorem mcTorsionRayleigh_def (G : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) :
    mcTorsionRayleigh G u = (torsionPairing u) ^ 2 / dirichletEnergy u := by rfl
@[simp] theorem mcTorsionRayleigh_zero (G : Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionRayleigh G (0 : W1p0 volume G 2) = 0 := by simp [mcTorsionRayleigh_def]
theorem mcTorsionRayleigh_nonneg (G : Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) :
    0 ≤ mcTorsionRayleigh G u := div_nonneg (sq_nonneg _) (dirichletEnergy_nonneg u)
theorem mcTorsionRayleigh_smul {c : ℝ} (hc : c ≠ 0) (u : W1p0 volume G 2) :
    mcTorsionRayleigh G (c • u) = mcTorsionRayleigh G u := by
  rw [mcTorsionRayleigh_def, mcTorsionRayleigh_def, torsionPairing_smul, dirichletEnergy_smul,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The **multiply-connected torsional rigidity** in the Pólya–Weinstein / Buonocore normalization:
`sup { 2 ∫_G u - ∫_G ‖∇u‖² | u ∈ constOnHolesSubmodule G holes }`. -/
def mcTorsionalRigidity (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun u : W1p0 volume G 2 ↦ torsionFunctional u) ''
    (constOnHolesSubmodule G holes : Set (W1p0 volume G 2)))

theorem mcTorsionalRigidity_def (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionalRigidity G holes = sSup ((fun u : W1p0 volume G 2 ↦ torsionFunctional u) ''
      (constOnHolesSubmodule G holes : Set (W1p0 volume G 2))) := by rfl

/-- Bridge to simply connected `TauCeti.PDE.torsionalRigidity` when `m = 0` (no holes). -/
theorem four_mul_mcTorsionalRigidity_empty_holes (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin 0 → Opens (EuclideanSpace ℝ (Fin d))) :
    4 * mcTorsionalRigidity G holes = torsionalRigidity G := by
  rw [mcTorsionalRigidity_def, torsionalRigidity_def, constOnHolesSubmodule_finZero,
    Submodule.top_coe, image_univ]

/-- Multiply-connected torsional rigidity is always nonnegative. -/
theorem mcTorsionalRigidity_nonneg (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : 0 ≤ mcTorsionalRigidity G holes := by
  rw [mcTorsionalRigidity_def]
  by_cases hbdd : BddAbove ((fun u : W1p0 volume G 2 ↦ torsionFunctional u) ''
      (constOnHolesSubmodule G holes : Set (W1p0 volume G 2)))
  · exact le_csSup_of_le hbdd ⟨0, (constOnHolesSubmodule G holes).zero_mem, torsionFunctional_zero⟩
      le_rfl
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- `u ∈ W^{1,2}_0(G)` is a **weak multiply-connected torsion stress function** for `(G, holes)`
if `u ∈ constOnHolesSubmodule G holes` and `∫_G ⟪∇u, ∇v⟫ = ∫_G v` for every
`v ∈ constOnHolesSubmodule G holes`. -/
def IsMcTorsionStressFunction (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) : Prop :=
  u ∈ constOnHolesSubmodule G holes ∧
    ∀ v ∈ constOnHolesSubmodule G holes, dirichletBilin u v = torsionPairing v

@[simp, grind =] theorem isMcTorsionStressFunction_iff (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) (u : W1p0 volume G 2) :
    IsMcTorsionStressFunction G holes u ↔ u ∈ constOnHolesSubmodule G holes ∧
      ∀ v ∈ constOnHolesSubmodule G holes, dirichletBilin u v = torsionPairing v := by rfl

private theorem existsUnique_submodule_of_isCoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B)
    (ℓ : StrongDual ℝ H) (V : Submodule ℝ H) (hV : IsClosed (V : Set H)) :
    ∃! u : H, u ∈ V ∧ ∀ v ∈ V, B u v = ℓ v := by
  have : CompleteSpace V := hV.completeSpace_coe
  let BV : V →L[ℝ] V →L[ℝ] ℝ := B.bilinearComp V.subtypeL V.subtypeL
  have hBV : IsCoercive BV := by
    obtain ⟨C, hC, hle⟩ := hB; exact ⟨C, hC, fun v ↦ by simpa [BV] using hle (v : H)⟩
  obtain ⟨u, hu, huniq⟩ := hBV.existsUnique_forall_eq (ℓ.comp V.subtypeL)
  refine ⟨(u : H), ⟨u.property, fun v hv ↦ ?_⟩, fun w ⟨hwV, hw⟩ ↦ ?_⟩
  · simpa [BV] using hu ⟨v, hv⟩
  · exact congrArg Subtype.val (huniq ⟨w, hwV⟩ fun v ↦ by simpa [BV] using hw v.val v.property)

section LaxMilgram

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Existence and uniqueness of the weak multiply-connected torsion stress function** on any
bounded open set `G ⊆ ℝ^d` (`d ≥ 1`). -/
theorem existsUnique_isMcTorsionStressFunction [NeZero d]
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    ∃! u : W1p0 volume G 2, IsMcTorsionStressFunction G holes u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have : IsFiniteMeasure (volume.restrict (G : Set (EuclideanSpace ℝ (Fin (k + 1))))) :=
    isFiniteMeasure_restrict.2 hG.measure_lt_top.ne
  obtain ⟨hcoeff, hcoer⟩ := exists_isCoercive_laplacian_of_isBounded hG
  let ℓ := dirichletForcing
    (Lp.const 2 (volume.restrict (G : Set (EuclideanSpace ℝ (Fin (k + 1))))) (1 : ℝ))
  have hB_eq : ∀ u v : W1p0 volume G 2, energyFormH1L0 hcoeff u v = dirichletBilin u v :=
    fun _ _ ↦ by rw [energyFormH1L0_apply, dirichletBilin_eq_energyFormH1]
  have hℓ_eq : ∀ v : W1p0 volume G 2, ℓ v = torsionPairing v := fun v ↦ by
    rw [dirichletForcing_apply_eq_setIntegral, torsionPairing_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (G : Set (EuclideanSpace ℝ (Fin (k + 1))))) (1 : ℝ)] with x hx
    change ((Lp.const 2 (volume.restrict (G : Set _)) (1 : ℝ) : _ → ℝ) x) * _ = _
    rw [hx, Function.const_apply, one_mul]
  simpa only [isMcTorsionStressFunction_iff, hB_eq, hℓ_eq] using
    existsUnique_submodule_of_isCoercive hcoer ℓ (constOnHolesSubmodule G holes)
      (isClosed_constOnHolesSubmodule G holes)

end LaxMilgram

section StressExistence

variable [NeZero d]

/-- The canonical weak multiply-connected torsion stress function in
`constOnHolesSubmodule G holes`. -/
def mcTorsionStressFunction (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) : W1p0 volume G 2 :=
  (existsUnique_isMcTorsionStressFunction hG holes).choose

theorem isMcTorsionStressFunction_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    IsMcTorsionStressFunction G holes (mcTorsionStressFunction hG holes) :=
  (existsUnique_isMcTorsionStressFunction hG holes).choose_spec.1
theorem mcTorsionStressFunction_mem (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionStressFunction hG holes ∈ constOnHolesSubmodule G holes :=
  (isMcTorsionStressFunction_mcTorsionStressFunction hG holes).1
theorem eq_mcTorsionStressFunction_of_isMcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {u : W1p0 volume G 2}
    (hu : IsMcTorsionStressFunction G holes u) : u = mcTorsionStressFunction hG holes :=
  (existsUnique_isMcTorsionStressFunction hG holes).choose_spec.2 u hu
theorem isMcTorsionStressFunction_iff_eq_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {u : W1p0 volume G 2} :
    IsMcTorsionStressFunction G holes u ↔ u = mcTorsionStressFunction hG holes :=
  ⟨eq_mcTorsionStressFunction_of_isMcTorsionStressFunction hG,
    fun h ↦ h ▸ isMcTorsionStressFunction_mcTorsionStressFunction hG holes⟩

/-- **Almost-everywhere nonnegativity**: `u ≥ 0` almost everywhere on `G`. -/
theorem mcTorsionStressFunction_ae_nonneg
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (mcTorsionStressFunction hG holes : W1p volume G 2) x := by
  let u := mcTorsionStressFunction hG holes
  let w : W1p0 volume G 2 := ⟨W1p.negPart (by norm_num) (u : W1p volume G 2),
    W1p.negPart_mem_w1p0Submodule (by norm_num) u.property⟩
  have hval_w := W1p.value_negPart_ae (by norm_num) (u : W1p volume G 2)
  have hpair_nonneg : 0 ≤ torsionPairing w := by
    rw [torsionPairing_def]
    exact integral_nonneg_of_ae (hval_w.mono fun _ hx ↦ hx.symm ▸ le_max_right _ _)
  have hbilin : dirichletBilin (-u) w = dirichletEnergy w := by
    rw [dirichletBilin_eq_energyFormH1, dirichletEnergy_eq_energyFormH1]
    exact energyFormH1_posPart_right (-u : W1p volume G 2)
  have htest := (isMcTorsionStressFunction_mcTorsionStressFunction hG holes).2 w
    (negPart_mem_constOnHolesSubmodule (mcTorsionStressFunction_mem hG holes))
  have hw0 : w = 0 := (dirichletEnergy_eq_zero_iff hG).1 (le_antisymm
    (by rw [← hbilin, dirichletBilin_neg_left, htest]; linarith) (dirichletEnergy_nonneg w))
  have hw_ae0 : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (w : W1p volume G 2) x = 0 := by
    rw [hw0, ← W1p0.valueL_apply, map_zero]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [hval_w, hw_ae0] with x hx1 hx2
  have hmax : -W1p.value (u : W1p volume G 2) x ≤ 0 := (le_max_left _ _).trans (hx2 ▸ hx1).symm.le
  linarith

/-- **Energy identity**: `∫_G ‖∇u‖² = ∫_G u` for `u = mcTorsionStressFunction hG holes`. -/
theorem dirichletEnergy_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    dirichletEnergy (mcTorsionStressFunction hG holes) =
      torsionPairing (mcTorsionStressFunction hG holes) := by
  rw [← dirichletBilin_self]
  exact (isMcTorsionStressFunction_mcTorsionStressFunction hG holes).2 _
    (mcTorsionStressFunction_mem hG holes)

/-- **Completion of the square** on `constOnHolesSubmodule G holes`. -/
theorem torsionFunctional_eq_sub_dirichletEnergy_mc
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {ψ : W1p0 volume G 2}
    (hψ : ψ ∈ constOnHolesSubmodule G holes) :
    torsionFunctional ψ = torsionPairing (mcTorsionStressFunction hG holes) -
        dirichletEnergy (ψ - mcTorsionStressFunction hG holes) := by
  rw [dirichletEnergy_sub, dirichletBilin_comm,
    (isMcTorsionStressFunction_mcTorsionStressFunction hG holes).2 ψ hψ,
    dirichletEnergy_mcTorsionStressFunction hG holes, torsionFunctional_def]; ring

@[simp] theorem torsionFunctional_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    torsionFunctional (mcTorsionStressFunction hG holes) =
      torsionPairing (mcTorsionStressFunction hG holes) := by
  rw [torsionFunctional_eq_sub_dirichletEnergy_mc hG (mcTorsionStressFunction_mem hG holes),
    sub_self, dirichletEnergy_zero, sub_zero]

theorem torsionFunctional_le_torsionPairing_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {ψ : W1p0 volume G 2}
    (hψ : ψ ∈ constOnHolesSubmodule G holes) :
    torsionFunctional ψ ≤ torsionPairing (mcTorsionStressFunction hG holes) := by
  rw [torsionFunctional_eq_sub_dirichletEnergy_mc hG hψ]
  linarith [dirichletEnergy_nonneg (ψ - mcTorsionStressFunction hG holes)]

theorem bddAbove_torsionFunctional_constOnHoles
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    BddAbove ((fun u : W1p0 volume G 2 ↦ torsionFunctional u) ''
      (constOnHolesSubmodule G holes : Set (W1p0 volume G 2))) := by
  refine ⟨torsionPairing (mcTorsionStressFunction hG holes), ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩; exact torsionFunctional_le_torsionPairing_mcTorsionStressFunction hG hψ

/-- **Stress integral formula**: `mcTorsionalRigidity G holes = torsionPairing u = ∫_G u`. -/
theorem mcTorsionalRigidity_eq_torsionPairing
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionalRigidity G holes = torsionPairing (mcTorsionStressFunction hG holes) := by
  rw [mcTorsionalRigidity_def]
  refine le_antisymm
    (csSup_le ⟨0, 0, (constOnHolesSubmodule G holes).zero_mem, torsionFunctional_zero⟩ ?_)
    (le_csSup (bddAbove_torsionFunctional_constOnHoles hG holes)
      ⟨mcTorsionStressFunction hG holes, mcTorsionStressFunction_mem hG holes,
        torsionFunctional_mcTorsionStressFunction hG holes⟩)
  rintro _ ⟨ψ, hψ, rfl⟩; exact torsionFunctional_le_torsionPairing_mcTorsionStressFunction hG hψ

/-- **Dirichlet energy formula**: `mcTorsionalRigidity G holes = dirichletEnergy u = ∫_G ‖∇u‖²`. -/
theorem mcTorsionalRigidity_eq_dirichletEnergy
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionalRigidity G holes = dirichletEnergy (mcTorsionStressFunction hG holes) := by
  rw [dirichletEnergy_mcTorsionStressFunction, mcTorsionalRigidity_eq_torsionPairing]

/-- **Quadratic variational lower bound** on `constOnHolesSubmodule G holes`. -/
theorem torsionFunctional_le_mcTorsionalRigidity
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {ψ : W1p0 volume G 2}
    (hψ : ψ ∈ constOnHolesSubmodule G holes) :
    torsionFunctional ψ ≤ mcTorsionalRigidity G holes := by
  rw [mcTorsionalRigidity_eq_torsionPairing hG holes]
  exact torsionFunctional_le_torsionPairing_mcTorsionStressFunction hG hψ

/-- **Rayleigh quotient bound** on `constOnHolesSubmodule G holes`. -/
theorem mcTorsionRayleigh_le_mcTorsionalRigidity
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))} {ψ : W1p0 volume G 2}
    (hψ : ψ ∈ constOnHolesSubmodule G holes) :
    mcTorsionRayleigh G ψ ≤ mcTorsionalRigidity G holes := by
  by_cases hψ0 : ψ = 0
  · subst hψ0; rw [mcTorsionRayleigh_zero]; exact mcTorsionalRigidity_nonneg G holes
  have hpos : 0 < dirichletEnergy ψ := (dirichletEnergy_pos_iff hG).2 hψ0
  let c : ℝ := torsionPairing ψ / dirichletEnergy ψ
  have htest := torsionFunctional_le_mcTorsionalRigidity hG
    ((constOnHolesSubmodule G holes).smul_mem c hψ)
  have heval : torsionFunctional (c • ψ) = mcTorsionRayleigh G ψ := by
    rw [torsionFunctional_def, torsionPairing_smul, dirichletEnergy_smul, mcTorsionRayleigh_def]
    dsimp only [c]; field_simp [hpos.ne']; ring
  rwa [heval] at htest

private theorem mcTorsionRayleigh_mcTorsionStressFunction
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionRayleigh G (mcTorsionStressFunction hG holes) =
      torsionPairing (mcTorsionStressFunction hG holes) := by
  by_cases hu : mcTorsionStressFunction hG holes = 0
  · rw [hu, mcTorsionRayleigh_zero, torsionPairing_zero]
  · have hpos : 0 < dirichletEnergy (mcTorsionStressFunction hG holes) :=
      (dirichletEnergy_pos_iff hG).2 hu
    rw [mcTorsionRayleigh_def]
    rw [dirichletEnergy_mcTorsionStressFunction hG holes] at hpos ⊢
    rw [sq, mul_div_cancel_right₀ _ hpos.ne']

/-- **Rayleigh quotient characterization** of `mcTorsionalRigidity G holes`. -/
theorem mcTorsionalRigidity_eq_sSup_rayleigh
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionalRigidity G holes =
      sSup (mcTorsionRayleigh G '' (constOnHolesSubmodule G holes : Set (W1p0 volume G 2))) := by
  have hbdd : BddAbove (mcTorsionRayleigh G ''
      (constOnHolesSubmodule G holes : Set (W1p0 volume G 2))) := by
    refine ⟨mcTorsionalRigidity G holes, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩; exact mcTorsionRayleigh_le_mcTorsionalRigidity hG hψ
  refine le_antisymm ?_
    (csSup_le ⟨0, 0, (constOnHolesSubmodule G holes).zero_mem, mcTorsionRayleigh_zero G⟩ ?_)
  · rw [mcTorsionalRigidity_eq_torsionPairing hG holes,
      ← mcTorsionRayleigh_mcTorsionStressFunction hG holes]
    exact le_csSup hbdd ⟨mcTorsionStressFunction hG holes, mcTorsionStressFunction_mem hG holes,
      rfl⟩
  · rintro _ ⟨ψ, hψ, rfl⟩; exact mcTorsionRayleigh_le_mcTorsionalRigidity hG hψ

/-- Nonzero Rayleigh quotient characterization of `mcTorsionalRigidity G holes`. -/
theorem mcTorsionalRigidity_eq_sSup_rayleigh_nonzero
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    mcTorsionalRigidity G holes =
      sSup {q : ℝ | ∃ ψ ∈ constOnHolesSubmodule G holes, ψ ≠ 0 ∧ mcTorsionRayleigh G ψ = q} := by
  have hbdd : BddAbove
      {q : ℝ | ∃ ψ ∈ constOnHolesSubmodule G holes, ψ ≠ 0 ∧ mcTorsionRayleigh G ψ = q} := by
    refine ⟨mcTorsionalRigidity G holes, ?_⟩
    rintro _ ⟨ψ, hψ, _, rfl⟩; exact mcTorsionRayleigh_le_mcTorsionalRigidity hG hψ
  refine le_antisymm ?_ (Real.sSup_le (by
      rintro _ ⟨ψ, hψ, _, rfl⟩; exact mcTorsionRayleigh_le_mcTorsionalRigidity hG hψ)
    (mcTorsionalRigidity_nonneg G holes))
  by_cases hu : mcTorsionStressFunction hG holes = 0
  · have hzero : mcTorsionalRigidity G holes = 0 := by
      rw [mcTorsionalRigidity_eq_torsionPairing hG holes, hu, torsionPairing_zero]
    rw [hzero]
    exact Real.sSup_nonneg (by rintro _ ⟨ψ, _, _, rfl⟩; exact mcTorsionRayleigh_nonneg G ψ)
  · have hval : mcTorsionalRigidity G holes =
        mcTorsionRayleigh G (mcTorsionStressFunction hG holes) := by
      rw [mcTorsionalRigidity_eq_torsionPairing hG holes,
        mcTorsionRayleigh_mcTorsionStressFunction hG holes]
    rw [hval]
    exact le_csSup hbdd ⟨_, mcTorsionStressFunction_mem hG holes, hu, rfl⟩

/-- **Comparison with the simply connected outer domain**:
`4 * mcTorsionalRigidity G holes ≤ torsionalRigidity G`. -/
theorem four_mul_mcTorsionalRigidity_le_torsionalRigidity
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    4 * mcTorsionalRigidity G holes ≤ torsionalRigidity G := by
  rw [mcTorsionalRigidity_eq_torsionPairing hG holes,
    ← torsionFunctional_mcTorsionStressFunction hG holes]
  exact four_mul_torsionFunctional_le_torsionalRigidity hG (mcTorsionStressFunction hG holes)

end StressExistence

end McTorsionalRigidity

/-! ### Weighted Divergence-Form Energy and Weighted Multiply-Connected Torsional Rigidity -/

section WeightedTorsion

variable {d m : ℕ} {G : Opens (EuclideanSpace ℝ (Fin d))}
  {holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))}

/-- The **weighted elliptic Dirichlet energy** `∫_G (a(x) ∇u(x)) · ∇u(x) dx`. -/
def weightedEnergy (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : W1p0 volume G 2) : ℝ :=
  ∫ x in (G : Set (EuclideanSpace ℝ (Fin d))),
    (a x).toQuadraticForm' (W1p.gradient (u : W1p volume G 2) x)

theorem weightedEnergy_def (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : W1p0 volume G 2) : weightedEnergy a u = ∫ x in (G : Set (EuclideanSpace ℝ (Fin d))),
      (a x).toQuadraticForm' (W1p.gradient (u : W1p volume G 2) x) := by rfl

@[simp] theorem weightedEnergy_zero (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    weightedEnergy a (0 : W1p0 volume G 2) = 0 := by
  rw [weightedEnergy_def]; refine integral_eq_zero_of_ae ?_
  have hg : W1p.gradient ((0 : W1p0 volume G 2) : W1p volume G 2) = 0 := by
    rw [Submodule.coe_zero, map_zero]
  rw [hg]
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
    (volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))))] with x hx
  rw [hx, Pi.zero_apply, Matrix.toQuadraticForm'_apply, WithLp.ofLp_zero, Matrix.mulVec_zero,
    dotProduct_zero, Pi.zero_apply]

@[simp] theorem weightedEnergy_one (u : W1p0 volume G 2) :
    weightedEnergy (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) u = dirichletEnergy u := by
  rw [weightedEnergy_def, dirichletEnergy_eq_setIntegral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ toQuadraticForm'_one _)

private theorem toQuadraticForm'_smul (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (ξ : Fin d → ℝ) :
    M.toQuadraticForm' (c • ξ) = c ^ 2 * M.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply,
    Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

@[simp] theorem weightedEnergy_smul (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (u : W1p0 volume G 2) : weightedEnergy a (c • u) = c ^ 2 * weightedEnergy a u := by
  rw [weightedEnergy_def, weightedEnergy_def, ← integral_const_mul]
  have hg : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      W1p.gradient ((c • u : W1p0 volume G 2) : W1p volume G 2) x =
        c • W1p.gradient (u : W1p volume G 2) x := by
    rw [SetLike.val_smul]
    exact W1p.gradient_smul_ae c (u : W1p volume G 2)
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  rw [hx, WithLp.ofLp_smul, toQuadraticForm'_smul]

/-- Nonnegativity of `weightedEnergy` for pointwise positive-semidefinite matrices `a(x)`. -/
theorem weightedEnergy_nonneg {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), 0 ≤ (a x).toQuadraticForm' ξ)
    (u : W1p0 volume G 2) : 0 ≤ weightedEnergy a u :=
  integral_nonneg_of_ae (ha.mono fun _ hx ↦ hx _)

/-- Lower ellipticity comparison: `∫_G ν(x) ‖∇u(x)‖² ≤ weightedEnergy a u`. -/
theorem integral_weight_mul_norm_sq_le_weightedEnergy
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} {u : W1p0 volume G 2}
    (hν : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), ν x * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (hint₁ : IntegrableOn (fun x ↦ ν x * ‖W1p.gradient (u : W1p volume G 2) x‖ ^ 2)
      (G : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hint₂ : IntegrableOn (fun x ↦ (a x).toQuadraticForm' (W1p.gradient (u : W1p volume G 2) x))
      (G : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (G : Set (EuclideanSpace ℝ (Fin d))),
        ν x * ‖W1p.gradient (u : W1p volume G 2) x‖ ^ 2 ≤ weightedEnergy a u :=
  integral_mono_ae hint₁ hint₂ (hν.mono fun _ hx ↦ hx _)

/-- Monotonicity of `weightedEnergy` in the matrix coefficient field. -/
theorem weightedEnergy_mono {a₁ a₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : W1p0 volume G 2}
    (hle : ∀ᵐ x ∂volume.restrict (G : Set (EuclideanSpace ℝ (Fin d))),
      ∀ ξ : EuclideanSpace ℝ (Fin d), (a₁ x).toQuadraticForm' ξ ≤ (a₂ x).toQuadraticForm' ξ)
    (hint₁ : IntegrableOn (fun x ↦ (a₁ x).toQuadraticForm' (W1p.gradient (u : W1p volume G 2) x))
      (G : Set (EuclideanSpace ℝ (Fin d))) volume)
    (hint₂ : IntegrableOn (fun x ↦ (a₂ x).toQuadraticForm' (W1p.gradient (u : W1p volume G 2) x))
      (G : Set (EuclideanSpace ℝ (Fin d))) volume) :
    weightedEnergy a₁ u ≤ weightedEnergy a₂ u :=
  integral_mono_ae hint₁ hint₂ (hle.mono fun _ hx ↦ hx _)

/-- The **weighted torsional Rayleigh quotient** `(∫_G u)² / ∫_G (a ∇u) · ∇u`. -/
def weightedMcTorsionRayleigh (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : W1p0 volume G 2) : ℝ :=
  (torsionPairing u) ^ 2 / weightedEnergy a u

theorem weightedMcTorsionRayleigh_def (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : W1p0 volume G 2) :
    weightedMcTorsionRayleigh a u = (torsionPairing u) ^ 2 / weightedEnergy a u := by rfl
@[simp] theorem weightedMcTorsionRayleigh_zero
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    weightedMcTorsionRayleigh a (0 : W1p0 volume G 2) = 0 := by simp [weightedMcTorsionRayleigh_def]
@[simp] theorem weightedMcTorsionRayleigh_one (u : W1p0 volume G 2) :
    weightedMcTorsionRayleigh (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) u =
      mcTorsionRayleigh G u := by
  rw [weightedMcTorsionRayleigh_def, mcTorsionRayleigh_def, weightedEnergy_one]

/-- The **weighted multiply-connected torsional rigidity** for a matrix field `a`. -/
def weightedMcTorsionalRigidity (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {q : ℝ | ∃ φ ∈ constOnHolesSubmodule G holes,
    0 < weightedEnergy a φ ∧ weightedMcTorsionRayleigh a φ = q}

theorem weightedMcTorsionalRigidity_def (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    weightedMcTorsionalRigidity G holes a = sSup {q : ℝ | ∃ φ ∈ constOnHolesSubmodule G holes,
      0 < weightedEnergy a φ ∧ weightedMcTorsionRayleigh a φ = q} := by rfl
theorem weightedMcTorsionalRigidity_nonneg (G : Opens (EuclideanSpace ℝ (Fin d)))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ weightedMcTorsionalRigidity G holes a :=
  Real.sSup_nonneg fun _ ⟨_, _, hpos, hq⟩ ↦ hq ▸ div_nonneg (sq_nonneg _) hpos.le

/-- **Consistency with unweighted torsional rigidity**: `a ≡ 1` recovers `mcTorsionalRigidity`. -/
theorem weightedMcTorsionalRigidity_one_eq_mcTorsionalRigidity [NeZero d]
    (hG : Bornology.IsBounded (G : Set (EuclideanSpace ℝ (Fin d))))
    (holes : Fin m → Opens (EuclideanSpace ℝ (Fin d))) :
    weightedMcTorsionalRigidity G holes (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      mcTorsionalRigidity G holes := by
  rw [weightedMcTorsionalRigidity_def, mcTorsionalRigidity_eq_sSup_rayleigh_nonzero hG holes]
  congr 1; ext q
  simp only [mem_ofPred_eq, weightedEnergy_one, weightedMcTorsionRayleigh_one,
    dirichletEnergy_pos_iff hG]

/-- **Antitonicity in the matrix coefficient** for `weightedMcTorsionalRigidity`. -/
theorem weightedMcTorsionalRigidity_anti_matrix
    {a₁ a₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hbdd : BddAbove {q : ℝ | ∃ φ ∈ constOnHolesSubmodule G holes,
      0 < weightedEnergy a₁ φ ∧ weightedMcTorsionRayleigh a₁ φ = q})
    (hcomp : ∀ φ ∈ constOnHolesSubmodule G holes, 0 < weightedEnergy a₂ φ →
      0 < weightedEnergy a₁ φ ∧ weightedEnergy a₁ φ ≤ weightedEnergy a₂ φ) :
    weightedMcTorsionalRigidity G holes a₂ ≤ weightedMcTorsionalRigidity G holes a₁ := by
  rw [weightedMcTorsionalRigidity_def]
  refine Real.sSup_le ?_ (weightedMcTorsionalRigidity_nonneg G holes a₁)
  rintro _ ⟨φ, hφ, hpos₂, rfl⟩
  obtain ⟨hpos₁, hle⟩ := hcomp φ hφ hpos₂
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hpos₁ hle).trans
    (le_csSup hbdd ⟨φ, hφ, hpos₁, rfl⟩)

end WeightedTorsion

/-! ### Exact Radial Torsion Stress Function and Rigidity of a Concentric Annulus -/

section ConcentricAnnulus

variable {d : ℕ}

/-- Explicit radial torsion stress profile of the concentric annulus `B(0, r₂) \ B(0, r₁)`. -/
def annulusTorsionProfile (d : ℕ) (r₁ r₂ r : ℝ) : ℝ :=
  if r ≤ r₁ then (r₂ ^ 2 - r₁ ^ 2) / (2 * (d : ℝ))
  else if r ≤ r₂ then (r₂ ^ 2 - r ^ 2) / (2 * (d : ℝ)) else 0

theorem annulusTorsionProfile_def (d : ℕ) (r₁ r₂ r : ℝ) :
    annulusTorsionProfile d r₁ r₂ r = if r ≤ r₁ then (r₂ ^ 2 - r₁ ^ 2) / (2 * (d : ℝ))
      else if r ≤ r₂ then (r₂ ^ 2 - r ^ 2) / (2 * (d : ℝ)) else 0 := by rfl
theorem annulusTorsionProfile_of_le_inner {r₁ r₂ r : ℝ} (hr : r ≤ r₁) :
    annulusTorsionProfile d r₁ r₂ r = (r₂ ^ 2 - r₁ ^ 2) / (2 * (d : ℝ)) := by
  simp [annulusTorsionProfile_def, hr]
theorem annulusTorsionProfile_of_mem_Icc {r₁ r₂ r : ℝ} (h1 : r₁ ≤ r) (h2 : r ≤ r₂) :
    annulusTorsionProfile d r₁ r₂ r = (r₂ ^ 2 - r ^ 2) / (2 * (d : ℝ)) := by
  rw [annulusTorsionProfile_def]; split_ifs with hlt
  · rw [le_antisymm hlt h1]
  · rfl
@[simp] theorem annulusTorsionProfile_outer {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    annulusTorsionProfile d r₁ r₂ r₂ = 0 := by
  rw [annulusTorsionProfile_of_mem_Icc h12 le_rfl, sub_self, zero_div]
theorem annulusTorsionProfile_eq_max {r₁ r₂ r : ℝ} (hr2 : r ≤ r₂) :
    annulusTorsionProfile d r₁ r₂ r = (r₂ ^ 2 - (max r r₁) ^ 2) / (2 * (d : ℝ)) := by
  rw [annulusTorsionProfile_def]; split_ifs with h1
  · rw [max_eq_right h1]
  · rw [max_eq_left (le_of_not_ge h1)]
theorem annulusTorsionProfile_nonneg {r₁ r₂ r : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    0 ≤ annulusTorsionProfile d r₁ r₂ r := by
  rw [annulusTorsionProfile_def]; split_ifs with h1 h2
  · exact div_nonneg (sub_nonneg.2 (sq_le_sq' (by linarith) h12)) (by positivity)
  · exact div_nonneg (sub_nonneg.2 (sq_le_sq' (by linarith) h2)) (by positivity)
  · exact le_rfl

private theorem lipschitzOnWith_annulusTorsionProfile [NeZero d] {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    LipschitzOnWith ⟨r₂ / (d : ℝ), div_nonneg (hr₁.trans h12) (Nat.cast_nonneg d)⟩
      (annulusTorsionProfile d r₁ r₂) (Icc 0 r₂) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine LipschitzOnWith.of_dist_le_mul fun r hr s hs ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, annulusTorsionProfile_eq_max hr.2,
    annulusTorsionProfile_eq_max hs.2]
  have hmr_nn : 0 ≤ max r r₁ := le_max_of_le_left hr.1
  have hms_nn : 0 ≤ max s r₁ := le_max_of_le_left hs.1
  have hmr_le : max r r₁ ≤ r₂ := max_le hr.2 h12
  have hms_le : max s r₁ ≤ r₂ := max_le hs.2 h12
  have hsub : (r₂ ^ 2 - max r r₁ ^ 2) / (2 * (d : ℝ)) -
      (r₂ ^ 2 - max s r₁ ^ 2) / (2 * (d : ℝ)) =
      (max s r₁ + max r r₁) / (2 * (d : ℝ)) * (max s r₁ - max r r₁) := by
    field_simp [hd_pos.ne']; ring
  rw [hsub, abs_mul, abs_of_nonneg (div_nonneg (add_nonneg hms_nn hmr_nn) (by positivity))]
  have hsum_le : (max s r₁ + max r r₁) / (2 * (d : ℝ)) ≤ r₂ / (d : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
  have hmax_dist : |max s r₁ - max r r₁| ≤ |r - s| := by
    rw [abs_sub_comm r s]; exact abs_max_sub_max_le_abs s r r₁
  exact mul_le_mul hsum_le hmax_dist (abs_nonneg _) (div_nonneg (hr₁.trans h12) hd_pos.le)

private theorem hasDerivAt_annulusTorsionProfile_ae [NeZero d] {r₁ r₂ : ℝ} :
    ∀ᵐ r ∂volume.restrict (Ioo 0 r₂),
      HasDerivAt (annulusTorsionProfile d r₁ r₂) (if r < r₁ then 0 else -r / (d : ℝ)) r := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton r₁))] with r hr hr_ne
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hasDerivAt_const r ((r₂ ^ 2 - r₁ ^ 2) / (2 * (d : ℝ)))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦
        annulusTorsionProfile_of_le_inner (le_of_lt ht))
  · simp only [not_lt_of_gt hgt, ↓reduceIte]
    have hder : HasDerivAt (fun t : ℝ ↦ (r₂ ^ 2 - t ^ 2) / (2 * (d : ℝ))) (-r / (d : ℝ)) r :=
      (((hasDerivAt_const r (r₂ ^ 2)).sub (hasDerivAt_pow 2 r)).div_const (2 * (d : ℝ))).congr_deriv
        (by field_simp [hd]; ring)
    exact hder.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hr.2⟩) fun t ht ↦
        annulusTorsionProfile_of_mem_Icc ht.1.le ht.2.le)

private def transportW1p0 {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U = V)
    (u : W1p0 volume U 2) : W1p0 volume V 2 := hUV ▸ u
private theorem value_transportW1p0_ae {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U = V)
    (u : W1p0 volume U 2) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : W1p.value (u : W1p volume U 2) =ᵐ[volume.restrict (U : Set _)] f) :
    W1p.value (transportW1p0 hUV u : W1p volume V 2) =ᵐ[volume.restrict (V : Set _)] f := by
  subst hUV; exact hf
private theorem gradient_transportW1p0_ae {U V : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U = V)
    (u : W1p0 volume U 2) {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : W1p.gradient (u : W1p volume U 2) =ᵐ[volume.restrict (U : Set _)] g) :
    W1p.gradient (transportW1p0 hUV u : W1p volume V 2) =ᵐ[volume.restrict (V : Set _)] g := by
  subst hUV; exact hg

section AnnulusStress

variable [NeZero d]

/-- The explicit radial **concentric-annulus torsion stress function** in `W^{1,2}_0(B(0, r₂))`
with inner hole `B(0, r₁)` (`0 ≤ r₁ ≤ r₂`, `0 < r₂`, `d ≥ 1`). -/
def annulusTorsionStressFunction {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : 0 < r₂) :
    W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2 :=
  transportW1p0 (ballOpen_def (0 : EuclideanSpace ℝ (Fin d)) r₂).symm
    (radialW1p0OfLipschitz (n := d) (p := 2) (Nat.pos_of_ne_zero (NeZero.ne d)) hr₂
      ENNReal.ofNat_ne_top (lipschitzOnWith_annulusTorsionProfile (d := d) hr₁ h12)
      (annulusTorsionProfile_outer (d := d) h12) (hasDerivAt_annulusTorsionProfile_ae (d := d)))

/-- Almost-everywhere value of `annulusTorsionStressFunction`. -/
theorem value_annulusTorsionStressFunction_ae {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    W1p.value (annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ :
        W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂)]
      fun x ↦ annulusTorsionProfile d r₁ r₂ ‖x‖ :=
  eventuallyEq_of_measure_eq (congrArg volume.restrict (coe_ballOpen 0 r₂).symm)
    (value_transportW1p0_ae (ballOpen_def (0 : EuclideanSpace ℝ (Fin d)) r₂).symm _
      (value_radialW1p0OfLipschitz_ae (n := d) (p := 2) (Nat.pos_of_ne_zero (NeZero.ne d)) hr₂
        ENNReal.ofNat_ne_top (lipschitzOnWith_annulusTorsionProfile (d := d) hr₁ h12)
        (annulusTorsionProfile_outer (d := d) h12) (hasDerivAt_annulusTorsionProfile_ae (d := d))))

/-- Almost-everywhere weak gradient of `annulusTorsionStressFunction`: `0` on `B(0, r₁)` and
`-(1 / d) • x` on `B(0, r₂) \ B(0, r₁)`. -/
theorem gradient_annulusTorsionStressFunction_ae {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    W1p.gradient (annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ :
        W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂)]
      fun x ↦ if ‖x‖ < r₁ then 0 else -(1 / (d : ℝ)) • x := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hne0 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂), x ≠ 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
    exact ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton _))
  have hg : W1p.gradient (annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ :
        W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂)]
      fun x ↦ ((if ‖x‖ < r₁ then 0 else -‖x‖ / (d : ℝ)) / ‖x‖) • x :=
    eventuallyEq_of_measure_eq (congrArg volume.restrict (coe_ballOpen 0 r₂).symm)
      (gradient_transportW1p0_ae (ballOpen_def (0 : EuclideanSpace ℝ (Fin d)) r₂).symm _
        (gradient_radialW1p0OfLipschitz_ae (n := d) (p := 2) (Nat.pos_of_ne_zero (NeZero.ne d)) hr₂
          ENNReal.ofNat_ne_top (lipschitzOnWith_annulusTorsionProfile (d := d) hr₁ h12)
          (annulusTorsionProfile_outer (d := d) h12)
          (hasDerivAt_annulusTorsionProfile_ae (d := d))))
  filter_upwards [hg, hne0] with x hx hx0
  rw [hx]; split_ifs with hlt
  · simp
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    rw [show -‖x‖ / (d : ℝ) / ‖x‖ = -(1 / (d : ℝ)) by field_simp [hd, hnx]]

/-- `annulusTorsionStressFunction` belongs to `constOnHolesSubmodule` on the concentric annulus. -/
theorem annulusTorsionStressFunction_mem_constOnHolesSubmodule {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : 0 < r₂) :
    annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ ∈
      constOnHolesSubmodule (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) ![ballOpen 0 r₁] := by
  intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
  refine ⟨(r₂ ^ 2 - r₁ ^ 2) / (2 * (d : ℝ)), ?_⟩
  have hS : ((![ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₁] (0 : Fin 1) :
        Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) ∩
      (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂ : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ ∩ Metric.ball 0 r₂ := by
    rw [Matrix.cons_val_zero, coe_ballOpen, coe_ballOpen]
  refine eventually_of_measure_eq (congrArg volume.restrict hS) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (value_annulusTorsionStressFunction_ae hr₁ h12 hr₂),
    ae_restrict_mem (isOpen_ball.inter isOpen_ball).measurableSet] with x hx hxmem
  rw [hx, annulusTorsionProfile_of_le_inner (mem_ball_zero_iff.1 hxmem.1).le]

/-- **Exact weak Euler–Lagrange identity on the concentric annulus**: `annulusTorsionStressFunction`
is the unique weak multiply-connected torsion stress function for `(B(0, r₂), ![B(0, r₁)])`. -/
theorem isMcTorsionStressFunction_annulusTorsionStressFunction {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : 0 < r₂) :
    IsMcTorsionStressFunction (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) ![ballOpen 0 r₁]
      (annulusTorsionStressFunction (d := d) hr₁ h12 hr₂) := by
  refine ⟨annulusTorsionStressFunction_mem_constOnHolesSubmodule hr₁ h12 hr₂, fun v hv ↦ ?_⟩
  rw [← (isTorsionStressFunction_iff _ _).1 (isTorsionStressFunction_torsionStressFunction
    (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂)) v,
    dirichletBilin_eq_setIntegral, dirichletBilin_eq_setIntegral]
  have hsub : (![ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₁] (0 : Fin 1)) ≤ ballOpen 0 r₂ := by
    rw [Matrix.cons_val_zero]
    change (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂ : Set (EuclideanSpace ℝ (Fin d)))
    rw [coe_ballOpen, coe_ballOpen]; exact Metric.ball_subset_ball h12
  have hS1 : ((![ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₁] (0 : Fin 1) :
      Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁ := by rw [Matrix.cons_val_zero, coe_ballOpen]
  have hv_grad0 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁),
      W1p.gradient (v : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2) x = 0 :=
    eventually_of_measure_eq (congrArg volume.restrict hS1.symm)
      (gradient_ae_eq_zero_on_hole (i := (0 : Fin 1)) hsub hv)
  have hv_imp : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂),
      ‖x‖ < r₁ →
        W1p.gradient (v : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2) x = 0 := by
    rw [ae_restrict_iff' measurableSet_ball] at hv_grad0
    filter_upwards [ae_restrict_of_ae hv_grad0] with x hx hlt; exact hx (mem_ball_zero_iff.2 hlt)
  refine integral_congr_ae (eventually_of_measure_eq (congrArg volume.restrict (coe_ballOpen 0 r₂))
    ?_)
  filter_upwards [gradient_annulusTorsionStressFunction_ae hr₁ h12 hr₂,
    gradient_torsionStressFunction_ball_ae (0 : EuclideanSpace ℝ (Fin d)) hr₂, hv_imp]
    with x hgV hgB hgv
  rw [hgV, hgB, sub_zero]
  by_cases hlt : ‖x‖ < r₁
  · simp only [hlt, ↓reduceIte, hgv hlt, inner_zero_right]
  · simp only [hlt, ↓reduceIte]

/-- Identification of `mcTorsionStressFunction` on the concentric annulus. -/
theorem mcTorsionStressFunction_concentricAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    mcTorsionStressFunction (isBounded_ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂)
      ![ballOpen 0 r₁] = annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ :=
  (eq_mcTorsionStressFunction_of_isMcTorsionStressFunction (isBounded_ballOpen 0 r₂)
    (isMcTorsionStressFunction_annulusTorsionStressFunction hr₁ h12 hr₂)).symm

/-- **Exact torsional rigidity of a concentric annulus in `ℝ^d` (`d ≥ 1`)**:
`mcTorsionalRigidity (B(0, r₂)) ![B(0, r₁)] = (ω_d / (d * (d + 2))) * (r₂^(d+2) - r₁^(d+2))`. -/
theorem mcTorsionalRigidity_concentricAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) ![ballOpen 0 r₁] =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / ((d : ℝ) * ((d : ℝ) + 2)) *
        (r₂ ^ (d + 2) - r₁ ^ (d + 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_nat : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [mcTorsionalRigidity_eq_dirichletEnergy (isBounded_ballOpen 0 r₂),
    mcTorsionStressFunction_concentricAnnulus hr₁ h12 hr₂, dirichletEnergy_eq_setIntegral]
  have hnorm_ae : ∀ᵐ x ∂volume.restrict (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂ : Set _),
      ‖W1p.gradient (annulusTorsionStressFunction (d := d) hr₁ h12 hr₂ :
        W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) 2) x‖ ^ 2 =
        if ‖x‖ < r₁ then 0 else ‖x‖ ^ 2 / (d : ℝ) ^ 2 := by
    refine eventually_of_measure_eq (congrArg volume.restrict (coe_ballOpen 0 r₂)) ?_
    filter_upwards [gradient_annulusTorsionStressFunction_ae hr₁ h12 hr₂] with x hx
    rw [hx]; split_ifs with hlt
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.2 hd_pos), mul_pow,
        one_div, inv_pow, inv_mul_eq_div]
  rw [integral_congr_ae hnorm_ae, coe_ballOpen,
    MeasureTheory.setIntegral_fun_norm_ball hd_nat r₂
      (fun r ↦ if r < r₁ then 0 else r ^ 2 / (d : ℝ) ^ 2)]
  have hIoc : ∫ r in Ioc 0 r₂, r ^ (d - 1) * (if r < r₁ then 0 else r ^ 2 / (d : ℝ) ^ 2) =
      ∫ r in Ioc r₁ r₂, r ^ (d + 1) / (d : ℝ) ^ 2 := by
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) *
        (if r < r₁ then 0 else r ^ 2 / (d : ℝ) ^ 2)) (Ioc 0 r₂) volume := by
      have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (d + 1) / (d : ℝ) ^ 2) (Ioc 0 r₂) volume :=
        ((continuous_pow (d + 1)).div_const _).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      refine hdom.mono' ((continuous_pow (d - 1)).measurable.mul
        (Measurable.ite measurableSet_Iio measurable_const
          ((continuous_pow 2).measurable.div_const ((d : ℝ) ^ 2)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      split_ifs
      · rw [mul_zero, Real.norm_eq_abs, abs_zero]
        exact div_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _)
      · rw [mul_div_assoc', ← pow_add, show d - 1 + 2 = d + 1 by omega, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))]
    rw [(Ioc_union_Ioc_eq_Ioc hr₁ h12).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Ioc_subset_Ioc_right h12)) (hint.mono_set (Ioc_subset_Ioc_left hr₁))]
    have hfirst :
        ∫ r in Ioc 0 r₁, r ^ (d - 1) * (if r < r₁ then 0 else r ^ 2 / (d : ℝ) ^ 2) = 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [hr.2]
    rw [hfirst, zero_add]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    simp only [not_lt_of_gt hr.1, ↓reduceIte]
    rw [mul_div_assoc', ← pow_add, show d - 1 + 2 = d + 1 by omega]
  rw [hIoc, ← intervalIntegral.integral_of_le h12, intervalIntegral.integral_div, integral_pow,
    ← Measure.real_def, show ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 by push_cast; ring]
  field_simp [hd_pos.ne', hd2]

/-- **Volume form of concentric-annulus torsional rigidity in `ℝ^d` (`d ≥ 1`)**. -/
theorem mcTorsionalRigidity_concentricAnnulus_volume {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) ![ballOpen 0 r₁] =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-(2 : ℝ) / (d : ℝ)) /
        ((d : ℝ) * ((d : ℝ) + 2)) *
        (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₂) ^ (1 + 2 / (d : ℝ)) -
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₁) ^ (1 + 2 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩; infer_instance
  have hω_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hball_vol : ∀ r : ℝ, 0 ≤ r →
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ d := fun r hr ↦ by
    rw [Measure.real_def, Measure.addHaar_ball volume 0 hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]
  have hrpow : ∀ r : ℝ, 0 ≤ r →
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ (-(2 : ℝ) / (d : ℝ)) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) ^ (1 + 2 / (d : ℝ)) =
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * r ^ (d + 2) := fun r hr ↦ by
    rw [hball_vol r hr, Real.mul_rpow hω_pos.le (pow_nonneg hr d), ← mul_assoc,
      ← Real.rpow_add hω_pos, show -(2 : ℝ) / (d : ℝ) + (1 + 2 / (d : ℝ)) = 1 by ring,
      Real.rpow_one]
    congr 1
    rw [← Real.rpow_natCast r d, ← Real.rpow_mul hr,
      show (d : ℝ) * (1 + 2 / (d : ℝ)) = ((d + 2 : ℕ) : ℝ) by push_cast; field_simp [hd_pos.ne'],
      Real.rpow_natCast]
  rw [mcTorsionalRigidity_concentricAnnulus hr₁ h12 hr₂, div_mul_eq_mul_div]
  conv_rhs => rw [div_mul_eq_mul_div, mul_sub, hrpow r₂ hr₂.le, hrpow r₁ hr₁, ← mul_sub]

private theorem volume_real_ball_fin_two {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) = r ^ 2 * Real.pi := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]

/-- **Planar concentric annulus formula**: in `ℝ²`,
`mcTorsionalRigidity (B(0, r₂)) ![B(0, r₁)] = (|B(0, r₂)|² - |B(0, r₁)|²) / (8π)`. -/
theorem mcTorsionalRigidity_planarAnnulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : 0 < r₂) :
    mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) r₂) ![ballOpen 0 r₁] =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₂) ^ 2 -
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r₁) ^ 2) / (8 * Real.pi) := by
  rw [mcTorsionalRigidity_concentricAnnulus hr₁ h12 hr₂, volume_real_ball_fin_two zero_le_one,
    volume_real_ball_fin_two hr₂.le, volume_real_ball_fin_two hr₁]
  field_simp [Real.pi_ne_zero]; ring

end AnnulusStress

/-! ### Concentric Annulus Domain Verification and Nontrivial Witnesses -/

section Witnesses

private def euclideanSplitEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin k)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin k ↦ x i.succ))
  invFun p := WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.fst (fun i ↦ p.snd i))
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_; apply WithLp.ofLp_injective 2; ext i; rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_; apply WithLp.ofLp_injective 2; ext i; rfl
  left_inv _ := by apply WithLp.ofLp_injective 2; ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := by
    apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_; apply WithLp.ofLp_injective 2; ext i; rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin k ↦ x i.succ))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin k ↦ x i.succ))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_succ]; simp [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg x,
      norm_nonneg (WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin k ↦ x i.succ)))]

/-- Every open Euclidean ball of positive radius in `ℝ^d` (`d ≥ 1`) is a Lipschitz domain. -/
theorem isLipschitzDomain_ball [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (Metric.ball x₀ r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e := (euclideanSplitEquiv k).toAffineIsometryEquiv
  have himg : e '' Metric.ball x₀ r = Metric.ball (e x₀) r := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [mem_ball] using hx, fun hy ↦
      ⟨e.symm y, by rw [mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply]; exact hy,
        e.apply_symm_apply y⟩⟩
  exact (Set.isLipschitzDomain_image_iff e).1
    (himg ▸ (isLipschitzDomainWith_ball (e x₀) hr zero_lt_one).isLipschitzDomain)

/-- Any concentric annulus `B(0, r₂)` with inner hole `B(0, r₁)` (`0 < r₁ < r₂`, `d ≥ 1`) is a
bounded Lipschitz multiply connected domain. -/
theorem isMultiplyConnectedDomain_concentricAnnulus [NeZero d] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (h12 : r₁ < r₂) :
    IsMultiplyConnectedDomain (ballOpen (0 : EuclideanSpace ℝ (Fin d)) r₂) ![ballOpen 0 r₁] := by
  refine ⟨isBounded_ballOpen 0 r₂,
    by rw [coe_ballOpen]; exact isLipschitzDomain_ball 0 (hr₁.trans h12),
    fun i ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; exact isBounded_ballOpen 0 r₁,
    fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0; rw [Matrix.cons_val_zero, coe_ballOpen]
      exact isLipschitzDomain_ball 0 hr₁,
    fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [Matrix.cons_val_zero, coe_ballOpen, coe_ballOpen]
      exact closure_ball_subset_closedBall.trans (closedBall_subset_ball h12),
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- Positive non-vacuity witness: planar annulus `B(0, 2) \ B(0, 1)`. -/
theorem isMultiplyConnectedDomain_planarAnnulus_one_two :
    IsMultiplyConnectedDomain (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] :=
  isMultiplyConnectedDomain_concentricAnnulus zero_lt_one one_lt_two

/-- Negative separation witness for `IsMultiplyConnectedDomain`: reversed radii fail containment. -/
theorem not_isMultiplyConnectedDomain_planar_reversed :
    ¬ IsMultiplyConnectedDomain (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1) ![ballOpen 0 2] := by
  intro h; have hsub := h.closure_hole_subset (0 : Fin 1)
  rw [Matrix.cons_val_zero, coe_ballOpen, coe_ballOpen] at hsub
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (3 / 2 : ℝ)
  have hnorm : ‖x‖ = 3 / 2 := by simp [x]
  have hx_in : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hsub (subset_closure (mem_ball_zero_iff.2 (by rw [hnorm]; norm_num)))
  rw [mem_ball_zero_iff, hnorm] at hx_in; norm_num at hx_in

/-- Exact numerical evaluation on `B(0, 2) \ B(0, 1)`: `mcTorsionalRigidity = 15π / 8 > 0`. -/
theorem mcTorsionalRigidity_planarAnnulus_one_two :
    mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] =
      15 * Real.pi / 8 ∧
    0 < mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] := by
  have heq : mcTorsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] =
      15 * Real.pi / 8 := by
    rw [mcTorsionalRigidity_planarAnnulus zero_le_one (by norm_num) (by norm_num),
      volume_real_ball_fin_two (by norm_num), volume_real_ball_fin_two zero_le_one]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨heq, heq.symm ▸ by positivity⟩

/-- Non-vacuity and separation witness for `IsConstOnHoles` on `B(0, 2) \ B(0, 1)`. -/
theorem exists_and_exists_not_isConstOnHoles_planarAnnulus :
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) 2,
      IsConstOnHoles (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] u) ∧
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) 2,
      ¬ IsConstOnHoles (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] u) := by
  refine ⟨⟨annulusTorsionStressFunction zero_le_one (by norm_num) (by norm_num),
    (mem_constOnHolesSubmodule_iff_isConstOnHoles (fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [Matrix.cons_val_zero]
        change (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2 : Set (EuclideanSpace ℝ (Fin 2)))
        rw [coe_ballOpen, coe_ballOpen]; exact Metric.ball_subset_ball (by norm_num)) _).1
      (annulusTorsionStressFunction_mem_constOnHolesSubmodule zero_le_one (by norm_num)
        (by norm_num))⟩, ⟨torsionStressFunction (isBounded_ballOpen 0 2), ?_⟩⟩
  intro hconst; obtain ⟨c, hc⟩ := hconst (0 : Fin 1)
  have hS1 : ((![ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 1] (0 : Fin 1) :
      Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rw [Matrix.cons_val_zero, coe_ballOpen]
  have hae_eq : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (2 ^ 2 - ‖x - 0‖ ^ 2) / (2 * (2 : ℝ)) = c := by
    filter_upwards [eventually_of_measure_eq (congrArg volume.restrict hS1.symm) hc,
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))
        (value_torsionStressFunction_ball_ae (0 : EuclideanSpace ℝ (Fin 2))
          (by norm_num : (0 : ℝ) < 2))] with x hx1 hx2
    exact hx2.symm.trans hx1
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (7 / 8 : ℝ)
  have hsub : Metric.ball p (1 / 16) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 (3 / 4) := by
    intro x hx; rw [mem_ball, dist_eq_norm] at hx
    have hp : ‖p‖ = 7 / 8 := by simp [p]
    have h1 : ‖x‖ < 1 := by
      have : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa using norm_add_le (x - p) p
      linarith
    have h2 : 3 / 4 < ‖x‖ := by
      have : ‖p‖ ≤ ‖x - p‖ + ‖x‖ := by simpa [norm_sub_rev] using norm_add_le (p - x) x
      linarith
    exact ⟨mem_ball_zero_iff.2 h1, mt mem_closedBall_zero_iff.1 (not_le_of_gt h2)⟩
  have : (ae (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)))).NeBot :=
    ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero]; exact (measure_ball_pos volume 0 (by norm_num)).ne')
  have : (ae (volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 (3 / 4)))).NeBot :=
    ae_neBot.2 (by
      rw [Ne, Measure.restrict_eq_zero]
      exact ((measure_ball_pos volume p (by norm_num)).trans_le (measure_mono hsub)).ne')
  have hA : MeasurableSet
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 (3 / 4)) :=
    measurableSet_ball.diff measurableSet_closedBall
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := ((ae_restrict_mem measurableSet_ball).and
    (ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1)) hae_eq)).exists
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := ((ae_restrict_mem hA).and
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hae_eq)).exists
  rw [sub_zero] at hx₁_eq hx₂_eq
  have hnorm1 : ‖x₁‖ < 1 / 4 := mem_ball_zero_iff.1 hx₁_mem
  have hnorm2 : 3 / 4 < ‖x₂‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.2 hx₂_mem.2)
  nlinarith [norm_nonneg x₁, norm_nonneg x₂]

/-- Non-vacuity and separation witness for `IsMcTorsionStressFunction` on `B(0, 2) \ B(0, 1)`. -/
theorem exists_and_exists_not_isMcTorsionStressFunction_planarAnnulus :
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) 2,
      IsMcTorsionStressFunction (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] u) ∧
    (∃ u : W1p0 volume (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) 2,
      ¬ IsMcTorsionStressFunction
        (ballOpen (0 : EuclideanSpace ℝ (Fin 2)) 2) ![ballOpen 0 1] u) := by
  refine ⟨⟨annulusTorsionStressFunction zero_le_one (by norm_num) (by norm_num),
    isMcTorsionStressFunction_annulusTorsionStressFunction zero_le_one (by norm_num) (by norm_num)⟩,
    ⟨0, fun h0 ↦ ?_⟩⟩
  have heq := eq_mcTorsionStressFunction_of_isMcTorsionStressFunction (isBounded_ballOpen 0 2) h0
  have hpos := mcTorsionalRigidity_planarAnnulus_one_two.2
  rw [mcTorsionalRigidity_eq_torsionPairing (isBounded_ballOpen 0 2), ← heq,
    torsionPairing_zero] at hpos
  exact lt_irrefl 0 hpos

end Witnesses
end ConcentricAnnulus
end PDE
end TauCeti
