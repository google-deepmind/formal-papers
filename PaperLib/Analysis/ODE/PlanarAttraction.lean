module

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Topology.JordanCurve.Enclosure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Regions of Attraction and Periodic-Orbit Barriers

Regions of attraction for autonomous ordinary differential equations $\dot{x} = f(x)$ on normed
spaces, topological properties of planar Jordan interiors in $\mathbb{R} \times \mathbb{R}$,
positive invariance and outer exclusion for Jordan curves traced by $C^1$ periodic orbits, exact
Lyapunov characterization $\mathcal{A}(x^*) = \mathrm{int}(\Gamma)$ of the region of attraction
enclosed by an unstable limit cycle, and active subcritical Hopf / concentric-orbit witnesses.

## Main declarations

* **Regions of attraction**: `ODE.regionOfAttraction`, `ODE.regionOfAttraction_def`,
  `ODE.mem_regionOfAttraction_iff`, `ODE.mem_regionOfAttraction_self`,
  `ODE.isPositivelyInvariant_regionOfAttraction`,
  `ODE.subset_regionOfAttraction_of_isGloballyAsymptoticallyStableIn`.
* **Planar Jordan interiors in `ℝ × ℝ`**: `ODE.prodComplexEquiv`,
  `ODE.planarJordanInside`, `ODE.planarJordanOutside`, `ODE.IsPlanarJordanCurve`,
  `ODE.IsPlanarJordanCurve.isOpen_planarJordanInside`,
  `ODE.IsPlanarJordanCurve.isConnected_planarJordanInside`,
  `ODE.IsPlanarJordanCurve.isBounded_planarJordanInside`,
  `ODE.IsPlanarJordanCurve.frontier_planarJordanInside`,
  `ODE.IsPlanarJordanCurve.closure_planarJordanInside`.
* **Periodic-orbit barriers & Lyapunov ROA characterization**:
  `ODE.isPositivelyInvariant_planarJordanInside_of_periodicSol`,
  `ODE.regionOfAttraction_subset_planarJordanInside_of_periodicSol`,
  `ODE.regionOfAttraction_eq_planarJordanInside_of_lyapunov`.
* **Active and sharpness witnesses**: `ODE.stuartLandauSubcritical`,
  `ODE.stuartLandauSubcritical_roa_eq_ball`,
  `ODE.regionOfAttraction_ne_planarJordanInside_of_outer_orbit`.

## References

* Daijiafan Mao, Karun Potty, Jiankang Wang, *The Impact of Power-Electronics-Based Load
  Dynamics on Large-disturbance Voltage Stability*, arXiv:1902.05693 (2019) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace ODE

/-! ### 1. Regions of Attraction for Autonomous ODEs -/

section RegionOfAttraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **region of attraction** $\mathcal{A}(x_0)$ of an equilibrium $x_0 \in E$ for an
autonomous vector field $f \colon E \to E$: the set of initial states $x_1 \in E$ that admit at
least one global forward ODE solution on $[0, \infty)$ and for which every global forward ODE
solution starting at $x_1$ converges to $x_0$ as $t \to +\infty$. -/
def regionOfAttraction (f : E → E) (x₀ : E) : Set E :=
  {x₁ : E | (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x) ∧
    ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x → Tendsto x atTop (𝓝 x₀)}

/-- Defining equality for `ODE.regionOfAttraction`. -/
theorem regionOfAttraction_def (f : E → E) (x₀ : E) :
    regionOfAttraction f x₀ =
      {x₁ : E | (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x → Tendsto x atTop (𝓝 x₀)} := by
  unfold regionOfAttraction; rfl

/-- Membership characterization for `ODE.regionOfAttraction`. -/
@[simp, grind =]
theorem mem_regionOfAttraction_iff {f : E → E} {x₀ x₁ : E} :
    x₁ ∈ regionOfAttraction f x₀ ↔
      (∃ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x) ∧
        ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x → Tendsto x atTop (𝓝 x₀) := by
  unfold regionOfAttraction; rfl

/-- Any equilibrium `x₀` (`f x₀ = 0`) belongs to its own region of attraction when trajectories
starting at `x₀` are unique (in particular, when `f` is locally Lipschitz at `x₀`). -/
theorem mem_regionOfAttraction_self {f : E → E} {x₀ : E} (hx₀ : f x₀ = 0)
    (huniq : ∀ x : ℝ → E, IsGlobalForwardODESol f univ x₀ x → EqOn x (fun _ ↦ x₀) (Ici 0)) :
    x₀ ∈ regionOfAttraction f x₀ := by
  rw [mem_regionOfAttraction_iff]
  refine ⟨⟨fun _ ↦ x₀, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩, fun x hx ↦ ?_⟩
  · simpa [hx₀] using (hasDerivAt_const t x₀).hasDerivWithinAt
  · exact tendsto_const_nhds.congr'
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (huniq x hx ht).symm)

/-- The region of attraction `ODE.regionOfAttraction f x₀` is positively invariant under `f`. -/
theorem isPositivelyInvariant_regionOfAttraction (f : E → E) (x₀ : E) :
    IsPositivelyInvariant f (regionOfAttraction f x₀) := by
  intro x hx hx0 t ht
  rw [hx.apply_zero, mem_regionOfAttraction_iff] at hx0
  rw [mem_regionOfAttraction_iff]
  refine ⟨⟨fun s ↦ x (s + t), hx.shift ht⟩, fun y hy ↦ ?_⟩
  let z : ℝ → E := fun r ↦ if r ≤ t then x r else y (r - t)
  have hz_le : EqOn z x (Icc 0 t) := fun _ hr ↦ ite_eq_left hr.2
  have hz_ge : EqOn z (fun r ↦ y (r - t)) (Ici t) := fun r hr ↦ by
    rcases hr.eq_or_lt with rfl | hlt
    · dsimp [z]; rw [ite_eq_left le_rfl, sub_self, hy.apply_zero]
    · exact ite_eq_right (not_le.mpr hlt)
  have hz_sol : IsGlobalForwardODESol f univ (x 0) z := by
    refine ⟨by dsimp [z]; rw [ite_eq_left ht], fun _ _ ↦ mem_univ _, fun r hr ↦ ?_⟩
    rcases lt_trichotomy r t with hlt | rfl | hgt
    · have hmem : Icc 0 t ∈ 𝓝[Ici 0] r :=
        mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      have hzr : z r = x r := hz_le ⟨hr, hlt.le⟩
      rw [hzr]
      exact (hx.hasDerivWithinAt hr).congr_of_eventuallyEq (eventuallyEq_of_mem hmem hz_le) hzr
    · have hzr : z r = x r := hz_le ⟨hr, le_rfl⟩
      have hleft : HasDerivWithinAt z (f (z r)) (Icc 0 r) r := by
        rw [hzr]
        exact ((hx.hasDerivWithinAt hr).mono Icc_subset_Ici_self).congr_of_eventuallyEq
          (eventuallyEq_of_mem self_mem_nhdsWithin hz_le) hzr
      have hright : HasDerivWithinAt z (f (z r)) (Ici r) r := by
        have hmaps : MapsTo (fun u : ℝ ↦ u - r) (Ici r) (Ici 0) := fun _ hu ↦ sub_nonneg.mpr hu
        have hd0 : HasDerivWithinAt (fun u : ℝ ↦ u - r) 1 (Ici r) r :=
          ((hasDerivAt_id' r).sub_const r).hasDerivWithinAt
        have hd1 : HasDerivWithinAt y (f (y (r - r))) (Ici 0) (r - r) := by
          simpa [sub_self] using hy.hasDerivWithinAt le_rfl
        have hd := HasDerivWithinAt.scomp (h := fun u : ℝ ↦ u - r) (g₁ := y) r hd1 hd0 hmaps
        simp only [one_smul, Function.comp_def, sub_self, hy.apply_zero] at hd
        rw [hzr]
        exact hd.congr_of_eventuallyEq
          (eventuallyEq_of_mem self_mem_nhdsWithin hz_ge) (hz_ge le_rfl)
      have hunion : Icc 0 r ∪ Ici r = Ici 0 := Icc_union_Ici_eq_Ici hr
      simpa [hunion] using hleft.union hright
    · have hmem : Ioi t ∈ 𝓝[Ici 0] r := nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
      have hmaps : MapsTo (fun u : ℝ ↦ u - t) (Ici t) (Ici 0) := fun _ hu ↦ sub_nonneg.mpr hu
      have hd0 : HasDerivWithinAt (fun u : ℝ ↦ u - t) 1 (Ici t) r :=
        ((hasDerivAt_id' r).sub_const t).hasDerivWithinAt
      have hd1 : HasDerivWithinAt y (f (y (r - t))) (Ici 0) (r - t) :=
        hy.hasDerivWithinAt (sub_nonneg.mpr hgt.le)
      have hd := (HasDerivWithinAt.scomp (h := fun u : ℝ ↦ u - t) (g₁ := y) r hd1 hd0 hmaps).mono
        Ioi_subset_Ici_self
      simp only [one_smul, Function.comp_def] at hd
      have hzr : z r = y (r - t) := hz_ge hgt.le
      have hev : z =ᶠ[𝓝[Ioi t] r] fun u ↦ y (u - t) :=
        eventuallyEq_of_mem self_mem_nhdsWithin fun s (hs : t < s) ↦ hz_ge hs.le
      rw [hzr]
      exact (hd.congr_of_eventuallyEq hev hzr).mono_of_mem_nhdsWithin hmem
  have hconv := hx0.2 z hz_sol
  have hshift : Tendsto (fun s : ℝ ↦ z (s + t)) atTop (𝓝 x₀) :=
    hconv.comp (tendsto_id.atTop_add tendsto_const_nhds)
  refine hshift.congr' (eventually_gt_atTop 0 |>.mono fun s hs ↦ ?_)
  have h := hz_ge (by linarith : t ≤ s + t)
  dsimp only at h
  rwa [add_sub_cancel_right] at h

/-- If `x₀` is globally asymptotically stable in `Ω` and every point of `Ω` admits a global
forward ODE solution, then `Ω ⊆ ODE.regionOfAttraction f x₀`. -/
theorem subset_regionOfAttraction_of_isGloballyAsymptoticallyStableIn {f : E → E} {Ω : Set E}
    {x₀ : E} (hgas : IsGloballyAsymptoticallyStableIn f Ω x₀)
    (hex : ∀ x₁ ∈ Ω, ∃ x : ℝ → E, IsGlobalForwardODESol f univ x₁ x) :
    Ω ⊆ regionOfAttraction f x₀ := by
  intro x₁ hx₁
  rw [mem_regionOfAttraction_iff]
  refine ⟨hex x₁ hx₁, fun x hx ↦ ?_⟩
  have hx0 : IsGlobalForwardODESol f univ (x 0) x := by simpa [hx.apply_zero] using hx
  exact hgas.2.2 x hx0 (hx.apply_zero ▸ hx₁)

end RegionOfAttraction

/-! ### 2. Planar Jordan Curves and Interiors in `ℝ × ℝ` -/

section PlanarJordan

/-- Continuous `ℝ`-linear equivalence identifying `ℝ × ℝ` with `ℂ` via `(u, v) ↦ ⟨u, v⟩`. -/
noncomputable def prodComplexEquiv : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm

@[simp, grind =]
theorem prodComplexEquiv_apply (p : ℝ × ℝ) : prodComplexEquiv p = ⟨p.1, p.2⟩ := by
  unfold prodComplexEquiv
  apply Complex.ext <;> simp

@[simp, grind =]
theorem prodComplexEquiv_symm_apply (z : ℂ) : prodComplexEquiv.symm z = (z.re, z.im) := by
  unfold prodComplexEquiv
  simp

theorem prodComplexEquiv_zero : prodComplexEquiv (0 : ℝ × ℝ) = 0 := by
  apply Complex.ext <;> simp

theorem prodComplexEquiv_symm_zero : prodComplexEquiv.symm (0 : ℂ) = 0 := by
  unfold prodComplexEquiv
  simp

/-- A subset `Γ ⊆ ℝ × ℝ` is a **planar Jordan curve** if its image under `prodComplexEquiv` is a
Jordan curve in `ℂ`. -/
def IsPlanarJordanCurve (Γ : Set (ℝ × ℝ)) : Prop :=
  TauCeti.IsJordanCurve (prodComplexEquiv '' Γ)

theorem isPlanarJordanCurve_def (Γ : Set (ℝ × ℝ)) :
    IsPlanarJordanCurve Γ = TauCeti.IsJordanCurve (prodComplexEquiv '' Γ) := by
  unfold IsPlanarJordanCurve; rfl

@[grind =]
theorem isPlanarJordanCurve_iff {Γ : Set (ℝ × ℝ)} :
    IsPlanarJordanCurve Γ ↔ TauCeti.IsJordanCurve (prodComplexEquiv '' Γ) := by
  unfold IsPlanarJordanCurve; rfl

/-- The **bounded Jordan interior** of `Γ ⊆ ℝ × ℝ`, transported from `TauCeti.jordanInside`. -/
noncomputable def planarJordanInside (Γ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  prodComplexEquiv ⁻¹' TauCeti.jordanInside (prodComplexEquiv '' Γ)

/-- The **unbounded Jordan exterior** of `Γ ⊆ ℝ × ℝ`, transported from `TauCeti.jordanOutside`. -/
noncomputable def planarJordanOutside (Γ : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  prodComplexEquiv ⁻¹' TauCeti.jordanOutside (prodComplexEquiv '' Γ)

theorem planarJordanInside_def (Γ : Set (ℝ × ℝ)) :
    planarJordanInside Γ =
      prodComplexEquiv ⁻¹' TauCeti.jordanInside (prodComplexEquiv '' Γ) := by
  unfold planarJordanInside; rfl

theorem planarJordanOutside_def (Γ : Set (ℝ × ℝ)) :
    planarJordanOutside Γ =
      prodComplexEquiv ⁻¹' TauCeti.jordanOutside (prodComplexEquiv '' Γ) := by
  unfold planarJordanOutside; rfl

@[simp, grind =]
theorem mem_planarJordanInside_iff {Γ : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ planarJordanInside Γ ↔
      prodComplexEquiv p ∈ TauCeti.jordanInside (prodComplexEquiv '' Γ) := by
  unfold planarJordanInside; rfl

@[simp, grind =]
theorem mem_planarJordanOutside_iff {Γ : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ planarJordanOutside Γ ↔
      prodComplexEquiv p ∈ TauCeti.jordanOutside (prodComplexEquiv '' Γ) := by
  unfold planarJordanOutside; rfl

theorem disjoint_planarJordanInside_self (Γ : Set (ℝ × ℝ)) :
    Disjoint (planarJordanInside Γ) Γ :=
  Set.disjoint_left.mpr fun _ hp hpΓ ↦
    Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self _) hp (mem_image_of_mem _ hpΓ)

theorem disjoint_self_planarJordanOutside (Γ : Set (ℝ × ℝ)) :
    Disjoint Γ (planarJordanOutside Γ) :=
  Set.disjoint_left.mpr fun _ hpΓ hp ↦
    Set.disjoint_left.mp (TauCeti.disjoint_self_jordanOutside _) (mem_image_of_mem _ hpΓ) hp

theorem disjoint_planarJordanInside_planarJordanOutside (Γ : Set (ℝ × ℝ)) :
    Disjoint (planarJordanInside Γ) (planarJordanOutside Γ) :=
  Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside _) hp₁ hp₂

theorem planarJordanInside_union_self_union_planarJordanOutside (Γ : Set (ℝ × ℝ)) :
    planarJordanInside Γ ∪ Γ ∪ planarJordanOutside Γ = univ := by
  ext p
  simp only [mem_union, mem_planarJordanInside_iff, mem_planarJordanOutside_iff, mem_univ, iff_true]
  have h := TauCeti.jordanInside_union_self_union_jordanOutside (prodComplexEquiv '' Γ)
  have hp : prodComplexEquiv p ∈
      TauCeti.jordanInside (prodComplexEquiv '' Γ) ∪ (prodComplexEquiv '' Γ) ∪
        TauCeti.jordanOutside (prodComplexEquiv '' Γ) := by
    rw [h]; exact mem_univ _
  rcases hp with (h1 | h2) | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (prodComplexEquiv.injective.mem_set_image.mp h2))
  · exact Or.inr h3

namespace IsPlanarJordanCurve

theorem isOpen_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    IsOpen (planarJordanInside Γ) :=
  hΓ.isOpen_jordanInside.preimage prodComplexEquiv.continuous

theorem isConnected_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    IsConnected (planarJordanInside Γ) := by
  have himg : prodComplexEquiv.toHomeomorph ⁻¹' TauCeti.jordanInside (prodComplexEquiv '' Γ) =
      planarJordanInside Γ := rfl
  rw [← himg]
  exact prodComplexEquiv.toHomeomorph.isConnected_preimage.mpr hΓ.isConnected_jordanInside

theorem isBounded_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    Bornology.IsBounded (planarJordanInside Γ) := by
  have heq : planarJordanInside Γ =
      prodComplexEquiv.symm '' TauCeti.jordanInside (prodComplexEquiv '' Γ) := by
    ext p
    rw [mem_planarJordanInside_iff, mem_image]
    exact ⟨fun hp ↦ ⟨prodComplexEquiv p, hp, prodComplexEquiv.symm_apply_apply p⟩,
      fun ⟨z, hz, hzp⟩ ↦ hzp ▸ (prodComplexEquiv.apply_symm_apply z).symm ▸ hz⟩
  rw [heq]
  exact prodComplexEquiv.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
    hΓ.isBounded_jordanInside

theorem frontier_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    frontier (planarJordanInside Γ) = Γ := by
  have heq : frontier (planarJordanInside Γ) =
      prodComplexEquiv.toHomeomorph ⁻¹'
        frontier (TauCeti.jordanInside (prodComplexEquiv '' Γ)) :=
    (prodComplexEquiv.toHomeomorph.preimage_frontier _).symm
  rw [heq, hΓ.frontier_jordanInside]
  ext p
  simp

theorem closure_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    closure (planarJordanInside Γ) = planarJordanInside Γ ∪ Γ := by
  rw [closure_eq_interior_union_frontier, hΓ.isOpen_planarJordanInside.interior_eq,
    hΓ.frontier_planarJordanInside]

theorem isCompact_closure_planarJordanInside {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ) :
    IsCompact (closure (planarJordanInside Γ)) :=
  hΓ.isBounded_planarJordanInside.isCompact_closure

theorem forall_path_inter_nonempty {Γ : Set (ℝ × ℝ)} (hΓ : IsPlanarJordanCurve Γ)
    {p q : ℝ × ℝ} (hp : p ∈ planarJordanInside Γ) (hq : q ∈ planarJordanOutside Γ)
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hγa : γ a = p) (hγb : γ b = q) :
    ∃ t ∈ Icc a b, γ t ∈ Γ := by
  by_contra hnone
  push Not at hnone
  have hpΓ : p ∉ Γ := fun h ↦ hnone a ⟨le_rfl, hab⟩ (hγa ▸ h)
  have hqΓ : q ∉ Γ := fun h ↦ hnone b ⟨hab, le_rfl⟩ (hγb ▸ h)
  have hsep : TauCeti.JordanSeparates (prodComplexEquiv '' Γ)
      (prodComplexEquiv p) (prodComplexEquiv q) :=
    (TauCeti.jordanSeparates_iff).mpr (Or.inl ⟨hp, hq⟩)
  have hnot_joined := (hΓ.jordanSeparates_iff_not_joinedIn_compl
    (fun h ↦ hpΓ (prodComplexEquiv.injective.mem_set_image.mp h))
    (fun h ↦ hqΓ (prodComplexEquiv.injective.mem_set_image.mp h))).mp hsep
  have hline : ContinuousOn (fun s : unitInterval ↦ a + (b - a) * s.val) univ :=
    (continuous_const.add (continuous_const.mul continuous_subtypeVal)).continuousOn
  have hcomp : ContinuousOn (fun s : unitInterval ↦ γ (a + (b - a) * s.val)) univ :=
    hγ.comp hline fun s _ ↦
      ⟨by nlinarith [s.property.1, sub_nonneg.mpr hab],
        by nlinarith [s.property.2, sub_nonneg.mpr hab]⟩
  refine hnot_joined ⟨⟨⟨fun s : unitInterval ↦ prodComplexEquiv (γ (a + (b - a) * s.val)),
    continuousOn_univ.mp (prodComplexEquiv.continuous.comp_continuousOn hcomp)⟩,
    by simp [hγa], by simp [hγb]⟩, fun s hs ↦ ?_⟩
  obtain ⟨w, hwΓ, hw_eq⟩ := hs
  have hpt : γ (a + (b - a) * s.val) = w := prodComplexEquiv.injective hw_eq.symm
  exact hnone (a + (b - a) * s.val)
    ⟨by nlinarith [s.property.1, sub_nonneg.mpr hab],
      by nlinarith [s.property.2, sub_nonneg.mpr hab]⟩
    (hpt ▸ hwΓ)

end IsPlanarJordanCurve

end PlanarJordan

/-! ### 3. Periodic-Orbit Barriers and Lyapunov ROA Characterization -/

section PeriodicBarrierAndLyapunovROA

private lemma locallyLipschitzOn_of_contDiffOn_open {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ × ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : LocallyLipschitzOn U f := fun x hx ↦
  let ⟨K, V, hV, hK⟩ := (hf.contDiffAt (IsOpen.mem_nhds hU (x := x) hx)).exists_lipschitzOnWith
  ⟨K, V, nhdsWithin_le_nhds hV, hK⟩

private lemma periodicSol_shift_isSol {f : ℝ × ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) (s₀ : ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ γ (s₀ + r)) (f (γ (s₀ + t))) t := by
  have hd0 : HasDerivAt (fun r : ℝ ↦ s₀ + r) 1 t := (hasDerivAt_id' t).const_add s₀
  simpa only [one_smul, Function.comp_def] using (hγ (s₀ + t)).scomp t hd0

private lemma rev_sol_on_Icc {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} {x : ℝ → ℝ × ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ U)
    (hx_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t)) (Icc 0 T) t) :
    IsLocalForwardODESol (fun z ↦ -f z) U (x T) T (fun r ↦ x (T - r)) := by
  refine ⟨hT, by simp, fun r hr ↦ hx_mem (T - r) ⟨sub_nonneg.mpr hr.2, sub_le_self T hr.1⟩,
    fun r hr ↦ ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ T - u) (Icc 0 T) (Icc 0 T) :=
    fun _ hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
  have hd0 : HasDerivWithinAt (fun u : ℝ ↦ T - u) (-1) (Icc 0 T) r :=
    ((hasDerivAt_id' r).const_sub T).hasDerivWithinAt
  have hd := (hx_deriv (T - r) (hmaps hr)).scomp r hd0 hmaps
  simpa only [neg_one_smul, Function.comp_def] using hd

private lemma eqOn_periodic_of_mem_range {f : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hγU : ∀ t : ℝ, γ t ∈ U) {s₀ : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : IsGlobalForwardODESol f univ (γ s₀) x) :
    EqOn x (fun t ↦ γ (s₀ + t)) (Ici 0) := by
  have hlip : LocallyLipschitzOn U f := locallyLipschitzOn_of_contDiffOn_open hU hf
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  intro T hT
  let E_set : Set ℝ := {s ∈ Icc 0 T | x s = γ (s₀ + s)}
  have hE_closed : IsClosed E_set := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (x s, γ (s₀ + s))) (Icc 0 T) :=
      (hx.continuousOn.mono Icc_subset_Ici_self).prodMk
        ((hγ_cont.comp (continuous_const.add continuous_id)).continuousOn)
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_diagonal.preimage (continuous_fst.prodMk continuous_snd))
  have h0E : (0 : ℝ) ∈ E_set := ⟨⟨le_rfl, hT⟩, by simp [hx.apply_zero]⟩
  let sstar := sSup E_set
  have hs_mem : sstar ∈ E_set := hE_closed.csSup_mem ⟨0, h0E⟩ ⟨T, fun _ h ↦ h.1.2⟩
  rcases hs_mem.1.2.eq_or_lt with hT_eq | hlt
  · exact hT_eq ▸ hs_mem.2
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (γ (s₀ + sstar)) (hγU (s₀ + sstar))
    have hcont_x : ContinuousWithinAt (fun u : ℝ ↦ x (sstar + u)) (Ici 0) 0 := by
      have hmaps : MapsTo (fun u : ℝ ↦ sstar + u) (Ici 0) (Ici 0) :=
        fun u hu ↦ add_nonneg hs_mem.1.1 hu
      have hc1 : ContinuousWithinAt x (Ici 0) (sstar + 0) := by
        simpa only [add_zero] using hx.continuousOn sstar hs_mem.1.1
      have hc2 : ContinuousWithinAt (fun u : ℝ ↦ sstar + u) (Ici 0) 0 :=
        (continuous_const.add continuous_id).continuousWithinAt
      exact hc1.comp hc2 hmaps
    have hcont_γ : ContinuousWithinAt (fun u : ℝ ↦ γ (s₀ + sstar + u)) (Ici 0) 0 :=
      (hγ_cont.comp (continuous_const.add continuous_id)).continuousWithinAt
    obtain ⟨δ₁, hδ₁, hnear_x⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_x.tendsto (Metric.ball_mem_nhds _ hr))
    obtain ⟨δ₂, hδ₂, hnear_γ⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_γ.tendsto (Metric.ball_mem_nhds _ hr))
    let δ := min (min (δ₁ / 2) (δ₂ / 2)) (T - sstar)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (sub_pos.mpr hlt)
    have hsol_x : IsLocalForwardODESol f U (γ (s₀ + sstar)) δ (fun u : ℝ ↦ x (sstar + u)) := by
      refine ⟨hδ_pos.le, by simpa using hs_mem.2, fun u hu ↦ hball ?_, fun u hu ↦ ?_⟩
      · have hd1 : u ∈ Metric.ball (0 : ℝ) δ₁ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
          exact hu.2.trans_lt
            ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁)))
        simpa [hs_mem.2] using hnear_x ⟨hd1, hu.1⟩
      · have hmaps : MapsTo (fun v : ℝ ↦ sstar + v) (Icc 0 δ) (Ici 0) :=
          fun v hv ↦ add_nonneg hs_mem.1.1 hv.1
        have hd0 : HasDerivWithinAt (fun v : ℝ ↦ sstar + v) 1 (Icc 0 δ) u :=
          ((hasDerivAt_id' u).const_add sstar).hasDerivWithinAt
        have hd1 : HasDerivWithinAt x (f (x (sstar + u))) (Ici 0) (sstar + u) :=
          hx.hasDerivWithinAt (add_nonneg hs_mem.1.1 hu.1)
        simpa only [one_smul, Function.comp_def] using hd1.scomp u hd0 hmaps
    have hsol_γ :
        IsLocalForwardODESol f U (γ (s₀ + sstar)) δ (fun u : ℝ ↦ γ (s₀ + sstar + u)) := by
      refine ⟨hδ_pos.le, by simp, fun u _ ↦ hγU (s₀ + sstar + u), fun u _ ↦ ?_⟩
      simpa only [add_assoc] using (periodicSol_shift_isSol hγ (s₀ + sstar) u).hasDerivWithinAt
    have heq_loc := eqOn_Icc_of_locallyLipschitzOn hlip hsol_x hsol_γ
    have hmem_δ : sstar + δ ∈ E_set := by
      have hle_T : sstar + δ ≤ T := by
        linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (T - sstar)]
      refine ⟨⟨by linarith [hs_mem.1.1], hle_T⟩, ?_⟩
      have hpt := heq_loc ⟨hδ_pos.le, le_rfl⟩
      simpa only [add_assoc] using hpt
    have hle_sup : sstar + δ ≤ sSup E_set := le_csSup ⟨T, fun _ h ↦ h.1.2⟩ hmem_δ
    linarith

/-- **Planar Periodic-Orbit Positive Invariance Theorem**: if `f : ℝ × ℝ → ℝ × ℝ` is `C¹` on an
open set `U` containing the closure of the Jordan interior of a periodic `C¹` solution `γ` of `f`,
then `planarJordanInside (Set.range γ)` is positively invariant under `f`. -/
theorem isPositivelyInvariant_planarJordanInside_of_periodicSol {f : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hΓ : IsPlanarJordanCurve (Set.range γ))
    (hsubU : closure (planarJordanInside (Set.range γ)) ⊆ U) :
    IsPositivelyInvariant f (planarJordanInside (Set.range γ)) := by
  intro x hx hx0 T hT
  rw [hx.apply_zero] at hx0
  by_contra hnot
  let Ω := planarJordanInside (Set.range γ)
  let Γ := Set.range γ
  let S : Set ℝ := {t ∈ Icc 0 T | x t ∉ Ω}
  have hS_ne : S.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hnot⟩
  have hS_closed : IsClosed S :=
    (hx.continuousOn.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc hΓ.isOpen_planarJordanInside.isClosed_compl
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne ⟨0, fun _ hs ↦ hs.1.1⟩
  have htstar_pos : 0 < tstar := by
    rcases htstar_mem.1.1.eq_or_lt with h0 | hpos
    · exact False.elim (htstar_mem.2 (h0 ▸ hx0))
    · exact hpos
  have hbefore : ∀ t ∈ Ico 0 tstar, x t ∈ Ω := fun t ht ↦ by
    by_contra hnt
    exact not_le_of_gt ht.2 (csInf_le ⟨0, fun _ hs ↦ hs.1.1⟩
      ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, hnt⟩)
  have hxtstar_cl : x tstar ∈ closure Ω := by
    have htseq : Tendsto (fun n : ℕ ↦ tstar - tstar / (n + 2 : ℝ)) atTop (𝓝 tstar) := by
      have hdiv : Tendsto (fun n : ℕ ↦ tstar / (n + 2 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ x (tstar - tstar / (n + 2 : ℝ)), fun n ↦ ?_, ?_⟩
    · refine hbefore _ ⟨?_, ?_⟩
      · have h2 : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : tstar / (n + 2 : ℝ) ≤ tstar := div_le_self htstar_pos.le h2
        linarith
      · have : 0 < tstar / (n + 2 : ℝ) := by positivity
        linarith
    · refine ((hx.continuousOn tstar htstar_mem.1.1).tendsto.comp ?_)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htseq
        (Eventually.of_forall fun n ↦ ?_)
      have h2 : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : tstar / (n + 2 : ℝ) ≤ tstar := div_le_self htstar_pos.le h2
      simp only [mem_Ici]; linarith
  have hxtstar_Γ : x tstar ∈ Γ := by
    have hfr : x tstar ∈ frontier Ω := by
      change x tstar ∈ closure Ω \ interior Ω
      rw [hΓ.isOpen_planarJordanInside.interior_eq]
      exact ⟨hxtstar_cl, htstar_mem.2⟩
    rwa [hΓ.frontier_planarJordanInside] at hfr
  obtain ⟨s₀, hs₀⟩ := hxtstar_Γ
  have hU_mem : ∀ t ∈ Icc 0 tstar, x t ∈ U := fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact hsubU hxtstar_cl
    · exact hsubU (subset_closure (hbefore t ⟨ht.1, hlt⟩))
  have hlip : LocallyLipschitzOn U (fun z ↦ -f z) :=
    locallyLipschitzOn_of_contDiffOn_open hU hf.neg
  have hsol1 : IsLocalForwardODESol (fun z ↦ -f z) U (x tstar) tstar (fun r ↦ x (tstar - r)) :=
    rev_sol_on_Icc htstar_pos.le hU_mem
      (fun t ht ↦ ((hx.hasDerivWithinAt ht.1).mono Icc_subset_Ici_self))
  have hsol2 : IsLocalForwardODESol (fun z ↦ -f z) U (x tstar) tstar (fun r ↦ γ (s₀ - r)) := by
    refine ⟨htstar_pos.le, by simp [hs₀], fun r _ ↦
      hsubU (by rw [hΓ.closure_planarJordanInside]; exact Or.inr ⟨s₀ - r, rfl⟩), fun r _ ↦ ?_⟩
    have hd0 : HasDerivAt (fun u : ℝ ↦ s₀ - u) (-1) r := (hasDerivAt_id' r).const_sub s₀
    simpa only [neg_one_smul, Function.comp_def] using ((hγ (s₀ - r)).scomp r hd0).hasDerivWithinAt
  have heq := eqOn_Icc_of_locallyLipschitzOn hlip hsol1 hsol2
  have hx0_Γ : x 0 ∈ Γ := by
    have h0 := heq ⟨htstar_pos.le, le_rfl⟩
    simp only [sub_self] at h0
    exact ⟨s₀ - tstar, h0.symm⟩
  exact Set.disjoint_left.mp (disjoint_planarJordanInside_self Γ) hx0 hx0_Γ

/-- **Outer Exclusion Theorem**: if `Γ` is a planar Jordan curve traced by a `T`-periodic (`0 < T`)
`C¹` solution `γ` of `f` inside an open set `U ⊇ closure (planarJordanInside Γ)` where `f` is `C¹`,
and `xstar ∈ planarJordanInside Γ`, then `regionOfAttraction f xstar ⊆ planarJordanInside Γ` (no
trajectory starting on `Γ` or outside `Γ` can converge to `xstar`). -/
theorem regionOfAttraction_subset_planarJordanInside_of_periodicSol {f : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hΓ : IsPlanarJordanCurve (Set.range γ))
    (hsubU : closure (planarJordanInside (Set.range γ)) ⊆ U)
    {xstar : ℝ × ℝ} (hxstar : xstar ∈ planarJordanInside (Set.range γ)) :
    regionOfAttraction f xstar ⊆ planarJordanInside (Set.range γ) := by
  intro x₁ hx₁
  let Ω := planarJordanInside (Set.range γ)
  let Γ := Set.range γ
  obtain ⟨⟨x, hx⟩, hconv⟩ := hx₁
  have hconv_x := hconv x hx
  have hx0 : x 0 = x₁ := hx.apply_zero
  have hpart := planarJordanInside_union_self_union_planarJordanOutside Γ
  have hx1_mem : x₁ ∈ Ω ∪ Γ ∪ planarJordanOutside Γ := by rw [hpart]; exact mem_univ _
  rcases hx1_mem with (hin | hon) | hout
  · exact hin
  · obtain ⟨s₀, hs₀⟩ := hon
    have hγU : ∀ t : ℝ, γ t ∈ U := fun t ↦
      hsubU (by rw [hΓ.closure_planarJordanInside]; exact Or.inr ⟨t, rfl⟩)
    have heq : EqOn x (fun t ↦ γ (s₀ + t)) (Ici 0) :=
      eqOn_periodic_of_mem_range hU hf hγ hγU (hs₀ ▸ hx)
    have hperiod_seq : Tendsto (fun n : ℕ ↦ x ((n : ℝ) * T)) atTop (𝓝 x₁) := by
      have hconst : (fun n : ℕ ↦ x ((n : ℝ) * T)) = fun _ ↦ x₁ := by
        funext n
        have hper_shift : Function.Periodic (fun t ↦ γ (t + s₀)) T := hper.add_const s₀
        have hp : γ ((n : ℝ) * T + s₀) = x₁ := by
          simpa [nsmul_eq_mul, hs₀] using hper_shift.nsmul_eq n
        have hxt : x ((n : ℝ) * T) = γ (s₀ + (n : ℝ) * T) :=
          heq (mul_nonneg (Nat.cast_nonneg n) hT.le)
        rw [hxt, add_comm, hp]
      rw [hconst]
      exact tendsto_const_nhds
    have hx1_eq : x₁ = xstar := tendsto_nhds_unique hperiod_seq
      (hconv_x.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
    exact False.elim (Set.disjoint_left.mp (disjoint_planarJordanInside_self Γ)
      (hx1_eq ▸ hxstar) ⟨s₀, hs₀⟩)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΓ.isOpen_planarJordanInside xstar hxstar
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv_x r hr
    let T₂ := max N 1
    have hT₂_pos : 0 < T₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hxT₂ : x T₂ ∈ Ω := hball (hN T₂ (le_max_left _ _))
    have hrev_cont : ContinuousOn (fun u : ℝ ↦ x (T₂ - u)) (Icc 0 T₂) :=
      (hx.continuousOn.mono Icc_subset_Ici_self).comp
        (continuous_const.sub continuous_id).continuousOn
        fun _ hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_self T₂ hu.1⟩
    obtain ⟨tstar, htstar, hxtstar⟩ := hΓ.forall_path_inter_nonempty hxT₂ (hx0 ▸ hout)
      hT₂_pos.le hrev_cont (by simp) (by simp)
    let t₀ := T₂ - tstar
    have ht₀ : t₀ ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr htstar.2, sub_le_self T₂ htstar.1⟩
    obtain ⟨s₀, hs₀⟩ : x t₀ ∈ Γ := hxtstar
    have hx_shift : IsGlobalForwardODESol f univ (γ s₀) (fun s ↦ x (s + t₀)) := by
      simpa [hs₀] using hx.shift ht₀.1
    have hγU : ∀ t : ℝ, γ t ∈ U := fun t ↦
      hsubU (by rw [hΓ.closure_planarJordanInside]; exact Or.inr ⟨t, rfl⟩)
    have heq_glob := eqOn_periodic_of_mem_range hU hf hγ hγU hx_shift
    have hdt : 0 ≤ T₂ - t₀ := sub_nonneg.mpr ht₀.2
    have hxT₂_Γ : x T₂ ∈ Γ := by
      have hpt := heq_glob hdt
      dsimp only at hpt
      rw [sub_add_cancel] at hpt
      exact ⟨s₀ + (T₂ - t₀), hpt.symm⟩
    exact False.elim (Set.disjoint_left.mp (disjoint_planarJordanInside_self Γ) hxT₂ hxT₂_Γ)

/-- **Exact Lyapunov Characterization of the Region of Attraction Bounded by a Limit Cycle**:
suppose `f : ℝ × ℝ → ℝ × ℝ` is `C¹` on an open set `U` containing `closure (planarJordanInside Γ)`,
`Γ = Set.range γ` is a planar Jordan curve traced by a `T`-periodic (`0 < T`) `C¹` solution `γ`
of `f`, `xstar ∈ planarJordanInside Γ` is an equilibrium (`f xstar = 0`), and `V : ℝ × ℝ → ℝ` is a
`C¹` Lyapunov function on `U` with `V xstar = 0`, `0 < V z` on `planarJordanInside Γ \ {xstar}`,
`V z < c` on `planarJordanInside Γ`, `V z = c` on `Γ`, and strict descent `V' z (f z) < 0` on
`planarJordanInside Γ \ {xstar}`. Then `xstar` is locally asymptotically stable and
`ODE.regionOfAttraction f xstar = ODE.planarJordanInside Γ`. -/
theorem regionOfAttraction_eq_planarJordanInside_of_lyapunov {f : ℝ × ℝ → ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    {γ : ℝ → ℝ × ℝ} {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T)
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t)
    (hΓ : IsPlanarJordanCurve (Set.range γ))
    (hsubU : closure (planarJordanInside (Set.range γ)) ⊆ U)
    {xstar : ℝ × ℝ} (hxstar : xstar ∈ planarJordanInside (Set.range γ)) (hf0 : f xstar = 0)
    {V : ℝ × ℝ → ℝ} {V' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hV' : ∀ z ∈ U, HasFDerivAt V (V' z) z)
    (hVxstar : V xstar = 0)
    (hV_pos : ∀ z ∈ planarJordanInside (Set.range γ), z ≠ xstar → 0 < V z)
    (hV_lt : ∀ z ∈ planarJordanInside (Set.range γ), V z < c)
    (hV_bdry : ∀ z ∈ Set.range γ, V z = c)
    (hV_dec : ∀ z ∈ planarJordanInside (Set.range γ), z ≠ xstar → V' z (f z) < 0) :
    IsLocallyAsymptoticallyStable f xstar ∧
      regionOfAttraction f xstar = planarJordanInside (Set.range γ) := by
  let Ω := planarJordanInside (Set.range γ)
  let Γ := Set.range γ
  let K := closure Ω
  have hK_comp : IsCompact K := hΓ.isCompact_closure_planarJordanInside
  have hinv := isPositivelyInvariant_planarJordanInside_of_periodicSol hU hf hγ hΓ hsubU
  have hlip : LocallyLipschitzOn U f := locallyLipschitzOn_of_contDiffOn_open hU hf
  have hex_sol : ∀ x₁ ∈ Ω, ∃ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ x₁ x ∧
      (∀ t ≥ 0, x t ∈ Ω) ∧
      ∀ y : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ x₁ y → EqOn y x (Ici 0) := by
    intro x₁ hx₁
    obtain ⟨x, hxU, _, huniqU⟩ := existsUnique_globalForwardODESol_of_compact_trap hU hlip hK_comp
      hsubU (subset_closure hx₁) fun T' _ y hy t ht ↦ by
        by_contra hnotK
        have hnotΩ : y t ∉ Ω := fun h ↦ hnotK (subset_closure h)
        have hy0 : y 0 = x₁ := hy.apply_zero
        let S : Set ℝ := {s ∈ Icc 0 t | y s ∉ Ω}
        have hS_closed : IsClosed S :=
          (hy.continuousOn.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
            isClosed_Icc hΓ.isOpen_planarJordanInside.isClosed_compl
        have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
        let sstar := sInf S
        have hs_mem : sstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hnotΩ⟩ hS_bdd
        have hs_pos : 0 < sstar := by
          rcases hs_mem.1.1.eq_or_lt with h0 | hp
          · exact False.elim (hs_mem.2 (h0 ▸ hy0.symm ▸ hx₁))
          · exact hp
        have hbef : ∀ s ∈ Ico 0 sstar, y s ∈ Ω := fun s hs ↦ by
          by_contra hns
          exact not_le_of_gt hs.2 (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hs_mem.1.2⟩, hns⟩)
        have hys_cl : y sstar ∈ K := by
          have htseq : Tendsto (fun n : ℕ ↦ sstar - sstar / (n + 2 : ℝ)) atTop (𝓝 sstar) := by
            have hdiv : Tendsto (fun n : ℕ ↦ sstar / (n + 2 : ℝ)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
            simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
          refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ y (sstar - sstar / (n + 2 : ℝ)),
            fun n ↦ hbef _ ⟨by
              have h2 : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              linarith [div_le_self hs_pos.le h2], by
              have : 0 < sstar / (n + 2 : ℝ) := by positivity
              linarith⟩,
            (hy.continuousOn sstar ⟨hs_mem.1.1, hs_mem.1.2.trans ht.2⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htseq
                (Eventually.of_forall fun n ↦ ⟨by
                  have h2 : (1 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                  linarith [div_le_self hs_pos.le h2], by
                  have : 0 < sstar / (n + 2 : ℝ) := by positivity
                  linarith [hs_mem.1.2, ht.2]⟩))⟩
        have hys_Γ : y sstar ∈ Γ := by
          have hfr : y sstar ∈ frontier Ω := by
            change y sstar ∈ closure Ω \ interior Ω
            rw [hΓ.isOpen_planarJordanInside.interior_eq]
            exact ⟨hys_cl, hs_mem.2⟩
          rwa [hΓ.frontier_planarJordanInside] at hfr
        obtain ⟨u₀, hu₀⟩ := hys_Γ
        have hrev1 : IsLocalForwardODESol (fun z ↦ -f z) U (y sstar) sstar
            (fun r ↦ y (sstar - r)) :=
          rev_sol_on_Icc hs_pos.le
            (fun s hs ↦ hy.mem_domain ⟨hs.1, hs.2.trans (hs_mem.1.2.trans ht.2)⟩)
            (fun s hs ↦ (hy.hasDerivWithinAt ⟨hs.1, hs.2.trans (hs_mem.1.2.trans ht.2)⟩).mono
              (Icc_subset_Icc_right (hs_mem.1.2.trans ht.2)))
        have hmem_U : ∀ r : ℝ, γ (u₀ - r) ∈ U := fun r ↦
          hsubU (by rw [hΓ.closure_planarJordanInside]; exact Or.inr ⟨u₀ - r, rfl⟩)
        have hrev2 : IsLocalForwardODESol (fun z ↦ -f z) U (y sstar) sstar
            (fun r ↦ γ (u₀ - r)) := by
          refine ⟨hs_pos.le, by simp [hu₀], fun r _ ↦ hmem_U r, fun r _ ↦ ?_⟩
          have hd0 : HasDerivAt (fun u : ℝ ↦ u₀ - u) (-1) r := (hasDerivAt_id' r).const_sub u₀
          simpa only [neg_one_smul, Function.comp_def] using
            ((hγ (u₀ - r)).scomp r hd0).hasDerivWithinAt
        have heq_rev :=
          eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_of_contDiffOn_open hU hf.neg)
            hrev1 hrev2
        have hy0_Γ : y 0 ∈ Γ := by
          have h0 := heq_rev ⟨hs_pos.le, le_rfl⟩
          simp only [sub_self] at h0
          exact ⟨u₀ - sstar, h0.symm⟩
        exact Set.disjoint_left.mp (disjoint_planarJordanInside_self Γ)
          (hy0 ▸ hx₁) hy0_Γ
    have hx_univ : IsGlobalForwardODESol f univ x₁ x := hxU.mono_domain (subset_univ _)
    have hx_Ω : ∀ t ≥ 0, x t ∈ Ω := fun t ht ↦ hinv x (by simpa [hx_univ.apply_zero] using hx_univ)
      (hx_univ.apply_zero.symm ▸ hx₁) t ht
    refine ⟨x, hx_univ, hx_Ω, fun y hy ↦ ?_⟩
    have hy_Ω : ∀ t ≥ 0, y t ∈ Ω := fun t ht ↦ hinv y (by simpa [hy.apply_zero] using hy)
      (hy.apply_zero.symm ▸ hx₁) t ht
    have hy_U : IsGlobalForwardODESol f U x₁ y :=
      ⟨hy.apply_zero, fun t ht ↦ hsubU (subset_closure (hy_Ω t ht)),
        fun t ht ↦ hy.hasDerivWithinAt ht⟩
    exact huniqU y hy_U
  have hconv_Ω : ∀ x₁ ∈ Ω, ∀ x : ℝ → ℝ × ℝ, IsGlobalForwardODESol f univ x₁ x →
      Tendsto x atTop (𝓝 xstar) := by
    intro x₁ hx₁ x hx
    have hx_Ω : ∀ t ≥ 0, x t ∈ Ω := fun t ht ↦ hinv x (by simpa [hx.apply_zero] using hx)
      (hx.apply_zero.symm ▸ hx₁) t ht
    have hVx_anti : AntitoneOn (V ∘ x) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (ContinuousOn.comp (fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt)
          hx.continuousOn fun t ht ↦ hsubU (subset_closure (hx_Ω t ht))) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact ((hV' (x t) (hsubU (subset_closure (hx_Ω t ht.le)))).comp_hasDerivAt t
          (hx.hasDerivAt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd := HasDerivAt.deriv
          ((hV' (x t) (hsubU (subset_closure (hx_Ω t ht.le)))).comp_hasDerivAt t (hx.hasDerivAt ht))
        change deriv (V ∘ x) t ≤ 0
        rw [hd]
        by_cases hxt : x t = xstar
        · rw [hxt, hf0, map_zero]
        · exact (hV_dec (x t) (hx_Ω t ht.le) hxt).le
    have hV_bdd : BddBelow ((V ∘ x) '' Ici 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [Function.comp_def]
      by_cases h : x t = xstar
      · rw [h, hVxstar]
      · exact (hV_pos (x t) (hx_Ω t ht) h).le
    let L := sInf ((V ∘ x) '' Ici 0)
    have hV_tendsto : Tendsto (V ∘ x) atTop (𝓝 L) :=
      tendsto_order.mpr ⟨fun a ha ↦ (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          ha.trans_le (csInf_le hV_bdd ⟨t, ht, rfl⟩),
        fun b hb ↦ by
          obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
            (Nonempty.image _ ⟨0, le_rfl⟩) hb
          exact eventually_ge_atTop t₀ |>.mono fun t ht ↦
            (hVx_anti ht₀ (ht₀.trans ht) ht).trans_lt hlt⟩
    have hL_le_x1 : L ≤ V x₁ := by
      have h0 : (V ∘ x) 0 = V x₁ := by dsimp only [Function.comp_def]; rw [hx.apply_zero]
      have hmem0 : (V ∘ x) 0 ∈ (V ∘ x) '' Ici 0 := ⟨0, le_rfl, rfl⟩
      exact h0 ▸ csInf_le hV_bdd hmem0
    have hL_zero : L = 0 := by
      by_contra hL0
      have hL_pos : 0 < L := lt_of_le_of_ne
        (le_csInf (Nonempty.image _ ⟨0, le_rfl⟩) fun _ ⟨t, ht, h⟩ ↦ h ▸ by
          dsimp only [Function.comp_def]
          by_cases hxt : x t = xstar
          · rw [hxt, hVxstar]
          · exact (hV_pos (x t) (hx_Ω t ht) hxt).le)
        (Ne.symm hL0)
      obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ :=
        hK_comp.tendsto_subseq (fun n : ℕ ↦ subset_closure (hx_Ω n (Nat.cast_nonneg n)))
      have hy_U : y ∈ U := hsubU hyK
      have hVy_eq : V y = L := by
        have h1 : Tendsto (fun n : ℕ ↦ V (x (φ n))) atTop (𝓝 (V y)) :=
          (hV' y hy_U).continuousAt.tendsto.comp hφ_lim
        have h2 : Tendsto (fun n : ℕ ↦ V (x (φ n))) atTop (𝓝 L) :=
          hV_tendsto.comp (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        exact tendsto_nhds_unique h1 h2
      have hy_not_Γ : y ∉ Γ :=
        fun hyΓ ↦ by linarith [hV_bdry y hyΓ, hVy_eq, hL_le_x1, hV_lt x₁ hx₁]
      have hy_Ω : y ∈ Ω := by
        have hy_union : y ∈ Ω ∪ Γ := by rwa [← hΓ.closure_planarJordanInside]
        exact hy_union.resolve_right hy_not_Γ
      have hy_ne : y ≠ xstar := fun heq ↦ by linarith [heq ▸ hVy_eq, hVxstar, hL_pos]
      obtain ⟨z, hz_sol, hz_Ω, _⟩ := hex_sol y hy_Ω
      have hVz_deriv : HasDerivWithinAt (V ∘ z) (V' y (f y)) (Ici 0) 0 := by
        have h0 : z 0 = y := hz_sol.apply_zero
        simpa [h0] using
          (hV' (z 0) (hsubU (subset_closure (hz_Ω 0 le_rfl)))).comp_hasDerivWithinAt 0
            (hz_sol.hasDerivWithinAt le_rfl)
      have hVz_neg : V' y (f y) < 0 := hV_dec y hy_Ω hy_ne
      have hslope : Tendsto (fun t : ℝ ↦ (V (z t) - V y) / t) (𝓝[>] 0) (𝓝 (V' y (f y))) := by
        have h0 := hasDerivWithinAt_iff_tendsto_slope.mp hVz_deriv
        have h0' : Tendsto (fun t : ℝ ↦ (V (z t) - V y) / t) (𝓝[Ici 0 \ {0}] 0)
            (𝓝 (V' y (f y))) := by
          refine h0.congr fun t ↦ ?_
          simp [slope_def_field, hz_sol.apply_zero]
        exact h0'.mono_left (nhdsWithin_mono 0 fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ⟨ht.le, ht.ne'⟩)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp
        (hslope (Iio_mem_nhds hVz_neg))
      have hV_z_half : V (z (δ / 2)) < L := by
        have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Ioi (0 : ℝ) := by
          refine ⟨?_, half_pos hδ_pos⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
          exact half_lt_self hδ_pos
        have hq : (V (z (δ / 2)) - V y) / (δ / 2) < 0 := hδ_lt hmem
        have hpos : 0 < δ / 2 := half_pos hδ_pos
        have hnum : V (z (δ / 2)) - V y < 0 := by
          have h1 := (div_lt_iff₀ hpos).mp hq
          linarith
        linarith [hVy_eq]
      obtain ⟨Kf, hKf⟩ := (hlip.mono hsubU).exists_lipschitzOnWith_of_compact hK_comp
      let Kf1 : ℝ := (Kf : ℝ) + 1
      have hKf1_pos : 0 < Kf1 := by dsimp [Kf1]; positivity
      have hgron : ∀ n : ℕ, ‖x ((φ n : ℝ) + δ / 2) - z (δ / 2)‖ ≤
          ‖x (φ n) - y‖ * Real.exp (Kf1 * (δ / 2)) := by
        intro n
        have hdiff_bound : ∀ s ∈ Icc 0 (δ / 2),
            ‖f (x ((φ n : ℝ) + s)) - f (z s)‖ ≤ Kf1 * ‖x ((φ n : ℝ) + s) - z s‖ := by
          intro s hs
          have hmem1 : x ((φ n : ℝ) + s) ∈ K :=
            subset_closure (hx_Ω _ (add_nonneg (Nat.cast_nonneg _) hs.1))
          have hmem2 : z s ∈ K := subset_closure (hz_Ω s hs.1)
          have hlip_s : ‖f (x ((φ n : ℝ) + s)) - f (z s)‖ ≤
              (Kf : ℝ) * ‖x ((φ n : ℝ) + s) - z s‖ := by
            simpa only [dist_eq_norm] using hKf.dist_le_mul _ hmem1 _ hmem2
          have hnonneg : 0 ≤ ‖x ((φ n : ℝ) + s) - z s‖ := norm_nonneg _
          dsimp [Kf1]
          linarith
        have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
          (f := fun s ↦ x ((φ n : ℝ) + s) - z s)
          (f' := fun s ↦ f (x ((φ n : ℝ) + s)) - f (z s))
          (δ := ‖x (φ n) - y‖) (K := Kf1) (ε := 0) (a := 0) (b := δ / 2)
          (((hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn
            fun s (hs : s ∈ Icc 0 (δ / 2)) ↦ add_nonneg (Nat.cast_nonneg _) hs.1).sub
            (hz_sol.continuousOn.mono Icc_subset_Ici_self)))
          (fun s (hs : s ∈ Ico 0 (δ / 2)) ↦ by
            have h1 : HasDerivWithinAt (fun u : ℝ ↦ x ((φ n : ℝ) + u))
                (f (x ((φ n : ℝ) + s))) (Ici s) s := by
              have hmaps : MapsTo (fun u : ℝ ↦ (φ n : ℝ) + u) (Ici s) (Ici 0) :=
                fun u hu ↦ add_nonneg (Nat.cast_nonneg _) (hs.1.trans hu)
              have hd0 : HasDerivWithinAt (fun u : ℝ ↦ (φ n : ℝ) + u) 1 (Ici s) s :=
                ((hasDerivAt_id' s).const_add (φ n : ℝ)).hasDerivWithinAt
              simpa only [one_smul, Function.comp_def] using
                (hx.hasDerivWithinAt (add_nonneg (Nat.cast_nonneg _) hs.1)).scomp s hd0 hmaps
            have h2 : HasDerivWithinAt z (f (z s)) (Ici s) s :=
              hz_sol.hasDerivWithinAt_Ici hs.1
            exact h1.sub h2)
          (by simp [hz_sol.apply_zero])
          (fun s (hs : s ∈ Ico 0 (δ / 2)) ↦ by
            simpa only [add_zero] using hdiff_bound s ⟨hs.1, hs.2.le⟩)
          (δ / 2) ⟨(half_pos hδ_pos).le, le_rfl⟩
        simpa [gronwallBound, hKf1_pos.ne', mul_comm Kf1] using hgb
      have hconv_z : Tendsto (fun n : ℕ ↦ x ((φ n : ℝ) + δ / 2)) atTop (𝓝 (z (δ / 2))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) hgron ?_
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hφ_lim).mul_const
          (Real.exp (Kf1 * (δ / 2)))
      have hVz_lim : Tendsto (fun n : ℕ ↦ V (x ((φ n : ℝ) + δ / 2))) atTop
          (𝓝 (V (z (δ / 2)))) :=
        (hV' (z (δ / 2))
          (hsubU (subset_closure (hz_Ω _ (half_pos hδ_pos).le)))).continuousAt.tendsto.comp hconv_z
      obtain ⟨N₀, hN₀⟩ := (hVz_lim.eventually (Iio_mem_nhds hV_z_half)).exists
      have hL_le : L ≤ V (x ((φ N₀ : ℝ) + δ / 2)) :=
        csInf_le hV_bdd
          ⟨(φ N₀ : ℝ) + δ / 2, add_nonneg (Nat.cast_nonneg _) (half_pos hδ_pos).le, rfl⟩
      linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot_ev
    push Not at hnot_ev
    choose tseq htseq_ge htseq_dist using hnot_ev
    obtain ⟨w, hwK, ψ, hψ_mono, hψ_lim⟩ :=
      hK_comp.tendsto_subseq (fun n : ℕ ↦ subset_closure (hx_Ω (tseq n)
        (le_trans (Nat.cast_nonneg n) (htseq_ge n))))
    have hw_U : w ∈ U := hsubU hwK
    have hVw : V w = 0 := by
      have h1 : Tendsto (fun n : ℕ ↦ V (x (tseq (ψ n)))) atTop (𝓝 (V w)) :=
        (hV' w hw_U).continuousAt.tendsto.comp hψ_lim
      have h2 : Tendsto (fun n : ℕ ↦ V (x (tseq (ψ n)))) atTop (𝓝 0) := by
        rw [← hL_zero]
        refine hV_tendsto.comp (Filter.tendsto_atTop.mpr fun B ↦ ?_)
        obtain ⟨M, hM⟩ := (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).eventually
          (eventually_ge_atTop B) |>.exists
        refine Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩
        have h1' : B ≤ (ψ M : ℝ) := hM
        have h2' : (ψ M : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.mpr (hψ_mono.monotone hn)
        exact le_trans (h1'.trans h2') (htseq_ge (ψ n))
      exact tendsto_nhds_unique h1 h2
    have hw_not_Γ : w ∉ Γ := fun hwΓ ↦ by linarith [hV_bdry w hwΓ, hVw, hc]
    have hw_Ω : w ∈ Ω := by
      have hw_union : w ∈ Ω ∪ Γ := by rwa [← hΓ.closure_planarJordanInside]
      exact hw_union.resolve_right hw_not_Γ
    have hw_eq : w = xstar := by
      by_contra hne
      linarith [hV_pos w hw_Ω hne, hVw]
    have hdist_lim : Tendsto (fun n : ℕ ↦ dist (x (tseq (ψ n))) xstar) atTop (𝓝 0) := by
      rw [← hw_eq]
      exact tendsto_iff_dist_tendsto_zero.mp hψ_lim
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hdist_lim ε hε)
    have h1 := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
    linarith [htseq_dist (ψ M)]
  have hgas : IsGloballyAsymptoticallyStableIn f Ω xstar := by
    refine ⟨hxstar, ⟨hf0, fun ε hε ↦ ?_⟩, fun x hx hx0 ↦ hconv_Ω (x 0) hx0 x hx⟩
    obtain ⟨r₀, hr₀, hball_Ω⟩ := Metric.isOpen_iff.mp hΓ.isOpen_planarJordanInside xstar hxstar
    let r₁ := min (ε / 2) (r₀ / 2)
    have hr₁ : 0 < r₁ := lt_min (half_pos hε) (half_pos hr₀)
    have hsphere_comp : IsCompact (Metric.sphere xstar r₁) := isCompact_sphere xstar r₁
    have hsphere_sub : Metric.sphere xstar r₁ ⊆ Ω := fun z hz ↦
      hball_Ω ((Metric.mem_sphere.mp hz).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
    have hsphere_ne : (Metric.sphere xstar r₁).Nonempty :=
      NormedSpace.sphere_nonempty.mpr hr₁.le
    obtain ⟨m_pt, hm_mem, hm_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne
      (fun z hz ↦ (hV' z (hsubU (subset_closure (hsphere_sub hz)))).continuousAt.continuousWithinAt)
    have hm_pos : V xstar < V m_pt := by
      rw [hVxstar]
      exact hV_pos m_pt (hsphere_sub hm_mem) fun heq ↦ by
        have hd := Metric.mem_sphere.mp hm_mem
        rw [heq, dist_self] at hd
        linarith
    obtain ⟨δ₀, hδ₀, hV_small⟩ := Metric.eventually_nhds_iff.mp
      ((hV' xstar (hsubU (subset_closure hxstar))).continuousAt.tendsto.eventually
        (Iio_mem_nhds hm_pos))
    refine ⟨min δ₀ r₁, lt_min hδ₀ hr₁, fun T' _ y hy hinit t ht ↦ ?_⟩
    by_contra hfar
    push Not at hfar
    have hlt_r₁ : dist (y 0) xstar < r₁ := by
      rw [dist_eq_norm]
      exact hinit.trans_le (min_le_right _ _)
    have hge_r₁ : r₁ ≤ dist (y t) xstar :=
      ((min_le_left _ _).trans (half_le_self hε.le)).trans hfar
    have hdist_cont : ContinuousOn (fun u : ℝ ↦ dist (y u) xstar) (Icc 0 t) :=
      continuous_dist.comp_continuousOn
        ((hy.continuousOn.mono (Icc_subset_Icc_right ht.2)).prodMk continuousOn_const)
    let Hset : Set ℝ := {u ∈ Icc 0 t | r₁ ≤ dist (y u) xstar}
    have hH_closed : IsClosed Hset :=
      hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hH_bdd : BddBelow Hset := ⟨0, fun _ h ↦ h.1.1⟩
    let sstar := sInf Hset
    have hsstar_mem : sstar ∈ Hset := hH_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hge_r₁⟩ hH_bdd
    have hsstar_pos : 0 < sstar := by
      rcases hsstar_mem.1.1.eq_or_lt with h0 | hp
      · rw [← h0] at hsstar_mem; linarith [hsstar_mem.2]
      · exact hp
    have hsstar_eq : dist (y sstar) xstar = r₁ := by
      refine le_antisymm ?_ hsstar_mem.2
      by_contra hgt
      push Not at hgt
      obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hdist_cont sstar hsstar_mem.1).tendsto (Ioi_mem_nhds hgt))
      let u₁ := max 0 (sstar - δ₁ / 2)
      have hu₁_lt : u₁ < sstar := max_lt hsstar_pos (by linarith)
      have hu₁_mem : u₁ ∈ Icc 0 t := ⟨le_max_left _ _, hu₁_lt.le.trans hsstar_mem.1.2⟩
      have hu₁_dist : u₁ ∈ Metric.ball sstar δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu₁_lt.le)]
        have : sstar - δ₁ / 2 ≤ u₁ := le_max_right _ _
        linarith
      have hgt_r₁ : r₁ < dist (y u₁) xstar := hnear ⟨hu₁_dist, hu₁_mem⟩
      exact not_le_of_gt hu₁_lt (csInf_le hH_bdd ⟨hu₁_mem, hgt_r₁.le⟩)
    have hy_in_Ω : ∀ u ∈ Icc 0 sstar, y u ∈ Ω := fun u hu ↦ by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hsphere_sub (Metric.mem_sphere.mpr hsstar_eq)
      · have hlt_u : dist (y u) xstar < r₁ := by
          by_contra hge
          exact not_le_of_gt hlt
            (csInf_le hH_bdd ⟨⟨hu.1, (le_of_lt hlt).trans hsstar_mem.1.2⟩, not_lt.mp hge⟩)
        exact hball_Ω (hlt_u.trans ((min_le_right _ _).trans_lt (half_lt_self hr₀)))
    have hsstar_le_T' : sstar ≤ T' := hsstar_mem.1.2.trans ht.2
    have hVy_anti : AntitoneOn (V ∘ y) (Icc 0 sstar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 sstar)
        (ContinuousOn.comp (fun z hz ↦ (hV' z hz).continuousAt.continuousWithinAt)
          (hy.continuousOn.mono (Icc_subset_Icc_right hsstar_le_T'))
          fun u hu ↦ hsubU (subset_closure (hy_in_Ω u hu))) ?_ ?_
      · intro u hu
        rw [interior_Icc] at hu
        have hu_icc := Ioo_subset_Icc_self hu
        have huU : y u ∈ U := hsubU (subset_closure (hy_in_Ω u hu_icc))
        have hyu_d : HasDerivAt y (f (y u)) u :=
          hy.hasDerivAt ⟨hu.1, lt_of_lt_of_le hu.2 hsstar_le_T'⟩
        exact ((hV' (y u) huU).comp_hasDerivAt u hyu_d).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_mem := Ioo_subset_Icc_self hu
        have hd := HasDerivAt.deriv
          ((hV' (y u) (hsubU (subset_closure (hy_in_Ω u hu_mem)))).comp_hasDerivAt u
            (hy.hasDerivAt ⟨hu.1, lt_of_lt_of_le hu.2 hsstar_le_T'⟩))
        change deriv (V ∘ y) u ≤ 0
        rw [hd]
        by_cases hyu : y u = xstar
        · rw [hyu, hf0, map_zero]
        · exact (hV_dec (y u) (hy_in_Ω u hu_mem) hyu).le
    have hV_sstar_le : V (y sstar) ≤ V (y 0) :=
      hVy_anti ⟨le_rfl, hsstar_pos.le⟩ ⟨hsstar_pos.le, le_rfl⟩ hsstar_pos.le
    have hV0_lt : V (y 0) < V m_pt := by
      have : dist (y 0) xstar < δ₀ := by
        rw [dist_eq_norm]; exact hinit.trans_le (min_le_left _ _)
      exact hV_small this
    have hm_le : V m_pt ≤ V (y sstar) := hm_min (Metric.mem_sphere.mpr hsstar_eq)
    linarith
  refine ⟨hgas.isLocallyAsymptoticallyStable (hΓ.isOpen_planarJordanInside.mem_nhds hxstar), ?_⟩
  refine Subset.antisymm
    (regionOfAttraction_subset_planarJordanInside_of_periodicSol hU hf hT hper hγ hΓ hsubU hxstar)
    fun x₁ hx₁ ↦ ?_
  obtain ⟨x, hx, _, _⟩ := hex_sol x₁ hx₁
  rw [mem_regionOfAttraction_iff]
  exact ⟨⟨x, hx⟩, fun y hy ↦ hconv_Ω x₁ hx₁ y hy⟩

end PeriodicBarrierAndLyapunovROA

/-! ### 4. Active Subcritical Hopf and Concentric-Orbit Sharpness Witnesses -/

section Witnesses

/-- Standard subcritical planar Stuart–Landau vector field
$f(x, y) = (-x(1 - (x^2 + y^2)) - y,\ -y(1 - (x^2 + y^2)) + x)$ with stable focus at $(0, 0)$ and
unstable unit-circle limit cycle $\Gamma = S^1$. -/
def stuartLandauSubcritical (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * (1 - (p.1 ^ 2 + p.2 ^ 2)) - p.2, -p.2 * (1 - (p.1 ^ 2 + p.2 ^ 2)) + p.1)

theorem stuartLandauSubcritical_def (p : ℝ × ℝ) :
    stuartLandauSubcritical p =
      (-p.1 * (1 - (p.1 ^ 2 + p.2 ^ 2)) - p.2, -p.2 * (1 - (p.1 ^ 2 + p.2 ^ 2)) + p.1) := by
  unfold stuartLandauSubcritical; rfl

@[simp, grind =]
theorem stuartLandauSubcritical_apply (u v : ℝ) :
    stuartLandauSubcritical (u, v) =
      (-u * (1 - (u ^ 2 + v ^ 2)) - v, -v * (1 - (u ^ 2 + v ^ 2)) + u) := by
  unfold stuartLandauSubcritical; rfl

private lemma unitCircle_isPlanarJordanCurve_and_inside :
    let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    IsPlanarJordanCurve (Set.range γ) ∧
      planarJordanInside (Set.range γ) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
  intro γ
  have hrange : prodComplexEquiv '' Set.range γ = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_image, mem_range, exists_exists_eq_and, prodComplexEquiv_apply,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      rw [Complex.norm_def, Complex.normSq_mk]
      dsimp only [γ]
      rw [← sq, ← sq, Real.cos_sq_add_sin_sq t, Real.sqrt_one]
    · intro hz
      refine ⟨Complex.arg z, ?_⟩
      have hre : Real.cos (Complex.arg z) = z.re := by
        simpa [hz] using Complex.cos_arg (x := z) (by intro h0; subst h0; simp at hz)
      have him : Real.sin (Complex.arg z) = z.im := by
        simpa [hz] using Complex.sin_arg z
      apply Complex.ext <;> simp [γ, hre, him]
  have hΓ : IsPlanarJordanCurve (Set.range γ) := by
    rw [isPlanarJordanCurve_def, hrange]
    exact TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one
  refine ⟨hΓ, ?_⟩
  ext p
  rw [mem_planarJordanInside_iff, hrange, TauCeti.jordanInside_sphere (0 : ℂ) zero_le_one,
    mem_ball_zero_iff, Complex.norm_def, Complex.normSq_mk, prodComplexEquiv_apply, mem_ofPred_eq]
  simp only [← sq]
  constructor
  · intro h
    have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))
    nlinarith [Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]
  · intro h
    calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2)) h
      _ = 1 := Real.sqrt_one

private lemma normSq_fderiv (z : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    refine (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [nsmul_eq_mul]
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2)
      ((2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
    refine (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [nsmul_eq_mul]
  exact h1.add h2

/-- **Active ROA witness**: for `ODE.stuartLandauSubcritical`, the unit circle traced by
`t ↦ (Real.cos t, Real.sin t)` has Jordan interior `{p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}`,
`(0, 0)` is locally asymptotically stable, and
`ODE.regionOfAttraction stuartLandauSubcritical (0, 0) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1}`. -/
theorem stuartLandauSubcritical_roa_eq_ball :
    let γ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    IsPlanarJordanCurve (Set.range γ) ∧
      planarJordanInside (Set.range γ) = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} ∧
      IsLocallyAsymptoticallyStable stuartLandauSubcritical (0 : ℝ × ℝ) ∧
      regionOfAttraction stuartLandauSubcritical (0 : ℝ × ℝ) =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
  intro γ
  obtain ⟨hΓ, hins⟩ := unitCircle_isPlanarJordanCurve_and_inside
  have hf_c1 : ContDiffOn ℝ 1 stuartLandauSubcritical univ := by
    unfold stuartLandauSubcritical
    refine ContDiffOn.prodMk ?_ ?_ <;> fun_prop
  have hγ : ∀ t : ℝ, HasDerivAt γ (stuartLandauSubcritical (γ t)) t := fun t ↦ by
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq t
    have hraw : HasDerivAt γ (-Real.sin t, Real.cos t) t :=
      (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
    refine hraw.congr_deriv ?_
    ext <;> simp [γ, stuartLandauSubcritical, hsc]
  have h0_mem : (0 : ℝ × ℝ) ∈ planarJordanInside (Set.range γ) := by
    rw [hins]; exact show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 < 1 by norm_num
  have h0_eq : stuartLandauSubcritical (0 : ℝ × ℝ) = 0 := by
    simp [stuartLandauSubcritical]
  have hres := regionOfAttraction_eq_planarJordanInside_of_lyapunov
    (U := univ) isOpen_univ hf_c1 (T := 2 * Real.pi) (by positivity)
    (fun t ↦ by simp [γ, Real.cos_add_two_pi, Real.sin_add_two_pi]) hγ hΓ (subset_univ _)
    h0_mem h0_eq
    (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
    (V' := fun z ↦ (2 * z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c := 1) zero_lt_one (fun z _ ↦ normSq_fderiv z) (by simp)
    (fun z hz hne ↦ by
      rw [hins, mem_ofPred_eq] at hz
      by_contra hle; push Not at hle
      have hsq1 : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
      have hsq2 : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
      have hz1 : z.1 = 0 := sq_eq_zero_iff.mp (by linarith)
      have hz2 : z.2 = 0 := sq_eq_zero_iff.mp (by linarith)
      exact hne (Prod.ext hz1 hz2))
    (fun z hz ↦ by rw [hins, mem_ofPred_eq] at hz; exact hz)
    (by rintro _ ⟨t, rfl⟩; dsimp [γ]; simpa [sq] using Real.cos_sq_add_sin_sq t)
    (fun z hz hne ↦ by
      rw [hins, mem_ofPred_eq] at hz
      have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
        by_contra hle; push Not at hle
        have hsq1 : 0 ≤ z.1 ^ 2 := sq_nonneg z.1
        have hsq2 : 0 ≤ z.2 ^ 2 := sq_nonneg z.2
        exact hne (Prod.ext (sq_eq_zero_iff.mp (by linarith)) (sq_eq_zero_iff.mp (by linarith)))
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, stuartLandauSubcritical]
      have hid : 2 * z.1 * (-z.1 * (1 - (z.1 ^ 2 + z.2 ^ 2)) - z.2) +
          2 * z.2 * (-z.2 * (1 - (z.1 ^ 2 + z.2 ^ 2)) + z.1) =
          -2 * (z.1 ^ 2 + z.2 ^ 2) * (1 - (z.1 ^ 2 + z.2 ^ 2)) := by ring
      rw [hid]
      nlinarith)
  exact ⟨hΓ, hins, hres.1, hins ▸ hres.2⟩

/-- **Sharpness counterexample (inner periodic orbit obstruction)**: for the concentric-orbit field
$g(u, v) = (-u(1 - u^2 - v^2)(4 - u^2 - v^2) - v,\ -v(1 - u^2 - v^2)(4 - u^2 - v^2) + u)$, the outer
circle $\Gamma_2$ of radius $2$ is a periodic orbit enclosing the inner periodic orbit $\Gamma_1$
of radius $1$, so $(1, 0) \in \mathrm{int}(\Gamma_2) \setminus \mathcal{A}_g(0, 0)$ and
$\mathcal{A}_g(0, 0) \neq \mathrm{int}(\Gamma_2)$. -/
theorem regionOfAttraction_ne_planarJordanInside_of_outer_orbit :
    let g : ℝ × ℝ → ℝ × ℝ := fun p ↦
      (-p.1 * (1 - (p.1 ^ 2 + p.2 ^ 2)) * (4 - (p.1 ^ 2 + p.2 ^ 2)) - p.2,
       -p.2 * (1 - (p.1 ^ 2 + p.2 ^ 2)) * (4 - (p.1 ^ 2 + p.2 ^ 2)) + p.1)
    let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (2 * Real.cos t, 2 * Real.sin t)
    IsPlanarJordanCurve (Set.range γ₂) ∧
      (∀ t : ℝ, HasDerivAt γ₂ (g (γ₂ t)) t) ∧
      (1, 0) ∈ planarJordanInside (Set.range γ₂) ∧
      (1, 0) ∉ regionOfAttraction g (0 : ℝ × ℝ) := by
  intro g γ₂
  have hrange : prodComplexEquiv '' Set.range γ₂ = Metric.sphere (0 : ℂ) 2 := by
    ext z
    simp only [mem_image, mem_range, exists_exists_eq_and, prodComplexEquiv_apply,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      rw [Complex.norm_def, Complex.normSq_mk]
      dsimp only [γ₂]
      have hsc :
          (2 * Real.cos t) * (2 * Real.cos t) + (2 * Real.sin t) * (2 * Real.sin t) = 4 := by
        have h1 : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
          simpa [sq] using Real.cos_sq_add_sin_sq t
        linarith
      rw [hsc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · intro hz
      refine ⟨Complex.arg z, ?_⟩
      have hre : 2 * Real.cos (Complex.arg z) = z.re := by
        have hc := Complex.cos_arg (x := z) (by intro h0; subst h0; simp at hz)
        rw [hz] at hc
        linarith
      have him : 2 * Real.sin (Complex.arg z) = z.im := by
        have hs := Complex.sin_arg z
        rw [hz] at hs
        linarith
      apply Complex.ext <;> simp [γ₂, hre, him]
  have hΓ₂ : IsPlanarJordanCurve (Set.range γ₂) := by
    rw [isPlanarJordanCurve_def, hrange]
    exact TauCeti.isJordanCurve_sphere (0 : ℂ) (by norm_num)
  refine ⟨hΓ₂, fun t ↦ ?_, ?_, ?_⟩
  · have hsc : (2 * Real.cos t) ^ 2 + (2 * Real.sin t) ^ 2 = 4 := by
      have := Real.cos_sq_add_sin_sq t
      nlinarith [show Real.cos t ^ 2 + Real.sin t ^ 2 = 1 by simpa [sq] using this]
    have hraw : HasDerivAt γ₂ (2 * -Real.sin t, 2 * Real.cos t) t :=
      ((Real.hasDerivAt_cos t).const_mul 2).prodMk ((Real.hasDerivAt_sin t).const_mul 2)
    refine hraw.congr_deriv ?_
    ext <;> simp [γ₂, g, hsc]
  · rw [mem_planarJordanInside_iff, hrange, TauCeti.jordanInside_sphere (0 : ℂ) (by norm_num),
      mem_ball_zero_iff, Complex.norm_def, Complex.normSq_mk, prodComplexEquiv_apply]
    simp
  · intro hmem
    rw [mem_regionOfAttraction_iff] at hmem
    let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (Real.cos t, Real.sin t)
    have hγ₁_sol : IsGlobalForwardODESol g univ (1, 0) γ₁ := by
      refine ⟨by simp [γ₁], fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq t
      have hraw : HasDerivAt γ₁ (-Real.sin t, Real.cos t) t :=
        (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
      refine (hraw.congr_deriv ?_).hasDerivWithinAt
      ext <;> simp [γ₁, g, hsc]
    have hconv := hmem.2 γ₁ hγ₁_sol
    have hper : Tendsto (fun n : ℕ ↦ γ₁ ((n : ℝ) * (2 * Real.pi))) atTop (𝓝 (0 : ℝ × ℝ)) :=
      hconv.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    have hconst : (fun n : ℕ ↦ γ₁ ((n : ℝ) * (2 * Real.pi))) = fun _ ↦ (1, 0) := by
      ext n
      · dsimp only [γ₁]
        simp
      · dsimp only [γ₁]
        have hsin := Real.sin_nat_mul_pi (2 * n)
        push_cast at hsin
        have hrew : (n : ℝ) * (2 * Real.pi) = 2 * (n : ℝ) * Real.pi := by ring
        rw [hrew]
        exact hsin
    rw [hconst] at hper
    have heq : ((1, 0) : ℝ × ℝ) = (0, 0) := tendsto_const_nhds_iff.mp hper
    norm_num at heq

end Witnesses

end ODE
