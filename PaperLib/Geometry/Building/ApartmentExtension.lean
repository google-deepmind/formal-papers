module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.RichardsonSpringer
public import PaperLib.Geometry.Building.GateProjection

/-!
# Apartment Extension, Gallery Fellow-Traveller Transfer, Building Automorphisms, and Lattices

Let `cs : CoxeterSystem M W` be a Coxeter system with simple reflections indexed by `B`, and let
`δ : C → C → W` be a Weyl-distance building of type `(W, S)` on a chamber set `C`
(`cs.IsWeylBuilding δ`). Building on `PaperLib.Geometry.Building.GateProjection` and
`PaperLib.AlgebraicGeometry.SphericalFlagVariety.RichardsonSpringer`, this module establishes
four foundational pillars of combinatorial building theory:

1. **Abramenko–Brown Apartment Extension Theorem**: every partial Weyl isometry `α : A₀ → C`
   (`A₀ ⊆ W`) extends one simple step at a time (`exists_isWeylIsometryOn_insert_mul_simple`) and,
   via Zorn's Lemma on partial Weyl isometries, to a global Weyl isometry `β : W → C`
   (`exists_isWeylIsometry_extend`). In particular, any two chambers lie in a common apartment
   (`exists_isApartment_mem_pair`).
2. **Gallery Fellow-Traveller Transfer**: exact distance identities and triangular panel bounds for
   minimal strict galleries whose endpoints differ by a single right or left panel step, obtained by
   placing the relevant chambers into a common apartment and applying geodesic convexity.
3. **Building Automorphisms**: bijections `f : C ≃ C` intertwining `δ` with a lifted Coxeter diagram
   automorphism `cs.diagramAut θ hθ`, including uniqueness of `θ` on nonempty buildings, groupoid
   closure, chamber-distance invariance, and preservation of parabolic residues and panels.
4. **Uniform Building Lattices and Local Finiteness**: cocompact building-automorphism actions with
   finite spherical-residue stabilizers, proving finiteness of panels, chamber metric balls (for
   finite rank `B`), and chamber stabilizers, together with thin and thick non-vacuity witnesses.

## Main declarations

* `CoxeterSystem.exists_isWeylIsometryOn_insert_mul_simple`,
  `CoxeterSystem.exists_isWeylIsometry_extend`, `CoxeterSystem.exists_isApartment_mem_pair`:
  one-step and global Abramenko–Brown apartment extension theorems and apartment coverage of pairs.
* `CoxeterSystem.chamberDist_getD_eq_of_isStrictGalleryChain_right_step`,
  `CoxeterSystem.chamberDist_getD_le_of_isStrictGalleryChain_right_panel`,
  `CoxeterSystem.chamberDist_getD_eq_of_isStrictGalleryChain_left_step`,
  `CoxeterSystem.chamberDist_getD_le_of_isStrictGalleryChain_left_panel`: gallery fellow-traveller
  transfer identities and panel bounds for minimal strict galleries.
* `CoxeterSystem.IsBuildingAut`, `CoxeterSystem.IsBuildingAut.unique_diagramAut`,
  `CoxeterSystem.IsBuildingAut.diagramEquiv`,
  `CoxeterSystem.IsBuildingAut.isDiagramAutomorphism_diagramEquiv`,
  `CoxeterSystem.IsBuildingAut.map_dist`, `CoxeterSystem.IsBuildingAut.chamberDist_eq`,
  `CoxeterSystem.IsBuildingAut.refl`, `CoxeterSystem.IsBuildingAut.symm`,
  `CoxeterSystem.IsBuildingAut.trans`, `CoxeterSystem.IsBuildingAut.image_buildingResidue`,
  `CoxeterSystem.IsBuildingAut.image_panel`: type-permuting building automorphisms and residue
  equivariance.
* `CoxeterSystem.IsUniformBuildingLattice`,
  `CoxeterSystem.IsUniformBuildingLattice.finite_panel`,
  `CoxeterSystem.IsUniformBuildingLattice.finite_chamberBall`,
  `CoxeterSystem.IsUniformBuildingLattice.finite_stabilizer`,
  `CoxeterSystem.isUniformBuildingLattice_thinDist`,
  `CoxeterSystem.isUniformBuildingLattice_rankOneThickDist`: uniform building lattices, local
  finiteness of panels and chamber balls, and thin/thick non-vacuity witnesses.

## References

* Damian Osajda, Piotr Przytycki, *Coxeter groups are biautomatic*, arXiv:2206.07804 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### 1. Abramenko–Brown Apartment Extension Theorem -/

section ApartmentExtension

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

private lemma length_inv_mul_le_sum_of_chain {δ : C → C → W} [cs.IsWeylBuilding δ]
    {i : B} {x : C} {ω : List B} {d₀ d₁ : C} {γ : List C}
    (hγ : cs.IsStrictGalleryChain δ ω d₀ d₁ γ) :
    let π := cs.residueGateProj δ {i} x
    cs.length ((δ (π d₀) d₀)⁻¹ * δ (π d₁) d₁) ≤ ω.length ∧
      (π d₀ ≠ π d₁ → cs.length ((δ (π d₀) d₀)⁻¹ * δ (π d₁) d₁) + 1 ≤ ω.length) := by
  intro π
  have hstep : ∀ {j : B} {c c' : C}, cs.SimpleAdj δ j c c' →
      (π c = π c' → cs.length ((δ (π c) c)⁻¹ * δ (π c') c') ≤ 1) ∧
      (π c ≠ π c' → δ (π c) c = δ (π c') c') := by
    intro j c c' hcc'
    have hcc'_eq : δ c c' = cs.simple j := cs.simpleAdj_iff.mp hcc'
    constructor
    · intro hpi
      rw [hpi]
      rcases IsWeylBuilding.dist_step_right (cs := cs) (x := π c') hcc'_eq with hmul | heq
      · rw [hmul, inv_mul_cancel_left, cs.length_simple]
      · rw [heq, inv_mul_cancel, cs.length_one]; exact Nat.zero_le 1
    · intro hpi_ne
      have hmem_c : π c ∈ cs.buildingResidue δ {i} x :=
        cs.residueGateProj_mem_buildingResidue δ {i} x c
      have hmem_c' : π c' ∈ cs.buildingResidue δ {i} x :=
        cs.residueGateProj_mem_buildingResidue δ {i} x c'
      have hmin_c : ¬ cs.IsLeftDescent (δ (π c) c) i := by
        have hm := cs.isMinimalCosetRep_dist_residueGateProj δ {i} x c
        rw [cs.dist_symm δ c (π c), cs.isLeftDescent_inv_iff]
        exact (cs.isMinimalCosetRep_iff.mp hm) i (Set.mem_singleton i)
      have hmin_c' : ¬ cs.IsLeftDescent (δ (π c') c') i := by
        have hm := cs.isMinimalCosetRep_dist_residueGateProj δ {i} x c'
        rw [cs.dist_symm δ c' (π c'), cs.isLeftDescent_inv_iff]
        exact (cs.isMinimalCosetRep_iff.mp hm) i (Set.mem_singleton i)
      have hpi_panel : δ (π c) (π c') = cs.simple i := by
        rw [cs.buildingResidue_singleton] at hmem_c hmem_c'
        have hp_c : cs.PanelEquiv δ i x (π c) :=
          cs.panelEquiv_iff.mpr (cs.mem_panel_iff.mp hmem_c)
        have hp_c' : cs.PanelEquiv δ i x (π c') :=
          cs.panelEquiv_iff.mpr (cs.mem_panel_iff.mp hmem_c')
        have hrel := cs.panelEquiv_iff.mp <| (cs.equivalence_panelEquiv δ i).trans
          ((cs.equivalence_panelEquiv δ i).symm hp_c) hp_c'
        rcases hrel with h1 | hs
        · exact False.elim (hpi_ne ((IsWeylBuilding.dist_eq_one_iff (cs := cs) _ _).mp h1))
        · exact hs
      have hd_pi_c' : δ (π c) c' = cs.simple i * δ (π c') c' :=
        cs.dist_step_left_of_not_isLeftDescent hmin_c' hpi_panel
      have hld_c' : cs.IsLeftDescent (δ (π c) c') i := by
        rw [hd_pi_c', cs.isLeftDescent_iff, cs.simple_mul_simple_cancel_left]
        exact (cs.not_isLeftDescent_iff.mp hmin_c').symm
      have hd_step : δ (π c) c' = δ (π c) c * cs.simple j := by
        rcases IsWeylBuilding.dist_step_right (cs := cs) (x := π c) hcc'_eq with hmul | heq
        · exact hmul
        · exact False.elim (hmin_c (heq ▸ hld_c'))
      have hw_eq : cs.simple i * δ (π c) c = δ (π c) c * cs.simple j := by
        have hnot_rd : ¬ cs.IsRightDescent (δ (π c) c) j := by
          intro hrd
          obtain ⟨σ, hσ, hσprod⟩ := cs.exists_isReduced (δ (π c) c * cs.simple j)
          have hσj : cs.IsReduced (σ ++ [j]) := by
            rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hσprod,
              cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton,
              ← hσ.eq, ← hσprod, cs.isRightDescent_iff.mp hrd]
          have hld_σ : cs.IsLeftDescent (cs.wordProd σ) i := by
            rwa [← hσprod, ← hd_step]
          have hld_w : cs.IsLeftDescent (δ (π c) c) i := by
            obtain ⟨k, hk, hkeq, -⟩ := cs.exchangeCondition hσ hld_σ
            have hprod_w : cs.wordProd (σ ++ [j]) = δ (π c) c := by
              rw [cs.wordProd_append, cs.wordProd_singleton, ← hσprod,
                cs.simple_mul_simple_cancel_right]
            have hle : cs.length (cs.simple i * δ (π c) c) ≤ cs.length (δ (π c) c) - 1 := by
              have hmul_eq : cs.simple i * δ (π c) c = cs.wordProd (σ.eraseIdx k ++ [j]) := by
                rw [cs.wordProd_append, cs.wordProd_singleton, ← hkeq, mul_assoc, ← hσprod,
                  cs.simple_mul_simple_cancel_right]
              rw [hmul_eq]
              have hlen1 := cs.length_wordProd_le (σ.eraseIdx k ++ [j])
              have hlen2 : (σ.eraseIdx k ++ [j]).length = σ.length := by
                rw [List.length_append, List.length_singleton, List.length_eraseIdx_add_one hk]
              have hlen3 : cs.length (δ (π c) c) = σ.length + 1 := by
                rw [← hprod_w, hσj.eq, List.length_append, List.length_singleton]
              omega
            have hlen_ne := cs.length_simple_mul (δ (π c) c) i
            rw [cs.isLeftDescent_iff]
            omega
          exact hmin_c hld_w
        have hlen_w :
            cs.length (cs.simple i * δ (π c) c) = cs.length (δ (π c) c * cs.simple j) := by
          rw [cs.not_isLeftDescent_iff.mp hmin_c, cs.not_isRightDescent_iff.mp hnot_rd]
        have hlen_both : cs.length (cs.simple i * δ (π c) c * cs.simple j) =
            cs.length (δ (π c) c) := by
          rw [mul_assoc, ← hd_step, hd_pi_c', cs.simple_mul_simple_cancel_left]
          have h1 : cs.length (δ (π c') c') + 1 = cs.length (δ (π c) c') :=
            (cs.not_isLeftDescent_iff.mp hmin_c').symm.trans (by rw [← hd_pi_c'])
          have h2 : cs.length (δ (π c) c') = cs.length (δ (π c) c) + 1 := by
            rw [hd_step, cs.not_isRightDescent_iff.mp hnot_rd]
          omega
        exact cs.simple_mul_eq_mul_simple_of_length_eq hlen_both hlen_w
      exact mul_left_cancel (a := cs.simple i) (hw_eq.trans (hd_step.symm.trans hd_pi_c'))
  induction ω generalizing d₀ γ with
  | nil =>
    rcases (cs.isStrictGalleryChain_nil δ d₀ d₁ γ).mp hγ with ⟨-, rfl⟩
    exact ⟨by simp, fun h ↦ False.elim (h rfl)⟩
  | cons j ω ih =>
    rcases (cs.isStrictGalleryChain_cons δ j ω d₀ d₁ γ).mp hγ with ⟨c, γ', -, hd₀c, hγ'⟩
    obtain ⟨ih_le, ih_strict⟩ := ih hγ'
    have htri : cs.length ((δ (π d₀) d₀)⁻¹ * δ (π d₁) d₁) ≤
        cs.length ((δ (π d₀) d₀)⁻¹ * δ (π c) c) +
          cs.length ((δ (π c) c)⁻¹ * δ (π d₁) d₁) := by
      have hmul : (δ (π d₀) d₀)⁻¹ * δ (π d₁) d₁ =
          ((δ (π d₀) d₀)⁻¹ * δ (π c) c) * ((δ (π c) c)⁻¹ * δ (π d₁) d₁) := by
        simp [mul_assoc]
      rw [hmul]
      exact cs.length_mul_le _ _
    obtain ⟨h_eq_step, h_ne_step⟩ := hstep hd₀c
    by_cases hpi : π d₀ = π c
    · have h1 : cs.length ((δ (π d₀) d₀)⁻¹ * δ (π c) c) ≤ 1 := h_eq_step hpi
      refine ⟨by simp only [List.length_cons]; omega, fun hne ↦ ?_⟩
      have hne' : π c ≠ π d₁ := hpi ▸ hne
      have h2 := ih_strict hne'
      simp only [List.length_cons]; omega
    · have heq := h_ne_step hpi
      have h0 : cs.length ((δ (π d₀) d₀)⁻¹ * δ (π c) c) = 0 := by
        rw [heq, inv_mul_cancel, cs.length_one]
      refine ⟨by simp only [List.length_cons]; omega, fun _ ↦ ?_⟩
      simp only [List.length_cons]; omega

private lemma residueGateProj_eq_of_isLeftDescent_isWeylIsometryOn {δ : C → C → W}
    [cs.IsWeylBuilding δ] {A₀ : Set W} {α : A₀ → C} (hα : cs.IsWeylIsometryOn δ α)
    {u : W} (hu : u ∈ A₀) (i : B) {v₀ v : W} (hv₀ : v₀ ∈ A₀) (hv : v ∈ A₀)
    (hd₀ : cs.IsLeftDescent (u⁻¹ * v₀) i) (hd : cs.IsLeftDescent (u⁻¹ * v) i) :
    cs.residueGateProj δ {i} (α ⟨u, hu⟩) (α ⟨v₀, hv₀⟩) =
      cs.residueGateProj δ {i} (α ⟨u, hu⟩) (α ⟨v, hv⟩) := by
  have hα' := cs.isWeylIsometryOn_iff.mp hα
  let x := α ⟨u, hu⟩
  let π := cs.residueGateProj δ {i} x
  change π (α ⟨v₀, hv₀⟩) = π (α ⟨v, hv⟩)
  have hpi_dist : ∀ {w : W} (hw : w ∈ A₀), cs.IsLeftDescent (u⁻¹ * w) i →
      δ (π (α ⟨w, hw⟩)) (α ⟨w, hw⟩) = cs.simple i * (u⁻¹ * w) := by
    intro w hw hdw
    have hgate := cs.isGate_residueGateProj δ {i} x (α ⟨w, hw⟩)
    have hmem_x : x ∈ cs.buildingResidue δ {i} x := cs.self_mem_buildingResidue δ {i} x
    have hfac : δ (α ⟨w, hw⟩) x = δ (α ⟨w, hw⟩) (π (α ⟨w, hw⟩)) * δ (π (α ⟨w, hw⟩)) x :=
      hgate.dist_eq hmem_x
    have hmem_pi : π (α ⟨w, hw⟩) ∈ cs.panel δ i x := by
      rw [← cs.buildingResidue_singleton]
      exact cs.residueGateProj_mem_buildingResidue δ {i} x (α ⟨w, hw⟩)
    have hmin_w : ¬ cs.IsLeftDescent (δ (π (α ⟨w, hw⟩)) (α ⟨w, hw⟩)) i := by
      have hm := cs.isMinimalCosetRep_dist_residueGateProj δ {i} x (α ⟨w, hw⟩)
      rw [cs.dist_symm δ (α ⟨w, hw⟩) (π (α ⟨w, hw⟩)), cs.isLeftDescent_inv_iff]
      exact (cs.isMinimalCosetRep_iff.mp hm) i (Set.mem_singleton i)
    rcases cs.mem_panel_iff.mp hmem_pi with h1 | hs
    · have hpi_eq : π (α ⟨w, hw⟩) = x :=
        ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x _).mp h1).symm
      rw [hpi_eq, show δ x (α ⟨w, hw⟩) = u⁻¹ * w from hα' ⟨u, hu⟩ ⟨w, hw⟩] at hmin_w
      exact False.elim (hmin_w hdw)
    · have hinv : δ x (α ⟨w, hw⟩) =
          (δ (π (α ⟨w, hw⟩)) x)⁻¹ * (δ (α ⟨w, hw⟩) (π (α ⟨w, hw⟩)))⁻¹ := by
        rw [cs.dist_symm δ (α ⟨w, hw⟩) x, hfac, mul_inv_rev]
      rw [cs.dist_symm δ x (π (α ⟨w, hw⟩)), hs, cs.inv_simple, cs.inv_simple,
        ← cs.dist_symm δ (α ⟨w, hw⟩) (π (α ⟨w, hw⟩)),
        show δ x (α ⟨w, hw⟩) = u⁻¹ * w from hα' ⟨u, hu⟩ ⟨w, hw⟩] at hinv
      have hmul := congrArg (cs.simple i * ·) hinv.symm
      simpa [mul_assoc, cs.simple_mul_simple_cancel_left] using hmul
  have ha : δ (π (α ⟨v₀, hv₀⟩)) (α ⟨v₀, hv₀⟩) = cs.simple i * (u⁻¹ * v₀) := hpi_dist hv₀ hd₀
  have hb : δ (π (α ⟨v, hv⟩)) (α ⟨v, hv⟩) = cs.simple i * (u⁻¹ * v) := hpi_dist hv hd
  by_contra hne
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ (α ⟨v₀, hv₀⟩) (α ⟨v, hv⟩))
  obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
  have hstrict := (cs.length_inv_mul_le_sum_of_chain (i := i) (x := x) hγ).2 hne
  have heq_w : (δ (π (α ⟨v₀, hv₀⟩)) (α ⟨v₀, hv₀⟩))⁻¹ * δ (π (α ⟨v, hv⟩)) (α ⟨v, hv⟩) =
      δ (α ⟨v₀, hv₀⟩) (α ⟨v, hv⟩) := by
    rw [ha, hb, show δ (α ⟨v₀, hv₀⟩) (α ⟨v, hv⟩) = v₀⁻¹ * v from hα' ⟨v₀, hv₀⟩ ⟨v, hv⟩]
    simp [mul_assoc, cs.inv_simple, cs.simple_mul_simple_cancel_left]
  rw [heq_w, hprod, hω.eq] at hstrict
  omega

/-- **One-step Abramenko–Brown extension lemma (Lemma 5.72)**: any partial Weyl isometry
`α : A₀ → C` defined at `u ∈ A₀` extends to `insert (u * cs.simple i) A₀` for every `i : B`. -/
theorem exists_isWeylIsometryOn_insert_mul_simple {δ : C → C → W} [cs.IsWeylBuilding δ]
    {A₀ : Set W} {α : A₀ → C} (hα : cs.IsWeylIsometryOn δ α) {u : W} (hu : u ∈ A₀) (i : B) :
    ∃ α' : (insert (u * cs.simple i) A₀ : Set W) → C,
      cs.IsWeylIsometryOn δ α' ∧
          ∀ x : A₀, α' ⟨x.val, Set.mem_insert_of_mem _ x.property⟩ = α x := by
  classical
  have hα' := cs.isWeylIsometryOn_iff.mp hα
  by_cases hmem : u * cs.simple i ∈ A₀
  · refine ⟨fun z ↦ α ⟨z.val, (Set.insert_eq_of_mem hmem).subset z.property⟩,
      cs.isWeylIsometryOn_iff.mpr fun a b ↦ hα' _ _, fun _ ↦ rfl⟩
  let x := α ⟨u, hu⟩
  have hex_y : ∃ y : C, δ x y = cs.simple i ∧
      ∀ v : A₀, δ y (α v) = (u * cs.simple i)⁻¹ * v.val := by
    by_cases hneg : ∃ v₀ : A₀, cs.IsLeftDescent (u⁻¹ * v₀.val) i
    · obtain ⟨v₀, hv₀⟩ := hneg
      let y := cs.residueGateProj δ {i} x (α v₀)
      have hxy : δ x y = cs.simple i := by
        have hmem_pi : y ∈ cs.panel δ i x := by
          rw [← cs.buildingResidue_singleton]
          exact cs.residueGateProj_mem_buildingResidue δ {i} x (α v₀)
        rcases cs.mem_panel_iff.mp hmem_pi with h1 | hs
        · exfalso
          have hyx : y = x := ((IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp h1).symm
          have hm := cs.isMinimalCosetRep_dist_residueGateProj δ {i} x (α v₀)
          have hnot_ld : ¬ cs.IsLeftDescent (δ y (α v₀)) i := by
            rw [cs.dist_symm δ (α v₀) y, cs.isLeftDescent_inv_iff]
            exact (cs.isMinimalCosetRep_iff.mp hm) i (Set.mem_singleton i)
          rw [hyx, show δ x (α v₀) = u⁻¹ * v₀.val from hα' ⟨u, hu⟩ v₀] at hnot_ld
          exact hnot_ld hv₀
        · exact hs
      refine ⟨y, hxy, fun v ↦ ?_⟩
      by_cases hdv : cs.IsLeftDescent (u⁻¹ * v.val) i
      · have hy_eq : y = cs.residueGateProj δ {i} x (α v) :=
          cs.residueGateProj_eq_of_isLeftDescent_isWeylIsometryOn hα hu i v₀.property v.property
              hv₀ hdv
        have hgate := cs.isGate_residueGateProj δ {i} x (α v)
        have hfac : δ (α v) x = δ (α v) y * δ y x := by
          simpa [← hy_eq] using hgate.dist_eq (cs.self_mem_buildingResidue δ {i} x)
        have hinv : δ x (α v) = (δ y x)⁻¹ * (δ (α v) y)⁻¹ := by
          rw [cs.dist_symm δ (α v) x, hfac, mul_inv_rev]
        rw [cs.dist_symm δ x y, hxy, cs.inv_simple, cs.inv_simple,
          ← cs.dist_symm δ (α v) y,
          show δ x (α v) = u⁻¹ * v.val from hα' ⟨u, hu⟩ v] at hinv
        have hmul := congrArg (cs.simple i * ·) hinv.symm
        simpa [mul_assoc, cs.inv_simple, cs.simple_mul_simple_cancel_left] using hmul
      · have hdist := cs.dist_step_left_of_not_isLeftDescent (x := y) (y := x) (z := α v)
          (by rwa [show δ x (α v) = u⁻¹ * v.val from hα' ⟨u, hu⟩ v]) (cs.simpleAdj_symm hxy)
        rw [show δ x (α v) = u⁻¹ * v.val from hα' ⟨u, hu⟩ v] at hdist
        simpa [mul_assoc, cs.inv_simple] using hdist
    · push Not at hneg
      obtain ⟨y, hxy, -⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x x i
      refine ⟨y, hxy, fun v ↦ ?_⟩
      have hdist := cs.dist_step_left_of_not_isLeftDescent (x := y) (y := x) (z := α v)
        (by rw [show δ x (α v) = u⁻¹ * v.val from hα' ⟨u, hu⟩ v]; exact hneg v)
        (cs.simpleAdj_symm hxy)
      rw [show δ x (α v) = u⁻¹ * v.val from hα' ⟨u, hu⟩ v] at hdist
      simpa [mul_assoc, cs.inv_simple] using hdist
  obtain ⟨y, -, hy_dist⟩ := hex_y
  let α' : (insert (u * cs.simple i) A₀ : Set W) → C :=
    fun z ↦ if hz : z.val ∈ A₀ then α ⟨z.val, hz⟩ else y
  have hval_new : ∀ z : (insert (u * cs.simple i) A₀ : Set W),
      z.val ∉ A₀ → z.val = u * cs.simple i := fun z hz ↦
    (Set.mem_insert_iff.mp z.property).resolve_right hz
  refine ⟨α', cs.isWeylIsometryOn_iff.mpr fun a b ↦ ?_, fun z ↦ by simp [α', z.property]⟩
  dsimp only [α']
  split_ifs with ha hb hb
  · exact hα' ⟨a.val, ha⟩ ⟨b.val, hb⟩
  · have hb_eq : b.val = u * cs.simple i := hval_new b hb
    rw [cs.dist_symm δ y (α ⟨a.val, ha⟩), hy_dist ⟨a.val, ha⟩, hb_eq]
    simp
  · have ha_eq : a.val = u * cs.simple i := hval_new a ha
    rw [hy_dist ⟨b.val, hb⟩, ha_eq]
  · have ha_eq : a.val = u * cs.simple i := hval_new a ha
    have hb_eq : b.val = u * cs.simple i := hval_new b hb
    rw [cs.dist_self δ y, ha_eq, hb_eq, inv_mul_cancel]

private lemma exists_mem_notMem_mul_simple_of_ne_univ {A : Set W}
    (hne : A.Nonempty) (hnu : A ≠ Set.univ) :
    ∃ u ∈ A, ∃ i : B, u * cs.simple i ∉ A := by
  by_contra hall
  push Not at hall
  obtain ⟨u₀, hu₀⟩ := hne
  have hclosed : ∀ ω : List B, u₀ * cs.wordProd ω ∈ A := by
    intro ω
    induction ω using List.reverseRecOn with
    | nil => simpa using hu₀
    | append_singleton ω i ih =>
      rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc]
      exact hall _ ih i
  apply hnu
  ext w
  refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ?_⟩
  obtain ⟨ω, hω⟩ := cs.wordProd_surjective (u₀⁻¹ * w)
  have hw : u₀ * cs.wordProd ω = w := by rw [hω, mul_inv_cancel_left]
  exact hw ▸ hclosed ω

/-- **Abramenko–Brown Apartment Extension Theorem (Theorem 5.73)**: in any nonempty Weyl-distance
building `(C, δ)`, every partial Weyl isometry `α : A₀ → C` (`A₀ ⊆ W`) extends to a global Weyl
isometry `β : W → C`. -/
theorem exists_isWeylIsometry_extend {δ : C → C → W} [cs.IsWeylBuilding δ] [Nonempty C]
    {A₀ : Set W} {α : A₀ → C} (hα : cs.IsWeylIsometryOn δ α) :
    ∃ β : W → C, cs.IsWeylIsometry δ β ∧ ∀ x : A₀, β x.val = α x := by
  classical
  have hα' := cs.isWeylIsometryOn_iff.mp hα
  let G₀ : Set (W × C) := (fun x : A₀ ↦ (x.val, α x)) '' Set.univ
  let IsIsoGraph : Set (W × C) → Prop := fun G ↦
    (∀ p ∈ G, ∀ q ∈ G, δ p.2 q.2 = p.1⁻¹ * q.1)
  have hG₀_iso : IsIsoGraph G₀ := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩; exact hα' x y
  have hex_base : ∃ G₁ : Set (W × C), G₀ ⊆ G₁ ∧ G₁.Nonempty ∧ IsIsoGraph G₁ := by
    by_cases hne : A₀.Nonempty
    · obtain ⟨u, hu⟩ := hne
      exact ⟨G₀, Set.Subset.rfl, ⟨(u, α ⟨u, hu⟩), ⟨⟨u, hu⟩, Set.mem_univ _, rfl⟩⟩, hG₀_iso⟩
    · obtain ⟨c₀⟩ := ‹Nonempty C›
      refine ⟨{(1, c₀)}, ?_, Set.singleton_nonempty _, ?_⟩
      · rintro _ ⟨x, -, rfl⟩; exact False.elim (hne ⟨x.val, x.property⟩)
      · rintro _ rfl _ rfl; simp [cs.dist_self δ c₀]
  obtain ⟨G₁, hG₀_sub, hG₁_ne, hG₁_iso⟩ := hex_base
  let S : Set (Set (W × C)) := {G | G₁ ⊆ G ∧ IsIsoGraph G}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s₀, hs₀⟩ := hc_ne
      exact (hcS hs₀).1.trans (Set.subset_sUnion_of_mem hs₀)
    · rintro p ⟨s₁, hs₁, hp⟩ q ⟨s₂, hs₂, hq⟩
      rcases hc_chain.total hs₁ hs₂ with h12 | h21
      · exact (hcS hs₂).2 p (h12 hp) q hq
      · exact (hcS hs₁).2 p hp q (h21 hq)
  obtain ⟨G, hG₁_sub, hG_max⟩ := zorn_subset_nonempty S hchain G₁ ⟨Set.Subset.rfl, hG₁_iso⟩
  have hG_iso : IsIsoGraph G := hG_max.prop.2
  have hG_func : ∀ {w : W} {c₁ c₂ : C}, (w, c₁) ∈ G → (w, c₂) ∈ G → c₁ = c₂ := by
    intro w c₁ c₂ h₁ h₂
    have h1 := hG_iso (w, c₁) h₁ (w, c₂) h₂
    rw [inv_mul_cancel] at h1
    exact (IsWeylBuilding.dist_eq_one_iff (cs := cs) c₁ c₂).mp h1
  let dom : Set W := Prod.fst '' G
  have hdom_ne : dom.Nonempty := (hG₁_ne.mono hG₁_sub).image Prod.fst
  have hdom_univ : dom = Set.univ := by
    by_contra hnu
    obtain ⟨u, hu, i, hui⟩ := cs.exists_mem_notMem_mul_simple_of_ne_univ hdom_ne hnu
    let αG : dom → C := fun w ↦ ((Set.mem_image _ _ _).mp w.property).choose.2
    have hαG_mem : ∀ w : dom, (w.val, αG w) ∈ G := fun w ↦ by
      have hspec := ((Set.mem_image _ _ _).mp w.property).choose_spec
      rcases hspec with ⟨hp, hfst⟩
      change (w.val, _) ∈ G
      rw [← hfst]
      exact hp
    have hαG_iso : cs.IsWeylIsometryOn δ αG := cs.isWeylIsometryOn_iff.mpr fun a b ↦
      hG_iso (a.val, αG a) (hαG_mem a) (b.val, αG b) (hαG_mem b)
    obtain ⟨α', hα'_iso, hα'_ext⟩ :=
      cs.exists_isWeylIsometryOn_insert_mul_simple hαG_iso hu i
    have hα'_iso' := cs.isWeylIsometryOn_iff.mp hα'_iso
    let y := α' ⟨u * cs.simple i, Set.mem_insert _ _⟩
    let G' := insert (u * cs.simple i, y) G
    have hG'_sub : G ⊆ G' := Set.subset_insert _ _
    have hG'_iso : IsIsoGraph G' := by
      rintro p hp q hq
      rcases Set.mem_insert_iff.mp hp with rfl | hpG <;>
        rcases Set.mem_insert_iff.mp hq with rfl | hqG
      · simp [cs.dist_self δ y]
      · have hq_dom : q.1 ∈ dom := ⟨q, hqG, rfl⟩
        have hq2 : q.2 = α' ⟨q.1, Set.mem_insert_of_mem _ hq_dom⟩ := by
          rw [hα'_ext ⟨q.1, hq_dom⟩]
          exact hG_func hqG (hαG_mem ⟨q.1, hq_dom⟩)
        rw [hq2]
        exact hα'_iso' ⟨u * cs.simple i, Set.mem_insert _ _⟩
          ⟨q.1, Set.mem_insert_of_mem _ hq_dom⟩
      · have hp_dom : p.1 ∈ dom := ⟨p, hpG, rfl⟩
        have hp2 : p.2 = α' ⟨p.1, Set.mem_insert_of_mem _ hp_dom⟩ := by
          rw [hα'_ext ⟨p.1, hp_dom⟩]
          exact hG_func hpG (hαG_mem ⟨p.1, hp_dom⟩)
        rw [hp2]
        exact hα'_iso' ⟨p.1, Set.mem_insert_of_mem _ hp_dom⟩
          ⟨u * cs.simple i, Set.mem_insert _ _⟩
      · exact hG_iso p hpG q hqG
    have hG'_mem : G' ∈ S := ⟨hG₁_sub.trans hG'_sub, hG'_iso⟩
    have hG'_eq : G = G' := hG_max.eq_of_subset hG'_mem hG'_sub
    have hmem_new : (u * cs.simple i, y) ∈ G := hG'_eq.symm ▸ Set.mem_insert _ _
    exact hui ⟨(u * cs.simple i, y), hmem_new, rfl⟩
  have hall_w : ∀ w : W, ∃ c : C, (w, c) ∈ G := fun w ↦ by
    have hw : w ∈ dom := hdom_univ.symm ▸ Set.mem_univ w
    obtain ⟨⟨w', c⟩, hmem, hfst⟩ := hw
    dsimp only at hfst
    subst hfst
    exact ⟨c, hmem⟩
  let β : W → C := fun w ↦ (hall_w w).choose
  refine ⟨β, cs.isWeylIsometry_iff.mpr fun a b ↦
    hG_iso (a, β a) (hall_w a).choose_spec (b, β b) (hall_w b).choose_spec,
    fun x ↦ ?_⟩
  have hx_mem : (x.val, α x) ∈ G := hG₁_sub (hG₀_sub ⟨x, Set.mem_univ _, rfl⟩)
  exact hG_func (hall_w x.val).choose_spec hx_mem

/-- **Apartment coverage of pairs of chambers**: any two chambers `x, y : C` in a Weyl-distance
building lie in a common apartment parametrized by a global Weyl isometry `α : W → C` with
`α 1 = x` and `α (δ x y) = y`. -/
theorem exists_isApartment_mem_pair {δ : C → C → W} [cs.IsWeylBuilding δ] (x y : C) :
    ∃ α : W → C, cs.IsWeylIsometry δ α ∧ α 1 = x ∧ α (δ x y) = y := by
  classical
  have : Nonempty C := ⟨x⟩
  let A₀ : Set W := {1, δ x y}
  let α₀ : A₀ → C := fun w ↦ if w.val = 1 then x else y
  have hα₀ : cs.IsWeylIsometryOn δ α₀ := by
    rw [cs.isWeylIsometryOn_iff]
    intro a b
    dsimp only [α₀]
    have ha_cases : a.val = 1 ∨ a.val = δ x y := Set.mem_insert_iff.mp a.property
    have hb_cases : b.val = 1 ∨ b.val = δ x y := Set.mem_insert_iff.mp b.property
    split_ifs with ha hb hb
    · rw [ha, hb, cs.dist_self δ x, inv_one, mul_one]
    · have hb_eq : b.val = δ x y := hb_cases.resolve_left hb
      rw [ha, hb_eq, inv_one, one_mul]
    · have ha_eq : a.val = δ x y := ha_cases.resolve_left ha
      rw [ha_eq, hb, mul_one, cs.dist_symm δ x y]
    · have ha_eq : a.val = δ x y := ha_cases.resolve_left ha
      have hb_eq : b.val = δ x y := hb_cases.resolve_left hb
      rw [ha_eq, hb_eq, cs.dist_self δ y, inv_mul_cancel]
  obtain ⟨β, hβ, hβ_ext⟩ := cs.exists_isWeylIsometry_extend hα₀
  refine ⟨β, hβ, ?_, ?_⟩
  · have h1 := hβ_ext ⟨1, Set.mem_insert 1 {δ x y}⟩
    simpa [α₀] using h1
  · have h2 := hβ_ext ⟨δ x y, Set.mem_insert_of_mem 1 (Set.mem_singleton (δ x y))⟩
    by_cases h1 : δ x y = 1
    · have hxy : x = y := (IsWeylBuilding.dist_eq_one_iff (cs := cs) x y).mp h1
      simpa [α₀, h1, hxy] using h2
    · simpa [α₀, h1] using h2

end ApartmentExtension

/-! ### 2. Gallery Fellow-Traveller Transfer Lemmas -/

section GalleryFellowTraveller

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

private lemma snd_mem_of_isStrictGalleryChain {δ : C → C → W} {ω : List B} {x y : C}
    {γ : List C} (hγ : cs.IsStrictGalleryChain δ ω x y γ) : y ∈ γ := by
  induction ω generalizing x γ with
  | nil => rcases (cs.isStrictGalleryChain_nil δ x y γ).mp hγ with ⟨rfl, rfl⟩; simp
  | cons a τ ih =>
    rcases (cs.isStrictGalleryChain_cons δ a τ x y γ).mp hγ with ⟨z, q, rfl, -, hq⟩
    exact List.mem_cons_of_mem x (ih hq)

private lemma getD_eq_apply_of_isWeylIsometry {δ : C → C → W} [cs.IsWeylBuilding δ]
    {α : W → C} (hα : cs.IsWeylIsometry δ α) {u v : W} {ω : List B} {p : List C}
    (hω : cs.IsReduced ω) (hp : cs.IsStrictGalleryChain δ ω (α u) (α v) p) (i : ℕ) :
    p.getD i (α v) = α (u * cs.wordProd (ω.take i)) := by
  have hα' := cs.isWeylIsometry_iff.mp hα
  have hprod : cs.wordProd ω = δ (α u) (α v) :=
    (cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hω hp).symm
  have hv_eq : u * cs.wordProd ω = v := by rw [hprod, hα' u v, mul_inv_cancel_left]
  have hex : ∀ τ : List B, ∀ w : W, ∃ γ : List C,
      cs.IsStrictGalleryChain δ τ (α w) (α (w * cs.wordProd τ)) γ ∧
      ∀ k : ℕ, γ.getD k (α (w * cs.wordProd τ)) = α (w * cs.wordProd (τ.take k)) := by
    intro τ
    induction τ with
    | nil =>
      intro w
      refine ⟨[α w], (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, by simp⟩, fun k ↦ ?_⟩
      cases k <;> simp
    | cons a τ ih =>
      intro w
      obtain ⟨γ', hγ', hget'⟩ := ih (w * cs.simple a)
      refine ⟨α w :: γ', (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr
        ⟨α (w * cs.simple a), γ', rfl, ?_, ?_⟩, fun k ↦ ?_⟩
      · rw [cs.simpleAdj_iff, hα' w (w * cs.simple a), inv_mul_cancel_left]
      · simpa [cs.wordProd_cons, mul_assoc] using hγ'
      · cases k with
        | zero => simp
        | succ k =>
          simpa [List.take_succ_cons, cs.wordProd_cons, mul_assoc] using hget' k
  obtain ⟨γ, hγ, hget⟩ := hex ω u
  have hγ' : cs.IsStrictGalleryChain δ ω (α u) (α v) γ := hv_eq ▸ hγ
  have hp_eq : p = γ := (cs.existsUnique_strictGalleryChain_of_isReduced hω hprod).unique hp hγ'
  rw [hp_eq, ← hv_eq]
  exact hget i

/-- **Right-step gallery fellow-traveller identity**: if `cs.SimpleAdj δ s y y'` and
`δ x y' = δ x y * cs.simple s`, then for any minimal strict galleries `p` (of reduced type `v`)
from `x` to `y` and `p'` (of reduced type `v'`) from `x` to `y'`, the chamber distance between
their `i`-th chambers equals `ℓ((π (v.take i))⁻¹ * π (v'.take i))`. -/
theorem chamberDist_getD_eq_of_isStrictGalleryChain_right_step {δ : C → C → W}
    [cs.IsWeylBuilding δ] {s : B} {x y y' : C} {v v' : List B} {p p' : List C}
    (hyy' : cs.SimpleAdj δ s y y') (hstep : δ x y' = δ x y * cs.simple s)
    (hv : cs.IsReduced v) (hp : cs.IsStrictGalleryChain δ v x y p)
    (hv' : cs.IsReduced v') (hp' : cs.IsStrictGalleryChain δ v' x y' p') (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y') =
      cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v'.take i)) := by
  have hdv : δ x y = cs.wordProd v :=
    cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hv hp
  have hdv' : δ x y' = cs.wordProd v' :=
    cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hv' hp'
  have hex_apt : ∃ α : W → C, cs.IsWeylIsometry δ α ∧
      α 1 = x ∧ α (δ x y) = y ∧ α (δ x y') = y' := by
    by_cases hrd : cs.IsRightDescent (δ x y) s
    · obtain ⟨α, hα, hα1, hαy⟩ := cs.exists_isApartment_mem_pair (δ := δ) x y
      have hα' := cs.isWeylIsometry_iff.mp hα
      have hred_concat : cs.IsReduced (v' ++ [s]) := by
        rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hdv', hstep,
          cs.simple_mul_simple_cancel_right, List.length_append, List.length_singleton, ← hv'.eq,
          ← hdv', hstep, cs.isRightDescent_iff.mp hrd]
      have hstep_gal : cs.IsStrictGalleryChain δ [s] y' y [y', y] :=
        (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr
          ⟨y, [y], rfl, hyy'.symm, (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, rfl⟩⟩
      have hgal : cs.IsStrictGalleryChain δ (v' ++ [s]) x y (p' ++ [y]) := hp'.append hstep_gal
      have hlen : (v' ++ [s]).length = cs.chamberDist δ x y := by
        rw [cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hred_concat hgal]
      have hy'_mem : y' ∈ Set.range α :=
        (cs.isGeodesicallyConvex_iff.mp hα.isGeodesicallyConvex_range)
          ⟨1, hα1⟩ ⟨δ x y, hαy⟩ hgal.isGalleryChain hlen y'
          (List.mem_append_left [y] (cs.snd_mem_of_isStrictGalleryChain hp'))
      obtain ⟨w, hw⟩ := hy'_mem
      have hw_eq : w = δ x y' := by
        have h1 := hα' 1 w
        rw [hα1, hw, inv_one, one_mul] at h1
        exact h1.symm
      exact ⟨α, hα, hα1, hαy, hw_eq ▸ hw⟩
    · obtain ⟨α, hα, hα1, hαy'⟩ := cs.exists_isApartment_mem_pair (δ := δ) x y'
      have hα' := cs.isWeylIsometry_iff.mp hα
      have hred_concat : cs.IsReduced (v ++ [s]) := by
        rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, ← hdv,
          List.length_append, List.length_singleton, ← hv.eq, ← hdv,
          cs.not_isRightDescent_iff.mp hrd]
      have hstep_gal : cs.IsStrictGalleryChain δ [s] y y' [y, y'] :=
        (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr
          ⟨y', [y'], rfl, hyy', (cs.isStrictGalleryChain_nil _ _ _ _).mpr ⟨rfl, rfl⟩⟩
      have hgal : cs.IsStrictGalleryChain δ (v ++ [s]) x y' (p ++ [y']) := hp.append hstep_gal
      have hlen : (v ++ [s]).length = cs.chamberDist δ x y' := by
        rw [cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hred_concat hgal]
      have hy_mem : y ∈ Set.range α :=
        (cs.isGeodesicallyConvex_iff.mp hα.isGeodesicallyConvex_range)
          ⟨1, hα1⟩ ⟨δ x y', hαy'⟩ hgal.isGalleryChain hlen y
          (List.mem_append_left [y'] (cs.snd_mem_of_isStrictGalleryChain hp))
      obtain ⟨w, hw⟩ := hy_mem
      have hw_eq : w = δ x y := by
        have h1 := hα' 1 w
        rw [hα1, hw, inv_one, one_mul] at h1
        exact h1.symm
      exact ⟨α, hα, hα1, hw_eq ▸ hw, hαy'⟩
  obtain ⟨α, hα, hα1, hαy, hαy'⟩ := hex_apt
  have h1 : p.getD i y = α (cs.wordProd (v.take i)) := by
    have hp_rw : cs.IsStrictGalleryChain δ v (α 1) (α (δ x y)) p := by
      rwa [hα1, hαy]
    have h := cs.getD_eq_apply_of_isWeylIsometry hα hv hp_rw i
    simpa [hαy, one_mul] using h
  have h2 : p'.getD i y' = α (cs.wordProd (v'.take i)) := by
    have hp'_rw : cs.IsStrictGalleryChain δ v' (α 1) (α (δ x y')) p' := by
      rwa [hα1, hαy']
    have h := cs.getD_eq_apply_of_isWeylIsometry hα hv' hp'_rw i
    simpa [hαy', one_mul] using h
  rw [h1, h2, hα.chamberDist_eq]

/-- **Right-panel gallery fellow-traveller bound**: if `cs.SimpleAdj δ s y y'` and
`δ x y' = δ x y`, let `z := cs.residueGateProj δ {s} y x`; for any reduced word `v''` spelling
`δ x z`, minimal strict galleries `p` (type `v`) from `x` to `y` and `p'` (type `v'`) from `x` to
`y'` satisfy the triangle bound via `v''`. -/
theorem chamberDist_getD_le_of_isStrictGalleryChain_right_panel {δ : C → C → W}
    [cs.IsWeylBuilding δ] {s : B} {x y y' : C} {v v' v'' : List B} {p p' : List C}
    (hyy' : cs.SimpleAdj δ s y y') (heq : δ x y' = δ x y)
    (hv : cs.IsReduced v) (hp : cs.IsStrictGalleryChain δ v x y p)
    (hv' : cs.IsReduced v') (hp' : cs.IsStrictGalleryChain δ v' x y' p')
    (hv'' : cs.IsReduced v'') (hprod'' : cs.wordProd v'' = δ x (cs.residueGateProj δ {s} y x))
    (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y') ≤
      cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v''.take i)) +
        cs.length ((cs.wordProd (v'.take i))⁻¹ * cs.wordProd (v''.take i)) := by
  let z := cs.residueGateProj δ {s} y x
  have hz_mem : z ∈ cs.panel δ s y := by
    rw [← cs.buildingResidue_singleton]
    exact cs.residueGateProj_mem_buildingResidue δ {s} y x
  have hy'_mem : y' ∈ cs.buildingResidue δ {s} y := by
    rw [cs.buildingResidue_singleton, cs.mem_panel_iff]
    exact Or.inr (cs.simpleAdj_iff.mp hyy')
  have hgate := cs.isGate_residueGateProj δ {s} y x
  have hy_mem : y ∈ cs.buildingResidue δ {s} y := cs.self_mem_buildingResidue δ {s} y
  have hrd : cs.IsRightDescent (δ x y) s := by
    by_contra hnd
    have hmul := IsWeylBuilding.dist_step_right_of_not_isRightDescent (cs := cs) hnd
      (cs.simpleAdj_iff.mp hyy')
    rw [heq] at hmul
    exact cs.simple_ne_one s (mul_left_cancel (a := δ x y) (by simpa using hmul.symm))
  have hmin_z : cs.IsMinimalCosetRep {s} (δ x z) :=
    cs.isMinimalCosetRep_dist_residueGateProj δ {s} y x
  have hzy : cs.SimpleAdj δ s y z := by
    rcases cs.mem_panel_iff.mp hz_mem with h1 | hs
    · exfalso
      have hzy_eq : y = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) y z).mp h1
      exact (cs.isMinimalCosetRep_iff.mp (hzy_eq ▸ hmin_z)) s (Set.mem_singleton s) hrd
    · exact cs.simpleAdj_iff.mpr hs
  have hzy' : cs.SimpleAdj δ s y' z := by
    have hpanel : cs.PanelEquiv δ s y' z := (cs.equivalence_panelEquiv δ s).trans
      ((cs.equivalence_panelEquiv δ s).symm hyy'.panelEquiv) hzy.panelEquiv
    rcases cs.panelEquiv_iff.mp hpanel with h1 | hs
    · exfalso
      have hy'z : y' = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) y' z).mp h1
      have hmin' : cs.IsMinimalCosetRep {s} (δ x y) := by rwa [← heq, hy'z]
      exact (cs.isMinimalCosetRep_iff.mp hmin') s (Set.mem_singleton s) hrd
    · exact cs.simpleAdj_iff.mpr hs
  have hstep_y : δ x z = δ x y * cs.simple s := by
    have hfac := hgate.dist_eq hy_mem
    have hzy_s : δ z y = cs.simple s := cs.simpleAdj_iff.mp hzy.symm
    rw [hfac, hzy_s, cs.simple_mul_simple_cancel_right]
  have hstep_y' : δ x z = δ x y' * cs.simple s := by
    have hfac := hgate.dist_eq hy'_mem
    have hzy'_s : δ z y' = cs.simple s := cs.simpleAdj_iff.mp hzy'.symm
    rw [hfac, hzy'_s, cs.simple_mul_simple_cancel_right]
  obtain ⟨p'', hp''⟩ := cs.exists_strictGalleryChain_of_isReduced hv'' hprod''
  have h1 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_right_step
    hzy hstep_y hv hp hv'' hp'' i
  have h2 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_right_step
    hzy' hstep_y' hv' hp' hv'' hp'' i
  calc
    cs.chamberDist δ (p.getD i y) (p'.getD i y')
      ≤ cs.chamberDist δ (p.getD i y) (p''.getD i z) +
          cs.chamberDist δ (p''.getD i z) (p'.getD i y') :=
        cs.chamberDist_triangle δ _ _ _
    _ = cs.chamberDist δ (p.getD i y) (p''.getD i z) +
          cs.chamberDist δ (p'.getD i y') (p''.getD i z) := by
        rw [cs.chamberDist_comm δ (p''.getD i z) (p'.getD i y')]
    _ = cs.length ((cs.wordProd (v.take i))⁻¹ * cs.wordProd (v''.take i)) +
          cs.length ((cs.wordProd (v'.take i))⁻¹ * cs.wordProd (v''.take i)) := by
        rw [h1, h2]

/-- **Left-step gallery fellow-traveller identity**: if `cs.SimpleAdj δ s x x'` and
`δ x' y = cs.simple s * δ x y`, then for any minimal strict galleries `p` (of reduced type `v`)
from `x` to `y` and `p'` (of reduced type `v'`) from `x'` to `y`, the chamber distance between
their `i`-th chambers equals `ℓ((π (v.take i))⁻¹ * s * π (v'.take i))`. -/
theorem chamberDist_getD_eq_of_isStrictGalleryChain_left_step {δ : C → C → W}
    [cs.IsWeylBuilding δ] {s : B} {x x' y : C} {v v' : List B} {p p' : List C}
    (hxx' : cs.SimpleAdj δ s x x') (hstep : δ x' y = cs.simple s * δ x y)
    (hv : cs.IsReduced v) (hp : cs.IsStrictGalleryChain δ v x y p)
    (hv' : cs.IsReduced v') (hp' : cs.IsStrictGalleryChain δ v' x' y p') (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y) =
      cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v'.take i)) := by
  have hdv : δ x y = cs.wordProd v :=
    cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hv hp
  have hdv' : δ x' y = cs.wordProd v' :=
    cs.dist_eq_wordProd_of_isStrictGalleryChain_of_isReduced hv' hp'
  have hex_apt : ∃ α : W → C, cs.IsWeylIsometry δ α ∧
      α 1 = x ∧ α (cs.simple s) = x' ∧ α (δ x y) = y := by
    by_cases hld : cs.IsLeftDescent (δ x y) s
    · obtain ⟨α, hα, hα1, hαy⟩ := cs.exists_isApartment_mem_pair (δ := δ) x y
      have hα' := cs.isWeylIsometry_iff.mp hα
      have hred_cons : cs.IsReduced (s :: v') := by
        rw [IsReduced, cs.wordProd_cons, ← hdv', hstep, cs.simple_mul_simple_cancel_left,
          List.length_cons, ← hv'.eq, ← hdv', hstep, cs.isLeftDescent_iff.mp hld]
      have hgal : cs.IsStrictGalleryChain δ (s :: v') x y (x :: p') :=
        (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr ⟨x', p', rfl, hxx', hp'⟩
      have hlen : (s :: v').length = cs.chamberDist δ x y := by
        rw [cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hred_cons hgal]
      have hx'_mem : x' ∈ Set.range α := by
        have hx'_in_p' : x' ∈ p' := by
          cases v' with
          | nil => rcases (cs.isStrictGalleryChain_nil δ x' y p').mp hp' with ⟨rfl, -⟩; simp
          | cons a τ =>
            rcases (cs.isStrictGalleryChain_cons δ a τ x' y p').mp hp' with ⟨_, _, rfl, -, -⟩
            simp
        exact (cs.isGeodesicallyConvex_iff.mp hα.isGeodesicallyConvex_range)
          ⟨1, hα1⟩ ⟨δ x y, hαy⟩ hgal.isGalleryChain hlen x' (List.mem_cons_of_mem x hx'_in_p')
      obtain ⟨w, hw⟩ := hx'_mem
      have hw_eq : w = cs.simple s := by
        have h1 := hα' 1 w
        rw [hα1, hw, inv_one, one_mul, cs.simpleAdj_iff.mp hxx'] at h1
        exact h1.symm
      exact ⟨α, hα, hα1, hw_eq ▸ hw, hαy⟩
    · obtain ⟨α, hα, hα1, hαy⟩ := cs.exists_isApartment_mem_pair (δ := δ) x' y
      have hα' := cs.isWeylIsometry_iff.mp hα
      have hred_cons : cs.IsReduced (s :: v) := by
        rw [IsReduced, cs.wordProd_cons, ← hdv, List.length_cons, ← hv.eq, ← hdv,
          cs.not_isLeftDescent_iff.mp hld]
      have hgal : cs.IsStrictGalleryChain δ (s :: v) x' y (x' :: p) :=
        (cs.isStrictGalleryChain_cons _ _ _ _ _ _).mpr ⟨x, p, rfl, hxx'.symm, hp⟩
      have hlen : (s :: v).length = cs.chamberDist δ x' y := by
        rw [cs.chamberDist_eq_length_of_isStrictGalleryChain_of_isReduced hred_cons hgal]
      have hx_mem : x ∈ Set.range α := by
        have hx_in_p : x ∈ p := by
          cases v with
          | nil => rcases (cs.isStrictGalleryChain_nil δ x y p).mp hp with ⟨rfl, -⟩; simp
          | cons a τ =>
            rcases (cs.isStrictGalleryChain_cons δ a τ x y p).mp hp with ⟨_, _, rfl, -, -⟩
            simp
        exact (cs.isGeodesicallyConvex_iff.mp hα.isGeodesicallyConvex_range)
          ⟨1, hα1⟩ ⟨δ x' y, hαy⟩ hgal.isGalleryChain hlen x (List.mem_cons_of_mem x' hx_in_p)
      obtain ⟨w, hw⟩ := hx_mem
      have hw_eq : w = cs.simple s := by
        have h1 := hα' 1 w
        rw [hα1, hw, inv_one, one_mul, cs.simpleAdj_iff.mp hxx'.symm] at h1
        exact h1.symm
      let β : W → C := fun u ↦ α (cs.simple s * u)
      have hβ : cs.IsWeylIsometry δ β := cs.isWeylIsometry_iff.mpr fun a b ↦ by
        simp [β, hα' (cs.simple s * a) (cs.simple s * b), mul_assoc, cs.inv_simple,
          cs.simple_mul_simple_cancel_left]
      refine ⟨β, hβ, ?_, ?_, ?_⟩
      · simp [β, ← hw_eq, hw]
      · simp [β, cs.simple_mul_simple_self, hα1]
      · simp [β, ← hstep, hαy]
  obtain ⟨α, hα, hα1, hαs, hαy⟩ := hex_apt
  have h1 : p.getD i y = α (cs.wordProd (v.take i)) := by
    have hp_rw : cs.IsStrictGalleryChain δ v (α 1) (α (δ x y)) p := by
      rwa [hα1, hαy]
    have h := cs.getD_eq_apply_of_isWeylIsometry hα hv hp_rw i
    simpa [hαy, one_mul] using h
  have h2 : p'.getD i y = α (cs.simple s * cs.wordProd (v'.take i)) := by
    have hp'_rw : cs.IsStrictGalleryChain δ v' (α (cs.simple s)) (α (δ x y)) p' := by
      rwa [hαs, hαy]
    have h := cs.getD_eq_apply_of_isWeylIsometry hα hv' hp'_rw i
    simpa [hαy] using h
  rw [h1, h2, hα.chamberDist_eq, ← mul_assoc]

/-- **Left-panel gallery fellow-traveller bound**: if `cs.SimpleAdj δ s x x'` and `δ x' y = δ x y`,
let `z := cs.residueGateProj δ {s} x y`; for any reduced word `v''` spelling `δ z y`, minimal
strict galleries `p` (type `v`) from `x` to `y` and `p'` (type `v'`) from `x'` to `y` satisfy the
triangle bound via `v''`. -/
theorem chamberDist_getD_le_of_isStrictGalleryChain_left_panel {δ : C → C → W}
    [cs.IsWeylBuilding δ] {s : B} {x x' y : C} {v v' v'' : List B} {p p' : List C}
    (hxx' : cs.SimpleAdj δ s x x') (heq : δ x' y = δ x y)
    (hv : cs.IsReduced v) (hp : cs.IsStrictGalleryChain δ v x y p)
    (hv' : cs.IsReduced v') (hp' : cs.IsStrictGalleryChain δ v' x' y p')
    (hv'' : cs.IsReduced v'') (hprod'' : cs.wordProd v'' = δ (cs.residueGateProj δ {s} x y) y)
    (i : ℕ) :
    cs.chamberDist δ (p.getD i y) (p'.getD i y) ≤
      cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) +
        cs.length ((cs.wordProd (v'.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) := by
  let z := cs.residueGateProj δ {s} x y
  have hz_mem : z ∈ cs.panel δ s x := by
    rw [← cs.buildingResidue_singleton]
    exact cs.residueGateProj_mem_buildingResidue δ {s} x y
  have hld : cs.IsLeftDescent (δ x y) s := by
    by_contra hnd
    have hmul := cs.dist_step_left_of_not_isLeftDescent (x := x') (y := x) (z := y)
      hnd (cs.simpleAdj_iff.mp hxx'.symm)
    rw [heq] at hmul
    exact cs.simple_ne_one s (mul_right_cancel (b := δ x y) (by simpa using hmul.symm))
  have hmin_z : ¬ cs.IsLeftDescent (δ z y) s := by
    have hm := cs.isMinimalCosetRep_dist_residueGateProj δ {s} x y
    rw [cs.dist_symm δ y z, cs.isLeftDescent_inv_iff]
    exact (cs.isMinimalCosetRep_iff.mp hm) s (Set.mem_singleton s)
  have hxz : cs.SimpleAdj δ s x z := by
    rcases cs.mem_panel_iff.mp hz_mem with h1 | hs
    · exfalso
      have hxz_eq : x = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) x z).mp h1
      exact hmin_z (hxz_eq ▸ hld)
    · exact cs.simpleAdj_iff.mpr hs
  have hx'z : cs.SimpleAdj δ s x' z := by
    have hpanel : cs.PanelEquiv δ s x' z := (cs.equivalence_panelEquiv δ s).trans
      ((cs.equivalence_panelEquiv δ s).symm hxx'.panelEquiv) hxz.panelEquiv
    rcases cs.panelEquiv_iff.mp hpanel with h1 | hs
    · exfalso
      have hx'z_eq : x' = z := (IsWeylBuilding.dist_eq_one_iff (cs := cs) x' z).mp h1
      exact hmin_z (hx'z_eq ▸ heq.symm ▸ hld)
    · exact cs.simpleAdj_iff.mpr hs
  have hstep_x : δ z y = cs.simple s * δ x y := by
    have h1 := cs.dist_step_left_of_not_isLeftDescent hmin_z (cs.simpleAdj_iff.mp hxz)
    have h2 := congrArg (cs.simple s * ·) h1.symm
    simpa [mul_assoc, cs.simple_mul_simple_cancel_left] using h2
  have hstep_x' : δ z y = cs.simple s * δ x' y := by
    have h1 := cs.dist_step_left_of_not_isLeftDescent hmin_z (cs.simpleAdj_iff.mp hx'z)
    have h2 := congrArg (cs.simple s * ·) h1.symm
    simpa [mul_assoc, cs.simple_mul_simple_cancel_left] using h2
  obtain ⟨p'', hp''⟩ := cs.exists_strictGalleryChain_of_isReduced hv'' hprod''
  have h1 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_left_step
    hxz hstep_x hv hp hv'' hp'' i
  have h2 := cs.chamberDist_getD_eq_of_isStrictGalleryChain_left_step
    hx'z hstep_x' hv' hp' hv'' hp'' i
  calc
    cs.chamberDist δ (p.getD i y) (p'.getD i y)
      ≤ cs.chamberDist δ (p.getD i y) (p''.getD i y) +
          cs.chamberDist δ (p''.getD i y) (p'.getD i y) :=
        cs.chamberDist_triangle δ _ _ _
    _ = cs.chamberDist δ (p.getD i y) (p''.getD i y) +
          cs.chamberDist δ (p'.getD i y) (p''.getD i y) := by
        rw [cs.chamberDist_comm δ (p''.getD i y) (p'.getD i y)]
    _ = cs.length ((cs.wordProd (v.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) +
          cs.length ((cs.wordProd (v'.take i))⁻¹ * cs.simple s * cs.wordProd (v''.take i)) := by
        rw [h1, h2]

end GalleryFellowTraveller

/-! ### 3. Building Automorphisms -/

section BuildingAutomorphisms

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- A bijection `f : C ≃ C` is a **(possibly type-permuting) building automorphism** of `(C, δ)`
if there exists a diagram automorphism `θ : B ≃ B` of `M` such that
`δ (f x) (f y) = cs.diagramAut θ hθ (δ x y)` for all `x, y : C`. -/
def IsBuildingAut (δ : C → C → W) (f : C ≃ C) : Prop :=
  ∃ (θ : B ≃ B) (hθ : M.IsDiagramAutomorphism θ),
    ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ hθ (δ x y)

/-- Definitional unfolding of `cs.IsBuildingAut δ f`. -/
theorem isBuildingAut_def (δ : C → C → W) (f : C ≃ C) :
    cs.IsBuildingAut δ f =
      (∃ (θ : B ≃ B) (hθ : M.IsDiagramAutomorphism θ),
        ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ hθ (δ x y)) := (rfl)

/-- Logical characterization of `cs.IsBuildingAut δ f`. -/
@[grind =] theorem isBuildingAut_iff {δ : C → C → W} {f : C ≃ C} :
    cs.IsBuildingAut δ f ↔
      ∃ (θ : B ≃ B) (hθ : M.IsDiagramAutomorphism θ),
        ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ hθ (δ x y) := Iff.rfl

/-- In a nonempty Weyl-distance building, the diagram automorphism `θ : B ≃ B` induced by a
building automorphism `f : C ≃ C` is unique. -/
theorem IsBuildingAut.unique_diagramAut {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Nonempty C] {f : C ≃ C}
    {θ₁ θ₂ : B ≃ B} {hθ₁ : M.IsDiagramAutomorphism θ₁} {hθ₂ : M.IsDiagramAutomorphism θ₂}
    (hf₁ : ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ₁ hθ₁ (δ x y))
    (hf₂ : ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ₂ hθ₂ (δ x y)) : θ₁ = θ₂ := by
  obtain ⟨x⟩ := ‹Nonempty C›
  ext i
  obtain ⟨y, hxy, -⟩ := IsWeylBuilding.exists_step_right (cs := cs) (δ := δ) x x i
  have h1 := hf₁ x y
  have h2 := hf₂ x y
  rw [hxy, cs.diagramAut_simple] at h1 h2
  exact cs.simple_injective (h1.symm.trans h2)

/-- A chosen diagram automorphism `B ≃ B` witnessing `cs.IsBuildingAut δ f` (uniquely determined
when `[Nonempty C]` by `IsBuildingAut.unique_diagramAut`). -/
noncomputable def IsBuildingAut.diagramEquiv {cs : CoxeterSystem M W} {δ : C → C → W}
    {f : C ≃ C} (hf : cs.IsBuildingAut δ f) : B ≃ B := hf.choose

/-- `hf.diagramEquiv` is a diagram automorphism of `M`. -/
theorem IsBuildingAut.isDiagramAutomorphism_diagramEquiv {cs : CoxeterSystem M W}
    {δ : C → C → W} {f : C ≃ C} (hf : cs.IsBuildingAut δ f) :
    M.IsDiagramAutomorphism hf.diagramEquiv := hf.choose_spec.choose

/-- A building automorphism `f` intertwines `δ` with `cs.diagramAut` of `hf.diagramEquiv`. -/
theorem IsBuildingAut.map_dist {cs : CoxeterSystem M W} {δ : C → C → W}
    {f : C ≃ C} (hf : cs.IsBuildingAut δ f) (x y : C) :
    δ (f x) (f y) = cs.diagramAut hf.diagramEquiv hf.isDiagramAutomorphism_diagramEquiv (δ x y) :=
  hf.choose_spec.choose_spec x y

/-- Every building automorphism preserves numerical chamber distance. -/
@[simp] theorem IsBuildingAut.chamberDist_eq {cs : CoxeterSystem M W} {δ : C → C → W}
    {f : C ≃ C} (hf : cs.IsBuildingAut δ f) (x y : C) :
    cs.chamberDist δ (f x) (f y) = cs.chamberDist δ x y := by
  rw [cs.chamberDist_def, cs.chamberDist_def, hf.map_dist, cs.length_diagramAut]

/-- The identity bijection on `C` is a building automorphism. -/
@[simp] theorem IsBuildingAut.refl (δ : C → C → W) : cs.IsBuildingAut δ (Equiv.refl C) :=
  ⟨Equiv.refl B, M.isDiagramAutomorphism_refl, fun x y ↦ by simp⟩

/-- On a nonempty building, the diagram automorphism of `Equiv.refl C` is `Equiv.refl B`. -/
@[simp] theorem IsBuildingAut.diagramEquiv_refl {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Nonempty C] :
    (IsBuildingAut.refl cs δ).diagramEquiv = Equiv.refl B :=
  IsBuildingAut.unique_diagramAut (IsBuildingAut.refl cs δ).map_dist
    (hθ₂ := M.isDiagramAutomorphism_refl) (fun x y ↦ by simp)

/-- The inverse of a building automorphism is a building automorphism. -/
theorem IsBuildingAut.symm {cs : CoxeterSystem M W} {δ : C → C → W} {f : C ≃ C}
    (hf : cs.IsBuildingAut δ f) : cs.IsBuildingAut δ f.symm := by
  obtain ⟨θ, hθ, hmap⟩ := hf
  refine ⟨θ.symm, hθ.symm, fun x y ↦ ?_⟩
  have h := hmap (f.symm x) (f.symm y)
  simp only [Equiv.apply_symm_apply] at h
  rw [h, cs.diagramAut_symm_diagramAut]

/-- On a nonempty building, the diagram automorphism of `f.symm` is `hf.diagramEquiv.symm`. -/
@[simp] theorem IsBuildingAut.diagramEquiv_symm {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Nonempty C] {f : C ≃ C} (hf : cs.IsBuildingAut δ f) :
    hf.symm.diagramEquiv = hf.diagramEquiv.symm :=
  IsBuildingAut.unique_diagramAut hf.symm.map_dist
    (hθ₂ := hf.isDiagramAutomorphism_diagramEquiv.symm) fun x y ↦ by
      have h := hf.map_dist (f.symm x) (f.symm y)
      simp only [Equiv.apply_symm_apply] at h
      rw [h, cs.diagramAut_symm_diagramAut]

/-- The composition of two building automorphisms is a building automorphism. -/
theorem IsBuildingAut.trans {cs : CoxeterSystem M W} {δ : C → C → W} {f g : C ≃ C}
    (hf : cs.IsBuildingAut δ f) (hg : cs.IsBuildingAut δ g) :
    cs.IsBuildingAut δ (f.trans g) := by
  obtain ⟨θ₁, hθ₁, hmap₁⟩ := hf
  obtain ⟨θ₂, hθ₂, hmap₂⟩ := hg
  refine ⟨θ₁.trans θ₂, hθ₁.trans hθ₂, fun x y ↦ ?_⟩
  simp only [Equiv.trans_apply]
  rw [hmap₂, hmap₁, cs.diagramAut_apply_diagramAut]

/-- On a nonempty building, the diagram automorphism of `f.trans g` is
`hf.diagramEquiv.trans hg.diagramEquiv`. -/
@[simp] theorem IsBuildingAut.diagramEquiv_trans {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Nonempty C] {f g : C ≃ C}
    (hf : cs.IsBuildingAut δ f) (hg : cs.IsBuildingAut δ g) :
    (hf.trans hg).diagramEquiv = hf.diagramEquiv.trans hg.diagramEquiv :=
  IsBuildingAut.unique_diagramAut (hf.trans hg).map_dist
    (hθ₂ := hf.isDiagramAutomorphism_diagramEquiv.trans hg.isDiagramAutomorphism_diagramEquiv)
    fun x y ↦ by
      simp only [Equiv.trans_apply]
      rw [hg.map_dist, hf.map_dist, cs.diagramAut_apply_diagramAut]

private lemma mem_parabolic_image_diagramAut_iff {θ : B ≃ B} (hθ : M.IsDiagramAutomorphism θ)
    {J : Set B} {w : W} :
    cs.diagramAut θ hθ w ∈ cs.parabolic (θ '' J) ↔ w ∈ cs.parabolic J := by
  constructor
  · intro h
    obtain ⟨ω, hωJ, hωprod⟩ := cs.exists_wordProd_eq_of_mem_parabolic h
    have hmap : cs.wordProd (ω.map θ.symm) = w := by
      have h1 := congrArg (cs.diagramAut θ.symm hθ.symm) hωprod
      simpa [cs.diagramAut_wordProd] using h1
    rw [← hmap]
    refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    obtain ⟨k, hk, rfl⟩ := hωJ j hj
    simpa using hk
  · intro h
    obtain ⟨ω, hωJ, hωprod⟩ := cs.exists_wordProd_eq_of_mem_parabolic h
    rw [← hωprod, cs.diagramAut_wordProd]
    refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact ⟨j, hωJ j hj, rfl⟩

/-- A building automorphism `f` with diagram automorphism `θ` maps every `J`-residue
`cs.buildingResidue δ J c` onto the `(θ '' J)`-residue `cs.buildingResidue δ (θ '' J) (f c)`. -/
theorem IsBuildingAut.image_buildingResidue {cs : CoxeterSystem M W} {δ : C → C → W}
    {f : C ≃ C} {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ}
    (hf : ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ hθ (δ x y)) (J : Set B) (c : C) :
    f '' cs.buildingResidue δ J c = cs.buildingResidue δ (θ '' J) (f c) := by
  ext y
  simp only [Set.mem_image, cs.mem_buildingResidue_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hf c x]
    exact (cs.mem_parabolic_image_diagramAut_iff hθ).mpr hx
  · intro hy
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    have h1 : δ (f c) (f (f.symm y)) ∈ cs.parabolic (θ '' J) := by simpa using hy
    rw [hf c (f.symm y)] at h1
    exact (cs.mem_parabolic_image_diagramAut_iff hθ).mp h1

/-- A building automorphism `f` with diagram automorphism `θ` maps every `i`-panel
`cs.panel δ i c` onto the `(θ i)`-panel `cs.panel δ (θ i) (f c)`. -/
theorem IsBuildingAut.image_panel {cs : CoxeterSystem M W} {δ : C → C → W}
    {f : C ≃ C} {θ : B ≃ B} {hθ : M.IsDiagramAutomorphism θ}
    (hf : ∀ x y : C, δ (f x) (f y) = cs.diagramAut θ hθ (δ x y)) (i : B) (c : C) :
    f '' cs.panel δ i c = cs.panel δ (θ i) (f c) := by
  rw [← cs.buildingResidue_singleton, ← cs.buildingResidue_singleton,
    ← Set.image_singleton (f := θ)]
  exact IsBuildingAut.image_buildingResidue hf {i} c

end BuildingAutomorphisms

/-! ### 4. Uniform Building Lattices and Local Finiteness -/

section UniformLattices

open scoped Pointwise

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {C : Type*}

/-- A group `Γ` acting on a chamber set `C` is a **uniform building lattice** on `(C, δ)` if:
1. every `γ : Γ` acts by a building automorphism `MulAction.toPerm γ`,
2. the action is cocompact (`Finite (MulAction.orbitRel.Quotient Γ C)`), and
3. every spherical parabolic residue (i.e., `J : Set B` with `Finite (cs.parabolic J)`) has finite
   setwise stabilizer in `Γ`. -/
def IsUniformBuildingLattice (δ : C → C → W) (Γ : Type*) [Group Γ] [MulAction Γ C] : Prop :=
  (∀ γ : Γ, cs.IsBuildingAut δ (MulAction.toPerm γ)) ∧
  Finite (MulAction.orbitRel.Quotient Γ C) ∧
  (∀ (J : Set B), Finite (cs.parabolic J) → ∀ c : C,
    {γ : Γ | γ • cs.buildingResidue δ J c = cs.buildingResidue δ J c}.Finite)

/-- Definitional unfolding of `cs.IsUniformBuildingLattice δ Γ`. -/
theorem isUniformBuildingLattice_def (δ : C → C → W) (Γ : Type*) [Group Γ] [MulAction Γ C] :
    cs.IsUniformBuildingLattice δ Γ =
      ((∀ γ : Γ, cs.IsBuildingAut δ (MulAction.toPerm γ)) ∧
        Finite (MulAction.orbitRel.Quotient Γ C) ∧
        (∀ (J : Set B), Finite (cs.parabolic J) → ∀ c : C,
          {γ : Γ | γ • cs.buildingResidue δ J c = cs.buildingResidue δ J c}.Finite)) := (rfl)

/-- Logical characterization of `cs.IsUniformBuildingLattice δ Γ`. -/
@[grind =] theorem isUniformBuildingLattice_iff {δ : C → C → W} {Γ : Type*}
    [Group Γ] [MulAction Γ C] :
    cs.IsUniformBuildingLattice δ Γ ↔
      (∀ γ : Γ, cs.IsBuildingAut δ (MulAction.toPerm γ)) ∧
      Finite (MulAction.orbitRel.Quotient Γ C) ∧
      (∀ (J : Set B), Finite (cs.parabolic J) → ∀ c : C,
        {γ : Γ | γ • cs.buildingResidue δ J c = cs.buildingResidue δ J c}.Finite) := Iff.rfl

private lemma finite_parabolic_empty : Finite (cs.parabolic (∅ : Set B)) := by
  have : Subsingleton (cs.parabolic (∅ : Set B)) := ⟨fun a b ↦ by
    ext
    have ha : (a : W) = 1 := Subgroup.mem_bot.mp (cs.parabolic_empty ▸ a.property)
    have hb : (b : W) = 1 := Subgroup.mem_bot.mp (cs.parabolic_empty ▸ b.property)
    rw [ha, hb]⟩
  exact Finite.of_subsingleton

private lemma finite_parabolic_singleton (i : B) : Finite (cs.parabolic ({i} : Set B)) := by
  have hsub : (cs.parabolic ({i} : Set B) : Set W) ⊆ {1, cs.simple i} := by
    intro w hw
    obtain ⟨ω, hred, hω, hprod⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hw
    cases ω with
    | nil => left; simpa using hprod.symm
    | cons a ω' =>
      have ha : a = i := Set.mem_singleton_iff.mp (hω a List.mem_cons_self); subst ha
      cases ω' with
      | nil => right; simpa using hprod.symm
      | cons b ω'' =>
        have hb : b = a :=
          Set.mem_singleton_iff.mp (hω b (List.mem_cons_of_mem a List.mem_cons_self))
        subst hb
        exact False.elim ((List.isChain_cons_cons.mp hred.isChain_ne).1 rfl)
  exact Set.Finite.to_subtype (((Set.finite_singleton _).insert 1).subset hsub)

/-- **Finite chamber stabilizers**: every chamber has finite stabilizer under a uniform building
lattice. -/
theorem IsUniformBuildingLattice.finite_stabilizer {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : cs.IsUniformBuildingLattice δ Γ) (c : C) :
    {γ : Γ | γ • c = c}.Finite := by
  have hfin := hΓ.2.2 ∅ cs.finite_parabolic_empty c
  convert hfin using 1
  ext γ
  simp [cs.buildingResidue_empty]

/-- **Local finiteness of panels**: in a finite-rank building admitting a uniform building lattice,
every `i`-panel is finite. -/
theorem IsUniformBuildingLattice.finite_panel {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Finite B] {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : cs.IsUniformBuildingLattice δ Γ) (i : B) (c : C) :
    (cs.panel δ i c).Finite := by
  classical
  have hquot : Finite (MulAction.orbitRel.Quotient Γ C) := hΓ.2.1
  let orbOf : C → MulAction.orbitRel.Quotient Γ C := Quotient.mk (MulAction.orbitRel Γ C)
  have hcover : cs.panel δ i c ⊆
      ⋃ q : MulAction.orbitRel.Quotient Γ C, {x ∈ cs.panel δ i c | orbOf x = q} := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨orbOf x, hx, rfl⟩
  refine (Set.finite_iUnion fun q ↦ ?_).subset hcover
  by_cases hne : ({x ∈ cs.panel δ i c | orbOf x = q} : Set C).Nonempty
  · obtain ⟨x₀, hx₀_panel, hx₀_q⟩ := hne
    have hsub_union : {x ∈ cs.panel δ i c | orbOf x = q} ⊆
        ⋃ j : B,
          {x ∈ cs.panel δ i c | ∃ γ : Γ, γ • x₀ = x ∧ (hΓ.1 γ).diagramEquiv j = i} := by
      intro x ⟨hx_p, hx_q⟩
      have hrel : (MulAction.orbitRel Γ C) x x₀ := Quotient.exact (hx_q.trans hx₀_q.symm)
      obtain ⟨γ, hγx⟩ := hrel
      refine Set.mem_iUnion.mpr ⟨(hΓ.1 γ).diagramEquiv.symm i, hx_p, γ, hγx, ?_⟩
      exact (hΓ.1 γ).diagramEquiv.apply_symm_apply i
    refine (Set.finite_iUnion fun j ↦ ?_).subset hsub_union
    by_cases hnej : ({x ∈ cs.panel δ i c |
        ∃ γ : Γ, γ • x₀ = x ∧ (hΓ.1 γ).diagramEquiv j = i} : Set C).Nonempty
    · obtain ⟨x₁, hx₁_p, γ₁, hγ₁x, hγ₁j⟩ := hnej
      have hfin_stab : {γ : Γ | γ • cs.buildingResidue δ {j} x₀ =
          cs.buildingResidue δ {j} x₀}.Finite :=
        hΓ.2.2 {j} (cs.finite_parabolic_singleton j) x₀
      have hsub_img : {x ∈ cs.panel δ i c |
          ∃ γ : Γ, γ • x₀ = x ∧ (hΓ.1 γ).diagramEquiv j = i} ⊆
          (fun γ : Γ ↦ (γ₁ * γ) • x₀) ''
            {γ : Γ | γ • cs.buildingResidue δ {j} x₀ = cs.buildingResidue δ {j} x₀} := by
        intro x ⟨hx_p, γ, hγx, hγj⟩
        refine ⟨γ₁⁻¹ * γ, ?_, by dsimp only; rw [← mul_assoc, mul_inv_cancel, one_mul]; exact hγx⟩
        have hpanel_γ : γ • cs.buildingResidue δ {j} x₀ = cs.buildingResidue δ {i} c := by
          have himg := IsBuildingAut.image_panel (hf := (hΓ.1 γ).map_dist) j x₀
          rw [hγj] at himg
          have hpx : cs.panel δ i (γ • x₀) = cs.panel δ i c :=
            (cs.panel_eq_panel_iff δ).mpr ((cs.equivalence_panelEquiv δ i).symm
              (cs.panelEquiv_iff.mpr (cs.mem_panel_iff.mp (hγx.symm ▸ hx_p))))
          simpa [cs.buildingResidue_singleton, hpx, ← Set.image_smul] using himg
        have hpanel_γ₁ : γ₁ • cs.buildingResidue δ {j} x₀ = cs.buildingResidue δ {i} c := by
          have himg := IsBuildingAut.image_panel (hf := (hΓ.1 γ₁).map_dist) j x₀
          rw [hγ₁j] at himg
          have hpx : cs.panel δ i (γ₁ • x₀) = cs.panel δ i c :=
            (cs.panel_eq_panel_iff δ).mpr ((cs.equivalence_panelEquiv δ i).symm
              (cs.panelEquiv_iff.mpr (cs.mem_panel_iff.mp (hγ₁x.symm ▸ hx₁_p))))
          simpa [cs.buildingResidue_singleton, hpx, ← Set.image_smul] using himg
        change (γ₁⁻¹ * γ) • cs.buildingResidue δ {j} x₀ = cs.buildingResidue δ {j} x₀
        rw [mul_smul, hpanel_γ, ← hpanel_γ₁, inv_smul_smul]
      exact (hfin_stab.image _).subset hsub_img
    · rw [Set.not_nonempty_iff_eq_empty] at hnej
      rw [hnej]
      exact Set.finite_empty
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- **Local finiteness of chamber balls**: in a finite-rank building admitting a uniform building
lattice, every closed chamber metric ball `{x : C | cs.chamberDist δ c x ≤ R}` is finite. -/
theorem IsUniformBuildingLattice.finite_chamberBall {cs : CoxeterSystem M W} {δ : C → C → W}
    [cs.IsWeylBuilding δ] [Finite B] {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : cs.IsUniformBuildingLattice δ Γ) (c : C) (R : ℕ) :
    {x : C | cs.chamberDist δ c x ≤ R}.Finite := by
  induction R with
  | zero =>
    have heq : {x : C | cs.chamberDist δ c x ≤ 0} = {c} := by
      ext x
      simp [eq_comm]
    rw [heq]
    exact Set.finite_singleton c
  | succ R ih =>
    have hsub : {x : C | cs.chamberDist δ c x ≤ R + 1} ⊆
        {x : C | cs.chamberDist δ c x ≤ R} ∪
          ⋃ y ∈ {x : C | cs.chamberDist δ c x ≤ R}, ⋃ i : B, cs.panel δ i y := by
      intro x hx
      have hx_le : cs.chamberDist δ c x ≤ R + 1 := hx
      by_cases hle : cs.chamberDist δ c x ≤ R
      · exact Or.inl hle
      · right
        have hlen : cs.chamberDist δ c x = R + 1 := by omega
        obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced (δ c x)
        have hωlen : ω.length = R + 1 := by
          rw [← hω.eq, ← hprod, ← cs.chamberDist_def, hlen]
        have hω_ne : ω ≠ [] := fun h ↦ by simp [h] at hωlen
        let ω' := ω.dropLast
        let i := ω.getLast hω_ne
        have hω_eq : ω = ω' ++ [i] := (List.dropLast_append_getLast hω_ne).symm
        obtain ⟨γ, hγ⟩ := cs.exists_strictGalleryChain_of_isReduced hω hprod.symm
        rw [hω_eq] at hγ
        obtain ⟨y, γ₁, tail₂, -, hγ₁, hγ₂⟩ := cs.isStrictGalleryChain_append_iff.mp hγ
        rcases (cs.isStrictGalleryChain_cons δ i [] y x (y :: tail₂)).mp hγ₂ with
          ⟨u, γ₂', -, hyu, hnil⟩
        rcases (cs.isStrictGalleryChain_nil δ u x γ₂').mp hnil with ⟨-, rfl⟩
        have hω'len : ω'.length = R := by
          have h1 := congrArg List.length hω_eq
          simp only [List.length_append, List.length_singleton] at h1
          omega
        have hy_ball : cs.chamberDist δ c y ≤ R :=
          (cs.chamberDist_le_length_of_isGalleryChain hγ₁.isGalleryChain).trans_eq hω'len
        exact Set.mem_iUnion₂.mpr ⟨y, hy_ball,
          Set.mem_iUnion.mpr ⟨i, cs.mem_panel_iff.mpr (Or.inr (cs.simpleAdj_iff.mp hyu))⟩⟩
    exact (ih.union (ih.biUnion fun y _ ↦ Set.finite_iUnion fun i ↦ hΓ.finite_panel i y)).subset
      hsub

/-- **Thin non-vacuity witness**: for every Coxeter system `cs : CoxeterSystem M W`, the group `W`
acting on the standard thin Coxeter building `(W, cs.thinDist)` by left multiplication is a uniform
building lattice. -/
theorem isUniformBuildingLattice_thinDist :
    cs.IsUniformBuildingLattice cs.thinDist W := by
  refine ⟨fun w ↦ ?_, ?_, fun J hJ c ↦ ?_⟩
  · refine ⟨Equiv.refl B, M.isDiagramAutomorphism_refl, fun x y ↦ ?_⟩
    simp [mul_assoc]
  · have : Subsingleton (MulAction.orbitRel.Quotient W W) := ⟨fun a b ↦ by
      induction a using Quotient.inductionOn with
      | _ x =>
        induction b using Quotient.inductionOn with
        | _ y =>
          exact Quotient.sound ⟨x * y⁻¹, by simp⟩⟩
    exact Finite.of_subsingleton
  · have hsub : {w : W | w • cs.buildingResidue cs.thinDist J c =
        cs.buildingResidue cs.thinDist J c} ⊆
        (fun p : cs.parabolic J ↦ c * p.val * c⁻¹) '' Set.univ := by
      intro w hw
      have hc_mem : w • c ∈ cs.buildingResidue cs.thinDist J c := by
        rw [← hw]
        exact Set.smul_mem_smul_set (cs.self_mem_buildingResidue cs.thinDist J c)
      rw [cs.mem_buildingResidue_iff, cs.thinDist_apply] at hc_mem
      refine ⟨⟨c⁻¹ * (w • c), hc_mem⟩, Set.mem_univ _, ?_⟩
      change c * (c⁻¹ * (w * c)) * c⁻¹ = w
      group
    exact (Set.finite_univ.image _).subset hsub

/-- **Thick non-vacuity witness**: `Equiv.Perm (Fin 3)` acting on the rank-one thick building
`(Fin 3, rankOneThickDist)` over `TauCeti.permCoxeterSystem 2` is a uniform building lattice. -/
theorem isUniformBuildingLattice_rankOneThickDist :
    (TauCeti.permCoxeterSystem 2).IsUniformBuildingLattice
      rankOneThickDist (Equiv.Perm (Fin 3)) := by
  refine ⟨fun σ ↦ ?_, inferInstance, fun _ _ _ ↦ Set.toFinite _⟩
  refine ⟨Equiv.refl _, (CoxeterMatrix.A (2 - 1)).isDiagramAutomorphism_refl, fun x y ↦ ?_⟩
  simp only [MulAction.toPerm_apply, Equiv.Perm.smul_def, diagramAut_refl, MulEquiv.refl_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
    rw [rankOneThickDist_of_ne hne, rankOneThickDist_of_ne hxy]

end UniformLattices

end CoxeterSystem
end

