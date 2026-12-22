module

public import PaperLib.Topology.Algebra.Group.BraconnierEquiv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Neighborhood Basis, Discrete Borel Structure, and Euclidean Classification for Braconnier Groups

Developing the Braconnier topology from `PaperLib.Topology.Algebra.Group.BraconnierEquiv` and
`PaperLib.Topology.Algebra.Group.Braconnier`:

1. **Identity-neighborhood basis**: For any topological group `G` (`[IsTopologicalGroup G]` /
   `[IsTopologicalAddGroup G]`) without Hausdorff or local compactness assumptions, the canonical
   neighborhoods `braconnierNhds G C W` (`C ⊆ G` compact, `W ∈ 𝓝 1` / `𝓝 0`) form a neighborhood
   basis of `1` in `G ≃ₜ* G` (pulled back from
   `TopologicalGroup.BraconnierAut.hasBasis_nhds_one_braconnier`) and in `G ≃ₜ+ G`.
2. **Discrete specialization and Borel measurability**: When `G` has `[DiscreteTopology G]`,
   point-evaluation fibers `{ψ | ψ x = y}` and preimages `{ψ | ψ x ∈ S}` are open, and under
   the Braconnier Borel space (`scoped[Braconnier]`) point evaluation at any fixed `x : G` is
   Borel measurable.
3. **`ℝ^d` and `GL_d(ℝ)` classification**: Every continuous additive automorphism of `ℝ^d`
   (`Fin d → ℝ`) promotes to a continuous `ℝ`-linear equivalence
   (`ContinuousAddEquiv.toRealLinearEquiv`) and is represented by left matrix multiplication by an
   element of `GL_d(ℝ)`.
4. **Concrete witnesses**: Neighborhood separation on `ℝ` (`scaleReal`) and `Multiplicative ℝ`
   (`invMultiplicativeReal`), discrete openness and measurability on `ℤ` (`negInt`), and a
   planar `GL_2(ℝ)` shear witness.

## Main declarations

- `ContinuousMulEquiv.braconnierNhds`, `ContinuousAddEquiv.braconnierNhds`,
  `ContinuousMulEquiv.braconnierNhds_def`, `ContinuousAddEquiv.braconnierNhds_def`,
  `ContinuousMulEquiv.mem_braconnierNhds_iff`, `ContinuousAddEquiv.mem_braconnierNhds_iff`,
  `ContinuousMulEquiv.hasBasis_nhds_one_braconnierNhds`,
  `ContinuousAddEquiv.hasBasis_nhds_one_braconnierNhds`
- `ContinuousMulEquiv.isOpen_setOf_apply_eq`, `ContinuousAddEquiv.isOpen_setOf_apply_eq`,
  `ContinuousMulEquiv.isOpen_setOf_apply_mem`, `ContinuousAddEquiv.isOpen_setOf_apply_mem`,
  `ContinuousMulEquiv.instMeasurableSpace`, `ContinuousAddEquiv.instMeasurableSpace`,
  `ContinuousMulEquiv.instBorelSpace`, `ContinuousAddEquiv.instBorelSpace`,
  `ContinuousMulEquiv.measurable_eval_const_of_discrete`,
  `ContinuousAddEquiv.measurable_eval_const_of_discrete`,
  `ContinuousMulEquiv.measurable_comp_eval_const_of_discrete`,
  `ContinuousAddEquiv.measurable_comp_eval_const_of_discrete`
- `ContinuousAddEquiv.toRealLinearEquiv`, `ContinuousAddEquiv.toRealLinearEquiv_apply`,
  `ContinuousAddEquiv.toRealLinearEquiv_symm_apply`,
  `ContinuousAddEquiv.toRealLinearEquiv_toContinuousAddEquiv`,
  `ContinuousAddEquiv.pi_real_exists_linearEquiv`, `ContinuousAddEquiv.pi_real_exists_gl`
- `ContinuousAddEquiv.scaleReal`, `ContinuousAddEquiv.scaleReal_apply`,
  `ContinuousAddEquiv.scaleReal_symm_apply`, `ContinuousAddEquiv.scaleReal_two_ne_one`,
  `ContinuousAddEquiv.scaleReal_braconnierNhds_witness`, `ContinuousAddEquiv.negInt`,
  `ContinuousAddEquiv.negInt_apply`, `ContinuousAddEquiv.int_discrete_witness`,
  `ContinuousMulEquiv.invMultiplicativeReal`, `ContinuousMulEquiv.invMultiplicativeReal_apply`,
  `ContinuousMulEquiv.invMultiplicativeReal_witness`,
  `ContinuousAddEquiv.shear_fin_two_real_gl_witness`

## References

* A. R. Mirotin, *Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue
  spaces*, arXiv:2506.14333 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped Braconnier Pointwise

/-! ### 1. Canonical Braconnier identity-neighborhood basis -/

namespace ContinuousMulEquiv

section BraconnierNhds

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- Canonical Braconnier identity neighborhood `𝒪(C, W)` associated to `C, W : Set G`:
`{ψ : G ≃ₜ* G | (∀ x ∈ C, ψ x * x⁻¹ ∈ W) ∧ (∀ x ∈ C, ψ.symm x * x⁻¹ ∈ W)}`. -/
def braconnierNhds (C W : Set G) : Set (G ≃ₜ* G) :=
  {ψ | (∀ x ∈ C, ψ x * x⁻¹ ∈ W) ∧ (∀ x ∈ C, ψ.symm x * x⁻¹ ∈ W)}

/-- Definitional unfolding of `ContinuousMulEquiv.braconnierNhds`. -/
theorem braconnierNhds_def (C W : Set G) :
    braconnierNhds G C W =
      {ψ : G ≃ₜ* G | (∀ x ∈ C, ψ x * x⁻¹ ∈ W) ∧ (∀ x ∈ C, ψ.symm x * x⁻¹ ∈ W)} := by
  rfl

variable {G}

/-- Membership characterization for `ContinuousMulEquiv.braconnierNhds`. -/
@[simp, grind =]
theorem mem_braconnierNhds_iff {C W : Set G} {ψ : G ≃ₜ* G} :
    ψ ∈ braconnierNhds G C W ↔
      (∀ x ∈ C, ψ x * x⁻¹ ∈ W) ∧ (∀ x ∈ C, ψ.symm x * x⁻¹ ∈ W) := Iff.rfl

/-- **Fundamental identity-neighborhood basis theorem for the Braconnier topology**: for any
topological group `G`, the sets `braconnierNhds G C W` (`C` compact, `W ∈ 𝓝 1`) form a
neighborhood basis of `1 : G ≃ₜ* G`, obtained by pulling back
`TopologicalGroup.BraconnierAut.hasBasis_nhds_one_braconnier` along
`ContinuousMulEquiv.braconnierAutHomeomorph`. -/
theorem hasBasis_nhds_one_braconnierNhds [IsTopologicalGroup G] :
    (𝓝 (1 : G ≃ₜ* G)).HasBasis
      (fun p : Set G × Set G ↦ IsCompact p.1 ∧ p.2 ∈ 𝓝 (1 : G))
      (fun p ↦ braconnierNhds G p.1 p.2) := by
  have heq : (fun p : Set G × Set G ↦ braconnierNhds G p.1 p.2) =
      fun p ↦ (braconnierAutHomeomorph G) ⁻¹'
        TopologicalGroup.BraconnierAut.braconnierNbhd p.1 p.2 := by
    ext p ψ
    simp only [mem_preimage, mem_braconnierNhds_iff,
      TopologicalGroup.BraconnierAut.mem_braconnierNbhd_iff,
      TopologicalGroup.BraconnierAut.inv_apply, braconnierAutHomeomorph_def, forall_and]
    rfl
  rw [heq, (braconnierAutHomeomorph G).isInducing.nhds_eq_comap, braconnierAutHomeomorph_one]
  exact TopologicalGroup.BraconnierAut.hasBasis_nhds_one_braconnier.comap
    (braconnierAutHomeomorph G)

end BraconnierNhds

end ContinuousMulEquiv

namespace ContinuousAddEquiv

section BraconnierNhds

variable (G : Type*) [AddGroup G] [TopologicalSpace G]

/-- Canonical Braconnier identity neighborhood `𝒪(C, W)` associated to `C, W : Set G`:
`{ψ : G ≃ₜ+ G | (∀ x ∈ C, ψ x - x ∈ W) ∧ (∀ x ∈ C, ψ.symm x - x ∈ W)}`. -/
def braconnierNhds (C W : Set G) : Set (G ≃ₜ+ G) :=
  {ψ | (∀ x ∈ C, ψ x - x ∈ W) ∧ (∀ x ∈ C, ψ.symm x - x ∈ W)}

/-- Definitional unfolding of `ContinuousAddEquiv.braconnierNhds`. -/
theorem braconnierNhds_def (C W : Set G) :
    braconnierNhds G C W =
      {ψ : G ≃ₜ+ G | (∀ x ∈ C, ψ x - x ∈ W) ∧ (∀ x ∈ C, ψ.symm x - x ∈ W)} := by
  rfl

variable {G}

/-- Membership characterization for `ContinuousAddEquiv.braconnierNhds`. -/
@[simp, grind =]
theorem mem_braconnierNhds_iff {C W : Set G} {ψ : G ≃ₜ+ G} :
    ψ ∈ braconnierNhds G C W ↔
      (∀ x ∈ C, ψ x - x ∈ W) ∧ (∀ x ∈ C, ψ.symm x - x ∈ W) := Iff.rfl

private def multToAdd (φ : Multiplicative G ≃ₜ* Multiplicative G) : G ≃ₜ+ G where
  toFun x := Multiplicative.toAdd (φ (Multiplicative.ofAdd x))
  invFun x := Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    change Multiplicative.toAdd (φ (Multiplicative.ofAdd x * Multiplicative.ofAdd y)) = _
    rw [map_mul]; rfl
  continuous_toFun := φ.continuous_toFun
  continuous_invFun := φ.continuous_invFun

private def addToMult (ψ : G ≃ₜ+ G) : Multiplicative G ≃ₜ* Multiplicative G where
  toFun x := Multiplicative.ofAdd (ψ (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (ψ.symm (Multiplicative.toAdd x))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (ψ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add]; rfl
  continuous_toFun := ψ.continuous_toFun
  continuous_invFun := ψ.continuous_invFun

private def multHomeomorph : (Multiplicative G ≃ₜ* Multiplicative G) ≃ₜ (G ≃ₜ+ G) where
  toFun := multToAdd
  invFun := addToMult
  left_inv _ := by ext _; rfl
  right_inv _ := by ext _; rfl
  continuous_toFun := by
    let eG : Multiplicative G ≃ₜ G :=
      ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_toAdd, continuous_ofAdd⟩
    have heq : (ContinuousAddEquiv.toHomeomorph : (G ≃ₜ+ G) → (G ≃ₜ G)) ∘ multToAdd =
        Homeomorph.homeoCongr eG ∘
          (ContinuousMulEquiv.toHomeomorph :
            (Multiplicative G ≃ₜ* Multiplicative G) →
              (Multiplicative G ≃ₜ Multiplicative G)) := by
      ext φ x
      change Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) =
        (Homeomorph.homeoCongr eG φ.toHomeomorph) x
      rw [Homeomorph.homeoCongr_apply_apply]; rfl
    rw [isInducing_toHomeomorph.continuous_iff, heq]
    exact (Homeomorph.continuous_homeoCongr eG).comp
      (ContinuousMulEquiv.continuous_toHomeomorph (G := Multiplicative G))
  continuous_invFun := by
    let eG : G ≃ₜ Multiplicative G :=
      ⟨⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        continuous_ofAdd, continuous_toAdd⟩
    have heq : (ContinuousMulEquiv.toHomeomorph :
          (Multiplicative G ≃ₜ* Multiplicative G) →
            (Multiplicative G ≃ₜ Multiplicative G)) ∘ addToMult =
        Homeomorph.homeoCongr eG ∘ (ContinuousAddEquiv.toHomeomorph : (G ≃ₜ+ G) → (G ≃ₜ G)) := by
      ext ψ x
      change Multiplicative.ofAdd (ψ (Multiplicative.toAdd x)) =
        (Homeomorph.homeoCongr eG ψ.toHomeomorph) x
      rw [Homeomorph.homeoCongr_apply_apply]; rfl
    rw [ContinuousMulEquiv.isInducing_toHomeomorph (G := Multiplicative G) |>.continuous_iff, heq]
    exact (Homeomorph.continuous_homeoCongr eG).comp continuous_toHomeomorph

private theorem multHomeomorph_apply (φ : Multiplicative G ≃ₜ* Multiplicative G) (x : G) :
    (multHomeomorph (G := G) φ) x = Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) := rfl

private theorem multHomeomorph_symm_apply (ψ : G ≃ₜ+ G) (x : Multiplicative G) :
    ((multHomeomorph (G := G)).symm ψ) x =
      Multiplicative.ofAdd (ψ (Multiplicative.toAdd x)) := rfl

private theorem multHomeomorph_symm_symm_apply (ψ : G ≃ₜ+ G) (x : Multiplicative G) :
    ((multHomeomorph (G := G)).symm ψ).symm x =
      Multiplicative.ofAdd (ψ.symm (Multiplicative.toAdd x)) := rfl

private theorem multHomeomorph_apply_symm_apply
    (φ : Multiplicative G ≃ₜ* Multiplicative G) (x : G) :
    (multHomeomorph (G := G) φ).symm x =
      Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd x)) := rfl

/-- **Fundamental additive identity-neighborhood basis theorem for the Braconnier topology**: for
any topological additive group `G`, the sets `braconnierNhds G C W` (`C` compact, `W ∈ 𝓝 0`) form
a neighborhood basis of `1 : G ≃ₜ+ G`. -/
theorem hasBasis_nhds_one_braconnierNhds [IsTopologicalAddGroup G] :
    (𝓝 (1 : G ≃ₜ+ G)).HasBasis
      (fun p : Set G × Set G ↦ IsCompact p.1 ∧ p.2 ∈ 𝓝 (0 : G))
      (fun p ↦ braconnierNhds G p.1 p.2) := by
  let e := multHomeomorph (G := G)
  let eG : Multiplicative G ≃ₜ G :=
    ⟨⟨Multiplicative.toAdd, Multiplicative.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      continuous_toAdd, continuous_ofAdd⟩
  have he1 : e (1 : Multiplicative G ≃ₜ* Multiplicative G) = (1 : G ≃ₜ+ G) := by
    ext x; rfl
  have hnhds : 𝓝 (1 : G ≃ₜ+ G) = Filter.map e (𝓝 (1 : Multiplicative G ≃ₜ* Multiplicative G)) := by
    rw [← he1, e.map_nhds_eq]
  rw [hnhds]
  refine ((ContinuousMulEquiv.hasBasis_nhds_one_braconnierNhds
    (G := Multiplicative G)).map e).to_hasBasis ?_ ?_
  · rintro ⟨C, W⟩ ⟨hC, hW⟩
    have hW' : eG '' W ∈ 𝓝 (0 : G) := by
      have hmap := eG.map_nhds_eq (1 : Multiplicative G)
      change Filter.map eG (𝓝 (1 : Multiplicative G)) = 𝓝 (0 : G) at hmap
      rw [← hmap]
      exact Filter.image_mem_map hW
    refine ⟨(eG '' C, eG '' W), ⟨hC.image eG.continuous, hW'⟩, ?_⟩
    intro ψ hψ
    refine ⟨e.symm ψ, ContinuousMulEquiv.mem_braconnierNhds_iff.mpr ⟨?_, ?_⟩, e.apply_symm_apply ψ⟩
    · intro x hx
      obtain ⟨w, hwW, hweq⟩ := (mem_braconnierNhds_iff.mp hψ).1 (eG x) ⟨x, hx, rfl⟩
      rw [multHomeomorph_symm_apply]
      have hweq' : w = Multiplicative.ofAdd (ψ (Multiplicative.toAdd x)) * x⁻¹ := by
        apply Multiplicative.toAdd.injective
        simpa [eG, sub_eq_add_neg] using hweq
      exact hweq' ▸ hwW
    · intro x hx
      obtain ⟨w, hwW, hweq⟩ := (mem_braconnierNhds_iff.mp hψ).2 (eG x) ⟨x, hx, rfl⟩
      rw [multHomeomorph_symm_symm_apply]
      have hweq' : w = Multiplicative.ofAdd (ψ.symm (Multiplicative.toAdd x)) * x⁻¹ := by
        apply Multiplicative.toAdd.injective
        simpa [eG, sub_eq_add_neg] using hweq
      exact hweq' ▸ hwW
  · rintro ⟨C, W⟩ ⟨hC, hW⟩
    have hW' : eG.symm '' W ∈ 𝓝 (1 : Multiplicative G) := by
      have hmap := eG.symm.map_nhds_eq (0 : G)
      change Filter.map eG.symm (𝓝 (0 : G)) = 𝓝 (1 : Multiplicative G) at hmap
      rw [← hmap]
      exact Filter.image_mem_map hW
    refine ⟨(eG.symm '' C, eG.symm '' W), ⟨hC.image eG.symm.continuous, hW'⟩, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    refine mem_braconnierNhds_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨w, hwW, hweq⟩ :=
        (ContinuousMulEquiv.mem_braconnierNhds_iff.mp hψ).1 (eG.symm x) ⟨x, hx, rfl⟩
      rw [multHomeomorph_apply]
      have hweq' : w = Multiplicative.toAdd (ψ (Multiplicative.ofAdd x)) - x := by
        simpa [eG, sub_eq_add_neg] using congrArg Multiplicative.toAdd hweq
      exact hweq' ▸ hwW
    · obtain ⟨w, hwW, hweq⟩ :=
        (ContinuousMulEquiv.mem_braconnierNhds_iff.mp hψ).2 (eG.symm x) ⟨x, hx, rfl⟩
      rw [multHomeomorph_apply_symm_apply]
      have hweq' : w = Multiplicative.toAdd (ψ.symm (Multiplicative.ofAdd x)) - x := by
        simpa [eG, sub_eq_add_neg] using congrArg Multiplicative.toAdd hweq
      exact hweq' ▸ hwW

end BraconnierNhds

end ContinuousAddEquiv

/-! ### 2. Discrete specialization and Borel measurability -/

namespace ContinuousMulEquiv

section DiscreteSpecialization

variable {G : Type*} [Mul G] [TopologicalSpace G]

/-- When `G` is discrete, every pointwise-evaluation fiber `{ψ : G ≃ₜ* G | ψ x = y}` is open in
the Braconnier topology. -/
@[to_additive
  /-- When `G` is discrete, every pointwise-evaluation fiber `{ψ : G ≃ₜ+ G | ψ x = y}` is open in
  the Braconnier topology. -/]
theorem isOpen_setOf_apply_eq [DiscreteTopology G] (x y : G) :
    IsOpen {ψ : G ≃ₜ* G | ψ x = y} :=
  (isOpen_discrete {y}).preimage (continuous_evalConst x)

/-- When `G` is discrete, every pointwise-evaluation preimage `{ψ : G ≃ₜ* G | ψ x ∈ S}` is open
in the Braconnier topology. -/
@[to_additive
  /-- When `G` is discrete, every pointwise-evaluation preimage `{ψ : G ≃ₜ+ G | ψ x ∈ S}` is open
  in the Braconnier topology. -/]
theorem isOpen_setOf_apply_mem [DiscreteTopology G] (x : G) (S : Set G) :
    IsOpen {ψ : G ≃ₜ* G | ψ x ∈ S} :=
  (isOpen_discrete S).preimage (continuous_evalConst x)

/-- Borel measurable space on `G ≃ₜ* G` induced by the Braconnier topology. -/
@[to_additive (attr := instance_reducible)
  /-- Borel measurable space on `G ≃ₜ+ G` induced by the Braconnier topology. -/]
def instMeasurableSpace : MeasurableSpace (G ≃ₜ* G) :=
  @borel (G ≃ₜ* G) (instTopologicalSpace G)

/-- `G ≃ₜ* G` carries the Borel `σ`-algebra of the Braconnier topology. -/
@[to_additive
  /-- `G ≃ₜ+ G` carries the Borel `σ`-algebra of the Braconnier topology. -/]
theorem instBorelSpace :
    @BorelSpace (G ≃ₜ* G) (instTopologicalSpace G) (instMeasurableSpace (G := G)) :=
  @BorelSpace.mk (G ≃ₜ* G) (instTopologicalSpace G) (instMeasurableSpace (G := G)) rfl

end DiscreteSpecialization

end ContinuousMulEquiv

scoped[Braconnier] attribute [instance]
  ContinuousMulEquiv.instMeasurableSpace ContinuousAddEquiv.instMeasurableSpace
  ContinuousMulEquiv.instBorelSpace ContinuousAddEquiv.instBorelSpace

namespace ContinuousMulEquiv

section DiscreteMeasurability

variable {G : Type*} [Mul G] [TopologicalSpace G]

/-- When `G` is discrete, evaluation at any fixed `x : G` is Borel measurable on `G ≃ₜ* G`
into any measurable space structure on `G`. -/
@[to_additive
  /-- When `G` is discrete, evaluation at any fixed `x : G` is Borel measurable on `G ≃ₜ+ G`
  into any measurable space structure on `G`. -/]
theorem measurable_eval_const_of_discrete [DiscreteTopology G] [MeasurableSpace G] (x : G) :
    Measurable (fun ψ : G ≃ₜ* G ↦ ψ x) :=
  fun S _ ↦ (isOpen_setOf_apply_mem x S).measurableSet

/-- Composition of any measurable family `A : Ω → (G ≃ₜ* G)` evaluated at `x : G` with an
arbitrary map `f : G → α` is measurable when `G` has `[DiscreteTopology G]` and
`[DiscreteMeasurableSpace G]`. -/
@[to_additive
  /-- Composition of any measurable family `A : Ω → (G ≃ₜ+ G)` evaluated at `x : G` with an
  arbitrary map `f : G → α` is measurable when `G` has `[DiscreteTopology G]` and
  `[DiscreteMeasurableSpace G]`. -/]
theorem measurable_comp_eval_const_of_discrete {Ω α : Type*} [DiscreteTopology G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace Ω] [MeasurableSpace α]
    {A : Ω → (G ≃ₜ* G)} (hA : Measurable A) (f : G → α) (x : G) :
    Measurable (fun u ↦ f (A u x)) :=
  Measurable.of_discrete.comp ((measurable_eval_const_of_discrete x).comp hA)

end DiscreteMeasurability

end ContinuousMulEquiv

/-! ### 3. Continuous additive automorphisms of `ℝ^d` and `GL_d(ℝ)` -/

namespace ContinuousAddEquiv

section RealLinearEquiv

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F] [T2Space F]

/-- Reinterpret a continuous additive equivalence `φ : E ≃ₜ+ F` between real topological vector
spaces (`F` Hausdorff) as a continuous `ℝ`-linear equivalence via `AddMonoidHom.toRealLinearMap`. -/
def toRealLinearEquiv (φ : E ≃ₜ+ F) : E ≃L[ℝ] F :=
  { φ.toAddMonoidHom.toRealLinearMap φ.continuous_toFun with
    invFun := φ.symm
    left_inv := φ.left_inv
    right_inv := φ.right_inv
    continuous_toFun := φ.continuous_toFun
    continuous_invFun := φ.continuous_invFun }

/-- Evaluating `ContinuousAddEquiv.toRealLinearEquiv φ` agrees with `φ`. -/
@[simp, grind =]
theorem toRealLinearEquiv_apply (φ : E ≃ₜ+ F) (x : E) :
    φ.toRealLinearEquiv x = φ x := by rfl

/-- Evaluating `(ContinuousAddEquiv.toRealLinearEquiv φ).symm` agrees with `φ.symm`. -/
@[simp, grind =]
theorem toRealLinearEquiv_symm_apply (φ : E ≃ₜ+ F) (y : F) :
    φ.toRealLinearEquiv.symm y = φ.symm y := by rfl

/-- Forgetting `ℝ`-linearity on `φ.toRealLinearEquiv` recovers `φ`. -/
@[simp]
theorem toRealLinearEquiv_toContinuousAddEquiv (φ : E ≃ₜ+ F) :
    φ.toRealLinearEquiv.toContinuousAddEquiv = φ := by
  ext x; rfl

end RealLinearEquiv

/-- Every continuous additive automorphism `φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)` arises from a
continuous `ℝ`-linear equivalence `L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)` (constructed via
`AddMonoidHom.toRealLinearMap`). -/
theorem pi_real_exists_linearEquiv {d : ℕ}
    (φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)) :
    ∃ L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), L.toContinuousAddEquiv = φ :=
  ⟨φ.toRealLinearEquiv, φ.toRealLinearEquiv_toContinuousAddEquiv⟩

/-- Every continuous additive automorphism `φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)` is represented by
left matrix multiplication by an invertible matrix `A : Matrix.GeneralLinearGroup (Fin d) ℝ`. -/
theorem pi_real_exists_gl {d : ℕ}
    (φ : (Fin d → ℝ) ≃ₜ+ (Fin d → ℝ)) :
    ∃ A : Matrix.GeneralLinearGroup (Fin d) ℝ, ∀ x : Fin d → ℝ, φ x = A.val.mulVec x := by
  obtain ⟨L, rfl⟩ := pi_real_exists_linearEquiv φ
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := L.toLinearEquiv
  let A : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin d → ℝ)).symm e)
  refine ⟨A, fun x ↦ ?_⟩
  have hlin : Matrix.GeneralLinearGroup.toLin A =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ (Fin d → ℝ)).symm e :=
    Matrix.GeneralLinearGroup.toLin.apply_symm_apply _
  have he : (Matrix.GeneralLinearGroup.toLin A : (Fin d → ℝ) → (Fin d → ℝ)) x = e x := by
    rw [hlin]
    rfl
  change L.toContinuousAddEquiv x = A.val.mulVec x
  change (L : (Fin d → ℝ) → (Fin d → ℝ)) x = Matrix.mulVecLin A x
  rw [← Matrix.GeneralLinearGroup.toLin_apply A x, he]
  rfl

end ContinuousAddEquiv

/-! ### 4. Concrete positive and separation witnesses -/

namespace ContinuousAddEquiv

section Witnesses

/-- Scaling `x ↦ c * x` by a nonzero real `c` as a continuous additive automorphism of `ℝ`. -/
noncomputable def scaleReal (c : ℝ) (hc : c ≠ 0) : ℝ ≃ₜ+ ℝ where
  toFun x := c * x
  invFun x := c⁻¹ * x
  left_inv x := by simp [hc]
  right_inv x := by simp [hc]
  map_add' x y := mul_add c x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Pointwise evaluation of `ContinuousAddEquiv.scaleReal`. -/
@[simp, grind =]
theorem scaleReal_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    scaleReal c hc x = c * x := by rfl

/-- Inverse evaluation of `ContinuousAddEquiv.scaleReal`. -/
@[simp, grind =]
theorem scaleReal_symm_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ) :
    (scaleReal c hc).symm x = c⁻¹ * x := by rfl

/-- Doubling `x ↦ 2 * x` is a nontrivial element of `ℝ ≃ₜ+ ℝ`. -/
theorem scaleReal_two_ne_one : scaleReal 2 two_ne_zero ≠ 1 := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  simp only [scaleReal_apply, mul_one, one_apply] at h1
  norm_num at h1

/-- Braconnier neighborhood separation on `ℝ`: `scaleReal 2 two_ne_zero` lies outside
`braconnierNhds ℝ (Icc (-1) 1) (Ioo (-1 / 2) (1 / 2))`, whereas `scaleReal (5 / 4) _` belongs to
it and is still distinct from `1`. -/
theorem scaleReal_braconnierNhds_witness :
    scaleReal 2 two_ne_zero ∉
        braconnierNhds ℝ (Icc (-1 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
      scaleReal (5 / 4) (by norm_num) ∈
        braconnierNhds ℝ (Icc (-1 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
      scaleReal (5 / 4) (by norm_num) ≠ 1 := by
  refine ⟨fun hmem ↦ ?_, ?_, fun heq ↦ ?_⟩
  · have h1 := (mem_braconnierNhds_iff.mp hmem).1 1 ⟨by norm_num, by norm_num⟩
    simp only [scaleReal_apply, mul_one, mem_Ioo] at h1
    linarith
  · refine mem_braconnierNhds_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [scaleReal_apply, mem_Ioo]
      rw [mem_Icc] at hx
      constructor <;> linarith
    · simp only [scaleReal_symm_apply, mem_Ioo]
      rw [mem_Icc] at hx
      norm_num
      constructor <;> linarith
  · have h1 := DFunLike.congr_fun heq 1
    simp only [scaleReal_apply, mul_one, one_apply] at h1
    norm_num at h1

/-- Negation `n ↦ -n` as a continuous additive automorphism of `ℤ`. -/
def negInt : ℤ ≃ₜ+ ℤ where
  toFun n := -n
  invFun n := -n
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Pointwise evaluation of `ContinuousAddEquiv.negInt`. -/
@[simp, grind =]
theorem negInt_apply (n : ℤ) : negInt n = -n := by rfl

/-- Discrete Braconnier openness and measurability witness on `ℤ`: `{ψ : ℤ ≃ₜ+ ℤ | ψ 1 = -1}` is
an open neighborhood of `negInt` excluding `1`, `{(1 : ℤ ≃ₜ+ ℤ)}` is open, and evaluation at `1`
is Borel measurable. -/
theorem int_discrete_witness :
    negInt ≠ 1 ∧
      IsOpen {ψ : ℤ ≃ₜ+ ℤ | ψ 1 = -1} ∧
      negInt ∈ {ψ : ℤ ≃ₜ+ ℤ | ψ 1 = -1} ∧
      (1 : ℤ ≃ₜ+ ℤ) ∉ {ψ : ℤ ≃ₜ+ ℤ | ψ 1 = -1} ∧
      IsOpen {(1 : ℤ ≃ₜ+ ℤ)} ∧
      Measurable (fun ψ : ℤ ≃ₜ+ ℤ ↦ ψ 1) := by
  have h1open : IsOpen {(1 : ℤ ≃ₜ+ ℤ)} := by
    have heq : ({(1 : ℤ ≃ₜ+ ℤ)} : Set (ℤ ≃ₜ+ ℤ)) = {ψ : ℤ ≃ₜ+ ℤ | ψ 1 = 1} := by
      ext ψ
      simp only [mem_singleton_iff, mem_ofPred_eq]
      refine ⟨fun h ↦ h ▸ one_apply 1, fun h1 ↦ ?_⟩
      ext n
      exact DFunLike.congr_fun
        (AddMonoidHom.ext_int (show ψ.toAddMonoidHom 1 = AddMonoidHom.id ℤ 1 from h1)) n
    rw [heq]
    exact isOpen_setOf_apply_eq (1 : ℤ) (1 : ℤ)
  refine ⟨fun h ↦ ?_, isOpen_setOf_apply_eq (1 : ℤ) (-1 : ℤ), rfl, fun h ↦ ?_, h1open, ?_⟩
  · have h1 := DFunLike.congr_fun h 1
    simp at h1
  · simp only [mem_ofPred_eq, one_apply] at h
    omega
  · exact measurable_eval_const_of_discrete (1 : ℤ)

end Witnesses

end ContinuousAddEquiv

namespace ContinuousMulEquiv

section Witnesses

/-- Group inversion `x ↦ x⁻¹` on `Multiplicative ℝ` as a continuous multiplicative
automorphism. -/
def invMultiplicativeReal : Multiplicative ℝ ≃ₜ* Multiplicative ℝ where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := mul_comm x⁻¹ y⁻¹ ▸ mul_inv_rev x y
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

/-- Pointwise evaluation of `ContinuousMulEquiv.invMultiplicativeReal`. -/
@[simp, grind =]
theorem invMultiplicativeReal_apply (x : Multiplicative ℝ) :
    invMultiplicativeReal x = x⁻¹ := by rfl

/-- Witness in `Multiplicative ℝ ≃ₜ* Multiplicative ℝ`: `invMultiplicativeReal ≠ 1` and lies
outside `braconnierNhds (Multiplicative ℝ) (Multiplicative.ofAdd '' Icc (-1) 1)
(Multiplicative.ofAdd '' Ioo (-1 / 2) (1 / 2))`. -/
theorem invMultiplicativeReal_witness :
    invMultiplicativeReal ≠ 1 ∧
      invMultiplicativeReal ∉
        braconnierNhds (Multiplicative ℝ)
          (Multiplicative.ofAdd '' Icc (-1 : ℝ) 1)
          (Multiplicative.ofAdd '' Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℝ))
    simp only [invMultiplicativeReal_apply, TauCeti.ContinuousAut.one_apply] at h1
    have hval := congrArg Multiplicative.toAdd h1
    simp only [toAdd_inv, toAdd_ofAdd] at hval
    linarith
  · have hx := (mem_braconnierNhds_iff.mp hmem).1 (Multiplicative.ofAdd (1 : ℝ))
      ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    simp only [invMultiplicativeReal_apply, mem_image, mem_Ioo] at hx
    obtain ⟨t, ht, hteq⟩ := hx
    have hval := congrArg Multiplicative.toAdd hteq
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hval
    linarith [ht.1]

end Witnesses

end ContinuousMulEquiv

namespace ContinuousAddEquiv

/-- Concrete `GL_2(ℝ)` witness: the upper-triangular shear `(x₀, x₁) ↦ (x₀ + x₁, x₁)` on
`Fin 2 → ℝ` is a nontrivial continuous additive automorphism represented by an invertible `2 × 2`
matrix in `Matrix.GeneralLinearGroup (Fin 2) ℝ`. -/
theorem shear_fin_two_real_gl_witness :
    ∃ (φ : (Fin 2 → ℝ) ≃ₜ+ (Fin 2 → ℝ)) (A : Matrix.GeneralLinearGroup (Fin 2) ℝ),
      φ ≠ 1 ∧ (∀ x : Fin 2 → ℝ, φ x = A.val.mulVec x) ∧ A.val 0 1 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [M]
  let A : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hdet]; exact one_ne_zero)
  have hcont_mv : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, Continuous B.mulVec := fun B ↦ by
    have hfun : B.mulVec = fun x i ↦ B i 0 * x 0 + B i 1 * x 1 := by
      ext x i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hfun]
    exact continuous_pi fun i ↦
      (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))
  let φ : (Fin 2 → ℝ) ≃ₜ+ (Fin 2 → ℝ) :=
    { toFun := M.mulVecLin
      invFun := A⁻¹.val.mulVecLin
      left_inv := fun x ↦ by
        change A⁻¹.val.mulVec (M.mulVec x) = x
        rw [Matrix.mulVec_mulVec]
        have hmul : A⁻¹.val * M = 1 := A.inv_mul
        rw [hmul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change M.mulVec (A⁻¹.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec]
        have hmul : M * A⁻¹.val = 1 := A.mul_inv
        rw [hmul, Matrix.one_mulVec]
      map_add' := map_add M.mulVecLin
      continuous_toFun := hcont_mv M
      continuous_invFun := hcont_mv A⁻¹.val }
  refine ⟨φ, A, fun h ↦ ?_, fun x ↦ rfl, by simp [A, M]⟩
  · have h0 := congrArg (fun f : Fin 2 → ℝ ↦ f 0)
      (DFunLike.congr_fun h (fun j : Fin 2 ↦ if j = 1 then 1 else 0))
    simp only [φ, ContinuousAddEquiv.one_apply] at h0
    have hmul : M.mulVec (fun j : Fin 2 ↦ if j = 1 then 1 else 0) 0 = 1 := by
      simp [M, Matrix.mulVec, dotProduct]
    simp at h0
    linarith

end ContinuousAddEquiv
