module

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Generalized $\phi$-Cellular Automata and Curtis–Hedlund Theorems

This module develops generalized $\phi$-cellular automata $\tau : A^G \to A^H$ indexed by a
group homomorphism $\phi : H \to^\star G$, together with the prodiscrete shift action, cylinder
neighborhoods, pullback functoriality $\phi^\star$, quotient-kernel factorization through
$H / \ker(\phi)$, the Uniform Curtis–Hedlund Theorem, and the Linear Curtis–Hedlund Theorem.

## Main declarations

* `Dynamics.shiftAction`: left shift action $(g \cdot x)(g') = x(g^{-1} g')$ of a group `G` on
  `G → A`, bridged to `SymbolicDynamics.FullShift.mulShift g⁻¹` and proved continuous and
  uniformly continuous.
* `Dynamics.cylinderNeighborhood`: cylinder neighborhood $V(x, S)$ of configurations agreeing with
  `x` on a finite subset `S : Finset G`.
* `Dynamics.HasPhiMemorySet`, `Dynamics.IsPhiCellularAutomaton`, `Dynamics.IsPhiEquivariant`:
  $\phi$-cellular automata $\tau : (G → A) → (H → A)$ with finite memory set `S : Finset G`,
  equivariance, continuity in the prodiscrete topology, and characterization via constancy of
  $x \mapsto \tau(x)(1_H)$ on cylinders.
* `Dynamics.phiPullback`: contravariant pullback $\phi^\star(x) = x \circ \phi$ with injectivity,
  surjectivity, faithfulness, and composition identities.
* `Dynamics.IsPhiCellularAutomaton.comp`,
  `Dynamics.IsPhiCellularAutomaton.exists_quotient_factorization`: composition closure and
  factorization of any $\phi$-cellular automaton through $H / \ker(\phi)$.
* `Dynamics.IsPhiCellularAutomaton.uniformContinuous`,
  `Dynamics.isPhiCellularAutomaton_iff_uniformContinuous_and_isPhiEquivariant`: the Uniform
  Curtis–Hedlund Theorem characterizing $\phi$-cellular automata as uniformly continuous
  $\phi$-equivariant maps for the prodiscrete uniform structures.
* `Dynamics.IsLinearPhiCellularAutomaton`, `Dynamics.hasPhiMemorySet_isLinearMap_iff`,
  `Dynamics.isLinearPhiCellularAutomaton_tfae`: linear $\phi$-cellular automata over a field
  $\mathbb{K}$ and the 4-way Linear Curtis–Hedlund Theorem (linear $\phi$-cellular automaton,
  uniformly continuous, continuous, and continuous at $0$).
* Non-vacuity and separation witnesses on `Multiplicative ℤ` and `ZMod 2`.

## References

* Tawfiq Hamed, Mohammad Saleh, *On Cellular Automata*, arXiv:2502.19372 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set UniformSpace

namespace Dynamics

/-! ### Left shift action and cylinder neighborhoods -/

section ShiftAction

variable {A G : Type*} [Group G]

/-- Left shift action of a group `G` on configurations `G → A`, given by
`(shiftAction g x) g' = x (g⁻¹ * g')`. -/
def shiftAction (g : G) (x : G → A) : G → A :=
  fun g' ↦ x (g⁻¹ * g')

/-- Definitional expansion of `shiftAction`. -/
theorem shiftAction_def (g : G) (x : G → A) :
    shiftAction g x = fun g' ↦ x (g⁻¹ * g') := rfl

/-- Pointwise evaluation of `shiftAction`. -/
@[simp, grind =]
theorem shiftAction_apply (g : G) (x : G → A) (g' : G) :
    shiftAction g x g' = x (g⁻¹ * g') := rfl

/-- The identity element of `G` acts trivially on configurations. -/
@[simp]
theorem shiftAction_one (x : G → A) : shiftAction (1 : G) x = x := by
  funext g'
  simp

/-- `shiftAction` is a left group action on `G → A`. -/
theorem shiftAction_mul (g₁ g₂ : G) (x : G → A) :
    shiftAction (g₁ * g₂) x = shiftAction g₁ (shiftAction g₂ x) := by
  funext g'
  simp [mul_assoc]

/-- `shiftAction g x` coincides with `SymbolicDynamics.FullShift.mulShift g⁻¹ x`. -/
theorem shiftAction_eq_mulShift (g : G) (x : G → A) :
    shiftAction g x = SymbolicDynamics.FullShift.mulShift g⁻¹ x := rfl

/-- For each `g : G`, `shiftAction g` is continuous in the product topology on `G → A`. -/
@[fun_prop]
theorem continuous_shiftAction_apply [TopologicalSpace A] (g : G) :
    Continuous (shiftAction (A := A) g) :=
  continuous_pi fun g' ↦ continuous_apply (g⁻¹ * g')

/-- Joint continuity of the left shift action `G × (G → A) → (G → A)` when `G` is discrete. -/
theorem continuous_shiftAction [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace A] :
    Continuous (fun p : G × (G → A) ↦ shiftAction p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, x₀⟩
  have hpi : ContinuousAt (fun x : G → A ↦ shiftAction g₀ x) x₀ :=
    (continuous_shiftAction_apply g₀).continuousAt
  have hsnd : ContinuousAt (Prod.snd : G × (G → A) → (G → A)) (g₀, x₀) :=
    continuous_snd.continuousAt
  have hprod : ContinuousAt ((fun x : G → A ↦ shiftAction g₀ x) ∘ Prod.snd) (g₀, x₀) :=
    ContinuousAt.comp hpi hsnd
  refine hprod.congr ?_
  filter_upwards [prod_mem_nhds ((isOpen_discrete {g₀}).mem_nhds rfl) Filter.univ_mem] with p hp
  rcases hp with ⟨rfl, _⟩
  rfl

/-- For each `g : G`, `shiftAction g` is uniformly continuous in the product uniformity on
`G → A`. -/
theorem uniformContinuous_shiftAction_apply [UniformSpace A] (g : G) :
    UniformContinuous (shiftAction (A := A) g) :=
  uniformContinuous_pi.mpr fun g' ↦ Pi.uniformContinuous_proj (fun _ : G ↦ A) (g⁻¹ * g')

end ShiftAction

section Cylinders

variable {A G : Type*}

/-- Cylinder neighborhood $V(x, S)$ of configurations agreeing with `x` on a finite subset
`S : Finset G`. -/
def cylinderNeighborhood (x : G → A) (S : Finset G) : Set (G → A) :=
  {y | ∀ s ∈ S, y s = x s}

/-- Definitional expansion of `cylinderNeighborhood`. -/
theorem cylinderNeighborhood_def (x : G → A) (S : Finset G) :
    cylinderNeighborhood x S = {y | ∀ s ∈ S, y s = x s} := rfl

/-- Membership characterization for `cylinderNeighborhood`. -/
@[simp, grind =]
theorem mem_cylinderNeighborhood_iff {x y : G → A} {S : Finset G} :
    y ∈ cylinderNeighborhood x S ↔ ∀ s ∈ S, y s = x s := Iff.rfl

/-- Every configuration lies in its own cylinder neighborhood. -/
theorem self_mem_cylinderNeighborhood (x : G → A) (S : Finset G) :
    x ∈ cylinderNeighborhood x S := fun _ _ ↦ rfl

/-- `cylinderNeighborhood x S` coincides with `SymbolicDynamics.FullShift.cylinder S x`. -/
theorem cylinderNeighborhood_eq_cylinder (x : G → A) (S : Finset G) :
    cylinderNeighborhood x S = SymbolicDynamics.FullShift.cylinder S x := rfl

end Cylinders

/-! ### $\phi$-Cellular automata, equivariance, and pullback functoriality -/

section PhiCellularAutomata

variable {A G H : Type*} [Group G] [Group H]

/-- `HasPhiMemorySet φ τ S` asserts that `S : Finset G` is a finite memory set for `τ`, i.e.
there exists a local rule `μ : (S → A) → A` with
`τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.1)` for all `x : G → A` and `h : H`. -/
def HasPhiMemorySet (φ : H →* G) (τ : (G → A) → (H → A)) (S : Finset G) : Prop :=
  ∃ μ : (S → A) → A, ∀ (x : G → A) (h : H),
    τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.val)

/-- Definitional expansion of `HasPhiMemorySet`. -/
theorem hasPhiMemorySet_def (φ : H →* G) (τ : (G → A) → (H → A)) (S : Finset G) :
    HasPhiMemorySet φ τ S =
      (∃ μ : (S → A) → A, ∀ (x : G → A) (h : H),
        τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.val)) := rfl

/-- Logical characterization of `HasPhiMemorySet`. -/
@[simp, grind =]
theorem hasPhiMemorySet_iff {φ : H →* G} {τ : (G → A) → (H → A)} {S : Finset G} :
    HasPhiMemorySet φ τ S ↔
      ∃ μ : (S → A) → A, ∀ (x : G → A) (h : H),
        τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.val) := Iff.rfl

/-- A map `τ : (G → A) → (H → A)` is a **$\phi$-cellular automaton** for `φ : H →* G` if it
admits a finite memory set `S : Finset G`. -/
def IsPhiCellularAutomaton (φ : H →* G) (τ : (G → A) → (H → A)) : Prop :=
  ∃ S : Finset G, HasPhiMemorySet φ τ S

/-- Definitional expansion of `IsPhiCellularAutomaton`. -/
theorem isPhiCellularAutomaton_def (φ : H →* G) (τ : (G → A) → (H → A)) :
    IsPhiCellularAutomaton φ τ = (∃ S : Finset G, HasPhiMemorySet φ τ S) := rfl

/-- Logical characterization of `IsPhiCellularAutomaton`. -/
@[simp, grind =]
theorem isPhiCellularAutomaton_iff {φ : H →* G} {τ : (G → A) → (H → A)} :
    IsPhiCellularAutomaton φ τ ↔ ∃ S : Finset G, HasPhiMemorySet φ τ S := Iff.rfl

/-- Set-based finite-subset characterization of `IsPhiCellularAutomaton`. -/
theorem isPhiCellularAutomaton_iff_exists_finite_set {φ : H →* G} {τ : (G → A) → (H → A)} :
    IsPhiCellularAutomaton φ τ ↔
      ∃ S : Set G, S.Finite ∧ ∃ μ : (S → A) → A, ∀ (x : G → A) (h : H),
        τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.val) := by
  constructor
  · rintro ⟨S, μ, hτ⟩
    exact ⟨(S : Set G), S.finite_toSet, μ, hτ⟩
  · rintro ⟨S, hS, μ, hτ⟩
    refine ⟨hS.toFinset, fun p ↦ μ
        (fun s : S ↦ p ⟨s.val, hS.mem_toFinset.mpr s.property⟩), fun x h ↦ ?_⟩
    rw [hτ x h]

/-- A map `τ : (G → A) → (H → A)` is **$\phi$-equivariant** if
`τ (shiftAction (φ h) x) = shiftAction h (τ x)` for all `h : H` and `x : G → A`. -/
def IsPhiEquivariant (φ : H →* G) (τ : (G → A) → (H → A)) : Prop :=
  ∀ (h : H) (x : G → A), τ (shiftAction (φ h) x) = shiftAction h (τ x)

/-- Definitional expansion of `IsPhiEquivariant`. -/
theorem isPhiEquivariant_def (φ : H →* G) (τ : (G → A) → (H → A)) :
    IsPhiEquivariant φ τ =
      (∀ (h : H) (x : G → A), τ (shiftAction (φ h) x) = shiftAction h (τ x)) := rfl

/-- Logical characterization of `IsPhiEquivariant`. -/
@[simp, grind =]
theorem isPhiEquivariant_iff {φ : H →* G} {τ : (G → A) → (H → A)} :
    IsPhiEquivariant φ τ ↔
      ∀ (h : H) (x : G → A), τ (shiftAction (φ h) x) = shiftAction h (τ x) := Iff.rfl

/-- Every $\phi$-cellular automaton is $\phi$-equivariant. -/
theorem IsPhiCellularAutomaton.isPhiEquivariant {φ : H →* G} {τ : (G → A) → (H → A)}
    (hτ : IsPhiCellularAutomaton φ τ) : IsPhiEquivariant φ τ := by
  obtain ⟨S, μ, hmem⟩ := hτ
  intro h x
  funext h'
  rw [shiftAction_apply, hmem, hmem]
  congr 1
  funext s
  simp only [shiftAction_apply, map_inv, inv_inv, ← mul_assoc]
  rw [← map_inv, ← map_mul]

/-- Every $\phi$-cellular automaton is continuous for the prodiscrete topologies on `G → A` and
`H → A`. -/
theorem IsPhiCellularAutomaton.continuous [TopologicalSpace A] [DiscreteTopology A]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hτ : IsPhiCellularAutomaton φ τ) :
    Continuous τ := by
  obtain ⟨S, μ, hmem⟩ := hτ
  refine continuous_pi fun h ↦ ?_
  have hfn : (fun x : G → A ↦ τ x h) =
      μ ∘ (fun (x : G → A) (s : S) ↦ shiftAction (φ h⁻¹) x s.val) := by
    funext x
    exact hmem x h
  rw [hfn]
  refine continuous_of_discreteTopology.comp ?_
  exact continuous_pi fun s ↦ (continuous_apply s.val).comp (continuous_shiftAction_apply (φ h⁻¹))

/-- A $\phi$-equivariant map `τ` has memory set `S` if and only if `x ↦ τ x 1` is constant on
every cylinder `cylinderNeighborhood x S` (assuming `A` is nonempty). -/
theorem hasPhiMemorySet_iff_eval_one_const_on_cylinder [Nonempty A]
    {φ : H →* G} {τ : (G → A) → (H → A)} (hEq : IsPhiEquivariant φ τ) (S : Finset G) :
    HasPhiMemorySet φ τ S ↔
      ∀ x : G → A, ∀ y ∈ cylinderNeighborhood x S, τ y 1 = τ x 1 := by
  classical
  constructor
  · rintro ⟨μ, hmem⟩ x y hy
    rw [hmem y 1, hmem x 1]
    congr 1
    funext s
    simpa only [shiftAction_apply, inv_one, map_one, one_mul] using hy s.val s.property
  · intro hconst
    let ext : (S → A) → (G → A) := fun p g ↦
      if hg : g ∈ S then p ⟨g, hg⟩ else Classical.arbitrary A
    refine ⟨fun p ↦ τ (ext p) 1, fun x h ↦ ?_⟩
    have hshift : τ (shiftAction (φ h⁻¹) x) 1 = τ x h := by
      have h1 := congrFun (hEq h⁻¹ x) 1
      simpa only [shiftAction_apply, inv_inv, mul_one] using h1
    rw [← hshift]
    refine (hconst (shiftAction (φ h⁻¹) x)
      (ext fun s ↦ shiftAction (φ h⁻¹) x s.val) fun s hs ↦ ?_).symm
    simp only [ext]
    split_ifs
    rfl

/-- Contravariant pullback map $\phi^\star : (G → A) → (H → A)$ sending `x` to `x ∘ φ`. -/
def phiPullback (φ : H →* G) (x : G → A) : H → A :=
  x ∘ φ

/-- Definitional expansion of `phiPullback`. -/
theorem phiPullback_def (φ : H →* G) (x : G → A) :
    phiPullback φ x = x ∘ φ := rfl

/-- Pointwise evaluation of `phiPullback`. -/
@[simp, grind =]
theorem phiPullback_apply (φ : H →* G) (x : G → A) (h : H) :
    phiPullback φ x h = x (φ h) := rfl

/-- `{1}` is a memory set for `phiPullback φ`. -/
theorem hasPhiMemorySet_phiPullback_singleton_one (φ : H →* G) :
    HasPhiMemorySet φ (phiPullback (A := A) φ) ({1} : Finset G) := by
  refine ⟨fun p ↦ p ⟨1, Finset.mem_singleton_self 1⟩, fun x h ↦ ?_⟩
  simp only [phiPullback_apply, shiftAction_apply, map_inv, inv_inv, mul_one]

/-- For every `φ : H →* G`, `phiPullback φ` is a $\phi$-cellular automaton. -/
theorem isPhiCellularAutomaton_phiPullback (φ : H →* G) :
    IsPhiCellularAutomaton φ (phiPullback (A := A) φ) :=
  ⟨{1}, hasPhiMemorySet_phiPullback_singleton_one φ⟩

/-- `phiPullback φ` is $\phi$-equivariant. -/
theorem isPhiEquivariant_phiPullback (φ : H →* G) :
    IsPhiEquivariant φ (phiPullback (A := A) φ) :=
  (isPhiCellularAutomaton_phiPullback φ).isPhiEquivariant

/-- Over a nontrivial alphabet `A`, `phiPullback` is injective on group homomorphisms:
`phiPullback φ = phiPullback ψ ↔ φ = ψ`. -/
theorem phiPullback_eq_iff [Nontrivial A] {φ ψ : H →* G} :
    phiPullback (A := A) φ = phiPullback ψ ↔ φ = ψ := by
  classical
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  ext h
  let x : G → A := fun g ↦ if g = φ h then a else b
  have hx := congrFun (congrFun hEq x) h
  simp only [phiPullback_apply, x, ↓reduceIte] at hx
  split_ifs at hx with hψ
  · exact hψ.symm
  · exact absurd hx hab

/-- Contravariant functoriality of pullback:
`phiPullback (φ.comp ψ) = phiPullback ψ ∘ phiPullback φ`. -/
theorem phiPullback_comp {K : Type*} [Group K] (φ : H →* G) (ψ : K →* H) :
    phiPullback (A := A) (φ.comp ψ) = phiPullback ψ ∘ phiPullback φ := rfl

/-- Over a nontrivial alphabet `A`, `phiPullback φ` is injective if and only if `φ` is surjective.
-/
theorem injective_phiPullback_iff_surjective [Nontrivial A] (φ : H →* G) :
    Function.Injective (phiPullback (A := A) φ) ↔ Function.Surjective φ := by
  classical
  constructor
  · intro hinj g
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    let x : G → A := fun g' ↦ if g' = g then a else b
    let y : G → A := fun _ ↦ b
    by_contra hnot
    have hxy : phiPullback (A := A) φ x = phiPullback (A := A) φ y := by
      funext h
      have hne : φ h ≠ g := fun heq ↦ hnot ⟨h, heq⟩
      simp only [phiPullback_apply, x, y]
      split_ifs with hφ
      · exact absurd hφ hne
      · rfl
    have hx := congrFun (hinj hxy) g
    simp only [x, y, ↓reduceIte] at hx
    exact hab hx
  · intro hsurj x y hxy
    funext g
    obtain ⟨h, rfl⟩ := hsurj g
    exact congrFun hxy h

/-- Over a nontrivial alphabet `A`, `phiPullback φ` is surjective if and only if `φ` is injective.
-/
theorem surjective_phiPullback_iff_injective [Nontrivial A] (φ : H →* G) :
    Function.Surjective (phiPullback (A := A) φ) ↔ Function.Injective φ := by
  classical
  constructor
  · intro hsurj h₁ h₂ heq
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    let y : H → A := fun h ↦ if h = h₁ then a else b
    obtain ⟨x, hx⟩ := hsurj y
    have hx₁ := congrFun hx h₁
    have hx₂ := congrFun hx h₂
    simp only [phiPullback_apply, y, ↓reduceIte] at hx₁ hx₂
    change x (φ h₂) = if h₂ = h₁ then a else b at hx₂
    rw [← heq, hx₁] at hx₂
    split_ifs at hx₂ with h21
    · exact h21.symm
    · exact absurd hx₂ hab
  · intro hinj y
    obtain ⟨a⟩ := ‹Nontrivial A›.to_nonempty
    refine ⟨fun g ↦ if hg : ∃ h, φ h = g then y hg.choose else a, funext fun h ↦ ?_⟩
    simp only [phiPullback_apply]
    split_ifs with hex
    · exact congrArg y (hinj hex.choose_spec)
    · exact absurd ⟨h, rfl⟩ hex

/-! ### Composition and quotient-kernel factorization of $\phi$-cellular automata -/

/-- Composition of generalized cellular automata: if `τ₂ : (G → A) → (K → A)` is a
`ψ₂`-cellular automaton and `τ₁ : (K → A) → (H → A)` is a `ψ₁`-cellular automaton, then
`τ₁ ∘ τ₂` is a `(ψ₂.comp ψ₁)`-cellular automaton. -/
theorem IsPhiCellularAutomaton.comp {K : Type*} [Group K]
    {ψ₂ : K →* G} {ψ₁ : H →* K} {τ₂ : (G → A) → (K → A)} {τ₁ : (K → A) → (H → A)}
    (h₁ : IsPhiCellularAutomaton ψ₁ τ₁) (h₂ : IsPhiCellularAutomaton ψ₂ τ₂) :
    IsPhiCellularAutomaton (ψ₂.comp ψ₁) (τ₁ ∘ τ₂) := by
  classical
  obtain ⟨S₁, μ₁, hmem₁⟩ := h₁
  obtain ⟨S₂, μ₂, hmem₂⟩ := h₂
  let S : Finset G := S₁.biUnion fun k ↦ S₂.image fun s ↦ ψ₂ k * s
  refine ⟨S, fun p ↦ μ₁ fun k : S₁ ↦ μ₂ fun s : S₂ ↦
      p ⟨ψ₂ k.val * s.val, Finset.mem_biUnion.mpr ⟨k.val, k.property, Finset.mem_image.mpr ⟨s.val,
          s.property, rfl⟩⟩⟩,
    fun x h ↦ ?_⟩
  simp only [Function.comp_apply, hmem₁ (τ₂ x) h]
  congr 1
  funext k
  rw [shiftAction_apply, hmem₂ x ((ψ₁ h⁻¹)⁻¹ * k.val)]
  simp only [shiftAction_apply, MonoidHom.comp_apply, map_inv, inv_inv, map_mul, mul_assoc]

/-- Factorization of any $\phi$-cellular automaton through $H / \ker(\phi)$: if `τ` is a
`φ`-cellular automaton, then `τ = phiPullback (QuotientGroup.mk' φ.ker) ∘ τ₂` where `τ₂` is a
`(QuotientGroup.kerLift φ)`-cellular automaton. -/
theorem IsPhiCellularAutomaton.exists_quotient_factorization {φ : H →* G}
    {τ : (G → A) → (H → A)} (hτ : IsPhiCellularAutomaton φ τ) :
    ∃ τ₂ : (G → A) → ((H ⧸ φ.ker) → A),
      IsPhiCellularAutomaton (QuotientGroup.kerLift φ) τ₂ ∧
      τ = phiPullback (QuotientGroup.mk' φ.ker) ∘ τ₂ := by
  obtain ⟨S, μ, hmem⟩ := hτ
  let τ₂ : (G → A) → ((H ⧸ φ.ker) → A) :=
    fun x q ↦ μ (fun s : S ↦ shiftAction (QuotientGroup.kerLift φ q⁻¹) x s.val)
  refine ⟨τ₂, ⟨S, μ, fun _ _ ↦ rfl⟩, funext fun x ↦ funext fun h ↦ ?_⟩
  simp only [Function.comp_apply, phiPullback_apply, τ₂]
  rw [hmem x h]
  congr 2

end PhiCellularAutomata

/-! ### Uniform Curtis–Hedlund Theorem for $\phi$-cellular automata -/

section UniformCurtisHedlund

variable {A G H : Type*} [Group G] [Group H] [UniformSpace A] [DiscreteUniformity A]

/-- Every $\phi$-cellular automaton is uniformly continuous for the prodiscrete uniformities on
`G → A` and `H → A`. -/
theorem IsPhiCellularAutomaton.uniformContinuous {φ : H →* G} {τ : (G → A) → (H → A)}
    (hτ : IsPhiCellularAutomaton φ τ) : UniformContinuous τ := by
  classical
  obtain ⟨S, μ, hmem⟩ := hτ
  rw [uniformContinuous_pi]
  intro h
  rw [UniformContinuous, DiscreteUniformity.eq_principal_setRelId A, Filter.tendsto_principal]
  let S' : Finset G := S.image fun s ↦ φ h * s
  have hU : {p : (G → A) × (G → A) | ∀ g ∈ S', p.1 g = p.2 g} ∈ uniformity (G → A) := by
    have heq : {p : (G → A) × (G → A) | ∀ g ∈ S', p.1 g = p.2 g} =
        ⋂ g ∈ S', (fun p : (G → A) × (G → A) ↦ (p.1 g, p.2 g)) ⁻¹' SetRel.id := by
      ext p
      simp [SetRel.id]
    rw [heq, Pi.uniformity]
    refine (Filter.biInter_finset_mem S').mpr fun g _ ↦ ?_
    exact Filter.mem_iInf_of_mem g
      (Filter.mem_comap.mpr ⟨SetRel.id, DiscreteUniformity.relId_mem_uniformity A, Subset.rfl⟩)
  refine Filter.mem_of_superset hU fun p hp ↦ ?_
  change τ p.1 h = τ p.2 h
  rw [hmem p.1 h, hmem p.2 h]
  congr 1
  funext s
  simp only [shiftAction_apply, map_inv, inv_inv]
  exact hp (φ h * s.val) (Finset.mem_image_of_mem _ s.property)

/-- For any $\phi$-cellular automaton `τ`, the coordinate evaluation map `x ↦ τ x 1` is uniformly
continuous. -/
theorem uniformContinuous_eval_one_of_isPhiCellularAutomaton {φ : H →* G}
    {τ : (G → A) → (H → A)} (hτ : IsPhiCellularAutomaton φ τ) :
    UniformContinuous (fun x : G → A ↦ τ x 1) :=
  (uniformContinuous_pi.mp hτ.uniformContinuous) 1

/-- **Uniform Curtis–Hedlund Theorem for $\phi$-cellular automata**: over a nonempty discrete
uniform alphabet `A`, a map `τ : (G → A) → (H → A)` is a $\phi$-cellular automaton if and only
if `τ` is uniformly continuous (for the prodiscrete uniformities) and $\phi$-equivariant. -/
theorem isPhiCellularAutomaton_iff_uniformContinuous_and_isPhiEquivariant [Nonempty A]
    (φ : H →* G) (τ : (G → A) → (H → A)) :
    IsPhiCellularAutomaton φ τ ↔ UniformContinuous τ ∧ IsPhiEquivariant φ τ := by
  refine ⟨fun hτ ↦ ⟨hτ.uniformContinuous, hτ.isPhiEquivariant⟩, fun ⟨hUC, hEq⟩ ↦ ?_⟩
  have h1 : UniformContinuous (fun x : G → A ↦ τ x 1) := (uniformContinuous_pi.mp hUC) 1
  have hmem : Prod.map (fun x : G → A ↦ τ x 1) (fun x : G → A ↦ τ x 1) ⁻¹' SetRel.id ∈
      uniformity (G → A) :=
    h1 (DiscreteUniformity.relId_mem_uniformity A)
  rw [Pi.uniformity] at hmem
  obtain ⟨S, hS, V, hV, hsub⟩ := Filter.mem_iInf.mp hmem
  refine ⟨hS.toFinset,
    (hasPhiMemorySet_iff_eval_one_const_on_cylinder hEq hS.toFinset).mpr fun x y hy ↦ ?_⟩
  have hxy : (y, x) ∈ ⋂ g : S, V g := by
    refine Set.mem_iInter.mpr fun g ↦ ?_
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp (hV g)
    refine hUV ?_
    have hid : SetRel.id ⊆ U := by
      simpa only [DiscreteUniformity.eq_principal_setRelId A, Filter.mem_principal] using hU
    exact hid (hy g.val (hS.mem_toFinset.mpr g.property))
  rw [← hsub] at hxy
  exact hxy

end UniformCurtisHedlund

/-! ### Linear $\phi$-cellular automata and Linear Curtis–Hedlund Theorem -/

section LinearCurtisHedlund

/-- A map `τ : (G → V) → (H → V)` is a **linear $\phi$-cellular automaton** over a field `𝕂` if
it is both a $\phi$-cellular automaton and `𝕂`-linear. -/
def IsLinearPhiCellularAutomaton (𝕂 : Type*) [Field 𝕂] {G H V : Type*}
    [Group G] [Group H] [AddCommGroup V] [Module 𝕂 V]
    (φ : H →* G) (τ : (G → V) → (H → V)) : Prop :=
  IsPhiCellularAutomaton φ τ ∧ IsLinearMap 𝕂 τ

/-- Definitional expansion of `IsLinearPhiCellularAutomaton`. -/
theorem isLinearPhiCellularAutomaton_def (𝕂 : Type*) [Field 𝕂] {G H V : Type*}
    [Group G] [Group H] [AddCommGroup V] [Module 𝕂 V]
    (φ : H →* G) (τ : (G → V) → (H → V)) :
    IsLinearPhiCellularAutomaton 𝕂 φ τ = (IsPhiCellularAutomaton φ τ ∧ IsLinearMap 𝕂 τ) := rfl

/-- Logical characterization of `IsLinearPhiCellularAutomaton`. -/
@[simp, grind =]
theorem isLinearPhiCellularAutomaton_iff (𝕂 : Type*) [Field 𝕂] {G H V : Type*}
    [Group G] [Group H] [AddCommGroup V] [Module 𝕂 V]
    (φ : H →* G) (τ : (G → V) → (H → V)) :
    IsLinearPhiCellularAutomaton 𝕂 φ τ ↔ IsPhiCellularAutomaton φ τ ∧ IsLinearMap 𝕂 τ := Iff.rfl

/-- A $\phi$-cellular automaton `τ` with memory set `S` is `𝕂`-linear if and only if it is
induced by a `𝕂`-linear local map `μ : (S → V) →ₗ[𝕂] V`. -/
theorem hasPhiMemorySet_isLinearMap_iff (𝕂 : Type*) [Field 𝕂] {G H V : Type*}
    [Group G] [Group H] [AddCommGroup V] [Module 𝕂 V]
    {φ : H →* G} {τ : (G → V) → (H → V)} {S : Finset G} (hMem : HasPhiMemorySet φ τ S) :
    IsLinearMap 𝕂 τ ↔
      ∃ μ : (S → V) →ₗ[𝕂] V, ∀ (x : G → V) (h : H),
        τ x h = μ (fun s : S ↦ shiftAction (φ h⁻¹) x s.val) := by
  classical
  constructor
  · intro hLin
    obtain ⟨μ₀, hτ⟩ := hMem
    let ext : (S → V) → (G → V) := fun p g ↦ if hg : g ∈ S then p ⟨g, hg⟩ else 0
    have hext_eval : ∀ p : S → V, τ (ext p) 1 = μ₀ p := by
      intro p
      rw [hτ (ext p) 1]
      congr 1
      funext s
      simp [ext, s.property]
    have hext_add : ∀ p q : S → V, ext (p + q) = ext p + ext q := by
      intro p q
      funext g
      by_cases hg : g ∈ S <;> simp [ext, hg]
    have hext_smul : ∀ (k : 𝕂) (p : S → V), ext (k • p) = k • ext p := by
      intro k p
      funext g
      by_cases hg : g ∈ S <;> simp [ext, hg]
    refine ⟨{
      toFun := μ₀
      map_add' := fun p q ↦ by
        rw [← hext_eval (p + q), ← hext_eval p, ← hext_eval q, hext_add, hLin.map_add, Pi.add_apply]
      map_smul' := fun k p ↦ by
        rw [← hext_eval (k • p), ← hext_eval p, hext_smul, hLin.map_smul, Pi.smul_apply,
          RingHom.id_apply]
    }, hτ⟩
  · rintro ⟨μ, hτ⟩
    refine {
      map_add := fun x y ↦ funext fun h ↦ by
        rw [hτ (x + y) h, Pi.add_apply, hτ x h, hτ y h, ← μ.map_add]
        congr 1
      map_smul := fun k x ↦ funext fun h ↦ by
        rw [hτ (k • x) h, Pi.smul_apply, hτ x h, ← μ.map_smul]
        congr 1
    }

/-- **Linear Curtis–Hedlund Theorem for $\phi$-cellular automata**: for a $\phi$-equivariant,
`𝕂`-linear map `τ : (G → V) → (H → V)` over a discrete uniform vector space `V`, the following
four conditions are equivalent:
1. `τ` is a linear $\phi$-cellular automaton;
2. `τ` is uniformly continuous (for the prodiscrete uniformities);
3. `τ` is continuous (for the prodiscrete topologies);
4. `τ` is continuous at the zero configuration `0`. -/
theorem isLinearPhiCellularAutomaton_tfae (𝕂 : Type*) [Field 𝕂] {G H V : Type*}
    [Group G] [Group H] [AddCommGroup V] [Module 𝕂 V] [UniformSpace V] [DiscreteUniformity V]
    (φ : H →* G) (τ : (G → V) → (H → V))
    (hEq : IsPhiEquivariant φ τ) (hLin : IsLinearMap 𝕂 τ) :
    List.TFAE [
      IsLinearPhiCellularAutomaton 𝕂 φ τ,
      UniformContinuous τ,
      Continuous τ,
      ContinuousAt τ 0
    ] := by
  tfae_have 1 → 2 := fun h ↦ h.1.uniformContinuous
  tfae_have 2 → 3 := UniformContinuous.continuous
  tfae_have 3 → 4 := Continuous.continuousAt
  tfae_have 4 → 1 := by
    intro h0
    have h1 : ContinuousAt (fun x : G → V ↦ τ x 1) 0 :=
      (continuous_apply (1 : H)).continuousAt.comp h0
    have hopen : IsOpen ({τ 0 1} : Set V) := isOpen_discrete _
    have hnhds : (fun x : G → V ↦ τ x 1) ⁻¹' {τ 0 1} ∈ nhds (0 : G → V) :=
      h1.preimage_mem_nhds (hopen.mem_nhds rfl)
    rw [nhds_pi, Filter.mem_pi] at hnhds
    obtain ⟨M, hM, U, hU, hsub⟩ := hnhds
    refine ⟨⟨hM.toFinset,
      (hasPhiMemorySet_iff_eval_one_const_on_cylinder hEq hM.toFinset).mpr fun x y hy ↦ ?_⟩, hLin⟩
    have hyx : y - x ∈ Set.pi M U := by
      intro m hm
      have hm0 : (y - x) m = (0 : G → V) m := sub_eq_zero.mpr (hy m (hM.mem_toFinset.mpr hm))
      rw [hm0]
      exact mem_of_mem_nhds (hU m)
    have heval : τ (y - x) 1 = τ 0 1 := hsub hyx
    have hlin_sub : τ (y - x) = τ y - τ x := by
      rw [sub_eq_add_neg, sub_eq_add_neg, hLin.map_add, ← neg_one_smul 𝕂 x, hLin.map_smul,
        neg_one_smul]
    rw [hlin_sub, Pi.sub_apply, hLin.map_zero, Pi.zero_apply, sub_eq_zero] at heval
    exact heval
  tfae_finish

end LinearCurtisHedlund

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete nontrivial linear $\phi$-cellular automaton on `Multiplicative ℤ → ZMod 2` with
`φ = MonoidHom.id _` given by the right-neighbor sum rule `x g + x (g * ofAdd 1)`. -/
theorem exists_nontrivial_linearPhiCA_witness :
    ∃ (τ : (Multiplicative ℤ → ZMod 2) → (Multiplicative ℤ → ZMod 2)),
      IsLinearPhiCellularAutomaton (ZMod 2) (MonoidHom.id (Multiplicative ℤ)) τ ∧
      IsPhiEquivariant (MonoidHom.id (Multiplicative ℤ)) τ ∧
      τ ≠ phiPullback (MonoidHom.id (Multiplicative ℤ)) := by
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let step : Multiplicative ℤ := Multiplicative.ofAdd 1
  let τ : (Multiplicative ℤ → ZMod 2) → (Multiplicative ℤ → ZMod 2) :=
    fun x g ↦ x g + x (g * step)
  refine ⟨τ, ⟨⟨{1, step}, fun p ↦ p ⟨1, by simp⟩ + p ⟨step, by simp⟩, fun x g ↦ ?_⟩, ?_⟩, ?_, ?_⟩
  · simp [τ, shiftAction_apply]
  · refine {
      map_add := fun x y ↦ funext fun g ↦ by simp only [τ, Pi.add_apply]; ring
      map_smul := fun k x ↦ funext fun g ↦ by simp only [τ, Pi.smul_apply, smul_eq_mul]; ring
    }
  · intro h x
    funext g
    simp [τ, shiftAction_apply, mul_assoc]
  · intro hEq
    let x₀ : Multiplicative ℤ → ZMod 2 := fun g ↦ if g = step then 1 else 0
    have hne : step ≠ (1 : Multiplicative ℤ) := by decide
    have hx := congrFun (congrFun hEq x₀) 1
    simp [τ, phiPullback_apply, x₀, hne.symm] at hx

/-- Without uniform continuity (or a finite memory set), `x ↦ τ x 1` need not be uniformly
continuous on `(Multiplicative ℤ → A)` with the prodiscrete uniformity for any nontrivial
discrete uniform alphabet `A`. -/
theorem exists_not_uniformContinuous_eval_one_witness (A : Type*)
    [UniformSpace A] [DiscreteUniformity A] [Nontrivial A] :
    ∃ (τ : (Multiplicative ℤ → A) → (Multiplicative ℤ → A)),
      ¬ UniformContinuous (fun x : Multiplicative ℤ → A ↦ τ x 1) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let τ : (Multiplicative ℤ → A) → (Multiplicative ℤ → A) :=
    fun x _ ↦ if ∀ g : Multiplicative ℤ, x g = a then a else b
  refine ⟨τ, fun hUC ↦ ?_⟩
  have hmem : Prod.map (fun x : Multiplicative ℤ → A ↦ τ x 1)
      (fun x : Multiplicative ℤ → A ↦ τ x 1) ⁻¹' SetRel.id ∈
      uniformity (Multiplicative ℤ → A) :=
    hUC (DiscreteUniformity.relId_mem_uniformity A)
  rw [Pi.uniformity] at hmem
  obtain ⟨S, hS, V, hV, hsub⟩ := Filter.mem_iInf.mp hmem
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset hS.toFinset
  let x₀ : Multiplicative ℤ → A := fun _ ↦ a
  let y₀ : Multiplicative ℤ → A := fun g ↦ if g = g₀ then b else a
  have hyx : (y₀, x₀) ∈ ⋂ g : S, V g := by
    refine Set.mem_iInter.mpr fun g ↦ ?_
    obtain ⟨U, hU, hUV⟩ := Filter.mem_comap.mp (hV g)
    refine hUV ?_
    have hid : SetRel.id ⊆ U := by
      simpa only [DiscreteUniformity.eq_principal_setRelId A, Filter.mem_principal] using hU
    have hne : g.val ≠ g₀ := fun heq ↦ hg₀ (hS.mem_toFinset.mpr (heq ▸ g.property))
    exact hid (by simp [x₀, y₀, hne])
  rw [← hsub] at hyx
  have heq : τ y₀ 1 = τ x₀ 1 := hyx
  have hy0 : τ y₀ 1 = b := by
    simp only [τ]
    split_ifs with hall
    · exact absurd (by simpa [y₀] using (hall g₀).symm) hab
    · rfl
  have hx0 : τ x₀ 1 = a := by
    simp only [τ]
    split_ifs with hall
    · rfl
    · exact absurd (fun _ ↦ rfl) hall
  rw [hy0, hx0] at heq
  exact hab heq.symm

end Witnesses

end Dynamics
