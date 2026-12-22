module

public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.RepresentationTheory.Invariants

/-!
# Equivariant Bar-Joint Frameworks: Definitions and Representations

This module couples graph symmetries with orthogonal representations on real inner product spaces to
define equivariant Asimow--Roth bar-joint frameworks, their joint-velocity and edge-strain
representations, reversal-invariant edge strains, and full symmetric infinitesimal rigidity:

* **Graph symmetries, orthogonal representations, and equivariant configurations**:
  `EuclideanGeometry.IsGraphSymmetry`, `EuclideanGeometry.IsOrthogonalRepresentation`, and
  `EuclideanGeometry.IsEquivariantConfig` on arbitrary vertex sets and real inner product spaces.
* **Joint-velocity and edge-strain representations**: `EuclideanGeometry.velocityRep`,
  `EuclideanGeometry.directedEdgeRep`, `EuclideanGeometry.symEdgeStrainSubmodule`,
  `EuclideanGeometry.symEdgeStrainLinearEquivEdgeSet`,
  `EuclideanGeometry.finrank_symEdgeStrainSubmodule`, `EuclideanGeometry.symRigidityMap`,
  `EuclideanGeometry.symEdgeRep`, and `EuclideanGeometry.IsSymmetricallyRigid`.

## Main declarations

* `EuclideanGeometry.IsGraphSymmetry`, `EuclideanGeometry.IsOrthogonalRepresentation`,
  `EuclideanGeometry.IsEquivariantConfig`: graph-automorphism actions, orthogonal representations,
  and $(\Gamma, \tau)$-equivariant joint configurations.
* `EuclideanGeometry.velocityRep`, `EuclideanGeometry.mem_velocityRep_invariants_iff`,
  `EuclideanGeometry.directedEdgeRep`: joint-velocity and directed-edge strain representations.
* `EuclideanGeometry.symEdgeStrainSubmodule`, `EuclideanGeometry.symEdgeStrainLinearEquivEdgeSet`,
  `EuclideanGeometry.finrank_symEdgeStrainSubmodule`, `EuclideanGeometry.symRigidityMap`,
  `EuclideanGeometry.ker_symRigidityMap`, `EuclideanGeometry.symEdgeRep`,
  `EuclideanGeometry.IsSymmetricallyRigid`: reversal-invariant edge strains, corestricted rigidity
  operator, restricted edge representation, and full symmetric infinitesimal rigidity.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace

namespace EuclideanGeometry

/-! ### Graph symmetries, orthogonal representations, and equivariant configurations -/

section SymmetryDefs

/-- A monoid $\Gamma$ acting on vertex set $\iota$ acts by graph endomorphisms of a simple graph $G$
if adjacency $i \sim_G j$ implies $\gamma \cdot i \sim_G \gamma \cdot j$ for all
$\gamma \in \Gamma$. When $\Gamma$ is a group, this is equivalent to preserving and reflecting
adjacency. -/
def IsGraphSymmetry (Γ : Type*) {ι : Type*} [Monoid Γ] [MulAction Γ ι] (G : SimpleGraph ι) : Prop :=
  ∀ (γ : Γ) ⦃i j : ι⦄, G.Adj i j → G.Adj (γ • i) (γ • j)

/-- Definitional unfolding of `EuclideanGeometry.IsGraphSymmetry`. -/
theorem isGraphSymmetry_def (Γ : Type*) {ι : Type*} [Monoid Γ] [MulAction Γ ι]
    (G : SimpleGraph ι) :
    IsGraphSymmetry Γ G = ∀ (γ : Γ) ⦃i j : ι⦄, G.Adj i j → G.Adj (γ • i) (γ • j) := rfl

/-- Characterization of `EuclideanGeometry.IsGraphSymmetry` by adjacency preservation. -/
@[simp, grind =]
theorem isGraphSymmetry_iff {Γ ι : Type*} [Monoid Γ] [MulAction Γ ι] {G : SimpleGraph ι} :
    IsGraphSymmetry Γ G ↔ ∀ (γ : Γ) ⦃i j : ι⦄, G.Adj i j → G.Adj (γ • i) (γ • j) := Iff.rfl

/-- Every group action on $\iota$ acts by graph automorphisms on the complete graph $\top$. -/
theorem isGraphSymmetry_top (Γ : Type*) {ι : Type*} [Group Γ] [MulAction Γ ι] :
    IsGraphSymmetry Γ (⊤ : SimpleGraph ι) :=
  fun γ _ _ hij ↦ (MulAction.injective γ).ne hij

/-- Every monoid action on $\iota$ preserves adjacency of the empty graph $\bot$. -/
theorem isGraphSymmetry_bot (Γ : Type*) {ι : Type*} [Monoid Γ] [MulAction Γ ι] :
    IsGraphSymmetry Γ (⊥ : SimpleGraph ι) :=
  fun _ _ _ hij ↦ False.elim hij

/-- When a group $\Gamma$ acts by graph symmetries of $G$, each $\gamma \in \Gamma$ preserves and
reflects adjacency: $\gamma \cdot i \sim_G \gamma \cdot j \iff i \sim_G j$. -/
theorem IsGraphSymmetry.adj_smul_iff {Γ ι : Type*} [Group Γ] [MulAction Γ ι]
    {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G) (γ : Γ) (i j : ι) :
    G.Adj (γ • i) (γ • j) ↔ G.Adj i j :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using hG γ⁻¹ h, fun h ↦ hG γ h⟩

/-- An $\mathbb{R}$-linear representation $\tau \colon \Gamma \to \mathrm{End}_{\mathbb{R}}(V)$ on
a real inner product space $V$ is orthogonal if every $\tau(\gamma)$ preserves the inner product
$\langle \tau(\gamma) x, \tau(\gamma) y \rangle = \langle x, y \rangle$. -/
def IsOrthogonalRepresentation {Γ V : Type*} [Monoid Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (τ : Representation ℝ Γ V) : Prop :=
  ∀ (γ : Γ) (x y : V), ⟪τ γ x, τ γ y⟫_ℝ = ⟪x, y⟫_ℝ

/-- Definitional unfolding of `EuclideanGeometry.IsOrthogonalRepresentation`. -/
theorem isOrthogonalRepresentation_def {Γ V : Type*} [Monoid Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (τ : Representation ℝ Γ V) :
    IsOrthogonalRepresentation τ = ∀ (γ : Γ) (x y : V), ⟪τ γ x, τ γ y⟫_ℝ = ⟪x, y⟫_ℝ := rfl

/-- Characterization of `EuclideanGeometry.IsOrthogonalRepresentation` by inner-product
preservation. -/
@[simp, grind =]
theorem isOrthogonalRepresentation_iff {Γ V : Type*} [Monoid Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {τ : Representation ℝ Γ V} :
    IsOrthogonalRepresentation τ ↔ ∀ (γ : Γ) (x y : V), ⟪τ γ x, τ γ y⟫_ℝ = ⟪x, y⟫_ℝ := Iff.rfl

/-- The trivial representation on any real inner product space is orthogonal. -/
theorem isOrthogonalRepresentation_trivial (Γ V : Type*) [Monoid Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    IsOrthogonalRepresentation (Representation.trivial ℝ Γ V) :=
  fun _ _ _ ↦ rfl

/-- Every operator in an orthogonal representation preserves Euclidean norms:
$\|\tau(\gamma) x\| = \|x\|$. -/
theorem IsOrthogonalRepresentation.norm_map {Γ V : Type*} [Monoid Γ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {τ : Representation ℝ Γ V} (hτ : IsOrthogonalRepresentation τ)
    (γ : Γ) (x : V) : ‖τ γ x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hτ γ x x]

/-- For an orthogonal group representation $\tau$, the transpose/adjoint of $\tau(\gamma)$ with
respect to the inner product is $\tau(\gamma^{-1})$:
$\langle \tau(\gamma) x, y \rangle = \langle x, \tau(\gamma^{-1}) y \rangle$. -/
theorem IsOrthogonalRepresentation.inner_map_left_eq_inv {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) (x y : V) :
    ⟪τ γ x, y⟫_ℝ = ⟪x, τ γ⁻¹ y⟫_ℝ := by
  calc ⟪τ γ x, y⟫_ℝ = ⟪τ γ x, τ γ (τ γ⁻¹ y)⟫_ℝ := by rw [τ.self_inv_apply]
    _ = ⟪x, τ γ⁻¹ y⟫_ℝ := hτ γ x (τ γ⁻¹ y)

/-- Symmetric adjoint-inverse relation for an orthogonal group representation:
$\langle x, \tau(\gamma) y \rangle = \langle \tau(\gamma^{-1}) x, y \rangle$. -/
theorem IsOrthogonalRepresentation.inner_map_right_eq_inv {Γ V : Type*} [Group Γ]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {τ : Representation ℝ Γ V}
    (hτ : IsOrthogonalRepresentation τ) (γ : Γ) (x y : V) :
    ⟪x, τ γ y⟫_ℝ = ⟪τ γ⁻¹ x, y⟫_ℝ := by
  calc ⟪x, τ γ y⟫_ℝ = ⟪τ γ (τ γ⁻¹ x), τ γ y⟫_ℝ := by rw [τ.self_inv_apply]
    _ = ⟪τ γ⁻¹ x, y⟫_ℝ := hτ γ (τ γ⁻¹ x) y

/-- A joint configuration $p \colon \iota \to V$ is $(\Gamma, \tau)$-equivariant if
$p(\gamma \cdot i) = \tau(\gamma)(p(i))$ for all $\gamma \in \Gamma$ and $i \in \iota$. -/
def IsEquivariantConfig {Γ ι V : Type*} [Monoid Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) (p : ι → V) : Prop :=
  ∀ (γ : Γ) (i : ι), p (γ • i) = τ γ (p i)

/-- Definitional unfolding of `EuclideanGeometry.IsEquivariantConfig`. -/
theorem isEquivariantConfig_def {Γ ι V : Type*} [Monoid Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) (p : ι → V) :
    IsEquivariantConfig τ p = ∀ (γ : Γ) (i : ι), p (γ • i) = τ γ (p i) := rfl

/-- Characterization of `EuclideanGeometry.IsEquivariantConfig` by equivariance at every vertex. -/
@[simp, grind =]
theorem isEquivariantConfig_iff {Γ ι V : Type*} [Monoid Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] {τ : Representation ℝ Γ V} {p : ι → V} :
    IsEquivariantConfig τ p ↔ ∀ (γ : Γ) (i : ι), p (γ • i) = τ γ (p i) := Iff.rfl

/-- The zero configuration $0 \colon \iota \to V$ is $(\Gamma, \tau)$-equivariant for any
representation $\tau$. -/
theorem isEquivariantConfig_zero {Γ ι V : Type*} [Monoid Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) :
    IsEquivariantConfig τ (0 : ι → V) :=
  fun γ _ ↦ (map_zero (τ γ)).symm

/-- Inverse-action equivariance identity $p(\gamma^{-1} \cdot i) = \tau(\gamma^{-1})(p(i))$ for a
group $\Gamma$. -/
theorem IsEquivariantConfig.apply_inv_smul {Γ ι V : Type*} [Group Γ] [MulAction Γ ι]
    [AddCommMonoid V] [Module ℝ V] {τ : Representation ℝ Γ V} {p : ι → V}
    (hp : IsEquivariantConfig τ p) (γ : Γ) (i : ι) :
    p (γ⁻¹ • i) = τ γ⁻¹ (p i) :=
  hp γ⁻¹ i

/-- Transporting $p(\gamma^{-1} \cdot i)$ by $\tau(\gamma)$ recovers $p(i)$. -/
theorem IsEquivariantConfig.map_apply_inv_smul {Γ ι V : Type*} [Group Γ] [MulAction Γ ι]
    [AddCommMonoid V] [Module ℝ V] {τ : Representation ℝ Γ V} {p : ι → V}
    (hp : IsEquivariantConfig τ p) (γ : Γ) (i : ι) :
    τ γ (p (γ⁻¹ • i)) = p i := by
  rw [hp.apply_inv_smul, τ.self_inv_apply]

end SymmetryDefs

/-! ### Joint-velocity and edge-strain representations and symmetric rigidity -/

section VelocityAndEdgeReps

/-- The joint-velocity representation $\rho_{\mathrm{vel}} \colon \Gamma \to
\mathrm{End}_{\mathbb{R}}(V^\iota)$ defined by $(\rho_{\mathrm{vel}}(\gamma) u)(i) =
\tau(\gamma)(u(\gamma^{-1} \cdot i))$. -/
def velocityRep (ι : Type*) {Γ V : Type*} [Group Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) : Representation ℝ Γ (ι → V) where
  toFun γ :=
    { toFun := fun u i ↦ τ γ (u (γ⁻¹ • i))
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun c u ↦ by ext i; simp }
  map_one' := by ext u i; simp
  map_mul' γ₁ γ₂ := by ext u i; simp [mul_smul]

/-- Definitional unfolding of `EuclideanGeometry.velocityRep` at a group element $\gamma$. -/
theorem velocityRep_def (ι : Type*) {Γ V : Type*} [Group Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) (γ : Γ) :
    (velocityRep ι τ γ : (ι → V) → (ι → V)) = fun u i ↦ τ γ (u (γ⁻¹ • i)) := rfl

/-- Evaluation of `EuclideanGeometry.velocityRep` at $\gamma \in \Gamma$, velocity assignment $u$,
and vertex $i \in \iota$. -/
@[simp, grind =]
theorem velocityRep_apply {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [AddCommMonoid V]
    [Module ℝ V] (τ : Representation ℝ Γ V) (γ : Γ) (u : ι → V) (i : ι) :
    velocityRep ι τ γ u i = τ γ (u (γ⁻¹ • i)) := rfl

/-- A velocity assignment $u \in V^\iota$ belongs to the $\Gamma$-fixed submodule
`(velocityRep ι τ).invariants` if and only if $u$ is $(\Gamma, \tau)$-equivariant:
$u(\gamma \cdot i) = \tau(\gamma)(u(i))$ for all $\gamma \in \Gamma$ and $i \in \iota$. -/
theorem mem_velocityRep_invariants_iff {Γ ι V : Type*} [Group Γ] [MulAction Γ ι]
    [AddCommGroup V] [Module ℝ V] (τ : Representation ℝ Γ V) {u : ι → V} :
    u ∈ (velocityRep ι τ).invariants ↔ ∀ (γ : Γ) (i : ι), u (γ • i) = τ γ (u i) := by
  rw [Representation.mem_invariants]
  exact ⟨fun hu γ i ↦ by simpa [inv_smul_smul] using (congr_fun (hu γ) (γ • i)).symm,
    fun hu γ ↦ funext fun i ↦ by simpa [smul_inv_smul] using (hu γ (γ⁻¹ • i)).symm⟩

/-- The directed-edge strain representation $\rho_{\mathrm{edge}} \colon \Gamma \to
\mathrm{End}_{\mathbb{R}}(\mathbb{R}^{\tilde{E}_G})$ induced by a graph symmetry action $h_G$,
sending $\omega$ and $(i, j) \in \tilde{E}_G$ to $\omega(\gamma^{-1} \cdot i, \gamma^{-1} \cdot j)$.
-/
def directedEdgeRep {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) : Representation ℝ Γ ({e : ι × ι // G.Adj e.1 e.2} → ℝ) where
  toFun γ :=
    { toFun := fun ω e ↦ ω ⟨(γ⁻¹ • e.val.1, γ⁻¹ • e.val.2), hG γ⁻¹ e.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ω ⟨⟨i, j⟩, hij⟩; simp
  map_mul' γ₁ γ₂ := by ext ω ⟨⟨i, j⟩, hij⟩; simp [mul_smul]

/-- Definitional unfolding of `EuclideanGeometry.directedEdgeRep` at a group element $\gamma$. -/
theorem directedEdgeRep_def {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) (γ : Γ) :
    (directedEdgeRep hG γ :
      ({e : ι × ι // G.Adj e.1 e.2} → ℝ) → ({e : ι × ι // G.Adj e.1 e.2} → ℝ)) =
      fun ω e ↦ ω ⟨(γ⁻¹ • e.val.1, γ⁻¹ • e.val.2), hG γ⁻¹ e.property⟩ := rfl

/-- Evaluation of `EuclideanGeometry.directedEdgeRep` at $\gamma \in \Gamma$, strain $\omega$, and
directed edge $e$. -/
@[simp, grind =]
theorem directedEdgeRep_apply {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) (γ : Γ) (ω : {e : ι × ι // G.Adj e.1 e.2} → ℝ)
    (e : {e : ι × ι // G.Adj e.1 e.2}) :
    directedEdgeRep hG γ ω e = ω ⟨(γ⁻¹ • e.val.1, γ⁻¹ • e.val.2), hG γ⁻¹ e.property⟩ := rfl

/-- The reversal-invariant edge-strain submodule $\mathbb{R}^{E(G)}_{\mathrm{sym}} \subseteq
\mathbb{R}^{\tilde{E}_G}$ consisting of directed-edge assignments satisfying $\omega(j, i) =
\omega(i, j)$ for all adjacent pairs $i \sim_G j$. -/
def symEdgeStrainSubmodule {ι : Type*} (G : SimpleGraph ι) :
    Submodule ℝ ({e : ι × ι // G.Adj e.1 e.2} → ℝ) where
  carrier := {ω | ∀ (i j : ι) (hij : G.Adj i j), ω ⟨(j, i), hij.symm⟩ = ω ⟨(i, j), hij⟩}
  zero_mem' _ _ _ := rfl
  add_mem' h₁ h₂ i j hij := by simp [h₁ i j hij, h₂ i j hij]
  smul_mem' _ _ h i j hij := by simp [h i j hij]

/-- Definitional unfolding of `EuclideanGeometry.symEdgeStrainSubmodule`. -/
theorem symEdgeStrainSubmodule_def {ι : Type*} (G : SimpleGraph ι) :
    (symEdgeStrainSubmodule G : Set ({e : ι × ι // G.Adj e.1 e.2} → ℝ)) =
      {ω | ∀ (i j : ι) (hij : G.Adj i j), ω ⟨(j, i), hij.symm⟩ = ω ⟨(i, j), hij⟩} := rfl

/-- Membership characterization for `EuclideanGeometry.symEdgeStrainSubmodule`. -/
@[simp, grind =]
theorem mem_symEdgeStrainSubmodule_iff {ι : Type*} {G : SimpleGraph ι}
    {ω : {e : ι × ι // G.Adj e.1 e.2} → ℝ} :
    ω ∈ symEdgeStrainSubmodule G ↔
      ∀ (i j : ι) (hij : G.Adj i j), ω ⟨(j, i), hij.symm⟩ = ω ⟨(i, j), hij⟩ := Iff.rfl

/-- Canonical $\mathbb{R}$-linear isomorphism $\mathbb{R}^{E(G)}_{\mathrm{sym}} \simeq_{\mathbb{R}}
\mathbb{R}^{E(G)}$ identifying reversal-invariant directed-edge strains with functions on the
undirected edge set `G.edgeSet`. -/
noncomputable def symEdgeStrainLinearEquivEdgeSet {ι : Type*} (G : SimpleGraph ι) :
    symEdgeStrainSubmodule G ≃ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun ω e := by
    classical
    exact Sym2.lift
      ⟨fun i j ↦ if hij : G.Adj i j then ω.val ⟨(i, j), hij⟩ else 0, fun i j ↦ by
        by_cases hij : G.Adj i j
        · simp [hij, hij.symm, ω.property i j hij]
        · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm
          simp [hij, hji]⟩ e.val
  map_add' ω₁ ω₂ := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ i j => simp [G.mem_edgeSet.mp he]
  map_smul' c ω := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ i j => simp [G.mem_edgeSet.mp he]
  invFun f := ⟨fun e ↦ f ⟨s(e.val.1, e.val.2), G.mem_edgeSet.mpr e.property⟩,
    fun i j hij ↦ congrArg f (Subtype.ext Sym2.eq_swap)⟩
  left_inv ω := by classical ext ⟨⟨i, j⟩, hij⟩; simp [hij]
  right_inv f := by
    classical
    ext ⟨e, he⟩
    induction e using Sym2.ind with | _ i j => simp [G.mem_edgeSet.mp he]

/-- Definitional unfolding of the inverse of `EuclideanGeometry.symEdgeStrainLinearEquivEdgeSet`. -/
theorem symEdgeStrainLinearEquivEdgeSet_def {ι : Type*} (G : SimpleGraph ι)
    (f : G.edgeSet → ℝ) :
    ((symEdgeStrainLinearEquivEdgeSet G).symm f : {e : ι × ι // G.Adj e.1 e.2} → ℝ) =
      fun e ↦ f ⟨s(e.val.1, e.val.2), G.mem_edgeSet.mpr e.property⟩ := rfl

/-- Evaluation of `EuclideanGeometry.symEdgeStrainLinearEquivEdgeSet` on an undirected edge
$s(i, j) \in E(G)$. -/
@[simp, grind =]
theorem symEdgeStrainLinearEquivEdgeSet_apply {ι : Type*} (G : SimpleGraph ι)
    (ω : symEdgeStrainSubmodule G) (i j : ι) (hij : G.Adj i j) :
    symEdgeStrainLinearEquivEdgeSet G ω ⟨s(i, j), G.mem_edgeSet.mpr hij⟩ =
      ω.val ⟨(i, j), hij⟩ :=
  congr_fun (congrArg Subtype.val ((symEdgeStrainLinearEquivEdgeSet G).left_inv ω)) ⟨(i, j), hij⟩

/-- Evaluation of the inverse of `EuclideanGeometry.symEdgeStrainLinearEquivEdgeSet` on a directed
edge $e$. -/
@[simp, grind =]
theorem symEdgeStrainLinearEquivEdgeSet_symm_apply {ι : Type*} (G : SimpleGraph ι)
    (f : G.edgeSet → ℝ) (e : {e : ι × ι // G.Adj e.1 e.2}) :
    (((symEdgeStrainLinearEquivEdgeSet G).symm f : symEdgeStrainSubmodule G) :
      {e : ι × ι // G.Adj e.1 e.2} → ℝ) e =
      f ⟨s(e.val.1, e.val.2), G.mem_edgeSet.mpr e.property⟩ := rfl

/-- On a finite vertex set $\iota$, the reversal-invariant edge-strain submodule
`symEdgeStrainSubmodule G` has real dimension equal to `Nat.card G.edgeSet`. -/
theorem finrank_symEdgeStrainSubmodule {ι : Type*} [Finite ι] (G : SimpleGraph ι) :
    Module.finrank ℝ (symEdgeStrainSubmodule G) = Nat.card G.edgeSet := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [(symEdgeStrainLinearEquivEdgeSet G).finrank_eq, Module.finrank_pi, Fintype.card_eq_nat_card]

/-- For every joint configuration $p$ and velocity assignment $u$, the Asimow--Roth strain
`asimowRothRigidityMap G p u` is reversal-invariant: $(R_{G, p} u)(j, i) = (R_{G, p} u)(i, j)$. -/
theorem asimowRothRigidityMap_mem_symEdgeStrainSubmodule {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) (p : ι → V) (u : ι → V) :
    asimowRothRigidityMap G p u ∈ symEdgeStrainSubmodule G := fun i j hij ↦ by
  simp only [asimowRothRigidityMap_apply]
  rw [← neg_sub (p i) (p j), ← neg_sub (u i) (u j), inner_neg_left, inner_neg_right, neg_neg]

/-- The corestricted Asimow--Roth rigidity operator $R^{\mathrm{sym}}_{G, p} \colon V^\iota \to
\mathbb{R}^{E(G)}_{\mathrm{sym}}$ valued in reversal-invariant edge strains. -/
def symRigidityMap {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SimpleGraph ι) (p : ι → V) : (ι → V) →ₗ[ℝ] symEdgeStrainSubmodule G :=
  (asimowRothRigidityMap G p).codRestrict (symEdgeStrainSubmodule G)
    (asimowRothRigidityMap_mem_symEdgeStrainSubmodule G p)

/-- Definitional unfolding of `EuclideanGeometry.symRigidityMap`. -/
theorem symRigidityMap_def {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SimpleGraph ι) (p : ι → V) :
    symRigidityMap G p =
      (asimowRothRigidityMap G p).codRestrict (symEdgeStrainSubmodule G)
        (asimowRothRigidityMap_mem_symEdgeStrainSubmodule G p) := rfl

/-- Underlying directed-edge strain of `EuclideanGeometry.symRigidityMap` agrees with
`asimowRothRigidityMap`. -/
@[simp, grind =]
theorem coe_symRigidityMap_apply {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SimpleGraph ι) (p : ι → V) (u : ι → V) :
    (symRigidityMap G p u : {e : ι × ι // G.Adj e.1 e.2} → ℝ) =
      asimowRothRigidityMap G p u := rfl

/-- Corestricting $R_{G, p}$ to `symEdgeStrainSubmodule G` preserves its kernel:
$\ker(R^{\mathrm{sym}}_{G, p}) = \ker(R_{G, p})$. -/
theorem ker_symRigidityMap {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : SimpleGraph ι) (p : ι → V) :
    LinearMap.ker (symRigidityMap G p) = LinearMap.ker (asimowRothRigidityMap G p) :=
  LinearMap.ker_codRestrict (symEdgeStrainSubmodule G) (asimowRothRigidityMap G p) _

/-- The reversal-invariant edge-strain submodule is $\rho_{\mathrm{edge}}(\Gamma)$-invariant. -/
theorem le_comap_symEdgeStrainSubmodule_directedEdgeRep {Γ ι : Type*} [Group Γ] [MulAction Γ ι]
    {G : SimpleGraph ι} (hG : IsGraphSymmetry Γ G) (γ : Γ) :
    symEdgeStrainSubmodule G ≤ (symEdgeStrainSubmodule G).comap (directedEdgeRep hG γ) :=
  fun _ hω i j hij ↦ hω (γ⁻¹ • i) (γ⁻¹ • j) (hG γ⁻¹ hij)

/-- The restricted representation $\rho^{\mathrm{sym}}_{\mathrm{edge}}$ of $\Gamma$ on
`symEdgeStrainSubmodule G`. -/
def symEdgeRep {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) : Representation ℝ Γ (symEdgeStrainSubmodule G) :=
  (directedEdgeRep hG).subrepresentation (symEdgeStrainSubmodule G)
    (le_comap_symEdgeStrainSubmodule_directedEdgeRep hG)

/-- Definitional unfolding of `EuclideanGeometry.symEdgeRep`. -/
theorem symEdgeRep_def {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) :
    symEdgeRep hG =
      (directedEdgeRep hG).subrepresentation (symEdgeStrainSubmodule G)
        (le_comap_symEdgeStrainSubmodule_directedEdgeRep hG) := rfl

/-- Pointwise evaluation of `EuclideanGeometry.symEdgeRep` on a reversal-invariant edge strain
$\omega$ and directed edge $e$. -/
@[simp, grind =]
theorem coe_symEdgeRep_apply {Γ ι : Type*} [Group Γ] [MulAction Γ ι] {G : SimpleGraph ι}
    (hG : IsGraphSymmetry Γ G) (γ : Γ) (ω : symEdgeStrainSubmodule G)
    (e : {e : ι × ι // G.Adj e.1 e.2}) :
    ((symEdgeRep hG γ ω : symEdgeStrainSubmodule G) :
      {e : ι × ι // G.Adj e.1 e.2} → ℝ) e =
      ω.val ⟨(γ⁻¹ • e.val.1, γ⁻¹ • e.val.2), hG γ⁻¹ e.property⟩ := rfl

/-- A $\Gamma$-symmetric bar-joint framework $(G, p, \tau)$ is fully symmetrically infinitesimally
rigid if every $\Gamma$-symmetric infinitesimal flex is a $\Gamma$-symmetric trivial flex:
$\ker(R_{G, p})^\Gamma = T_p^\Gamma$. -/
def IsSymmetricallyRigid {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) (τ : Representation ℝ Γ V) (p : ι → V) : Prop :=
  infinitesimalFlexSubmodule G p ⊓ (velocityRep ι τ).invariants =
    trivialFlexSubmodule p ⊓ (velocityRep ι τ).invariants

/-- Definitional unfolding of `EuclideanGeometry.IsSymmetricallyRigid`. -/
theorem isSymmetricallyRigid_def {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) (τ : Representation ℝ Γ V) (p : ι → V) :
    IsSymmetricallyRigid G τ p =
      (infinitesimalFlexSubmodule G p ⊓ (velocityRep ι τ).invariants =
        trivialFlexSubmodule p ⊓ (velocityRep ι τ).invariants) := rfl

/-- Characterization of `EuclideanGeometry.IsSymmetricallyRigid` as equality of $\Gamma$-invariant
infinitesimal flexes and $\Gamma$-invariant trivial flexes. -/
@[simp, grind =]
theorem isSymmetricallyRigid_iff {Γ ι V : Type*} [Group Γ] [MulAction Γ ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : SimpleGraph ι} {τ : Representation ℝ Γ V} {p : ι → V} :
    IsSymmetricallyRigid G τ p ↔
      infinitesimalFlexSubmodule G p ⊓ (velocityRep ι τ).invariants =
        trivialFlexSubmodule p ⊓ (velocityRep ι τ).invariants := Iff.rfl

end VelocityAndEdgeReps

end EuclideanGeometry
