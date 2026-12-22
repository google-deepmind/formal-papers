module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Saddle-Connection Triangulations, Period Coordinates, and the Symplectic Riemann Area Formula

Combinatorial, homological, topological, and symplectic foundations of period coordinates for flat
translation surfaces and strata of Abelian differentials:

1. **Triangulations and Gauss–Bonnet (`IsClosedTriangulation`, `IsConeAngleAssignment`)**:
   Euler and side-incidence counts $|F| = 2(2g - 2 + |V|)$, $|E| = 3(2g - 2 + |V|)$, and the
   cone-excess identity $\sum_{v \in V} \kappa(v) = 2g - 2$.
2. **Reduced $0$-homology and split relative homology (`reducedZeroHomology`,
   `IsRelativeHomologySeq`)**: base-vertex isomorphism
   $\widetilde{H}_0(V; \mathbb{Z}) \simeq_{\mathbb{Z}} \mathbb{Z}^{\{v \mid v \ne v_0\}}$ of rank
   $|V| - 1$, $\mathbb{Z}$-splitting $\partial \circ \sigma = \mathrm{id}$, direct-sum
   decomposition $H_{\mathrm{rel}} \simeq_{\mathbb{Z}} H_{\mathrm{abs}} \times
   \widetilde{H}_0(V; \mathbb{Z})$, and rank $2g + |V| - 1$.
3. **Period charts and open triangle cones (`periodEvalLinearEquiv`, `periodEvalHomeomorph`,
   `periodTransitionGL`, `triangulationPeriodCone`)**: evaluation $\mathbb{C}$-linear isomorphism
   and homeomorphism, $\mathrm{GL}_d(\mathbb{Z})$ coordinate transitions, openness, positive
   scaling, nonzero edge periods, and cyclic edge-shift invariance.
4. **Symplectic Riemann bilinear area (`riemannBilinearArea`)**: complex conjugate-difference and
   real-imaginary identities, `Matrix.symplecticGroup (Fin g) ℝ` invariance, and
   `Matrix (Fin 2) (Fin 2) ℝ` determinant scaling, plus `[Nontrivial]` witnesses.

## Main declarations

- `Dynamics.IsClosedTriangulation`, `Dynamics.IsConeAngleAssignment`,
  `Dynamics.card_faces_of_isClosedTriangulation`, `Dynamics.card_edges_of_isClosedTriangulation`,
  `Dynamics.sum_coneExcess_of_isConeAngleAssignment`
- `Dynamics.reducedZeroHomology`, `Dynamics.reducedZeroHomologyLinearEquiv`,
  `Dynamics.finrank_reducedZeroHomology`, `Dynamics.IsRelativeHomologySeq`,
  `Dynamics.exists_section_of_isRelativeHomologySeq`,
  `Dynamics.relativeHomologyLinearEquivOfSection`, `Dynamics.finrank_of_isRelativeHomologySeq`
- `Dynamics.periodRightAct`, `Dynamics.periodEvalLinearEquiv`, `Dynamics.periodEvalHomeomorph`,
  `Dynamics.periodTransitionGL`, `Dynamics.periodEvalLinearEquiv_periodRightAct`
- `Dynamics.trianglePeriodArea`, `Dynamics.triangulationPeriodCone`,
  `Dynamics.isOpen_triangulationPeriodCone`, `Dynamics.isOpen_image_triangulationPeriodCone`,
  `Dynamics.smul_mem_triangulationPeriodCone`, `Dynamics.trianglePeriodArea_smul`,
  `Dynamics.apply_edge_ne_zero_of_mem_triangulationPeriodCone`, `Dynamics.shiftTriangleEdges`,
  `Dynamics.shiftTriangleEdgesTwice`
- `Dynamics.riemannBilinearArea`, `Dynamics.riemannBilinearArea_complex`,
  `Dynamics.riemannBilinearArea_eq_re_im`, `Dynamics.symplecticActFirst`,
  `Dynamics.symplecticActSecond`, `Dynamics.riemannBilinearArea_symplectic_invariant`,
  `Dynamics.matTwoRealAct`, `Dynamics.riemannBilinearArea_smul_matrix`
-/

public section

open scoped Topology

namespace Dynamics

/-! ### Closed oriented triangulations and the Gauss–Bonnet cone-angle identity -/

section Triangulation

/-- Combinatorial Euler and incidence predicate for a closed oriented triangulation of genus `g` on
finite vertex, edge, and face types `V`, `E`, `F`. -/
class IsClosedTriangulation (V E F : Type*) [Fintype V] [Fintype E] [Fintype F] (g : ℕ) :
    Prop where
  /-- Incidence count matching `3` face boundary sides to `2` sides per edge. -/
  three_card_faces_eq_two_card_edges : 3 * Fintype.card F = 2 * Fintype.card E
  /-- Euler's polyhedral characteristic formula `|V| - |E| + |F| = 2 - 2g`. -/
  euler_char : (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 - 2 * (g : ℤ)

/-- Characterization of `Dynamics.IsClosedTriangulation` by side-incidence and Euler equations. -/
@[simp, grind =]
lemma isClosedTriangulation_iff (V E F : Type*) [Fintype V] [Fintype E] [Fintype F] (g : ℕ) :
    IsClosedTriangulation V E F g ↔
      3 * Fintype.card F = 2 * Fintype.card E ∧
        (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F = 2 - 2 * (g : ℤ) :=
  ⟨fun h ↦ ⟨h.three_card_faces_eq_two_card_edges, h.euler_char⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Transport of `IsClosedTriangulation` across bijections of vertices, edges, and faces. -/
theorem IsClosedTriangulation.congr {V E F V' E' F' : Type*} [Fintype V] [Fintype E] [Fintype F]
    [Fintype V'] [Fintype E'] [Fintype F'] {g : ℕ} (eV : V ≃ V') (eE : E ≃ E') (eF : F ≃ F')
    (h : IsClosedTriangulation V E F g) : IsClosedTriangulation V' E' F' g := by
  rw [isClosedTriangulation_iff] at h ⊢
  rwa [← Fintype.card_congr eV, ← Fintype.card_congr eE, ← Fintype.card_congr eF]

/-- Euclidean cone-angle assignment for cone-excess profile `κ : V → ℕ`: positive corner angles
`θ c > 0` summing to `π` on each face and `2π (κ v + 1)` around each vertex `v : V`. -/
class IsConeAngleAssignment {V F : Type*} [Fintype F] [DecidableEq V]
    (κ : V → ℕ) (θ : F × Fin 3 → ℝ) (vert : F × Fin 3 → V) : Prop where
  /-- Every corner has strictly positive interior angle. -/
  angle_pos : ∀ c, 0 < θ c
  /-- The three interior angles of every triangle sum to `π`. -/
  sum_face_eq_pi : ∀ f, ∑ i : Fin 3, θ (f, i) = Real.pi
  /-- The interior angles incident to each vertex `v` sum to `2π (κ v + 1)`. -/
  sum_vertex_eq : ∀ v,
    ∑ c ∈ Finset.univ.filter (fun c ↦ vert c = v), θ c = 2 * Real.pi * ((κ v : ℝ) + 1)

/-- Characterization of `Dynamics.IsConeAngleAssignment` by positivity, face sums, and vertex
angle sums. -/
@[simp, grind =] lemma isConeAngleAssignment_iff {V F : Type*} [Fintype F] [DecidableEq V]
    (κ : V → ℕ) (θ : F × Fin 3 → ℝ) (vert : F × Fin 3 → V) :
    IsConeAngleAssignment κ θ vert ↔
      (∀ c, 0 < θ c) ∧ (∀ f, ∑ i : Fin 3, θ (f, i) = Real.pi) ∧
        ∀ v, ∑ c ∈ Finset.univ.filter (fun c ↦ vert c = v), θ c =
          2 * Real.pi * ((κ v : ℝ) + 1) :=
  ⟨fun h ↦ ⟨h.angle_pos, h.sum_face_eq_pi, h.sum_vertex_eq⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Exact integer face count `|F| = 2 (2g - 2 + |V|)` for any closed oriented triangulation. -/
theorem card_faces_int_of_isClosedTriangulation {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] {g : ℕ} (hT : IsClosedTriangulation V E F g) :
    (Fintype.card F : ℤ) = 2 * (2 * (g : ℤ) - 2 + Fintype.card V) := by
  have h32 : 3 * (Fintype.card F : ℤ) = 2 * (Fintype.card E : ℤ) := by
    exact_mod_cast hT.three_card_faces_eq_two_card_edges
  have heuler := hT.euler_char
  omega

/-- Exact natural-number face count `|F| = 2 * (2 * g - 2 + |V|)` when `1 ≤ g`. -/
theorem card_faces_of_isClosedTriangulation {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    {g : ℕ} (hg : 1 ≤ g) (hT : IsClosedTriangulation V E F g) :
    Fintype.card F = 2 * (2 * g - 2 + Fintype.card V) := by
  have hF := card_faces_int_of_isClosedTriangulation hT
  omega

/-- Exact integer edge count `|E| = 3 (2g - 2 + |V|)` for any closed oriented triangulation. -/
theorem card_edges_int_of_isClosedTriangulation {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] {g : ℕ} (hT : IsClosedTriangulation V E F g) :
    (Fintype.card E : ℤ) = 3 * (2 * (g : ℤ) - 2 + Fintype.card V) := by
  have h32 : 3 * (Fintype.card F : ℤ) = 2 * (Fintype.card E : ℤ) := by
    exact_mod_cast hT.three_card_faces_eq_two_card_edges
  have heuler := hT.euler_char
  omega

/-- Exact natural-number edge count `|E| = 3 * (2 * g - 2 + |V|)` when `1 ≤ g`. -/
theorem card_edges_of_isClosedTriangulation {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    {g : ℕ} (hg : 1 ≤ g) (hT : IsClosedTriangulation V E F g) :
    Fintype.card E = 3 * (2 * g - 2 + Fintype.card V) := by
  have hE := card_edges_int_of_isClosedTriangulation hT
  omega

/-- Discrete Gauss–Bonnet cone-excess identity over `ℤ`: `∑ v, (κ v : ℤ) = 2 * g - 2`. -/
theorem sum_coneExcess_int_of_isConeAngleAssignment {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V] {g : ℕ} {κ : V → ℕ} {θ : F × Fin 3 → ℝ}
    {vert : F × Fin 3 → V} (hT : IsClosedTriangulation V E F g)
    (hθ : IsConeAngleAssignment κ θ vert) :
    (∑ v : V, (κ v : ℤ)) = 2 * (g : ℤ) - 2 := by
  have hF := card_faces_int_of_isClosedTriangulation hT
  have hsum1 : ∑ c : F × Fin 3, θ c = (Fintype.card F : ℝ) * Real.pi := by
    rw [Fintype.sum_prod_type]; simp [hθ.sum_face_eq_pi]
  have hsum2 : ∑ c : F × Fin 3, θ c =
      2 * Real.pi * ((Fintype.card V : ℝ) + ∑ v : V, (κ v : ℝ)) := by
    have hpart : (∑ v : V, ∑ c ∈ Finset.univ.filter (fun c ↦ vert c = v), θ c) =
        ∑ c : F × Fin 3, θ c := by
      simpa using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := vert) (f := θ) (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]; simp_rw [hθ.sum_vertex_eq, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      add_comm]
  have hreal : (Fintype.card F : ℝ) = 2 * ((Fintype.card V : ℝ) + ∑ v : V, (κ v : ℝ)) :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have hcast : ((Fintype.card F : ℤ) : ℝ) =
      ((2 * ((Fintype.card V : ℤ) + ∑ v : V, (κ v : ℤ)) : ℤ) : ℝ) := by push_cast; exact hreal
  have hint := Int.cast_injective hcast
  omega

/-- Discrete Gauss–Bonnet cone-excess identity over `ℕ` when `1 ≤ g`: `∑ v, κ v = 2 * g - 2`. -/
theorem sum_coneExcess_of_isConeAngleAssignment {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] [DecidableEq V] {g : ℕ} (hg : 1 ≤ g) {κ : V → ℕ} {θ : F × Fin 3 → ℝ}
    {vert : F × Fin 3 → V} (hT : IsClosedTriangulation V E F g)
    (hθ : IsConeAngleAssignment κ θ vert) :
    ∑ v : V, κ v = 2 * g - 2 := by
  have hz := sum_coneExcess_int_of_isConeAngleAssignment hT hθ
  have hnat : ((∑ v : V, κ v : ℕ) : ℤ) = ((2 * g - 2 : ℕ) : ℤ) := by rw [Nat.cast_sum, hz]; omega
  exact Int.ofNat.inj hnat

end Triangulation

/-! ### Reduced `0`-homology and split short exact relative homology sequences -/

section Homology

/-- The reduced `0`-homology `ℤ`-submodule `H̃₀(V; ℤ) = {c : V → ℤ | ∑ v, c v = 0}`. -/
def reducedZeroHomology (V : Type*) [Fintype V] : Submodule ℤ (V → ℤ) where
  carrier := {c : V → ℤ | ∑ v : V, c v = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *; omega
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [ha, mul_zero]

/-- Definitional carrier formula for `Dynamics.reducedZeroHomology`. -/
lemma reducedZeroHomology_def (V : Type*) [Fintype V] :
    (reducedZeroHomology V : Set (V → ℤ)) = {c : V → ℤ | ∑ v : V, c v = 0} := by rfl

/-- Membership characterization for `Dynamics.reducedZeroHomology`. -/
@[simp, grind =] lemma mem_reducedZeroHomology_iff {V : Type*} [Fintype V] {c : V → ℤ} :
    c ∈ reducedZeroHomology V ↔ ∑ v : V, c v = 0 := by rfl

private lemma sum_erase_eq_sum_subtype_ne {V M : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid M] (v₀ : V) (f : {v : V // v ≠ v₀} → M) (g : V → M)
    (hfg : ∀ (x : V) (hx : x ≠ v₀), g x = f ⟨x, hx⟩) :
    ∑ x ∈ Finset.univ.erase v₀, g x = ∑ w : {v : V // v ≠ v₀}, f w :=
  Finset.sum_bij (fun x hx ↦ ⟨x, Finset.ne_of_mem_erase hx⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun ⟨b, hb⟩ _ ↦ ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, rfl⟩)
    fun x hx ↦ hfg x (Finset.ne_of_mem_erase hx)

/-- Explicit `ℤ`-linear isomorphism `H̃₀(V; ℤ) ≃ₗ[ℤ] ({v : V // v ≠ v₀} → ℤ)` restricting
zero-sum `0`-chains away from a chosen base vertex `v₀ : V`. -/
noncomputable def reducedZeroHomologyLinearEquiv {V : Type*} [Fintype V] (v₀ : V) :
    reducedZeroHomology V ≃ₗ[ℤ] ({v : V // v ≠ v₀} → ℤ) where
  toFun c u := c.val u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := by
    classical
    refine ⟨fun v ↦ if hv : v = v₀ then -∑ w : {v : V // v ≠ v₀}, u w else u ⟨v, hv⟩, ?_⟩
    rw [mem_reducedZeroHomology_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    simp only [↓reduceDIte]
    rw [sum_erase_eq_sum_subtype_ne v₀ u _ (fun x hx ↦ by simp [hx]), neg_add_cancel]
  left_inv c := by
    classical
    ext v; by_cases hv : v = v₀
    · subst hv; simp only [↓reduceDIte]
      have hc : ∑ x : V, c.val x = 0 := c.property
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        sum_erase_eq_sum_subtype_ne v (fun w ↦ c.val w.val) c.val (fun _ _ ↦ rfl)] at hc
      omega
    · simp [hv]
  right_inv u := by classical ext ⟨v, hv⟩; simp [hv]

/-- Definitional formula for `Dynamics.reducedZeroHomologyLinearEquiv`. -/
lemma reducedZeroHomologyLinearEquiv_def {V : Type*} [Fintype V] (v₀ : V)
    (c : reducedZeroHomology V) :
    reducedZeroHomologyLinearEquiv v₀ c = fun u ↦ c.val u.val := by rfl

/-- Evaluation of `Dynamics.reducedZeroHomologyLinearEquiv` at a non-base vertex. -/
@[simp, grind =] lemma reducedZeroHomologyLinearEquiv_apply {V : Type*} [Fintype V] (v₀ : V)
    (c : reducedZeroHomology V) (u : {v : V // v ≠ v₀}) :
    reducedZeroHomologyLinearEquiv v₀ c u = c.val u.val := by rfl

/-- Evaluation of `(reducedZeroHomologyLinearEquiv v₀).symm` at a vertex `v ≠ v₀`. -/
@[simp] lemma reducedZeroHomologyLinearEquiv_symm_apply_ne {V : Type*} [Fintype V] (v₀ : V)
    (u : {v : V // v ≠ v₀} → ℤ) {v : V} (hv : v ≠ v₀) :
    ((reducedZeroHomologyLinearEquiv v₀).symm u : V → ℤ) v = u ⟨v, hv⟩ := by
  classical
  change (if h : v = v₀ then -∑ w : {x : V // x ≠ v₀}, u w else u ⟨v, h⟩) = u ⟨v, hv⟩
  simp [hv]

/-- Evaluation of `(reducedZeroHomologyLinearEquiv v₀).symm` at the base vertex `v₀`. -/
@[simp] lemma reducedZeroHomologyLinearEquiv_symm_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (u : {v : V // v ≠ v₀} → ℤ) :
    ((reducedZeroHomologyLinearEquiv v₀).symm u : V → ℤ) v₀ = -∑ w : {v : V // v ≠ v₀}, u w := by
  have hc : ∑ v : V, ((reducedZeroHomologyLinearEquiv v₀).symm u : V → ℤ) v = 0 :=
    ((reducedZeroHomologyLinearEquiv v₀).symm u).property
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀),
    sum_erase_eq_sum_subtype_ne v₀ u _ (fun x hx ↦
      reducedZeroHomologyLinearEquiv_symm_apply_ne v₀ u hx)] at hc
  omega

/-- The reduced `0`-homology group `reducedZeroHomology V` is a free `ℤ`-module. -/
instance instModuleFreeReducedZeroHomology (V : Type*) [Fintype V] :
    Module.Free ℤ (reducedZeroHomology V) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV; exact Module.Free.of_equiv (reducedZeroHomologyLinearEquiv v₀).symm
  · rw [not_nonempty_iff] at hV
    exact Module.Free.of_basis (Module.Basis.empty (M := reducedZeroHomology V) (ι := Empty))

/-- The reduced `0`-homology group `reducedZeroHomology V` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteReducedZeroHomology (V : Type*) [Fintype V] :
    Module.Finite ℤ (reducedZeroHomology V) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV; exact Module.Finite.equiv (reducedZeroHomologyLinearEquiv v₀).symm
  · rw [not_nonempty_iff] at hV
    exact Module.Finite.of_basis (Module.Basis.empty (M := reducedZeroHomology V) (ι := Empty))

/-- For any nonempty finite vertex type `V`, `reducedZeroHomology V` has `ℤ`-rank `|V| - 1`. -/
theorem finrank_reducedZeroHomology (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℤ (reducedZeroHomology V) = Fintype.card V - 1 := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : Fintype.card {x : V // x = v₀} = 1 :=
    Fintype.card_ofSubsingleton (⟨v₀, rfl⟩ : {x : V // x = v₀})
  rw [LinearEquiv.finrank_eq (reducedZeroHomologyLinearEquiv v₀), Module.finrank_pi,
    Fintype.card_subtype_compl, h1]

/-- Predicate that `0 → H_abs →[ι] H_rel →[bdry] reducedZeroHomology V → 0` is a short exact
sequence of `ℤ`-modules. -/
class IsRelativeHomologySeq {H_abs H_rel V : Type*} [AddCommGroup H_abs] [AddCommGroup H_rel]
    [Fintype V] (ι : H_abs →ₗ[ℤ] H_rel) (bdry : H_rel →ₗ[ℤ] reducedZeroHomology V) : Prop where
  /-- Injectivity of the absolute-to-relative inclusion `ι`. -/
  injective_incl : Function.Injective ι
  /-- Exactness `range ι = ker bdry` at `H_rel`. -/
  exact : Function.Exact ι bdry
  /-- Surjectivity of the boundary map `bdry` onto `reducedZeroHomology V`. -/
  surjective_bdry : Function.Surjective bdry

/-- Characterization of `Dynamics.IsRelativeHomologySeq` by injectivity, exactness, and
surjectivity. -/
@[simp, grind =] lemma isRelativeHomologySeq_iff {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [AddCommGroup H_rel] [Fintype V] (ι : H_abs →ₗ[ℤ] H_rel)
    (bdry : H_rel →ₗ[ℤ] reducedZeroHomology V) :
    IsRelativeHomologySeq ι bdry ↔
      Function.Injective ι ∧ Function.Exact ι bdry ∧ Function.Surjective bdry :=
  ⟨fun h ↦ ⟨h.injective_incl, h.exact, h.surjective_bdry⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Characterization of `IsRelativeHomologySeq` via `LinearMap.range ι = LinearMap.ker bdry`. -/
theorem isRelativeHomologySeq_iff_range_eq_ker {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [AddCommGroup H_rel] [Fintype V] (ι : H_abs →ₗ[ℤ] H_rel)
    (bdry : H_rel →ₗ[ℤ] reducedZeroHomology V) :
    IsRelativeHomologySeq ι bdry ↔
      Function.Injective ι ∧ LinearMap.range ι = LinearMap.ker bdry ∧ Function.Surjective bdry := by
  rw [isRelativeHomologySeq_iff, LinearMap.exact_iff]; tauto

/-- Every short exact relative homology sequence splits over `ℤ` because `reducedZeroHomology V`
is a free (hence projective) `ℤ`-module. -/
theorem exists_section_of_isRelativeHomologySeq {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    ∃ σ : reducedZeroHomology V →ₗ[ℤ] H_rel, bdry.comp σ = LinearMap.id :=
  bdry.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hseq.surjective_bdry)

/-- Direct-sum isomorphism `H_rel ≃ₗ[ℤ] H_abs × reducedZeroHomology V` induced by a `ℤ`-linear
section `σ` (`bdry ∘ₗ σ = id`) of a short exact relative homology sequence. -/
noncomputable def relativeHomologyLinearEquivOfSection {H_abs H_rel V : Type*}
    [AddCommGroup H_abs] [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (σ : reducedZeroHomology V →ₗ[ℤ] H_rel) (hσ : bdry.comp σ = LinearMap.id) :
    H_rel ≃ₗ[ℤ] H_abs × reducedZeroHomology V :=
  (LinearEquiv.ofBijective (ι.coprod σ) ⟨by
    intro p q hpq
    have hbdry : bdry ((ι.coprod σ) p) = bdry ((ι.coprod σ) q) := congrArg bdry hpq
    have hbp : ∀ x : H_abs × reducedZeroHomology V, bdry ((ι.coprod σ) x) = x.2 := fun x ↦ by
      have hσx : bdry (σ x.2) = x.2 := by simpa using LinearMap.congr_fun hσ x.2
      simp [LinearMap.coprod_apply, hseq.exact.apply_apply_eq_zero x.1, hσx]
    rw [hbp, hbp] at hbdry
    have hp1 : ι p.1 = ι q.1 := by simpa [LinearMap.coprod_apply, hbdry] using hpq
    exact Prod.ext (hseq.injective_incl hp1) hbdry, by
    intro x
    have hσx : bdry (σ (bdry x)) = bdry x := by simpa using LinearMap.congr_fun hσ (bdry x)
    have hx_ker : x - σ (bdry x) ∈ LinearMap.ker bdry := by
      rw [LinearMap.mem_ker, map_sub, hσx, sub_self]
    rw [hseq.exact.linearMap_ker_eq, LinearMap.mem_range] at hx_ker
    obtain ⟨a, ha⟩ := hx_ker
    exact ⟨(a, bdry x), by simp [LinearMap.coprod_apply, ha]⟩⟩).symm

/-- Inverse evaluation of `Dynamics.relativeHomologyLinearEquivOfSection`. -/
@[simp, grind =] lemma relativeHomologyLinearEquivOfSection_symm_apply {H_abs H_rel V : Type*}
    [AddCommGroup H_abs] [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (σ : reducedZeroHomology V →ₗ[ℤ] H_rel) (hσ : bdry.comp σ = LinearMap.id)
    (p : H_abs × reducedZeroHomology V) :
    (relativeHomologyLinearEquivOfSection hseq σ hσ).symm p = ι p.1 + σ p.2 := by rfl

/-- The second coordinate of `relativeHomologyLinearEquivOfSection hseq σ hσ x` is `bdry x`. -/
@[simp] lemma snd_relativeHomologyLinearEquivOfSection_apply {H_abs H_rel V : Type*}
    [AddCommGroup H_abs] [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry)
    (σ : reducedZeroHomology V →ₗ[ℤ] H_rel) (hσ : bdry.comp σ = LinearMap.id) (x : H_rel) :
    (relativeHomologyLinearEquivOfSection hseq σ hσ x).2 = bdry x := by
  set p := relativeHomologyLinearEquivOfSection hseq σ hσ x
  have hp : ι p.1 + σ p.2 = x := (relativeHomologyLinearEquivOfSection hseq σ hσ).symm_apply_apply x
  have hσp : bdry (σ p.2) = p.2 := by simpa using LinearMap.congr_fun hσ p.2
  calc
    p.2 = bdry (ι p.1 + σ p.2) := by
      rw [map_add, hseq.exact.apply_apply_eq_zero p.1, hσp, zero_add]
    _ = bdry x := congrArg bdry hp

/-- In any short exact relative homology sequence with `H_abs` free over `ℤ`, `H_rel` is free. -/
theorem moduleFree_of_isRelativeHomologySeq {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [Module.Free ℤ H_abs] [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    Module.Free ℤ H_rel := by
  obtain ⟨σ, hσ⟩ := exists_section_of_isRelativeHomologySeq hseq
  exact Module.Free.of_equiv (relativeHomologyLinearEquivOfSection hseq σ hσ).symm

/-- In any short exact relative homology sequence with `H_abs` finite over `ℤ`, `H_rel` is
finitely generated over `ℤ`. -/
theorem moduleFinite_of_isRelativeHomologySeq {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [Module.Finite ℤ H_abs] [AddCommGroup H_rel] [Fintype V] {ι : H_abs →ₗ[ℤ] H_rel}
    {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V} (hseq : IsRelativeHomologySeq ι bdry) :
    Module.Finite ℤ H_rel := by
  obtain ⟨σ, hσ⟩ := exists_section_of_isRelativeHomologySeq hseq
  exact Module.Finite.equiv (relativeHomologyLinearEquivOfSection hseq σ hσ).symm

/-- Rank formula for relative homology: if `H_abs` is free and finitely generated of `ℤ`-rank
`2 * g` and `V` is nonempty and finite, then `H_rel` (which is free and finite by
`moduleFree_of_isRelativeHomologySeq` and `moduleFinite_of_isRelativeHomologySeq`) has `ℤ`-rank
`2 * g + |V| - 1`. -/
theorem finrank_of_isRelativeHomologySeq {H_abs H_rel V : Type*} [AddCommGroup H_abs]
    [Module.Free ℤ H_abs] [Module.Finite ℤ H_abs] [AddCommGroup H_rel] [Fintype V] [Nonempty V]
    {g : ℕ} {ι : H_abs →ₗ[ℤ] H_rel} {bdry : H_rel →ₗ[ℤ] reducedZeroHomology V}
    (hseq : IsRelativeHomologySeq ι bdry) (habs : Module.finrank ℤ H_abs = 2 * g) :
    Module.finrank ℤ H_rel = 2 * g + Fintype.card V - 1 := by
  obtain ⟨σ, hσ⟩ := exists_section_of_isRelativeHomologySeq hseq
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [LinearEquiv.finrank_eq (relativeHomologyLinearEquivOfSection hseq σ hσ),
    Module.finrank_prod, habs, finrank_reducedZeroHomology]
  omega

end Homology

/-! ### Period evaluation charts, `GL_d(ℤ)` transitions, and open triangle period cones -/

section PeriodCoordinates

/-- The pointwise evaluation topology on the homological period space `H_rel →ₗ[ℤ] ℂ`. -/
@[instance_reducible] noncomputable scoped instance instTopologicalSpacePeriodSpace (H_rel : Type*)
    [AddCommGroup H_rel] : TopologicalSpace (H_rel →ₗ[ℤ] ℂ) :=
  TopologicalSpace.induced (DFunLike.coe : (H_rel →ₗ[ℤ] ℂ) → H_rel → ℂ) Pi.topologicalSpace

/-- Right precomposition action `(ξ · γ)(c) = ξ(γ(c))` of `γ : H_rel ≃ₗ[ℤ] H_rel` on the
period space `H_rel →ₗ[ℤ] ℂ`. -/
def periodRightAct {H_rel : Type*} [AddCommGroup H_rel] (ξ : H_rel →ₗ[ℤ] ℂ)
    (γ : H_rel ≃ₗ[ℤ] H_rel) : H_rel →ₗ[ℤ] ℂ := ξ.comp γ.toLinearMap

/-- Definitional expansion of `Dynamics.periodRightAct`. -/
lemma periodRightAct_def {H_rel : Type*} [AddCommGroup H_rel] (ξ : H_rel →ₗ[ℤ] ℂ)
    (γ : H_rel ≃ₗ[ℤ] H_rel) : periodRightAct ξ γ = ξ.comp γ.toLinearMap := by rfl

/-- Evaluation of `Dynamics.periodRightAct` on a homology class `c`. -/
@[simp, grind =] lemma periodRightAct_apply {H_rel : Type*} [AddCommGroup H_rel]
    (ξ : H_rel →ₗ[ℤ] ℂ) (γ : H_rel ≃ₗ[ℤ] H_rel) (c : H_rel) :
    periodRightAct ξ γ c = ξ (γ c) := by rfl

/-- The identity automorphism acts trivially under `Dynamics.periodRightAct`. -/
@[simp] lemma periodRightAct_refl {H_rel : Type*} [AddCommGroup H_rel] (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodRightAct ξ (LinearEquiv.refl ℤ H_rel) = ξ := by ext c; rfl

/-- Right-action composition law for `Dynamics.periodRightAct`. -/
@[simp] lemma periodRightAct_trans {H_rel : Type*} [AddCommGroup H_rel] (ξ : H_rel →ₗ[ℤ] ℂ)
    (γ₁ γ₂ : H_rel ≃ₗ[ℤ] H_rel) :
    periodRightAct ξ (γ₁.trans γ₂) = periodRightAct (periodRightAct ξ γ₂) γ₁ := by ext c; rfl

/-- Evaluation `ℂ`-linear isomorphism `(H_rel →ₗ[ℤ] ℂ) ≃ₗ[ℂ] (Fin d → ℂ)` on a `ℤ`-basis
`b : Module.Basis (Fin d) ℤ H_rel`. -/
noncomputable def periodEvalLinearEquiv {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) : (H_rel →ₗ[ℤ] ℂ) ≃ₗ[ℂ] (Fin d → ℂ) := (b.constr ℂ).symm

/-- Definitional expansion of `Dynamics.periodEvalLinearEquiv`. -/
lemma periodEvalLinearEquiv_def {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) : periodEvalLinearEquiv b = (b.constr ℂ).symm := by rfl

/-- Coordinate evaluation of `Dynamics.periodEvalLinearEquiv` on the basis elements `b i`. -/
@[simp, grind =] lemma periodEvalLinearEquiv_apply {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (ξ : H_rel →ₗ[ℤ] ℂ) (i : Fin d) :
    periodEvalLinearEquiv b ξ i = ξ (b i) := by simp [periodEvalLinearEquiv]

/-- The inverse of `Dynamics.periodEvalLinearEquiv` evaluates to `z i` on each basis element
`b i`. -/
@[simp, grind =] lemma periodEvalLinearEquiv_symm_apply_basis {H_rel : Type*} [AddCommGroup H_rel]
    {d : ℕ} (b : Module.Basis (Fin d) ℤ H_rel) (z : Fin d → ℂ) (i : Fin d) :
    (periodEvalLinearEquiv b).symm z (b i) = z i := by simp [periodEvalLinearEquiv]

/-- Evaluation homeomorphism `(H_rel →ₗ[ℤ] ℂ) ≃ₜ (Fin d → ℂ)` on a `ℤ`-basis `b`. -/
noncomputable def periodEvalHomeomorph {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) : (H_rel →ₗ[ℤ] ℂ) ≃ₜ (Fin d → ℂ) where
  toEquiv := (periodEvalLinearEquiv b).toEquiv
  continuous_toFun := continuous_pi_iff.mpr fun i ↦
    (continuous_apply (b i)).comp continuous_induced_dom
  continuous_invFun := by
    rw [continuous_induced_rng, continuous_pi_iff]; intro c
    change Continuous (fun z : Fin d → ℂ ↦ (periodEvalLinearEquiv b).symm z c)
    have h_eq : (fun z : Fin d → ℂ ↦ (periodEvalLinearEquiv b).symm z c) =
        fun z ↦ ∑ i : Fin d, (b.repr c i : ℂ) * z i := by
      ext z
      rw [periodEvalLinearEquiv_def, LinearEquiv.symm_symm, Module.Basis.constr_apply_fintype]
      simp [zsmul_eq_mul]
    rw [h_eq]; fun_prop

/-- The underlying equivalence of `Dynamics.periodEvalHomeomorph` is
`Dynamics.periodEvalLinearEquiv`. -/
lemma periodEvalHomeomorph_def {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) :
    (periodEvalHomeomorph b).toEquiv = (periodEvalLinearEquiv b).toEquiv := by rfl

/-- Forward evaluation of `Dynamics.periodEvalHomeomorph` coincides with
`Dynamics.periodEvalLinearEquiv`. -/
@[simp, grind =] lemma periodEvalHomeomorph_apply {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (ξ : H_rel →ₗ[ℤ] ℂ) :
    periodEvalHomeomorph b ξ = periodEvalLinearEquiv b ξ := by rfl

/-- Inverse evaluation of `Dynamics.periodEvalHomeomorph` coincides with
`(Dynamics.periodEvalLinearEquiv b).symm`. -/
@[simp, grind =] lemma periodEvalHomeomorph_symm_apply {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (z : Fin d → ℂ) :
    (periodEvalHomeomorph b).symm z = (periodEvalLinearEquiv b).symm z := by rfl

/-- Invertible integral transition matrix `P_γ ∈ GL_d(ℤ)` representing right precomposition by
`γ : H_rel ≃ₗ[ℤ] H_rel` in period coordinates `periodEvalLinearEquiv b`. -/
noncomputable def periodTransitionGL {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (γ : H_rel ≃ₗ[ℤ] H_rel) :
    Matrix.GeneralLinearGroup (Fin d) ℤ where
  val := (LinearMap.toMatrixAlgEquiv b γ.toLinearMap).transpose
  inv := (LinearMap.toMatrixAlgEquiv b γ.symm.toLinearMap).transpose
  val_inv := by
    rw [← Matrix.transpose_mul, ← map_mul]
    have hmul : γ.symm.toLinearMap * γ.toLinearMap = 1 := by ext x; simp
    rw [hmul, map_one, Matrix.transpose_one]
  inv_val := by
    rw [← Matrix.transpose_mul, ← map_mul]
    have hmul : γ.toLinearMap * γ.symm.toLinearMap = 1 := by ext x; simp
    rw [hmul, map_one, Matrix.transpose_one]

/-- Underlying matrix formula for `Dynamics.periodTransitionGL`. -/
lemma periodTransitionGL_def {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (γ : H_rel ≃ₗ[ℤ] H_rel) :
    (periodTransitionGL b γ : Matrix (Fin d) (Fin d) ℤ) =
      (LinearMap.toMatrixAlgEquiv b γ.toLinearMap).transpose := by rfl

/-- Entrywise evaluation of `Dynamics.periodTransitionGL` in terms of basis coordinates. -/
@[simp, grind =] lemma coe_periodTransitionGL_apply {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (γ : H_rel ≃ₗ[ℤ] H_rel) (i j : Fin d) :
    (periodTransitionGL b γ : Matrix (Fin d) (Fin d) ℤ) i j = b.repr (γ (b i)) j := by
  simp [periodTransitionGL_def, LinearMap.toMatrixAlgEquiv_apply]

/-- Integral `GL_d(ℤ)` transition law for period coordinates under `γ : H_rel ≃ₗ[ℤ] H_rel`. -/
theorem periodEvalLinearEquiv_periodRightAct {H_rel : Type*} [AddCommGroup H_rel] {d : ℕ}
    (b : Module.Basis (Fin d) ℤ H_rel) (ξ : H_rel →ₗ[ℤ] ℂ) (γ : H_rel ≃ₗ[ℤ] H_rel) :
    periodEvalLinearEquiv b (periodRightAct ξ γ) =
      Matrix.mulVec ((periodTransitionGL b γ : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℂ))
        (periodEvalLinearEquiv b ξ) := by
  ext i
  simp only [periodEvalLinearEquiv_apply, periodRightAct_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply, coe_periodTransitionGL_apply]
  conv_lhs => rw [← b.sum_repr (γ (b i)), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul, zsmul_eq_mul]

/-- Signed Euclidean area `(1 / 2) * Im(conj(ξ(e_{f,0})) * ξ(e_{f,1}))` of triangle `f : F` under
homological period map `ξ : H_rel →ₗ[ℤ] ℂ`. -/
noncomputable def trianglePeriodArea {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) (f : F) (ξ : H_rel →ₗ[ℤ] ℂ) : ℝ :=
  (1 / 2 : ℝ) * (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im

/-- Definitional formula for `Dynamics.trianglePeriodArea`. -/
lemma trianglePeriodArea_def {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) (f : F) (ξ : H_rel →ₗ[ℤ] ℂ) :
    trianglePeriodArea e f ξ = (1 / 2 : ℝ) * (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im := by rfl

/-- Positively oriented triangulation period cone
`{ξ | ∀ f, 0 < Im(conj(ξ(e_{f,0})) * ξ(e_{f,1}))}`. -/
def triangulationPeriodCone {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) : Set (H_rel →ₗ[ℤ] ℂ) :=
  {ξ : H_rel →ₗ[ℤ] ℂ | ∀ f, 0 < (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im}

/-- Definitional formula for `Dynamics.triangulationPeriodCone`. -/
lemma triangulationPeriodCone_def {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) :
    triangulationPeriodCone e =
      {ξ : H_rel →ₗ[ℤ] ℂ | ∀ f, 0 < (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im} := by rfl

/-- Membership characterization for `Dynamics.triangulationPeriodCone`. -/
@[simp, grind =] lemma mem_triangulationPeriodCone_iff {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} {ξ : H_rel →ₗ[ℤ] ℂ} :
    ξ ∈ triangulationPeriodCone e ↔
      ∀ f, 0 < (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im := by rfl

/-- Characterization of `triangulationPeriodCone` via strict positivity of `trianglePeriodArea`. -/
theorem mem_triangulationPeriodCone_iff_area_pos {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} {ξ : H_rel →ₗ[ℤ] ℂ} :
    ξ ∈ triangulationPeriodCone e ↔ ∀ f, 0 < trianglePeriodArea e f ξ := by
  simp only [mem_triangulationPeriodCone_iff, trianglePeriodArea_def]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Continuity of `trianglePeriodArea e f` on the period space `H_rel →ₗ[ℤ] ℂ`. -/
theorem continuous_trianglePeriodArea {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) (f : F) : Continuous (trianglePeriodArea e f) := by
  have h0 : Continuous (fun ξ : H_rel →ₗ[ℤ] ℂ ↦ ξ (e f 0)) :=
    (continuous_apply (e f 0)).comp continuous_induced_dom
  have h1 : Continuous (fun ξ : H_rel →ₗ[ℤ] ℂ ↦ ξ (e f 1)) :=
    (continuous_apply (e f 1)).comp continuous_induced_dom
  exact continuous_const.mul
    (Complex.continuous_im.comp ((Complex.continuous_conj.comp h0).mul h1))

/-- For any finite face family `F`, `triangulationPeriodCone e` is open in `H_rel →ₗ[ℤ] ℂ`. -/
theorem isOpen_triangulationPeriodCone {H_rel F : Type*} [AddCommGroup H_rel] [Finite F]
    (e : F → Fin 3 → H_rel) : IsOpen (triangulationPeriodCone e) := by
  have h_eq : triangulationPeriodCone e = ⋂ f : F, {ξ | 0 < trianglePeriodArea e f ξ} := by
    ext ξ; rw [mem_triangulationPeriodCone_iff_area_pos, Set.mem_iInter]; rfl
  rw [h_eq]
  exact isOpen_iInter_of_finite fun f ↦
    isOpen_lt continuous_const (continuous_trianglePeriodArea e f)

/-- For any finite face family `F` and `ℤ`-basis `b`, the coordinate image of
`triangulationPeriodCone e` in `Fin d → ℂ` is open. -/
theorem isOpen_image_triangulationPeriodCone {H_rel F : Type*} [AddCommGroup H_rel] [Finite F]
    {d : ℕ} (b : Module.Basis (Fin d) ℤ H_rel) (e : F → Fin 3 → H_rel) :
    IsOpen (periodEvalLinearEquiv b '' triangulationPeriodCone e) :=
  (periodEvalHomeomorph b).isOpenMap _ (isOpen_triangulationPeriodCone e)

/-- Scaling a period map by `r : ℝ` scales `trianglePeriodArea` by `r ^ 2`. -/
@[simp] theorem trianglePeriodArea_smul {H_rel F : Type*} [AddCommGroup H_rel]
    (e : F → Fin 3 → H_rel) (f : F) (r : ℝ) (ξ : H_rel →ₗ[ℤ] ℂ) :
    trianglePeriodArea e f (r • ξ) = r ^ 2 * trianglePeriodArea e f ξ := by
  simp only [trianglePeriodArea_def, LinearMap.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal]
  have hmul : (r : ℂ) * starRingEnd ℂ (ξ (e f 0)) * ((r : ℂ) * ξ (e f 1)) =
      ((r ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)) := by push_cast; ring
  rw [hmul, Complex.im_ofReal_mul]; ring

/-- `triangulationPeriodCone e` is invariant under positive real scaling `r • ξ` (`0 < r`). -/
theorem smul_mem_triangulationPeriodCone {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} {ξ : H_rel →ₗ[ℤ] ℂ}
    (hξ : ξ ∈ triangulationPeriodCone e) {r : ℝ} (hr : 0 < r) :
    r • ξ ∈ triangulationPeriodCone e := by
  rw [mem_triangulationPeriodCone_iff_area_pos] at hξ ⊢
  intro f; rw [trianglePeriodArea_smul]; exact mul_pos (sq_pos_of_pos hr) (hξ f)

/-- Cyclic shift `(e_{f,1}, e_{f,2}, e_{f,0})` of the three oriented boundary edge classes of each
face `f : F`. -/
def shiftTriangleEdges {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) : Fin 3 → H_rel :=
  ![e f 1, e f 2, e f 0]

/-- Definitional formula for `Dynamics.shiftTriangleEdges`. -/
lemma shiftTriangleEdges_def {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdges e f = ![e f 1, e f 2, e f 0] := by rfl

/-- Zeroth edge of `Dynamics.shiftTriangleEdges e f` is `e f 1`. -/
@[simp] lemma shiftTriangleEdges_zero {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdges e f 0 = e f 1 := by rfl

/-- First edge of `Dynamics.shiftTriangleEdges e f` is `e f 2`. -/
@[simp] lemma shiftTriangleEdges_one {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdges e f 1 = e f 2 := by rfl

/-- Second edge of `Dynamics.shiftTriangleEdges e f` is `e f 0`. -/
@[simp] lemma shiftTriangleEdges_two {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdges e f 2 = e f 0 := by rfl

/-- Twice-iterated cyclic shift `(e_{f,2}, e_{f,0}, e_{f,1})` of the three oriented boundary edge
classes of each face `f : F`. -/
def shiftTriangleEdgesTwice {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) : Fin 3 → H_rel :=
  ![e f 2, e f 0, e f 1]

/-- Definitional formula for `Dynamics.shiftTriangleEdgesTwice`. -/
lemma shiftTriangleEdgesTwice_def {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdgesTwice e f = ![e f 2, e f 0, e f 1] := by rfl

/-- Zeroth edge of `Dynamics.shiftTriangleEdgesTwice e f` is `e f 2`. -/
@[simp] lemma shiftTriangleEdgesTwice_zero {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdgesTwice e f 0 = e f 2 := by rfl

/-- First edge of `Dynamics.shiftTriangleEdgesTwice e f` is `e f 0`. -/
@[simp] lemma shiftTriangleEdgesTwice_one {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdgesTwice e f 1 = e f 0 := by rfl

/-- Second edge of `Dynamics.shiftTriangleEdgesTwice e f` is `e f 1`. -/
@[simp] lemma shiftTriangleEdgesTwice_two {H_rel F : Type*} (e : F → Fin 3 → H_rel) (f : F) :
    shiftTriangleEdgesTwice e f 2 = e f 1 := by rfl

private lemma conj_mul_im_cyclic {z₀ z₁ z₂ : ℂ} (hz : z₀ + z₁ + z₂ = 0) :
    (starRingEnd ℂ z₁ * z₂).im = (starRingEnd ℂ z₀ * z₁).im := by
  rw [eq_neg_of_add_eq_zero_right hz]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im]
  ring

/-- When `e f 0 + e f 1 + e f 2 = 0` for every face `f`, shifting triangle edges once preserves
`trianglePeriodArea`. -/
theorem trianglePeriodArea_shiftTriangleEdges {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} (he : ∀ f, e f 0 + e f 1 + e f 2 = 0) (f : F)
    (ξ : H_rel →ₗ[ℤ] ℂ) :
    trianglePeriodArea (shiftTriangleEdges e) f ξ = trianglePeriodArea e f ξ := by
  have hz : ξ (e f 0) + ξ (e f 1) + ξ (e f 2) = 0 := by rw [← map_add, ← map_add, he f, map_zero]
  simp only [trianglePeriodArea_def, shiftTriangleEdges_zero, shiftTriangleEdges_one,
    conj_mul_im_cyclic hz]

/-- When `e f 0 + e f 1 + e f 2 = 0` for every face `f`, shifting triangle edges twice preserves
`trianglePeriodArea`. -/
theorem trianglePeriodArea_shiftTriangleEdgesTwice {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} (he : ∀ f, e f 0 + e f 1 + e f 2 = 0) (f : F)
    (ξ : H_rel →ₗ[ℤ] ℂ) :
    trianglePeriodArea (shiftTriangleEdgesTwice e) f ξ = trianglePeriodArea e f ξ := by
  have hz0 : ξ (e f 0) + ξ (e f 1) + ξ (e f 2) = 0 := by rw [← map_add, ← map_add, he f, map_zero]
  have hz1 : ξ (e f 1) + ξ (e f 2) + ξ (e f 0) = 0 := by linear_combination hz0
  simp only [trianglePeriodArea_def, shiftTriangleEdgesTwice_zero, shiftTriangleEdgesTwice_one,
    conj_mul_im_cyclic hz1, conj_mul_im_cyclic hz0]

/-- Cyclic edge shift `(e_{f,1}, e_{f,2}, e_{f,0})` preserves `triangulationPeriodCone`. -/
theorem triangulationPeriodCone_shiftTriangleEdges {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} (he : ∀ f, e f 0 + e f 1 + e f 2 = 0) :
    triangulationPeriodCone (shiftTriangleEdges e) = triangulationPeriodCone e := by
  ext ξ
  simp only [mem_triangulationPeriodCone_iff_area_pos, trianglePeriodArea_shiftTriangleEdges he]

/-- Twice-iterated cyclic edge shift `(e_{f,2}, e_{f,0}, e_{f,1})` preserves
`triangulationPeriodCone`. -/
theorem triangulationPeriodCone_shiftTriangleEdgesTwice {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} (he : ∀ f, e f 0 + e f 1 + e f 2 = 0) :
    triangulationPeriodCone (shiftTriangleEdgesTwice e) = triangulationPeriodCone e := by
  ext ξ; simp only [mem_triangulationPeriodCone_iff_area_pos,
    trianglePeriodArea_shiftTriangleEdgesTwice he]

/-- Every edge period `ξ (e f i)` (`i : Fin 3`) is nonzero for `ξ ∈ triangulationPeriodCone e`
when `e f 0 + e f 1 + e f 2 = 0`. -/
theorem apply_edge_ne_zero_of_mem_triangulationPeriodCone {H_rel F : Type*} [AddCommGroup H_rel]
    {e : F → Fin 3 → H_rel} (he : ∀ f, e f 0 + e f 1 + e f 2 = 0) {ξ : H_rel →ₗ[ℤ] ℂ}
    (hξ : ξ ∈ triangulationPeriodCone e) (f : F) (i : Fin 3) : ξ (e f i) ≠ 0 := by
  have hpos : 0 < (starRingEnd ℂ (ξ (e f 0)) * ξ (e f 1)).im := hξ f
  have hz0 : ξ (e f 0) + ξ (e f 1) + ξ (e f 2) = 0 := by rw [← map_add, ← map_add, he f, map_zero]
  fin_cases i
  · intro h0; change ξ (e f 0) = 0 at h0
    rw [h0, map_zero, zero_mul, Complex.zero_im] at hpos; exact lt_irrefl 0 hpos
  · intro h1; change ξ (e f 1) = 0 at h1
    rw [h1, mul_zero, Complex.zero_im] at hpos; exact lt_irrefl 0 hpos
  · intro h2; change ξ (e f 2) = 0 at h2
    rw [← conj_mul_im_cyclic hz0, h2, mul_zero, Complex.zero_im] at hpos; exact lt_irrefl 0 hpos

end PeriodCoordinates

/-! ### Symplectic Riemann bilinear area and `Mat_{2×2}(ℝ)` determinant scaling -/

section SymplecticArea

/-- The symplectic Riemann bilinear area `∑ j, Im(conj(A j) * B j)` of canonical absolute period
tuples `A, B : ι → ℂ`. -/
def riemannBilinearArea {ι : Type*} [Fintype ι] (A B : ι → ℂ) : ℝ :=
  ∑ j : ι, (starRingEnd ℂ (A j) * B j).im

/-- Definitional formula for `Dynamics.riemannBilinearArea`. -/
lemma riemannBilinearArea_def {ι : Type*} [Fintype ι] (A B : ι → ℂ) :
    riemannBilinearArea A B = ∑ j : ι, (starRingEnd ℂ (A j) * B j).im := by rfl

/-- `Dynamics.riemannBilinearArea` vanishes when the first period tuple is `0`. -/
@[simp] lemma riemannBilinearArea_zero_left {ι : Type*} [Fintype ι] (B : ι → ℂ) :
    riemannBilinearArea 0 B = 0 := by simp [riemannBilinearArea]

/-- `Dynamics.riemannBilinearArea` vanishes when the second period tuple is `0`. -/
@[simp] lemma riemannBilinearArea_zero_right {ι : Type*} [Fintype ι] (A : ι → ℂ) :
    riemannBilinearArea A 0 = 0 := by simp [riemannBilinearArea]

/-- Real-imaginary expansion of `riemannBilinearArea`:
`riemannBilinearArea A B = ∑ j, ((A j).re * (B j).im - (A j).im * (B j).re)`. -/
theorem riemannBilinearArea_eq_re_im {ι : Type*} [Fintype ι] (A B : ι → ℂ) :
    riemannBilinearArea A B = ∑ j : ι, ((A j).re * (B j).im - (A j).im * (B j).re) := by
  simp only [riemannBilinearArea_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul,
    ← sub_eq_add_neg]

/-- Alternating property `riemannBilinearArea A A = 0`. -/
@[simp] lemma riemannBilinearArea_self {ι : Type*} [Fintype ι] (A : ι → ℂ) :
    riemannBilinearArea A A = 0 := by
  rw [riemannBilinearArea_eq_re_im]; exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- Skew-symmetry of `riemannBilinearArea` under swapping the `A` and `B` period tuples. -/
theorem riemannBilinearArea_swap {ι : Type*} [Fintype ι] (A B : ι → ℂ) :
    riemannBilinearArea B A = -riemannBilinearArea A B := by
  rw [riemannBilinearArea_eq_re_im, riemannBilinearArea_eq_re_im, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Complex conjugate-difference formula
`(I / 2) * ∑ j, (A j * conj(B j) - conj(A j) * B j) = (riemannBilinearArea A B : ℂ)`. -/
theorem riemannBilinearArea_complex {ι : Type*} [Fintype ι] (A B : ι → ℂ) :
    (Complex.I / 2) * ∑ j : ι, (A j * starRingEnd ℂ (B j) - starRingEnd ℂ (A j) * B j) =
      (riemannBilinearArea A B : ℂ) := by
  rw [riemannBilinearArea_eq_re_im, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  apply Complex.ext
  · simp; ring
  · simp

/-- Representation of `riemannBilinearArea A B` via the canonical symplectic matrix
`Matrix.J (Fin g) ℝ` on `(Fin g ⊕ Fin g) → ℝ`. -/
theorem riemannBilinearArea_eq_dotProduct_J {g : ℕ} (A B : Fin g → ℂ) :
    riemannBilinearArea A B =
      dotProduct (Sum.elim (fun j ↦ (A j).im) (fun j ↦ (B j).im))
        (Matrix.mulVec (Matrix.J (Fin g) ℝ)
          (Sum.elim (fun j ↦ (A j).re) (fun j ↦ (B j).re))) := by
  rw [riemannBilinearArea_eq_re_im, Matrix.J, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, zero_add, add_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, mul_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First period tuple `(S · (A, B))₁ : Fin g → ℂ` produced by a `2g × 2g` real matrix `S`
acting simultaneously on `(Re A, Re B)` and `(Im A, Im B)`. -/
def symplecticActFirst {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) : ℂ :=
  ⟨Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inl j),
   Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inl j)⟩

/-- Definitional formula for `Dynamics.symplecticActFirst`. -/
lemma symplecticActFirst_def {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) :
    symplecticActFirst S A B j =
      ⟨Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inl j),
       Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inl j)⟩ := by rfl

/-- Real part of `Dynamics.symplecticActFirst S A B j`. -/
@[simp, grind =] lemma symplecticActFirst_re {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) :
    (symplecticActFirst S A B j).re =
      Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inl j) := by rfl

/-- Imaginary part of `Dynamics.symplecticActFirst S A B j`. -/
@[simp, grind =] lemma symplecticActFirst_im {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) :
    (symplecticActFirst S A B j).im =
      Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inl j) := by rfl

/-- Second period tuple `(S · (A, B))₂ : Fin g → ℂ` produced by a `2g × 2g` real matrix `S`
acting simultaneously on `(Re A, Re B)` and `(Im A, Im B)`. -/
def symplecticActSecond {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) : ℂ :=
  ⟨Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inr j),
   Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inr j)⟩

/-- Definitional formula for `Dynamics.symplecticActSecond`. -/
lemma symplecticActSecond_def {g : ℕ} (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    (A B : Fin g → ℂ) (j : Fin g) :
    symplecticActSecond S A B j =
      ⟨Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inr j),
       Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inr j)⟩ := by rfl

/-- Real part of `Dynamics.symplecticActSecond S A B j`. -/
@[simp, grind =] lemma symplecticActSecond_re {g : ℕ}
    (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (A B : Fin g → ℂ) (j : Fin g) :
    (symplecticActSecond S A B j).re =
      Matrix.mulVec S (Sum.elim (fun k ↦ (A k).re) (fun k ↦ (B k).re)) (Sum.inr j) := by rfl

/-- Imaginary part of `Dynamics.symplecticActSecond S A B j`. -/
@[simp, grind =] lemma symplecticActSecond_im {g : ℕ}
    (S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (A B : Fin g → ℂ) (j : Fin g) :
    (symplecticActSecond S A B j).im =
      Matrix.mulVec S (Sum.elim (fun k ↦ (A k).im) (fun k ↦ (B k).im)) (Sum.inr j) := by rfl

/-- Invariance of `riemannBilinearArea` under `Matrix.symplecticGroup (Fin g) ℝ` acting on the
real and imaginary period vectors in `(Fin g ⊕ Fin g) → ℝ`. -/
theorem riemannBilinearArea_symplectic_invariant {g : ℕ}
    {S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hS : S ∈ Matrix.symplecticGroup (Fin g) ℝ) (A B : Fin g → ℂ) :
    riemannBilinearArea (symplecticActFirst S A B) (symplecticActSecond S A B) =
      riemannBilinearArea A B := by
  rw [riemannBilinearArea_eq_dotProduct_J, riemannBilinearArea_eq_dotProduct_J]
  have hre : (Sum.elim (fun j ↦ (symplecticActFirst S A B j).re)
      (fun j ↦ (symplecticActSecond S A B j).re)) =
      Matrix.mulVec S (Sum.elim (fun j ↦ (A j).re) (fun j ↦ (B j).re)) := by ext x; cases x <;> rfl
  have him : (Sum.elim (fun j ↦ (symplecticActFirst S A B j).im)
      (fun j ↦ (symplecticActSecond S A B j).im)) =
      Matrix.mulVec S (Sum.elim (fun j ↦ (A j).im) (fun j ↦ (B j).im)) := by ext x; cases x <;> rfl
  have hSJ : S.transpose * Matrix.J (Fin g) ℝ * S = Matrix.J (Fin g) ℝ :=
    (SymplecticGroup.mem_iff').mp hS
  rw [hre, him, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hSJ]

/-- The `ℝ`-linear post-composition action of `M : Matrix (Fin 2) (Fin 2) ℝ` on `ℂ ≅ ℝ²` in the
ordered basis `(1, I)`. -/
def matTwoRealAct (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨M 0 0 * z.re + M 0 1 * z.im, M 1 0 * z.re + M 1 1 * z.im⟩
  map_add' z w := by apply Complex.ext <;> (simp; ring)
  map_smul' r z := by apply Complex.ext <;> (simp; ring)

/-- Definitional formula for `Dynamics.matTwoRealAct`. -/
lemma matTwoRealAct_def (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    matTwoRealAct M z = ⟨M 0 0 * z.re + M 0 1 * z.im, M 1 0 * z.re + M 1 1 * z.im⟩ := by rfl

/-- Real part of `Dynamics.matTwoRealAct M z`. -/
@[simp, grind =] lemma matTwoRealAct_re (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matTwoRealAct M z).re = M 0 0 * z.re + M 0 1 * z.im := by rfl

/-- Imaginary part of `Dynamics.matTwoRealAct M z`. -/
@[simp, grind =] lemma matTwoRealAct_im (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (matTwoRealAct M z).im = M 1 0 * z.re + M 1 1 * z.im := by rfl

/-- The identity matrix acts trivially under `Dynamics.matTwoRealAct`. -/
@[simp, grind =] theorem matTwoRealAct_one (z : ℂ) : matTwoRealAct 1 z = z := by
  apply Complex.ext <;> simp

/-- Multiplicativity of `Dynamics.matTwoRealAct` under matrix multiplication. -/
@[simp, grind =] theorem matTwoRealAct_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    matTwoRealAct (M * N) z = matTwoRealAct M (matTwoRealAct N z) := by
  apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Integer-scalar compatibility of `Dynamics.matTwoRealAct`. -/
@[simp, grind =] theorem matTwoRealAct_intCast_mul (M : Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (z : ℂ) :
    matTwoRealAct M ((n : ℂ) * z) = (n : ℂ) * matTwoRealAct M z := by
  have heq : ∀ w : ℂ, (n : ℂ) * w = (n : ℝ) • w := fun w ↦ by apply Complex.ext <;> simp
  rw [heq, map_smul, heq]

/-- Scoped scalar action of `Matrix (Fin 2) (Fin 2) ℝ` on `ℂ` via `matTwoRealAct`. -/
scoped instance instSMulMatrixFinTwoComplex : SMul (Matrix (Fin 2) (Fin 2) ℝ) ℂ where
  smul M z := matTwoRealAct M z

/-- Scoped distributive multiplicative action of `Matrix (Fin 2) (Fin 2) ℝ` on `ℂ` (inducing the
diagonal coordinatewise action `M • A` on `ι → ℂ`). -/
scoped instance instDistribMulActionMatrixFinTwoComplex :
    DistribMulAction (Matrix (Fin 2) (Fin 2) ℝ) ℂ where
  one_smul z := by change matTwoRealAct 1 z = z; apply Complex.ext <;> simp [matTwoRealAct]
  mul_smul M N z := by
    change matTwoRealAct (M * N) z = matTwoRealAct M (matTwoRealAct N z)
    apply Complex.ext <;> (simp [matTwoRealAct, Matrix.mul_apply, Fin.sum_univ_two]; ring)
  smul_zero M := map_zero (matTwoRealAct M)
  smul_add M z w := map_add (matTwoRealAct M) z w

/-- Real part of `M • z` for `M : Matrix (Fin 2) (Fin 2) ℝ` and `z : ℂ`. -/
@[simp, grind =] lemma matrixFinTwo_smul_complex_re (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (M • z).re = M 0 0 * z.re + M 0 1 * z.im := by rfl

/-- Imaginary part of `M • z` for `M : Matrix (Fin 2) (Fin 2) ℝ` and `z : ℂ`. -/
@[simp, grind =] lemma matrixFinTwo_smul_complex_im (M : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (M • z).im = M 1 0 * z.re + M 1 1 * z.im := by rfl

/-- Determinant scaling law for `riemannBilinearArea` under `Matrix (Fin 2) (Fin 2) ℝ`:
`riemannBilinearArea (M • A) (M • B) = M.det * riemannBilinearArea A B`. -/
theorem riemannBilinearArea_smul_matrix {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (A B : ι → ℂ) :
    riemannBilinearArea (M • A) (M • B) = M.det * riemannBilinearArea A B := by
  rw [riemannBilinearArea_eq_re_im, riemannBilinearArea_eq_re_im, Matrix.det_fin_two,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, matrixFinTwo_smul_complex_re, matrixFinTwo_smul_complex_im]; ring

end SymplecticArea

/-! ### Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Standard genus-`1` one-vertex two-face three-edge torus triangulation: `|V| = 1`, `|E| = 3`,
`|F| = 2`. -/
theorem isClosedTriangulation_torus : IsClosedTriangulation (Fin 1) (Fin 3) (Fin 2) 1 := by
  rw [isClosedTriangulation_iff]; decide

/-- Positive `[Nontrivial]` witness for `IsClosedTriangulation` on `Fin 2` vertices (`g = 1`,
`4` faces, `6` edges). -/
theorem exists_isClosedTriangulation_fin_two :
    ∃ g : ℕ, IsClosedTriangulation (Fin 2) (Fin 6) (Fin 4) g :=
  ⟨1, by rw [isClosedTriangulation_iff]; decide⟩

/-- Negative `[Nontrivial]` witness for `IsClosedTriangulation` on `Fin 2` vertices (`g = 2` fails
Euler's relation for `4` faces and `6` edges). -/
theorem exists_not_isClosedTriangulation_fin_two :
    ∃ g : ℕ, ¬ IsClosedTriangulation (Fin 2) (Fin 6) (Fin 4) g :=
  ⟨2, by rw [isClosedTriangulation_iff]; decide⟩

/-- Positive `[Nontrivial]` witness for `IsConeAngleAssignment` on `Fin 2` vertices and `Fin 4`
faces (`κ = 0`, equilateral angles `θ = π / 3`, `6` corners per vertex). -/
theorem exists_isConeAngleAssignment_fin_two :
    ∃ (κ : Fin 2 → ℕ) (θ : Fin 4 × Fin 3 → ℝ) (vert : Fin 4 × Fin 3 → Fin 2),
      IsConeAngleAssignment κ θ vert := by
  refine ⟨fun _ ↦ 0, fun _ ↦ Real.pi / 3, fun c ↦ if c.1.val < 2 then 0 else 1, ?_⟩
  rw [isConeAngleAssignment_iff]
  refine ⟨fun _ ↦ by positivity, fun _ ↦ by rw [Fin.sum_univ_three]; ring, fun v ↦ ?_⟩
  have hcard : ∀ w : Fin 2, (Finset.univ.filter (fun c : Fin 4 × Fin 3 ↦
      (if c.1.val < 2 then (0 : Fin 2) else 1) = w)).card = 6 := by decide
  rw [Finset.sum_const, hcard v, nsmul_eq_mul]; push_cast; ring

/-- Negative `[Nontrivial]` witness for `IsConeAngleAssignment` on `Fin 2` vertices and `Fin 4`
faces (`κ = 1` violates Gauss–Bonnet for `θ = π / 3`). -/
theorem exists_not_isConeAngleAssignment_fin_two :
    ∃ (κ : Fin 2 → ℕ) (θ : Fin 4 × Fin 3 → ℝ) (vert : Fin 4 × Fin 3 → Fin 2),
      ¬ IsConeAngleAssignment κ θ vert := by
  refine ⟨fun _ ↦ 1, fun _ ↦ Real.pi / 3, fun _ ↦ 0, ?_⟩
  rw [isConeAngleAssignment_iff]; rintro ⟨_, _, hvert⟩
  have h1 := hvert 1
  have hempty : Finset.univ.filter (fun _ : Fin 4 × Fin 3 ↦ (0 : Fin 2) = 1) = ∅ := by decide
  rw [hempty, Finset.sum_empty] at h1; push_cast at h1; linarith [Real.pi_pos]

/-- Oriented triangle edge classes on `ℤ × ℤ` for the two-triangle decomposition of the flat
torus, satisfying `e f 0 + e f 1 + e f 2 = 0` for both `f : Fin 2`. -/
def torusTriangleEdges (f : Fin 2) : Fin 3 → ℤ × ℤ :=
  if f = 0 then ![(1, 0), (0, 1), (-1, -1)] else ![(-1, 0), (0, -1), (1, 1)]

/-- Definitional formula for `Dynamics.torusTriangleEdges`. -/
lemma torusTriangleEdges_def (f : Fin 2) : torusTriangleEdges f =
    if f = 0 then ![(1, 0), (0, 1), (-1, -1)] else ![(-1, 0), (0, -1), (1, 1)] := by rfl

/-- Oriented boundary edges of face `0` in `Dynamics.torusTriangleEdges`. -/
@[simp, grind =] lemma torusTriangleEdges_zero :
    torusTriangleEdges 0 = ![(1, 0), (0, 1), (-1, -1)] := by rfl

/-- Oriented boundary edges of face `1` in `Dynamics.torusTriangleEdges`. -/
@[simp, grind =] lemma torusTriangleEdges_one :
    torusTriangleEdges 1 = ![(-1, 0), (0, -1), (1, 1)] := by rfl

/-- Every face of `torusTriangleEdges` has closed boundary `e f 0 + e f 1 + e f 2 = 0`. -/
theorem torusTriangleEdges_sum_eq_zero (f : Fin 2) :
    torusTriangleEdges f 0 + torusTriangleEdges f 1 + torusTriangleEdges f 2 = 0 := by
  fin_cases f <;> decide

private noncomputable def squareTorusPeriod : (ℤ × ℤ) →ₗ[ℤ] ℂ where
  toFun p := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  map_add' p q := by simp; ring
  map_smul' r p := by simp [zsmul_eq_mul]; ring

private noncomputable def negSquareTorusPeriod : (ℤ × ℤ) →ₗ[ℤ] ℂ where
  toFun p := (p.1 : ℂ) - (p.2 : ℂ) * Complex.I
  map_add' p q := by simp; ring
  map_smul' r p := by simp [zsmul_eq_mul]; ring

/-- Positive `[Nontrivial]` witness for `triangulationPeriodCone`: the square-torus period map
`(1, I)` lies in `triangulationPeriodCone torusTriangleEdges`. -/
theorem exists_mem_triangulationPeriodCone_torus :
    ∃ ξ : (ℤ × ℤ) →ₗ[ℤ] ℂ, ξ ∈ triangulationPeriodCone torusTriangleEdges := by
  refine ⟨squareTorusPeriod, ?_⟩
  rw [mem_triangulationPeriodCone_iff]; intro f
  fin_cases f <;> simp [squareTorusPeriod]

/-- Negative `[Nontrivial]` witness for `triangulationPeriodCone`: the orientation-reversed period
map `(1, -I)` does not lie in `triangulationPeriodCone torusTriangleEdges`. -/
theorem exists_not_mem_triangulationPeriodCone_torus :
    ∃ ξ : (ℤ × ℤ) →ₗ[ℤ] ℂ, ξ ∉ triangulationPeriodCone torusTriangleEdges := by
  refine ⟨negSquareTorusPeriod, ?_⟩
  rw [mem_triangulationPeriodCone_iff]; intro h
  have h0 := h 0
  simp [negSquareTorusPeriod] at h0; linarith

/-- Positive `[Nontrivial]` witness for `IsRelativeHomologySeq`: the split short exact sequence
`0 → (Fin 2 → ℤ) → (Fin 2 → ℤ) × reducedZeroHomology (Fin 2) → reducedZeroHomology (Fin 2) → 0`
at genus `g = 1` and `|V| = 2`, realizing relative rank `3`. -/
theorem exists_isRelativeHomologySeq_fin_two :
    ∃ (ι : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) × reducedZeroHomology (Fin 2))
      (bdry : (Fin 2 → ℤ) × reducedZeroHomology (Fin 2) →ₗ[ℤ] reducedZeroHomology (Fin 2)),
      IsRelativeHomologySeq ι bdry ∧
        Module.finrank ℤ ((Fin 2 → ℤ) × reducedZeroHomology (Fin 2)) = 3 := by
  let ι : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) × reducedZeroHomology (Fin 2) :=
    LinearMap.inl ℤ (Fin 2 → ℤ) (reducedZeroHomology (Fin 2))
  let bdry : (Fin 2 → ℤ) × reducedZeroHomology (Fin 2) →ₗ[ℤ] reducedZeroHomology (Fin 2) :=
    LinearMap.snd ℤ (Fin 2 → ℤ) (reducedZeroHomology (Fin 2))
  have hseq : IsRelativeHomologySeq ι bdry := by
    rw [isRelativeHomologySeq_iff_range_eq_ker]
    refine ⟨fun x y h ↦ congrArg Prod.fst h, ?_, fun y ↦ ⟨(0, y), rfl⟩⟩
    ext ⟨a, b⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ι, bdry, LinearMap.snd_apply,
      LinearMap.inl_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ (congrArg Prod.snd hx).symm, fun hb ↦ ⟨a, Prod.ext rfl hb.symm⟩⟩
  have hrank : Module.finrank ℤ ((Fin 2 → ℤ) × reducedZeroHomology (Fin 2)) = 3 := by
    have h1 := finrank_of_isRelativeHomologySeq (g := 1) hseq
      (by rw [Module.finrank_pi (R := ℤ), Fintype.card_fin])
    rw [Fintype.card_fin] at h1
    omega
  exact ⟨ι, bdry, hseq, hrank⟩

/-- Negative `[Nontrivial]` witness for `IsRelativeHomologySeq`: replacing `bdry` by the zero map
onto `reducedZeroHomology (Fin 2)` fails surjectivity. -/
theorem exists_not_isRelativeHomologySeq_fin_two :
    ∃ (ι : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) × reducedZeroHomology (Fin 2))
      (bdry : (Fin 2 → ℤ) × reducedZeroHomology (Fin 2) →ₗ[ℤ] reducedZeroHomology (Fin 2)),
      ¬ IsRelativeHomologySeq ι bdry := by
  refine ⟨LinearMap.inl ℤ _ _, 0, fun h ↦ ?_⟩
  let e : reducedZeroHomology (Fin 2) := ⟨![1, -1], by simp [Fin.sum_univ_two]⟩
  obtain ⟨x, hx⟩ := h.surjective_bdry e
  have h0 : ((0 : reducedZeroHomology (Fin 2)) : Fin 2 → ℤ) 0 = (e : Fin 2 → ℤ) 0 :=
    congrArg (fun v : reducedZeroHomology (Fin 2) ↦ (v : Fin 2 → ℤ) 0) hx
  simp [e] at h0

end Witnesses

end Dynamics
