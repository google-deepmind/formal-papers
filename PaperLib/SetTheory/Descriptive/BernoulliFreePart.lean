module

public import PaperLib.Combinatorics.Grid.UnitCube
public import PaperLib.SetTheory.Descriptive.GreedyMarker
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# The Free Part of the Bernoulli Shift on Countable Abelian Groups

This module formalizes the free part
$F(A^G) = \{x \in A^G \mid \forall g \ne 0,\, g \cdot x \ne x\}$ of the additive Bernoulli shift
`SymbolicDynamics.FullShift.shift` on configurations $G \to A$ over an abelian group $G$, together
with its shift action, subspace topology, Polish space structure, clopen cylinder basis (and
$\ell^\infty$-box cylinder basis on $\mathbb{Z}^n$), zero-dimensionality, orbit equivalence
relation, $\mathbb{N}_\infty$-valued $\ell^\infty$ orbit distance on $F(A^{\mathbb{Z}^n})$,
Schreier graphs, and non-vacuity and sharpness witnesses.

## Main declarations

- `Descriptive.addFreePart`, `Descriptive.freeShift`, `Descriptive.instAddActionAddFreePart`:
  the free part $F(A^G) \subseteq (G \to A)$ of the additive Bernoulli shift, the restricted shift
  action $G \curvearrowright F(A^G)$, and its `AddAction` instance.
- `Descriptive.isOpen_shift_ne`, `Descriptive.isGδ_addFreePart`,
  `Descriptive.polishSpace_addFreePart`, `Descriptive.homeomorphFreeShift`,
  `Descriptive.continuous_freeShift_prod`, `Descriptive.totallyDisconnectedSpace_addFreePart`:
  topological and Polish-space properties of $F(A^G)$ and continuity of the shift action.
- `Descriptive.freeCylinder`, `Descriptive.supBallFinset`,
  `Descriptive.isClopen_freeCylinder`, `Descriptive.preimage_freeShift_freeCylinder`,
  `Descriptive.exists_freeCylinder_subset_of_isOpen`,
  `Descriptive.exists_freeCylinder_supBall_subset_of_isOpen`,
  `Descriptive.isOpen_iff_forall_exists_freeCylinder`,
  `Descriptive.isOpen_iff_forall_exists_freeCylinder_supBall`:
  cylinder sets inside $F(A^G)$ and their neighborhood/basis characterizations, including the
  closed $\ell^\infty$-box cylinder basis on $F(A^{\mathbb{Z}^n})$.
- `Descriptive.SameOrbit`, `Descriptive.existsUnique_freeShift_eq_of_sameOrbit`,
  `Descriptive.orbitDist`, `Descriptive.orbitDist_eq_top_iff`,
  `Descriptive.orbitDist_freeShift_eq`, `Descriptive.orbitDist_symm`,
  `Descriptive.orbitDist_triangle`, `Descriptive.orbitDist_eq_zero_iff`,
  `Descriptive.exists_freeShift_eq_and_intVecSupNorm_lt_of_orbitDist_lt`:
  orbit equivalence relation on $F(A^G)$ and the extended $\ell^\infty$ orbit distance
  $F(A^{\mathbb{Z}^n}) \times F(A^{\mathbb{Z}^n}) \to \mathbb{N}_\infty$.
- `Descriptive.schreierGraph`, `Descriptive.stdSchreierGraph`,
  `Descriptive.isClosed_schreierGraph_adj`, `Descriptive.isClosed_stdSchreierGraph_adj`,
  `Descriptive.isClopen_schreierGraph_neighbors`:
  Schreier graphs on $F(A^G)$, the standard $\mathbb{Z}^n$ Schreier graph, closedness of the
  adjacency relation for finite generating sets, and clopenness of neighbor saturations.
- `Descriptive.nontrivial_addFreePart_bool_intVec`,
  `Descriptive.exists_stdSchreierGraph_adj_bool_intVec`,
  `Descriptive.exists_not_sameOrbit_bool_intVec`,
  `Descriptive.const_notMem_addFreePart`,
  `Descriptive.not_isOpen_stdSchreierGraph_adj_bool_intVec`:
  non-vacuity, multi-orbit, non-tautology, and non-openness sharpness witnesses.

## References

* Su Gao, Tianhao Wang, *Strong marker sets and applications*, arXiv:2502.00598 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Descriptive

open Set SymbolicDynamics.FullShift

section FreePartCore

/-- The free part $F(A^G) \subseteq (G \to A)$ of the additive Bernoulli shift on an abelian group
$G$: configurations $x : G \to A$ whose stabilizer under `SymbolicDynamics.FullShift.shift` is
trivial. -/
def addFreePart (A G : Type*) [AddCommGroup G] : Set (G → A) :=
  {x | ∀ g : G, g ≠ 0 → shift g x ≠ x}

variable {A G : Type*} [AddCommGroup G]

/-- Definitional expansion of `Descriptive.addFreePart`. -/
lemma addFreePart_def :
    addFreePart A G = {x : G → A | ∀ g : G, g ≠ 0 → shift g x ≠ x} := rfl

/-- Membership characterization for `Descriptive.addFreePart`. -/
@[simp, grind =] lemma mem_addFreePart_iff {x : G → A} :
    x ∈ addFreePart A G ↔ ∀ g : G, g ≠ 0 → shift g x ≠ x := Iff.rfl

/-- Any group element fixing a point of `Descriptive.addFreePart` under the Bernoulli shift must
be $0$. -/
lemma eq_zero_of_shift_eq {x : G → A} (hx : x ∈ addFreePart A G) {g : G}
    (hg : shift g x = x) : g = 0 := by
  by_contra hne
  exact hx g hne hg

/-- The free part `Descriptive.addFreePart` is invariant under the Bernoulli shift. -/
lemma addFreePart_shift_mem (g : G) {x : G → A} (hx : x ∈ addFreePart A G) :
    shift g x ∈ addFreePart A G := by
  intro h hh heq
  apply hx h hh
  ext k
  have hk := congr_fun heq (k - g)
  have hkey : g + (h + (k - g)) = h + k := by
    rw [add_left_comm, add_sub_cancel]
  simpa [shift_apply, hkey, add_sub_cancel] using hk

/-- Shifting preserves membership in `Descriptive.addFreePart`. -/
lemma addFreePart_shift_mem_iff (g : G) {x : G → A} :
    shift g x ∈ addFreePart A G ↔ x ∈ addFreePart A G := by
  refine ⟨fun h ↦ ?_, addFreePart_shift_mem g⟩
  have h' := addFreePart_shift_mem (-g) h
  have h0 : shift (-g) (shift g x) = x := by
    ext k
    simp [shift_apply]
  rwa [h0] at h'

/-- The Bernoulli shift restricted to the free part `Descriptive.addFreePart A G`. -/
def freeShift (g : G) (x : addFreePart A G) : addFreePart A G :=
  ⟨shift g x.val, addFreePart_shift_mem g x.property⟩

/-- Definitional expansion of `Descriptive.freeShift`. -/
lemma freeShift_def (g : G) (x : addFreePart A G) :
    freeShift g x = ⟨shift g x.val, addFreePart_shift_mem g x.property⟩ := rfl

/-- Underlying configuration of `Descriptive.freeShift`. -/
@[simp, grind =] lemma val_freeShift (g : G) (x : addFreePart A G) :
    (freeShift g x).val = shift g x.val := rfl

/-- Shifting by $0$ acts as the identity on `Descriptive.addFreePart A G`. -/
@[simp, grind =] lemma freeShift_zero (x : addFreePart A G) :
    freeShift (0 : G) x = x := by
  ext h
  simp

/-- Addition law for `Descriptive.freeShift` on an abelian group $G$. -/
lemma freeShift_add (g₁ g₂ : G) (x : addFreePart A G) :
    freeShift (g₁ + g₂) x = freeShift g₁ (freeShift g₂ x) := by
  ext h
  simp [add_left_comm, add_assoc]

/-- Left inverse law for `Descriptive.freeShift`. -/
@[simp, grind =] lemma freeShift_neg_add (g : G) (x : addFreePart A G) :
    freeShift (-g) (freeShift g x) = x := by
  rw [← freeShift_add, neg_add_cancel, freeShift_zero]

/-- Right inverse law for `Descriptive.freeShift`. -/
@[simp, grind =] lemma freeShift_add_neg (g : G) (x : addFreePart A G) :
    freeShift g (freeShift (-g) x) = x := by
  rw [← freeShift_add, add_neg_cancel, freeShift_zero]

/-- Commutativity of shifts in `Descriptive.freeShift`. -/
lemma freeShift_comm (g₁ g₂ : G) (x : addFreePart A G) :
    freeShift g₁ (freeShift g₂ x) = freeShift g₂ (freeShift g₁ x) := by
  rw [← freeShift_add, add_comm, freeShift_add]

/-- Every shift map `Descriptive.freeShift g` is injective. -/
lemma freeShift_injective (g : G) :
    Function.Injective (freeShift (A := A) g) := by
  intro x y hxy
  have h := congr_arg (freeShift (-g)) hxy
  simpa using h

/-- Every shift map `Descriptive.freeShift g` is surjective. -/
lemma freeShift_surjective (g : G) :
    Function.Surjective (freeShift (A := A) g) :=
  fun y ↦ ⟨freeShift (-g) y, freeShift_add_neg g y⟩

/-- Every shift map `Descriptive.freeShift g` is bijective. -/
lemma freeShift_bijective (g : G) :
    Function.Bijective (freeShift (A := A) g) :=
  ⟨freeShift_injective g, freeShift_surjective g⟩

/-- Freeness of `Descriptive.freeShift`: any $g \in G$ fixing $x \in F(A^G)$ is $0$. -/
lemma eq_zero_of_freeShift_eq {g : G} {x : addFreePart A G}
    (hg : freeShift g x = x) : g = 0 :=
  eq_zero_of_shift_eq x.property (congr_arg Subtype.val hg)

/-- Two shifts of a point in `Descriptive.addFreePart A G` coincide iff the group elements are
equal. -/
lemma freeShift_eq_iff_eq {g₁ g₂ : G} {x : addFreePart A G} :
    freeShift g₁ x = freeShift g₂ x ↔ g₁ = g₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub : freeShift (g₁ - g₂) x = x := by
    rw [sub_eq_add_neg, freeShift_add, freeShift_comm, h, freeShift_neg_add]
  exact sub_eq_zero.mp (eq_zero_of_freeShift_eq hsub)

/-- The canonical `AddAction` of $G$ on `Descriptive.addFreePart A G` given by
`Descriptive.freeShift`. -/
instance instAddActionAddFreePart : AddAction G (addFreePart A G) where
  vadd := freeShift
  zero_vadd := freeShift_zero
  add_vadd := freeShift_add

/-- Evaluation of `+ᵥ` on `Descriptive.addFreePart A G` as `Descriptive.freeShift`. -/
@[simp, grind =] lemma vadd_addFreePart_eq_freeShift (g : G) (x : addFreePart A G) :
    g +ᵥ x = freeShift g x := rfl

end FreePartCore

section FreePartTopology

variable {A G : Type*} [AddCommGroup G]

/-- For any $g \in G$ and Hausdorff alphabet $A$, the set $\{x \in A^G \mid g \cdot x \ne x\}$ is
open in the product topology on $G \to A$. -/
theorem isOpen_shift_ne [TopologicalSpace A] [T2Space A] (g : G) :
    IsOpen {x : G → A | shift g x ≠ x} :=
  isOpen_ne_fun (continuous_shift g) continuous_id

/-- For a countable abelian group $G$ and Hausdorff alphabet $A$, the free part
`Descriptive.addFreePart A G` is a $G_\delta$ subset of $G \to A$. -/
theorem isGδ_addFreePart [Countable G] [TopologicalSpace A] [T2Space A] :
    IsGδ (addFreePart A G) := by
  have h_eq : addFreePart A G =
      ⋂ g ∈ ({g : G | g ≠ 0} : Set G), {x : G → A | shift g x ≠ x} := by
    ext x
    simp [addFreePart_def]
  rw [h_eq]
  exact IsGδ.biInter_of_isOpen (Set.to_countable _) fun g _ ↦ isOpen_shift_ne g

/-- For a countable abelian group $G$ and a Polish alphabet $A$, the free part
`Descriptive.addFreePart A G` is a Polish space. -/
theorem polishSpace_addFreePart [Countable G] [TopologicalSpace A] [PolishSpace A] :
    PolishSpace (addFreePart A G) :=
  (isGδ_addFreePart (A := A) (G := G)).polishSpace

/-- Each shift map `Descriptive.freeShift g` is continuous. -/
@[fun_prop] lemma continuous_freeShift [TopologicalSpace A] (g : G) :
    Continuous (freeShift (A := A) g) :=
  ((continuous_shift g).comp continuous_subtypeVal).subtype_mk _

/-- The shift map `Descriptive.freeShift g` bundled as a self-homeomorphism of
`Descriptive.addFreePart A G`. -/
def homeomorphFreeShift [TopologicalSpace A] (g : G) :
    addFreePart A G ≃ₜ addFreePart A G where
  toFun := freeShift g
  invFun := freeShift (-g)
  left_inv := freeShift_neg_add g
  right_inv := freeShift_add_neg g
  continuous_toFun := continuous_freeShift g
  continuous_invFun := continuous_freeShift (-g)

/-- Forward evaluation of `Descriptive.homeomorphFreeShift`. -/
@[simp, grind =] lemma homeomorphFreeShift_apply [TopologicalSpace A] (g : G)
    (x : addFreePart A G) :
    homeomorphFreeShift g x = freeShift g x := rfl

/-- Inverse evaluation of `Descriptive.homeomorphFreeShift`. -/
@[simp, grind =] lemma homeomorphFreeShift_symm_apply [TopologicalSpace A] (g : G)
    (x : addFreePart A G) :
    (homeomorphFreeShift g).symm x = freeShift (-g) x := rfl

/-- Each shift map `Descriptive.freeShift g` is a homeomorphism. -/
theorem isHomeomorph_freeShift [TopologicalSpace A] (g : G) :
    IsHomeomorph (freeShift (A := A) g) :=
  (homeomorphFreeShift g).isHomeomorph

/-- When $G$ carries the discrete topology, the shift action $G \times F(A^G) \to F(A^G)$ is
jointly continuous. -/
theorem continuous_freeShift_prod [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace A] :
    Continuous fun p : G × addFreePart A G ↦ freeShift p.1 p.2 :=
  continuous_prod_of_discrete_left.mpr fun g ↦ continuous_freeShift g

/-- If $A$ is totally disconnected, then `Descriptive.addFreePart A G` is totally disconnected. -/
theorem totallyDisconnectedSpace_addFreePart [TopologicalSpace A] [TotallyDisconnectedSpace A] :
    TotallyDisconnectedSpace (addFreePart A G) :=
  inferInstance

/-- The cylinder set in `Descriptive.addFreePart A G` determined by agreeing with $x : G \to A$
on a finite set $U \subseteq G$. -/
def freeCylinder (U : Finset G) (x : G → A) : Set (addFreePart A G) :=
  Subtype.val ⁻¹' cylinder U x

/-- Definitional expansion of `Descriptive.freeCylinder`. -/
lemma freeCylinder_def (U : Finset G) (x : G → A) :
    freeCylinder U x = Subtype.val ⁻¹' cylinder U x := rfl

/-- Membership characterization for `Descriptive.freeCylinder`. -/
@[simp, grind =] lemma mem_freeCylinder_iff {U : Finset G} {x : G → A} {y : addFreePart A G} :
    y ∈ freeCylinder U x ↔ ∀ i ∈ U, y.val i = x i := Iff.rfl

/-- Every point of `Descriptive.addFreePart A G` belongs to every cylinder centered at itself. -/
lemma self_mem_freeCylinder (U : Finset G) (x : addFreePart A G) :
    x ∈ freeCylinder U x.val :=
  fun _ _ ↦ rfl

/-- Larger finite supports define smaller cylinder sets. -/
lemma freeCylinder_anti {U₁ U₂ : Finset G} (hU : U₁ ⊆ U₂) (x : G → A) :
    freeCylinder U₂ x ⊆ freeCylinder U₁ x :=
  fun _ hy i hi ↦ hy i (hU hi)

/-- Cylinders in `Descriptive.addFreePart A G` are open when $A$ is discrete. -/
lemma isOpen_freeCylinder [TopologicalSpace A] [DiscreteTopology A] (U : Finset G) (x : G → A) :
    IsOpen (freeCylinder U x) :=
  (isOpen_cylinder U x).preimage continuous_subtypeVal

/-- Cylinders in `Descriptive.addFreePart A G` are closed when $A$ is $T_1$. -/
lemma isClosed_freeCylinder [TopologicalSpace A] [T1Space A] (U : Finset G) (x : G → A) :
    IsClosed (freeCylinder U x) :=
  (isClosed_cylinder U x).preimage continuous_subtypeVal

/-- Cylinders in `Descriptive.addFreePart A G` are clopen when $A$ is discrete. -/
lemma isClopen_freeCylinder [TopologicalSpace A] [DiscreteTopology A] (U : Finset G) (x : G → A) :
    IsClopen (freeCylinder U x) :=
  ⟨isClosed_freeCylinder U x, isOpen_freeCylinder U x⟩

/-- Preimage of a cylinder under `Descriptive.freeShift g` is a translated cylinder. -/
lemma preimage_freeShift_freeCylinder (g : G) (U : Finset G) (x : G → A) :
    freeShift g ⁻¹' freeCylinder U x =
      freeCylinder (U.map (Equiv.addLeft g).toEmbedding) (shift (-g) x) := by
  ext y
  simp only [mem_preimage, mem_freeCylinder_iff, val_freeShift, shift_apply, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.coe_addLeft]
  refine ⟨?_, ?_⟩
  · rintro hy j ⟨i, hi, rfl⟩
    simpa [add_assoc] using hy i hi
  · intro hy i hi
    simpa [add_assoc] using hy (g + i) ⟨i, hi, rfl⟩

/-- Image of a cylinder under `Descriptive.freeShift g` is a translated cylinder. -/
lemma image_freeShift_freeCylinder (g : G) (U : Finset G) (x : G → A) :
    freeShift g '' freeCylinder U x =
      freeCylinder (U.map (Equiv.addLeft (-g)).toEmbedding) (shift g x) := by
  have hpre := preimage_freeShift_freeCylinder (-g) U x
  rw [neg_neg] at hpre
  rw [← hpre]
  ext y
  refine ⟨?_, fun hy ↦ ⟨freeShift (-g) y, hy, freeShift_add_neg g y⟩⟩
  rintro ⟨z, hz, rfl⟩
  simpa using hz

/-- Every open neighborhood of $x \in F(A^G)$ contains a cylinder around $x$. -/
theorem exists_freeCylinder_subset_of_isOpen [TopologicalSpace A]
    {U : Set (addFreePart A G)} (hU : IsOpen U) {x : addFreePart A G} (hx : x ∈ U) :
    ∃ F : Finset G, freeCylinder F x.val ⊆ U := by
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hVopen, rfl⟩
  have hVnhds : V ∈ nhds x.val := hVopen.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at hVnhds
  rcases hVnhds with ⟨I, t, ht, hsub⟩
  refine ⟨I, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  have hyi : y.val i = x.val i := hy i hi
  rw [hyi]
  exact mem_of_mem_nhds (ht i)

/-- When $A$ is discrete, a subset of `Descriptive.addFreePart A G` is open if and only if every
point has a cylinder neighborhood contained in the subset. -/
theorem isOpen_iff_forall_exists_freeCylinder [TopologicalSpace A] [DiscreteTopology A]
    {U : Set (addFreePart A G)} :
    IsOpen U ↔ ∀ x ∈ U, ∃ F : Finset G, freeCylinder F x.val ⊆ U := by
  refine ⟨fun hU x hx ↦ exists_freeCylinder_subset_of_isOpen hU hx, fun h ↦ ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases h x hx with ⟨F, hF⟩
  exact ⟨freeCylinder F x.val, hF, isOpen_freeCylinder F x.val, self_mem_freeCylinder F x⟩

end FreePartTopology

section SupBallCylinders

/-- The closed $\ell^\infty$ ball $[-N, N]^n \cap \mathbb{Z}^n$ packaged as a `Finset`. -/
def supBallFinset (n N : ℕ) : Finset (Fin n → ℤ) :=
  Combinatorics.Grid.gridBox n (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))

/-- Definitional expansion of `Descriptive.supBallFinset`. -/
lemma supBallFinset_def (n N : ℕ) :
    supBallFinset n N = Combinatorics.Grid.gridBox n (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ)) := rfl

/-- Membership in `Descriptive.supBallFinset n N` is equivalent to $\|v\|_\infty \le N$. -/
@[simp, grind =] lemma mem_supBallFinset_iff {n N : ℕ} {v : Fin n → ℤ} :
    v ∈ supBallFinset n N ↔ intVecSupNorm v ≤ N := by
  rw [supBallFinset_def, Combinatorics.Grid.mem_gridBox, intVecSupNorm_le_iff]
  refine forall_congr' fun j ↦ ?_
  omega

/-- As a set, `Descriptive.supBallFinset n N` coincides with `Descriptive.supBall n N`. -/
@[simp, grind =] lemma coe_supBallFinset (n N : ℕ) :
    (supBallFinset n N : Set (Fin n → ℤ)) = supBall n N := by
  ext v
  simp

variable {A : Type*}

/-- In $F(A^{\mathbb{Z}^n})$, every open neighborhood of $x$ contains a cylinder supported on an
$\ell^\infty$ box `Descriptive.supBallFinset n N`. -/
theorem exists_freeCylinder_supBall_subset_of_isOpen [TopologicalSpace A] {n : ℕ}
    {U : Set (addFreePart A (Fin n → ℤ))} (hU : IsOpen U) {x : addFreePart A (Fin n → ℤ)}
    (hx : x ∈ U) :
    ∃ N : ℕ, freeCylinder (supBallFinset n N) x.val ⊆ U := by
  rcases exists_freeCylinder_subset_of_isOpen hU hx with ⟨F, hF⟩
  refine ⟨F.sup intVecSupNorm, (freeCylinder_anti ?_ x.val).trans hF⟩
  intro v hv
  exact mem_supBallFinset_iff.mpr (Finset.le_sup (f := intVecSupNorm) hv)

/-- When $A$ is discrete, a subset of $F(A^{\mathbb{Z}^n})$ is open if and only if every point
has a cylinder neighborhood supported on an $\ell^\infty$ box `Descriptive.supBallFinset n N`. -/
theorem isOpen_iff_forall_exists_freeCylinder_supBall [TopologicalSpace A] [DiscreteTopology A]
    {n : ℕ} {U : Set (addFreePart A (Fin n → ℤ))} :
    IsOpen U ↔ ∀ x ∈ U, ∃ N : ℕ, freeCylinder (supBallFinset n N) x.val ⊆ U := by
  refine ⟨fun hU x hx ↦ exists_freeCylinder_supBall_subset_of_isOpen hU hx, fun h ↦ ?_⟩
  rw [isOpen_iff_forall_exists_freeCylinder]
  intro x hx
  rcases h x hx with ⟨N, hN⟩
  exact ⟨supBallFinset n N, hN⟩

end SupBallCylinders

section OrbitStructure

variable {A G : Type*} [AddCommGroup G]

/-- Two points of `Descriptive.addFreePart A G` lie in the same shift orbit if one is a
`Descriptive.freeShift` translate of the other. -/
def SameOrbit (x y : addFreePart A G) : Prop :=
  ∃ g : G, freeShift g x = y

/-- Definitional expansion of `Descriptive.SameOrbit`. -/
lemma sameOrbit_def (x y : addFreePart A G) :
    SameOrbit x y = ∃ g : G, freeShift g x = y := rfl

/-- Characterization of `Descriptive.SameOrbit` via existence of a shift element. -/
lemma sameOrbit_iff {x y : addFreePart A G} :
    SameOrbit x y ↔ ∃ g : G, freeShift g x = y := Iff.rfl

/-- Reflexivity of `Descriptive.SameOrbit`. -/
lemma SameOrbit.refl (x : addFreePart A G) : SameOrbit x x :=
  ⟨0, freeShift_zero x⟩

/-- Every point of `Descriptive.addFreePart A G` lies in the same orbit as itself. -/
@[simp] lemma sameOrbit_refl (x : addFreePart A G) : SameOrbit x x :=
  SameOrbit.refl x

/-- Symmetry of `Descriptive.SameOrbit`. -/
lemma SameOrbit.symm {x y : addFreePart A G} (h : SameOrbit x y) : SameOrbit y x := by
  rcases h with ⟨g, rfl⟩
  exact ⟨-g, freeShift_neg_add g x⟩

/-- Transitivity of `Descriptive.SameOrbit`. -/
lemma SameOrbit.trans {x y z : addFreePart A G} (hxy : SameOrbit x y) (hyz : SameOrbit y z) :
    SameOrbit x z := by
  rcases hxy with ⟨g₁, rfl⟩
  rcases hyz with ⟨g₂, rfl⟩
  exact ⟨g₂ + g₁, freeShift_add g₂ g₁ x⟩

/-- `Descriptive.SameOrbit` is an equivalence relation on `Descriptive.addFreePart A G`. -/
theorem equivalence_sameOrbit : Equivalence (SameOrbit (A := A) (G := G)) :=
  ⟨SameOrbit.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Shifting the left argument preserves `Descriptive.SameOrbit`. -/
@[simp, grind =] lemma sameOrbit_freeShift_left (g : G) (x y : addFreePart A G) :
    SameOrbit (freeShift g x) y ↔ SameOrbit x y :=
  ⟨fun h ↦ (SameOrbit.trans ⟨g, rfl⟩ h), fun h ↦ (SameOrbit.trans ⟨-g, freeShift_neg_add g x⟩ h)⟩

/-- Shifting the right argument preserves `Descriptive.SameOrbit`. -/
@[simp, grind =] lemma sameOrbit_freeShift_right (g : G) (x y : addFreePart A G) :
    SameOrbit x (freeShift g y) ↔ SameOrbit x y :=
  ⟨fun h ↦ h.trans ⟨-g, freeShift_neg_add g y⟩, fun h ↦ h.trans ⟨g, rfl⟩⟩

/-- For any two points in the same orbit of `Descriptive.addFreePart A G`, there is a unique
group element translating one to the other. -/
theorem existsUnique_freeShift_eq_of_sameOrbit {x y : addFreePart A G} (h : SameOrbit x y) :
    ∃! g : G, freeShift g x = y := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g, rfl, fun g' hg' ↦ freeShift_eq_iff_eq.mp hg'⟩

end OrbitStructure

section OrbitDist

variable {A : Type*} {n : ℕ}

/-- The $\ell^\infty$ orbit distance on $F(A^{\mathbb{Z}^n})$, taking values in $\mathbb{N}_\infty$:
equal to $\|g\|_\infty$ when $y = g \cdot x$ and $\top$ when $x, y$ lie in distinct orbits. -/
noncomputable def orbitDist (x y : addFreePart A (Fin n → ℤ)) : ℕ∞ :=
  ⨅ (g : Fin n → ℤ) (_ : freeShift g x = y), (intVecSupNorm g : ℕ∞)

/-- Definitional expansion of `Descriptive.orbitDist`. -/
lemma orbitDist_def (x y : addFreePart A (Fin n → ℤ)) :
    orbitDist x y = ⨅ (g : Fin n → ℤ) (_ : freeShift g x = y), (intVecSupNorm g : ℕ∞) := rfl

/-- The orbit distance from $x$ to its shift $g \cdot x$ equals $\|g\|_\infty$. -/
@[simp, grind =] theorem orbitDist_freeShift_eq (x : addFreePart A (Fin n → ℤ))
    (g : Fin n → ℤ) :
    orbitDist x (freeShift g x) = (intVecSupNorm g : ℕ∞) := by
  rw [orbitDist_def]
  refine le_antisymm ?_ (le_iInf₂ fun g' hg' ↦ ?_)
  · exact iInf₂_le
      (f := fun g' (_ : freeShift g' x = freeShift g x) ↦ (intVecSupNorm g' : ℕ∞)) g rfl
  · have hgg : g' = g := freeShift_eq_iff_eq.mp hg'
    rw [hgg]

/-- The orbit distance between $x$ and $y$ is $\top$ if and only if they lie in distinct orbits. -/
theorem orbitDist_eq_top_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitDist x y = ⊤ ↔ ¬ SameOrbit x y := by
  refine ⟨fun h horb ↦ ?_, fun h ↦ ?_⟩
  · rcases horb with ⟨g, rfl⟩
    rw [orbitDist_freeShift_eq] at h
    exact ENat.natCast_ne_top _ h
  · rw [orbitDist_def, iInf₂_eq_top]
    intro g hg
    exact (h ⟨g, hg⟩).elim

/-- The orbit distance between $x$ and $y$ is finite if and only if they lie in the same orbit. -/
theorem orbitDist_ne_top_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitDist x y ≠ ⊤ ↔ SameOrbit x y := by
  rw [ne_eq, orbitDist_eq_top_iff, not_not]

/-- Every point has orbit distance $0$ to itself. -/
@[simp, grind =] theorem orbitDist_self (x : addFreePart A (Fin n → ℤ)) :
    orbitDist x x = 0 := by
  have h := orbitDist_freeShift_eq x 0
  simpa using h

/-- Symmetry of `Descriptive.orbitDist`. -/
theorem orbitDist_symm (x y : addFreePart A (Fin n → ℤ)) :
    orbitDist x y = orbitDist y x := by
  by_cases h : SameOrbit x y
  · rcases h with ⟨g, rfl⟩
    let z : addFreePart A (Fin n → ℤ) := freeShift g x
    have hback : x = freeShift (-g) z := (freeShift_neg_add g x).symm
    have hrhs : orbitDist z x = (intVecSupNorm (-g) : ℕ∞) := by
      rw [hback]
      exact orbitDist_freeShift_eq z (-g)
    change orbitDist x z = orbitDist z x
    rw [orbitDist_freeShift_eq, hrhs, intVecSupNorm_neg]
  · have h' : ¬ SameOrbit y x := fun hyx ↦ h hyx.symm
    rw [orbitDist_eq_top_iff.mpr h, orbitDist_eq_top_iff.mpr h']

/-- Triangle inequality for `Descriptive.orbitDist`. -/
theorem orbitDist_triangle (x y z : addFreePart A (Fin n → ℤ)) :
    orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  by_cases hxy : SameOrbit x y
  · by_cases hyz : SameOrbit y z
    · rcases hxy with ⟨g₁, rfl⟩
      rcases hyz with ⟨g₂, rfl⟩
      have h1 : orbitDist x (freeShift g₁ x) = (intVecSupNorm g₁ : ℕ∞) :=
        orbitDist_freeShift_eq x g₁
      have h2 : orbitDist (freeShift g₁ x) (freeShift g₂ (freeShift g₁ x)) =
          (intVecSupNorm g₂ : ℕ∞) :=
        orbitDist_freeShift_eq (freeShift g₁ x) g₂
      have h3 : orbitDist x (freeShift g₂ (freeShift g₁ x)) =
          (intVecSupNorm (g₂ + g₁) : ℕ∞) := by
        rw [← freeShift_add, orbitDist_freeShift_eq]
      rw [h1, h2, h3, ← Nat.cast_add, Nat.cast_le, add_comm]
      exact intVecSupNorm_add_le g₁ g₂
    · rw [orbitDist_eq_top_iff.mpr hyz, add_top]
      exact le_top
  · rw [orbitDist_eq_top_iff.mpr hxy, top_add]
    exact le_top

/-- The orbit distance vanishes if and only if the two points coincide. -/
theorem orbitDist_eq_zero_iff {x y : addFreePart A (Fin n → ℤ)} :
    orbitDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ orbitDist_self x⟩
  have hne : orbitDist x y ≠ ⊤ := by simp [h]
  rcases orbitDist_ne_top_iff.mp hne with ⟨g, rfl⟩
  rw [orbitDist_freeShift_eq, Nat.cast_eq_zero] at h
  have hg0 : g = 0 := by
    ext i
    have hi : (g i).natAbs ≤ 0 := h ▸ natAbs_le_intVecSupNorm g i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hi)
  rw [hg0, freeShift_zero]

/-- On a single orbit, `Descriptive.orbitDist` agrees with `Descriptive.intVecSupDist` on group
elements. -/
theorem orbitDist_freeShift_freeShift (x : addFreePart A (Fin n → ℤ)) (g₁ g₂ : Fin n → ℤ) :
    orbitDist (freeShift g₁ x) (freeShift g₂ x) = (intVecSupDist g₁ g₂ : ℕ∞) := by
  have h : freeShift g₂ x = freeShift (g₂ - g₁) (freeShift g₁ x) := by
    rw [← freeShift_add, sub_add_cancel]
  rw [h, orbitDist_freeShift_eq, intVecSupDist_comm, intVecSupDist_def]

/-- Strict upper bound extraction for `Descriptive.orbitDist`: whenever $\mathrm{orbitDist}(x, y)
< r$, there is a shift element $g \in \mathbb{Z}^n$ with $g \cdot x = y$ and $\|g\|_\infty < r$. -/
theorem exists_freeShift_eq_and_intVecSupNorm_lt_of_orbitDist_lt
    {x y : addFreePart A (Fin n → ℤ)} {r : ℕ∞} (hr : orbitDist x y < r) :
    ∃ g : Fin n → ℤ, freeShift g x = y ∧ (intVecSupNorm g : ℕ∞) < r := by
  have hne : orbitDist x y ≠ ⊤ := ne_top_of_lt hr
  rcases orbitDist_ne_top_iff.mp hne with ⟨g, rfl⟩
  rw [orbitDist_freeShift_eq] at hr
  exact ⟨g, rfl, hr⟩

/-- Characterization of finite non-strict upper bounds on `Descriptive.orbitDist`. -/
theorem orbitDist_le_iff {x y : addFreePart A (Fin n → ℤ)} {k : ℕ} :
    orbitDist x y ≤ (k : ℕ∞) ↔ ∃ g : Fin n → ℤ, freeShift g x = y ∧ intVecSupNorm g ≤ k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hne : orbitDist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) h
    rcases orbitDist_ne_top_iff.mp hne with ⟨g, rfl⟩
    rw [orbitDist_freeShift_eq, Nat.cast_le] at h
    exact ⟨g, rfl, h⟩
  · rintro ⟨g, rfl, hg⟩
    rw [orbitDist_freeShift_eq, Nat.cast_le]
    exact hg

/-- Characterization of finite strict upper bounds on `Descriptive.orbitDist`. -/
theorem orbitDist_lt_iff {x y : addFreePart A (Fin n → ℤ)} {k : ℕ} :
    orbitDist x y < (k : ℕ∞) ↔ ∃ g : Fin n → ℤ, freeShift g x = y ∧ intVecSupNorm g < k := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases exists_freeShift_eq_and_intVecSupNorm_lt_of_orbitDist_lt h with ⟨g, rfl, hg⟩
    exact ⟨g, rfl, Nat.cast_lt.mp hg⟩
  · rintro ⟨g, rfl, hg⟩
    rw [orbitDist_freeShift_eq, Nat.cast_lt]
    exact hg

end OrbitDist

section SchreierGraph

variable {A G : Type*} [AddCommGroup G]

/-- The Schreier graph on `Descriptive.addFreePart A G` generated by a subset $S \subseteq G$:
distinct $x, y \in F(A^G)$ are adjacent iff $y = s \cdot x$ or $y = (-s) \cdot x$ for some
$s \in S$. -/
def schreierGraph (S : Set G) : SimpleGraph (addFreePart A G) where
  Adj x y := x ≠ y ∧ ∃ s ∈ S, freeShift s x = y ∨ freeShift (-s) x = y
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hxy, s, hs, h1 | h2⟩
    · exact ⟨hxy.symm, s, hs, Or.inr (by rw [← h1, freeShift_neg_add])⟩
    · exact ⟨hxy.symm, s, hs, Or.inl (by rw [← h2, freeShift_add_neg])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `Descriptive.schreierGraph`. -/
lemma schreierGraph_def (S : Set G) :
    schreierGraph (A := A) S =
      { Adj := fun x y ↦ x ≠ y ∧ ∃ s ∈ S, freeShift s x = y ∨ freeShift (-s) x = y
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨hxy, s, hs, h1 | h2⟩
          · exact ⟨hxy.symm, s, hs, Or.inr (by rw [← h1, freeShift_neg_add])⟩
          · exact ⟨hxy.symm, s, hs, Or.inl (by rw [← h2, freeShift_add_neg])⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `Descriptive.schreierGraph`. -/
@[simp, grind =] lemma schreierGraph_adj_iff {S : Set G} {x y : addFreePart A G} :
    (schreierGraph (A := A) S).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ S, freeShift s x = y ∨ freeShift (-s) x = y := Iff.rfl

/-- Adjacent vertices in any `Descriptive.schreierGraph` lie in the same orbit. -/
lemma sameOrbit_of_schreierGraph_adj {S : Set G} {x y : addFreePart A G}
    (h : (schreierGraph (A := A) S).Adj x y) : SameOrbit x y := by
  rcases h.2 with ⟨s, _, h1 | h2⟩
  · exact ⟨s, h1⟩
  · exact ⟨-s, h2⟩

/-- For a finite generating set $S \subseteq G$ and Hausdorff alphabet $A$, the edge relation of
`Descriptive.schreierGraph S` is closed in $F(A^G) \times F(A^G)$. -/
theorem isClosed_schreierGraph_adj [TopologicalSpace A] [T2Space A] {S : Set G} (hS : S.Finite) :
    IsClosed {p : addFreePart A G × addFreePart A G | (schreierGraph (A := A) S).Adj p.1 p.2} := by
  have h_eq : {p : addFreePart A G × addFreePart A G | (schreierGraph (A := A) S).Adj p.1 p.2} =
      ⋃ s ∈ S \ ({0} : Set G),
        ({p : addFreePart A G × addFreePart A G | freeShift s p.1 = p.2} ∪
          {p : addFreePart A G × addFreePart A G | freeShift (-s) p.1 = p.2}) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, schreierGraph_adj_iff, mem_iUnion, mem_sdiff, mem_singleton_iff,
      mem_union, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨hxy, s, hs, h1 | h2⟩
      · refine ⟨s, ⟨hs, fun hs0 ↦ hxy ?_⟩, Or.inl h1⟩
        simpa [hs0] using h1
      · refine ⟨s, ⟨hs, fun hs0 ↦ hxy ?_⟩, Or.inr h2⟩
        simpa [hs0] using h2
    · rintro ⟨s, ⟨hs, hs0⟩, h1 | h2⟩
      · refine ⟨fun hxy ↦ hs0 (eq_zero_of_freeShift_eq (hxy ▸ h1)), s, hs, Or.inl h1⟩
      · refine ⟨fun hxy ↦ hs0 (neg_eq_zero.mp (eq_zero_of_freeShift_eq (hxy ▸ h2))),
          s, hs, Or.inr h2⟩
  rw [h_eq]
  refine (hS.sdiff).isClosed_biUnion fun s _ ↦ IsClosed.union ?_ ?_
  · exact isClosed_eq ((continuous_freeShift s).comp continuous_fst) continuous_snd
  · exact isClosed_eq ((continuous_freeShift (-s)).comp continuous_fst) continuous_snd

private lemma schreierGraph_neighbors_eq (S : Set G) (U : Set (addFreePart A G)) :
    {x : addFreePart A G | ∃ y ∈ U, (schreierGraph (A := A) S).Adj x y} =
      ⋃ s ∈ S \ ({0} : Set G), (freeShift s ⁻¹' U ∪ freeShift (-s) ⁻¹' U) := by
  ext x
  simp only [mem_ofPred_eq, schreierGraph_adj_iff, mem_iUnion, mem_sdiff, mem_singleton_iff,
    mem_union, mem_preimage, exists_prop]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hyU, hxy, s, hs, rfl | rfl⟩
    · refine ⟨s, ⟨hs, fun hs0 ↦ hxy ?_⟩, Or.inl hyU⟩
      simp [hs0]
    · refine ⟨s, ⟨hs, fun hs0 ↦ hxy ?_⟩, Or.inr hyU⟩
      simp [hs0]
  · rintro ⟨s, ⟨hs, hs0⟩, h1 | h2⟩
    · exact ⟨freeShift s x, h1, fun hxy ↦ hs0 (eq_zero_of_freeShift_eq hxy.symm), s, hs,
        Or.inl rfl⟩
    · exact ⟨freeShift (-s) x, h2,
        fun hxy ↦ hs0 (neg_eq_zero.mp (eq_zero_of_freeShift_eq hxy.symm)), s, hs, Or.inr rfl⟩

/-- The set of Schreier-graph neighbors of an open set $U \subseteq F(A^G)$ is open. -/
theorem isOpen_schreierGraph_neighbors [TopologicalSpace A] (S : Set G)
    {U : Set (addFreePart A G)} (hU : IsOpen U) :
    IsOpen {x : addFreePart A G | ∃ y ∈ U, (schreierGraph (A := A) S).Adj x y} := by
  rw [schreierGraph_neighbors_eq]
  exact isOpen_biUnion fun s _ ↦
    (hU.preimage (continuous_freeShift s)).union (hU.preimage (continuous_freeShift (-s)))

/-- For a finite generating set $S \subseteq G$, the set of Schreier-graph neighbors of a closed
set $U \subseteq F(A^G)$ is closed. -/
theorem isClosed_schreierGraph_neighbors [TopologicalSpace A] {S : Set G} (hS : S.Finite)
    {U : Set (addFreePart A G)} (hU : IsClosed U) :
    IsClosed {x : addFreePart A G | ∃ y ∈ U, (schreierGraph (A := A) S).Adj x y} := by
  rw [schreierGraph_neighbors_eq]
  exact (hS.sdiff).isClosed_biUnion fun s _ ↦
    (hU.preimage (continuous_freeShift s)).union (hU.preimage (continuous_freeShift (-s)))

/-- For a finite generating set $S \subseteq G$, the set of Schreier-graph neighbors of a clopen
set $U \subseteq F(A^G)$ is clopen. -/
theorem isClopen_schreierGraph_neighbors [TopologicalSpace A] {S : Set G} (hS : S.Finite)
    {U : Set (addFreePart A G)} (hU : IsClopen U) :
    IsClopen {x : addFreePart A G | ∃ y ∈ U, (schreierGraph (A := A) S).Adj x y} :=
  ⟨isClosed_schreierGraph_neighbors hS hU.isClosed, isOpen_schreierGraph_neighbors S hU.isOpen⟩

end SchreierGraph

section StdSchreierGraph

/-- The standard Schreier graph on $F(A^{\mathbb{Z}^n})$ generated by the standard basis vectors
$\mathbf{e}_0, \ldots, \mathbf{e}_{n-1}$. -/
def stdSchreierGraph (A : Type*) (n : ℕ) : SimpleGraph (addFreePart A (Fin n → ℤ)) :=
  schreierGraph (Set.range (Combinatorics.Grid.stdBasisVec n))

/-- Definitional expansion of `Descriptive.stdSchreierGraph`. -/
lemma stdSchreierGraph_def (A : Type*) (n : ℕ) :
    stdSchreierGraph A n = schreierGraph (Set.range (Combinatorics.Grid.stdBasisVec n)) := rfl

variable {A : Type*}

/-- Adjacency characterization for `Descriptive.stdSchreierGraph`: because standard basis vectors
are nonzero and the action on $F(A^{\mathbb{Z}^n})$ is free, distinctness is automatic. -/
@[simp, grind =] lemma stdSchreierGraph_adj_iff {n : ℕ} {x y : addFreePart A (Fin n → ℤ)} :
    (stdSchreierGraph A n).Adj x y ↔
      ∃ k : Fin n,
        freeShift (Combinatorics.Grid.stdBasisVec n k) x = y ∨
          freeShift (-Combinatorics.Grid.stdBasisVec n k) x = y := by
  rw [stdSchreierGraph_def, schreierGraph_adj_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, ⟨k, rfl⟩, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    refine ⟨?_, Combinatorics.Grid.stdBasisVec n k, ⟨k, rfl⟩, h⟩
    rintro rfl
    rcases h with h1 | h2
    · exact Combinatorics.Grid.stdBasisVec_ne_zero k (eq_zero_of_freeShift_eq h1)
    · exact Combinatorics.Grid.stdBasisVec_ne_zero k (neg_eq_zero.mp (eq_zero_of_freeShift_eq h2))

/-- Adjacent vertices in `Descriptive.stdSchreierGraph A n` have $\ell^\infty$ orbit distance
$1$. -/
theorem orbitDist_eq_one_of_stdSchreierGraph_adj {n : ℕ} {x y : addFreePart A (Fin n → ℤ)}
    (h : (stdSchreierGraph A n).Adj x y) : orbitDist x y = 1 := by
  have hnorm : ∀ k : Fin n, intVecSupNorm (Combinatorics.Grid.stdBasisVec n k) = 1 := fun k ↦ by
    refine le_antisymm ?_ ?_
    · rw [intVecSupNorm_le_iff]
      intro j
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Combinatorics.Grid.stdBasisVec_ne hjk]
    · have hk := natAbs_le_intVecSupNorm (Combinatorics.Grid.stdBasisVec n k) k
      simpa using hk
  rcases stdSchreierGraph_adj_iff.mp h with ⟨k, rfl | rfl⟩
  · rw [orbitDist_freeShift_eq, hnorm k, Nat.cast_one]
  · rw [orbitDist_freeShift_eq, intVecSupNorm_neg, hnorm k, Nat.cast_one]

/-- For any Hausdorff alphabet $A$, the edge relation of `Descriptive.stdSchreierGraph A n` is
closed in $F(A^{\mathbb{Z}^n}) \times F(A^{\mathbb{Z}^n})$. -/
theorem isClosed_stdSchreierGraph_adj [TopologicalSpace A] [T2Space A] (n : ℕ) :
    IsClosed {p : addFreePart A (Fin n → ℤ) × addFreePart A (Fin n → ℤ) |
      (stdSchreierGraph A n).Adj p.1 p.2} :=
  isClosed_schreierGraph_adj (Set.finite_range (Combinatorics.Grid.stdBasisVec n))

end StdSchreierGraph

section Witnesses

private lemma mem_addFreePart_indicator_zero (n : ℕ) :
    (fun h : Fin n → ℤ ↦ decide (h = 0)) ∈ addFreePart Bool (Fin n → ℤ) := by
  intro g hg heq
  have hval := congr_fun heq (-g)
  simp only [shift_apply, add_neg_cancel, decide_true] at hval
  have hng : -g ≠ 0 := neg_ne_zero.mpr hg
  simp [hng] at hval

private lemma mem_addFreePart_two_point {n : ℕ} (k : Fin n) {a b : Fin n → ℤ}
    (hab : a k ≠ b k) :
    (fun h : Fin n → ℤ ↦ decide (h = a ∨ h = b)) ∈ addFreePart Bool (Fin n → ℤ) := by
  intro g hg heq
  have ha := congr_fun heq a
  simp only [shift_apply, true_or, decide_true, decide_eq_true_eq] at ha
  rcases ha with hga | hgb
  · exact hg (add_right_cancel (hga.trans (zero_add a).symm))
  · have hb := congr_fun heq b
    simp only [shift_apply, or_true, decide_true, decide_eq_true_eq] at hb
    have hgk : g k = b k - a k := by
      have hk := congr_fun hgb k
      simp only [Pi.add_apply] at hk
      omega
    rcases hb with hgba | hgbb
    · have hk := congr_fun hgba k
      simp only [Pi.add_apply] at hk
      omega
    · have hk := congr_fun hgbb k
      simp only [Pi.add_apply] at hk
      omega

/-- Non-vacuity witness: for every $n \in \mathbb{N}$, the free part
$F(2^{\mathbb{Z}^n})$ is nontrivial. -/
theorem nontrivial_addFreePart_bool_intVec (n : ℕ) :
    Nontrivial (addFreePart Bool (Fin n → ℤ)) := by
  cases n with
  | zero =>
    refine ⟨⟨⟨fun _ ↦ false, fun g hg ↦ (hg (Subsingleton.elim g 0)).elim⟩,
      ⟨fun _ ↦ true, fun g hg ↦ (hg (Subsingleton.elim g 0)).elim⟩, ?_⟩⟩
    intro heq
    have h0 := congr_fun (congr_arg Subtype.val heq) 0
    simp at h0
  | succ m =>
    let x₀ : addFreePart Bool (Fin (m + 1) → ℤ) :=
      ⟨fun h ↦ decide (h = 0), mem_addFreePart_indicator_zero (m + 1)⟩
    let e₀ : Fin (m + 1) → ℤ := Combinatorics.Grid.stdBasisVec (m + 1) 0
    refine ⟨⟨x₀, freeShift e₀ x₀, fun heq ↦ ?_⟩⟩
    exact Combinatorics.Grid.stdBasisVec_ne_zero (0 : Fin (m + 1))
      (eq_zero_of_freeShift_eq heq.symm)

/-- Non-vacuity witness for the standard Schreier graph: for $n \ge 1$, there exist adjacent
vertices in `Descriptive.stdSchreierGraph Bool n` (which lie in the same orbit at orbit distance
$1$). -/
theorem exists_stdSchreierGraph_adj_bool_intVec {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : addFreePart Bool (Fin n → ℤ), (stdSchreierGraph Bool n).Adj x y := by
  let k₀ : Fin n := ⟨0, hn⟩
  let x₀ : addFreePart Bool (Fin n → ℤ) :=
    ⟨fun h ↦ decide (h = 0), mem_addFreePart_indicator_zero n⟩
  exact ⟨x₀, freeShift (Combinatorics.Grid.stdBasisVec n k₀) x₀,
    stdSchreierGraph_adj_iff.mpr ⟨k₀, Or.inl rfl⟩⟩

/-- Multi-orbit witness: for $n \ge 1$, there exist two points in $F(2^{\mathbb{Z}^n})$ lying in
distinct shift orbits. -/
theorem exists_not_sameOrbit_bool_intVec {n : ℕ} (hn : 1 ≤ n) :
    ∃ x y : addFreePart Bool (Fin n → ℤ), ¬ SameOrbit x y := by
  let k₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℤ := Combinatorics.Grid.stdBasisVec n k₀
  let x : addFreePart Bool (Fin n → ℤ) :=
    ⟨fun h ↦ decide (h = 0), mem_addFreePart_indicator_zero n⟩
  have hy_mem : (fun h : Fin n → ℤ ↦ decide (h = 0 ∨ h = e₀)) ∈ addFreePart Bool (Fin n → ℤ) :=
    mem_addFreePart_two_point k₀ (by simp [e₀, Combinatorics.Grid.stdBasisVec_self])
  let y : addFreePart Bool (Fin n → ℤ) := ⟨fun h ↦ decide (h = 0 ∨ h = e₀), hy_mem⟩
  refine ⟨x, y, fun ⟨g, hg⟩ ↦ ?_⟩
  have h0 := congr_fun (congr_arg Subtype.val hg) 0
  have he := congr_fun (congr_arg Subtype.val hg) e₀
  simp only [val_freeShift, shift_apply, add_zero, true_or, or_true, decide_true,
    decide_eq_true_eq, x, y] at h0 he
  rw [h0, zero_add] at he
  exact Combinatorics.Grid.stdBasisVec_ne_zero k₀ he

/-- Non-tautology witness: when $G$ is nontrivial, no constant configuration belongs to
`Descriptive.addFreePart A G`. -/
theorem const_notMem_addFreePart {A G : Type*} [AddCommGroup G] [Nontrivial G] (a : A) :
    (fun _ : G ↦ a) ∉ addFreePart A G := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact h g hg rfl

/-- Sharpness witness: for $n \ge 1$, the edge relation of `Descriptive.stdSchreierGraph Bool n`
is closed but not open in $F(2^{\mathbb{Z}^n}) \times F(2^{\mathbb{Z}^n})$, even though `Bool` is
discrete. -/
theorem not_isOpen_stdSchreierGraph_adj_bool_intVec {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsOpen {p : addFreePart Bool (Fin n → ℤ) × addFreePart Bool (Fin n → ℤ) |
      (stdSchreierGraph Bool n).Adj p.1 p.2} := by
  intro hopen
  let k₀ : Fin n := ⟨0, hn⟩
  let e₀ : Fin n → ℤ := Combinatorics.Grid.stdBasisVec n k₀
  let x₀ : addFreePart Bool (Fin n → ℤ) :=
    ⟨fun h ↦ decide (h = 0), mem_addFreePart_indicator_zero n⟩
  let y₀ : addFreePart Bool (Fin n → ℤ) := freeShift e₀ x₀
  have hVopen : IsOpen {y : addFreePart Bool (Fin n → ℤ) | (stdSchreierGraph Bool n).Adj x₀ y} :=
    hopen.preimage (continuous_const.prodMk continuous_id)
  have hy₀V : y₀ ∈ {y : addFreePart Bool (Fin n → ℤ) | (stdSchreierGraph Bool n).Adj x₀ y} :=
    stdSchreierGraph_adj_iff.mpr ⟨k₀, Or.inl rfl⟩
  rcases exists_freeCylinder_supBall_subset_of_isOpen hVopen hy₀V with ⟨N, hN⟩
  let w : Fin n → ℤ := ((N : ℤ) + 2) • e₀
  have hwk₀ : w k₀ = (N : ℤ) + 2 := by
    simp [w, e₀, Combinatorics.Grid.stdBasisVec_self]
  have hne₀k₀ : (-e₀) k₀ = -1 := by
    simp [e₀, Combinatorics.Grid.stdBasisVec_self]
  have hz_mem : (fun h : Fin n → ℤ ↦ decide (h = -e₀ ∨ h = w)) ∈ addFreePart Bool (Fin n → ℤ) :=
    mem_addFreePart_two_point k₀ (by omega)
  let z : addFreePart Bool (Fin n → ℤ) := ⟨fun h ↦ decide (h = -e₀ ∨ h = w), hz_mem⟩
  have hz_cyl : z ∈ freeCylinder (supBallFinset n N) y₀.val := by
    intro h hh
    have hhk₀ : (h k₀).natAbs ≤ N :=
      (natAbs_le_intVecSupNorm h k₀).trans (mem_supBallFinset_iff.mp hh)
    have hhw : h ≠ w := by
      intro heq
      have hk := congr_fun heq k₀
      rw [hwk₀] at hk
      omega
    have heq_iff : h = -e₀ ↔ e₀ + h = 0 := by
      refine ⟨fun h1 ↦ by simp [h1], fun h2 ↦ eq_neg_of_add_eq_zero_right h2⟩
    simp [z, y₀, x₀, hhw, heq_iff]
  have hz_adj : (stdSchreierGraph Bool n).Adj x₀ z := hN hz_cyl
  rcases stdSchreierGraph_adj_iff.mp hz_adj with ⟨k, hs | hs⟩
  · have h1 := congr_fun (congr_arg Subtype.val hs) (-e₀)
    have h2 := congr_fun (congr_arg Subtype.val hs) w
    simp only [val_freeShift, shift_apply, true_or, or_true, decide_true,
      decide_eq_true_eq, x₀, z] at h1 h2
    have hse : Combinatorics.Grid.stdBasisVec n k = e₀ := by
      simpa [sub_eq_add_neg] using sub_eq_zero.mp h1
    rw [hse] at h2
    have hk := congr_fun h2 k₀
    simp only [Pi.add_apply, Pi.zero_apply, e₀, Combinatorics.Grid.stdBasisVec_self] at hk
    omega
  · have h1 := congr_fun (congr_arg Subtype.val hs) (-e₀)
    have h2 := congr_fun (congr_arg Subtype.val hs) w
    simp only [val_freeShift, shift_apply, true_or, or_true, decide_true,
      decide_eq_true_eq, x₀, z] at h1 h2
    have hse : -Combinatorics.Grid.stdBasisVec n k = e₀ := by
      simpa [sub_eq_add_neg] using sub_eq_zero.mp h1
    rw [hse] at h2
    have hk := congr_fun h2 k₀
    simp only [Pi.add_apply, Pi.zero_apply, e₀, Combinatorics.Grid.stdBasisVec_self] at hk
    omega

end Witnesses

end Descriptive
