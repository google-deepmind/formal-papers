module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.SetTheory.Descriptive.BorelQuasiIsometry
public import Mathlib.Algebra.Order.Group.Action.End

/-!
# Graph Polynomial Volume Growth, Regularity, and Quasi-Isometry Stability

Under standard Lean axioms, graph-metric foundations underlying Trofimov's vertex-transitive
polynomial growth
theorem:

1. **Graph volume growth & virtually nilpotent quotients**: `SimpleGraph.HasPolynomialVolumeGrowth`,
   `SimpleGraph.HasWeaklyPolynomialVolumeGrowth`, and `SimpleGraph.HasVirtuallyNilpotentQuotient`
   stated directly on Mathlib's canonical `SimpleGraph.mulCayley`.
2. **Bounded-degree & vertex-transitive regularity**: uniform exponential ball bounds, isomorphism
   invariance of closed balls, `SimpleGraph.IsVertexTransitive.isRegularOfDegree`,
   `SimpleGraph.IsVertexTransitive.exists_hasBoundedDegree`, and basepoint reduction of volume
   growth on locally finite vertex-transitive graphs.
3. **Quasi-isometry volume stability**: invariance of `SimpleGraph.HasPolynomialVolumeGrowth`,
   transfer of uniform two-sided degree-$D$ ball asymptotics, and exponent uniqueness under
   `SimpleGraph.IsQuasiIsometry`.

## Main declarations

* `SimpleGraph.HasPolynomialVolumeGrowth`, `SimpleGraph.HasWeaklyPolynomialVolumeGrowth`,
  `SimpleGraph.HasVirtuallyNilpotentQuotient`, `SimpleGraph.hasPolynomialVolumeGrowth_iff`,
  `SimpleGraph.hasPolynomialVolumeGrowth_iff_exists_real`,
  `SimpleGraph.hasWeaklyPolynomialVolumeGrowth_iff`,
  `SimpleGraph.HasPolynomialVolumeGrowth.hasWeaklyPolynomialVolumeGrowth`,
  `SimpleGraph.hasVirtuallyNilpotentQuotient_iff`.
* `SimpleGraph.self_mem_vertexMetricBall`, `SimpleGraph.vertexMetricBall_nonempty`,
  `SimpleGraph.HasBoundedDegree.finite_vertexMetricBall`,
  `SimpleGraph.HasBoundedDegree.ncard_vertexMetricBall_le_pow`,
  `SimpleGraph.HasBoundedDegree.one_le_ncard_vertexMetricBall`,
  `SimpleGraph.Iso.image_vertexMetricBall`, `SimpleGraph.Iso.ncard_vertexMetricBall_eq`,
* `SimpleGraph.isVertexTransitive_iff_isPretransitive_top`,
  `SimpleGraph.IsVertexTransitive.isRegularOfDegree`,
  `SimpleGraph.IsVertexTransitive.exists_hasBoundedDegree`,
  `SimpleGraph.IsVertexTransitive.ncard_vertexMetricBall_eq`,
  `SimpleGraph.IsVertexTransitive.hasPolynomialVolumeGrowth_iff_at_vertex`,
  `SimpleGraph.IsVertexTransitive.hasWeaklyPolynomialVolumeGrowth_iff_at_vertex`.
* `SimpleGraph.Iso.isQuasiIsometry`, `SimpleGraph.ncard_vertexMetricBall_le_of_edist_bounds`,
  `SimpleGraph.IsQuasiIsometry.infinite_codomain_of_hasBoundedDegree`,
  `SimpleGraph.IsQuasiIsometry.hasPolynomialVolumeGrowth_of_hasBoundedDegree`,
  `SimpleGraph.IsQuasiIsometry.hasPolynomialVolumeGrowth_codomain_of_hasBoundedDegree`,
  `SimpleGraph.IsQuasiIsometry.hasPolynomialVolumeGrowth_iff`,
  `SimpleGraph.IsQuasiIsometry.exists_vertexMetricBall_polynomial_bounds`,
  `SimpleGraph.eq_of_vertexMetricBall_polynomial_bounds`.
-/

@[expose] public section

open Descriptive Set

/-! ### Graph Volume Growth Regimes and Virtually Nilpotent Quotients -/

namespace SimpleGraph

section PolynomialVolumeGrowthDefs
variable {V : Type*}

/-- A simple graph `G` on `V` has **polynomial volume growth** if there exist `C > 0` and `d : ℕ`
such that for every `x : V` and `n ≥ 1`, `G.vertexMetricBall n x` is finite and satisfies
`|B_G(n, x)| ≤ C * n ^ d`. -/
def HasPolynomialVolumeGrowth (G : SimpleGraph V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (x : V) (n : ℕ), 1 ≤ n →
    (G.vertexMetricBall n x).Finite ∧
      ((G.vertexMetricBall n x).ncard : ℝ) ≤ C * (n : ℝ) ^ d

/-- Unfolding identity for `SimpleGraph.HasPolynomialVolumeGrowth`. -/
theorem hasPolynomialVolumeGrowth_def (G : SimpleGraph V) :
    G.HasPolynomialVolumeGrowth =
      (∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (x : V) (n : ℕ), 1 ≤ n →
        (G.vertexMetricBall n x).Finite ∧
          ((G.vertexMetricBall n x).ncard : ℝ) ≤ C * (n : ℝ) ^ d) := rfl

/-- Characterization of `SimpleGraph.HasPolynomialVolumeGrowth` by a uniform polynomial upper bound
on finite closed metric balls. -/
@[simp, grind =] theorem hasPolynomialVolumeGrowth_iff {G : SimpleGraph V} :
    G.HasPolynomialVolumeGrowth ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ (x : V) (n : ℕ), 1 ≤ n →
        (G.vertexMetricBall n x).Finite ∧
          ((G.vertexMetricBall n x).ncard : ℝ) ≤ C * (n : ℝ) ^ d := Iff.rfl

/-- A simple graph `G` on `V` has **weakly polynomial volume growth** if there exist `C > 0`,
`d : ℕ`, and a strictly increasing sequence `u : ℕ → ℕ` with `1 ≤ u 0` such that for every
`x : V` and `k : ℕ`, `G.vertexMetricBall (u k) x` is finite with `|B_G(u k, x)| ≤ C * (u k) ^ d`. -/
def HasWeaklyPolynomialVolumeGrowth (G : SimpleGraph V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ u : ℕ → ℕ,
    StrictMono u ∧ 1 ≤ u 0 ∧
      ∀ (x : V) (k : ℕ),
        (G.vertexMetricBall (u k) x).Finite ∧
          ((G.vertexMetricBall (u k) x).ncard : ℝ) ≤ C * (u k : ℝ) ^ d

/-- Unfolding identity for `SimpleGraph.HasWeaklyPolynomialVolumeGrowth`. -/
theorem hasWeaklyPolynomialVolumeGrowth_def (G : SimpleGraph V) :
    G.HasWeaklyPolynomialVolumeGrowth =
      (∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ u : ℕ → ℕ,
        StrictMono u ∧ 1 ≤ u 0 ∧
          ∀ (x : V) (k : ℕ),
            (G.vertexMetricBall (u k) x).Finite ∧
              ((G.vertexMetricBall (u k) x).ncard : ℝ) ≤ C * (u k : ℝ) ^ d) := rfl

/-- Characterization of `SimpleGraph.HasWeaklyPolynomialVolumeGrowth` by a uniform polynomial upper
bound on finite closed metric balls along a strictly increasing sequence of positive radii. -/
@[simp, grind =] theorem hasWeaklyPolynomialVolumeGrowth_iff {G : SimpleGraph V} :
    G.HasWeaklyPolynomialVolumeGrowth ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ u : ℕ → ℕ,
        StrictMono u ∧ 1 ≤ u 0 ∧
          ∀ (x : V) (k : ℕ),
            (G.vertexMetricBall (u k) x).Finite ∧
              ((G.vertexMetricBall (u k) x).ncard : ℝ) ≤ C * (u k : ℝ) ^ d := Iff.rfl

/-- Equivalence between `SimpleGraph.HasPolynomialVolumeGrowth` and polynomial volume growth with a
non-negative real exponent `α ≥ 0`. -/
theorem hasPolynomialVolumeGrowth_iff_exists_real (G : SimpleGraph V) :
    G.HasPolynomialVolumeGrowth ↔
      ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 ≤ α ∧ ∀ (x : V) (n : ℕ), 1 ≤ n →
        (G.vertexMetricBall n x).Finite ∧
          ((G.vertexMetricBall n x).ncard : ℝ) ≤ C * (n : ℝ) ^ α := by
  refine ⟨fun ⟨C, hC, d, hb⟩ ↦ ⟨C, hC, d, Nat.cast_nonneg d, fun x n hn ↦ ?_⟩,
    fun ⟨C, hC, α, _, hb⟩ ↦ ⟨C, hC, ⌈α⌉₊, fun x n hn ↦ ?_⟩⟩
  · obtain ⟨hfin, hle⟩ := hb x n hn; exact ⟨hfin, by simpa only [Real.rpow_natCast] using hle⟩
  · obtain ⟨hfin, hle⟩ := hb x n hn
    refine ⟨hfin, hle.trans ?_⟩
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (Nat.le_ceil α)) hC.le

/-- Polynomial volume growth implies weakly polynomial volume growth along `u k = k + 1`. -/
theorem HasPolynomialVolumeGrowth.hasWeaklyPolynomialVolumeGrowth {G : SimpleGraph V}
    (hG : G.HasPolynomialVolumeGrowth) : G.HasWeaklyPolynomialVolumeGrowth :=
  let ⟨C, hC, d, hb⟩ := hG
  ⟨C, hC, d, fun k ↦ k + 1, fun _ _ hab ↦ Nat.add_lt_add_right hab 1, le_rfl,
    fun x k ↦ hb x (k + 1) (Nat.le_add_left 1 k)⟩

/-- Given a subgroup `H ≤ (G ≃g G)` of graph automorphisms of `G`, `G` **admits a virtually
nilpotent quotient relative to `H`** if there exist a normal subgroup `K ◅ H` with finite vertex
orbits on `V`, a finite symmetric generating set `S ⊆ H ⧸ K` containing `1` such that `H ⧸ K` is
virtually nilpotent, and a graph quasi-isometry `f : V → H ⧸ K` from `G` to
`SimpleGraph.mulCayley S`. -/
def HasVirtuallyNilpotentQuotient (G : SimpleGraph V) (H : Subgroup (G ≃g G)) : Prop :=
  ∃ (K : Subgroup H) (_ : K.Normal),
    (∀ x : V, (MulAction.orbit K x).Finite) ∧
      Group.IsVirtuallyNilpotent (H ⧸ K) ∧
      ∃ S : Set (H ⧸ K), Group.IsFiniteSymmGenSet S ∧
        ∃ f : V → H ⧸ K, G.IsQuasiIsometry (SimpleGraph.mulCayley S) f

/-- Unfolding identity for `SimpleGraph.HasVirtuallyNilpotentQuotient`. -/
theorem hasVirtuallyNilpotentQuotient_def (G : SimpleGraph V) (H : Subgroup (G ≃g G)) :
    G.HasVirtuallyNilpotentQuotient H =
      (∃ (K : Subgroup H) (_ : K.Normal),
        (∀ x : V, (MulAction.orbit K x).Finite) ∧
          Group.IsVirtuallyNilpotent (H ⧸ K) ∧
          ∃ S : Set (H ⧸ K), Group.IsFiniteSymmGenSet S ∧
            ∃ f : V → H ⧸ K, G.IsQuasiIsometry (SimpleGraph.mulCayley S) f) := rfl

/-- Characterization of `SimpleGraph.HasVirtuallyNilpotentQuotient` by existence of a finite-orbit
normal subgroup `K ◅ H` whose virtually nilpotent quotient `H ⧸ K` is quasi-isometric to `G`. -/
@[simp, grind =] theorem hasVirtuallyNilpotentQuotient_iff {G : SimpleGraph V}
    {H : Subgroup (G ≃g G)} :
    G.HasVirtuallyNilpotentQuotient H ↔
      ∃ (K : Subgroup H) (_ : K.Normal),
        (∀ x : V, (MulAction.orbit K x).Finite) ∧
          Group.IsVirtuallyNilpotent (H ⧸ K) ∧
          ∃ S : Set (H ⧸ K), Group.IsFiniteSymmGenSet S ∧
            ∃ f : V → H ⧸ K, G.IsQuasiIsometry (SimpleGraph.mulCayley S) f := Iff.rfl

end PolynomialVolumeGrowthDefs

/-! ### Bounded-Degree Ball Regularity and Vertex-Transitive Graphs -/

section BoundedDegreeBallRegularity
variable {V W : Type*}

/-- Every vertex belongs to its own closed metric ball of any radius `n`. -/
theorem self_mem_vertexMetricBall (G : SimpleGraph V) (n : ℕ) (x : V) :
    x ∈ G.vertexMetricBall n x := by simp [mem_vertexMetricBall]

/-- Every closed metric ball `G.vertexMetricBall n x` is nonempty. -/
theorem vertexMetricBall_nonempty (G : SimpleGraph V) (n : ℕ) (x : V) :
    (G.vertexMetricBall n x).Nonempty := ⟨x, G.self_mem_vertexMetricBall n x⟩

private lemma vertexMetricBall_eq_verticalSection (G : SimpleGraph V) (n : ℕ) (x : V) :
    G.vertexMetricBall n x = verticalSection {p : V × V | G.edist p.1 p.2 ≤ (n : ℕ)} x := by
  ext y; simp [mem_vertexMetricBall, G.edist_comm]

/-- If `G` has bounded degree `≤ Δ`, then every closed metric ball `G.vertexMetricBall n x` is
finite. -/
theorem HasBoundedDegree.finite_vertexMetricBall {G : SimpleGraph V} {Δ : ℕ}
    (hG : G.HasBoundedDegree Δ) (n : ℕ) (x : V) : (G.vertexMetricBall n x).Finite := by
  rw [G.vertexMetricBall_eq_verticalSection n x]
  exact Set.finite_of_encard_le_coe
    (G.encard_verticalSection_edist_le_pow hG.encard_neighborSet_le n x)

/-- If `G` has bounded degree `≤ Δ`, then `|B_G(n, x)| ≤ (Δ + 1) ^ n` for all `n : ℕ` and
`x : V`. -/
theorem HasBoundedDegree.ncard_vertexMetricBall_le_pow {G : SimpleGraph V} {Δ : ℕ}
    (hG : G.HasBoundedDegree Δ) (n : ℕ) (x : V) :
    (G.vertexMetricBall n x).ncard ≤ (Δ + 1) ^ n := by
  have hfin := hG.finite_vertexMetricBall n x
  rw [← ENat.natCast_le_natCast, hfin.cast_ncard_eq, G.vertexMetricBall_eq_verticalSection n x]
  exact G.encard_verticalSection_edist_le_pow hG.encard_neighborSet_le n x

/-- If `G` has bounded degree `≤ Δ`, then `1 ≤ |B_G(n, x)|` for all `n : ℕ` and `x : V`. -/
theorem HasBoundedDegree.one_le_ncard_vertexMetricBall {G : SimpleGraph V} {Δ : ℕ}
    (hG : G.HasBoundedDegree Δ) (n : ℕ) (x : V) : 1 ≤ (G.vertexMetricBall n x).ncard :=
  (Set.ncard_pos (hG.finite_vertexMetricBall n x)).mpr (G.vertexMetricBall_nonempty n x)

/-- A graph isomorphism `φ : G ≃g G'` maps `G.vertexMetricBall n x` onto
`G'.vertexMetricBall n (φ x)`. -/
theorem Iso.image_vertexMetricBall {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (n : ℕ) (x : V) : φ '' G.vertexMetricBall n x = G'.vertexMetricBall n (φ x) := by
  ext y
  refine ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ by rw [mem_vertexMetricBall] at hz ⊢; rwa [φ.edist_eq],
    fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩⟩
  rw [mem_vertexMetricBall] at hy ⊢; rwa [← φ.edist_eq, φ.apply_symm_apply]

/-- Graph isomorphisms preserve the cardinality of closed metric balls. -/
theorem Iso.ncard_vertexMetricBall_eq {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (n : ℕ) (x : V) : (G'.vertexMetricBall n (φ x)).ncard = (G.vertexMetricBall n x).ncard := by
  rw [← φ.image_vertexMetricBall, Set.ncard_image_of_injective _ φ.injective]

/-- Vertex-transitivity of `G` is equivalent to pretransitivity of `⊤ : Subgroup (G ≃g G)`. -/
theorem isVertexTransitive_iff_isPretransitive_top (G : SimpleGraph V) :
    G.IsVertexTransitive ↔ MulAction.IsPretransitive (⊤ : Subgroup (G ≃g G)) V :=
  ⟨fun h ↦ ⟨fun u v ↦ let ⟨φ, hφ⟩ := isVertexTransitive_iff.mp h u v; ⟨⟨φ, trivial⟩, hφ⟩⟩,
    fun h ↦ @IsVertexTransitive.of_subgroup _ G ⊤ h⟩

/-- Every locally finite vertex-transitive simple graph containing `x₀ : V` is regular of degree
`G.degree x₀`. -/
theorem IsVertexTransitive.isRegularOfDegree {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (x₀ : V) : G.IsRegularOfDegree (G.degree x₀) :=
  fun x ↦ let ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt x₀ x; hφ ▸ φ.degree_eq x₀

/-- Every locally finite vertex-transitive simple graph has uniformly bounded vertex degree. -/
theorem IsVertexTransitive.exists_hasBoundedDegree {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) : ∃ Δ : ℕ, G.HasBoundedDegree Δ := by
  by_cases hne : Nonempty V
  · obtain ⟨x₀⟩ := hne
    refine ⟨G.degree x₀, hasBoundedDegree_iff_finite_ncard_le.mpr fun x ↦ ⟨Set.toFinite _, ?_⟩⟩
    rw [← G.coe_neighborFinset x, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree,
      (hvt.isRegularOfDegree x₀) x]
  · exact ⟨0, fun x ↦ False.elim (hne ⟨x⟩)⟩

/-- On a vertex-transitive simple graph, closed metric balls of radius `n` have equal cardinality at
all vertices. -/
theorem IsVertexTransitive.ncard_vertexMetricBall_eq {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (n : ℕ) (x y : V) :
    (G.vertexMetricBall n x).ncard = (G.vertexMetricBall n y).ncard :=
  let ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt y x; hφ ▸ φ.ncard_vertexMetricBall_eq n y

/-- On a locally finite vertex-transitive graph containing `x₀ : V`,
`SimpleGraph.HasPolynomialVolumeGrowth` is equivalent to a polynomial upper bound at `x₀`. -/
theorem IsVertexTransitive.hasPolynomialVolumeGrowth_iff_at_vertex {G : SimpleGraph V}
    [G.LocallyFinite] (hvt : G.IsVertexTransitive) (x₀ : V) :
    G.HasPolynomialVolumeGrowth ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ n : ℕ, 1 ≤ n →
        ((G.vertexMetricBall n x₀).ncard : ℝ) ≤ C * (n : ℝ) ^ d := by
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  refine ⟨fun ⟨C, hC, d, h⟩ ↦ ⟨C, hC, d, fun n hn ↦ (h x₀ n hn).2⟩,
    fun ⟨C, hC, d, h⟩ ↦ ⟨C, hC, d, fun x n hn ↦ ⟨hΔ.finite_vertexMetricBall n x, ?_⟩⟩⟩
  rw [hvt.ncard_vertexMetricBall_eq n x x₀]; exact h n hn

/-- On a locally finite vertex-transitive graph containing `x₀ : V`,
`SimpleGraph.HasWeaklyPolynomialVolumeGrowth` is equivalent to a weakly polynomial upper bound at
`x₀`. -/
theorem IsVertexTransitive.hasWeaklyPolynomialVolumeGrowth_iff_at_vertex {G : SimpleGraph V}
    [G.LocallyFinite] (hvt : G.IsVertexTransitive) (x₀ : V) :
    G.HasWeaklyPolynomialVolumeGrowth ↔
      ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∃ u : ℕ → ℕ,
        StrictMono u ∧ 1 ≤ u 0 ∧
          ∀ k : ℕ, ((G.vertexMetricBall (u k) x₀).ncard : ℝ) ≤ C * (u k : ℝ) ^ d := by
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  refine ⟨fun ⟨C, hC, d, u, hu, h1, h⟩ ↦ ⟨C, hC, d, u, hu, h1, fun k ↦ (h x₀ k).2⟩,
    fun ⟨C, hC, d, u, hu, h1, h⟩ ↦
      ⟨C, hC, d, u, hu, h1, fun x k ↦ ⟨hΔ.finite_vertexMetricBall (u k) x, ?_⟩⟩⟩
  rw [hvt.ncard_vertexMetricBall_eq (u k) x x₀]; exact h k

end BoundedDegreeBallRegularity

/-! ### Quasi-Isometry Volume Stability and Two-Sided Ball Bounds -/

section QuasiIsometryVolumeStability
variable {V₁ V₂ : Type*}

/-- Every graph isomorphism `φ : G₁ ≃g G₂` is a `(1, 0, 0)`-quasi-isometry. -/
theorem Iso.isQuasiIsometry {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.IsQuasiIsometry G₂ φ := by
  rw [isQuasiIsometry_iff_exists_nat]
  refine ⟨1, 0, 0, le_rfl, fun x₁ x₂ ↦ by rw [φ.edist_eq], fun x₁ x₂ ↦ by simp [φ.edist_eq],
    fun x₁ x₂ ↦ by simp [φ.edist_eq], fun y ↦ ⟨φ.symm y, by simp⟩⟩

/-- Under natural-number coarse bounds for `γ : V₁ → V₂` and bounded degree `≤ Δ₁` on `G₁`,
`|B_{G₁}(n, x)| ≤ (Δ₁ + 1) ^ C * |B_{G₂}(L * n + C, γ x)|` whenever the target ball is finite. -/
theorem ncard_vertexMetricBall_le_of_edist_bounds {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {Δ₁ L C : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) {γ : V₁ → V₂}
    (hlower : ∀ x₁ x₂ : V₁, G₁.edist x₁ x₂ ≤ (L : ℕ∞) * G₂.edist (γ x₁) (γ x₂) + C)
    (hupper : ∀ x₁ x₂ : V₁, G₂.edist (γ x₁) (γ x₂) ≤ (L : ℕ∞) * G₁.edist x₁ x₂ + C)
    (x : V₁) (n : ℕ) (hfin₂ : (G₂.vertexMetricBall (L * n + C) (γ x)).Finite) :
    (G₁.vertexMetricBall n x).ncard ≤
      (Δ₁ + 1) ^ C * (G₂.vertexMetricBall (L * n + C) (γ x)).ncard := by
  classical
  have himg_sub : γ '' G₁.vertexMetricBall n x ⊆ G₂.vertexMetricBall (L * n + C) (γ x) := by
    rintro _ ⟨x', hx', rfl⟩
    rw [mem_vertexMetricBall] at hx' ⊢
    calc G₂.edist (γ x') (γ x) ≤ (L : ℕ∞) * G₁.edist x' x + C := hupper x' x
      _ ≤ (L : ℕ∞) * (n : ℕ) + C := add_le_add_left (mul_le_mul_right hx' (L : ℕ∞)) C
      _ = ((L * n + C : ℕ) : ℕ∞) := by push_cast; rfl
  have himg_fin : (γ '' G₁.vertexMetricBall n x).Finite := hfin₂.subset himg_sub
  let I : Finset V₂ := himg_fin.toFinset
  let rep : V₂ → V₁ := fun z ↦ if hz : z ∈ γ '' G₁.vertexMetricBall n x then hz.choose else x
  let F₁ : Finset V₁ := (hΔ₁.finite_vertexMetricBall n x).toFinset
  let B : V₂ → Finset V₁ := fun z ↦ (hΔ₁.finite_vertexMetricBall C (rep z)).toFinset
  have hcov : F₁ ⊆ I.biUnion B := fun x' hx' ↦ by
    have hz : γ x' ∈ γ '' G₁.vertexMetricBall n x :=
      ⟨x', (hΔ₁.finite_vertexMetricBall n x).mem_toFinset.mp hx', rfl⟩
    refine Finset.mem_biUnion.mpr ⟨γ x', himg_fin.mem_toFinset.mpr hz, ?_⟩
    rw [(hΔ₁.finite_vertexMetricBall C (rep (γ x'))).mem_toFinset, mem_vertexMetricBall]
    have hrep : γ (rep (γ x')) = γ x' := by simp only [rep, hz, ↓reduceDIte]; exact hz.choose_spec.2
    calc G₁.edist x' (rep (γ x'))
        ≤ (L : ℕ∞) * G₂.edist (γ x') (γ (rep (γ x'))) + C := hlower x' (rep (γ x'))
      _ = (C : ℕ) := by simp [hrep]
  have hcard_B : ∀ z ∈ I, (B z).card ≤ (Δ₁ + 1) ^ C := fun z _ ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hΔ₁.ncard_vertexMetricBall_le_pow C (rep z)
  have hcard_F₁ : F₁.card = (G₁.vertexMetricBall n x).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard_I : I.card ≤ (G₂.vertexMetricBall (L * n + C) (γ x)).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact Set.ncard_le_ncard himg_sub hfin₂
  calc (G₁.vertexMetricBall n x).ncard = F₁.card := hcard_F₁.symm
    _ ≤ (I.biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ z ∈ I, (B z).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ I, (Δ₁ + 1) ^ C := Finset.sum_le_sum hcard_B
    _ = (Δ₁ + 1) ^ C * I.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ (Δ₁ + 1) ^ C * (G₂.vertexMetricBall (L * n + C) (γ x)).ncard :=
        Nat.mul_le_mul_left _ hcard_I

/-- If `G₁` has bounded degree on an infinite vertex set `V₁` and `γ : G₁ → G₂` is a
quasi-isometry, then `V₂` is infinite. -/
theorem IsQuasiIsometry.infinite_codomain_of_hasBoundedDegree [Infinite V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) : Infinite V₂ := by
  by_contra hnot_inf
  have : Finite V₂ := not_infinite_iff_finite.mp hnot_inf
  obtain ⟨L, C, _, _, -, hlower, _, -⟩ := (G₁.isQuasiIsometry_iff_exists_nat G₂).mp hγ
  have hfib : ∀ y : V₂, (γ ⁻¹' {y}).Finite := fun y ↦ by
    by_cases hne : (γ ⁻¹' {y}).Nonempty
    · obtain ⟨xy, hxy⟩ := hne
      refine (hΔ₁.finite_vertexMetricBall C xy).subset fun x hx ↦ ?_
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hxy
      rw [mem_vertexMetricBall]
      exact (hlower x xy).trans_eq (by simp [hx, hxy])
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  have huniv_eq : (Set.univ : Set V₁) = ⋃ y : V₂, γ ⁻¹' {y} := by ext x; simp
  exact Infinite.not_finite (Set.finite_univ_iff.mp (huniv_eq ▸ Set.finite_iUnion hfib))

/-- Pullback of `SimpleGraph.HasPolynomialVolumeGrowth` along a quasi-isometry `γ : G₁ → G₂` when
`G₁` has bounded degree. -/
theorem IsQuasiIsometry.hasPolynomialVolumeGrowth_of_hasBoundedDegree
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {Δ₁ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) (hpoly₂ : G₂.HasPolynomialVolumeGrowth) :
    G₁.HasPolynomialVolumeGrowth := by
  obtain ⟨L, C, _, hL1, -, hlower, hupper, -⟩ := (G₁.isQuasiIsometry_iff_exists_nat G₂).mp hγ
  rcases hpoly₂ with ⟨C₂, hC₂_pos, d, hbound₂⟩
  let C₁ : ℝ := (((Δ₁ + 1) ^ C : ℕ) : ℝ) * C₂ * ((L + C : ℕ) : ℝ) ^ d
  have hLC_pos : (0 : ℝ) < ((L + C : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  refine ⟨C₁, by positivity, d, fun x n hn ↦ ⟨hΔ₁.finite_vertexMetricBall n x, ?_⟩⟩
  obtain ⟨hfin₂, hle₂⟩ := hbound₂ (γ x) (L * n + C)
    (le_trans (Nat.mul_pos hL1 hn) (Nat.le_add_right _ _))
  have hcomb : ((G₁.vertexMetricBall n x).ncard : ℝ) ≤
      (((Δ₁ + 1) ^ C : ℕ) : ℝ) * ((G₂.vertexMetricBall (L * n + C) (γ x)).ncard : ℝ) := by
    exact_mod_cast ncard_vertexMetricBall_le_of_edist_bounds hΔ₁ hlower hupper x n hfin₂
  have hLnC_le : ((L * n + C : ℕ) : ℝ) ≤ ((L + C : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast (Nat.add_mul L C n ▸
      Nat.add_le_add_left (Nat.le_mul_of_pos_right C hn) (L * n))
  calc ((G₁.vertexMetricBall n x).ncard : ℝ)
      ≤ (((Δ₁ + 1) ^ C : ℕ) : ℝ) * (C₂ * ((L * n + C : ℕ) : ℝ) ^ d) :=
        hcomb.trans (mul_le_mul_of_nonneg_left hle₂ (by positivity))
    _ ≤ (((Δ₁ + 1) ^ C : ℕ) : ℝ) * (C₂ * (((L + C : ℕ) : ℝ) * (n : ℝ)) ^ d) := by gcongr
    _ = C₁ * (n : ℝ) ^ d := by dsimp [C₁]; rw [mul_pow]; ring

/-- Pushforward of `SimpleGraph.HasPolynomialVolumeGrowth` along a quasi-isometry `γ : G₁ → G₂`
when `G₂` has bounded degree. -/
theorem IsQuasiIsometry.hasPolynomialVolumeGrowth_codomain_of_hasBoundedDegree
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {Δ₂ : ℕ} (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) (hpoly₁ : G₁.HasPolynomialVolumeGrowth) :
    G₂.HasPolynomialVolumeGrowth :=
  hγ.isQuasiIsometry_quasiIsoInv.hasPolynomialVolumeGrowth_of_hasBoundedDegree hΔ₂ hpoly₁

/-- Quasi-isometry invariance of `SimpleGraph.HasPolynomialVolumeGrowth` between bounded-degree
simple graphs. -/
theorem IsQuasiIsometry.hasPolynomialVolumeGrowth_iff
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {Δ₁ Δ₂ : ℕ}
    (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) :
    G₁.HasPolynomialVolumeGrowth ↔ G₂.HasPolynomialVolumeGrowth :=
  ⟨hγ.hasPolynomialVolumeGrowth_codomain_of_hasBoundedDegree hΔ₂,
    hγ.hasPolynomialVolumeGrowth_of_hasBoundedDegree hΔ₁⟩

/-- Transfer of uniform two-sided degree-`D` polynomial ball bounds across a quasi-isometry between
bounded-degree simple graphs. -/
theorem IsQuasiIsometry.exists_vertexMetricBall_polynomial_bounds
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {Δ₁ Δ₂ D : ℕ}
    (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hbound : ∀ (y : V₂) (n : ℕ), 1 ≤ n →
      b₁ * (n : ℝ) ^ D ≤ ((G₂.vertexMetricBall n y).ncard : ℝ) ∧
        ((G₂.vertexMetricBall n y).ncard : ℝ) ≤ b₂ * (n : ℝ) ^ D) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ (x : V₁) (n : ℕ), 1 ≤ n →
      c₁ * (n : ℝ) ^ D ≤ ((G₁.vertexMetricBall n x).ncard : ℝ) ∧
        ((G₁.vertexMetricBall n x).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ D := by
  obtain ⟨L, C, _, hL1, -, hlower, hupper, -⟩ := (G₁.isQuasiIsometry_iff_exists_nat G₂).mp hγ
  have hb₂_pos : 0 < b₂ := hb₁.trans_le hb₁₂
  have hLC_pos : (0 : ℝ) < ((L + C : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  let c₂ : ℝ := (((Δ₁ + 1) ^ C : ℕ) : ℝ) * b₂ * ((L + C : ℕ) : ℝ) ^ D
  have hc₂_pos : 0 < c₂ := by positivity
  have hup_all : ∀ (x : V₁) (n : ℕ), 1 ≤ n →
      ((G₁.vertexMetricBall n x).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ D := fun x n hn ↦ by
    have hcomb : ((G₁.vertexMetricBall n x).ncard : ℝ) ≤
        (((Δ₁ + 1) ^ C : ℕ) : ℝ) * ((G₂.vertexMetricBall (L * n + C) (γ x)).ncard : ℝ) := by
      exact_mod_cast ncard_vertexMetricBall_le_of_edist_bounds hΔ₁ hlower hupper x n
        (hΔ₂.finite_vertexMetricBall (L * n + C) (γ x))
    have hLnC_le : ((L * n + C : ℕ) : ℝ) ≤ ((L + C : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast (Nat.add_mul L C n ▸
        Nat.add_le_add_left (Nat.le_mul_of_pos_right C hn) (L * n))
    calc ((G₁.vertexMetricBall n x).ncard : ℝ)
        ≤ (((Δ₁ + 1) ^ C : ℕ) : ℝ) * (b₂ * ((L * n + C : ℕ) : ℝ) ^ D) :=
          hcomb.trans (mul_le_mul_of_nonneg_left
            (hbound (γ x) (L * n + C) (le_trans (Nat.mul_pos hL1 hn) (Nat.le_add_right _ _))).2
            (by positivity))
      _ ≤ (((Δ₁ + 1) ^ C : ℕ) : ℝ) * (b₂ * (((L + C : ℕ) : ℝ) * (n : ℝ)) ^ D) := by gcongr
      _ = c₂ * (n : ℝ) ^ D := by dsimp [c₂]; rw [mul_pow]; ring
  obtain ⟨L', C', _, hL'1, -, hlower', hupper', -⟩ :=
    (G₂.isQuasiIsometry_iff_exists_nat G₁).mp hγ.isQuasiIsometry_quasiIsoInv
  obtain ⟨C₀, hC₀⟩ := hγ.exists_edist_quasiIsoInv_comp_le
  let M : ℕ := L' + C' + C₀
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  let K₂ : ℝ := (((Δ₂ + 1) ^ C' : ℕ) : ℝ)
  have hK₂_pos : 0 < K₂ := by positivity
  let c_small : ℝ := 1 / (M : ℝ) ^ D
  let c_large : ℝ := b₁ / (K₂ * (2 * (M : ℝ)) ^ D)
  let c₁ : ℝ := min c₂ (min c_small c_large)
  refine ⟨c₁, c₂, lt_min hc₂_pos (lt_min (by positivity) (by positivity)), min_le_left _ _,
    fun x n hn ↦ ⟨?_, hup_all x n hn⟩⟩
  by_cases hnM : n < M
  · have h1_le : (1 : ℝ) ≤ ((G₁.vertexMetricBall n x).ncard : ℝ) := by
      exact_mod_cast hΔ₁.one_le_ncard_vertexMetricBall n x
    calc c₁ * (n : ℝ) ^ D
        ≤ c_small * (M : ℝ) ^ D :=
          mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnM.le) D) (by positivity)
            (by positivity)
      _ = 1 := one_div_mul_cancel (pow_ne_zero D hM_pos.ne')
      _ ≤ ((G₁.vertexMetricBall n x).ncard : ℝ) := h1_le
  · let m : ℕ := n / M
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_not_lt hnM) hM1
    have hn_le_2Mm : (n : ℝ) ≤ (2 * (M : ℝ)) * (m : ℝ) := by
      have : n ≤ M * (2 * m) := (Nat.lt_mul_div_succ n hM1).le.trans
        (Nat.mul_le_mul_left M (by omega))
      have hcast : (n : ℝ) ≤ (M : ℝ) * (2 * (m : ℝ)) := by exact_mod_cast this
      linarith
    have hrad_le : L' * m + C' + C₀ ≤ n := by
      have : L' * m + C' + C₀ ≤ (L' + C' + C₀) * m := by
        rw [Nat.add_mul, Nat.add_mul]
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.le_mul_of_pos_right C' hm1) (L' * m))
          (Nat.le_mul_of_pos_right C₀ hm1)
      exact this.trans (Nat.mul_div_le n M)
    have hball_sub :
        G₁.vertexMetricBall (L' * m + C') (hγ.quasiIsoInv (γ x)) ⊆ G₁.vertexMetricBall n x := by
      intro z hz; rw [mem_vertexMetricBall] at hz ⊢
      calc G₁.edist z x
          ≤ G₁.edist z (hγ.quasiIsoInv (γ x)) + G₁.edist (hγ.quasiIsoInv (γ x)) x :=
            G₁.edist_triangle
        _ ≤ ((L' * m + C' : ℕ) : ℕ∞) + (C₀ : ℕ) := add_le_add hz (hC₀ x)
        _ = ((L' * m + C' + C₀ : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (n : ℕ) := Nat.cast_le.mpr hrad_le
    have hcomb' :
        ((G₂.vertexMetricBall m (γ x)).ncard : ℝ) ≤
          K₂ * ((G₁.vertexMetricBall n x).ncard : ℝ) := by
      have hstep := ncard_vertexMetricBall_le_of_edist_bounds hΔ₂ hlower' hupper' (γ x) m
        (hΔ₁.finite_vertexMetricBall (L' * m + C') (hγ.quasiIsoInv (γ x)))
      dsimp [K₂]
      exact_mod_cast hstep.trans
        (Nat.mul_le_mul_left _ (Set.ncard_le_ncard hball_sub (hΔ₁.finite_vertexMetricBall n x)))
    have hb₁_le : b₁ * (m : ℝ) ^ D ≤ K₂ * ((G₁.vertexMetricBall n x).ncard : ℝ) :=
      (hbound (γ x) m hm1).1.trans hcomb'
    have hn_pow_le : (n : ℝ) ^ D ≤ (2 * (M : ℝ)) ^ D * (m : ℝ) ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn_le_2Mm D
    calc c₁ * (n : ℝ) ^ D
        ≤ c_large * ((2 * (M : ℝ)) ^ D * (m : ℝ) ^ D) :=
          mul_le_mul ((min_le_right _ _).trans (min_le_right _ _)) hn_pow_le (by positivity)
            (by positivity)
      _ = (b₁ * (m : ℝ) ^ D) / K₂ := by
          dsimp [c_large]
          have h2M_ne : (2 * (M : ℝ)) ^ D ≠ 0 := pow_ne_zero D (by positivity)
          field_simp [hK₂_pos.ne', h2M_ne]
      _ ≤ (K₂ * ((G₁.vertexMetricBall n x).ncard : ℝ)) / K₂ := by gcongr
      _ = ((G₁.vertexMetricBall n x).ncard : ℝ) := mul_div_cancel_left₀ _ hK₂_pos.ne'

private lemma nat_le_of_mul_pow_le {c₁ c₂ : ℝ} {D D' : ℕ} (hc₁ : 0 < c₁)
    (h : ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ D ≤ c₂ * (n : ℝ) ^ D') : D ≤ D' := by
  by_contra hlt
  have hgt : D' < D := Nat.lt_of_not_ge hlt
  let n : ℕ := max (⌊c₂ / c₁⌋₊ + 1) 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have hle := h n hn1
  rw [show (n : ℝ) ^ D = (n : ℝ) ^ (D - D') * (n : ℝ) ^ D' from by
    rw [← pow_add, Nat.sub_add_cancel hgt.le], ← mul_assoc] at hle
  have h1 : c₁ * (n : ℝ) ^ (D - D') ≤ c₂ :=
    le_of_mul_le_mul_right hle (pow_pos (by exact_mod_cast hn1) D')
  have h3 : c₁ * (n : ℝ) ≤ c₂ :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast hn1) (by omega)) hc₁.le).trans h1
  have h4 : (n : ℝ) ≤ c₂ / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
  have h5 : c₂ / c₁ < (n : ℝ) :=
    (Nat.lt_floor_add_one (c₂ / c₁)).trans_le (by exact_mod_cast le_max_left (⌊c₂ / c₁⌋₊ + 1) 1)
  linarith

/-- Uniqueness of the integer polynomial volume-growth exponent `D : ℕ` on any nonempty simple
graph admitting two-sided polynomial ball bounds. -/
theorem eq_of_vertexMetricBall_polynomial_bounds {V : Type*} [Nonempty V]
    {G : SimpleGraph V} {D D' : ℕ} {c₁ c₂ c₁' c₂' : ℝ} (hc₁ : 0 < c₁) (hc₁' : 0 < c₁')
    (hD : ∀ (x : V) (n : ℕ), 1 ≤ n →
      c₁ * (n : ℝ) ^ D ≤ ((G.vertexMetricBall n x).ncard : ℝ) ∧
        ((G.vertexMetricBall n x).ncard : ℝ) ≤ c₂ * (n : ℝ) ^ D)
    (hD' : ∀ (x : V) (n : ℕ), 1 ≤ n →
      c₁' * (n : ℝ) ^ D' ≤ ((G.vertexMetricBall n x).ncard : ℝ) ∧
        ((G.vertexMetricBall n x).ncard : ℝ) ≤ c₂' * (n : ℝ) ^ D') : D = D' := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  exact le_antisymm
    (nat_le_of_mul_pow_le hc₁ fun n hn ↦ (hD x₀ n hn).1.trans (hD' x₀ n hn).2)
    (nat_le_of_mul_pow_le hc₁' fun n hn ↦ (hD' x₀ n hn).1.trans (hD x₀ n hn).2)

end QuasiIsometryVolumeStability
end SimpleGraph
