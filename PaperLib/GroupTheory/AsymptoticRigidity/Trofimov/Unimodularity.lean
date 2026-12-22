module

public import PaperLib.GroupTheory.AsymptoticRigidity.GraphGrowth.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Index

/-!
# Unimodularity, Mass-Transport, and Orbit Averaging

Under standard Lean axioms, unimodularity and finite orbit-averaging foundations for Trofimov's
vertex-transitive
polynomial growth theorem:

1. **Stabilizer-orbit cardinality & modular homomorphism**: finiteness and positivity of
   `SimpleGraph.stabilizerOrbitCard H x y`, the three-point cocycle identity, multiplicativity of
   the modular ratio `SimpleGraph.modularRatio H x₀`, and unimodularity
   (`SimpleGraph.isUnimodular_of_hasWeaklyPolynomialVolumeGrowth`) for every transitive automorphism
   subgroup of a connected locally finite graph with weakly polynomial volume growth.
2. **Finite unimodular mass-transport & pair-orbit averaging**: the exact finite-sum mass-transport
   principle (`SimpleGraph.massTransport_eq_of_isUnimodular`) and the basepoint-independent
   pair orbit-averaging identity (`SimpleGraph.unimodular_pair_orbit_avg_eq`) used to build
   positive-semidefinite $H$-invariant kernels without Haar measure.

## Main declarations

* `SimpleGraph.ballFinset`, `SimpleGraph.stabilizerOrbitCard`, `SimpleGraph.modularRatio`,
  `SimpleGraph.IsUnimodularAction`,
  `SimpleGraph.isUnimodular_of_hasWeaklyPolynomialVolumeGrowth`.
* `SimpleGraph.stabOrbitFinset`, `SimpleGraph.tupleOrbitFinset`,
  `SimpleGraph.massTransport_eq_of_isUnimodular`, `SimpleGraph.orbit_avg_comp_eq`,
  `SimpleGraph.unimodular_pair_orbit_avg_eq`.
-/

@[expose] public section

open Set Finset BigOperators

namespace SimpleGraph

/-! ### 1. Stabilizer Orbits, Modular Homomorphism, and Unimodularity -/

section Unimodularity

variable {V : Type*} {G : SimpleGraph V}

/-- Finite closed metric ball `G.vertexMetricBall r x` as a `Finset V` under bounded degree. -/
noncomputable def ballFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (r : ℕ) (x : V) : Finset V :=
  (hΔ.finite_vertexMetricBall r x).toFinset

@[simp] theorem mem_ballFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) {r : ℕ} {x y : V} :
    y ∈ ballFinset hΔ r x ↔ y ∈ G.vertexMetricBall r x :=
  Set.Finite.mem_toFinset _

theorem card_ballFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (r : ℕ) (x : V) :
    (ballFinset hΔ r x).card = (G.vertexMetricBall r x).ncard := by
  rw [ballFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

theorem image_smul_ballFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (H : Subgroup (G ≃g G))
    (h : H) (r : ℕ) (x : V) [DecidableEq V] :
    (ballFinset hΔ r x).image (fun y ↦ h • y) = ballFinset hΔ r (h • x) := by
  ext y
  simp only [Finset.mem_image, mem_ballFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_vertexMetricBall] at hz ⊢
    change G.edist (h.val z) (h.val x) ≤ (r : ℕ)
    rwa [h.val.edist_eq]
  · intro hy
    refine ⟨h⁻¹ • y, ?_, by simp⟩
    rw [mem_vertexMetricBall] at hy ⊢
    change G.edist ((h⁻¹).val y) x ≤ (r : ℕ)
    have heq : G.edist ((h⁻¹).val y) x = G.edist y (h.val x) := by
      have h1 := h.val.edist_eq ((h⁻¹).val y) x
      have h2 : h.val ((h⁻¹).val y) = y := by
        change (h * h⁻¹) • y = y
        simp
      rw [h2] at h1
      exact h1.symm
    rwa [heq]

/-- Cardinality of the orbit of `y` under the point stabilizer `MulAction.stabilizer H x`. -/
noncomputable def stabilizerOrbitCard (H : Subgroup (G ≃g G)) (x y : V) : ℕ :=
  (MulAction.orbit (MulAction.stabilizer H x) y).ncard

/-- An automorphism subgroup `H ≤ (G ≃g G)` acts **unimodularly** on `V` if `|H_x • y| = |H_y • x|`
for all vertices `x, y : V`. -/
def IsUnimodularAction (H : Subgroup (G ≃g G)) : Prop :=
  ∀ x y : V, stabilizerOrbitCard H x y = stabilizerOrbitCard H y x

/-- Every stabilizer orbit `H_x • y` lies inside the closed metric ball of radius `G.dist x y`
around `x` whenever `G` is connected. -/
theorem stabilizer_orbit_subset_vertexMetricBall (hconn : G.Connected) (H : Subgroup (G ≃g G))
    (x y : V) :
    MulAction.orbit (MulAction.stabilizer H x) y ⊆ G.vertexMetricBall (G.dist x y) x := by
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  rw [mem_vertexMetricBall, G.edist_comm]
  have hgx : g.val x = x := hg
  change G.edist x (g.val y) ≤ (G.dist x y : ℕ)
  calc G.edist x (g.val y) = G.edist (g.val x) (g.val y) := by rw [hgx]
    _ = G.edist x y := g.val.edist_eq x y
    _ = (G.dist x y : ℕ) := ((hconn x y).coe_dist_eq_edist).symm
    _ ≤ (G.dist x y : ℕ) := le_rfl

/-- On a connected bounded-degree graph, every point-stabilizer orbit `H_x • y` is finite. -/
theorem finite_stabilizer_orbit {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y : V) :
    (MulAction.orbit (MulAction.stabilizer H x) y).Finite :=
  (hΔ.finite_vertexMetricBall (G.dist x y) x).subset
    (stabilizer_orbit_subset_vertexMetricBall hconn H x y)

/-- On a connected bounded-degree graph, `stabilizerOrbitCard H x y` is strictly positive. -/
theorem stabilizerOrbitCard_pos {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y : V) : 0 < stabilizerOrbitCard H x y :=
  (Set.ncard_pos (finite_stabilizer_orbit hΔ hconn H x y)).mpr
    ⟨y, MulAction.mem_orbit_self y⟩

/-- `stabilizerOrbitCard` is invariant under the diagonal action of `H`. -/
theorem stabilizerOrbitCard_smul (H : Subgroup (G ≃g G)) (g : H) (x y : V) :
    stabilizerOrbitCard H (g • x) (g • y) = stabilizerOrbitCard H x y := by
  unfold stabilizerOrbitCard
  have himg : (fun v : V ↦ g • v) '' MulAction.orbit (MulAction.stabilizer H x) y =
      MulAction.orbit (MulAction.stabilizer H (g • x)) (g • y) := by
    ext v
    constructor
    · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
      refine ⟨⟨g * s * g⁻¹, ?_⟩, ?_⟩
      · change (g * s * g⁻¹) • (g • x) = g • x
        rw [mul_smul, mul_smul, inv_smul_smul, hs]
      · change (g * s * g⁻¹) • (g • y) = g • (s • y)
        rw [mul_smul, mul_smul, inv_smul_smul]
    · rintro ⟨⟨s, hs⟩, rfl⟩
      refine ⟨(g⁻¹ * s * g) • y, ⟨⟨g⁻¹ * s * g, ?_⟩, rfl⟩, ?_⟩
      · change (g⁻¹ * s * g) • x = x
        rw [mul_smul, mul_smul]
        have h1 : s • (g • x) = g • x := hs
        rw [h1, inv_smul_smul]
      · change g • ((g⁻¹ * s * g) • y) = s • (g • y)
        rw [mul_smul, mul_smul, smul_inv_smul]
  rw [← himg, Set.ncard_image_of_injective _ (MulAction.injective g)]

/-- Identification of `stabilizerOrbitCard H x y` with the subgroup index
`[H_x : H_x ∩ H_y]`. -/
theorem stabilizerOrbitCard_eq_index {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y : V) :
    stabilizerOrbitCard H x y =
      ((MulAction.stabilizer H y).subgroupOf (MulAction.stabilizer H x)).index := by
  unfold stabilizerOrbitCard
  have hfin := finite_stabilizer_orbit hΔ hconn H x y
  have hstab : MulAction.stabilizer (MulAction.stabilizer H x) y =
      (MulAction.stabilizer H y).subgroupOf (MulAction.stabilizer H x) := by
    ext s; rfl
  let e := MulAction.orbitEquivQuotientStabilizer (MulAction.stabilizer H x) y
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, hstab]
  rfl

private lemma index_subgroupOf_inf_mul {Γ : Type*} [Group Γ] (A B C : Subgroup Γ) :
    ((B ⊓ C).subgroupOf A).index =
      (B.subgroupOf A).index * ((B ⊓ C).subgroupOf (A ⊓ B)).index := by
  have hle : (B ⊓ C).subgroupOf A ≤ B.subgroupOf A :=
    Subgroup.subgroupOf_mono A inf_le_left
  rw [← Subgroup.relIndex_mul_index hle, mul_comm]
  congr 1
  let e : (B.subgroupOf A) ≃* (A ⊓ B : Subgroup Γ) :=
    { toFun := fun s ↦ ⟨s.val.val, s.val.property, s.property⟩
      invFun := fun s ↦ ⟨⟨s.val, s.property.1⟩, s.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hmap : ((B ⊓ C).subgroupOf A).subgroupOf (B.subgroupOf A) =
      ((B ⊓ C).subgroupOf (A ⊓ B)).comap e.toMonoidHom := by
    ext s; rfl
  rw [Subgroup.relIndex, hmap, Subgroup.index_comap_of_surjective _ e.surjective]

private lemma index_inf_comm_subgroupOf {Γ : Type*} [Group Γ] (A B C : Subgroup Γ) :
    ((B ⊓ C).subgroupOf (A ⊓ B)).index = ((A ⊓ C).subgroupOf (B ⊓ A)).index := by
  have h1 : (B ⊓ C).subgroupOf (A ⊓ B) = (A ⊓ B ⊓ C).subgroupOf (A ⊓ B) := by
    ext s; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun ⟨h2, h3⟩ ↦ ⟨⟨s.property.1, h2⟩, h3⟩, fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩⟩
  have h2 : (A ⊓ C).subgroupOf (B ⊓ A) = (A ⊓ B ⊓ C).subgroupOf (B ⊓ A) := by
    ext s; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    exact ⟨fun ⟨h1, h3⟩ ↦ ⟨⟨h1, s.property.1⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩⟩
  rw [h1, h2]
  let e := MulEquiv.subgroupCongr (inf_comm A B)
  have hcomap : (A ⊓ B ⊓ C).subgroupOf (A ⊓ B) =
      ((A ⊓ B ⊓ C).subgroupOf (B ⊓ A)).comap e.toMonoidHom := by
    ext s; rfl
  rw [hcomap, Subgroup.index_comap_of_surjective _ e.surjective]

private lemma index_stabilizer_inf_pos {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y z : V) :
    0 < (((MulAction.stabilizer H y) ⊓ (MulAction.stabilizer H z)).subgroupOf
      (MulAction.stabilizer H x)).index := by
  have hfin : (MulAction.orbit (MulAction.stabilizer H x) (y, z)).Finite := by
    refine ((finite_stabilizer_orbit hΔ hconn H x y).prod
      (finite_stabilizer_orbit hΔ hconn H x z)).subset ?_
    rintro ⟨u, v⟩ ⟨s, hs⟩
    have hu : s • y = u := congrArg Prod.fst hs
    have hv : s • z = v := congrArg Prod.snd hs
    exact ⟨⟨s, hu⟩, ⟨s, hv⟩⟩
  have hstab : MulAction.stabilizer (MulAction.stabilizer H x) (y, z) =
      ((MulAction.stabilizer H y) ⊓ (MulAction.stabilizer H z)).subgroupOf
        (MulAction.stabilizer H x) := by
    ext s
    change (s • y, s • z) = (y, z) ↔ s.val • y = y ∧ s.val • z = z
    exact Prod.ext_iff
  let e := MulAction.orbitEquivQuotientStabilizer (MulAction.stabilizer H x) (y, z)
  have : Finite (MulAction.orbit (MulAction.stabilizer H x) (y, z)) := hfin.to_subtype
  have : Finite (MulAction.stabilizer H x ⧸
      MulAction.stabilizer (MulAction.stabilizer H x) (y, z)) := Finite.of_equiv _ e
  rw [← hstab]
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

/-- **Three-point cocycle identity** for stabilizer-orbit cardinalities:
`|H_x • y| · |H_y • z| · |H_z • x| = |H_x • z| · |H_z • y| · |H_y • x|`. -/
theorem stabilizerOrbitCard_cocycle {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y z : V) :
    stabilizerOrbitCard H x y * stabilizerOrbitCard H y z * stabilizerOrbitCard H z x =
      stabilizerOrbitCard H x z * stabilizerOrbitCard H z y * stabilizerOrbitCard H y x := by
  let Sx := MulAction.stabilizer H x
  let Sy := MulAction.stabilizer H y
  let Sz := MulAction.stabilizer H z
  rw [stabilizerOrbitCard_eq_index hΔ hconn H x y, stabilizerOrbitCard_eq_index hΔ hconn H y z,
    stabilizerOrbitCard_eq_index hΔ hconn H z x, stabilizerOrbitCard_eq_index hΔ hconn H x z,
    stabilizerOrbitCard_eq_index hΔ hconn H z y, stabilizerOrbitCard_eq_index hΔ hconn H y x]
  have hx : (Sy.subgroupOf Sx).index * ((Sy ⊓ Sz).subgroupOf (Sx ⊓ Sy)).index =
      (Sz.subgroupOf Sx).index * ((Sz ⊓ Sy).subgroupOf (Sx ⊓ Sz)).index := by
    rw [← index_subgroupOf_inf_mul Sx Sy Sz, ← index_subgroupOf_inf_mul Sx Sz Sy, inf_comm Sy Sz]
  have hy : (Sz.subgroupOf Sy).index * ((Sz ⊓ Sx).subgroupOf (Sy ⊓ Sz)).index =
      (Sx.subgroupOf Sy).index * ((Sx ⊓ Sz).subgroupOf (Sy ⊓ Sx)).index := by
    rw [← index_subgroupOf_inf_mul Sy Sz Sx, ← index_subgroupOf_inf_mul Sy Sx Sz, inf_comm Sz Sx]
  have hz : (Sx.subgroupOf Sz).index * ((Sx ⊓ Sy).subgroupOf (Sz ⊓ Sx)).index =
      (Sy.subgroupOf Sz).index * ((Sy ⊓ Sx).subgroupOf (Sz ⊓ Sy)).index := by
    rw [← index_subgroupOf_inf_mul Sz Sx Sy, ← index_subgroupOf_inf_mul Sz Sy Sx, inf_comm Sx Sy]
  have hpos1 : 0 < ((Sy ⊓ Sz).subgroupOf (Sx ⊓ Sy)).index := by
    have h := index_stabilizer_inf_pos hΔ hconn H x y z
    rw [index_subgroupOf_inf_mul Sx Sy Sz] at h
    exact Nat.pos_of_mul_pos_left h
  have hpos2 : 0 < ((Sz ⊓ Sx).subgroupOf (Sy ⊓ Sz)).index := by
    have h := index_stabilizer_inf_pos hΔ hconn H y z x
    rw [index_subgroupOf_inf_mul Sy Sz Sx] at h
    exact Nat.pos_of_mul_pos_left h
  have hpos3 : 0 < ((Sx ⊓ Sy).subgroupOf (Sz ⊓ Sx)).index := by
    have h := index_stabilizer_inf_pos hΔ hconn H z x y
    rw [index_subgroupOf_inf_mul Sz Sx Sy] at h
    exact Nat.pos_of_mul_pos_left h
  have hprod : ((Sy.subgroupOf Sx).index * (Sz.subgroupOf Sy).index * (Sx.subgroupOf Sz).index) *
      (((Sy ⊓ Sz).subgroupOf (Sx ⊓ Sy)).index * ((Sz ⊓ Sx).subgroupOf (Sy ⊓ Sz)).index *
        ((Sx ⊓ Sy).subgroupOf (Sz ⊓ Sx)).index) =
      ((Sz.subgroupOf Sx).index * (Sy.subgroupOf Sz).index * (Sx.subgroupOf Sy).index) *
      (((Sy ⊓ Sz).subgroupOf (Sx ⊓ Sy)).index * ((Sz ⊓ Sx).subgroupOf (Sy ⊓ Sz)).index *
        ((Sx ⊓ Sy).subgroupOf (Sz ⊓ Sx)).index) := by
    calc _ = ((Sy.subgroupOf Sx).index * ((Sy ⊓ Sz).subgroupOf (Sx ⊓ Sy)).index) *
            ((Sz.subgroupOf Sy).index * ((Sz ⊓ Sx).subgroupOf (Sy ⊓ Sz)).index) *
            ((Sx.subgroupOf Sz).index * ((Sx ⊓ Sy).subgroupOf (Sz ⊓ Sx)).index) := by ring
      _ = ((Sz.subgroupOf Sx).index * ((Sz ⊓ Sy).subgroupOf (Sx ⊓ Sz)).index) *
            ((Sx.subgroupOf Sy).index * ((Sx ⊓ Sz).subgroupOf (Sy ⊓ Sx)).index) *
            ((Sy.subgroupOf Sz).index * ((Sy ⊓ Sx).subgroupOf (Sz ⊓ Sy)).index) := by
              rw [hx, hy, hz]
      _ = _ := by
          rw [← index_inf_comm_subgroupOf Sx Sy Sz, ← index_inf_comm_subgroupOf Sy Sz Sx,
            ← index_inf_comm_subgroupOf Sz Sx Sy]
          ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos hpos1 hpos2) hpos3) hprod

/-- Modular ratio `Δ(h) = |H_{x₀} • (h • x₀)| / |H_{h • x₀} • x₀|` in `ℝ`. -/
noncomputable def modularRatio (H : Subgroup (G ≃g G)) (x₀ : V) (h : H) : ℝ :=
  (stabilizerOrbitCard H x₀ (h • x₀) : ℝ) / (stabilizerOrbitCard H (h • x₀) x₀ : ℝ)

theorem modularRatio_pos {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x₀ : V) (h : H) : 0 < modularRatio H x₀ h :=
  div_pos (Nat.cast_pos.mpr (stabilizerOrbitCard_pos hΔ hconn H x₀ (h • x₀)))
    (Nat.cast_pos.mpr (stabilizerOrbitCard_pos hΔ hconn H (h • x₀) x₀))

theorem modularRatio_mul {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x₀ : V) (g h : H) :
    modularRatio H x₀ (g * h) = modularRatio H x₀ g * modularRatio H x₀ h := by
  unfold modularRatio
  have hc := stabilizerOrbitCard_cocycle hΔ hconn H x₀ (g • x₀) ((g * h) • x₀)
  have h1 : stabilizerOrbitCard H (g • x₀) ((g * h) • x₀) =
      stabilizerOrbitCard H x₀ (h • x₀) := by
    rw [mul_smul, stabilizerOrbitCard_smul]
  have h2 : stabilizerOrbitCard H ((g * h) • x₀) (g • x₀) =
      stabilizerOrbitCard H (h • x₀) x₀ := by
    rw [mul_smul, stabilizerOrbitCard_smul]
  rw [h1, h2] at hc
  have hcast : (stabilizerOrbitCard H x₀ (g • x₀) : ℝ) *
      (stabilizerOrbitCard H x₀ (h • x₀) : ℝ) *
      (stabilizerOrbitCard H ((g * h) • x₀) x₀ : ℝ) =
      (stabilizerOrbitCard H x₀ ((g * h) • x₀) : ℝ) *
      (stabilizerOrbitCard H (h • x₀) x₀ : ℝ) *
      (stabilizerOrbitCard H (g • x₀) x₀ : ℝ) := by exact_mod_cast hc
  have hd1 : (stabilizerOrbitCard H ((g * h) • x₀) x₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H ((g * h) • x₀) x₀).ne'
  have hd2 : (stabilizerOrbitCard H (g • x₀) x₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H (g • x₀) x₀).ne'
  have hd3 : (stabilizerOrbitCard H (h • x₀) x₀ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H (h • x₀) x₀).ne'
  field_simp [hd1, hd2, hd3]
  linarith

theorem modularRatio_one (H : Subgroup (G ≃g G)) (x₀ : V)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) :
    modularRatio H x₀ 1 = 1 := by
  unfold modularRatio
  rw [one_smul]
  exact div_self (Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H x₀ x₀).ne')

theorem modularRatio_pow {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x₀ : V) (h : H) (n : ℕ) :
    modularRatio H x₀ (h ^ n) = (modularRatio H x₀ h) ^ n := by
  induction n with
  | zero => simp [modularRatio_one H x₀ hΔ hconn]
  | succ n ih => rw [pow_succ, pow_succ, modularRatio_mul hΔ hconn, ih]

theorem modularRatio_inv {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x₀ : V) (h : H) :
    modularRatio H x₀ h⁻¹ = (modularRatio H x₀ h)⁻¹ := by
  have h1 := modularRatio_mul hΔ hconn H x₀ h h⁻¹
  rw [mul_inv_cancel, modularRatio_one H x₀ hΔ hconn] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

private lemma edist_pow_smul_le (H : Subgroup (G ≃g G)) (x₀ : V) (h : H) (n : ℕ) :
    G.edist x₀ ((h ^ n) • x₀) ≤ (n : ℕ∞) * G.edist x₀ (h • x₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, Nat.cast_succ, add_mul, one_mul]
    calc G.edist x₀ (h • ((h ^ n) • x₀))
        ≤ G.edist x₀ (h • x₀) + G.edist (h • x₀) (h • ((h ^ n) • x₀)) := G.edist_triangle
      _ = G.edist x₀ (h • x₀) + G.edist x₀ ((h ^ n) • x₀) := by
          congr 1; exact h.val.edist_eq x₀ ((h ^ n) • x₀)
      _ ≤ G.edist x₀ (h • x₀) + (n : ℕ∞) * G.edist x₀ (h • x₀) := add_le_add_right ih _
      _ = (n : ℕ∞) * G.edist x₀ (h • x₀) + G.edist x₀ (h • x₀) := add_comm _ _

/-- **Unimodularity from weakly polynomial growth**: every transitive subgroup `H ≤ (G ≃g G)` of a
connected locally finite graph with weakly polynomial volume growth acts unimodularly on `V`. -/
theorem isUnimodular_of_hasWeaklyPolynomialVolumeGrowth [G.LocallyFinite] (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) : IsUnimodularAction H := by
  have hvt : G.IsVertexTransitive := @IsVertexTransitive.of_subgroup _ G H hpre
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  have hmod_le_one : ∀ (x₀ : V) (h : H), modularRatio H x₀ h ≤ 1 := by
    intro x₀ h
    by_contra hgt
    push Not at hgt
    obtain ⟨C, hC, d, u, hu, _, hbound⟩ :=
      (hvt.hasWeaklyPolynomialVolumeGrowth_iff_at_vertex x₀).mp hweak
    let r : ℕ := G.dist x₀ (h • x₀)
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      have hfix : h • x₀ = x₀ := ((hconn.dist_eq_zero_iff (u := x₀) (v := h • x₀)).mp hr_eq).symm
      have h1 : modularRatio H x₀ h = 1 := by
        unfold modularRatio; rw [hfix]
        exact div_self (Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H x₀ x₀).ne')
      linarith
    let a : ℝ := modularRatio H x₀ h
    have ha1 : 1 < a := hgt
    have hstep : ∀ k : ℕ, a ^ (u k / r) ≤ C * (u k : ℝ) ^ d := by
      intro k
      set n := u k / r
      have hnr : n * r ≤ u k := Nat.div_mul_le_self (u k) r
      have hdist_le : G.dist x₀ ((h ^ n) • x₀) ≤ n * r := by
        have hed : G.edist x₀ ((h ^ n) • x₀) ≤ ((n * r : ℕ) : ℕ∞) := by
          calc G.edist x₀ ((h ^ n) • x₀)
              ≤ (n : ℕ∞) * G.edist x₀ (h • x₀) := edist_pow_smul_le H x₀ h n
            _ = (n : ℕ∞) * (r : ℕ∞) := by rw [← (hconn x₀ (h • x₀)).coe_dist_eq_edist]
            _ = ((n * r : ℕ) : ℕ∞) := by push_cast; rfl
        rwa [← (hconn x₀ ((h ^ n) • x₀)).coe_dist_eq_edist, ENat.natCast_le_natCast] at hed
      have hsub : MulAction.orbit (MulAction.stabilizer H x₀) ((h ^ n) • x₀) ⊆
          G.vertexMetricBall (u k) x₀ := by
        intro v hv
        have hv1 := stabilizer_orbit_subset_vertexMetricBall hconn H x₀ ((h ^ n) • x₀) hv
        rw [mem_vertexMetricBall] at hv1 ⊢
        exact hv1.trans (Nat.cast_le.mpr (hdist_le.trans hnr))
      have hcard_le : stabilizerOrbitCard H x₀ ((h ^ n) • x₀) ≤
          (G.vertexMetricBall (u k) x₀).ncard :=
        Set.ncard_le_ncard hsub (hΔ.finite_vertexMetricBall (u k) x₀)
      have hpow_le : a ^ n ≤ (stabilizerOrbitCard H x₀ ((h ^ n) • x₀) : ℝ) := by
        rw [← modularRatio_pow hΔ hconn H x₀ h n]
        unfold modularRatio
        have hden : (1 : ℝ) ≤ (stabilizerOrbitCard H ((h ^ n) • x₀) x₀ : ℝ) := by
          exact_mod_cast stabilizerOrbitCard_pos hΔ hconn H ((h ^ n) • x₀) x₀
        exact div_le_self (Nat.cast_nonneg _) hden
      exact hpow_le.trans ((Nat.cast_le.mpr hcard_le).trans (hbound k))
    let ε : ℝ := a - 1
    have hε : 0 < ε := sub_pos.mpr ha1
    have hbinom : ∀ m : ℕ, (m.choose (d + 1) : ℝ) * ε ^ (d + 1) ≤ a ^ m := by
      intro m
      have ha_eq : a = ε + 1 := by ring
      rw [ha_eq, add_pow]
      by_cases hm : d + 1 ≤ m
      · calc (m.choose (d + 1) : ℝ) * ε ^ (d + 1)
            = ε ^ (d + 1) * 1 ^ (m - (d + 1)) * (m.choose (d + 1) : ℝ) := by ring
          _ ≤ ∑ i ∈ Finset.range (m + 1), ε ^ i * 1 ^ (m - i) * (m.choose i : ℝ) := by
              refine Finset.single_le_sum (f := fun i ↦ ε ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
                (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      · have hch : m.choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch, Nat.cast_zero, zero_mul]
        exact Finset.sum_nonneg fun i _ ↦ by positivity
    have hfact_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcoeff_pos : (0 : ℝ) < ε ^ (d + 1) / ((d + 1).factorial : ℝ) :=
      div_pos (pow_pos hε _) hfact_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C * (2 * (r : ℝ)) ^ d * (2 : ℝ) ^ (d + 1) /
      (ε ^ (d + 1) / ((d + 1).factorial : ℝ)))
    let N : ℕ := max (max N₀ (2 * (d + 1))) 1
    let k : ℕ := (N + 1) * r
    have huk_ge : (N + 1) * r ≤ u k := by
      have hle : ∀ j, j ≤ u j := fun j ↦ by
        induction j with
        | zero => exact Nat.zero_le _
        | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hu (Nat.lt_succ_self j)))
      exact hle k
    set n := u k / r
    have hn_ge : N ≤ n := by
      have : N + 1 ≤ n := (Nat.le_div_iff_mul_le hr_pos).mpr huk_ge
      omega
    have hn_pos : 1 ≤ n := (le_max_right _ _).trans hn_ge
    have huk_le : (u k : ℝ) ≤ 2 * (r : ℝ) * (n : ℝ) := by
      have h1 : u k < (n + 1) * r := by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add hr_pos
      have h2 : n + 1 ≤ 2 * n := by omega
      have h3 : u k ≤ 2 * n * r := le_trans (Nat.le_of_lt h1) (Nat.mul_le_mul_right r h2)
      have h3r : (u k : ℝ) ≤ ((2 * n * r : ℕ) : ℝ) := Nat.cast_le.mpr h3
      push_cast at h3r
      linarith
    have hch_lower :
        ((n : ℝ) / 2) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ (n.choose (d + 1) : ℝ) := by
      rw [div_le_iff₀ hfact_pos]
      have hmul : (d + 1).factorial * n.choose (d + 1) = n.descFactorial (d + 1) :=
        (Nat.descFactorial_eq_factorial_mul_choose n (d + 1)).symm
      have hmulR : (n.choose (d + 1) : ℝ) * ((d + 1).factorial : ℝ) =
          (n.descFactorial (d + 1) : ℝ) := by
        rw [mul_comm]; exact_mod_cast hmul
      rw [hmulR]
      have hn2d : 2 * (d + 1) ≤ n := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn_ge
      have hdesc : ∀ m : ℕ, m ≤ d + 1 → ((n : ℝ) / 2) ^ m ≤ (n.descFactorial m : ℝ) := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
          refine mul_le_mul ?_ (ih (by omega)) (by positivity) (by positivity)
          rw [Nat.cast_sub (by omega)]
          have hmR : (m : ℝ) ≤ (n : ℝ) / 2 := by
            have : 2 * m ≤ n := by omega
            have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith
          linarith
      exact hdesc (d + 1) le_rfl
    have hcomb := hstep k
    have hlow : (n : ℝ) / (2 : ℝ) ^ (d + 1) *
        (ε ^ (d + 1) / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ d ≤ a ^ n := by
      have h1 := hbinom n
      have h2 := mul_le_mul_of_nonneg_right hch_lower (pow_nonneg hε.le (d + 1))
      have h3 : ((n : ℝ) / 2) ^ (d + 1) / ((d + 1).factorial : ℝ) * ε ^ (d + 1) =
          (n : ℝ) / (2 : ℝ) ^ (d + 1) * (ε ^ (d + 1) / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ d := by
        rw [div_pow, pow_succ']
        ring
      linarith
    have hup : C * (u k : ℝ) ^ d ≤ C * (2 * (r : ℝ)) ^ d * (n : ℝ) ^ d := by
      have hpow : (u k : ℝ) ^ d ≤ (2 * (r : ℝ) * (n : ℝ)) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) huk_le d
      rw [mul_pow] at hpow
      calc C * (u k : ℝ) ^ d ≤ C * ((2 * (r : ℝ)) ^ d * (n : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow hC.le
        _ = C * (2 * (r : ℝ)) ^ d * (n : ℝ) ^ d := by ring
    have hn_gt : (N₀ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn_ge
    have hstrict : C * (2 * (r : ℝ)) ^ d <
        (n : ℝ) / (2 : ℝ) ^ (d + 1) * (ε ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
      rw [div_lt_iff₀ hcoeff_pos] at hN₀
      have hN₀' : C * (2 * (r : ℝ)) ^ d * (2 : ℝ) ^ (d + 1) <
          (n : ℝ) * (ε ^ (d + 1) / ((d + 1).factorial : ℝ)) :=
        hN₀.trans_le (mul_le_mul_of_nonneg_right hn_gt hcoeff_pos.le)
      rw [div_mul_eq_mul_div, lt_div_iff₀ h2pos]
      exact hN₀'
    have hnpow_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    have hstrict2 : C * (2 * (r : ℝ)) ^ d * (n : ℝ) ^ d <
        (n : ℝ) / (2 : ℝ) ^ (d + 1) * (ε ^ (d + 1) / ((d + 1).factorial : ℝ)) * (n : ℝ) ^ d :=
      mul_lt_mul_of_pos_right hstrict hnpow_pos
    linarith
  intro x y
  obtain ⟨h, hh⟩ := hpre.exists_smul_eq x y
  have hle1 : modularRatio H x h ≤ 1 := hmod_le_one x h
  have hle2 : modularRatio H x h⁻¹ ≤ 1 := hmod_le_one x h⁻¹
  rw [modularRatio_inv hΔ hconn H x h] at hle2
  have hpos := modularRatio_pos hΔ hconn H x h
  have hge1 : 1 ≤ modularRatio H x h := (inv_le_one_iff₀.mp hle2).resolve_left (not_le_of_gt hpos)
  have heq1 : modularRatio H x h = 1 := le_antisymm hle1 hge1
  unfold modularRatio at heq1
  rw [hh] at heq1
  have hden : (stabilizerOrbitCard H y x : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H y x).ne'
  have hR : (stabilizerOrbitCard H x y : ℝ) = (stabilizerOrbitCard H y x : ℝ) :=
    (div_eq_one_iff_eq hden).mp heq1
  exact_mod_cast hR

end Unimodularity

/-! ### 2. Finite Mass-Transport Principle and Unimodular Pair-Orbit Averaging -/

section MassTransportAndAveraging

variable {V : Type*} {G : SimpleGraph V}

/-- Finite orbit `Finset` of `y` under `MulAction.stabilizer H x`. -/
noncomputable def stabOrbitFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y : V) : Finset V :=
  (finite_stabilizer_orbit hΔ hconn H x y).toFinset

@[simp] theorem mem_stabOrbitFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) {x y z : V} :
    z ∈ stabOrbitFinset hΔ hconn H x y ↔ z ∈ MulAction.orbit (MulAction.stabilizer H x) y :=
  Set.Finite.mem_toFinset _

theorem card_stabOrbitFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x y : V) :
    (stabOrbitFinset hΔ hconn H x y).card = stabilizerOrbitCard H x y := by
  rw [stabOrbitFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, stabilizerOrbitCard]

/-- **Finite Mass-Transport Principle**: for any unimodular transitive subgroup `H ≤ (G ≃g G)` and
any `H`-invariant function `F : V → V → ℝ`, `∑ y ∈ B(x₀, R), F x₀ y = ∑ y ∈ B(x₀, R), F y x₀`. -/
theorem massTransport_eq_of_isUnimodular {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hunim : IsUnimodularAction H) (R : ℕ) (x₀ : V) (F : V → V → ℝ)
    (hinv : ∀ (h : H) (x y : V), F (h • x) (h • y) = F x y) :
    ∑ y ∈ ballFinset hΔ R x₀, F x₀ y = ∑ y ∈ ballFinset hΔ R x₀, F y x₀ := by
  classical
  let B := ballFinset hΔ R x₀
  let rep : V → H := fun y ↦ (hpre.exists_smul_eq x₀ y).choose
  have hrep : ∀ y : V, rep y • x₀ = y := fun y ↦ (hpre.exists_smul_eq x₀ y).choose_spec
  have hLHS : ∑ y ∈ B, F x₀ y =
      ∑ y ∈ B, ∑ z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀),
        (F z x₀ / (stabilizerOrbitCard H x₀ y : ℝ)) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hconst : ∀ z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀), F z x₀ = F x₀ y := by
      intro z hz
      rw [mem_stabOrbitFinset] at hz
      rcases hz with ⟨⟨s, hs⟩, rfl⟩
      have hsx : s • x₀ = x₀ := hs
      calc F (s • ((rep y)⁻¹ • x₀)) x₀
          = F (s • ((rep y)⁻¹ • x₀)) (s • x₀) := by rw [hsx]
        _ = F ((rep y)⁻¹ • x₀) x₀ := hinv s _ _
        _ = F (rep y • ((rep y)⁻¹ • x₀)) (rep y • x₀) := (hinv (rep y) _ _).symm
        _ = F x₀ y := by rw [smul_inv_smul, hrep y]
    rw [Finset.sum_congr rfl (fun z hz ↦ by rw [hconst z hz]), Finset.sum_const, nsmul_eq_mul,
      card_stabOrbitFinset]
    have hcard : stabilizerOrbitCard H x₀ ((rep y)⁻¹ • x₀) = stabilizerOrbitCard H x₀ y := by
      calc stabilizerOrbitCard H x₀ ((rep y)⁻¹ • x₀)
          = stabilizerOrbitCard H (rep y • x₀) (rep y • ((rep y)⁻¹ • x₀)) :=
            (stabilizerOrbitCard_smul H (rep y) _ _).symm
        _ = stabilizerOrbitCard H y x₀ := by rw [hrep y, smul_inv_smul]
        _ = stabilizerOrbitCard H x₀ y := hunim y x₀
    rw [hcard]
    have hpos : (stabilizerOrbitCard H x₀ y : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H x₀ y).ne'
    field_simp [hpos]
  have hmem_iff : ∀ y z : V,
      z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀) ↔
        y ∈ stabOrbitFinset hΔ hconn H x₀ ((rep z)⁻¹ • x₀) := by
    intro y z
    simp only [mem_stabOrbitFinset, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨s, hs⟩, hsz⟩
      let u : H := rep y * s⁻¹ * rep z
      have hux : u • x₀ = x₀ := by
        change (rep y * s⁻¹ * rep z) • x₀ = x₀
        rw [mul_smul, mul_smul, hrep z]
        have hs1 : s⁻¹ • z = (rep y)⁻¹ • x₀ := by
          rw [← hsz]; change s⁻¹ • (s • ((rep y)⁻¹ • x₀)) = _; rw [inv_smul_smul]
        rw [hs1, smul_inv_smul]
      refine ⟨⟨u, hux⟩, ?_⟩
      change (rep y * s⁻¹ * rep z) • ((rep z)⁻¹ • x₀) = y
      rw [mul_smul, mul_smul, smul_inv_smul]
      have hs1 : s⁻¹ • x₀ = x₀ := by
        have h' : s • x₀ = x₀ := hs
        calc s⁻¹ • x₀ = s⁻¹ • (s • x₀) := by rw [h']
          _ = x₀ := inv_smul_smul s x₀
      rw [hs1, hrep y]
    · rintro ⟨⟨s, hs⟩, hsy⟩
      let u : H := rep z * s⁻¹ * rep y
      have hux : u • x₀ = x₀ := by
        change (rep z * s⁻¹ * rep y) • x₀ = x₀
        rw [mul_smul, mul_smul, hrep y]
        have hs1 : s⁻¹ • y = (rep z)⁻¹ • x₀ := by
          rw [← hsy]; change s⁻¹ • (s • ((rep z)⁻¹ • x₀)) = _; rw [inv_smul_smul]
        rw [hs1, smul_inv_smul]
      refine ⟨⟨u, hux⟩, ?_⟩
      change (rep z * s⁻¹ * rep y) • ((rep y)⁻¹ • x₀) = z
      rw [mul_smul, mul_smul, smul_inv_smul]
      have hs1 : s⁻¹ • x₀ = x₀ := by
        have h' : s • x₀ = x₀ := hs
        calc s⁻¹ • x₀ = s⁻¹ • (s • x₀) := by rw [h']
          _ = x₀ := inv_smul_smul s x₀
      rw [hs1, hrep z]
  have hmemB : ∀ {y z : V}, y ∈ B → z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀) → z ∈ B := by
    intro y z hy hz
    rw [mem_stabOrbitFinset] at hz
    rcases hz with ⟨⟨s, hs⟩, rfl⟩
    simp only [B, mem_ballFinset, mem_vertexMetricBall] at hy ⊢
    have hsx : s.val x₀ = x₀ := hs
    have h1 : G.edist ((rep y)⁻¹.val x₀) x₀ = G.edist x₀ y := by
      have he := (rep y).val.edist_eq ((rep y)⁻¹.val x₀) x₀
      have h2 : (rep y).val ((rep y)⁻¹.val x₀) = x₀ := by
        change (rep y * (rep y)⁻¹) • x₀ = x₀; simp
      rw [h2, show (rep y).val x₀ = y from hrep y] at he
      exact he.symm
    change G.edist (s.val ((rep y)⁻¹.val x₀)) x₀ ≤ (R : ℕ)
    calc G.edist (s.val ((rep y)⁻¹.val x₀)) x₀
        = G.edist (s.val ((rep y)⁻¹.val x₀)) (s.val x₀) := by rw [hsx]
      _ = G.edist ((rep y)⁻¹.val x₀) x₀ := s.val.edist_eq _ _
      _ = G.edist x₀ y := h1
      _ = G.edist y x₀ := G.edist_comm
      _ ≤ (R : ℕ) := hy
  have hcard_eq : ∀ {y z : V}, z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀) →
      stabilizerOrbitCard H x₀ y = stabilizerOrbitCard H x₀ z := by
    intro y z hz
    rw [mem_stabOrbitFinset] at hz
    rcases hz with ⟨⟨s, hs⟩, rfl⟩
    have h1 : stabilizerOrbitCard H x₀ (s • ((rep y)⁻¹ • x₀)) =
        stabilizerOrbitCard H x₀ ((rep y)⁻¹ • x₀) := by
      have hsx : s • x₀ = x₀ := hs
      calc stabilizerOrbitCard H x₀ (s • ((rep y)⁻¹ • x₀))
          = stabilizerOrbitCard H (s • x₀) (s • ((rep y)⁻¹ • x₀)) := by rw [hsx]
        _ = stabilizerOrbitCard H x₀ ((rep y)⁻¹ • x₀) := stabilizerOrbitCard_smul H s _ _
    change stabilizerOrbitCard H x₀ y = stabilizerOrbitCard H x₀ (s • ((rep y)⁻¹ • x₀))
    rw [h1]
    calc stabilizerOrbitCard H x₀ y = stabilizerOrbitCard H y x₀ := hunim x₀ y
      _ = stabilizerOrbitCard H (rep y • x₀) (rep y • ((rep y)⁻¹ • x₀)) := by
            rw [hrep y, smul_inv_smul]
      _ = stabilizerOrbitCard H x₀ ((rep y)⁻¹ • x₀) := stabilizerOrbitCard_smul H (rep y) _ _
  rw [hLHS]
  calc ∑ y ∈ B, ∑ z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀),
          (F z x₀ / (stabilizerOrbitCard H x₀ y : ℝ))
      = ∑ y ∈ B, ∑ z ∈ B,
          if z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀)
          then F z x₀ / (stabilizerOrbitCard H x₀ z : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [← Finset.sum_filter]
        have hsub : stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀) ⊆ B :=
          fun z hz ↦ hmemB hy hz
        have hfilt : B.filter (fun z ↦ z ∈ stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀)) =
            stabOrbitFinset hΔ hconn H x₀ ((rep y)⁻¹ • x₀) := by
          ext z; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hz ↦ hsub hz
        rw [hfilt]
        exact Finset.sum_congr rfl fun z hz ↦ by rw [hcard_eq hz]
    _ = ∑ z ∈ B, ∑ y ∈ B,
          if y ∈ stabOrbitFinset hΔ hconn H x₀ ((rep z)⁻¹ • x₀)
          then F z x₀ / (stabilizerOrbitCard H x₀ z : ℝ) else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          simp only [hmem_iff y z]
    _ = ∑ z ∈ B, F z x₀ := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [← Finset.sum_filter]
        have hsub : stabOrbitFinset hΔ hconn H x₀ ((rep z)⁻¹ • x₀) ⊆ B :=
          fun y hy ↦ hmemB hz hy
        have hfilt : B.filter (fun y ↦ y ∈ stabOrbitFinset hΔ hconn H x₀ ((rep z)⁻¹ • x₀)) =
            stabOrbitFinset hΔ hconn H x₀ ((rep z)⁻¹ • x₀) := by
          ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy ↦ hsub hy
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_stabOrbitFinset]
        have hcard : stabilizerOrbitCard H x₀ ((rep z)⁻¹ • x₀) = stabilizerOrbitCard H x₀ z := by
          calc stabilizerOrbitCard H x₀ ((rep z)⁻¹ • x₀)
              = stabilizerOrbitCard H (rep z • x₀) (rep z • ((rep z)⁻¹ • x₀)) :=
                (stabilizerOrbitCard_smul H (rep z) _ _).symm
            _ = stabilizerOrbitCard H z x₀ := by rw [hrep z, smul_inv_smul]
            _ = stabilizerOrbitCard H x₀ z := hunim z x₀
        rw [hcard]
        have hpos : (stabilizerOrbitCard H x₀ z : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H x₀ z).ne'
        field_simp [hpos]

/-- Finite orbit of a finite tuple `t : Fin m → V` under the point stabilizer `H_w`. -/
theorem finite_stabilizer_orbit_tuple {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (w : V) {m : ℕ} (t : Fin m → V) :
    (MulAction.orbit (MulAction.stabilizer H w) t).Finite := by
  have hsub : MulAction.orbit (MulAction.stabilizer H w) t ⊆
      Set.pi Set.univ (fun i : Fin m ↦ MulAction.orbit (MulAction.stabilizer H w) (t i)) := by
    rintro _ ⟨s, rfl⟩ i _
    exact ⟨s, rfl⟩
  exact (Set.Finite.pi fun i ↦ finite_stabilizer_orbit hΔ hconn H w (t i)).subset hsub

/-- Finite orbit of a finite tuple `t : Fin m → V` under `H_w`, packaged as a `Finset`. -/
noncomputable def tupleOrbitFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (w : V) {m : ℕ} (t : Fin m → V) : Finset (Fin m → V) :=
  (finite_stabilizer_orbit_tuple hΔ hconn H w t).toFinset

@[simp] theorem mem_tupleOrbitFinset {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) {w : V} {m : ℕ} {t z : Fin m → V} :
    z ∈ tupleOrbitFinset hΔ hconn H w t ↔ z ∈ MulAction.orbit (MulAction.stabilizer H w) t :=
  Set.Finite.mem_toFinset _

theorem tupleOrbitFinset_nonempty {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (w : V) {m : ℕ} (t : Fin m → V) :
    (tupleOrbitFinset hΔ hconn H w t).Nonempty :=
  ⟨t, (mem_tupleOrbitFinset hΔ hconn H).mpr (MulAction.mem_orbit_self t)⟩

/-- Equivariant projection averaging: for any `K`-equivariant map `π : α → β` on a finite
transitive `K`-orbit `A`, averaging `φ ∘ π` over `A` equals averaging `φ` over `π '' A`. -/
theorem orbit_avg_comp_eq {K α β : Type*} [Group K] [MulAction K α] [MulAction K β]
    (π : α → β) (hπ : ∀ (k : K) (a : α), π (k • a) = k • π a)
    (a₀ : α) (A : Finset α) (B : Finset β)
    (hA : ∀ a, a ∈ A ↔ a ∈ MulAction.orbit K a₀)
    (hB : ∀ b, b ∈ B ↔ b ∈ MulAction.orbit K (π a₀)) (φ : β → ℝ) :
    (∑ a ∈ A, φ (π a)) / (A.card : ℝ) = (∑ b ∈ B, φ b) / (B.card : ℝ) := by
  classical
  have hmaps : ∀ a ∈ A, π a ∈ B := fun a ha ↦ by
    rcases (hA a).mp ha with ⟨k, rfl⟩
    exact (hB _).mpr ⟨k, (hπ k a₀).symm⟩
  have hfib_eq : ∀ b ∈ B, (A.filter fun a ↦ π a = b).card =
      (A.filter fun a ↦ π a = π a₀).card := by
    intro b hb
    rcases (hB b).mp hb with ⟨k, rfl⟩
    refine Finset.card_bij (fun a _ ↦ k⁻¹ • a) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
      (fun a ha ↦ ?_)
    · simp only [Finset.mem_filter] at ha ⊢
      refine ⟨(hA _).mpr ?_, ?_⟩
      · rcases (hA a).mp ha.1 with ⟨g, rfl⟩
        exact ⟨k⁻¹ * g, by dsimp only; rw [mul_smul]⟩
      · rw [hπ, ha.2, inv_smul_smul]
    · exact MulAction.injective k⁻¹ h
    · simp only [Finset.mem_filter] at ha
      refine ⟨k • a, ?_, inv_smul_smul k a⟩
      simp only [Finset.mem_filter]
      refine ⟨(hA _).mpr ?_, ?_⟩
      · rcases (hA a).mp ha.1 with ⟨g, rfl⟩
        exact ⟨k * g, by dsimp only; rw [mul_smul]⟩
      · rw [hπ, ha.2]
  let c : ℕ := (A.filter fun a ↦ π a = π a₀).card
  have hc_pos : 0 < c := Finset.card_pos.mpr
    ⟨a₀, Finset.mem_filter.mpr ⟨(hA a₀).mpr (MulAction.mem_orbit_self a₀), rfl⟩⟩
  have hB_pos : 0 < B.card :=
    Finset.card_pos.mpr ⟨π a₀, (hB (π a₀)).mpr (MulAction.mem_orbit_self (π a₀))⟩
  have hAcard : A.card = B.card * c := by
    have hunion : B.biUnion (fun b ↦ A.filter fun a ↦ π a = b) = A := by
      ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨π a, hmaps a ha, ha, rfl⟩⟩
    calc A.card = (B.biUnion (fun b ↦ A.filter fun a ↦ π a = b)).card := by rw [hunion]
      _ = ∑ b ∈ B, (A.filter fun a ↦ π a = b).card :=
          Finset.card_biUnion (fun b₁ _ b₂ _ hne ↦ Finset.disjoint_filter.mpr fun a _ h1 h2 ↦
            hne (h1.symm.trans h2))
      _ = ∑ _ ∈ B, c := Finset.sum_congr rfl hfib_eq
      _ = B.card * c := by rw [Finset.sum_const, smul_eq_mul]
  have hsum : ∑ a ∈ A, φ (π a) = (c : ℝ) * ∑ b ∈ B, φ b := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ b ∈ B, ∑ a ∈ A.filter (fun a ↦ π a = b), φ (π a)
        = ∑ b ∈ B, ∑ _ ∈ A.filter (fun a ↦ π a = b), φ b := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
          rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ b ∈ B, (c : ℝ) * φ b := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hfib_eq b hb]
      _ = (c : ℝ) * ∑ b ∈ B, φ b := (Finset.mul_sum B φ (c : ℝ)).symm
  rw [hsum, hAcard, Nat.cast_mul]
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hBR : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  field_simp [hcR, hBR]

/-- **Unimodular pair-orbit basepoint-independence identity**: for any basepoint `x₀ : V` with
transitivity witnesses `hw w • x₀ = w`, any vertices `x, y : V` with `ku u • x = u`, any function
`F : V → V → ℝ` whose values on the `H`-orbit of `(x, y)` have first coordinate in `S`, and any
`T : Finset V` containing `B(u, d(x₀, x))` for all `u ∈ S`, summing the `H_w`-orbit average of
`F(z 0, z 1)` over `w ∈ T` equals the `x`-based average over `u ∈ S`. -/
theorem unimodular_pair_orbit_avg_eq {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (hunim : IsUnimodularAction H) (x₀ x y : V)
    (hw : V → H) (hhw : ∀ w : V, hw w • x₀ = w)
    (ku : V → H) (hku : ∀ u : V, ku u • x = u)
    (S T : Finset V) (hT : ∀ u ∈ S, ballFinset hΔ (G.dist x₀ x) u ⊆ T)
    (F : V → V → ℝ)
    (hsupp : ∀ (g : H), F (g • x) (g • y) ≠ 0 → g • x ∈ S) :
    ∑ w ∈ T,
      (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y], F (z 0) (z 1)) /
        ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ) =
      ∑ u ∈ S,
        (∑ v ∈ stabOrbitFinset hΔ hconn H u (ku u • y), F u v) /
          (stabilizerOrbitCard H u (ku u • y) : ℝ) := by
  classical
  let U : Finset (V × V) :=
    S.biUnion (fun u ↦ (stabOrbitFinset hΔ hconn H u (ku u • y)).image (fun v ↦ (u, v)))
  have hpair_mem_U : ∀ (w : V) (z : Fin 2 → V),
      z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y] → F (z 0) (z 1) ≠ 0 →
      (z 0, z 1) ∈ U := by
    intro w z hz hF
    rw [mem_tupleOrbitFinset] at hz
    rcases hz with ⟨⟨s, hs⟩, rfl⟩
    have h0 : ((⟨s, hs⟩ : MulAction.stabilizer H w) • (![hw w • x, hw w • y] : Fin 2 → V)) 0 =
        (s * hw w) • x := by
      change s • (hw w • x) = _; rw [mul_smul]
    have h1 : ((⟨s, hs⟩ : MulAction.stabilizer H w) • (![hw w • x, hw w • y] : Fin 2 → V)) 1 =
        (s * hw w) • y := by
      change s • (hw w • y) = _; rw [mul_smul]
    dsimp only at hF ⊢
    rw [h0, h1] at hF ⊢
    have huS : (s * hw w) • x ∈ S := hsupp (s * hw w) hF
    refine Finset.mem_biUnion.mpr ⟨(s * hw w) • x, huS,
      Finset.mem_image.mpr ⟨(s * hw w) • y, ?_, rfl⟩⟩
    rw [mem_stabOrbitFinset]
    let u := (s * hw w) • x
    let g : H := s * hw w * (ku u)⁻¹
    have hgx : g • u = u := by
      change (s * hw w * (ku u)⁻¹) • u = u
      rw [mul_smul]
      have hk1 : (ku u)⁻¹ • u = x := inv_smul_eq_iff.mpr (hku u).symm
      rw [hk1]
    refine ⟨⟨g, hgx⟩, ?_⟩
    change (s * hw w * (ku u)⁻¹) • (ku u • y) = (s * hw w) • y
    rw [mul_smul, inv_smul_smul]
  have hLHS : ∑ w ∈ T,
      (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y], F (z 0) (z 1)) /
        ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ) =
      ∑ p ∈ U, F p.1 p.2 *
        ∑ w ∈ T, if (![p.1, p.2] : Fin 2 → V) ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
          then ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)⁻¹ else 0 := by
    have hinner : ∀ w ∈ T,
        (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y], F (z 0) (z 1)) /
          ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ) =
        ∑ p ∈ U, F p.1 p.2 *
          (if (![p.1, p.2] : Fin 2 → V) ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
            then ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)⁻¹ else 0) := by
      intro w _
      rw [Finset.sum_div]
      let Ow := tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
      calc ∑ z ∈ Ow, F (z 0) (z 1) / (Ow.card : ℝ)
          = ∑ z ∈ Ow.filter (fun z ↦ F (z 0) (z 1) ≠ 0), F (z 0) (z 1) / (Ow.card : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases h0 : F (z 0) (z 1) = 0 <;> simp [h0]
        _ = ∑ p ∈ U.filter (fun p ↦ (![p.1, p.2] : Fin 2 → V) ∈ Ow ∧ F p.1 p.2 ≠ 0),
              F p.1 p.2 * (Ow.card : ℝ)⁻¹ := by
            refine Finset.sum_bij'
              (fun z _ ↦ (z 0, z 1))
              (fun p _ ↦ ![p.1, p.2])
              ?_ ?_ ?_ ?_ ?_
            · intro z hz
              rw [Finset.mem_filter] at hz ⊢
              have heq : (![z 0, z 1] : Fin 2 → V) = z := by ext i; fin_cases i <;> rfl
              exact ⟨hpair_mem_U w z hz.1 hz.2, by rw [heq]; exact hz.1, hz.2⟩
            · intro p hp
              rw [Finset.mem_filter] at hp ⊢
              exact ⟨hp.2.1, hp.2.2⟩
            · intro z _; ext i; fin_cases i <;> rfl
            · intro p _; rfl
            · intro z _; rw [div_eq_mul_inv]
        _ = ∑ p ∈ U, F p.1 p.2 *
              (if (![p.1, p.2] : Fin 2 → V) ∈ Ow then (Ow.card : ℝ)⁻¹ else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hmem : (![p.1, p.2] : Fin 2 → V) ∈ Ow
            · by_cases hF : F p.1 p.2 = 0 <;> simp [hmem, hF]
            · simp [hmem]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum T _ _).symm
  have hweight : ∀ p ∈ U,
      (∑ w ∈ T, if (![p.1, p.2] : Fin 2 → V) ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
          then ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)⁻¹ else 0) =
        (stabilizerOrbitCard H p.1 (ku p.1 • y) : ℝ)⁻¹ := by
    rintro ⟨u, v⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨u', hu'S, hv_img⟩
    rcases Finset.mem_image.mp hv_img with ⟨v', hv', huv_eq⟩
    rcases Prod.mk.inj huv_eq with ⟨h1, h2⟩
    subst h1; subst h2
    rw [mem_stabOrbitFinset] at hv'
    rcases hv' with ⟨⟨r, hr⟩, hrv⟩
    let g₀ : H := r * ku u'
    have hg₀x : g₀ • x = u' := by
      change (r * ku u') • x = u'; rw [mul_smul, hku u']; exact hr
    have hg₀y : g₀ • y = v' := by
      change (r * ku u') • y = v'; rw [mul_smul]; exact hrv
    let w₀ : V := g₀ • x₀
    let Su := MulAction.stabilizer H u'
    let Sv := MulAction.stabilizer H v'
    let Sw₀ := MulAction.stabilizer H w₀
    have hmem_iff : ∀ w : V,
        (![u', v'] : Fin 2 → V) ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y] ↔
          w ∈ MulAction.orbit (Su ⊓ Sv : Subgroup H) w₀ := by
      intro w
      rw [mem_tupleOrbitFinset]
      constructor
      · rintro ⟨⟨s, hs⟩, hst⟩
        have h0 : s • (hw w • x) = u' := congrFun hst 0
        have h1 : s • (hw w • y) = v' := congrFun hst 1
        let a : H := s * hw w * g₀⁻¹
        have hau : a • u' = u' := by
          change (s * hw w * g₀⁻¹) • u' = u'
          rw [mul_smul, mul_smul]
          have : g₀⁻¹ • u' = x := by rw [← hg₀x, inv_smul_smul]
          rw [this, h0]
        have hav : a • v' = v' := by
          change (s * hw w * g₀⁻¹) • v' = v'
          rw [mul_smul, mul_smul]
          have : g₀⁻¹ • v' = y := by rw [← hg₀y, inv_smul_smul]
          rw [this, h1]
        refine ⟨⟨a, hau, hav⟩, ?_⟩
        change (s * hw w * g₀⁻¹) • (g₀ • x₀) = w
        rw [mul_smul, mul_smul, inv_smul_smul, hhw w]
        exact hs
      · rintro ⟨⟨a, hau, hav⟩, haw⟩
        let s : H := a * g₀ * (hw w)⁻¹
        have hsw : s • w = w := by
          change (a * g₀ * (hw w)⁻¹) • w = w
          rw [mul_smul, mul_smul]
          have hinvw : (hw w)⁻¹ • w = x₀ := (inv_smul_eq_iff).mpr (hhw w).symm
          rw [hinvw]
          exact haw
        refine ⟨⟨s, hsw⟩, ?_⟩
        ext i; fin_cases i
        · change (a * g₀ * (hw w)⁻¹) • (hw w • x) = u'
          rw [mul_smul, mul_smul, inv_smul_smul, hg₀x]; exact hau
        · change (a * g₀ * (hw w)⁻¹) • (hw w • y) = v'
          rw [mul_smul, mul_smul, inv_smul_smul, hg₀y]; exact hav
    have horb_sub_T : ∀ w : V, w ∈ MulAction.orbit (Su ⊓ Sv : Subgroup H) w₀ → w ∈ T := by
      rintro w ⟨⟨a, hau, _⟩, rfl⟩
      refine hT u' hu'S ?_
      rw [mem_ballFinset, mem_vertexMetricBall]
      have h1 : G.edist (a.val w₀) u' = G.edist w₀ u' := by
        have hau' : a.val u' = u' := hau
        calc G.edist (a.val w₀) u' = G.edist (a.val w₀) (a.val u') := by rw [hau']
          _ = G.edist w₀ u' := a.val.edist_eq w₀ u'
      have h2 : G.edist w₀ u' = G.edist x₀ x := by
        change G.edist (g₀.val x₀) u' = G.edist x₀ x
        rw [← hg₀x]
        exact g₀.val.edist_eq x₀ x
      change G.edist (a.val w₀) u' ≤ (G.dist x₀ x : ℕ)
      rw [h1, h2, ← (hconn x₀ x).coe_dist_eq_edist]
    have hcard_Ow : ∀ w : V, w ∈ MulAction.orbit (Su ⊓ Sv : Subgroup H) w₀ →
        (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card =
          ((Su ⊓ Sv).subgroupOf Sw₀).index := by
      rintro w ⟨⟨a, hau, hav⟩, rfl⟩
      change (tupleOrbitFinset hΔ hconn H (a • w₀) ![hw (a • w₀) • x, hw (a • w₀) • y]).card = _
      have hmem0 : (![u', v'] : Fin 2 → V) ∈
          tupleOrbitFinset hΔ hconn H (a • w₀) ![hw (a • w₀) • x, hw (a • w₀) • y] :=
        (hmem_iff (a • w₀)).mpr ⟨⟨a, hau, hav⟩, rfl⟩
      have horb_eq : MulAction.orbit (MulAction.stabilizer H (a • w₀))
          ![hw (a • w₀) • x, hw (a • w₀) • y] =
          MulAction.orbit (MulAction.stabilizer H (a • w₀)) ![u', v'] := by
        rw [mem_tupleOrbitFinset] at hmem0
        exact (MulAction.orbit_eq_iff.mpr hmem0).symm
      have hcard1 :
          (tupleOrbitFinset hΔ hconn H (a • w₀) ![hw (a • w₀) • x, hw (a • w₀) • y]).card =
          (tupleOrbitFinset hΔ hconn H w₀ ![u', v']).card := by
        simp only [tupleOrbitFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, horb_eq]
        have himg : (fun z : Fin 2 → V ↦ a • z) ''
            MulAction.orbit (MulAction.stabilizer H w₀) ![u', v'] =
            MulAction.orbit (MulAction.stabilizer H (a • w₀)) ![u', v'] := by
          ext z
          constructor
          · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩
            refine ⟨⟨a * s * a⁻¹, ?_⟩, ?_⟩
            · change (a * s * a⁻¹) • (a • w₀) = a • w₀
              rw [mul_smul, mul_smul, inv_smul_smul]; exact congrArg (a • ·) hs
            · ext i; fin_cases i
              · change (a * s * a⁻¹) • u' = a • (s • u')
                rw [mul_smul, mul_smul]
                have : a⁻¹ • u' = u' := by
                  calc a⁻¹ • u' = a⁻¹ • (a • u') := by rw [hau]
                    _ = u' := inv_smul_smul a u'
                rw [this]
              · change (a * s * a⁻¹) • v' = a • (s • v')
                rw [mul_smul, mul_smul]
                have : a⁻¹ • v' = v' := by
                  calc a⁻¹ • v' = a⁻¹ • (a • v') := by rw [hav]
                    _ = v' := inv_smul_smul a v'
                rw [this]
          · rintro ⟨⟨s, hs⟩, rfl⟩
            refine ⟨(a⁻¹ * s * a) • ![u', v'], ⟨⟨a⁻¹ * s * a, ?_⟩, rfl⟩, ?_⟩
            · change (a⁻¹ * s * a) • w₀ = w₀
              rw [mul_smul, mul_smul]
              have h1 : s • (a • w₀) = a • w₀ := hs
              rw [h1, inv_smul_smul]
            · ext i; fin_cases i
              · change a • ((a⁻¹ * s * a) • u') = s • u'
                rw [mul_smul, mul_smul, hau, smul_inv_smul]
              · change a • ((a⁻¹ * s * a) • v') = s • v'
                rw [mul_smul, mul_smul, hav, smul_inv_smul]
        rw [← himg, Set.ncard_image_of_injective _ (MulAction.injective a)]
      rw [hcard1]
      have hstab : MulAction.stabilizer Sw₀ (![u', v'] : Fin 2 → V) = (Su ⊓ Sv).subgroupOf Sw₀ := by
        ext s
        constructor
        · intro hs
          exact ⟨congrFun hs 0, congrFun hs 1⟩
        · rintro ⟨hsu, hsv⟩
          ext i; fin_cases i
          · exact hsu
          · exact hsv
      let e := MulAction.orbitEquivQuotientStabilizer Sw₀ (![u', v'] : Fin 2 → V)
      rw [tupleOrbitFinset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        ← Nat.card_coe_set_eq, Nat.card_congr e, hstab]
      rfl
    have hfinW : (MulAction.orbit (Su ⊓ Sv : Subgroup H) w₀).Finite :=
      T.finite_toSet.subset horb_sub_T
    have hfilt_eq : T.filter (fun w ↦ (![u', v'] : Fin 2 → V) ∈
          tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]) = hfinW.toFinset := by
      ext w
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hmem_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨horb_sub_T w h, h⟩⟩
    have hcardW : hfinW.toFinset.card = ((Sv ⊓ Sw₀).subgroupOf (Su ⊓ Sv)).index := by
      have hstab : MulAction.stabilizer (Su ⊓ Sv : Subgroup H) w₀ =
          (Sv ⊓ Sw₀).subgroupOf (Su ⊓ Sv) := by
        ext s
        simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
        exact ⟨fun h ↦ ⟨s.property.2, h⟩, fun h ↦ h.2⟩
      let e := MulAction.orbitEquivQuotientStabilizer (Su ⊓ Sv : Subgroup H) w₀
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, ← Nat.card_coe_set_eq,
        Nat.card_congr e, hstab]
      rfl
    rw [← Finset.sum_filter, hfilt_eq]
    have hsum_const : ∑ w ∈ hfinW.toFinset,
        ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)⁻¹ =
        (hfinW.toFinset.card : ℝ) * (((Su ⊓ Sv).subgroupOf Sw₀).index : ℝ)⁻¹ := by
      calc ∑ w ∈ hfinW.toFinset,
              ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)⁻¹
          = ∑ _ ∈ hfinW.toFinset, (((Su ⊓ Sv).subgroupOf Sw₀).index : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun w hw' ↦ by rw [hcard_Ow w (hfinW.mem_toFinset.mp hw')]
        _ = (hfinW.toFinset.card : ℝ) * (((Su ⊓ Sv).subgroupOf Sw₀).index : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_const, hcardW]
    have hku_orb : stabilizerOrbitCard H u' (ku u' • y) = (Sv.subgroupOf Su).index := by
      have hsame : stabilizerOrbitCard H u' (ku u' • y) = stabilizerOrbitCard H u' v' := by
        unfold stabilizerOrbitCard
        have : MulAction.orbit (MulAction.stabilizer H u') (ku u' • y) =
            MulAction.orbit (MulAction.stabilizer H u') v' :=
          (MulAction.orbit_eq_iff.mpr ⟨⟨r, hr⟩, hrv⟩).symm
        rw [this]
      rw [hsame, stabilizerOrbitCard_eq_index hΔ hconn H u' v']
    rw [hku_orb]
    have hidx_eq : (Sv.subgroupOf Su).index * ((Sv ⊓ Sw₀).subgroupOf (Su ⊓ Sv)).index =
        ((Su ⊓ Sv).subgroupOf Sw₀).index := by
      calc (Sv.subgroupOf Su).index * ((Sv ⊓ Sw₀).subgroupOf (Su ⊓ Sv)).index
          = ((Sv ⊓ Sw₀).subgroupOf Su).index := (index_subgroupOf_inf_mul Su Sv Sw₀).symm
        _ = ((Sw₀ ⊓ Sv).subgroupOf Su).index := by rw [inf_comm Sv Sw₀]
        _ = (Sw₀.subgroupOf Su).index * ((Sw₀ ⊓ Sv).subgroupOf (Su ⊓ Sw₀)).index :=
            index_subgroupOf_inf_mul Su Sw₀ Sv
        _ = (Su.subgroupOf Sw₀).index * ((Su ⊓ Sv).subgroupOf (Sw₀ ⊓ Su)).index := by
            have huw : (Sw₀.subgroupOf Su).index = (Su.subgroupOf Sw₀).index := by
              rw [← stabilizerOrbitCard_eq_index hΔ hconn H u' w₀,
                ← stabilizerOrbitCard_eq_index hΔ hconn H w₀ u']
              exact hunim u' w₀
            rw [huw, index_inf_comm_subgroupOf Su Sw₀ Sv]
        _ = ((Su ⊓ Sv).subgroupOf Sw₀).index := (index_subgroupOf_inf_mul Sw₀ Su Sv).symm
    have hpos_den : (((Su ⊓ Sv).subgroupOf Sw₀).index : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (index_stabilizer_inf_pos hΔ hconn H w₀ u' v').ne'
    have hpos_sv : ((Sv.subgroupOf Su).index : ℝ) ≠ 0 := by
      rw [← hku_orb]
      exact Nat.cast_ne_zero.mpr (stabilizerOrbitCard_pos hΔ hconn H u' (ku u' • y)).ne'
    have hidxR : ((Sv.subgroupOf Su).index : ℝ) * (((Sv ⊓ Sw₀).subgroupOf (Su ⊓ Sv)).index : ℝ) =
        (((Su ⊓ Sv).subgroupOf Sw₀).index : ℝ) := by exact_mod_cast hidx_eq
    field_simp [hpos_den, hpos_sv]
    linarith
  rw [hLHS, Finset.sum_congr rfl fun p hp ↦ by rw [hweight p hp]]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ (Prod.mk.inj h).2), Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [div_eq_mul_inv]
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

end MassTransportAndAveraging

end SimpleGraph
