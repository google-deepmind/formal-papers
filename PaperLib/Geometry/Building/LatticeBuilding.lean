module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bruhat–Tits Lattice Buildings: Full-Rank Lattices, Homothety Vertices, and Adjacency

Let `𝒪` be a commutative ring, let `K` be a commutative `𝒪`-algebra (specializing to an integral
domain `𝒪` with fraction field `K`), and let `n : ℕ`. This module constructs the lattice-theoretic
vertex and incidence model of the Bruhat–Tits building of `GL (Fin n) K`:

1. **Standard and full-rank free `𝒪`-lattices** (`BruhatTits.stdSubmodule`,
   `BruhatTits.FullRankLattice`, `BruhatTits.stdLattice`): realizes `𝒪^n ⊆ K^n`, proves its
   coordinate-basis span identity, equips `FullRankLattice 𝒪 K n` with its transitive
   `GL (Fin n) K`-action, characterizes the stabilizer of `stdLattice 𝒪 K n` via integral matrix
   entries and via `GL (Fin n) 𝒪`, and deduces conjugacy of all lattice stabilizers in
   `GL (Fin n) K`.
2. **Homothety classes and Bruhat–Tits vertices** (`BruhatTits.Homothetic`,
   `BruhatTits.homotheticSetoid`, `BruhatTits.LatticeVertex`, `BruhatTits.LatticeVertex.mk`):
   passes modulo `Kˣ`-scalar matrices to the vertex set of `PGL_n(K)` with its transitive
   `GL (Fin n) K`-action and subgroup stabilizer conjugacy.
3. **Uniformizer `π`-adjacency and vertex graph** (`BruhatTits.IsAdjacent`,
   `BruhatTits.vertexGraph`): proves `GL (Fin n) K`-invariance, symmetry whenever
   `algebraMap 𝒪 K π` is a unit in `K` (in particular, nonzero in a field `K`), equivalence with
   strict sandwiched inclusions `π • L₁ < L₂ < L₁`, and `[Nontrivial]` positive and negative
   witnesses over `(ℤ, ℚ)` at `n = 2`, `π = 2`.

## Main declarations

* `BruhatTits.stdSubmodule`, `BruhatTits.FullRankLattice`, `BruhatTits.stdLattice`: standard free
  `𝒪`-submodule `𝒪^n`, full-rank `𝒪`-lattices in `K^n`, and the standard full-rank lattice.
* `BruhatTits.stdSubmodule_eq_span`, `BruhatTits.instMulActionGLFullRankLattice`,
  `BruhatTits.instIsPretransitiveGLFullRankLattice`: basis-span identity and transitive
  `GL (Fin n) K`-action.
* `BruhatTits.smul_stdLattice_le_stdLattice_iff`, `BruhatTits.mem_stabilizer_stdLattice_iff`,
  `BruhatTits.mem_stabilizer_stdLattice_iff_exists_gl`, `BruhatTits.stabilizer_conj`: integral
  matrix and `GL (Fin n) 𝒪` characterizations of the standard lattice stabilizer, and conjugacy of
  full-rank lattice stabilizers.
* `BruhatTits.Homothetic`, `BruhatTits.homotheticSetoid`, `BruhatTits.LatticeVertex`,
  `BruhatTits.LatticeVertex.mk`, `BruhatTits.stabilizer_vertex_smul`,
  `BruhatTits.stabilizer_vertex_smul_subtype`: homothety quotient, transitive `GL (Fin n) K`-action,
  and subgroup stabilizer conjugacy.
* `BruhatTits.IsAdjacent`, `BruhatTits.isAdjacent_smul_iff`, `BruhatTits.IsAdjacent.symm`,
  `BruhatTits.isAdjacent_iff_lt`, `BruhatTits.vertexGraph`: `π`-adjacency, symmetry, strict
  inclusions, and the bundled `SimpleGraph`.
* `BruhatTits.instNontrivialLatticeVertexIntRatTwo`,
  `BruhatTits.isAdjacent_two_stdLattice_diagTwoOne`,
  `BruhatTits.not_isAdjacent_two_stdLattice_diagFourOne`: `[Nontrivial]` separation witnesses over
  `(ℤ, ℚ)` at `n = 2`, `π = 2`.

## References

* Matthew Stover, *Algebraic fundamental groups of fake projective planes*, arXiv:2205.13991
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix
open scoped Pointwise

namespace BruhatTits

/-! ### 1. Standard and full-rank free `𝒪`-lattices -/

section FullRankLattice

variable (𝒪 K : Type*) [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] (n : ℕ)

/-- The standard free `𝒪`-submodule `𝒪^n ⊆ K^n`, consisting of all vectors `v : Fin n → K` whose
coordinates lie in `Set.range (algebraMap 𝒪 K)`. -/
def stdSubmodule : Submodule 𝒪 (Fin n → K) where
  carrier := {v | ∀ i, v i ∈ Set.range (algebraMap 𝒪 K)}
  add_mem' {u v} hu hv i := by
    rcases hu i with ⟨a, ha⟩
    rcases hv i with ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
  zero_mem' _ := ⟨0, map_zero _⟩
  smul_mem' r v hv i := by
    rcases hv i with ⟨a, ha⟩
    exact ⟨r * a, by rw [Pi.smul_apply, Algebra.smul_def, map_mul, ha]⟩

variable {𝒪 K n}

theorem stdSubmodule_def :
    (stdSubmodule 𝒪 K n : Set (Fin n → K)) = {v | ∀ i, v i ∈ Set.range (algebraMap 𝒪 K)} := rfl

@[simp, grind =]
theorem mem_stdSubmodule_iff {v : Fin n → K} :
    v ∈ stdSubmodule 𝒪 K n ↔ ∀ i, v i ∈ Set.range (algebraMap 𝒪 K) := Iff.rfl

theorem single_one_mem_stdSubmodule (i : Fin n) :
    Pi.single i (1 : K) ∈ stdSubmodule 𝒪 K n := by
  intro j
  by_cases h : j = i
  · subst h; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Pi.single_eq_of_ne h]⟩

/-- The standard `𝒪`-submodule `stdSubmodule 𝒪 K n` equals the `𝒪`-span of the standard coordinate
basis vectors `Pi.single i (1 : K)`. -/
theorem stdSubmodule_eq_span :
    stdSubmodule 𝒪 K n = Submodule.span 𝒪 (Set.range fun i : Fin n ↦ Pi.single i (1 : K)) := by
  apply le_antisymm
  · intro v hv
    choose a ha using hv
    have hv_sum : v = ∑ i : Fin n, a i • Pi.single i (1 : K) := by
      ext j
      simp [Algebra.smul_def, Pi.single_apply, ha j]
    rw [hv_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (a i) (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact single_one_mem_stdSubmodule i

variable (𝒪 K n) in
/-- A **full-rank free `𝒪`-lattice** in `Fin n → K` is an `𝒪`-submodule obtained from
`stdSubmodule 𝒪 K n` by applying an invertible matrix `g : GL (Fin n) K`. -/
structure FullRankLattice : Type _ where
  /-- The underlying `𝒪`-submodule of `Fin n → K`. -/
  toSubmodule : Submodule 𝒪 (Fin n → K)
  /-- Witness that `toSubmodule` is a `GL (Fin n) K`-translate of `stdSubmodule 𝒪 K n`. -/
  exists_gl' : ∃ g : GL (Fin n) K,
    toSubmodule = (stdSubmodule 𝒪 K n).map
      ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪)

/-- Underlying `𝒪`-submodule coercion for `FullRankLattice 𝒪 K n`. -/
instance instCoeOutFullRankLatticeSubmodule :
    CoeOut (FullRankLattice 𝒪 K n) (Submodule 𝒪 (Fin n → K)) where
  coe := FullRankLattice.toSubmodule

/-- Vector-membership `SetLike` structure on `FullRankLattice 𝒪 K n` (inducing its inclusion
`PartialOrder`). -/
instance instSetLikeFullRankLattice : SetLike (FullRankLattice 𝒪 K n) (Fin n → K) where
  coe L := (L.toSubmodule : Set (Fin n → K))
  coe_injective L₁ L₂ h := by
    cases L₁
    cases L₂
    congr
    exact SetLike.coe_injective h

@[ext]
theorem FullRankLattice.ext {L₁ L₂ : FullRankLattice 𝒪 K n} (h : ∀ v, v ∈ L₁ ↔ v ∈ L₂) :
    L₁ = L₂ :=
  SetLike.ext h

theorem FullRankLattice.toSubmodule_injective :
    Function.Injective
      (FullRankLattice.toSubmodule : FullRankLattice 𝒪 K n → Submodule 𝒪 (Fin n → K)) :=
  fun _ _ h ↦ FullRankLattice.ext fun v ↦ SetLike.ext_iff.1 h v

/-- Inclusion partial order on `FullRankLattice 𝒪 K n`, lifted from `Submodule 𝒪 (Fin n → K)`. -/
instance instPartialOrderFullRankLattice : PartialOrder (FullRankLattice 𝒪 K n) :=
  PartialOrder.lift FullRankLattice.toSubmodule FullRankLattice.toSubmodule_injective

@[simp, grind =]
theorem FullRankLattice.mem_toSubmodule_iff {L : FullRankLattice 𝒪 K n} {v : Fin n → K} :
    v ∈ L.toSubmodule ↔ v ∈ L := Iff.rfl

@[simp, grind =]
theorem FullRankLattice.toSubmodule_le_iff {L₁ L₂ : FullRankLattice 𝒪 K n} :
    L₁.toSubmodule ≤ L₂.toSubmodule ↔ L₁ ≤ L₂ := Iff.rfl

@[simp, grind =]
theorem FullRankLattice.toSubmodule_lt_iff {L₁ L₂ : FullRankLattice 𝒪 K n} :
    L₁.toSubmodule < L₂.toSubmodule ↔ L₁ < L₂ := Iff.rfl

variable (𝒪 K n) in
/-- The **standard full-rank `𝒪`-lattice** `𝒪^n ⊆ K^n`. -/
def stdLattice : FullRankLattice 𝒪 K n :=
  ⟨stdSubmodule 𝒪 K n, ⟨1, by
    have hid :
        (Matrix.mulVecLin ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪 =
          LinearMap.id := by
      ext v i; simp
    rw [hid, Submodule.map_id]⟩⟩

@[simp]
theorem toSubmodule_stdLattice :
    (stdLattice 𝒪 K n).toSubmodule = stdSubmodule 𝒪 K n := rfl

@[simp, grind =]
theorem mem_stdLattice_iff {v : Fin n → K} :
    v ∈ stdLattice 𝒪 K n ↔ ∀ i, v i ∈ Set.range (algebraMap 𝒪 K) := Iff.rfl

private theorem mulVecLin_restrictScalars_mul (g₁ g₂ : GL (Fin n) K) :
    (Matrix.mulVecLin ((g₁ * g₂ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪 =
      ((Matrix.mulVecLin (g₁ : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪).comp
        ((Matrix.mulVecLin (g₂ : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) := by
  ext v i
  simp

/-- Canonical left action of `GL (Fin n) K` on `FullRankLattice 𝒪 K n` by matrix-vector
multiplication. -/
instance instMulActionGLFullRankLattice : MulAction (GL (Fin n) K) (FullRankLattice 𝒪 K n) where
  smul g L :=
    ⟨L.toSubmodule.map ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪), by
      rcases L.exists_gl' with ⟨h, hL⟩
      exact ⟨g * h, by rw [hL, ← Submodule.map_comp, ← mulVecLin_restrictScalars_mul]⟩⟩
  one_smul L := by
    apply FullRankLattice.toSubmodule_injective
    change L.toSubmodule.map _ = L.toSubmodule
    have hid :
        (Matrix.mulVecLin ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪 =
          LinearMap.id := by
      ext v i; simp
    rw [hid, Submodule.map_id]
  mul_smul g₁ g₂ L := by
    apply FullRankLattice.toSubmodule_injective
    change L.toSubmodule.map _ = (L.toSubmodule.map _).map _
    rw [← Submodule.map_comp, mulVecLin_restrictScalars_mul]

theorem toSubmodule_smul_fullRankLattice (g : GL (Fin n) K) (L : FullRankLattice 𝒪 K n) :
    (g • L).toSubmodule =
      L.toSubmodule.map ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) := rfl

theorem mem_smul_fullRankLattice_iff_exists {g : GL (Fin n) K} {L : FullRankLattice 𝒪 K n}
    {v : Fin n → K} :
    v ∈ g • L ↔ ∃ u ∈ L, (g : Matrix (Fin n) (Fin n) K) *ᵥ u = v := by
  rw [← FullRankLattice.mem_toSubmodule_iff, toSubmodule_smul_fullRankLattice, Submodule.mem_map]
  rfl

@[simp, grind =]
theorem mem_smul_fullRankLattice_iff {g : GL (Fin n) K} {L : FullRankLattice 𝒪 K n}
    {v : Fin n → K} :
    v ∈ g • L ↔ (g⁻¹ : GL (Fin n) K).val *ᵥ v ∈ L := by
  rw [mem_smul_fullRankLattice_iff_exists]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [Matrix.mulVec_mulVec] using hu
  · intro hv
    exact ⟨(g⁻¹ : GL (Fin n) K).val *ᵥ v, hv, by simp [Matrix.mulVec_mulVec]⟩

theorem exists_smul_stdLattice (L : FullRankLattice 𝒪 K n) :
    ∃ g : GL (Fin n) K, g • stdLattice 𝒪 K n = L := by
  rcases L.exists_gl' with ⟨g, hg⟩
  exact ⟨g, FullRankLattice.toSubmodule_injective hg.symm⟩

/-- `GL (Fin n) K` acts transitively on `FullRankLattice 𝒪 K n`. -/
instance instIsPretransitiveGLFullRankLattice :
    MulAction.IsPretransitive (GL (Fin n) K) (FullRankLattice 𝒪 K n) where
  exists_smul_eq L₁ L₂ := by
    rcases exists_smul_stdLattice L₁ with ⟨g₁, rfl⟩
    rcases exists_smul_stdLattice L₂ with ⟨g₂, rfl⟩
    exact ⟨g₂ * g₁⁻¹, by rw [mul_smul, inv_smul_smul]⟩

@[simp]
theorem smul_fullRankLattice_le_iff (g : GL (Fin n) K) {L₁ L₂ : FullRankLattice 𝒪 K n} :
    g • L₁ ≤ g • L₂ ↔ L₁ ≤ L₂ := by
  constructor
  · intro h v hv
    rw [FullRankLattice.mem_toSubmodule_iff] at hv ⊢
    have hv' : (g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ (g • L₁).toSubmodule := by
      rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff]
      simpa [Matrix.mulVec_mulVec] using hv
    have hv'' := h hv'
    rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff] at hv''
    simpa [Matrix.mulVec_mulVec] using hv''
  · intro h v hv
    rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff] at hv ⊢
    exact h hv

@[simp]
theorem smul_fullRankLattice_lt_iff (g : GL (Fin n) K) {L₁ L₂ : FullRankLattice 𝒪 K n} :
    g • L₁ < g • L₂ ↔ L₁ < L₂ :=
  lt_iff_lt_of_le_iff_le' (smul_fullRankLattice_le_iff g) (smul_fullRankLattice_le_iff g)

theorem smul_toSubmodule_eq (g : GL (Fin n) K) (r : 𝒪) (L : FullRankLattice 𝒪 K n) :
    r • (g • L).toSubmodule =
      (r • L.toSubmodule).map
        ((Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) K)).restrictScalars 𝒪) := by
  ext v
  rw [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [toSubmodule_smul_fullRankLattice, Submodule.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩
    refine ⟨r • u, Submodule.smul_mem_pointwise_smul u r L.toSubmodule hu, ?_⟩
    ext i
    simp [Algebra.smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  · rintro ⟨w, hw, rfl⟩
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    rcases hw with ⟨u, hu, rfl⟩
    refine ⟨(g : Matrix (Fin n) (Fin n) K) *ᵥ u, ?_, ?_⟩
    · rw [toSubmodule_smul_fullRankLattice, Submodule.mem_map]
      exact ⟨u, hu, rfl⟩
    · ext i
      simp [Algebra.smul_def, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- For `g : GL (Fin n) K`, `g • stdLattice 𝒪 K n ≤ stdLattice 𝒪 K n` holds if and only if every
entry of `g` lies in `Set.range (algebraMap 𝒪 K)`. -/
theorem smul_stdLattice_le_stdLattice_iff {g : GL (Fin n) K} :
    g • stdLattice 𝒪 K n ≤ stdLattice 𝒪 K n ↔
      ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap 𝒪 K) := by
  rw [← FullRankLattice.toSubmodule_le_iff, toSubmodule_smul_fullRankLattice,
    toSubmodule_stdLattice, Submodule.map_le_iff_le_comap, stdSubmodule_eq_span,
    Submodule.span_le, ← stdSubmodule_eq_span]
  constructor
  · intro h i j
    have hj : (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j (1 : K) ∈ stdSubmodule 𝒪 K n :=
      h ⟨j, rfl⟩
    simpa [Matrix.mulVec_single_one] using hj i
  · rintro h _ ⟨j, rfl⟩
    change (g : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j (1 : K) ∈ stdSubmodule 𝒪 K n
    intro i
    simpa [Matrix.mulVec_single_one] using h i j

/-- Entrywise integral characterization of the stabilizer of `stdLattice 𝒪 K n` in
`GL (Fin n) K`. -/
theorem mem_stabilizer_stdLattice_iff {g : GL (Fin n) K} :
    g ∈ MulAction.stabilizer (GL (Fin n) K) (stdLattice 𝒪 K n) ↔
      (∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap 𝒪 K)) ∧
        (∀ i j, (g⁻¹ : GL (Fin n) K).val i j ∈ Set.range (algebraMap 𝒪 K)) := by
  rw [MulAction.mem_stabilizer_iff, le_antisymm_iff, smul_stdLattice_le_stdLattice_iff]
  have hinv :
      stdLattice 𝒪 K n ≤ g • stdLattice 𝒪 K n ↔ g⁻¹ • stdLattice 𝒪 K n ≤ stdLattice 𝒪 K n := by
    rw [← smul_fullRankLattice_le_iff g⁻¹, inv_smul_smul]
  rw [hinv, smul_stdLattice_le_stdLattice_iff]

/-- When `algebraMap 𝒪 K` is injective (`[FaithfulSMul 𝒪 K]`), the stabilizer of `stdLattice 𝒪 K n`
in `GL (Fin n) K` is precisely the image of `GL (Fin n) 𝒪` under `GeneralLinearGroup.map`. -/
theorem mem_stabilizer_stdLattice_iff_exists_gl [FaithfulSMul 𝒪 K] {g : GL (Fin n) K} :
    g ∈ MulAction.stabilizer (GL (Fin n) K) (stdLattice 𝒪 K n) ↔
      ∃ u : GL (Fin n) 𝒪, GeneralLinearGroup.map (algebraMap 𝒪 K) u = g := by
  rw [mem_stabilizer_stdLattice_iff]
  constructor
  · rintro ⟨hg, hginv⟩
    choose A hA using fun i j ↦ hg i j
    choose B hB using fun i j ↦ hginv i j
    have hinj := FaithfulSMul.algebraMap_injective 𝒪 K
    have hAB : Matrix.of A * Matrix.of B = 1 := by
      ext i j
      apply hinj
      have hmul : ((g : Matrix (Fin n) (Fin n) K) * (g⁻¹ : GL (Fin n) K).val) i j =
          (1 : Matrix (Fin n) (Fin n) K) i j := by
        rw [Units.mul_inv]
      simpa [Matrix.mul_apply, hA, hB, Matrix.one_apply, apply_ite (algebraMap 𝒪 K)] using hmul
    have hBA : Matrix.of B * Matrix.of A = 1 := by
      ext i j
      apply hinj
      have hmul : ((g⁻¹ : GL (Fin n) K).val * (g : Matrix (Fin n) (Fin n) K)) i j =
          (1 : Matrix (Fin n) (Fin n) K) i j := by
        rw [Units.inv_mul]
      simpa [Matrix.mul_apply, hA, hB, Matrix.one_apply, apply_ite (algebraMap 𝒪 K)] using hmul
    refine ⟨⟨Matrix.of A, Matrix.of B, hAB, hBA⟩, ?_⟩
    ext i j
    exact hA i j
  · rintro ⟨u, rfl⟩
    refine ⟨fun i j ↦ ⟨u i j, rfl⟩, fun i j ↦ ⟨(u⁻¹ : GL (Fin n) 𝒪) i j, ?_⟩⟩
    rw [← map_inv]
    rfl

/-- Fraction-ring specialization of `mem_stabilizer_stdLattice_iff_exists_gl` over an integral
domain `𝒪` with fraction field `K`. -/
theorem mem_stabilizer_stdLattice_iff_exists_gl_fractionRing
    {𝒪₀ K₀ : Type*} [CommRing 𝒪₀] [Field K₀] [Algebra 𝒪₀ K₀]
    [IsFractionRing 𝒪₀ K₀] {g : GL (Fin n) K₀} :
    g ∈ MulAction.stabilizer (GL (Fin n) K₀) (stdLattice 𝒪₀ K₀ n) ↔
      ∃ u : GL (Fin n) 𝒪₀, GeneralLinearGroup.map (algebraMap 𝒪₀ K₀) u = g := by
  have : FaithfulSMul 𝒪₀ K₀ :=
    (faithfulSMul_iff_algebraMap_injective 𝒪₀ K₀).2 (IsFractionRing.injective 𝒪₀ K₀)
  exact mem_stabilizer_stdLattice_iff_exists_gl

/-- The stabilizers of any two full-rank `𝒪`-lattices in `GL (Fin n) K` are conjugate. -/
theorem stabilizer_conj (L₁ L₂ : FullRankLattice 𝒪 K n) :
    ∃ g : GL (Fin n) K,
      MulAction.stabilizer (GL (Fin n) K) L₂ =
        (MulAction.stabilizer (GL (Fin n) K) L₁).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) L₁ L₂
  exact ⟨g, MulAction.stabilizer_smul_eq_stabilizer_map_conj g L₁⟩

end FullRankLattice

/-! ### 2. Homothety classes and Bruhat–Tits lattice vertices -/

section LatticeVertex

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

/-- Two full-rank `𝒪`-lattices are **homothetic** if one is carried to the other by a `Kˣ`-scalar
matrix in `GL (Fin n) K`. -/
def Homothetic (L₁ L₂ : FullRankLattice 𝒪 K n) : Prop :=
  ∃ c : Kˣ, GeneralLinearGroup.scalar (Fin n) c • L₁ = L₂

theorem homothetic_def (L₁ L₂ : FullRankLattice 𝒪 K n) :
    Homothetic L₁ L₂ = ∃ c : Kˣ, GeneralLinearGroup.scalar (Fin n) c • L₁ = L₂ := rfl

private theorem diagonal_const_mulVec (x : K) (v : Fin n → K) :
    (Matrix.diagonal fun _ : Fin n ↦ x) *ᵥ v = x • v := by
  ext i
  simp [Matrix.mulVec_diagonal]

@[grind =]
theorem mem_scalar_smul_fullRankLattice_iff {c : Kˣ} {L : FullRankLattice 𝒪 K n} {v : Fin n → K} :
    v ∈ GeneralLinearGroup.scalar (Fin n) c • L ↔ (↑c⁻¹ : K) • v ∈ L := by
  rw [mem_smul_fullRankLattice_iff, ← map_inv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    diagonal_const_mulVec]

theorem Homothetic.refl (L : FullRankLattice 𝒪 K n) : Homothetic L L :=
  ⟨1, by rw [map_one, one_smul]⟩

theorem Homothetic.symm {L₁ L₂ : FullRankLattice 𝒪 K n} (h : Homothetic L₁ L₂) :
    Homothetic L₂ L₁ := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩

theorem Homothetic.trans {L₁ L₂ L₃ : FullRankLattice 𝒪 K n} (h₁₂ : Homothetic L₁ L₂)
    (h₂₃ : Homothetic L₂ L₃) : Homothetic L₁ L₃ := by
  rcases h₁₂ with ⟨c₁, rfl⟩
  rcases h₂₃ with ⟨c₂, rfl⟩
  exact ⟨c₂ * c₁, by rw [map_mul, mul_smul]⟩

/-- `Homothetic` is an equivalence relation on `FullRankLattice 𝒪 K n`. -/
theorem homothetic_equivalence : Equivalence (Homothetic (𝒪 := 𝒪) (K := K) (n := n)) :=
  ⟨Homothetic.refl, Homothetic.symm, Homothetic.trans⟩

@[simp]
theorem homothetic_smul_iff (g : GL (Fin n) K) {L₁ L₂ : FullRankLattice 𝒪 K n} :
    Homothetic (g • L₁) (g • L₂) ↔ Homothetic L₁ L₂ := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' : g • (GeneralLinearGroup.scalar (Fin n) c • L₁) = g • L₂ := by
      rw [← mul_smul, ← GeneralLinearGroup.scalar_commute, mul_smul, hc]
    exact MulAction.injective g hc'
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [← mul_smul, GeneralLinearGroup.scalar_commute, mul_smul]⟩

variable (𝒪 K n) in
/-- The homothety `Setoid` on `FullRankLattice 𝒪 K n`. -/
def homotheticSetoid : Setoid (FullRankLattice 𝒪 K n) where
  r := Homothetic
  iseqv := homothetic_equivalence

@[simp, grind =]
theorem homotheticSetoid_rel_iff {L₁ L₂ : FullRankLattice 𝒪 K n} :
    homotheticSetoid 𝒪 K n L₁ L₂ ↔ Homothetic L₁ L₂ := Iff.rfl

variable (𝒪 K n) in
/-- A **vertex of the Bruhat–Tits lattice building** of `PGL_n(K)` is a `Kˣ`-homothety class of
full-rank free `𝒪`-lattices in `Fin n → K`. -/
def LatticeVertex : Type _ :=
  Quotient (homotheticSetoid 𝒪 K n)

/-- Quotient projection sending a full-rank lattice `L` to its homothety vertex `[L]`. -/
def LatticeVertex.mk (L : FullRankLattice 𝒪 K n) : LatticeVertex 𝒪 K n :=
  Quotient.mk (homotheticSetoid 𝒪 K n) L

theorem LatticeVertex.mk_surjective :
    Function.Surjective (LatticeVertex.mk : FullRankLattice 𝒪 K n → LatticeVertex 𝒪 K n) :=
  Quotient.mk_surjective

@[simp, grind =]
theorem LatticeVertex.mk_eq_mk_iff {L₁ L₂ : FullRankLattice 𝒪 K n} :
    LatticeVertex.mk L₁ = LatticeVertex.mk L₂ ↔ Homothetic L₁ L₂ :=
  Quotient.eq

@[simp]
theorem LatticeVertex.mk_scalar_smul (c : Kˣ) (L : FullRankLattice 𝒪 K n) :
    LatticeVertex.mk (GeneralLinearGroup.scalar (Fin n) c • L) = LatticeVertex.mk L :=
  Quotient.sound ⟨c⁻¹, by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]⟩

/-- Descended `GL (Fin n) K`-action on `LatticeVertex 𝒪 K n`. -/
instance instMulActionGLLatticeVertex : MulAction (GL (Fin n) K) (LatticeVertex 𝒪 K n) where
  smul g := Quotient.map' (g • ·) fun _ _ h ↦ (homothetic_smul_iff g).2 h
  one_smul v := Quotient.inductionOn v fun L ↦ congrArg LatticeVertex.mk (one_smul _ L)
  mul_smul g₁ g₂ v := Quotient.inductionOn v fun L ↦ congrArg LatticeVertex.mk (mul_smul g₁ g₂ L)

@[simp, grind =]
theorem LatticeVertex.smul_mk (g : GL (Fin n) K) (L : FullRankLattice 𝒪 K n) :
    g • LatticeVertex.mk L = LatticeVertex.mk (g • L) := rfl

/-- `GL (Fin n) K` acts transitively on `LatticeVertex 𝒪 K n`. -/
instance instIsPretransitiveGLLatticeVertex :
    MulAction.IsPretransitive (GL (Fin n) K) (LatticeVertex 𝒪 K n) where
  exists_smul_eq v₁ v₂ := by
    obtain ⟨L₁, rfl⟩ := LatticeVertex.mk_surjective v₁
    obtain ⟨L₂, rfl⟩ := LatticeVertex.mk_surjective v₂
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) L₁ L₂
    exact ⟨g, rfl⟩

/-- For any subgroup `G ≤ GL (Fin n) K`, any `g ∈ G` conjugates the stabilizer of `v` in `G` to the
stabilizer of `g • v` in `G`. -/
theorem stabilizer_vertex_smul (G : Subgroup (GL (Fin n) K)) (g : G) (v : LatticeVertex 𝒪 K n) :
    MulAction.stabilizer G (g • v) =
      (MulAction.stabilizer G v).map (MulAut.conj g).toMonoidHom :=
  MulAction.stabilizer_smul_eq_stabilizer_map_conj g v

/-- Embedded in `GL (Fin n) K`, any `g ∈ G` conjugates `(MulAction.stabilizer G v).map G.subtype` to
`(MulAction.stabilizer G (g • v)).map G.subtype`. -/
theorem stabilizer_vertex_smul_subtype (G : Subgroup (GL (Fin n) K)) {g : GL (Fin n) K}
    (hg : g ∈ G) (v : LatticeVertex 𝒪 K n) :
    (MulAction.stabilizer G (g • v)).map G.subtype =
      ((MulAction.stabilizer G v).map G.subtype).map (MulAut.conj g).toMonoidHom := by
  have h := congrArg (Subgroup.map G.subtype) (stabilizer_vertex_smul G ⟨g, hg⟩ v)
  change (MulAction.stabilizer G (g • v)).map G.subtype = _ at h
  rw [h, Subgroup.map_map, Subgroup.map_map]
  rfl

end LatticeVertex

/-! ### 3. Uniformizer `π`-adjacency and the Bruhat–Tits vertex graph -/

section Adjacency

variable {𝒪 K : Type*} [CommRing 𝒪] [CommRing K] [Algebra 𝒪 K] {n : ℕ}

/-- Two Bruhat–Tits vertices `v₁, v₂ : LatticeVertex 𝒪 K n` are **`π`-adjacent** if `v₁ ≠ v₂` and
there exist representatives `L₁ ∈ v₁`, `L₂ ∈ v₂` such that `π • L₁ ≤ L₂ ≤ L₁`. -/
def IsAdjacent (π : 𝒪) (v₁ v₂ : LatticeVertex 𝒪 K n) : Prop :=
  v₁ ≠ v₂ ∧ ∃ L₁ L₂ : FullRankLattice 𝒪 K n,
    LatticeVertex.mk L₁ = v₁ ∧ LatticeVertex.mk L₂ = v₂ ∧
      π • L₁.toSubmodule ≤ L₂.toSubmodule ∧ L₂.toSubmodule ≤ L₁.toSubmodule

theorem isAdjacent_def (π : 𝒪) (v₁ v₂ : LatticeVertex 𝒪 K n) :
    IsAdjacent π v₁ v₂ =
      (v₁ ≠ v₂ ∧ ∃ L₁ L₂ : FullRankLattice 𝒪 K n,
        LatticeVertex.mk L₁ = v₁ ∧ LatticeVertex.mk L₂ = v₂ ∧
          π • L₁.toSubmodule ≤ L₂.toSubmodule ∧ L₂.toSubmodule ≤ L₁.toSubmodule) := rfl

theorem IsAdjacent.ne {π : 𝒪} {v₁ v₂ : LatticeVertex 𝒪 K n} (h : IsAdjacent π v₁ v₂) :
    v₁ ≠ v₂ := h.1

@[simp]
theorem not_isAdjacent_self (π : 𝒪) (v : LatticeVertex 𝒪 K n) : ¬ IsAdjacent π v v :=
  fun h ↦ h.ne rfl

/-- `π`-adjacency on `LatticeVertex 𝒪 K n` is `GL (Fin n) K`-invariant. -/
@[simp]
theorem isAdjacent_smul_iff (π : 𝒪) (g : GL (Fin n) K) {v₁ v₂ : LatticeVertex 𝒪 K n} :
    IsAdjacent π (g • v₁) (g • v₂) ↔ IsAdjacent π v₁ v₂ := by
  have forward : ∀ {G : GL (Fin n) K} {x₁ x₂ : LatticeVertex 𝒪 K n},
      IsAdjacent π x₁ x₂ → IsAdjacent π (G • x₁) (G • x₂) := by
    rintro G _ _ ⟨hne, L₁, L₂, rfl, rfl, hπL, hL⟩
    refine ⟨fun h ↦ hne (MulAction.injective G h), G • L₁, G • L₂, rfl, rfl, ?_, ?_⟩
    · rw [smul_toSubmodule_eq, toSubmodule_smul_fullRankLattice]
      exact Submodule.map_mono hπL
    · rw [FullRankLattice.toSubmodule_le_iff, smul_fullRankLattice_le_iff]
      exact hL
  exact ⟨fun h ↦ by simpa using forward (G := g⁻¹) h, forward⟩

theorem toSubmodule_scalar_smul_eq_smul (r : 𝒪) (c : Kˣ) (hc : (c : K) = algebraMap 𝒪 K r)
    (L : FullRankLattice 𝒪 K n) :
    (GeneralLinearGroup.scalar (Fin n) c • L).toSubmodule = r • L.toSubmodule := by
  ext v
  rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff_exists,
    Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, huv⟩ ↦ ⟨u, hu, ?_⟩⟩
  · rw [← huv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_const_mulVec, hc,
      ← algebraMap_smul K r u]
  · rw [← huv, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, diagonal_const_mulVec, hc,
      ← algebraMap_smul K r u]

/-- When `algebraMap 𝒪 K π` is a unit in `K`, `IsAdjacent π` is symmetric. -/
theorem IsAdjacent.symm {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π))
    {v₁ v₂ : LatticeVertex 𝒪 K n} (h : IsAdjacent π v₁ v₂) : IsAdjacent π v₂ v₁ := by
  rcases h with ⟨hne, L₁, L₂, rfl, rfl, hπL, hL⟩
  let c := hπ.unit
  have hc : (GeneralLinearGroup.scalar (Fin n) c • L₁).toSubmodule = π • L₁.toSubmodule :=
    toSubmodule_scalar_smul_eq_smul π c rfl L₁
  refine ⟨hne.symm, L₂, GeneralLinearGroup.scalar (Fin n) c • L₁, rfl,
    LatticeVertex.mk_scalar_smul c L₁, ?_, ?_⟩
  · rw [hc]
    intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact Submodule.smul_mem_pointwise_smul u π L₁.toSubmodule (hL hu)
  · rw [hc]
    exact hπL

/-- Over a field `K`, `IsAdjacent π` is symmetric whenever `algebraMap 𝒪 K π ≠ 0`. -/
theorem IsAdjacent.symm_of_ne_zero {K₀ : Type*} [Field K₀] [Algebra 𝒪 K₀] {π : 𝒪}
    (hπ : algebraMap 𝒪 K₀ π ≠ 0) {v₁ v₂ : LatticeVertex 𝒪 K₀ n} (h : IsAdjacent π v₁ v₂) :
    IsAdjacent π v₂ v₁ :=
  h.symm (Ne.isUnit hπ)

theorem isAdjacent_comm {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π))
    {v₁ v₂ : LatticeVertex 𝒪 K n} : IsAdjacent π v₁ v₂ ↔ IsAdjacent π v₂ v₁ :=
  ⟨fun h ↦ h.symm hπ, fun h ↦ h.symm hπ⟩

/-- When `algebraMap 𝒪 K π` is a unit in `K`, `π`-adjacency is characterized by strict inclusions
`π • L₁ < L₂ < L₁` for distinct vertices. -/
theorem isAdjacent_iff_lt {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π))
    {v₁ v₂ : LatticeVertex 𝒪 K n} :
    IsAdjacent π v₁ v₂ ↔
      v₁ ≠ v₂ ∧ ∃ L₁ L₂ : FullRankLattice 𝒪 K n,
        LatticeVertex.mk L₁ = v₁ ∧ LatticeVertex.mk L₂ = v₂ ∧
          π • L₁.toSubmodule < L₂.toSubmodule ∧ L₂.toSubmodule < L₁.toSubmodule := by
  constructor
  · rintro ⟨hne, L₁, L₂, rfl, rfl, hπL, hL⟩
    refine ⟨hne, L₁, L₂, rfl, rfl, lt_of_le_of_ne hπL ?_, lt_of_le_of_ne hL ?_⟩
    · intro heq
      have hL_eq : GeneralLinearGroup.scalar (Fin n) hπ.unit • L₁ = L₂ :=
        FullRankLattice.toSubmodule_injective
          ((toSubmodule_scalar_smul_eq_smul π hπ.unit rfl L₁).trans heq)
      exact hne (by rw [← hL_eq, LatticeVertex.mk_scalar_smul])
    · intro heq
      exact hne (congrArg LatticeVertex.mk (FullRankLattice.toSubmodule_injective heq.symm))
  · rintro ⟨hne, L₁, L₂, h₁, h₂, hπL, hL⟩
    exact ⟨hne, L₁, L₂, h₁, h₂, hπL.le, hL.le⟩

/-- The undirected simple graph of `π`-adjacent vertices on `LatticeVertex 𝒪 K n` when
`algebraMap 𝒪 K π` is a unit in `K` (yielding the Bruhat–Tits tree of `PGL_2(K)` for `n = 2` over a
discrete valuation ring). -/
def vertexGraph (π : 𝒪) (hπ : IsUnit (algebraMap 𝒪 K π)) :
    SimpleGraph (LatticeVertex 𝒪 K n) where
  Adj := IsAdjacent π
  symm := ⟨fun _ _ h ↦ h.symm hπ⟩
  loopless := ⟨not_isAdjacent_self π⟩

@[simp, grind =]
theorem vertexGraph_adj_iff {π : 𝒪} (hπ : IsUnit (algebraMap 𝒪 K π))
    {v₁ v₂ : LatticeVertex 𝒪 K n} :
    (vertexGraph π hπ).Adj v₁ v₂ ↔ IsAdjacent π v₁ v₂ := Iff.rfl

end Adjacency

/-! ### 4. Concrete `[Nontrivial]` witnesses over `(ℤ, ℚ)` at `n = 2, π = 2` -/

section Witnesses

private def diagPosRatGL (m : ℕ) (hm : (m : ℚ) ≠ 0) : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![m, 1], Matrix.diagonal ![(m : ℚ)⁻¹, 1], by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm], by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hm]⟩

private theorem not_homothetic_stdLattice_diagPosRatGL {m : ℕ} (hm0 : (m : ℚ) ≠ 0)
    (hm_ne : ∀ k : ℤ, (m : ℤ) * k ≠ 1) :
    ¬ Homothetic (stdLattice ℤ ℚ 2) (diagPosRatGL m hm0 • stdLattice ℤ ℚ 2) := by
  rintro ⟨c, hc⟩
  have hmem₁ : (![(0 : ℚ), 1] : Fin 2 → ℚ) ∈ diagPosRatGL m hm0 • stdLattice ℤ ℚ 2 := by
    refine mem_smul_fullRankLattice_iff_exists.2 ⟨![0, 1], ?_, ?_⟩
    · intro i; fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    · ext i; fin_cases i <;> simp [diagPosRatGL, Matrix.mulVec_diagonal]
  rw [← hc, mem_scalar_smul_fullRankLattice_iff, mem_stdLattice_iff] at hmem₁
  rcases hmem₁ 1 with ⟨e, he⟩
  have hce : (c : ℚ) * (e : ℚ) = 1 := by
    have he' : (↑c⁻¹ : ℚ) = (e : ℚ) := by simpa using he.symm
    rw [← he', Units.mul_inv]
  have hmem₂ : (![(c : ℚ), 0] : Fin 2 → ℚ) ∈
      GeneralLinearGroup.scalar (Fin 2) c • stdLattice ℤ ℚ 2 := by
    rw [mem_scalar_smul_fullRankLattice_iff, mem_stdLattice_iff]
    intro i; fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  rw [hc, mem_smul_fullRankLattice_iff_exists] at hmem₂
  rcases hmem₂ with ⟨u, hu, huv⟩
  rcases hu 0 with ⟨d, hd⟩
  have hcd : (m : ℚ) * (d : ℚ) = (c : ℚ) := by
    have h0 := congrFun huv 0
    have hd' : u 0 = (d : ℚ) := by simpa using hd.symm
    simpa [diagPosRatGL, Matrix.mulVec_diagonal, hd'] using h0
  have hprod_rat : (((m : ℤ) * (d * e) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, hcd, hce]
  exact hm_ne (d * e) (Int.cast_injective hprod_rat)

/-- `LatticeVertex ℤ ℚ 2` is `[Nontrivial]`, witnessed by `[ℤ²]` and `[diag(2, 1) ℤ²]`. -/
instance instNontrivialLatticeVertexIntRatTwo : Nontrivial (LatticeVertex ℤ ℚ 2) := by
  refine ⟨⟨LatticeVertex.mk (stdLattice ℤ ℚ 2),
    LatticeVertex.mk (diagPosRatGL 2 (by norm_num) • stdLattice ℤ ℚ 2), ?_⟩⟩
  rw [Ne, LatticeVertex.mk_eq_mk_iff]
  exact not_homothetic_stdLattice_diagPosRatGL (by norm_num) (by intro k; omega)

/-- `FullRankLattice ℤ ℚ 2` is `[Nontrivial]`. -/
instance instNontrivialFullRankLatticeIntRatTwo : Nontrivial (FullRankLattice ℤ ℚ 2) :=
  LatticeVertex.mk_surjective.nontrivial

/-- Over `(ℤ, ℚ)` at `n = 2` and `π = 2`, `[ℤ²]` and `[diag(2, 1) ℤ²]` are distinct `2`-adjacent
vertices. -/
theorem isAdjacent_two_stdLattice_diagTwoOne :
    ∃ g : GL (Fin 2) ℚ,
      LatticeVertex.mk (stdLattice ℤ ℚ 2) ≠ LatticeVertex.mk (g • stdLattice ℤ ℚ 2) ∧
        IsAdjacent (2 : ℤ) (LatticeVertex.mk (stdLattice ℤ ℚ 2))
          (LatticeVertex.mk (g • stdLattice ℤ ℚ 2)) := by
  let g := diagPosRatGL 2 (by norm_num)
  have hne : LatticeVertex.mk (stdLattice ℤ ℚ 2) ≠ LatticeVertex.mk (g • stdLattice ℤ ℚ 2) := by
    rw [Ne, LatticeVertex.mk_eq_mk_iff]
    exact not_homothetic_stdLattice_diagPosRatGL (by norm_num) (by intro k; omega)
  refine ⟨g, hne, hne, stdLattice ℤ ℚ 2, g • stdLattice ℤ ℚ 2, rfl, rfl, ?_, ?_⟩
  · intro v hv
    rw [Submodule.mem_smul_pointwise_iff_exists] at hv
    rcases hv with ⟨u, hu, rfl⟩
    rw [FullRankLattice.mem_toSubmodule_iff, mem_smul_fullRankLattice_iff_exists]
    rcases hu 1 with ⟨b, hb⟩
    refine ⟨![u 0, (2 : ℚ) * u 1], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hu 0
      · refine ⟨2 * b, ?_⟩
        have hb' : (b : ℚ) = u 1 := by simpa using hb
        simp [hb']
    · ext i
      fin_cases i <;> simp [g, diagPosRatGL, Matrix.mulVec_diagonal, zsmul_eq_mul]
  · rw [FullRankLattice.toSubmodule_le_iff, smul_stdLattice_le_stdLattice_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by simp [g, diagPosRatGL]⟩
    · exact ⟨0, by simp [g, diagPosRatGL]⟩
    · exact ⟨0, by simp [g, diagPosRatGL]⟩
    · exact ⟨1, by simp [g, diagPosRatGL]⟩

/-- Non-tautology witness on distinct vertices: over `(ℤ, ℚ)` at `n = 2` and `π = 2`, `[ℤ²]` and
`[diag(4, 1) ℤ²]` are distinct vertices that are not `2`-adjacent. -/
theorem not_isAdjacent_two_stdLattice_diagFourOne :
    ∃ v₁ v₂ : LatticeVertex ℤ ℚ 2, v₁ ≠ v₂ ∧ ¬ IsAdjacent (2 : ℤ) v₁ v₂ := by
  let g := diagPosRatGL 4 (by norm_num)
  have hne : LatticeVertex.mk (stdLattice ℤ ℚ 2) ≠ LatticeVertex.mk (g • stdLattice ℤ ℚ 2) := by
    rw [Ne, LatticeVertex.mk_eq_mk_iff]
    exact not_homothetic_stdLattice_diagPosRatGL (by norm_num) (by intro k; omega)
  refine ⟨LatticeVertex.mk (stdLattice ℤ ℚ 2), LatticeVertex.mk (g • stdLattice ℤ ℚ 2), hne, ?_⟩
  rintro ⟨-, L₁, L₂, h₁, h₂, h2L, hL⟩
  rcases LatticeVertex.mk_eq_mk_iff.1 h₁.symm with ⟨c₁, rfl⟩
  rcases LatticeVertex.mk_eq_mk_iff.1 h₂.symm with ⟨c₂, rfl⟩
  let q : ℚˣ := c₁⁻¹ * c₂
  have hsub_hi :
      (GeneralLinearGroup.scalar (Fin 2) q • (g • stdLattice ℤ ℚ 2)).toSubmodule ≤
        stdSubmodule ℤ ℚ 2 := by
    intro v hv
    rw [FullRankLattice.mem_toSubmodule_iff] at hv
    have hv' : (c₁ : ℚ) • v ∈ GeneralLinearGroup.scalar (Fin 2) c₂ • (g • stdLattice ℤ ℚ 2) := by
      rw [mem_scalar_smul_fullRankLattice_iff] at hv ⊢
      simpa [q, smul_smul, mul_assoc] using hv
    have hv'' := hL hv'
    rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff] at hv''
    simpa [smul_smul] using hv''
  have hq_mem : (![(0 : ℚ), (q : ℚ)] : Fin 2 → ℚ) ∈
      GeneralLinearGroup.scalar (Fin 2) q • (g • stdLattice ℤ ℚ 2) := by
    rw [mem_scalar_smul_fullRankLattice_iff, mem_smul_fullRankLattice_iff_exists]
    refine ⟨![0, 1], ?_, ?_⟩
    · intro i; fin_cases i <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
    · ext i; fin_cases i <;> simp [g, diagPosRatGL, Matrix.mulVec_diagonal]
  rcases hsub_hi hq_mem 1 with ⟨m, hm⟩
  have h2c₁_mem : (2 : ℤ) • (![(c₁ : ℚ), 0] : Fin 2 → ℚ) ∈
      (2 : ℤ) • (GeneralLinearGroup.scalar (Fin 2) c₁ • stdLattice ℤ ℚ 2).toSubmodule := by
    refine Submodule.smul_mem_pointwise_smul _ 2 _ ?_
    rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff,
      mem_stdLattice_iff]
    intro i; fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have h2c₁_in := h2L h2c₁_mem
  rw [FullRankLattice.mem_toSubmodule_iff, mem_scalar_smul_fullRankLattice_iff,
    mem_smul_fullRankLattice_iff_exists] at h2c₁_in
  rcases h2c₁_in with ⟨u, hu, huv⟩
  rcases hu 0 with ⟨a, ha⟩
  have h0 := congrFun huv 0
  have ha' : u 0 = (a : ℚ) := by simpa using ha.symm
  have h0' : (4 : ℚ) * (a : ℚ) = (↑c₂⁻¹ : ℚ) * ((2 : ℚ) * (c₁ : ℚ)) := by
    simpa [g, diagPosRatGL, Matrix.mulVec_diagonal, zsmul_eq_mul, ha'] using h0
  have heq_rat : (4 : ℚ) * ((m : ℚ) * (a : ℚ)) = 2 := by
    have hq_val : (↑c₁⁻¹ : ℚ) * (c₂ : ℚ) = (m : ℚ) := by simpa [q] using hm.symm
    calc
      (4 : ℚ) * ((m : ℚ) * (a : ℚ)) = (m : ℚ) * ((4 : ℚ) * (a : ℚ)) := by ring
      _ = ((↑c₁⁻¹ : ℚ) * (c₂ : ℚ)) * ((↑c₂⁻¹ : ℚ) * ((2 : ℚ) * (c₁ : ℚ))) := by rw [← hq_val, h0']
      _ = (2 : ℚ) * ((c₂ : ℚ) * (↑c₂⁻¹ : ℚ)) * ((↑c₁⁻¹ : ℚ) * (c₁ : ℚ)) := by ring
      _ = 2 := by simp
  have heq_cast : (((4 : ℤ) * (m * a) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
    push_cast
    exact heq_rat
  have heq_int : (4 : ℤ) * (m * a) = 2 := Int.cast_injective heq_cast
  have h_imp : ∀ k : ℤ, (4 : ℤ) * k ≠ 2 := by intro k; omega
  exact h_imp (m * a) heq_int

end Witnesses

end BruhatTits
