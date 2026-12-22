module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.PartitionOfUnity

/-!
# Horvath's Extension Theorem for $c$-Structures and $mc$-Spaces

This module develops Horvath's abstract convexity framework ($c$-structures, $F$-sets, and
$mc$-spaces) and proves Horvath's continuous extension theorem for maps into $mc$-spaces:

1. **$c$-structures (`Topology.CStructure`)**: an assignment $A \mapsto F(A)$ of nonempty
   contractible subsets of a topological space $X$ to nonempty finite subsets $A \subseteq X$,
   monotone under inclusion ($A \subseteq B \implies F(A) \subseteq F(B)$).
2. **$F$-sets (`Topology.CStructure.IsFSet`)**: nonempty subsets $E \subseteq X$ closed under
   finite $c$-hulls ($A \subseteq E$ finite nonempty $\implies F(A) \subseteq E$), together with
   closure under nonempty intersections.
3. **$mc$-spaces (`Topology.CStructure.IsMCSpace`)**: topological spaces equipped with a
   $c$-structure admitting local neighborhood bases of $F$-sets at every point.
4. **Convex hull $c$-structure (`Topology.CStructure.convexHull`)**: on any real topological
   vector space $E$, the ordinary convex hull $A \mapsto \mathrm{conv}(A)$ defines a $c$-structure,
   making every real normed space an $mc$-space.
5. **Horvath's extension theorem (`Topology.CStructure.exists_continuous_extension_of_isMCSpace`)**:
   every continuous map $f \colon A \to Y$ from a nonempty closed subset $A$ of a metric space $X$
   into an $mc$-space $(Y, F)$ admits a continuous extension $g \in C(X, Y)$ such that
   $g(X) \subseteq E$ for every $F$-set $E \subseteq Y$ containing $f(A)$.

## Main declarations

- `Topology.CStructure`: $c$-structure on a topological space.
- `Topology.CStructure.IsFSet`, `Topology.CStructure.isFSet_univ`,
  `Topology.CStructure.IsFSet.inter`, `Topology.CStructure.IsFSet.iInter`: $F$-sets and their
  closure under nonempty intersections.
- `Topology.CStructure.IsMCSpace`: locally $F$-set ($mc$-space) predicate.
- `Topology.CStructure.convexHull`, `Topology.CStructure.isFSet_convexHull_of_convex`,
  `Topology.CStructure.isMCSpace_convexHull`: convex hull $c$-structure on real topological vector
  spaces (and $mc$-space structure on real normed spaces).
- `Topology.CStructure.exists_continuous_extension_of_isMCSpace`: Horvath's continuous extension
  theorem for closed subsets of metric spaces into $mc$-spaces.

## References

* Jonathan Meddaugh, *Shadowing as a Structural Property of the Space of Dynamical Systems*,
  arXiv:2106.01957 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace Topology

/-- A Horvath $c$-structure on a topological space `X` assigns to every nonempty finite subset
`A : Finset X` a nonempty contractible subset `F A : Set X` monotonically in `A`. -/
@[ext]
structure CStructure (X : Type*) [TopologicalSpace X] where
  /-- The set-valued hull assigned to each finite subset of `X`. -/
  toFun : Finset X → Set X
  /-- Nonempty finite subsets are assigned nonempty hulls. -/
  nonempty : ∀ {A : Finset X}, A.Nonempty → (toFun A).Nonempty
  /-- Monotonicity of hulls with respect to inclusion of nonempty finite subsets. -/
  mono : ∀ {A B : Finset X}, A.Nonempty → A ⊆ B → toFun A ⊆ toFun B
  /-- Every nonempty finite subset is assigned a contractible subspace. -/
  contractible : ∀ {A : Finset X}, A.Nonempty → ContractibleSpace (toFun A)

namespace CStructure

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instCoeFun : CoeFun (CStructure X) (fun _ ↦ Finset X → Set X) where
  coe := CStructure.toFun

@[simp]
theorem coe_mk (toFun : Finset X → Set X)
    (nonempty : ∀ {A : Finset X}, A.Nonempty → (toFun A).Nonempty)
    (mono : ∀ {A B : Finset X}, A.Nonempty → A ⊆ B → toFun A ⊆ toFun B)
    (contractible : ∀ {A : Finset X}, A.Nonempty → ContractibleSpace (toFun A)) :
    ((⟨toFun, nonempty, mono, contractible⟩ : CStructure X) : Finset X → Set X) = toFun :=
  rfl

/-- For any nonempty finite subset `A`, the hull `F A` is nonempty. -/
theorem nonempty_apply (F : CStructure X) {A : Finset X} (hA : A.Nonempty) : (F A).Nonempty :=
  F.nonempty hA

/-- If `A` is nonempty and `A ⊆ B`, then `F A ⊆ F B`. -/
theorem mono_apply (F : CStructure X) {A B : Finset X} (hA : A.Nonempty) (hAB : A ⊆ B) :
    F A ⊆ F B :=
  F.mono hA hAB

/-- For any nonempty finite subset `A`, `F A` is a contractible subspace of `X`. -/
theorem contractible_apply (F : CStructure X) {A : Finset X} (hA : A.Nonempty) :
    ContractibleSpace (F A) :=
  F.contractible hA

/-- A subset `E : Set X` is an $F$-set for a $c$-structure `F` if `E` is nonempty and
`F A ⊆ E` for every nonempty finite subset `A ⊆ E`. -/
def IsFSet (F : CStructure X) (E : Set X) : Prop :=
  E.Nonempty ∧ ∀ {A : Finset X}, A.Nonempty → (A : Set X) ⊆ E → F A ⊆ E

/-- Definitional unfolding of `Topology.CStructure.IsFSet`. -/
theorem isFSet_def (F : CStructure X) (E : Set X) :
    F.IsFSet E ↔ E.Nonempty ∧ ∀ {A : Finset X}, A.Nonempty → (A : Set X) ⊆ E → F A ⊆ E :=
  Iff.rfl

/-- Characterization of $F$-sets for a $c$-structure `F`. -/
theorem isFSet_iff (F : CStructure X) (E : Set X) :
    F.IsFSet E ↔ E.Nonempty ∧ ∀ {A : Finset X}, A.Nonempty → (A : Set X) ⊆ E → F A ⊆ E :=
  Iff.rfl

/-- The whole space `Set.univ` is an $F$-set whenever `X` is nonempty. -/
theorem isFSet_univ (F : CStructure X) [Nonempty X] : F.IsFSet Set.univ :=
  ⟨Set.univ_nonempty, fun _ _ ↦ Set.subset_univ _⟩

/-- An $F$-set is nonempty. -/
theorem IsFSet.nonempty {F : CStructure X} {E : Set X} (hE : F.IsFSet E) : E.Nonempty :=
  hE.1

/-- An $F$-set contains `F A` for every nonempty finite subset `A ⊆ E`. -/
theorem IsFSet.subset {F : CStructure X} {E : Set X} (hE : F.IsFSet E) {A : Finset X}
    (hA : A.Nonempty) (hAE : (A : Set X) ⊆ E) : F A ⊆ E :=
  hE.2 hA hAE

/-- A nonempty intersection of two $F$-sets is an $F$-set. -/
theorem IsFSet.inter {F : CStructure X} {E₁ E₂ : Set X} (h₁ : F.IsFSet E₁) (h₂ : F.IsFSet E₂)
    (hne : (E₁ ∩ E₂).Nonempty) : F.IsFSet (E₁ ∩ E₂) :=
  ⟨hne, fun hA hAE ↦
    Set.subset_inter (h₁.2 hA (hAE.trans Set.inter_subset_left))
      (h₂.2 hA (hAE.trans Set.inter_subset_right))⟩

/-- A nonempty indexed intersection of $F$-sets is an $F$-set. -/
theorem IsFSet.iInter {ι : Sort*} {F : CStructure X} {E : ι → Set X} (hE : ∀ i, F.IsFSet (E i))
    (hne : (⋂ i, E i).Nonempty) : F.IsFSet (⋂ i, E i) :=
  ⟨hne, fun hA hAE ↦
    Set.subset_iInter fun i ↦ (hE i).2 hA (hAE.trans (Set.iInter_subset E i))⟩

/-- A $c$-structure `F` makes `X` an $mc$-space if every neighborhood of every point contains an
$F$-set neighborhood of that point. -/
def IsMCSpace (F : CStructure X) : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ E ∈ 𝓝 x, F.IsFSet E ∧ E ⊆ U

/-- Definitional unfolding of `Topology.CStructure.IsMCSpace`. -/
theorem isMCSpace_def (F : CStructure X) :
    F.IsMCSpace ↔ ∀ x : X, ∀ U ∈ 𝓝 x, ∃ E ∈ 𝓝 x, F.IsFSet E ∧ E ⊆ U :=
  Iff.rfl

/-- Characterization of $mc$-spaces for a $c$-structure `F`. -/
theorem isMCSpace_iff (F : CStructure X) :
    F.IsMCSpace ↔ ∀ x : X, ∀ U ∈ 𝓝 x, ∃ E ∈ 𝓝 x, F.IsFSet E ∧ E ⊆ U :=
  Iff.rfl

/-- Extract an $F$-set neighborhood inside a given neighborhood in an $mc$-space. -/
theorem IsMCSpace.exists_isFSet_mem_nhds {F : CStructure X} (hF : F.IsMCSpace) (x : X)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ E ∈ 𝓝 x, F.IsFSet E ∧ E ⊆ U :=
  hF x U hU

end Basic

section ConvexHull

section TVS

variable (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The canonical $c$-structure on a real topological vector space `E` assigning to each finite
subset `A : Finset E` its convex hull `convexHull ℝ (A : Set E)`. -/
@[expose] noncomputable def convexHull : CStructure E where
  toFun A := _root_.convexHull ℝ (A : Set E)
  nonempty hA := (Finset.coe_nonempty.mpr hA).convexHull
  mono _ hAB := convexHull_mono (Finset.coe_subset.mpr hAB)
  contractible {A} hA :=
    Convex.contractibleSpace (convex_convexHull ℝ (A : Set E))
      (Finset.coe_nonempty.mpr hA).convexHull

/-- Definitional unfolding of `Topology.CStructure.convexHull`. -/
theorem convexHull_def (A : Finset E) :
    CStructure.convexHull E A = _root_.convexHull ℝ (A : Set E) :=
  rfl

@[simp, grind =]
theorem convexHull_apply (A : Finset E) :
    CStructure.convexHull E A = _root_.convexHull ℝ (A : Set E) :=
  rfl

variable {E}

/-- Every nonempty convex subset of a real topological vector space is an $F$-set for
`CStructure.convexHull`. -/
theorem isFSet_convexHull_of_convex {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) :
    (CStructure.convexHull E).IsFSet s :=
  ⟨hne, fun _ hAs ↦ convexHull_min hAs hs⟩

end TVS

/-- Every real normed space equipped with `CStructure.convexHull` is an $mc$-space. -/
theorem isMCSpace_convexHull (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (CStructure.convexHull E).IsMCSpace := by
  intro x U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨Metric.ball x r, Metric.ball_mem_nhds x hr,
    isFSet_convexHull_of_convex (convex_ball x r) (Metric.nonempty_ball.mpr hr), hrU⟩

end ConvexHull

section Extension

/-! ### Simplicial helpers for Horvath's extension theorem -/

private def Simplex {ι : Type*} (σ : Finset ι) : Set (σ → ℝ) :=
  {t : σ → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1}

private theorem isClosed_simplex {ι : Type*} (σ : Finset ι) : IsClosed (Simplex σ) := by
  have h1 : IsClosed {t : σ → ℝ | ∀ i, 0 ≤ t i} := by
    have : {t : σ → ℝ | ∀ i, 0 ≤ t i} = ⋂ i : σ, {t : σ → ℝ | 0 ≤ t i} := by
      ext t; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : σ → ℝ | ∑ i, t i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2

private instance instCompactSpaceSimplex {ι : Type*} (σ : Finset ι) :
    CompactSpace (Simplex σ) := by
  rw [← isCompact_iff_compactSpace]
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : σ ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    (isClosed_simplex σ) ?_
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  rw [← ht.2]
  exact Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ i)

private noncomputable def zeroExtend {ι : Type*} {τ σ : Finset ι} (hτσ : τ ⊆ σ)
    (t : Simplex τ) : Simplex σ := by
  classical
  refine ⟨fun i ↦ if hi : i.val ∈ τ then t.val ⟨i.val, hi⟩ else 0, fun i ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact t.property.1 _
    · exact le_rfl
  · calc
      ∑ i : σ, (if hi : i.val ∈ τ then t.val ⟨i.val, hi⟩ else 0)
          = ∑ i ∈ σ.attach, (if hi : i.val ∈ τ then t.val ⟨i.val, hi⟩ else 0) := rfl
      _ = ∑ x ∈ σ, (if hx : x ∈ τ then t.val ⟨x, hx⟩ else 0) :=
            Finset.sum_attach σ (fun x ↦ if hx : x ∈ τ then t.val ⟨x, hx⟩ else 0)
      _ = ∑ x ∈ τ, (if hx : x ∈ τ then t.val ⟨x, hx⟩ else 0) := by
            symm
            refine Finset.sum_subset hτσ fun x _ hxτ ↦ ?_
            simp [hxτ]
      _ = ∑ j ∈ τ.attach, t.val j := by
            rw [← Finset.sum_attach τ (fun x ↦ if hx : x ∈ τ then t.val ⟨x, hx⟩ else 0)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [j.property]
      _ = 1 := t.property.2

private theorem zeroExtend_apply_of_mem {ι : Type*} {τ σ : Finset ι} (hτσ : τ ⊆ σ)
    (t : Simplex τ) {i : σ} (hi : i.val ∈ τ) :
    (zeroExtend hτσ t).val i = t.val ⟨i.val, hi⟩ := by
  classical
  simp [zeroExtend, hi]

private theorem zeroExtend_apply_of_notMem {ι : Type*} {τ σ : Finset ι} (hτσ : τ ⊆ σ)
    (t : Simplex τ) {i : σ} (hi : i.val ∉ τ) :
    (zeroExtend hτσ t).val i = 0 := by
  classical
  simp [zeroExtend, hi]

private theorem zeroExtend_refl {ι : Type*} (σ : Finset ι) (t : Simplex σ) :
    zeroExtend (Finset.Subset.refl σ) t = t := by
  ext i
  exact zeroExtend_apply_of_mem (Finset.Subset.refl σ) t i.property

private def SimplexBoundary {ι : Type*} (σ : Finset ι) : Set (Simplex σ) :=
  {t : Simplex σ | ∃ i : σ, t.val i = 0}

private theorem isClosed_simplexBoundary {ι : Type*} (σ : Finset ι) :
    IsClosed (SimplexBoundary σ) := by
  have : SimplexBoundary σ = ⋃ i : σ, {t : Simplex σ | t.val i = 0} := by
    ext t; simp [SimplexBoundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtypeVal) continuous_const

private instance instCompactSpaceSimplexBoundary {ι : Type*} (σ : Finset ι) :
    CompactSpace (SimplexBoundary σ) :=
  isCompact_iff_compactSpace.mp (isClosed_simplexBoundary σ).isCompact

private def restrictErase {ι : Type*} [DecidableEq ι] (σ : Finset ι) (j : σ) (t : Simplex σ)
    (htj : t.val j = 0) : Simplex (σ.erase j.val) := by
  refine ⟨fun k ↦ t.val ⟨k.val, Finset.mem_of_mem_erase k.property⟩, fun k ↦ t.property.1 _, ?_⟩
  have hsum_erase :
      ∑ k : σ.erase j.val, t.val ⟨k.val, Finset.mem_of_mem_erase k.property⟩ =
        ∑ i ∈ Finset.univ.erase j, t.val i := by
    refine Finset.sum_bij (fun (k : σ.erase j.val) _ ↦ (⟨k.val,
      Finset.mem_of_mem_erase k.property⟩ : σ))
      ?_ ?_ ?_ ?_
    · intro k _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      exact Finset.ne_of_mem_erase k.property (congrArg Subtype.val heq)
    · intro k₁ _ k₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : σ → ι) h)
    · intro i hi
      have hij : i.val ≠ j.val := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
      exact ⟨⟨i.val, Finset.mem_erase.mpr ⟨hij, i.property⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  have htotal := t.property.2
  rw [← Finset.add_sum_erase Finset.univ (fun i : σ ↦ t.val i) (Finset.mem_univ j),
    htj, zero_add] at htotal
  exact hsum_erase.trans htotal

private def SimplexData {ι Y : Type*} [DecidableEq Y] [TopologicalSpace Y]
    (F : CStructure Y) (y₀ : ι → Y) (n : ℕ) : Type _ :=
  {φ : ∀ (σ : Finset ι), σ.Nonempty → σ.card ≤ n + 1 → Simplex σ → Y //
    (∀ σ hσ hcard, Continuous (φ σ hσ hcard)) ∧
    (∀ σ hσ hcard, Set.range (φ σ hσ hcard) ⊆ F (σ.image y₀)) ∧
    (∀ {τ σ : Finset ι} (hτ : τ.Nonempty) (hσ : σ.Nonempty) (hcardτ : τ.card ≤ n + 1)
      (hcardσ : σ.card ≤ n + 1) (hτσ : τ ⊆ σ) (t : Simplex τ),
      φ σ hσ hcardσ (zeroExtend hτσ t) = φ τ hτ hcardτ t)}

private noncomputable def simplexDataZero {ι Y : Type*} [DecidableEq Y] [TopologicalSpace Y]
    (F : CStructure Y) (y₀ : ι → Y) : SimplexData F y₀ 0 := by
  refine ⟨fun σ hσ _ _ ↦ (F.nonempty (hσ.image y₀)).some, fun _ _ _ ↦ continuous_const, ?_, ?_⟩
  · rintro σ hσ _ _ ⟨_, rfl⟩
    exact (F.nonempty (hσ.image y₀)).some_mem
  · intro τ σ hτ hσ hcardτ hcardσ hτσ _
    have hτ1 : τ.card = 1 := Nat.le_antisymm hcardτ (Finset.one_le_card.mpr hτ)
    have hσ1 : σ.card = 1 := Nat.le_antisymm hcardσ (Finset.one_le_card.mpr hσ)
    have hτeq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
    subst hτeq
    rfl

private noncomputable def boundaryMap {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) (σ : Finset ι) (hcard : σ.card = n + 2)
    (t : SimplexBoundary σ) : Y :=
  let j : σ := Classical.choose t.property
  have htj : t.val.val j = 0 := Classical.choose_spec t.property
  have hτ : (σ.erase j.val).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem j.property]
    omega
  have hτcard : (σ.erase j.val).card ≤ n + 1 := by
    rw [Finset.card_erase_of_mem j.property]
    omega
  D.val (σ.erase j.val) hτ hτcard (restrictErase σ j t.val htj)

private theorem boundaryMap_eq_of_zero {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) (σ : Finset ι) (hcard : σ.card = n + 2)
    (t : SimplexBoundary σ) (k : σ) (htk : t.val.val k = 0)
    (hτk : (σ.erase k.val).Nonempty) (hτkcard : (σ.erase k.val).card ≤ n + 1) :
    boundaryMap D σ hcard t = D.val (σ.erase k.val) hτk hτkcard (restrictErase σ k t.val htk) := by
  dsimp only [boundaryMap]
  set j : σ := Classical.choose t.property
  have htj : t.val.val j = 0 := Classical.choose_spec t.property
  by_cases hjk : j = k
  · subst hjk
    rfl
  · have hne_third : ∃ m : σ, m ≠ j ∧ m ≠ k ∧ t.val.val m ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ i : σ, t.val.val i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : i = j
        · exact hij ▸ htj
        · by_cases hik : i = k
          · exact hik ▸ htk
          · exact hall i hij hik
      have hone := t.val.property.2
      rw [hzero] at hone
      exact zero_ne_one hone
    obtain ⟨m, hmj, hmk, _⟩ := hne_third
    let ρ : Finset ι := (σ.erase j.val).erase k.val
    have hmρ : m.val ∈ ρ := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ hmk (Subtype.ext h), ?_⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ hmj (Subtype.ext h), m.property⟩
    have hρne : ρ.Nonempty := ⟨m.val, hmρ⟩
    have hρ_sub_j : ρ ⊆ σ.erase j.val := Finset.erase_subset k.val (σ.erase j.val)
    have hρ_sub_k : ρ ⊆ σ.erase k.val := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxk, hxj⟩
      exact Finset.mem_erase.mpr ⟨hxk, Finset.mem_of_mem_erase hxj⟩
    have hρcard : ρ.card ≤ n + 1 :=
      (Finset.card_le_card hρ_sub_j).trans (by rw [Finset.card_erase_of_mem j.property]; omega)
    have hs_sum : ∑ r : ρ, t.val.val ⟨r.val, Finset.mem_of_mem_erase (hρ_sub_j r.property)⟩ =
      1 := by
      have h1 := (restrictErase σ j t.val htj).property.2
      have hk_in : k.val ∈ σ.erase j.val :=
        Finset.mem_erase.mpr ⟨fun h ↦ hjk (Subtype.ext h.symm), k.property⟩
      have h_split :=
        (Finset.add_sum_erase Finset.univ
          (fun x : σ.erase j.val ↦ (restrictErase σ j t.val htj).val x)
          (Finset.mem_univ ⟨k.val, hk_in⟩)).symm
      rw [h1] at h_split
      have h_k_zero : (restrictErase σ j t.val htj).val ⟨k.val, hk_in⟩ = 0 := htk
      rw [h_k_zero, zero_add] at h_split
      refine (Finset.sum_bij (fun (r : ρ) _ ↦ (⟨r.val, hρ_sub_j r.property⟩ : σ.erase j.val))
        ?_ ?_ ?_ ?_).trans h_split.symm
      · intro r _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        exact Finset.ne_of_mem_erase r.property (congrArg Subtype.val heq)
      · intro r₁ _ r₂ _ h
        exact Subtype.ext (congrArg (Subtype.val : σ.erase j.val → ι) h)
      · intro x hx
        have hxk : x.val ≠ k.val := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        exact ⟨⟨x.val, Finset.mem_erase.mpr ⟨hxk, x.property⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro _ _; rfl
    let s : Simplex ρ :=
      ⟨fun r ↦ t.val.val ⟨r.val, Finset.mem_of_mem_erase (hρ_sub_j r.property)⟩,
        fun r ↦ t.val.property.1 _, hs_sum⟩
    have heq_j : zeroExtend hρ_sub_j s = restrictErase σ j t.val htj := by
      ext x
      by_cases hxk : x.val = k.val
      · have hxk_not : x.val ∉ ρ := by
          intro h
          rw [hxk] at h
          exact Finset.notMem_erase k.val (σ.erase j.val) h
        rw [zeroExtend_apply_of_notMem hρ_sub_j s hxk_not]
        change 0 = t.val.val ⟨x.val, Finset.mem_of_mem_erase x.property⟩
        have : (⟨x.val, Finset.mem_of_mem_erase x.property⟩ : σ) = k := Subtype.ext hxk
        rw [this, htk]
      · have hxρ : x.val ∈ ρ := Finset.mem_erase.mpr ⟨hxk, x.property⟩
        rw [zeroExtend_apply_of_mem hρ_sub_j s hxρ]
        rfl
    have heq_k : zeroExtend hρ_sub_k s = restrictErase σ k t.val htk := by
      ext x
      by_cases hxj : x.val = j.val
      · have hxj_not : x.val ∉ ρ := by
          intro h
          have h' := (Finset.mem_erase.mp h).2
          rw [hxj] at h'
          exact Finset.notMem_erase j.val σ h'
        rw [zeroExtend_apply_of_notMem hρ_sub_k s hxj_not]
        change 0 = t.val.val ⟨x.val, Finset.mem_of_mem_erase x.property⟩
        have : (⟨x.val, Finset.mem_of_mem_erase x.property⟩ : σ) = j := Subtype.ext hxj
        rw [this, htj]
      · have hxρ : x.val ∈ ρ :=
          Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase x.property,
            Finset.mem_erase.mpr ⟨hxj, Finset.mem_of_mem_erase x.property⟩⟩
        rw [zeroExtend_apply_of_mem hρ_sub_k s hxρ]
        rfl
    have hτj : (σ.erase j.val).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem j.property]; omega
    have hτjcard : (σ.erase j.val).card ≤ n + 1 := by
      rw [Finset.card_erase_of_mem j.property]; omega
    have hcomp_j := D.property.2.2 hρne hτj hρcard hτjcard hρ_sub_j s
    have hcomp_k := D.property.2.2 hρne hτk hρcard hτkcard hρ_sub_k s
    rw [heq_j] at hcomp_j
    rw [heq_k] at hcomp_k
    exact hcomp_j.trans hcomp_k.symm

private theorem continuous_boundaryMap {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) (σ : Finset ι) (hcard : σ.card = n + 2) :
    Continuous (boundaryMap D σ hcard) := by
  let face : σ → Set (SimplexBoundary σ) := fun k ↦ {t : SimplexBoundary σ | t.val.val k = 0}
  have hface_closed : ∀ k : σ, IsClosed (face k) := fun k ↦
    isClosed_eq
      ((continuous_apply k).comp (continuous_subtypeVal.comp continuous_subtypeVal))
      continuous_const
  have hunion : (⋃ k : σ, face k) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact t.property
  refine continuous_iff_isClosed.mpr fun C hC ↦ ?_
  have hpre : boundaryMap D σ hcard ⁻¹' C = ⋃ k : σ, (face k ∩ boundaryMap D σ hcard ⁻¹' C) := by
    rw [← Set.iUnion_inter, hunion, Set.univ_inter]
  rw [hpre]
  refine isClosed_iUnion_of_finite fun k ↦ ?_
  have hτk : (σ.erase k.val).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem k.property]; omega
  have hτkcard : (σ.erase k.val).card ≤ n + 1 := by
    rw [Finset.card_erase_of_mem k.property]; omega
  let gk : face k → Y := fun t ↦
    D.val (σ.erase k.val) hτk hτkcard (restrictErase σ k t.val.val t.property)
  have hgk_cont : Continuous gk := by
    refine (D.property.1 (σ.erase k.val) hτk hτkcard).comp ?_
    refine Continuous.subtype_mk (continuous_pi fun r ↦ ?_) _
    have hval : Continuous (fun t : face k ↦ t.val.val.val) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp
        (continuous_subtypeVal : Continuous (Subtype.val : face k → SimplexBoundary σ)))
    exact (continuous_apply ⟨r.val, Finset.mem_of_mem_erase r.property⟩).comp hval
  have hon : ContinuousOn (boundaryMap D σ hcard) (face k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hgk_cont.congr fun t ↦ ?_
    exact (boundaryMap_eq_of_zero D σ hcard t.val k t.property hτk hτkcard).symm
  exact hon.preimage_isClosed_of_isClosed (hface_closed k) hC

private theorem range_boundaryMap_subset {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) (σ : Finset ι) (hcard : σ.card = n + 2) :
    Set.range (boundaryMap D σ hcard) ⊆ F (σ.image y₀) := by
  rintro _ ⟨t, rfl⟩
  dsimp only [boundaryMap]
  set j : σ := Classical.choose t.property
  have hτ : (σ.erase j.val).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem j.property]; omega
  have hτcard : (σ.erase j.val).card ≤ n + 1 := by
    rw [Finset.card_erase_of_mem j.property]; omega
  have hmem := D.property.2.1 (σ.erase j.val) hτ hτcard
    ⟨restrictErase σ j t.val (Classical.choose_spec t.property), rfl⟩
  exact F.mono (hτ.image y₀) (Finset.image_subset_image (Finset.erase_subset j.val σ)) hmem

private noncomputable def barycenter {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card) :
    Simplex σ := by
  have hd : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun _ ↦ 1 / (σ.card : ℝ), fun _ ↦ by positivity, ?_⟩
  simp [hd]

private theorem continuous_finset_inf' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs (by simp)
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hcongr : (fun x ↦ (Finset.cons a s ha).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) := by
        ext x
        exact Finset.inf'_cons hs' (f := fun i ↦ f i x)
      rw [hcongr]
      exact (hf a (Finset.mem_cons_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      have hcongr : (fun x ↦ (Finset.cons a ∅ ha).inf' hs (fun i ↦ f i x)) = f a := by
        ext x; simp
      rw [hcongr]
      exact hf a (Finset.mem_cons_self a ∅)

private noncomputable def minCoord {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty) (t : Simplex σ) :
    ℝ :=
  have : Nonempty σ := hσ.to_subtype
  Finset.univ.inf' Finset.univ_nonempty (fun i : σ ↦ t.val i)

private theorem continuous_minCoord {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty) :
    Continuous (minCoord σ hσ) := by
  have : Nonempty σ := hσ.to_subtype
  exact continuous_finset_inf' Finset.univ Finset.univ_nonempty
    (fun (i : σ) (t : Simplex σ) ↦ t.val i)
    (fun i _ ↦ (continuous_apply i).comp continuous_subtypeVal)

private theorem minCoord_nonneg {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty) (t : Simplex σ) :
    0 ≤ minCoord σ hσ t := by
  have : Nonempty σ := hσ.to_subtype
  exact (Finset.le_inf'_iff Finset.univ_nonempty (fun i : σ ↦ t.val i)).mpr fun i _ ↦ t.property.1 i

private theorem minCoord_le_apply {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty) (t : Simplex σ)
    (i : σ) : minCoord σ hσ t ≤ t.val i := by
  have : Nonempty σ := hσ.to_subtype
  exact Finset.inf'_le (fun j : σ ↦ t.val j) (Finset.mem_univ i)

private theorem exists_apply_eq_minCoord {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty)
    (t : Simplex σ) : ∃ i : σ, t.val i = minCoord σ hσ t := by
  have : Nonempty σ := hσ.to_subtype
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : σ ↦ t.val j)
  exact ⟨i, hi.symm⟩

private theorem minCoord_le_inv_card {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty)
    (t : Simplex σ) : minCoord σ hσ t ≤ 1 / (σ.card : ℝ) := by
  have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hσ)
  have hsum : (σ.card : ℝ) * minCoord σ hσ t ≤ 1 := by
    calc
      (σ.card : ℝ) * minCoord σ hσ t = ∑ _ : σ, minCoord σ hσ t := by simp
      _ ≤ ∑ i : σ, t.val i := Finset.sum_le_sum fun i _ ↦ minCoord_le_apply σ hσ t i
      _ = 1 := t.property.2
  rw [le_div_iff₀' hd_pos]
  exact hsum

private theorem minCoord_eq_zero_iff {ι : Type*} (σ : Finset ι) (hσ : σ.Nonempty)
    (t : Simplex σ) : minCoord σ hσ t = 0 ↔ t ∈ SimplexBoundary σ := by
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := exists_apply_eq_minCoord σ hσ t
    exact ⟨i, hi.trans hm⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (hi ▸ minCoord_le_apply σ hσ t i) (minCoord_nonneg σ hσ t)

private theorem minCoord_eq_inv_card_iff {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    (t : Simplex σ) : minCoord σ (Finset.card_pos.mp (by omega)) t = 1 / (σ.card : ℝ) ↔
      t = barycenter σ hcard := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (by omega)
  constructor
  · intro hm
    have hle : ∀ i : σ, 1 / (σ.card : ℝ) ≤ t.val i := fun i ↦ hm ▸ minCoord_le_apply σ hσ t i
    have hsum_diff : ∑ i : σ, (t.val i - 1 / (σ.card : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, t.property.2]
      simp [hd_pos.ne']
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hle i)).mp hsum_diff
    ext i
    exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    apply le_antisymm (minCoord_le_inv_card σ hσ _)
    obtain ⟨i, hi⟩ := exists_apply_eq_minCoord σ hσ (barycenter σ hcard)
    rw [← hi]
    rfl

private noncomputable def radialTime {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    (t : Simplex σ) : Set.Icc (0 : ℝ) 1 := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (by omega)
  refine ⟨(σ.card : ℝ) * minCoord σ hσ t, mul_nonneg hd_pos.le (minCoord_nonneg σ hσ t), ?_⟩
  calc
    (σ.card : ℝ) * minCoord σ hσ t ≤ (σ.card : ℝ) * (1 / (σ.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (minCoord_le_inv_card σ hσ t) hd_pos.le
    _ = 1 := mul_one_div_cancel hd_pos.ne'

private theorem continuous_radialTime {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card) :
    Continuous (radialTime σ hcard) := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.mul (continuous_minCoord σ hσ)

private theorem radialTime_barycenter {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card) :
    radialTime σ hcard (barycenter σ hcard) = 1 := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (by omega)
  ext
  change (σ.card : ℝ) * minCoord σ hσ (barycenter σ hcard) = 1
  rw [(minCoord_eq_inv_card_iff σ hcard _).mpr rfl, mul_one_div_cancel hd_pos.ne']

private theorem radialTime_of_mem_boundary {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    {t : Simplex σ} (ht : t ∈ SimplexBoundary σ) : radialTime σ hcard t = 0 := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  ext
  change (σ.card : ℝ) * minCoord σ hσ t = 0
  rw [(minCoord_eq_zero_iff σ hσ t).mpr ht, mul_zero]

private theorem one_sub_radialTime_pos {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    {t : Simplex σ} (htb : t ≠ barycenter σ hcard) :
    0 < 1 - (radialTime σ hcard t : ℝ) := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (by omega)
  have hm_lt : minCoord σ hσ t < 1 / (σ.card : ℝ) :=
    lt_of_le_of_ne (minCoord_le_inv_card σ hσ t)
      (fun h ↦ htb ((minCoord_eq_inv_card_iff σ hcard t).mp h))
  have hlt : (σ.card : ℝ) * minCoord σ hσ t < 1 := by
    calc
      (σ.card : ℝ) * minCoord σ hσ t < (σ.card : ℝ) * (1 / (σ.card : ℝ)) :=
        mul_lt_mul_of_pos_left hm_lt hd_pos
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  exact sub_pos.mpr hlt

private noncomputable def radialProj {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    (t : Simplex σ) (htb : t ≠ barycenter σ hcard) : SimplexBoundary σ := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  set s : ℝ := 1 - (radialTime σ hcard t : ℝ)
  have hs_pos : 0 < s := one_sub_radialTime_pos σ hcard htb
  refine ⟨⟨fun i ↦ (t.val i - minCoord σ hσ t) / s,
    fun i ↦ div_nonneg (sub_nonneg.mpr (minCoord_le_apply σ hσ t i)) hs_pos.le, ?_⟩, ?_⟩
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, t.property.2, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul, ← div_eq_mul_inv]
    exact div_self hs_pos.ne'
  · obtain ⟨i, hi⟩ := exists_apply_eq_minCoord σ hσ t
    refine ⟨i, ?_⟩
    simp [hi]

private theorem radialProj_of_mem_boundary {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card)
    {t : Simplex σ} (ht : t ∈ SimplexBoundary σ) (htb : t ≠ barycenter σ hcard) :
    radialProj σ hcard t htb = ⟨t, ht⟩ := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  ext i
  change (t.val i - minCoord σ hσ t) / (1 - (radialTime σ hcard t : ℝ)) = t.val i
  rw [(minCoord_eq_zero_iff σ hσ t).mpr ht, radialTime_of_mem_boundary σ hcard ht]
  simp

private theorem continuousOn_radialProj {ι : Type*} (σ : Finset ι) (hcard : 2 ≤ σ.card) :
    ContinuousOn (fun p : {t : Simplex σ // t ≠ barycenter σ hcard} ↦
      radialProj σ hcard p.val p.property) Set.univ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
  have hnum : Continuous fun q : (Set.univ : Set {t : Simplex σ // t ≠ barycenter σ hcard}) ↦
      q.val.val.val i - minCoord σ hσ q.val.val :=
    ((continuous_apply i).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))).sub
      ((continuous_minCoord σ hσ).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  have hden : Continuous fun q : (Set.univ : Set {t : Simplex σ // t ≠ barycenter σ hcard}) ↦
      1 - (radialTime σ hcard q.val.val : ℝ) :=
    continuous_const.sub (continuous_subtypeVal.comp
      ((continuous_radialTime σ hcard).comp (continuous_subtypeVal.comp continuous_subtypeVal)))
  exact hnum.div hden fun q ↦ (one_sub_radialTime_pos σ hcard q.val.property).ne'

private noncomputable def extendSimplex {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) (σ : Finset ι) (hcard : σ.card = n + 2) :
    {φ : Simplex σ → Y // Continuous φ ∧ Set.range φ ⊆ F (σ.image y₀) ∧
      ∀ {τ : Finset ι} (hτ : τ.Nonempty) (hcardτ : τ.card ≤ n + 1) (hτσ : τ ⊆ σ)
        (t : Simplex τ), φ (zeroExtend hτσ t) = D.val τ hτ hcardτ t} := by
  have hσ : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard2 : 2 ≤ σ.card := by omega
  have : ContractibleSpace (F (σ.image y₀)) := F.contractible (hσ.image y₀)
  have hnull := id_nullhomotopic (F (σ.image y₀))
  let p : F (σ.image y₀) := Classical.choose hnull
  let H : ContinuousMap.Homotopy (ContinuousMap.id (F (σ.image y₀)))
      (ContinuousMap.const (F (σ.image y₀)) p) :=
    (Classical.choose_spec hnull).some
  let bdyPhi : SimplexBoundary σ → Y := boundaryMap D σ hcard
  have hbdyPhi_cont : Continuous bdyPhi := continuous_boundaryMap D σ hcard
  have hbdyPhi_mem : ∀ z : SimplexBoundary σ, bdyPhi z ∈ F (σ.image y₀) := fun z ↦
    range_boundaryMap_subset D σ hcard ⟨z, rfl⟩
  let b := barycenter σ hcard2
  let φ : Simplex σ → Y := fun t ↦
    if htb : t = b then p.val
    else (H (radialTime σ hcard2 t, ⟨bdyPhi (radialProj σ hcard2 t htb), hbdyPhi_mem _⟩)).val
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht₀ : t₀ = b
    · subst ht₀
      rw [ContinuousAt]
      have hφb : φ b = p.val := by
        dsimp only [φ]
        split_ifs with h
        · rfl
        · exact absurd rfl h
      rw [hφb]
      intro W hW
      rw [Filter.mem_map]
      obtain ⟨W₀, hW₀_sub, hW₀_open, hp_W₀⟩ := mem_nhds_iff.mp hW
      let K : Set (F (σ.image y₀)) :=
        Set.range fun z : SimplexBoundary σ ↦ (⟨bdyPhi z, hbdyPhi_mem z⟩ : F (σ.image y₀))
      have hK_comp : IsCompact K :=
        isCompact_range (hbdyPhi_cont.subtype_mk hbdyPhi_mem)
      let O : Set (Set.Icc (0 : ℝ) 1 × F (σ.image y₀)) := H ⁻¹' (Subtype.val ⁻¹' W₀)
      have hO_open : IsOpen O :=
        H.continuous.isOpen_preimage _ (isOpen_induced hW₀_open)
      have htube_sub : ({(1 : Set.Icc (0 : ℝ) 1)} ×ˢ K) ⊆ O := by
        rintro ⟨r, y⟩ ⟨hr, _⟩
        rw [Set.mem_singleton_iff] at hr
        subst hr
        change (H (1, y)).val ∈ W₀
        rw [H.apply_one y]
        exact hp_W₀
      obtain ⟨U_I, V_Z, hUI_open, _, h1_UI, hK_VZ, hrect⟩ :=
        generalized_tube_lemma isCompact_singleton hK_comp hO_open htube_sub
      have hUI_nhds : U_I ∈ 𝓝 (1 : Set.Icc (0 : ℝ) 1) := hUI_open.mem_nhds (h1_UI rfl)
      rw [← radialTime_barycenter σ hcard2] at hUI_nhds
      have hpre_nhds : radialTime σ hcard2 ⁻¹' U_I ∈ 𝓝 b :=
        (continuous_radialTime σ hcard2).continuousAt hUI_nhds
      refine Filter.mem_of_superset hpre_nhds fun t ht ↦ hW₀_sub ?_
      dsimp only [φ]
      split_ifs with htb
      · exact hp_W₀
      · exact hrect ⟨ht, hK_VZ ⟨radialProj σ hcard2 t htb, rfl⟩⟩
    · let U_off : Set (Simplex σ) := {t : Simplex σ | t ≠ b}
      have hopen : IsOpen U_off := isClosed_singleton.isOpen_compl
      let g_off : U_off → Y := fun q ↦
        (H (radialTime σ hcard2 q.val, ⟨bdyPhi (radialProj σ hcard2 q.val q.property),
          hbdyPhi_mem _⟩)).val
      have hg_off_cont : Continuous g_off := by
        refine continuous_subtypeVal.comp (H.continuous.comp (Continuous.prodMk ?_ ?_))
        · exact (continuous_radialTime σ hcard2).comp continuous_subtypeVal
        · refine Continuous.subtype_mk (hbdyPhi_cont.comp ?_) _
          have h1 := (continuousOn_iff_continuous_domRestrict.mp
            (continuousOn_radialProj σ hcard2))
          exact h1.comp (Continuous.subtype_mk continuous_id fun _ ↦ Set.mem_univ _)
      have hon : ContinuousOn φ U_off := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hg_off_cont.congr fun q ↦ ?_
        dsimp only [Set.domRestrict, φ, g_off]
        split_ifs with h
        · exact absurd h q.property
        · rfl
      exact (hopen.continuousOn_iff.mp hon) ht₀
  · rintro _ ⟨t, rfl⟩
    dsimp only [φ]
    split_ifs with htb
    · exact p.property
    · exact (H (radialTime σ hcard2 t, ⟨bdyPhi (radialProj σ hcard2 t htb),
      hbdyPhi_mem _⟩)).property
  · intro τ hτ hcardτ hτσ t
    have hne_σ : τ ≠ σ := by
      rintro rfl
      omega
    obtain ⟨j, hjσ, hjτ⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, hne_σ⟩)
    let k : σ := ⟨j, hjσ⟩
    have hz_k : (zeroExtend hτσ t).val k = 0 := zeroExtend_apply_of_notMem hτσ t hjτ
    have hz_bd : zeroExtend hτσ t ∈ SimplexBoundary σ := ⟨k, hz_k⟩
    have hz_ne_b : zeroExtend hτσ t ≠ b := by
      intro heq
      have hk_eq := congrArg (fun u : Simplex σ ↦ u.val k) heq
      rw [hz_k] at hk_eq
      change (0 : ℝ) = 1 / (σ.card : ℝ) at hk_eq
      have hd_pos : (0 : ℝ) < σ.card := Nat.cast_pos.mpr (by omega)
      linarith [one_div_pos.mpr hd_pos]
    have hτk : (σ.erase k.val).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem k.property]; omega
    have hτkcard : (σ.erase k.val).card ≤ n + 1 := by
      rw [Finset.card_erase_of_mem k.property]; omega
    have hτ_erase : τ ⊆ σ.erase j := Finset.subset_erase.mpr ⟨hτσ, hjτ⟩
    have h_rest : restrictErase σ k (zeroExtend hτσ t) hz_k = zeroExtend hτ_erase t := by
      ext r
      by_cases hrτ : r.val ∈ τ
      · rw [zeroExtend_apply_of_mem hτ_erase t hrτ]
        change (zeroExtend hτσ t).val ⟨r.val, Finset.mem_of_mem_erase r.property⟩ =
          t.val ⟨r.val, hrτ⟩
        exact zeroExtend_apply_of_mem hτσ t hrτ
      · rw [zeroExtend_apply_of_notMem hτ_erase t hrτ]
        change (zeroExtend hτσ t).val ⟨r.val, Finset.mem_of_mem_erase r.property⟩ = 0
        exact zeroExtend_apply_of_notMem hτσ t hrτ
    have hφ_z : φ (zeroExtend hτσ t) =
        (H (radialTime σ hcard2 (zeroExtend hτσ t),
          ⟨bdyPhi (radialProj σ hcard2 (zeroExtend hτσ t) hz_ne_b), hbdyPhi_mem _⟩)).val := by
      dsimp only [φ]
      split_ifs with h
      · exact absurd h hz_ne_b
      · rfl
    rw [hφ_z, radialProj_of_mem_boundary σ hcard2 hz_bd hz_ne_b,
      radialTime_of_mem_boundary σ hcard2 hz_bd]
    have happly0 := congrArg Subtype.val
      (H.apply_zero ⟨bdyPhi ⟨zeroExtend hτσ t, hz_bd⟩, hbdyPhi_mem ⟨zeroExtend hτσ t, hz_bd⟩⟩)
    change (H (0, ⟨bdyPhi ⟨zeroExtend hτσ t, hz_bd⟩, hbdyPhi_mem ⟨zeroExtend hτσ t, hz_bd⟩⟩)).val =
      bdyPhi ⟨zeroExtend hτσ t, hz_bd⟩ at happly0
    rw [happly0]
    change boundaryMap D σ hcard ⟨zeroExtend hτσ t, hz_bd⟩ = D.val τ hτ hcardτ t
    rw [boundaryMap_eq_of_zero D σ hcard ⟨zeroExtend hτσ t, hz_bd⟩ k hz_k hτk hτkcard,
      h_rest, D.property.2.2 hτ hτk hcardτ hτkcard hτ_erase t]

private noncomputable def stepSimplexData {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] {F : CStructure Y} {y₀ : ι → Y} {n : ℕ}
    (D : SimplexData F y₀ n) : SimplexData F y₀ (n + 1) := by
  refine ⟨fun σ hσ hcard ↦
    if hle : σ.card ≤ n + 1 then D.val σ hσ hle
    else (extendSimplex D σ (by omega)).val, ?_, ?_, ?_⟩
  · intro σ hσ hcard
    dsimp only
    split_ifs with hle
    · exact D.property.1 σ hσ hle
    · exact (extendSimplex D σ (by omega)).property.1
  · intro σ hσ hcard
    dsimp only
    split_ifs with hle
    · exact D.property.2.1 σ hσ hle
    · exact (extendSimplex D σ (by omega)).property.2.1
  · intro τ σ hτ hσ hcardτ hcardσ hτσ t
    dsimp only
    split_ifs with hσle hτle hτle
    · exact D.property.2.2 hτ hσ hτle hσle hτσ t
    · exact absurd ((Finset.card_le_card hτσ).trans hσle) hτle
    · exact (extendSimplex D σ (by omega)).property.2.2 hτ hτle hτσ t
    · have hτeq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
      subst hτeq
      rw [zeroExtend_refl]

private noncomputable def seqSimplexData {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) :
    ∀ n : ℕ, SimplexData F y₀ n
  | 0 => simplexDataZero F y₀
  | n + 1 => stepSimplexData (seqSimplexData F y₀ n)

private theorem seqSimplexData_eq_of_le {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) {m n : ℕ} (hmn : m ≤ n)
    (σ : Finset ι) (hσ : σ.Nonempty) (hcard : σ.card ≤ m + 1) :
    (seqSimplexData F y₀ n).val σ hσ (hcard.trans (Nat.add_le_add_right hmn 1)) =
      (seqSimplexData F y₀ m).val σ hσ hcard := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hcard_k : σ.card ≤ k + 1 := hcard.trans (Nat.add_le_add_right hmk 1)
    change (stepSimplexData (seqSimplexData F y₀ k)).val σ hσ _ = _
    dsimp only [stepSimplexData]
    split_ifs
    exact ih

private noncomputable def globalSimplexMap {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) (σ : Finset ι)
    (hσ : σ.Nonempty) : Simplex σ → Y :=
  (seqSimplexData F y₀ σ.card).val σ hσ (Nat.le_succ _)

private theorem continuous_globalSimplexMap {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) (σ : Finset ι)
    (hσ : σ.Nonempty) : Continuous (globalSimplexMap F y₀ σ hσ) :=
  (seqSimplexData F y₀ σ.card).property.1 σ hσ (Nat.le_succ _)

private theorem range_globalSimplexMap_subset {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) (σ : Finset ι)
    (hσ : σ.Nonempty) : Set.range (globalSimplexMap F y₀ σ hσ) ⊆ F (σ.image y₀) :=
  (seqSimplexData F y₀ σ.card).property.2.1 σ hσ (Nat.le_succ _)

private theorem globalSimplexMap_zeroExtend {ι Y : Type*} [DecidableEq ι] [DecidableEq Y]
    [TopologicalSpace Y] (F : CStructure Y) (y₀ : ι → Y) {τ σ : Finset ι}
    (hτ : τ.Nonempty) (hσ : σ.Nonempty) (hτσ : τ ⊆ σ) (t : Simplex τ) :
    globalSimplexMap F y₀ σ hσ (zeroExtend hτσ t) = globalSimplexMap F y₀ τ hτ t := by
  have hle : τ.card ≤ σ.card := Finset.card_le_card hτσ
  have hτ_le_σ1 : τ.card ≤ σ.card + 1 := hle.trans (Nat.le_succ _)
  calc
    globalSimplexMap F y₀ σ hσ (zeroExtend hτσ t)
        = (seqSimplexData F y₀ σ.card).val σ hσ (Nat.le_succ _) (zeroExtend hτσ t) := rfl
    _ = (seqSimplexData F y₀ σ.card).val τ hτ hτ_le_σ1 t :=
          (seqSimplexData F y₀ σ.card).property.2.2 hτ hσ hτ_le_σ1 (Nat.le_succ _) hτσ t
    _ = (seqSimplexData F y₀ τ.card).val τ hτ (Nat.le_succ _) t :=
          congrFun (seqSimplexData_eq_of_le F y₀ hle τ hτ (Nat.le_succ _)) t
    _ = globalSimplexMap F y₀ τ hτ t := rfl

/-! ### Main extension theorem -/

/-- **Horvath's Extension Theorem**: Let `A` be a nonempty closed subset of a metric space `X`,
let `(Y, F)` be an $mc$-space, and let `f : A → Y` be continuous. Then `f` admits a
continuous extension `g : C(X, Y)` whose image `Set.range g` is contained in every $F$-set
`E ⊆ Y` containing `Set.range f`. -/
theorem exists_continuous_extension_of_isMCSpace
    {X : Type*} [MetricSpace X] {Y : Type*} [TopologicalSpace Y]
    {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (F : CStructure Y) (hF : F.IsMCSpace)
    {f : A → Y} (hf : Continuous f) :
    ∃ g : C(X, Y), (∀ a : A, g a = f a) ∧
      ∀ E : Set Y, F.IsFSet E → Set.range f ⊆ E → Set.range g ⊆ E := by
  classical
  let U := (Aᶜ : Set X)
  have hinf_pos : ∀ u : U, 0 < Metric.infDist u.val A := fun u ↦
    (hA.notMem_iff_infDist_pos hAne).mp u.property
  let V : U → Set U := fun u ↦ {w : U | dist w.val u.val < Metric.infDist u.val A / 2}
  have hV_open : ∀ u : U, IsOpen (V u) := fun u ↦
    isOpen_lt (continuous_subtypeVal.dist continuous_const) continuous_const
  have hV_cover : (Set.univ : Set U) ⊆ ⋃ u : U, V u := by
    intro u _
    refine Set.mem_iUnion.mpr ⟨u, ?_⟩
    change dist u.val u.val < Metric.infDist u.val A / 2
    rw [dist_self]
    exact half_pos (hinf_pos u)
  obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hV_open hV_cover
  have hex_a : ∀ i : U, ∃ a ∈ A, dist i.val a < 2 * Metric.infDist i.val A := fun i ↦
    (Metric.infDist_lt_iff hAne).mp (lt_two_mul_self (hinf_pos i))
  choose a ha hdist_ai using hex_a
  let y₀ : U → Y := fun i ↦ f ⟨a i, ha i⟩
  let Φ := globalSimplexMap F y₀
  have hfin_ne : ∀ u : U, (ρ.finsupport u).Nonempty := by
    intro u
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum := ρ.sum_finsupport (Set.mem_univ u)
    rw [hempty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let weights : ∀ u : U, Simplex (ρ.finsupport u) := fun u ↦
    ⟨fun i ↦ ρ i.val u, fun i ↦ ρ.nonneg i.val u,
      (Finset.sum_coe_sort (ρ.finsupport u) (fun i ↦ ρ i u)).trans
        (ρ.sum_finsupport (Set.mem_univ u))⟩
  let gU : U → Y := fun u ↦ Φ (ρ.finsupport u) (hfin_ne u) (weights u)
  have hgU_cont : Continuous gU := by
    rw [continuous_iff_continuousAt]
    intro u₀
    let I : Finset U := ρ.fintsupport u₀
    have hI_ne : I.Nonempty := (hfin_ne u₀).mono (ρ.finsupport_subset_fintsupport u₀)
    let W₀ : Set U := {u : U | ρ.finsupport u ⊆ I}
    have hW₀_nhds : W₀ ∈ 𝓝 u₀ := ρ.eventually_finsupport_subset u₀
    let wI : W₀ → Simplex I := fun u ↦
      ⟨fun i : I ↦ ρ i.val u.val, fun i ↦ ρ.nonneg i.val u.val,
        (Finset.sum_coe_sort I (fun i ↦ ρ i u.val)).trans
          (ρ.sum_finsupport' (Set.mem_univ u.val) u.property)⟩
    have hwI_cont : Continuous wI :=
      Continuous.subtype_mk
        (continuous_pi fun i : I ↦ (ρ i.val).continuous.comp continuous_subtypeVal) _
    have h_agree : ∀ u : W₀, gU u.val = Φ I hI_ne (wI u) := by
      intro u
      have h_ze : zeroExtend u.property (weights u.val) = wI u := by
        ext i
        by_cases hi : i.val ∈ ρ.finsupport u.val
        · exact zeroExtend_apply_of_mem u.property (weights u.val) hi
        · rw [zeroExtend_apply_of_notMem u.property (weights u.val) hi]
          simp only [PartitionOfUnity.mem_finsupport, Function.mem_support, ne_eq,
            Decidable.not_not] at hi
          exact hi.symm
      change Φ (ρ.finsupport u.val) (hfin_ne u.val) (weights u.val) = Φ I hI_ne (wI u)
      rw [← h_ze]
      exact (globalSimplexMap_zeroExtend F y₀ (hfin_ne u.val) hI_ne u.property (weights u.val)).symm
    obtain ⟨O, hO_sub, hO_open, hu₀_O⟩ := mem_nhds_iff.mp hW₀_nhds
    let toW : O → W₀ := fun u ↦ ⟨u.val, hO_sub u.property⟩
    have htoW_cont : Continuous toW := Continuous.subtype_mk continuous_subtypeVal _
    have hon : ContinuousOn gU O := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact ((continuous_globalSimplexMap F y₀ I hI_ne).comp
        (hwI_cont.comp htoW_cont)).congr fun u ↦ (h_agree (toW u)).symm
    exact (hO_open.continuousOn_iff.mp hon) hu₀_O
  let gFun : X → Y := fun x ↦ if hx : x ∈ A then f ⟨x, hx⟩ else gU ⟨x, hx⟩
  have hgFun_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ A
    · rw [ContinuousAt]
      have hgx₀ : gFun x₀ = f ⟨x₀, hx₀⟩ := by
        dsimp only [gFun]
        split_ifs
        rfl
      rw [hgx₀]
      intro W hW
      rw [Filter.mem_map]
      obtain ⟨E, hE_nhds, hE_fset, hEW⟩ := hF (f ⟨x₀, hx₀⟩) W hW
      have hf_nhds : f ⁻¹' E ∈ 𝓝 (⟨x₀, hx₀⟩ : A) := hf.continuousAt hE_nhds
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hf_nhds
      obtain ⟨N, hN_nhds, hN_sub⟩ := hf_nhds
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hN_nhds
      refine Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (by linarith : 0 < δ / 6)) ?_
      intro x hxB
      have hdist_x : dist x x₀ < δ / 6 := Metric.mem_ball.mp hxB
      apply hEW
      by_cases hxA : x ∈ A
      · have hgx : gFun x = f ⟨x, hxA⟩ := by
          dsimp only [gFun]
          split_ifs
          rfl
        rw [hgx]
        exact hN_sub (hδ_sub (Metric.mem_ball.mpr (by linarith)))
      · have hgx : gFun x = gU ⟨x, hxA⟩ := by
          dsimp only [gFun]
          split_ifs
          rfl
        rw [hgx]
        let u : U := ⟨x, hxA⟩
        let σ := ρ.finsupport u
        have hσ_sub_E : (σ.image y₀ : Set Y) ⊆ E := by
          intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨i, hiσ, rfl⟩ := hy
          have hi_supp : u ∈ Function.support (ρ i) := (ρ.mem_finsupport u).mp hiσ
          have hi_ball : dist u.val i.val < Metric.infDist i.val A / 2 :=
            hρ_sub i (subset_tsupport _ hi_supp)
          have hinf_le : Metric.infDist i.val A ≤ dist u.val i.val + dist x x₀ := by
            calc
              Metric.infDist i.val A ≤ dist i.val x₀ := Metric.infDist_le_dist_of_mem hx₀
              _ ≤ dist i.val u.val + dist u.val x₀ := dist_triangle i.val u.val x₀
              _ = dist u.val i.val + dist x x₀ := by rw [dist_comm i.val u.val]
          have hinf_lt : Metric.infDist i.val A < 2 * dist x x₀ := by linarith
          have hdist_ai_x₀ : dist (a i) x₀ < δ := by
            calc
              dist (a i) x₀ ≤ dist (a i) i.val + dist i.val u.val + dist u.val x₀ :=
                dist_triangle4 (a i) i.val u.val x₀
              _ = dist i.val (a i) + dist u.val i.val + dist x x₀ := by
                rw [dist_comm (a i) i.val, dist_comm i.val u.val]
              _ < 2 * Metric.infDist i.val A + Metric.infDist i.val A / 2 + dist x x₀ := by
                linarith [hdist_ai i, hi_ball]
              _ < 6 * dist x x₀ := by linarith
              _ < δ := by linarith
          exact hN_sub (hδ_sub (Metric.mem_ball.mpr hdist_ai_x₀))
        exact hE_fset.2 ((hfin_ne u).image y₀) hσ_sub_E
          (range_globalSimplexMap_subset F y₀ σ (hfin_ne u) ⟨weights u, rfl⟩)
    · have hon : ContinuousOn gFun U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (hgU_cont.comp continuous_id).congr fun u ↦ ?_
        dsimp only [Set.domRestrict, gFun, Function.comp_apply, id_eq]
        split_ifs with h
        · exact absurd h u.property
        · rfl
      exact (hA.isOpen_compl.continuousOn_iff.mp hon) hx₀
  refine ⟨⟨gFun, hgFun_cont⟩, fun b ↦ ?_, fun E hE hfE ↦ ?_⟩
  · change gFun b.val = f b
    dsimp only [gFun]
    split_ifs with h
    · rfl
    · exact absurd b.property h
  · rintro _ ⟨x, rfl⟩
    by_cases hxA : x ∈ A
    · have hgx : gFun x = f ⟨x, hxA⟩ := by
        dsimp only [gFun]
        split_ifs
        rfl
      change gFun x ∈ E
      rw [hgx]
      exact hfE ⟨⟨x, hxA⟩, rfl⟩
    · have hgx : gFun x = gU ⟨x, hxA⟩ := by
        dsimp only [gFun]
        split_ifs
        rfl
      change gFun x ∈ E
      rw [hgx]
      let u : U := ⟨x, hxA⟩
      let σ := ρ.finsupport u
      have hσ_sub_E : (σ.image y₀ : Set Y) ⊆ E := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_image] at hy
        obtain ⟨i, _, rfl⟩ := hy
        exact hfE ⟨⟨a i, ha i⟩, rfl⟩
      exact hE.2 ((hfin_ne u).image y₀) hσ_sub_E
        (range_globalSimplexMap_subset F y₀ σ (hfin_ne u) ⟨weights u, rfl⟩)

end Extension

end CStructure

end Topology
