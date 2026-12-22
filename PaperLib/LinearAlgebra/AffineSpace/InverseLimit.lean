/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Mittag-Leffler Stabilization and Inverse Limits of Finite-Dimensional Affine Spaces

This module develops dimension rigidity, downward-directed minima, and antitone chain
stabilization for nonempty affine subspaces of finite-dimensional affine spaces over a division
ring $K$, and proves the Grothendieck--Bourbaki nonemptiness theorem for inverse limits of
nonempty finite-dimensional affine subspaces and affine spaces indexed by arbitrary (not
necessarily countable) directed preorders, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `AffineSubspace.coordZeroOne`: the affine hyperplane
  $\{v \in \mathbb{Q}^{n+1} \mid v(0) = 1\}$ in `Fin (n + 1) → ℚ`.
- `AffineSubspace.truncLinearMap`: coordinate truncation linear map
  $\mathbb{Q}^{n+1} \to \mathbb{Q}^{m+1}$ for $m \le n$.
- `AffineSubspace.finsuppOnesPrefix`: the affine subspace
  $\{v \in \mathbb{N} \to_0 \mathbb{Q} \mid \forall k < n,\ v(k) = 1\}$.

## Main results

- `AffineSubspace.eq_of_le_of_finrank_direction_le`,
  `AffineSubspace.eq_of_le_of_finrank_direction_eq`,
  `AffineSubspace.finrank_direction_lt_of_lt`: dimension rigidity for inclusions of nonempty
  affine subspaces over a division ring.
- `AffineSubspace.exists_isLeast_of_directedOn`, `AffineSubspace.sInf_mem_of_directedOn`,
  `AffineSubspace.sInf_nonempty_of_directedOn`, `AffineSubspace.exists_iInf_eq_of_directed`,
  `AffineSubspace.iInf_nonempty_of_directed`: every downward-directed nonempty family of nonempty
  affine subspaces of a finite-dimensional affine space has a minimum element and nonempty
  intersection.
- `AffineSubspace.exists_stabilizes_of_antitone`, `AffineSubspace.iInf_nonempty_of_antitone`,
  `AffineSubspace.exists_stabilizes_of_antitone_nat`: stabilization and nonemptiness of
  intersections for descending families and chains of nonempty finite-dimensional affine subspaces.
- `AffineSubspace.exists_image_stabilizes_of_finiteDimensional`: automatic Mittag-Leffler image
  stabilization for any directed inverse system of nonempty finite-dimensional affine subspaces.
- `AffineSubspace.nonempty_inverseLimit_of_finiteDimensional`: Grothendieck--Bourbaki
  nonemptiness theorem for directed inverse limits of nonempty finite-dimensional affine
  subspaces over a division ring, proved via Zorn's lemma with no countability assumption on the
  index preorder.
- `AffineSubspace.nonempty_inverseLimit_linear`,
  `AffineMap.nonempty_inverseLimit_of_finiteDimensional`: specializations to linear transition maps
  and to whole nonempty finite-dimensional affine spaces.
- `AffineSubspace.nonempty_inverseLimit_coordZeroOne`,
  `AffineSubspace.nontrivial_inverseLimit_coordZeroOne`,
  `AffineSubspace.coordZeroOne_def`, `AffineSubspace.coe_coordZeroOne`,
  `AffineSubspace.mem_coordZeroOne_iff`, `AffineSubspace.coordZeroOne_nonempty`,
  `AffineSubspace.zero_notMem_coordZeroOne`, `AffineSubspace.instNontrivialCoordZeroOne`,
  `AffineSubspace.truncLinearMap_def`, `AffineSubspace.truncLinearMap_apply`: API and concrete
  nontrivial finite-dimensional inverse system of non-linear affine hyperplanes.
- `AffineSubspace.finsuppOnesPrefix_def`, `AffineSubspace.coe_finsuppOnesPrefix`,
  `AffineSubspace.mem_finsuppOnesPrefix_iff`, `AffineSubspace.finsuppOnesPrefix_nonempty`,
  `AffineSubspace.instNontrivialFinsuppOnesPrefix`, `AffineSubspace.antitone_finsuppOnesPrefix`,
  `AffineSubspace.iInf_finsuppOnesPrefix_eq_bot`,
  `AffineSubspace.not_exists_inverseLimit_finsuppOnesPrefix`,
  `AffineSubspace.not_finiteDimensional_finsupp_nat_rat`: infinite-dimensional counterexample over
  $\mathbb{Q}$ demonstrating sharpness of the `FiniteDimensional` hypothesis.

## References

- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann, Paris /
  Addison-Wesley, Reading, Mass., 1966.
- N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998,
  ISBN `3-540-64243-9`.
- A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique : III. Étude cohomologique
  des faisceaux cohérents, Première partie*, Publ. Math. Inst. Hautes Études Sci. **11** (1961),
  5–167, `doi:10.1007/bf02684890` (Ch. 0, §13, Mittag-Leffler condition for projective systems).
* Tullio Ceccherini-Silberstein, Michel Coornaert, Xuan Kien Phung, *On linear shifts of finite
  type and their endomorphisms*, arXiv:2011.14191 (2020) (source licensed under CC0 1.0).

## Tags

affine space, affine subspace, inverse limit, projective limit, Mittag-Leffler condition,
dimension rigidity, finite-dimensional
-/

public section

section DirectedMinima

namespace AffineSubspace

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- If a nonempty affine subspace $A$ is contained in an affine subspace $B$ whose direction
submodule is finite-dimensional and satisfies $\dim_K(\overrightarrow{B}) \le
\dim_K(\overrightarrow{A})$, then $A = B$. -/
theorem eq_of_le_of_finrank_direction_le {A B : AffineSubspace K P}
    [FiniteDimensional K B.direction] (hle : A ≤ B) (hA : (A : Set P).Nonempty)
    (hfr : Module.finrank K B.direction ≤ Module.finrank K A.direction) : A = B :=
  eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_le (direction_le hle) hfr) hA hle

/-- If a nonempty affine subspace $A$ is contained in an affine subspace $B$ whose direction
submodule is finite-dimensional and has the same `Module.finrank`, then $A = B$. -/
theorem eq_of_le_of_finrank_direction_eq {A B : AffineSubspace K P}
    [FiniteDimensional K B.direction] (hle : A ≤ B) (hA : (A : Set P).Nonempty)
    (hfr : Module.finrank K A.direction = Module.finrank K B.direction) : A = B :=
  eq_of_le_of_finrank_direction_le hle hA hfr.ge

/-- A strict inclusion $A < B$ of nonempty affine subspaces with finite-dimensional
`B.direction` strictly decreases the `Module.finrank` of the direction submodule. -/
theorem finrank_direction_lt_of_lt {A B : AffineSubspace K P}
    [FiniteDimensional K B.direction] (hlt : A < B) (hA : (A : Set P).Nonempty) :
    Module.finrank K A.direction < Module.finrank K B.direction := by
  refine lt_of_le_of_ne (Submodule.finrank_mono (direction_le hlt.le)) ?_
  intro hfr
  exact hlt.ne (eq_of_le_of_finrank_direction_eq hlt.le hA hfr)

section FiniteDimensionalAmbient

variable [FiniteDimensional K V]

/-- Every downward-directed nonempty family of nonempty affine subspaces of a finite-dimensional
affine space over a division ring has a least element. -/
theorem exists_isLeast_of_directedOn {S : Set (AffineSubspace K P)} (hS : S.Nonempty)
    (hne : ∀ A ∈ S, (A : Set P).Nonempty) (hdir : DirectedOn (· ≥ ·) S) :
    ∃ A, IsLeast S A := by
  classical
  have hD : ∃ d : ℕ, ∃ A ∈ S, Module.finrank K A.direction = d := by
    obtain ⟨A, hA⟩ := hS
    exact ⟨Module.finrank K A.direction, A, hA, rfl⟩
  let d₀ := Nat.find hD
  obtain ⟨A, hAS, hAfr⟩ := Nat.find_spec hD
  refine ⟨A, hAS, fun B hBS ↦ ?_⟩
  obtain ⟨C, hCS, hCA, hCB⟩ := hdir A hAS B hBS
  have hd_le : d₀ ≤ Module.finrank K C.direction := Nat.find_min' hD ⟨C, hCS, rfl⟩
  have hCA_eq : C = A :=
    eq_of_le_of_finrank_direction_le hCA (hne C hCS) (hAfr.trans_le hd_le)
  exact hCA_eq ▸ hCB

/-- The infimum of a downward-directed nonempty family of nonempty affine subspaces of a
finite-dimensional affine space over a division ring belongs to the family. -/
theorem sInf_mem_of_directedOn {S : Set (AffineSubspace K P)} (hS : S.Nonempty)
    (hne : ∀ A ∈ S, (A : Set P).Nonempty) (hdir : DirectedOn (· ≥ ·) S) :
    sInf S ∈ S := by
  obtain ⟨A, hAS, hmin⟩ := exists_isLeast_of_directedOn hS hne hdir
  have hsInf : sInf S = A := le_antisymm (sInf_le hAS) (le_sInf hmin)
  exact hsInf ▸ hAS

/-- The infimum (intersection) of a downward-directed nonempty family of nonempty affine subspaces
of a finite-dimensional affine space over a division ring is nonempty. -/
theorem sInf_nonempty_of_directedOn {S : Set (AffineSubspace K P)} (hS : S.Nonempty)
    (hne : ∀ A ∈ S, (A : Set P).Nonempty) (hdir : DirectedOn (· ≥ ·) S) :
    ((sInf S : AffineSubspace K P) : Set P).Nonempty :=
  hne _ (sInf_mem_of_directedOn hS hne hdir)

/-- Every downward-directed indexed family of nonempty affine subspaces of a finite-dimensional
affine space over a division ring attains its infimum at some index. -/
theorem exists_iInf_eq_of_directed {ι : Type*} [Nonempty ι] {A : ι → AffineSubspace K P}
    (hne : ∀ i, (A i : Set P).Nonempty) (hdir : Directed (· ≥ ·) A) :
    ∃ i₀, ⨅ i, A i = A i₀ := by
  have hmem : sInf (Set.range A) ∈ Set.range A :=
    sInf_mem_of_directedOn (Set.range_nonempty A)
      (by rintro _ ⟨i, rfl⟩; exact hne i)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        obtain ⟨k, hki, hkj⟩ := hdir i j
        exact ⟨A k, ⟨k, rfl⟩, hki, hkj⟩)
  obtain ⟨i₀, hi₀⟩ := hmem
  exact ⟨i₀, hi₀.symm⟩

/-- The infimum of a downward-directed indexed family of nonempty affine subspaces of a
finite-dimensional affine space over a division ring is nonempty. -/
theorem iInf_nonempty_of_directed {ι : Type*} [Nonempty ι] {A : ι → AffineSubspace K P}
    (hne : ∀ i, (A i : Set P).Nonempty) (hdir : Directed (· ≥ ·) A) :
    ((⨅ i, A i : AffineSubspace K P) : Set P).Nonempty := by
  obtain ⟨i₀, hi₀⟩ := exists_iInf_eq_of_directed hne hdir
  exact hi₀ ▸ hne i₀

/-- Every antitone family of nonempty affine subspaces of a finite-dimensional affine space indexed
by a nonempty directed preorder stabilizes above some index and attains its infimum there. -/
theorem exists_stabilizes_of_antitone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {A : ι → AffineSubspace K P} (hanti : Antitone A) (hne : ∀ i, (A i : Set P).Nonempty) :
    ∃ i₀, (∀ j, i₀ ≤ j → A j = A i₀) ∧ ⨅ i, A i = A i₀ := by
  have hdir : Directed (· ≥ ·) A := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hanti hik, hanti hjk⟩
  obtain ⟨i₀, hi₀⟩ := exists_iInf_eq_of_directed hne hdir
  refine ⟨i₀, fun j hij ↦ le_antisymm (hanti hij) ?_, hi₀⟩
  rw [← hi₀]
  exact iInf_le A j

/-- The infimum of an antitone family of nonempty affine subspaces of a finite-dimensional affine
space indexed by a nonempty directed preorder is nonempty. -/
theorem iInf_nonempty_of_antitone {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {A : ι → AffineSubspace K P} (hanti : Antitone A) (hne : ∀ i, (A i : Set P).Nonempty) :
    ((⨅ i, A i : AffineSubspace K P) : Set P).Nonempty := by
  obtain ⟨i₀, _, hi₀⟩ := exists_stabilizes_of_antitone hanti hne
  exact hi₀ ▸ hne i₀

/-- Every descending chain $A_0 \ge A_1 \ge \cdots$ of nonempty affine subspaces of a
finite-dimensional affine space over a division ring eventually stabilizes and has nonempty
infimum. -/
theorem exists_stabilizes_of_antitone_nat {A : ℕ → AffineSubspace K P} (hanti : Antitone A)
    (hne : ∀ n, (A n : Set P).Nonempty) :
    ∃ N, (∀ n, N ≤ n → A n = A N) ∧ ⨅ n, A n = A N :=
  exists_stabilizes_of_antitone hanti hne

end FiniteDimensionalAmbient

end AffineSubspace

end DirectedMinima

section InverseLimit

section AffineSystem

variable {K I : Type*} [DivisionRing K] [Preorder I] [IsDirectedOrder I]
variable {V : I → Type*} {P : I → Type*}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, AddTorsor (V i) (P i)]

namespace AffineSubspace

private lemma directed_image_family
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    (X : ∀ i, AffineSubspace K (P i))
    (hmap : ∀ {i j : I} (hij : i ≤ j), Set.MapsTo (f hij) (X j) (X i))
    (i : I) :
    Directed (· ≥ ·) (fun j : {j : I // i ≤ j} ↦ (X j.val).map (f j.property)) := by
  rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
  obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge j₁ j₂
  refine ⟨⟨k, hj₁.trans hk₁⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f hk₁ z, hmap hk₁ hz, f_comp hj₁ hk₁ z⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f hk₂ z, hmap hk₂ hz, f_comp hj₂ hk₂ z⟩

variable [∀ i, FiniteDimensional K (V i)]

/-- Every directed inverse system of nonempty finite-dimensional affine subspaces over a division
ring satisfies the Mittag-Leffler image stabilization condition at every index $i$: there exists
$j_0 \ge i$ at which the descending family of transition images $(X_j).\mathrm{map}(f_{i, j})$
attains its infimum and stabilizes for all $k \ge j_0$. -/
theorem exists_image_stabilizes_of_finiteDimensional
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    (X : ∀ i, AffineSubspace K (P i))
    (hX : ∀ i, (X i : Set (P i)).Nonempty)
    (hmap : ∀ {i j : I} (hij : i ≤ j), Set.MapsTo (f hij) (X j) (X i))
    (i : I) :
    ∃ (j₀ : I) (hij₀ : i ≤ j₀),
      (∀ (k : I) (hjk : j₀ ≤ k), (X k).map (f (hij₀.trans hjk)) = (X j₀).map (f hij₀)) ∧
      (⨅ j : {j : I // i ≤ j}, (X j.val).map (f j.property)) = (X j₀).map (f hij₀) := by
  have : Nonempty {j : I // i ≤ j} := ⟨⟨i, le_rfl⟩⟩
  have hne : ∀ j : {j : I // i ≤ j},
      (((X j.val).map (f j.property) : AffineSubspace K (P i)) : Set (P i)).Nonempty :=
    fun j ↦ (hX j.val).image (f j.property)
  have hdir := directed_image_family f f_comp X hmap i
  obtain ⟨⟨j₀, hij₀⟩, hj₀⟩ := exists_iInf_eq_of_directed hne hdir
  refine ⟨j₀, hij₀, fun k hjk ↦ le_antisymm ?_ ?_, hj₀⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨f hjk z, hmap hjk hz, f_comp hij₀ hjk z⟩
  · rw [← hj₀]
    exact iInf_le (fun j : {j : I // i ≤ j} ↦ (X j.val).map (f j.property)) ⟨k, hij₀.trans hjk⟩

private lemma map_eq_self_of_id
    {Q : Type*} {W : Type*} [AddCommGroup W] [Module K W] [AddTorsor W Q]
    (g : Q →ᵃ[K] Q) (hg : ∀ x, g x = x) (s : AffineSubspace K Q) :
    s.map g = s := by
  ext x
  simp only [mem_map, hg, exists_eq_right]

omit [IsDirectedOrder I] in
private def compatibleSubsystems
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (X : ∀ i, AffineSubspace K (P i)) : Set (∀ i, AffineSubspace K (P i)) :=
  {Y | (∀ i, Y i ≤ X i) ∧ (∀ i, (Y i : Set (P i)).Nonempty) ∧
    ∀ {i j : I} (hij : i ≤ j), Set.MapsTo (f hij) (Y j) (Y i)}

omit [IsDirectedOrder I] in
private lemma zorn_lowerBound_compatibleSubsystems
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (X : ∀ i, AffineSubspace K (P i))
    {c : Set (∀ i, AffineSubspace K (P i))}
    (hc𝒮 : c ⊆ compatibleSubsystems f X)
    (hcChain : IsChain (· ≥ ·) c) {Y₀ : ∀ i, AffineSubspace K (P i)} (hY₀ : Y₀ ∈ c) :
    ∃ L ∈ compatibleSubsystems f X, ∀ Y ∈ c, L ≤ Y := by
  let L : ∀ i, AffineSubspace K (P i) := fun i ↦ sInf ((fun Y ↦ Y i) '' c)
  have hL_mem : ∀ i, L i ∈ (fun Y : ∀ i, AffineSubspace K (P i) ↦ Y i) '' c := fun i ↦ by
    refine sInf_mem_of_directedOn ⟨Y₀ i, Y₀, hY₀, rfl⟩ ?_ ?_
    · rintro _ ⟨Y, hYc, rfl⟩
      exact (hc𝒮 hYc).2.1 i
    · rintro _ ⟨Y₁, hY₁, rfl⟩ _ ⟨Y₂, hY₂, rfl⟩
      rcases hcChain.total hY₁ hY₂ with hle | hle
      · exact ⟨Y₂ i, ⟨Y₂, hY₂, rfl⟩, hle i, le_rfl⟩
      · exact ⟨Y₁ i, ⟨Y₁, hY₁, rfl⟩, le_rfl, hle i⟩
  refine ⟨L, ⟨?_, ?_, ?_⟩, fun Y hYc i ↦ sInf_le ⟨Y, hYc, rfl⟩⟩
  · intro i
    obtain ⟨Y, hYc, hYi⟩ := hL_mem i
    exact hYi ▸ (hc𝒮 hYc).1 i
  · intro i
    obtain ⟨Y, hYc, hYi⟩ := hL_mem i
    exact hYi ▸ (hc𝒮 hYc).2.1 i
  · intro i j hij x hx
    change f hij x ∈ sInf ((fun Y : ∀ i, AffineSubspace K (P i) ↦ Y i) '' c)
    rw [mem_sInf_iff]
    rintro _ ⟨Y, hYc, rfl⟩
    have hxY : x ∈ Y j :=
      sInf_le (s := (fun Y : ∀ i, AffineSubspace K (P i) ↦ Y j) '' c) ⟨Y, hYc, rfl⟩ hx
    exact (hc𝒮 hYc).2.2 hij hxY

private lemma minimal_maps_surjective
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_id : ∀ (i : I) (x : P i), f le_rfl x = x)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    {X M : ∀ i, AffineSubspace K (P i)}
    (hM𝒮 : M ∈ compatibleSubsystems f X)
    (hMmin : ∀ Y ∈ compatibleSubsystems f X, Y ≤ M → M ≤ Y)
    {i j : I} (hij : i ≤ j) {x : P i} (hx : x ∈ M i) :
    ∃ y ∈ M j, f hij y = x := by
  let M' : ∀ i, AffineSubspace K (P i) :=
    fun i ↦ ⨅ j : {j : I // i ≤ j}, (M j.val).map (f j.property)
  have hM'_le_M : M' ≤ M := fun i ↦
    (iInf_le (fun j : {j : I // i ≤ j} ↦ (M j.val).map (f j.property)) ⟨i, le_rfl⟩).trans_eq
      (map_eq_self_of_id (f le_rfl) (f_id i) (M i))
  have hM'𝒮 : M' ∈ compatibleSubsystems f X := by
    refine ⟨fun i ↦ (hM'_le_M i).trans (hM𝒮.1 i), fun i ↦ ?_, fun {i j} hij x hx ↦ ?_⟩
    · obtain ⟨j₀, hij₀, _, hj₀⟩ :=
        exists_image_stabilizes_of_finiteDimensional f f_comp M hM𝒮.2.1 hM𝒮.2.2 i
      change ((⨅ j : {j : I // i ≤ j}, (M j.val).map (f j.property) :
        AffineSubspace K (P i)) : Set (P i)).Nonempty
      rw [hj₀]
      exact (hM𝒮.2.1 j₀).image (f hij₀)
    · change f hij x ∈ ⨅ k : {k : I // i ≤ k}, (M k.val).map (f k.property)
      rw [mem_iInf_iff]
      rintro ⟨k, hik⟩
      obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
      have hxl : x ∈ (M l).map (f hjl) :=
        (iInf_le (fun u : {u : I // j ≤ u} ↦ (M u.val).map (f u.property)) ⟨l, hjl⟩) hx
      obtain ⟨z, hz, rfl⟩ := hxl
      refine ⟨f hkl z, hM𝒮.2.2 hkl hz, ?_⟩
      rw [f_comp hij hjl z, f_comp hik hkl z]
  have hM'_eq : M' = M := le_antisymm hM'_le_M (hMmin M' hM'𝒮 hM'_le_M)
  have hx' : x ∈ M' i := hM'_eq.symm ▸ hx
  exact (iInf_le (fun u : {u : I // i ≤ u} ↦ (M u.val).map (f u.property)) ⟨j, hij⟩) hx'

omit [∀ i, FiniteDimensional K (V i)] in
private lemma minimal_fiber_subsingleton
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    {X M : ∀ i, AffineSubspace K (P i)}
    (hM𝒮 : M ∈ compatibleSubsystems f X)
    (hMmin : ∀ Y ∈ compatibleSubsystems f X, Y ≤ M → M ≤ Y)
    (hMsurj : ∀ {i j : I} (hij : i ≤ j) (x : P i), x ∈ M i → ∃ y ∈ M j, f hij y = x)
    (i₀ : I) {x₀ x : P i₀} (hx₀ : x₀ ∈ M i₀) (hx : x ∈ M i₀) : x = x₀ := by
  let F : ∀ (i k : I), i ≤ k → i₀ ≤ k → AffineSubspace K (P i) :=
    fun _ _ hik hi₀k ↦ (M _ ⊓ (mk' x₀ (⊥ : Submodule K (V i₀))).comap (f hi₀k)).map (f hik)
  have hF_step : ∀ (i k l : I) (hik : i ≤ k) (hi₀k : i₀ ≤ k) (hkl : k ≤ l),
      F i l (hik.trans hkl) (hi₀k.trans hkl) = F i k hik hi₀k := by
    intro i k l hik hi₀k hkl
    ext y
    simp only [F, mem_map, mem_inf_iff, mem_comap, mem_mk', Submodule.mem_bot,
      vsub_eq_zero_iff_eq]
    constructor
    · rintro ⟨w, ⟨hwM, hw0⟩, rfl⟩
      refine ⟨f hkl w, ⟨hM𝒮.2.2 hkl hwM, ?_⟩, f_comp hik hkl w⟩
      rw [f_comp hi₀k hkl w, hw0]
    · rintro ⟨z, ⟨hzM, hz0⟩, rfl⟩
      obtain ⟨w, hwM, rfl⟩ := hMsurj hkl z hzM
      exact ⟨w, ⟨hwM, by rw [← f_comp hi₀k hkl w, hz0]⟩, (f_comp hik hkl w).symm⟩
  let N : ∀ i, AffineSubspace K (P i) := fun i ↦
    let h := exists_ge_ge i i₀
    F i h.choose h.choose_spec.1 h.choose_spec.2
  have hN_eq : ∀ (i k : I) (hik : i ≤ k) (hi₀k : i₀ ≤ k), N i = F i k hik hi₀k := by
    intro i k hik hi₀k
    let h := exists_ge_ge i i₀
    obtain ⟨l, hkl₁, hkl₂⟩ := exists_ge_ge h.choose k
    calc
      N i = F i l (h.choose_spec.1.trans hkl₁) (h.choose_spec.2.trans hkl₁) :=
        (hF_step i h.choose l h.choose_spec.1 h.choose_spec.2 hkl₁).symm
      _ = F i k hik hi₀k := hF_step i k l hik hi₀k hkl₂
  have hN_le_M : N ≤ M := fun i ↦ by
    obtain ⟨k, hik, hi₀k⟩ := exists_ge_ge i i₀
    rw [hN_eq i k hik hi₀k]
    rintro _ ⟨z, ⟨hzM, _⟩, rfl⟩
    exact hM𝒮.2.2 hik hzM
  have hN𝒮 : N ∈ compatibleSubsystems f X := by
    refine ⟨fun i ↦ (hN_le_M i).trans (hM𝒮.1 i), fun i ↦ ?_, fun {i j} hij y hy ↦ ?_⟩
    · obtain ⟨k, hik, hi₀k⟩ := exists_ge_ge i i₀
      obtain ⟨z, hzM, hz0⟩ := hMsurj hi₀k x₀ hx₀
      rw [hN_eq i k hik hi₀k]
      refine ⟨f hik z, z, ⟨hzM, ?_⟩, rfl⟩
      change f hi₀k z ∈ mk' x₀ (⊥ : Submodule K (V i₀))
      rw [mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
      exact hz0
    · obtain ⟨k, hjk, hi₀k⟩ := exists_ge_ge j i₀
      rw [hN_eq j k hjk hi₀k] at hy
      rw [hN_eq i k (hij.trans hjk) hi₀k]
      obtain ⟨z, ⟨hzM, hz0⟩, rfl⟩ := hy
      exact ⟨z, ⟨hzM, hz0⟩, (f_comp hij hjk z).symm⟩
  have hN_eq_M : N = M := le_antisymm hN_le_M (hMmin N hN𝒮 hN_le_M)
  have hxN : x ∈ N i₀ := hN_eq_M.symm ▸ hx
  rw [hN_eq i₀ i₀ le_rfl le_rfl] at hxN
  obtain ⟨z, ⟨_, hz0⟩, hzx⟩ := hxN
  have hz0' : f le_rfl z = x₀ := by
    change f le_rfl z ∈ mk' x₀ (⊥ : Submodule K (V i₀)) at hz0
    rwa [mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hz0
  exact hzx.symm.trans hz0'

/-- Grothendieck--Bourbaki nonemptiness theorem for inverse limits of nonempty finite-dimensional
affine subspaces over a division ring: for any directed preorder $I$ (with no countability
assumption), any functorial inverse system of affine transition maps between finite-dimensional
affine spaces, and any compatible family of nonempty affine subspaces $X_i \subseteq P_i$, the
inverse limit $\varprojlim_{i \in I} X_i$ is nonempty. -/
theorem nonempty_inverseLimit_of_finiteDimensional
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_id : ∀ (i : I) (x : P i), f le_rfl x = x)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    (X : ∀ i, AffineSubspace K (P i))
    (hX : ∀ i, (X i : Set (P i)).Nonempty)
    (hmap : ∀ {i j : I} (hij : i ≤ j), Set.MapsTo (f hij) (X j) (X i)) :
    ∃ c : ∀ i, P i, (∀ i, c i ∈ X i) ∧ ∀ {i j : I} (hij : i ≤ j), f hij (c j) = c i := by
  classical
  -- Step 1: Apply Zorn's lemma to obtain a minimal compatible nonempty subsystem `M ≤ X`.
  have hX𝒮 : X ∈ compatibleSubsystems f X := ⟨fun _ ↦ le_rfl, hX, @hmap⟩
  obtain ⟨M, _hMX, hM𝒮, hMmin⟩ := zorn_ge_nonempty₀ (compatibleSubsystems f X)
    (fun _ hc𝒮 hcChain _ hY₀ ↦ zorn_lowerBound_compatibleSubsystems f X hc𝒮 hcChain hY₀)
    X hX𝒮
  -- Step 2: Minimality forces surjective transitions and singleton fibers on `M`.
  have hMsurj : ∀ {i j : I} (hij : i ≤ j) (x : P i), x ∈ M i → ∃ y ∈ M j, f hij y = x :=
    fun hij _ hx ↦ minimal_maps_surjective f f_id f_comp hM𝒮 hMmin hij hx
  have hMsub : ∀ (i₀ : I) {x₀ x : P i₀}, x₀ ∈ M i₀ → x ∈ M i₀ → x = x₀ :=
    fun i₀ {_ _} hx₀ hx ↦ minimal_fiber_subsingleton f f_comp hM𝒮 hMmin hMsurj i₀ hx₀ hx
  -- Step 3: Pick the unique point in each `M i`; compatibility is immediate.
  refine ⟨fun i ↦ (hM𝒮.2.1 i).some, fun i ↦ hM𝒮.1 i (hM𝒮.2.1 i).some_mem, fun {i j} hij ↦ ?_⟩
  exact hMsub i (hM𝒮.2.1 i).some_mem (hM𝒮.2.2 hij (hM𝒮.2.1 j).some_mem)

/-- Specialization of `AffineSubspace.nonempty_inverseLimit_of_finiteDimensional` to linear
transition maps between finite-dimensional left $K$-vector spaces over a division ring $K$:
any compatible family of nonempty affine subspaces $X_i \subseteq V_i$ has nonempty inverse
limit. -/
theorem nonempty_inverseLimit_linear
    (f : ∀ {i j : I}, i ≤ j → V j →ₗ[K] V i)
    (f_id : ∀ (i : I) (x : V i), f le_rfl x = x)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : V k),
      f hij (f hjk x) = f (hij.trans hjk) x)
    (X : ∀ i, AffineSubspace K (V i))
    (hX : ∀ i, (X i : Set (V i)).Nonempty)
    (hmap : ∀ {i j : I} (hij : i ≤ j), Set.MapsTo (f hij) (X j) (X i)) :
    ∃ c : ∀ i, V i, (∀ i, c i ∈ X i) ∧ ∀ {i j : I} (hij : i ≤ j), f hij (c j) = c i :=
  nonempty_inverseLimit_of_finiteDimensional (fun hij ↦ (f hij).toAffineMap) f_id f_comp X hX hmap

end AffineSubspace

namespace AffineMap

variable [∀ i, FiniteDimensional K (V i)]

/-- Specialization of `AffineSubspace.nonempty_inverseLimit_of_finiteDimensional` to whole
nonempty finite-dimensional affine spaces over a division ring: every directed inverse system of
nonempty finite-dimensional affine spaces and affine transition maps has nonempty inverse limit. -/
theorem nonempty_inverseLimit_of_finiteDimensional
    [∀ i, Nonempty (P i)]
    (f : ∀ {i j : I}, i ≤ j → P j →ᵃ[K] P i)
    (f_id : ∀ (i : I) (x : P i), f le_rfl x = x)
    (f_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f hij (f hjk x) = f (hij.trans hjk) x) :
    ∃ c : ∀ i, P i, ∀ {i j : I} (hij : i ≤ j), f hij (c j) = c i := by
  obtain ⟨c, _, hcompat⟩ :=
    AffineSubspace.nonempty_inverseLimit_of_finiteDimensional f f_id f_comp (fun _ ↦ ⊤)
      (fun i ↦ by
        obtain ⟨p⟩ := ‹∀ i, Nonempty (P i)› i
        exact ⟨p, trivial⟩)
      (fun _ _ _ ↦ trivial)
  exact ⟨c, @hcompat⟩

end AffineMap

end AffineSystem

end InverseLimit

section ConcreteWitnesses

namespace AffineSubspace

/-- The affine hyperplane $\{v \in \mathbb{Q}^{n+1} \mid v(0) = 1\}$ in `Fin (n + 1) → ℚ`, used
as a concrete non-linear affine subspace witness for finite-dimensional inverse limits. -/
@[expose] def coordZeroOne (n : ℕ) : AffineSubspace ℚ (Fin (n + 1) → ℚ) where
  carrier := {v | v 0 = 1}
  smul_vsub_vadd_mem' c v₁ v₂ v₃ hv₁ hv₂ hv₃ := by
    change c * (v₁ 0 - v₂ 0) + v₃ 0 = 1
    rw [hv₁, hv₂, hv₃]
    ring

/-- Definitional unfolding of `AffineSubspace.coordZeroOne`. -/
lemma coordZeroOne_def (n : ℕ) :
    coordZeroOne n =
      { carrier := {v : Fin (n + 1) → ℚ | v 0 = 1}
        smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ hv₁ hv₂ hv₃ ↦ by
          change c * (v₁ 0 - v₂ 0) + v₃ 0 = 1
          rw [hv₁, hv₂, hv₃]
          ring } :=
  rfl

/-- The underlying set of `AffineSubspace.coordZeroOne n` is `{v | v 0 = 1}`. -/
@[simp, grind =]
lemma coe_coordZeroOne (n : ℕ) :
    (coordZeroOne n : Set (Fin (n + 1) → ℚ)) = {v | v 0 = 1} :=
  rfl

/-- Membership characterization for `AffineSubspace.coordZeroOne`. -/
@[simp, grind =]
lemma mem_coordZeroOne_iff (n : ℕ) (v : Fin (n + 1) → ℚ) :
    v ∈ coordZeroOne n ↔ v 0 = 1 :=
  Iff.rfl

/-- Every hyperplane `AffineSubspace.coordZeroOne n` is nonempty (containing the all-ones
vector). -/
lemma coordZeroOne_nonempty (n : ℕ) :
    (coordZeroOne n : Set (Fin (n + 1) → ℚ)).Nonempty :=
  ⟨fun _ ↦ 1, rfl⟩

/-- The zero vector does not lie in `AffineSubspace.coordZeroOne n`, certifying that it is a
genuine non-linear affine translate. -/
lemma zero_notMem_coordZeroOne (n : ℕ) : (0 : Fin (n + 1) → ℚ) ∉ coordZeroOne n := by
  simp

/-- For every $n \in \mathbb{N}$, `AffineSubspace.coordZeroOne (n + 1)` is nontrivial (contains
at least two distinct points). -/
instance instNontrivialCoordZeroOne (n : ℕ) : Nontrivial (coordZeroOne (n + 1)) := by
  refine ⟨⟨fun _ ↦ 1, rfl⟩, ⟨fun i ↦ if i = 0 then 1 else 0, by simp⟩, ?_⟩
  intro h
  have h1 := congr_fun (congr_arg Subtype.val h) 1
  change (1 : ℚ) = (if (1 : Fin (n + 2)) = 0 then (1 : ℚ) else 0) at h1
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by simp)] at h1
  exact one_ne_zero h1

/-- Coordinate truncation linear map $\mathbb{Q}^{n+1} \to \mathbb{Q}^{m+1}$ for $m \le n$. -/
@[expose] def truncLinearMap {m n : ℕ} (h : m ≤ n) :
    (Fin (n + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun v i := v (Fin.castLE (Nat.succ_le_succ h) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `AffineSubspace.truncLinearMap`. -/
lemma truncLinearMap_def {m n : ℕ} (h : m ≤ n) :
    truncLinearMap h =
      { toFun := fun v i ↦ v (Fin.castLE (Nat.succ_le_succ h) i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } :=
  rfl

/-- Coordinate evaluation of `AffineSubspace.truncLinearMap`. -/
@[simp, grind =]
lemma truncLinearMap_apply {m n : ℕ} (h : m ≤ n) (v : Fin (n + 1) → ℚ) (i : Fin (m + 1)) :
    truncLinearMap h v i = v (Fin.castLE (Nat.succ_le_succ h) i) :=
  rfl

/-- Concrete non-vacuity witness: the inverse system of non-linear affine hyperplanes
`AffineSubspace.coordZeroOne n` under coordinate truncation maps `AffineSubspace.truncLinearMap`
admits a compatible thread via `AffineSubspace.nonempty_inverseLimit_linear`. -/
theorem nonempty_inverseLimit_coordZeroOne :
    ∃ c : ∀ n : ℕ, Fin (n + 1) → ℚ,
      (∀ n, c n ∈ coordZeroOne n) ∧
        ∀ {m n : ℕ} (h : m ≤ n), truncLinearMap h (c n) = c m :=
  nonempty_inverseLimit_linear (fun h ↦ truncLinearMap h)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) coordZeroOne coordZeroOne_nonempty
    (fun _ _ hv ↦ hv)

/-- The inverse limit of the finite-dimensional affine inverse system
`(AffineSubspace.coordZeroOne, AffineSubspace.truncLinearMap)` is nontrivial, containing at least
two distinct compatible threads. -/
theorem nontrivial_inverseLimit_coordZeroOne :
    Nontrivial {c : ∀ n : ℕ, Fin (n + 1) → ℚ //
      (∀ n, c n ∈ coordZeroOne n) ∧
        ∀ {m n : ℕ} (h : m ≤ n), truncLinearMap h (c n) = c m} := by
  refine ⟨⟨fun _ _ ↦ 1, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ⟨fun _ i ↦ if i = 0 then 1 else 0, fun _ ↦ by simp, fun {m n} h ↦ ?_⟩, ?_⟩
  · ext i
    simp only [truncLinearMap_apply, Fin.ext_iff, Fin.val_castLE, Fin.val_zero]
  · intro h
    have h1 := congr_fun (congr_fun (congr_arg Subtype.val h) 1) 1
    change (1 : ℚ) = (if (1 : Fin 2) = 0 then (1 : ℚ) else 0) at h1
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)] at h1
    exact one_ne_zero h1

/-- The affine subspace $\{v \in \mathbb{N} \to_0 \mathbb{Q} \mid \forall k < n,\ v(k) = 1\}$ of
finitely supported rational sequences equal to $1$ on the first $n$ coordinates. -/
@[expose] def finsuppOnesPrefix (n : ℕ) : AffineSubspace ℚ (ℕ →₀ ℚ) where
  carrier := {v : ℕ →₀ ℚ | ∀ k < n, v k = 1}
  smul_vsub_vadd_mem' c v₁ v₂ v₃ hv₁ hv₂ hv₃ k hk := by
    change c * (v₁ k - v₂ k) + v₃ k = 1
    rw [hv₁ k hk, hv₂ k hk, hv₃ k hk]
    ring

/-- Definitional unfolding of `AffineSubspace.finsuppOnesPrefix`. -/
lemma finsuppOnesPrefix_def (n : ℕ) :
    finsuppOnesPrefix n =
      { carrier := {v : ℕ →₀ ℚ | ∀ k < n, v k = 1}
        smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ hv₁ hv₂ hv₃ k hk ↦ by
          change c * (v₁ k - v₂ k) + v₃ k = 1
          rw [hv₁ k hk, hv₂ k hk, hv₃ k hk]
          ring } :=
  rfl

/-- The underlying set of `AffineSubspace.finsuppOnesPrefix n` is `{v | ∀ k < n, v k = 1}`. -/
@[simp, grind =]
lemma coe_finsuppOnesPrefix (n : ℕ) :
    (finsuppOnesPrefix n : Set (ℕ →₀ ℚ)) = {v : ℕ →₀ ℚ | ∀ k < n, v k = 1} :=
  rfl

/-- Membership characterization for `AffineSubspace.finsuppOnesPrefix`. -/
@[simp, grind =]
lemma mem_finsuppOnesPrefix_iff (n : ℕ) (v : ℕ →₀ ℚ) :
    v ∈ finsuppOnesPrefix n ↔ ∀ k < n, v k = 1 :=
  Iff.rfl

private def onesPrefixFinsupp (n : ℕ) : ℕ →₀ ℚ where
  support := Finset.range n
  toFun k := if k < n then 1 else 0
  mem_support_toFun k := by
    simp only [Finset.mem_range, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]

private lemma onesPrefixFinsupp_mem_finsuppOnesPrefix (n : ℕ) :
    onesPrefixFinsupp n ∈ finsuppOnesPrefix n := by
  intro k hk
  change (if k < n then (1 : ℚ) else 0) = 1
  simp only [hk, ↓reduceIte]

/-- Every affine subspace `AffineSubspace.finsuppOnesPrefix n` is nonempty. -/
lemma finsuppOnesPrefix_nonempty (n : ℕ) :
    (finsuppOnesPrefix n : Set (ℕ →₀ ℚ)).Nonempty :=
  ⟨onesPrefixFinsupp n, onesPrefixFinsupp_mem_finsuppOnesPrefix n⟩

/-- Every affine subspace `AffineSubspace.finsuppOnesPrefix n` is nontrivial (contains at least
two distinct finitely supported sequences). -/
instance instNontrivialFinsuppOnesPrefix (n : ℕ) : Nontrivial (finsuppOnesPrefix n) := by
  refine ⟨⟨onesPrefixFinsupp n, onesPrefixFinsupp_mem_finsuppOnesPrefix n⟩,
    ⟨onesPrefixFinsupp (n + 1),
      fun k hk ↦ onesPrefixFinsupp_mem_finsuppOnesPrefix (n + 1) k (Nat.lt_succ_of_lt hk)⟩, ?_⟩
  intro h
  have hn := congr_arg (fun v : ℕ →₀ ℚ ↦ v n) (congr_arg Subtype.val h)
  change (if n < n then (1 : ℚ) else 0) = (if n < n + 1 then (1 : ℚ) else 0) at hn
  simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one] at hn
  exact zero_ne_one hn

/-- The family `AffineSubspace.finsuppOnesPrefix` is antitone: $m \le n \implies
\mathrm{finsuppOnesPrefix}(n) \le \mathrm{finsuppOnesPrefix}(m)$. -/
lemma antitone_finsuppOnesPrefix : Antitone finsuppOnesPrefix :=
  fun _ _ hmn _ hv k hk ↦ hv k (lt_of_lt_of_le hk hmn)

/-- The infimum of the descending chain `AffineSubspace.finsuppOnesPrefix` in `ℕ →₀ ℚ` is `⊥`
(empty), because no finitely supported sequence takes the value $1$ at every natural number. -/
theorem iInf_finsuppOnesPrefix_eq_bot : ⨅ n : ℕ, finsuppOnesPrefix n = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_iInf_iff] at hv
  let N : ℕ := v.support.sup id + 1
  have hN_not_mem : N ∉ v.support := by
    intro hmem
    have hle : N ≤ v.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hv0 : v N = 0 := Finsupp.notMem_support_iff.mp hN_not_mem
  have hv1 : v N = 1 := hv (N + 1) N (Nat.lt_succ_self N)
  exact zero_ne_one (hv0.symm.trans hv1)

/-- Sharpness of the `FiniteDimensional` hypothesis: the inverse system of nonempty affine
subspaces `AffineSubspace.finsuppOnesPrefix` in `ℕ →₀ ℚ` with identity transition maps has empty
inverse limit. -/
theorem not_exists_inverseLimit_finsuppOnesPrefix :
    ¬ ∃ c : ℕ → (ℕ →₀ ℚ), (∀ n, c n ∈ finsuppOnesPrefix n) ∧
      ∀ {m n : ℕ} (_ : m ≤ n), AffineMap.id ℚ (ℕ →₀ ℚ) (c n) = c m := by
  rintro ⟨c, hc, hcompat⟩
  have hmem : c 0 ∈ ⨅ n : ℕ, finsuppOnesPrefix n := by
    rw [mem_iInf_iff]
    intro n
    have h0n : c n = c 0 := hcompat (Nat.zero_le n)
    exact h0n ▸ hc n
  rw [iInf_finsuppOnesPrefix_eq_bot] at hmem
  exact notMem_bot ℚ (ℕ →₀ ℚ) _ hmem

/-- As an immediate consequence of `AffineSubspace.iInf_nonempty_of_antitone` and
`AffineSubspace.iInf_finsuppOnesPrefix_eq_bot`, the $\mathbb{Q}$-vector space `ℕ →₀ ℚ` is not
finite-dimensional. -/
theorem not_finiteDimensional_finsupp_nat_rat : ¬ FiniteDimensional ℚ (ℕ →₀ ℚ) := by
  intro hfin
  obtain ⟨v, hv⟩ := iInf_nonempty_of_antitone antitone_finsuppOnesPrefix finsuppOnesPrefix_nonempty
  rw [iInf_finsuppOnesPrefix_eq_bot] at hv
  exact notMem_bot ℚ (ℕ →₀ ℚ) v hv

end AffineSubspace

end ConcreteWitnesses
