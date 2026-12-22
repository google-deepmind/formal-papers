/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Grid.UnitCube

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

/-!
# Bad Unit Cubes, Internal Facet Involutions, and Discrete Brouwer Bad-Cube Parity

This module formalizes the recursive characterization of bad $i$-dimensional unit cubes in
$\mathbb{Z}^d$, the inductive bad-facet parity and zero-point theorem on a single unit cube,
axis-aligned $d$-dimensional grid cubes and their boundary $(d-1)$-facets, the internal facet-swap
involution, and the discrete Brouwer bad-cube parity theorem in namespace
`PaperLib.Combinatorics.Grid`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Combinatorics.Grid.isBadCubeWithDec`, `PaperLib.Combinatorics.Grid.IsBadCube`:
  bundled recursive definition and decidability predicate for bad $i$-dimensional unit cubes in
  $\mathbb{Z}^d$.
- `PaperLib.Combinatorics.Grid.GridCube`, `PaperLib.Combinatorics.Grid.GridCube.points`,
  `PaperLib.Combinatorics.Grid.GridCube.unitBases`,
  `PaperLib.Combinatorics.Grid.GridCube.IsBoundaryParam`,
  `PaperLib.Combinatorics.Grid.GridCube.boundaryFacets`: axis-aligned $d$-dimensional integer grid
  cubes, their unit-cube base grids, and their boundary $(d-1)$-facets.
- `PaperLib.Combinatorics.Grid.internalFacetSwap`: fixed-point-free involution pairing adjacent
  unit $d$-cubes across shared interior $(d-1)$-facets.

## Main results

- `PaperLib.Combinatorics.Grid.isBadCube_zero_iff`,
  `PaperLib.Combinatorics.Grid.isBadCube_succ_iff`,
  `PaperLib.Combinatorics.Grid.IsBadCube.dim_eq`, `PaperLib.Combinatorics.Grid.IsBadCube.lt_d`,
  `PaperLib.Combinatorics.Grid.IsBadCube.firstBasisVecs_subset_image`: structural characterizations
  and dimensional bounds for bad unit cubes.
- `PaperLib.Combinatorics.Grid.not_odd_bad_facets_of_image_subset`,
  `PaperLib.Combinatorics.Grid.even_bad_facets_of_image_subset`,
  `PaperLib.Combinatorics.Grid.exists_zero_in_unitCube_of_odd_bad`: inductive bad-facet parity
  under restricted label images and zero-point existence on a single full unit cube.
- `PaperLib.Combinatorics.Grid.GridCube.mem_boundaryFacets_iff`,
  `PaperLib.Combinatorics.Grid.GridCube.mem_boundaryFacets_iff_vertices`,
  `PaperLib.Combinatorics.Grid.GridCube.injOn_boundaryParam`: coordinate and vertex
  characterizations of boundary facets and boundary-parameter injectivity.
- `PaperLib.Combinatorics.Grid.internalFacetSwap_involutive`,
  `PaperLib.Combinatorics.Grid.internalFacetSwap_facet_eq`,
  `PaperLib.Combinatorics.Grid.internalFacetSwap_ne_self`,
  `PaperLib.Combinatorics.Grid.GridCube.odd_sum_card_facets_filter_iff`,
  `PaperLib.Combinatorics.Grid.exists_zero_of_odd_boundary_badCubes`: internal facet cancellation
  and the discrete Brouwer bad-cube parity theorem on $d$-dimensional grid cubes.

## References

- [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Chapter I,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
- [J. Matoušek, *Lectures on Discrete Geometry*][matousek2002] (2002), Graduate Texts in Mathematics
  212, Chapters 1 and 2, doi:10.1007/978-1-4613-0039-7, ISBN 978-0-387-95373-1.
- T. Iimura, *A discrete fixed point theorem and its applications*, J. Math. Econom. **39** (2003),
  no. 7, 725–742.
- X. Chen and X. Deng, *On algorithms for discrete and approximate Brouwer fixed points*,
  Proc. 37th Annu. ACM Symp. Theory Comput. (STOC 2005), ACM, 2005, 323–330.
* Sergio Cabello, Kshitij Jain, Anna Lubiw, Debajyoti Mondal, *Minimum Shared-Power Edge Cut*,
  arXiv:1806.04742 (2018) (source licensed under CC BY 4.0).

## Tags

discrete Brouwer fixed-point theorem, bad unit cube, integer grid, facet involution, parity
-/

public section

open Combinatorics.Grid

namespace PaperLib.Combinatorics.Grid

section BadCube

/-! ### Recursive characterization of bad unit cubes -/

/-- Bundled recursive definition of bad $i$-dimensional unit cubes together with its decidability
instance. -/
@[expose] def isBadCubeWithDec {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    ℕ → Σ' (P : UnitCube d → Prop), DecidablePred P
  | 0 =>
    ⟨fun C ↦ C.dirs = ∅ ∧ ∃ hd : 0 < d, f C.base = stdBasisVec d ⟨0, hd⟩,
      fun _ ↦ inferInstance⟩
  | i + 1 =>
    let prev := isBadCubeWithDec f i
    let _ : DecidablePred prev.1 := prev.2
    ⟨fun C ↦ i + 1 < d ∧ C.dirs.card = i + 1 ∧
        C.vertices.image f = firstBasisVecs d (i + 2) ∧
        Odd (C.facets.filter prev.1).card,
      fun _ ↦ inferInstance⟩

/-- Recursive predicate characterizing bad $i$-dimensional unit cubes
(`Combinatorics.Grid.UnitCube`) in $\mathbb{Z}^d$ with respect to $f$: $C$ is bad of dimension $0$
iff it has no active directions (`Combinatorics.Grid.UnitCube.dirs`), $0 < d$, and
$f(C.\mathrm{base}) = \mathbf{e}_0$; for $i = m + 1$, $C$ is bad of dimension $m + 1$ iff
$m + 1 < d$, $|C.\mathrm{dirs}| = m + 1$, $f(V(C)) = \{\mathbf{e}_0, \ldots, \mathbf{e}_{m+1}\}$,
and the number of bad $m$-dimensional facets of $C$ is odd. -/
@[expose] def IsBadCube {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ)) (i : ℕ) (C : UnitCube d) : Prop :=
  (isBadCubeWithDec f i).1 C

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.IsBadCube`. -/
lemma isBadCube_def {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ)) (i : ℕ) (C : UnitCube d) :
    IsBadCube f i C = (isBadCubeWithDec f i).1 C := rfl

/-- `PaperLib.Combinatorics.Grid.IsBadCube` is decidable for every $f$, $i$, and $C$. -/
instance instDecidableIsBadCube {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ))
    (i : ℕ) (C : UnitCube d) : Decidable (IsBadCube f i C) :=
  (isBadCubeWithDec f i).2 C

/-- `PaperLib.Combinatorics.Grid.IsBadCube` at fixed $f$ and $i$ is a decidable predicate. -/
@[reducible]
instance instDecidablePredIsBadCube {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ)) (i : ℕ) :
    DecidablePred (IsBadCube f i) :=
  fun C ↦ instDecidableIsBadCube f i C

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.IsBadCube` at dimension $0$. -/
lemma isBadCube_zero_iff {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d} :
    IsBadCube f 0 C ↔ C.dirs = ∅ ∧ ∃ hd : 0 < d, f C.base = stdBasisVec d ⟨0, hd⟩ :=
  Iff.rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.IsBadCube` at dimension $i + 1$. -/
lemma isBadCube_succ_iff {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {i : ℕ} {C : UnitCube d} :
    IsBadCube f (i + 1) C ↔
      i + 1 < d ∧ C.dirs.card = i + 1 ∧
        C.vertices.image f = firstBasisVecs d (i + 2) ∧
        Odd (C.facets.filter (IsBadCube f i)).card :=
  Iff.rfl

/-- If a bad $i$-dimensional unit cube exists in $\mathbb{Z}^d$, then $i < d$. -/
lemma IsBadCube.lt_d {d i : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d}
    (h : IsBadCube f i C) : i < d := by
  cases i with
  | zero =>
    rcases (isBadCube_zero_iff.mp h).2 with ⟨hd, _⟩
    exact hd
  | succ i => exact (isBadCube_succ_iff.mp h).1

/-- A bad $0$-dimensional unit cube has empty active direction set. -/
lemma IsBadCube.dirs_eq_empty_of_zero {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d}
    (h : IsBadCube f 0 C) : C.dirs = ∅ :=
  (isBadCube_zero_iff.mp h).1

/-- A bad $0$-dimensional unit cube satisfies $f(C.\mathrm{base}) = \mathbf{e}_0$. -/
lemma IsBadCube.base_eq_of_zero {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d}
    (h : IsBadCube f 0 C) : f C.base = stdBasisVec d ⟨0, h.lt_d⟩ :=
  (isBadCube_zero_iff.mp h).2.choose_spec

/-- A bad $(i + 1)$-dimensional unit cube has vertex label image equal to
`Combinatorics.Grid.firstBasisVecs` of order $i + 2$. -/
lemma IsBadCube.vertices_image_eq_of_succ {d i : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)}
    {C : UnitCube d} (h : IsBadCube f (i + 1) C) :
    C.vertices.image f = firstBasisVecs d (i + 2) :=
  (isBadCube_succ_iff.mp h).2.2.1

/-- A bad $(i + 1)$-dimensional unit cube has an odd number of bad $i$-dimensional facets. -/
lemma IsBadCube.odd_bad_facets_of_succ {d i : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)}
    {C : UnitCube d} (h : IsBadCube f (i + 1) C) :
    Odd (C.facets.filter (IsBadCube f i)).card :=
  (isBadCube_succ_iff.mp h).2.2.2

/-- Every bad $i$-dimensional unit cube has dimension $i$. -/
lemma IsBadCube.dim_eq {d i : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d}
    (h : IsBadCube f i C) : C.dim = i := by
  cases i with
  | zero => rw [UnitCube.dim_eq_card_dirs, h.dirs_eq_empty_of_zero, Finset.card_empty]
  | succ i => exact (isBadCube_succ_iff.mp h).2.1

/-- If a bad $m$-cube $G$ has vertices contained in $S$, then `Combinatorics.Grid.firstBasisVecs`
of order $m + 1$ is contained in $f(S)$ (`Finset.image`). -/
lemma IsBadCube.firstBasisVecs_subset_image {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)}
    {m : ℕ} {G : UnitCube d} {S : Finset (Fin d → ℤ)}
    (hbad : IsBadCube f m G) (hsub : G.vertices ⊆ S) :
    firstBasisVecs d (m + 1) ⊆ S.image f := by
  cases m with
  | zero =>
    intro v hv
    rcases mem_firstBasisVecs.mp hv with ⟨k, hk, rfl⟩
    have hk0 : k = ⟨0, hbad.lt_d⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
    exact hk0 ▸ hbad.base_eq_of_zero ▸ Finset.mem_image_of_mem f (hsub G.base_mem_vertices)
  | succ k => exact hbad.vertices_image_eq_of_succ ▸ Finset.image_subset_image hsub

/-- A $0$-dimensional unit cube $\{x_0\}$ is bad of dimension $0$ under the constant field
$\mathbf{e}_0$ when $d > 0$. -/
lemma isBadCube_zero_const_stdBasisVec {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℤ) :
    IsBadCube (fun _ ↦ stdBasisVec d ⟨0, hd⟩) 0 ⟨x₀, ∅⟩ :=
  ⟨rfl, hd, rfl⟩

/-- Non-vacuity witness at dimension $i = 1$: in dimension $d = 2$, the $1$-dimensional unit edge
along coordinate $0$ with endpoints mapped to $\mathbf{e}_0$ and $\mathbf{e}_1$ is a bad
$1$-dimensional unit cube. -/
lemma exists_isBadCube_one :
    ∃ (f : (Fin 2 → ℤ) → (Fin 2 → ℤ)) (C : UnitCube 2), IsBadCube f 1 C :=
  ⟨fun x ↦ if x 0 = 0 then stdBasisVec 2 0 else stdBasisVec 2 1, ⟨0, {0}⟩, by decide⟩

/-- Active-dimension non-tautology witness for `PaperLib.Combinatorics.Grid.IsBadCube`: for every
ambient dimension $d$ and cube dimension $i < d$, there exists a grid vector field $f$ (namely
$f = 0$) and an $i$-dimensional unit cube $C$ in $\mathbb{Z}^d$ that is not bad of dimension $i$. -/
lemma exists_dim_eq_not_isBadCube {d i : ℕ} (hi : i < d) :
    ∃ (f : (Fin d → ℤ) → (Fin d → ℤ)) (C : UnitCube d), C.dim = i ∧ ¬ IsBadCube f i C := by
  refine ⟨fun _ ↦ 0, ⟨0, (Finset.univ : Finset (Fin i)).map (Fin.castLEEmb hi.le)⟩, ?_, ?_⟩
  · simp [UnitCube.dim_eq_card_dirs]
  · cases i with
    | zero => rintro ⟨_, hd, h0⟩; exact stdBasisVec_ne_zero ⟨0, hd⟩ h0.symm
    | succ m =>
      rintro ⟨_, _, himg, _⟩
      have hmem : stdBasisVec d ⟨0, by omega⟩ ∈ firstBasisVecs d (m + 2) :=
        mem_firstBasisVecs.mpr ⟨⟨0, by omega⟩, by simp, rfl⟩
      rw [← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨_, _, h0⟩
      exact stdBasisVec_ne_zero ⟨0, by omega⟩ h0.symm

/-- Non-tautology witness: for every $d$, $i$, and $f$, there exists a unit cube in $\mathbb{Z}^d$
that is not bad of dimension $i$. -/
lemma exists_not_isBadCube (d i : ℕ) (f : (Fin d → ℤ) → (Fin d → ℤ)) :
    ∃ C : UnitCube d, ¬ IsBadCube f i C := by
  cases i with
  | zero =>
    by_cases hd : 0 < d
    · exact ⟨⟨0, Finset.univ⟩, fun h ↦ Finset.notMem_empty (⟨0, hd⟩ : Fin d)
        (h.dirs_eq_empty_of_zero ▸ Finset.mem_univ _)⟩
    · exact ⟨⟨0, ∅⟩, fun h ↦ hd h.lt_d⟩
  | succ i => exact ⟨⟨0, ∅⟩, fun h ↦ by have hcard := (isBadCube_succ_iff.mp h).2.1; simp at hcard⟩

end BadCube

section UnitCubeBadParity

/-! ### Inductive bad-facet parity and zero-point existence on a unit cube -/

private lemma exists_dir_bool_of_mem_facets {d : ℕ} {C F : UnitCube d} (hF : F ∈ C.facets) :
    ∃ (j : Fin d) (_ : j ∈ C.dirs) (b : Bool), F = C.facet j b := by
  rcases UnitCube.mem_facets.mp hF with ⟨j, hj, h | h⟩
  · exact ⟨j, hj, false, h⟩
  · exact ⟨j, hj, true, h⟩

/-- Base case $m = 0$: if a $1$-dimensional unit cube $C$ has $f(C) \subseteq \{\mathbf{e}_0\}$,
then the number of bad $0$-dimensional facets of $C$ is not odd. -/
lemma not_odd_bad_facets_zero_of_image_subset {d : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)}
    {C : UnitCube d} (hdim : C.dirs.card = 1) (himg : C.vertices.image f ⊆ firstBasisVecs d 1) :
    ¬ Odd (C.facets.filter (IsBadCube f 0)).card := by
  rintro hodd
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hdim
  have hj : j ∈ C.dirs := hj_eq ▸ Finset.mem_singleton_self j
  have hpos : 0 < (C.facets.filter (IsBadCube f 0)).card := by rcases hodd with ⟨_, hm⟩; omega
  obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp hpos
  have hd : 0 < d := (Finset.mem_filter.mp hF₀).2.lt_d
  have hf_eq : ∀ b : Bool, IsBadCube f 0 (C.facet j b) := by
    intro b
    refine isBadCube_zero_iff.mpr ⟨by simp [hj_eq], hd, ?_⟩
    have hmem : (C.facet j b).base ∈ C.vertices :=
      C.facet_vertices_subset hj b (C.facet j b).base_mem_vertices
    have hfmem : f (C.facet j b).base ∈ firstBasisVecs d 1 :=
      himg (Finset.mem_image_of_mem f hmem)
    rcases mem_firstBasisVecs.mp hfmem with ⟨k, hk, hfk⟩
    have hk0 : k = ⟨0, hd⟩ := Fin.ext (Nat.lt_one_iff.mp hk)
    rw [← hfk, hk0]
  have hfilter : C.facets.filter (IsBadCube f 0) = {C.facet j false, C.facet j true} := by
    ext F
    simp only [Finset.mem_filter, UnitCube.mem_facets, hj_eq, Finset.mem_singleton, exists_eq_left,
      Finset.mem_insert]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> exact hf_eq _⟩⟩
  have hne : C.facet j false ≠ C.facet j true :=
    fun h ↦ Bool.false_ne_true (C.facet_inj_bool_of_mem_dirs hj h)
  rw [hfilter, Finset.card_pair hne] at hodd
  exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd

/-- Bad $(m+1)$-facets of an $(m+2)$-cube $C$ with
$f(C) \subseteq \{\mathbf{e}_0, \ldots, \mathbf{e}_{m+1}\}$ are characterized by having an odd
number of bad $m$-facets once the $m$-cube parity property holds. -/
lemma isBadCube_succ_iff_of_image_subset {d m : ℕ} {f : (Fin d → ℤ) → (Fin d → ℤ)}
    {C : UnitCube d} (hdim : C.dirs.card = m + 2)
    (himg : C.vertices.image f ⊆ firstBasisVecs d (m + 2))
    (ih : ∀ {F : UnitCube d}, F.dirs.card = m + 1 →
      F.vertices.image f ⊆ firstBasisVecs d (m + 1) →
      ¬ Odd (F.facets.filter (IsBadCube f m)).card)
    {F : UnitCube d} (hF : F ∈ C.facets) :
    IsBadCube f (m + 1) F ↔ Odd (F.facets.filter (IsBadCube f m)).card := by
  obtain ⟨j, hj, b, rfl⟩ := exists_dir_bool_of_mem_facets hF
  have hj_card : (C.facet j b).dirs.card = m + 1 := by
    rw [UnitCube.facet_dirs, Finset.card_erase_of_mem hj, hdim]; rfl
  have hsub_vert : (C.facet j b).vertices ⊆ C.vertices := C.facet_vertices_subset hj b
  refine ⟨fun h ↦ h.odd_bad_facets_of_succ, fun hodd ↦ ?_⟩
  -- Step 1: Use the induction hypothesis on `F` to find a vertex mapping to `e_{m+1}`.
  have hnot_sub : ¬ (C.facet j b).vertices.image f ⊆ firstBasisVecs d (m + 1) :=
    fun hsub ↦ ih hj_card hsub hodd
  obtain ⟨v, hv_mem, hv_not⟩ := Finset.not_subset.mp hnot_sub
  have hv_in : v ∈ firstBasisVecs d (m + 2) :=
    himg (Finset.image_subset_image hsub_vert hv_mem)
  rcases (mem_firstBasisVecs_succ.mp hv_in).resolve_left hv_not with ⟨hm, rfl⟩
  -- Step 2: Combine a bad `m`-facet of `F` with `e_{m+1}` to show `f(V(F)) = firstBasisVecs`.
  refine isBadCube_succ_iff.mpr ⟨hm, hj_card, ?_, hodd⟩
  have hpos : 0 < ((C.facet j b).facets.filter (IsBadCube f m)).card := by
    rcases hodd with ⟨_, hk⟩; omega
  obtain ⟨G, hG⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_filter.mp hG with ⟨hG_facet, hG_bad⟩
  obtain ⟨j₂, hj₂, b₂, rfl⟩ := exists_dir_bool_of_mem_facets hG_facet
  have hG_sub : ((C.facet j b).facet j₂ b₂).vertices ⊆ (C.facet j b).vertices :=
    (C.facet j b).facet_vertices_subset hj₂ b₂
  have hfirst := hG_bad.firstBasisVecs_subset_image hG_sub
  refine Finset.Subset.antisymm (le_trans (Finset.image_subset_image hsub_vert) himg) ?_
  intro w hw
  rcases mem_firstBasisVecs_succ.mp hw with hw1 | ⟨_, rfl⟩
  · exact hfirst hw1
  · exact hv_mem

/-- For every $m \in \mathbb{N}$ and every $(m + 1)$-dimensional unit cube $C$, if
$f(C) \subseteq \{\mathbf{e}_0, \ldots, \mathbf{e}_m\}$, then the number of bad $m$-dimensional
facets of $C$ is not odd. -/
theorem not_odd_bad_facets_of_image_subset {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ))
    (m : ℕ) {C : UnitCube d} (hdim : C.dirs.card = m + 1)
    (himg : C.vertices.image f ⊆ firstBasisVecs d (m + 1)) :
    ¬ Odd (C.facets.filter (IsBadCube f m)).card := by
  induction m generalizing C with
  | zero => exact not_odd_bad_facets_zero_of_image_subset hdim himg
  | succ m ih =>
    have hcongr : C.facets.filter (IsBadCube f (m + 1)) =
        C.facets.filter (fun F ↦ Odd (F.facets.filter (IsBadCube f m)).card) :=
      Finset.filter_congr (fun F hF ↦ isBadCube_succ_iff_of_image_subset hdim himg
        (fun h1 h2 ↦ ih h1 h2) hF)
    rw [hcongr]
    exact C.not_odd_card_facets_odd (IsBadCube f m)

/-- For every $m \in \mathbb{N}$ and every $(m + 1)$-dimensional unit cube $C$, if
$f(C) \subseteq \{\mathbf{e}_0, \ldots, \mathbf{e}_m\}$, then the number of bad $m$-dimensional
facets of $C$ is even. -/
theorem even_bad_facets_of_image_subset {d : ℕ} (f : (Fin d → ℤ) → (Fin d → ℤ))
    (m : ℕ) {C : UnitCube d} (hdim : C.dirs.card = m + 1)
    (himg : C.vertices.image f ⊆ firstBasisVecs d (m + 1)) :
    Even (C.facets.filter (IsBadCube f m)).card :=
  Nat.not_odd_iff_even.mp (not_odd_bad_facets_of_image_subset f m hdim himg)

/-- For a single $d$-dimensional unit cube $C$ whose active directions are `Finset.univ`, if $f$
is direction-preserving on $V(C)$ (`Combinatorics.Grid.UnitCube.vertices`) and $C$ has an odd
number of bad $(d-1)$-dimensional facets, then $f$ has a zero point in $V(C)$. -/
theorem exists_zero_in_unitCube_of_odd_bad {d : ℕ}
    {f : (Fin d → ℤ) → (Fin d → ℤ)} {C : UnitCube d} (hdirs : C.dirs = Finset.univ)
    (hdp : IsDirectionPreservingOn (C.vertices : Set (Fin d → ℤ)) f)
    (hodd : Odd (C.facets.filter (IsBadCube f (d - 1))).card) :
    ∃ x ∈ C.vertices, f x = 0 := by
  cases d with
  | zero => simp [isBadCube_zero_iff] at hodd
  | succ m =>
    rw [Nat.add_sub_cancel] at hodd
    have hdim : C.dirs.card = m + 1 := by rw [hdirs, Finset.card_univ, Fintype.card_fin]
    -- Step 1: Parity excludes `f(V(C)) ⊆ firstBasisVecs (m+1) (m+1)`, giving an outside `x`.
    have hnot_sub : ¬ C.vertices.image f ⊆ firstBasisVecs (m + 1) (m + 1) :=
      fun hsub ↦ not_odd_bad_facets_of_image_subset f m hdim hsub hodd
    obtain ⟨v, hv_mem, hv_not⟩ := Finset.not_subset.mp hnot_sub
    rcases Finset.mem_image.mp hv_mem with ⟨x, hx, rfl⟩
    -- Step 2: A bad `m`-facet supplies all `+e_k`, ruling out `-e_k` at `x`.
    have hpos_card : 0 < (C.facets.filter (IsBadCube f m)).card := by
      rcases hodd with ⟨_, hk⟩; omega
    obtain ⟨F, hF⟩ := Finset.card_pos.mp hpos_card
    rcases Finset.mem_filter.mp hF with ⟨hF_facet, hF_bad⟩
    obtain ⟨j, hj, b, rfl⟩ := exists_dir_bool_of_mem_facets hF_facet
    have hfirst := hF_bad.firstBasisVecs_subset_image (C.facet_vertices_subset hj b)
    rcases isDirectionVector_iff.mp ((isDirectionPreservingOn_iff.mp hdp).1 x hx) with
      hzero | ⟨k, hpos | hneg⟩
    · exact ⟨x, hx, hzero⟩
    · exact (hv_not (mem_firstBasisVecs.mpr ⟨k, k.isLt, hpos.symm⟩)).elim
    · rcases Finset.mem_image.mp (hfirst (mem_firstBasisVecs.mpr ⟨k, k.isLt, rfl⟩)) with
        ⟨y, hy, hfy⟩
      have hclose :=
        (isDirectionPreservingOn_iff.mp hdp).2 y hy x hx (C.isLInfClose_of_mem_vertices hy hx)
      rw [hfy, hneg] at hclose
      exact (not_isLInfClose_stdBasisVec_neg k hclose).elim

private lemma isDirectionPreservingOn_two_piecewise (S : Set (Fin 2 → ℤ))
    (P₀ P₁ : (Fin 2 → ℤ) → Prop) [DecidablePred P₀] [DecidablePred P₁] :
    IsDirectionPreservingOn S
      (fun x ↦ if P₀ x then stdBasisVec 2 0 else if P₁ x then stdBasisVec 2 1 else 0) := by
  refine isDirectionPreservingOn_iff.mpr
    ⟨fun x _ ↦ ?_, fun x _ y _ _ ↦ isLInfClose_iff.mpr fun j ↦ ?_⟩
  · split_ifs <;> [exact isDirectionVector_stdBasisVec 0;
      exact isDirectionVector_stdBasisVec 1; exact isDirectionVector_zero 2]
  · have h01 : ∀ z : Fin 2 → ℤ,
        0 ≤ (if P₀ z then stdBasisVec 2 0 else if P₁ z then stdBasisVec 2 1 else 0) j ∧
        (if P₀ z then stdBasisVec 2 0 else if P₁ z then stdBasisVec 2 1 else 0) j ≤ 1 := fun z ↦ by
      split_ifs
      · by_cases h : j = 0
        · subst h; simp
        · simp [stdBasisVec_ne h]
      · by_cases h : j = 1
        · subst h; simp
        · simp [stdBasisVec_ne h]
      · simp
    have hx01 := h01 x
    have hy01 := h01 y
    rw [abs_le]; omega

/-- Non-vacuity witness for `PaperLib.Combinatorics.Grid.exists_zero_in_unitCube_of_odd_bad` in
dimension $d = 2$ on the standard $2$-cube (`Combinatorics.Grid.fullUnitCube` at $\mathbf{0}$): the
field $f(0, 0) = \mathbf{e}_0$, $f(1, 0) = \mathbf{e}_1$, and $f(x) = \mathbf{0}$ elsewhere is
direction-preserving on its vertices and makes the bottom edge $x_1 = 0$ the unique bad
$1$-facet. -/
lemma exists_directionPreservingOn_and_odd_bad_unitCube :
    ∃ f : (Fin 2 → ℤ) → (Fin 2 → ℤ),
      IsDirectionPreservingOn ((fullUnitCube 2 0).vertices : Set (Fin 2 → ℤ)) f ∧
        Odd ((fullUnitCube 2 0).facets.filter (IsBadCube f 1)).card :=
  ⟨fun x ↦ if x 0 = 0 ∧ x 1 = 0 then stdBasisVec 2 0
      else if x 0 = 1 ∧ x 1 = 0 then stdBasisVec 2 1 else 0,
    isDirectionPreservingOn_two_piecewise _ (fun x ↦ x 0 = 0 ∧ x 1 = 0)
      (fun x ↦ x 0 = 1 ∧ x 1 = 0),
    by rw [(fullUnitCube 2 0).card_facets_filter_eq]; decide⟩

end UnitCubeBadParity

section GridCubeParity

/-! ### Grid cubes, boundary facets, internal facet swap, and discrete Brouwer parity -/

/-- An axis-aligned $d$-dimensional cube $\prod_{j=0}^{d-1} [\mathrm{low}_j, \mathrm{high}_j]$ in
$\mathbb{Z}^d$. -/
@[ext]
structure GridCube (d : ℕ) where
  /-- Lower corner of the cube. -/
  low : Fin d → ℤ
  /-- Upper corner of the cube. -/
  high : Fin d → ℤ

/-- Canonical zero-cornered inhabitant of `PaperLib.Combinatorics.Grid.GridCube`. -/
instance instInhabitedGridCube (d : ℕ) : Inhabited (GridCube d) :=
  ⟨⟨0, 0⟩⟩

/-- Decidable equality on `PaperLib.Combinatorics.Grid.GridCube`. -/
instance instDecidableEqGridCube (d : ℕ) : DecidableEq (GridCube d) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.low = C₂.low ∧ C₁.high = C₂.high) GridCube.ext_iff.symm

/-- The set of grid points contained in a $d$-dimensional cube $C$. -/
@[expose] def GridCube.points {d : ℕ} (C : GridCube d) : Finset (Fin d → ℤ) :=
  gridBox d C.low C.high

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.GridCube.points`. -/
lemma GridCube.points_def {d : ℕ} (C : GridCube d) : C.points = gridBox d C.low C.high := rfl

/-- Coordinatewise membership characterization for `PaperLib.Combinatorics.Grid.GridCube.points`. -/
@[simp, grind =] lemma GridCube.mem_points {d : ℕ} {C : GridCube d} {x : Fin d → ℤ} :
    x ∈ C.points ↔ ∀ j : Fin d, C.low j ≤ x j ∧ x j ≤ C.high j :=
  mem_gridBox

/-- The set of base vertices of $d$-dimensional unit cubes contained in $C$. -/
@[expose] def GridCube.unitBases {d : ℕ} (C : GridCube d) : Finset (Fin d → ℤ) :=
  gridBox d C.low (fun j ↦ C.high j - 1)

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.GridCube.unitBases`. -/
lemma GridCube.unitBases_def {d : ℕ} (C : GridCube d) :
    C.unitBases = gridBox d C.low (fun j ↦ C.high j - 1) := rfl

/-- Coordinatewise membership characterization for
`PaperLib.Combinatorics.Grid.GridCube.unitBases`. -/
@[simp, grind =] lemma GridCube.mem_unitBases {d : ℕ} {C : GridCube d} {u : Fin d → ℤ} :
    u ∈ C.unitBases ↔ ∀ j : Fin d, C.low j ≤ u j ∧ u j ≤ C.high j - 1 :=
  mem_gridBox

/-- If $u \in C.\mathrm{unitBases}$, then every vertex of `Combinatorics.Grid.fullUnitCube` at $u$
belongs to $P(C)$ (`PaperLib.Combinatorics.Grid.GridCube.points`). -/
lemma GridCube.fullUnitCube_vertices_subset {d : ℕ} {C : GridCube d} {u : Fin d → ℤ}
    (hu : u ∈ C.unitBases) :
    (fullUnitCube d u).vertices ⊆ C.points := by
  intro x hx; rw [GridCube.mem_points]; intro j
  have huj := GridCube.mem_unitBases.mp hu j
  have hxj1 := (fullUnitCube d u).base_le_of_mem_vertices hx j
  have hxj2 := (fullUnitCube d u).le_base_add_one_of_mem_vertices hx j
  simp only [fullUnitCube_base] at hxj1 hxj2; omega

/-- Parameter predicate identifying which facet parameters $(u, (j, b))$ of unit $d$-cubes in $C$
lie on the boundary $\partial C$. -/
@[expose] def GridCube.IsBoundaryParam {d : ℕ} (C : GridCube d) (u : Fin d → ℤ)
    (p : Fin d × Bool) : Prop :=
  (p.2 = false ∧ u p.1 = C.low p.1) ∨ (p.2 = true ∧ u p.1 = C.high p.1 - 1)

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.GridCube.IsBoundaryParam`. -/
lemma GridCube.isBoundaryParam_def {d : ℕ} (C : GridCube d) (u : Fin d → ℤ) (p : Fin d × Bool) :
    C.IsBoundaryParam u p =
      ((p.2 = false ∧ u p.1 = C.low p.1) ∨ (p.2 = true ∧ u p.1 = C.high p.1 - 1)) :=
  rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.GridCube.IsBoundaryParam`. -/
lemma GridCube.isBoundaryParam_iff {d : ℕ} {C : GridCube d} {u : Fin d → ℤ} {p : Fin d × Bool} :
    C.IsBoundaryParam u p ↔
      (p.2 = false ∧ u p.1 = C.low p.1) ∨ (p.2 = true ∧ u p.1 = C.high p.1 - 1) :=
  Iff.rfl

/-- Boundary parameter characterization on the lower side `(j, false)`. -/
@[simp] lemma GridCube.isBoundaryParam_false {d : ℕ} {C : GridCube d} {u : Fin d → ℤ}
    {j : Fin d} :
    C.IsBoundaryParam u (j, false) ↔ u j = C.low j := by
  simp [GridCube.isBoundaryParam_iff]

/-- Boundary parameter characterization on the upper side `(j, true)`. -/
@[simp] lemma GridCube.isBoundaryParam_true {d : ℕ} {C : GridCube d} {u : Fin d → ℤ}
    {j : Fin d} :
    C.IsBoundaryParam u (j, true) ↔ u j = C.high j - 1 := by
  simp [GridCube.isBoundaryParam_iff]

/-- `PaperLib.Combinatorics.Grid.GridCube.IsBoundaryParam` is decidable. -/
instance GridCube.instDecidableIsBoundaryParam {d : ℕ} (C : GridCube d) (u : Fin d → ℤ)
    (p : Fin d × Bool) : Decidable (C.IsBoundaryParam u p) :=
  decidable_of_iff _ GridCube.isBoundaryParam_iff.symm

/-- The lower corner of $C$ (`PaperLib.Combinatorics.Grid.GridCube.low`) paired with
$(j, \mathrm{false})$ is a boundary parameter of $C$. -/
lemma GridCube.isBoundaryParam_low {d : ℕ} (C : GridCube d) (j : Fin d) :
    C.IsBoundaryParam C.low (j, false) :=
  Or.inl ⟨rfl, rfl⟩

/-- Non-tautology witness: for $d \ge 1$, there exists a parameter pair $(u, p)$ that is not a
boundary parameter of $C$. -/
lemma GridCube.exists_not_isBoundaryParam {d : ℕ} (hd : 1 ≤ d) (C : GridCube d) :
    ∃ (u : Fin d → ℤ) (p : Fin d × Bool), ¬ C.IsBoundaryParam u p :=
  ⟨fun j ↦ C.low j + 1, (⟨0, hd⟩, false), by simp⟩

/-- The finite set of $(d-1)$-dimensional unit cubes on the boundary $\partial C$ of a
$d$-dimensional cube $C$. -/
@[expose] def GridCube.boundaryFacets {d : ℕ} (C : GridCube d) : Finset (UnitCube d) :=
  ((C.unitBases ×ˢ (Finset.univ ×ˢ ({false, true} : Finset Bool))).filter
    (fun up ↦ C.IsBoundaryParam up.1 up.2)).image
      (fun up ↦ (fullUnitCube d up.1).facet up.2.1 up.2.2)

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.GridCube.boundaryFacets`. -/
lemma GridCube.boundaryFacets_def {d : ℕ} (C : GridCube d) :
    C.boundaryFacets =
      ((C.unitBases ×ˢ (Finset.univ ×ˢ ({false, true} : Finset Bool))).filter
        (fun up ↦ C.IsBoundaryParam up.1 up.2)).image
          (fun up ↦ (fullUnitCube d up.1).facet up.2.1 up.2.2) :=
  rfl

/-- Explicit characterization of the $(d-1)$-dimensional unit cubes on the boundary of a
$d$-dimensional grid cube $C$ with positive side lengths ($\mathrm{low}_j < \mathrm{high}_j$). -/
lemma GridCube.mem_boundaryFacets_iff {d : ℕ} {C : GridCube d}
    (hside : ∀ j : Fin d, C.low j < C.high j) {F : UnitCube d} :
    F ∈ C.boundaryFacets ↔
      ∃ j : Fin d, F.dirs = Finset.univ.erase j ∧
        (F.base j = C.low j ∨ F.base j = C.high j) ∧
        ∀ k ≠ j, C.low k ≤ F.base k ∧ F.base k ≤ C.high k - 1 := by
  simp only [GridCube.boundaryFacets_def, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, GridCube.isBoundaryParam_iff,
    GridCube.mem_unitBases, true_and, Prod.exists]
  constructor
  · -- Step 1: Extract the fixed coordinate `j` and boundary value from a boundary parameter.
    rintro ⟨u, j, b, ⟨⟨hu, _⟩, hbnd⟩, rfl⟩
    refine ⟨j, by simp, ?_, fun k hkj ↦ ?_⟩
    · simp only [UnitCube.facet_base, fullUnitCube_base, Function.update_self]
      rcases hbnd with ⟨rfl, huj⟩ | ⟨rfl, huj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, huj, true_or]
      · simp only [↓reduceIte]; exact Or.inr (by omega)
    · simpa only [UnitCube.facet_base, fullUnitCube_base, Function.update_of_ne hkj] using hu k
  · -- Step 2: Reconstruct the unique boundary parameter `(u, j, b)` from the lower or upper face.
    rintro ⟨j, hdirs, hbase_j | hbase_j, hbase_other⟩
    · refine ⟨F.base, j, false, ⟨⟨fun k ↦ ?_, Or.inl rfl⟩, Or.inl ⟨rfl, hbase_j⟩⟩, ?_⟩
      · by_cases hkj : k = j
        · subst hkj; have hk := hside k; omega
        · exact hbase_other k hkj
      · ext k
        · simp only [UnitCube.facet_base, fullUnitCube_base, Bool.false_eq_true, ↓reduceIte,
            Function.update_eq_self]
        · simp only [UnitCube.facet_dirs, fullUnitCube_dirs, hdirs]
    · set u := Function.update F.base j (C.high j - 1)
      refine ⟨u, j, true, ⟨⟨fun k ↦ ?_, Or.inr rfl⟩,
        Or.inr ⟨rfl, Function.update_self j (C.high j - 1) F.base⟩⟩, ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simp only [u, Function.update_self]; have hk := hside k; omega
        · simp only [u, Function.update_of_ne hkj]; exact hbase_other k hkj
      · ext k
        · by_cases hkj : k = j
          · subst hkj; simp only [UnitCube.facet_base, fullUnitCube_base, u, ↓reduceIte,
              Function.update_self]; omega
          · simp only [UnitCube.facet_base, fullUnitCube_base, u, Function.update_of_ne hkj]
        · simp only [UnitCube.facet_dirs, fullUnitCube_dirs, hdirs]

/-- Vertex-level characterization of `PaperLib.Combinatorics.Grid.GridCube.boundaryFacets` for a
grid cube $C$ with positive side lengths ($\mathrm{low}_j < \mathrm{high}_j$): a unit cube $F$ lies
on the boundary of $C$ iff $F$ has dimension $d - 1$, $V(F) \subseteq P(C)$, and all vertices of
$F$ lie on a common boundary hyperplane $x_j = C.\mathrm{low}_j$ or $x_j = C.\mathrm{high}_j$. -/
lemma GridCube.mem_boundaryFacets_iff_vertices {d : ℕ} {C : GridCube d}
    (hside : ∀ j : Fin d, C.low j < C.high j) {F : UnitCube d} :
    F ∈ C.boundaryFacets ↔
      F.dim = d - 1 ∧ F.vertices ⊆ C.points ∧
        ∃ j : Fin d, (∀ x ∈ F.vertices, x j = C.low j) ∨ (∀ x ∈ F.vertices, x j = C.high j) := by
  rw [C.mem_boundaryFacets_iff hside]
  constructor
  · -- Step 1: Coordinate characterization implies constant `j`-coordinate on `F.vertices`.
    rintro ⟨j, hdirs, hbase_j, hother⟩
    have hdim : F.dim = d - 1 := by
      simp [UnitCube.dim_eq_card_dirs, hdirs]
    have hj_not : j ∉ F.dirs := hdirs ▸ Finset.notMem_erase j _
    have hxj_eq : ∀ x ∈ F.vertices, x j = F.base j := fun x hx ↦ by
      simpa [hj_not] using UnitCube.mem_vertices.mp hx j
    refine ⟨hdim, fun x hx ↦ GridCube.mem_points.mpr fun k ↦ ?_, j,
      hbase_j.imp (fun h0 x hx ↦ (hxj_eq x hx).trans h0) (fun h1 x hx ↦ (hxj_eq x hx).trans h1)⟩
    by_cases hkj : k = j
    · subst hkj; rw [hxj_eq x hx]; have hk := hside k; rcases hbase_j with h0 | h1 <;> omega
    · have h1 := F.base_le_of_mem_vertices hx k
      have h2 := F.le_base_add_one_of_mem_vertices hx k
      have h3 := hother k hkj
      omega
  · -- Step 2: Vertex inclusion and a constant boundary hyperplane recover `dirs` and bounds.
    rintro ⟨hdim, hsub, j, hj_plane⟩
    have hj_not : j ∉ F.dirs := hj_plane.elim F.notMem_dirs_of_coord_eq F.notMem_dirs_of_coord_eq
    have hdirs : F.dirs = Finset.univ.erase j := by
      refine Finset.eq_of_subset_of_card_le
        (fun k hk ↦ Finset.mem_erase.mpr ⟨fun h ↦ hj_not (h ▸ hk), Finset.mem_univ k⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [UnitCube.dim_eq_card_dirs] at hdim
      exact hdim.ge
    refine ⟨j, hdirs, hj_plane.imp (fun h ↦ h F.base F.base_mem_vertices)
      (fun h ↦ h F.base F.base_mem_vertices), fun k hkj ↦ ?_⟩
    have hk_mem : k ∈ F.dirs := hdirs ▸ Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hy_mem := F.update_base_mem_vertices hk_mem
    have h1 := (GridCube.mem_points.mp (hsub F.base_mem_vertices)) k
    have h2 := (GridCube.mem_points.mp (hsub hy_mem)) k
    simp only [Function.update_self] at h2; omega

/-- The facet map sending $(u, (j, b))$ to `Combinatorics.Grid.UnitCube.facet` of
`Combinatorics.Grid.fullUnitCube` at $u$ is injective on the boundary parameters of $C$. -/
lemma GridCube.injOn_boundaryParam {d : ℕ} {C : GridCube d}
    (hside : ∀ j : Fin d, C.low j < C.high j) :
    Set.InjOn (fun up : (Fin d → ℤ) × (Fin d × Bool) ↦
        (fullUnitCube d up.1).facet up.2.1 up.2.2)
      ↑((C.unitBases ×ˢ (Finset.univ ×ˢ ({false, true} : Finset Bool))).filter
        (fun up ↦ C.IsBoundaryParam up.1 up.2)) := by
  rintro ⟨u₁, j₁, b₁⟩ h₁ ⟨u₂, j₂, b₂⟩ h₂ hEq
  simp only [Finset.mem_coe, Finset.mem_filter, GridCube.isBoundaryParam_iff] at h₁ h₂
  -- Step 1: Identify the missing direction `j₁ = j₂` from the facet direction sets.
  have hj : j₁ = j₂ := by
    have hdirs := congr_arg UnitCube.dirs hEq
    simp only [UnitCube.facet_dirs, fullUnitCube_dirs] at hdirs
    if hne : j₁ = j₂ then exact hne else
      have hmem : j₁ ∈ (Finset.univ : Finset (Fin d)).erase j₂ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
      exact False.elim ((Finset.mem_erase.mp (hdirs ▸ hmem)).1 rfl)
  subst hj
  -- Step 2: Separate `false` (`low`) and `true` (`high`) via `low j₁ < high j₁`, then match `u`.
  have hbase_j := congr_fun (congr_arg UnitCube.base hEq) j₁
  simp only [UnitCube.facet_base, fullUnitCube_base, Function.update_self] at hbase_j
  have hb : b₁ = b₂ ∧ u₁ j₁ = u₂ j₁ := by
    have hs := hside j₁
    rcases h₁.2 with ⟨rfl, hu₁⟩ | ⟨rfl, hu₁⟩ <;> rcases h₂.2 with ⟨rfl, hu₂⟩ | ⟨rfl, hu₂⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbase_j; exact ⟨rfl, hbase_j⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbase_j; omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbase_j; omega
    · simp only [↓reduceIte] at hbase_j; exact ⟨rfl, by omega⟩
  rcases hb with ⟨rfl, huj⟩
  have hu : u₁ = u₂ := by
    ext k; by_cases hkj : k = j₁
    · exact hkj ▸ huj
    · simpa [UnitCube.facet_base, fullUnitCube_base, Function.update_of_ne hkj] using
        congr_fun (congr_arg UnitCube.base hEq) k
  subst hu; rfl

/-- Involution pairing the two adjacent unit $d$-cubes that share an internal $(d-1)$-dimensional
unit facet inside $C$. -/
@[expose] def internalFacetSwap {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    (Fin d → ℤ) × (Fin d × Bool) :=
  (Function.update up.1 up.2.1 (if up.2.2 then up.1 up.2.1 + 1 else up.1 up.2.1 - 1),
    (up.2.1, !up.2.2))

/-- Definitional expansion of `PaperLib.Combinatorics.Grid.internalFacetSwap`. -/
lemma internalFacetSwap_def {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    internalFacetSwap up =
      (Function.update up.1 up.2.1 (if up.2.2 then up.1 up.2.1 + 1 else up.1 up.2.1 - 1),
        (up.2.1, !up.2.2)) :=
  rfl

/-- Base vertex component of `PaperLib.Combinatorics.Grid.internalFacetSwap`. -/
@[simp, grind =] lemma internalFacetSwap_fst {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    (internalFacetSwap up).1 =
      Function.update up.1 up.2.1 (if up.2.2 then up.1 up.2.1 + 1 else up.1 up.2.1 - 1) :=
  rfl

/-- Direction-and-side component of `PaperLib.Combinatorics.Grid.internalFacetSwap`. -/
@[simp, grind =] lemma internalFacetSwap_snd {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    (internalFacetSwap up).2 = (up.2.1, !up.2.2) :=
  rfl

/-- `PaperLib.Combinatorics.Grid.internalFacetSwap` is an involution. -/
@[simp] lemma internalFacetSwap_involutive {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    internalFacetSwap (internalFacetSwap up) = up := by
  rcases up with ⟨u, j, b⟩
  ext k
  · simp only [internalFacetSwap_fst, internalFacetSwap_snd, Function.update_self,
      Function.update_idem]
    by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self]; cases b <;> simp
    · simp only [Function.update_of_ne hkj]
  · rfl
  · simp

/-- `PaperLib.Combinatorics.Grid.internalFacetSwap` preserves the $(d-1)$-dimensional unit
facet. -/
lemma internalFacetSwap_facet_eq {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    (fullUnitCube d (internalFacetSwap up).1).facet (internalFacetSwap up).2.1
        (internalFacetSwap up).2.2 =
      (fullUnitCube d up.1).facet up.2.1 up.2.2 := by
  rcases up with ⟨u, j, b⟩
  ext k
  · simp only [internalFacetSwap_fst, internalFacetSwap_snd, UnitCube.facet_base, fullUnitCube_base]
    by_cases hkj : k = j
    · subst hkj; simp only [Function.update_self]; cases b <;> simp
    · simp only [Function.update_of_ne hkj]
  · simp

/-- `PaperLib.Combinatorics.Grid.internalFacetSwap` has no fixed points. -/
lemma internalFacetSwap_ne_self {d : ℕ} (up : (Fin d → ℤ) × (Fin d × Bool)) :
    internalFacetSwap up ≠ up := by
  intro h
  have hb : (!up.2.2) = up.2.2 := congr_arg (fun z : (Fin d → ℤ) × (Fin d × Bool) ↦ z.2.2) h
  cases up.2.2 <;> simp at hb

/-- If $(u, p)$ is an internal (non-boundary) facet parameter of $C$, then the swapped base vertex
under `PaperLib.Combinatorics.Grid.internalFacetSwap` still belongs to $U(C)$
(`PaperLib.Combinatorics.Grid.GridCube.unitBases`). -/
lemma GridCube.swap_fst_mem_unitBases {d : ℕ} {C : GridCube d}
    {up : (Fin d → ℤ) × (Fin d × Bool)}
    (hu : up.1 ∈ C.unitBases) (hnot : ¬ C.IsBoundaryParam up.1 up.2) :
    (internalFacetSwap up).1 ∈ C.unitBases := by
  rcases up with ⟨u, j, b⟩
  simp only [GridCube.mem_unitBases, GridCube.isBoundaryParam_iff, internalFacetSwap_fst]
    at hu hnot ⊢
  push Not at hnot
  intro k; by_cases hkj : k = j
  · subst hkj; simp only [Function.update_self]; have huj := hu k
    cases b
    · have := hnot.1 rfl; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have := hnot.2 rfl; simp only [↓reduceIte]; omega
  · simp only [Function.update_of_ne hkj]; exact hu k

/-- If $u \in U(C)$ (`PaperLib.Combinatorics.Grid.GridCube.unitBases`), then the image of $(u, p)$
under `PaperLib.Combinatorics.Grid.internalFacetSwap` is not a boundary parameter of $C$. -/
lemma GridCube.not_isBoundaryParam_swap {d : ℕ} {C : GridCube d}
    {up : (Fin d → ℤ) × (Fin d × Bool)}
    (hu : up.1 ∈ C.unitBases) :
    ¬ C.IsBoundaryParam (internalFacetSwap up).1 (internalFacetSwap up).2 := by
  rcases up with ⟨u, j, b⟩
  simp only [GridCube.mem_unitBases, GridCube.isBoundaryParam_iff,
    internalFacetSwap_fst, internalFacetSwap_snd, Function.update_self] at hu ⊢
  have huj := hu j
  cases b
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Bool.false_ne_true h1.symm
    · simp only [Bool.false_eq_true, ↓reduceIte] at h2; omega
  · rintro (⟨_, h1⟩ | ⟨h2, _⟩)
    · simp only [↓reduceIte] at h1; omega
    · exact Bool.false_ne_true h2

/-- In any $d$-dimensional cube $C$ with positive side lengths, the sum over all unit $d$-cubes in
$C$ of the number of facets satisfying $P$ has the same parity as $|\{F \in \partial C \mid P(F)\}|$
(`PaperLib.Combinatorics.Grid.GridCube.boundaryFacets`). -/
lemma GridCube.odd_sum_card_facets_filter_iff {d : ℕ} {C : GridCube d}
    (hside : ∀ j : Fin d, C.low j < C.high j) (P : UnitCube d → Prop) [DecidablePred P] :
    Odd (∑ u ∈ C.unitBases, ((fullUnitCube d u).facets.filter P).card) ↔
      Odd (C.boundaryFacets.filter P).card := by
  -- Step 1: Rewrite the sum as the cardinality of the facet-parameter set `S`.
  set V := (Finset.univ : Finset (Fin d)) ×ˢ ({false, true} : Finset Bool)
  set F := fun up : (Fin d → ℤ) × (Fin d × Bool) ↦ (fullUnitCube d up.1).facet up.2.1 up.2.2
  have h1 : ∀ u ∈ C.unitBases,
      ((fullUnitCube d u).facets.filter P).card = (V.filter (fun p ↦ P (F (u, p)))).card :=
    fun u _ ↦ (fullUnitCube d u).card_facets_filter_eq P
  have hprod :
      ∑ u ∈ C.unitBases, (V.filter (fun p ↦ P (F (u, p)))).card =
        ((C.unitBases ×ˢ V).filter (fun up ↦ P (F up))).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [Finset.sum_congr rfl h1, hprod]
  -- Step 2: Partition `S` into boundary (`Sb`) and interior (`Si`) parameters.
  set S := (C.unitBases ×ˢ V).filter (fun up ↦ P (F up))
  set Sb := S.filter (fun up ↦ C.IsBoundaryParam up.1 up.2)
  set Si := S.filter (fun up ↦ ¬ C.IsBoundaryParam up.1 up.2)
  have hsplit : S.card = Sb.card + Si.card :=
    (Finset.card_filter_add_card_filter_not
      (fun up : (Fin d → ℤ) × (Fin d × Bool) ↦ C.IsBoundaryParam up.1 up.2)).symm
  have hSb : (C.boundaryFacets.filter P).card = Sb.card := by
    rw [GridCube.boundaryFacets_def, Finset.filter_image]
    have hsub : ((C.unitBases ×ˢ V).filter (fun up ↦ C.IsBoundaryParam up.1 up.2)).filter
        (fun up ↦ P (F up)) = Sb := by ext up; simp only [Sb, S, Finset.mem_filter]; tauto
    rw [Finset.card_image_of_injOn
      ((C.injOn_boundaryParam hside).mono (fun x hx ↦ (Finset.mem_filter.mp hx).1)), hsub]
  -- Step 3: Pair interior parameters via `internalFacetSwap`, making `Si.card` even.
  have hSi : Even Si.card := by
    refine even_card_of_involution Si internalFacetSwap ?_
      (fun x _ ↦ internalFacetSwap_involutive x) (fun x _ ↦ internalFacetSwap_ne_self x)
    intro up hup
    simp only [Si, S, V, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_insert, Finset.mem_singleton, true_and] at hup ⊢
    rcases hup with ⟨⟨⟨hu, _⟩, hP⟩, hnot⟩
    refine ⟨⟨⟨C.swap_fst_mem_unitBases hu hnot,
      by cases up.2.2 <;> simp [internalFacetSwap_snd]⟩,
      by simp only [F, internalFacetSwap_facet_eq, hP]⟩, C.not_isBoundaryParam_swap hu⟩
  rw [hsplit, hSb]; rcases hSi with ⟨k, hk⟩
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m + k, by omega⟩⟩

/-- Discrete Brouwer bad-cube parity theorem: if $C$ is a $d$-dimensional grid cube with positive
side lengths ($\mathrm{low}_j < \mathrm{high}_j$ for all $j$), the number of bad
$(d-1)$-dimensional unit cubes on the boundary of $C$ is odd, and $f$ is direction-preserving on
$P(C)$ (`PaperLib.Combinatorics.Grid.GridCube.points`), then $f$ has a zero point in $P(C)$. -/
theorem exists_zero_of_odd_boundary_badCubes {d : ℕ} {C : GridCube d}
    (hside : ∀ j : Fin d, C.low j < C.high j) {f : (Fin d → ℤ) → (Fin d → ℤ)}
    (hdp : IsDirectionPreservingOn (C.points : Set (Fin d → ℤ)) f)
    (hodd : Odd (C.boundaryFacets.filter (IsBadCube f (d - 1))).card) :
    ∃ x ∈ C.points, f x = 0 := by
  have hsum_odd := (odd_sum_iff_odd_card_filter_odd _ _).mp
    ((C.odd_sum_card_facets_filter_iff hside (IsBadCube f (d - 1))).mpr hodd)
  have hpos_card : 0 < (C.unitBases.filter
      (fun u ↦ Odd ((fullUnitCube d u).facets.filter (IsBadCube f (d - 1))).card)).card := by
    rcases hsum_odd with ⟨_, hm⟩; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos_card
  rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_odd⟩
  have hsub : (fullUnitCube d u).vertices ⊆ C.points := C.fullUnitCube_vertices_subset hu_mem
  obtain ⟨x, hx, hfx⟩ :=
    exists_zero_in_unitCube_of_odd_bad (fullUnitCube_dirs u)
      (hdp.mono (Finset.coe_subset.mpr hsub)) hu_odd
  exact ⟨x, hsub hx, hfx⟩

/-- Joint-satisfiability witness for
`PaperLib.Combinatorics.Grid.exists_zero_of_odd_boundary_badCubes` on the $2 \times 2$ grid cube
$[\mathbf{0}, (2, 2)] \subseteq \mathbb{Z}^2$: setting $f(0, 0) = \mathbf{e}_0$,
$f(x_0, 0) = \mathbf{e}_1$ for $x_0 \ge 1$, and $f(x) = \mathbf{0}$ elsewhere defines a
direction-preserving field on $P(C)$ with an odd number of bad $1$-cubes on $\partial C$. -/
lemma exists_directionPreservingOn_and_odd_boundary_badCubes :
    ∃ C : GridCube 2, (∀ j : Fin 2, C.low j < C.high j) ∧
      ∃ f : (Fin 2 → ℤ) → (Fin 2 → ℤ),
        IsDirectionPreservingOn (C.points : Set (Fin 2 → ℤ)) f ∧
          Odd (C.boundaryFacets.filter (IsBadCube f 1)).card :=
  ⟨⟨0, fun _ ↦ 2⟩, by decide,
    fun x ↦ if x 0 = 0 ∧ x 1 = 0 then stdBasisVec 2 0
      else if 1 ≤ x 0 ∧ x 1 = 0 then stdBasisVec 2 1 else 0,
    isDirectionPreservingOn_two_piecewise _ (fun x ↦ x 0 = 0 ∧ x 1 = 0)
      (fun x ↦ 1 ≤ x 0 ∧ x 1 = 0),
    by decide⟩

end GridCubeParity

end PaperLib.Combinatorics.Grid

end
