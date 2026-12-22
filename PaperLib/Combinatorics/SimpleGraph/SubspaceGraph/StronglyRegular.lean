module

public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.Basic
public import PaperLib.LinearAlgebra.BilinearForm.NullPolarity
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.NullPolarity
import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Strongly Regular $q$-ary Subspace Graphs and Their Classification

This module develops strongly regular subspace graphs ($q$-ary SRGs) on a finite-dimensional
vector space $W$ over a field $K$ (or division ring $K$ for the core definitions and spread
constructions):

1. **Strongly regular subspace graphs (`PaperLib.SubspaceGraph.IsSRG`)**: $k$-regular subspace
   graphs whose adjacent (resp. distinct non-adjacent) vertices have $\ell$ (resp. $\mu$) common
   neighbors in $\Gamma(\mathcal{E})$, with `_def`/`_iff` unfoldings, transport (`IsSRG.map`,
   `ProjEquiv.isSRG_iff`), bridge to `SimpleGraph.IsSRGWith` (`IsSRG.isSRGWith_simpleGraph`), and
   boundary examples (`isSRG_emptyGraph`, `isSRG_completeGraph`).
2. **Symplectic subspace graphs (`PaperLib.SubspaceGraph.symplecticGraph`)**: totally isotropic
   $2$-subspaces for a bilinear form $B$, proving `isRegular_symplecticGraph`,
   `nhdSubspace_symplecticGraph`, and `isSRG_symplecticGraph` with parameters
   $(v, v - 2, [v - 2]_q - 2, [v - 2]_q; q)$.
3. **Spread-union SRGs (`PaperLib.SubspaceGraph.spreadCompleteUnion`)**: union of complete subspace
   graphs on the members of an $n$-spread $S$, matching
   `spreadUnion S (fun U ↦ completeGraph K U)` and giving SRGs with parameters
   $(v, n - 1, [n]_q - 2, 0; q)$ for $n \ge 2$ (`isSRG_spreadCompleteUnion`) and `emptyGraph` for
   $n = 1$ (`isSRG_spreadCompleteUnion_one`).
4. **Classification (`PaperLib.SubspaceGraph.IsSRG.classification`,
   `PaperLib.SubspaceGraph.IsSRG.eq_empty_or_complete_of_eq`)**: every strongly regular $q$-ary
   graph over $\mathbb{F}_q$ is either `spreadCompleteUnion S` for a $(k + 1)$-spread $S$, or
   `symplecticGraph B` with even $v \ge 4$, $k = v - 2$, $\mu = [v - 2]_q$, and
   $\ell = [v - 2]_q - 2$; if $\ell = \mu$, it is empty or complete.
5. **Concrete `[Nontrivial]` witnesses** over `ZMod 2` on `Fin 4 → ZMod 2` (`stdSymplecticForm`,
   symplectic SRG $(4, 2, 1, 3; 2)$ separated from spread unions) and `Fin 3 → ZMod 2`.

## Main definitions

- `PaperLib.SubspaceGraph.IsSRG`, `PaperLib.SubspaceGraph.symplecticGraph`,
  `PaperLib.SubspaceGraph.spreadCompleteUnion`, `PaperLib.SubspaceGraph.stdSymplecticForm`.

## Main results

- `PaperLib.SubspaceGraph.isSRG_def`, `PaperLib.SubspaceGraph.isSRG_iff`,
  `PaperLib.SubspaceGraph.IsSRG.isRegular`, `PaperLib.SubspaceGraph.IsSRG.isSubspaceGraph`,
  `PaperLib.SubspaceGraph.IsSRG.ncard_commonNeighbors_of_adj`,
  `PaperLib.SubspaceGraph.IsSRG.ncard_commonNeighbors_of_not_adj`,
  `PaperLib.SubspaceGraph.IsSRG.map`, `PaperLib.SubspaceGraph.ProjEquiv.isSRG_iff`,
  `PaperLib.SubspaceGraph.IsSRG.isSRGWith_simpleGraph`,
  `PaperLib.SubspaceGraph.isSRG_emptyGraph`, `PaperLib.SubspaceGraph.isSRG_completeGraph`.
- `PaperLib.SubspaceGraph.symplecticGraph_def`, `PaperLib.SubspaceGraph.mem_symplecticGraph_iff`,
  `PaperLib.SubspaceGraph.isSubspaceGraph_symplecticGraph`,
  `PaperLib.SubspaceGraph.adj_symplecticGraph_iff`,
  `PaperLib.SubspaceGraph.isRegular_symplecticGraph`,
  `PaperLib.SubspaceGraph.nhdSubspace_symplecticGraph`,
  `PaperLib.SubspaceGraph.isSRG_symplecticGraph`.
- `PaperLib.SubspaceGraph.spreadCompleteUnion_def`,
  `PaperLib.SubspaceGraph.mem_spreadCompleteUnion_iff`,
  `PaperLib.SubspaceGraph.spreadCompleteUnion_eq_spreadUnion`,
  `PaperLib.SubspaceGraph.isSubspaceGraph_spreadCompleteUnion`,
  `PaperLib.SubspaceGraph.adj_spreadCompleteUnion_iff`,
  `PaperLib.SubspaceGraph.spreadCompleteUnion_of_isSpread_one`,
  `PaperLib.SubspaceGraph.isRegular_spreadCompleteUnion`,
  `PaperLib.SubspaceGraph.isSRG_spreadCompleteUnion`,
  `PaperLib.SubspaceGraph.isSRG_spreadCompleteUnion_one`.
- `PaperLib.SubspaceGraph.IsSRG.classification`,
  `PaperLib.SubspaceGraph.IsSRG.eq_empty_or_complete_of_eq`.

## References

- A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Cambridge University Press, 2022.
  DOI: `10.1017/9781009057226`.
- Z. Tang and Z.-X. Wan, *Symplectic graphs and their automorphisms*, European J. Combin. 27 (2006),
  no. 1, 38–50. DOI: `10.1016/j.ejc.2004.08.002`.
- W. M. Kantor, *Strongly regular graphs defined by spreads*, Israel J. Math. 41 (1982), no. 4,
  298–312. DOI: `10.1007/bf02760536`.
* Dean Crnković, Maarten De Boeck, Francesco Pavese, Andrea Švob, *q-Analogs of divisible design
  graphs and Deza graphs*, arXiv:2405.13230 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SubspaceGraph

section SRGBasic

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- A subspace graph $\mathcal{E}$ on $W$ is *strongly regular* with regularity $k$ and
common-neighbor parameters $(\ell, \mu)$ if it is $k$-regular, every adjacent pair of vertices
has $\ell$ common neighbors in $\Gamma(\mathcal{E})$, and every distinct non-adjacent pair of
vertices has $\mu$ common neighbors in $\Gamma(\mathcal{E})$. -/
def IsSRG (E : Set (Submodule K W)) (k ℓ μ : ℕ) : Prop :=
  IsRegular E k ∧
    (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = ℓ) ∧
    (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = μ)

/-- Definitional unfolding of `PaperLib.SubspaceGraph.IsSRG`. -/
theorem isSRG_def (E : Set (Submodule K W)) (k ℓ μ : ℕ) :
    IsSRG E k ℓ μ = (IsRegular E k ∧
      (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = ℓ) ∧
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ Adj E X Y →
        ((simpleGraph E).commonNeighbors X Y).ncard = μ)) := by rfl

@[grind =]
theorem isSRG_iff {E : Set (Submodule K W)} {k ℓ μ : ℕ} :
    IsSRG E k ℓ μ ↔ IsRegular E k ∧
      (∀ ⦃X Y : Vertex K W⦄, Adj E X Y → ((simpleGraph E).commonNeighbors X Y).ncard = ℓ) ∧
      (∀ ⦃X Y : Vertex K W⦄, X ≠ Y → ¬ Adj E X Y →
        ((simpleGraph E).commonNeighbors X Y).ncard = μ) := Iff.rfl

/-- Every strongly regular subspace graph is $k$-regular. -/
theorem IsSRG.isRegular {E : Set (Submodule K W)} {k ℓ μ : ℕ} (hE : IsSRG E k ℓ μ) :
    IsRegular E k := hE.1

/-- Every strongly regular subspace graph is a subspace graph. -/
theorem IsSRG.isSubspaceGraph {E : Set (Submodule K W)} {k ℓ μ : ℕ} (hE : IsSRG E k ℓ μ) :
    IsSubspaceGraph E := hE.1.isSubspaceGraph

/-- Adjacent vertices in a strongly regular subspace graph have $\ell$ common neighbors. -/
theorem IsSRG.ncard_commonNeighbors_of_adj {E : Set (Submodule K W)} {k ℓ μ : ℕ}
    (hE : IsSRG E k ℓ μ) {X Y : Vertex K W} (hadj : Adj E X Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard = ℓ := hE.2.1 hadj

/-- Distinct non-adjacent vertices in a strongly regular subspace graph have $\mu$ common
neighbors. -/
theorem IsSRG.ncard_commonNeighbors_of_not_adj {E : Set (Submodule K W)} {k ℓ μ : ℕ}
    (hE : IsSRG E k ℓ μ) {X Y : Vertex K W} (hne : X ≠ Y) (hnadj : ¬ Adj E X Y) :
    ((simpleGraph E).commonNeighbors X Y).ncard = μ := hE.2.2 hne hnadj

/-- The empty subspace graph is strongly regular with parameters $k = 0$, $\mu = 0$, and arbitrary
$\ell \in \mathbb{N}$. -/
theorem isSRG_emptyGraph (ℓ : ℕ) : IsSRG (emptyGraph K W) 0 ℓ 0 := by
  refine ⟨isRegular_emptyGraph, fun X Y h ↦ (adj_emptyGraph_iff.mp h).elim, fun X Y _ _ ↦ ?_⟩
  have hempty : (simpleGraph (emptyGraph K W)).commonNeighbors X Y = ∅ := by
    ext Z; simp only [SimpleGraph.mem_commonNeighbors, simpleGraph_adj, adj_emptyGraph_iff,
      Set.mem_empty_iff_false, and_self]
  rw [hempty, Set.ncard_empty]

end SRGBasic

section SRGTransport

variable {K W₁ W₂ : Type*} [DivisionRing K]
  [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]

private lemma ncard_commonNeighbors_eq_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (x y : V₁) :
    (G₂.commonNeighbors (e x) (e y)).ncard = (G₁.commonNeighbors x y).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr ⟨fun z ↦ ⟨e z.val, e.map_rel_iff.mpr z.property.1, e.map_rel_iff.mpr
      z.property.2⟩,
    fun z ↦ ⟨e.symm z.val, by simpa using e.symm.map_rel_iff.mpr z.property.1,
      by simpa using e.symm.map_rel_iff.mpr z.property.2⟩,
    fun z ↦ Subtype.ext (e.symm_apply_apply z.val),
    fun z ↦ Subtype.ext (e.apply_symm_apply z.val)⟩).symm

/-- Transport of strong regularity along a $K$-linear equivalence carrying $\mathcal{E}_1$ onto
$\mathcal{E}_2$. -/
theorem IsSRG.map {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)} {k ℓ μ : ℕ}
    (hE₁ : IsSRG E₁ k ℓ μ) (e : W₁ ≃ₗ[K] W₂)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) : IsSRG E₂ k ℓ μ := by
  let φ := simpleGraphIsoOfLinearEquiv e he
  refine ⟨hE₁.isRegular.map e he, fun X Y hadj ↦ ?_, fun X Y hne hnadj ↦ ?_⟩
  · have hadj₁ : Adj E₁ (φ.symm X) (φ.symm Y) := by
      rw [← simpleGraph_adj, ← φ.map_rel_iff, φ.apply_symm_apply, φ.apply_symm_apply,
        simpleGraph_adj]; exact hadj
    rw [← φ.apply_symm_apply X, ← φ.apply_symm_apply Y, ncard_commonNeighbors_eq_of_iso φ]
    exact hE₁.ncard_commonNeighbors_of_adj hadj₁
  · have hnadj₁ : ¬ Adj E₁ (φ.symm X) (φ.symm Y) := fun h ↦ hnadj (by
      rw [← simpleGraph_adj, ← φ.apply_symm_apply X, ← φ.apply_symm_apply Y, φ.map_rel_iff,
        simpleGraph_adj]; exact h)
    rw [← φ.apply_symm_apply X, ← φ.apply_symm_apply Y, ncard_commonNeighbors_eq_of_iso φ]
    exact hE₁.ncard_commonNeighbors_of_not_adj
      (fun h ↦ hne (by rw [← φ.apply_symm_apply X, ← φ.apply_symm_apply Y, h])) hnadj₁

/-- Projective equivalence preserves strong regularity. -/
theorem ProjEquiv.isSRG_iff {E₁ : Set (Submodule K W₁)} {E₂ : Set (Submodule K W₂)}
    {k ℓ μ : ℕ} (h : ProjEquiv E₁ E₂) : IsSRG E₁ k ℓ μ ↔ IsSRG E₂ k ℓ μ :=
  ⟨fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h; exact hE.map e he,
    fun hE ↦ by obtain ⟨e, he⟩ := projEquiv_iff.mp h.symm; exact hE.map e he⟩

end SRGTransport

section SRGBridge

variable {K W : Type*} [DivisionRing K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- **Bridge to classical SRGs**: the underlying simple graph $\Gamma(\mathcal{E})$ of a strongly
regular $q$-ary graph with parameters $(v, k, \ell, \mu; q)$ is a classical strongly regular graph
with parameters $([v]_q, [k + 1]_q - 1, \ell, \mu)$. -/
theorem IsSRG.isSRGWith_simpleGraph {E : Set (Submodule K W)} {k ℓ μ : ℕ}
    (hE : IsSRG E k ℓ μ) [Fintype (Vertex K W)] [DecidableRel (simpleGraph E).Adj] :
    (simpleGraph E).IsSRGWith (qBinom (Fintype.card K) (Module.finrank K W) 1)
      (qBinom (Fintype.card K) (k + 1) 1 - 1) ℓ μ where
  card := card_vertex
  regular := hE.isRegular.isRegularOfDegree
  of_adj X Y hadj := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hE.ncard_commonNeighbors_of_adj (simpleGraph_adj.mp hadj)
  of_not_adj X Y hne hnadj := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hE.ncard_commonNeighbors_of_not_adj hne fun h ↦ hnadj (simpleGraph_adj.mpr h)

/-- Over a finite division ring, the complete subspace graph on a space of dimension $v \ge 1$ is
strongly regular with $k = v - 1$, $\ell = [v]_q - 2$, and arbitrary $\mu \in \mathbb{N}$. -/
theorem isSRG_completeGraph (hv : 1 ≤ Module.finrank K W) (μ : ℕ) :
    IsSRG (completeGraph K W) (Module.finrank K W - 1)
      (qBinom (Fintype.card K) (Module.finrank K W) 1 - 2) μ := by
  have hreg := isRegular_completeGraph (K := K) (W := W) hv
  refine ⟨hreg, fun X Y hadj ↦ ?_, fun X Y hne hnadj ↦ (hnadj (adj_completeGraph_iff.mpr hne)).elim⟩
  rw [hreg.ncard_commonNeighbors_of_adj hadj, nhdSubspace_completeGraph hv X,
    nhdSubspace_completeGraph hv Y, inf_idem, finrank_top]

end SRGBridge

section SymplecticGraph

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The symplectic subspace graph $\mathcal{E}_B$ associated to a bilinear form $B$ on $W$: the
set of all totally $B$-isotropic $2$-dimensional $K$-subspaces of $W$. -/
def symplecticGraph (B : LinearMap.BilinForm K W) : Set (Submodule K W) :=
  {e : Submodule K W | Module.finrank K e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, B x y = 0}

/-- Definitional unfolding of `PaperLib.SubspaceGraph.symplecticGraph`. -/
theorem symplecticGraph_def (B : LinearMap.BilinForm K W) :
    symplecticGraph B =
      {e : Submodule K W | Module.finrank K e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, B x y = 0} := by rfl

@[grind =]
theorem mem_symplecticGraph_iff (B : LinearMap.BilinForm K W) (e : Submodule K W) :
    e ∈ symplecticGraph B ↔ Module.finrank K e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, B x y = 0 := Iff.rfl

/-- Every `symplecticGraph B` is a subspace graph. -/
theorem isSubspaceGraph_symplecticGraph (B : LinearMap.BilinForm K W) :
    IsSubspaceGraph (symplecticGraph B) :=
  isSubspaceGraph_iff.mpr fun _ he ↦ (mem_symplecticGraph_iff B _).mp he |>.1

private lemma bilin_eq_zero_of_mem_vertex {B : LinearMap.BilinForm K W} (hAlt : B.IsAlt)
    {X : Vertex K W} {x y : W} (hx : x ∈ X.val) (hy : y ∈ X.val) : B x y = 0 := by
  obtain ⟨v, _, hspan⟩ := exists_span_singleton_eq X
  rw [← hspan, Submodule.mem_span_singleton] at hx hy
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt.self_eq_zero, mul_zero]

/-- For an alternating bilinear form $B$, two vertices $X, Y$ are adjacent in `symplecticGraph B`
iff $X \ne Y$ and $B(x, y) = 0$ for all $x \in X$ and $y \in Y$. -/
theorem adj_symplecticGraph_iff {B : LinearMap.BilinForm K W} (hAlt : B.IsAlt)
    {X Y : Vertex K W} : Adj (symplecticGraph B) X Y ↔
        X ≠ Y ∧ ∀ x ∈ X.val, ∀ y ∈ Y.val, B x y = 0 := by
  rw [adj_iff, mem_symplecticGraph_iff]
  refine ⟨fun ⟨hne, _, hB⟩ ↦ ⟨hne, fun x hx y hy ↦
    hB x (Submodule.mem_sup_left hx) y (Submodule.mem_sup_right hy)⟩, ?_⟩
  rintro ⟨hne, hB⟩; refine ⟨hne, finrank_sup_vertex hne, fun u hu v hv ↦ ?_⟩
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    bilin_eq_zero_of_mem_vertex hAlt hx₁ hx₂, hB x₁ hx₁ y₂ hy₂, ← hAlt.neg_eq x₂ y₁,
    hB x₂ hx₂ y₁ hy₁, neg_zero, bilin_eq_zero_of_mem_vertex hAlt hy₁ hy₂]; ring

private lemma closedNhd_symplecticGraph_iff {B : LinearMap.BilinForm K W} (hAlt : B.IsAlt)
    {X Y : Vertex K W} : Y ∈ closedNhd (symplecticGraph B) X ↔ Y.val ≤ B.orthogonal X.val := by
  rw [mem_closedNhd_iff, adj_symplecticGraph_iff hAlt]; constructor
  · rintro (rfl | ⟨_, hB⟩) y hy x hx; exacts [bilin_eq_zero_of_mem_vertex hAlt hx hy, hB x hx y hy]
  · intro hle; by_cases hXY : Y = X
    · exact Or.inl hXY
    · exact Or.inr ⟨Ne.symm hXY, fun x hx y hy ↦ hle hy x hx⟩

/-- For a nondegenerate alternating form $B$ on a finite-dimensional space $W$ with
$\dim_K W \ge 2$, `symplecticGraph B` is $(v - 2)$-regular. -/
theorem isRegular_symplecticGraph [FiniteDimensional K W] {B : LinearMap.BilinForm K W}
    (hAlt : B.IsAlt) (hNdeg : B.Nondegenerate) (hv : 2 ≤ Module.finrank K W) :
    IsRegular (symplecticGraph B) (Module.finrank K W - 2) :=
  isRegular_iff.mpr ⟨isSubspaceGraph_symplecticGraph B, fun X ↦ ⟨B.orthogonal X.val,
    by rw [B.finrank_orthogonal hNdeg, X.property]; omega, fun _ ↦ closedNhd_symplecticGraph_iff
        hAlt⟩⟩

/-- The closed neighborhood subspace of a vertex $X$ in `symplecticGraph B` is the orthogonal
complement $X^{\perp_B}$. -/
theorem nhdSubspace_symplecticGraph [FiniteDimensional K W] {B : LinearMap.BilinForm K W}
    (hAlt : B.IsAlt) (hNdeg : B.Nondegenerate) (hv : 2 ≤ Module.finrank K W) (X : Vertex K W) :
    (isRegular_symplecticGraph hAlt hNdeg hv).nhdSubspace X = B.orthogonal X.val :=
  ((isRegular_symplecticGraph hAlt hNdeg hv).nhdSubspace_unique
    fun _ ↦ closedNhd_symplecticGraph_iff hAlt).symm

private lemma orthogonal_inf_orthogonal {B : LinearMap.BilinForm K W} (U V : Submodule K W) :
    B.orthogonal U ⊓ B.orthogonal V = B.orthogonal (U ⊔ V) := by
  ext x; simp only [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun ⟨hU, hV⟩ w hw ↦ ?_, fun hUV ↦ ⟨fun u hu ↦ hUV u (Submodule.mem_sup_left hu),
      fun v hv ↦ hUV v (Submodule.mem_sup_right hv)⟩⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  rw [map_add, LinearMap.add_apply, hU u hu, hV v hv, add_zero]

/-- **Symplectic polarity construction**: for a nondegenerate alternating bilinear form $B$ on a
finite-dimensional space $W$ over a finite field $\mathbb{F}_q$ with $\dim_K W = v \ge 4$,
`symplecticGraph B` is strongly regular with parameters
$(v, v - 2, [v - 2]_q - 2, [v - 2]_q; q)$. -/
theorem isSRG_symplecticGraph [Fintype K] [FiniteDimensional K W] {B : LinearMap.BilinForm K W}
    (hAlt : B.IsAlt) (hNdeg : B.Nondegenerate) (hv : 4 ≤ Module.finrank K W) :
    IsSRG (symplecticGraph B) (Module.finrank K W - 2)
      (qBinom (Fintype.card K) (Module.finrank K W - 2) 1 - 2)
      (qBinom (Fintype.card K) (Module.finrank K W - 2) 1) := by
  have hv2 : 2 ≤ Module.finrank K W := by omega
  have hreg := isRegular_symplecticGraph hAlt hNdeg hv2
  have hfin_inf : ∀ {X Y : Vertex K W}, X ≠ Y →
      Module.finrank K ↥(hreg.nhdSubspace X ⊓ hreg.nhdSubspace Y) = Module.finrank K W - 2 := by
    intro X Y hne; rw [nhdSubspace_symplecticGraph hAlt hNdeg hv2 X,
      nhdSubspace_symplecticGraph hAlt hNdeg hv2 Y, orthogonal_inf_orthogonal,
      B.finrank_orthogonal hNdeg, finrank_sup_vertex hne]
  refine ⟨hreg, fun X Y hadj ↦ ?_, fun X Y hne hnadj ↦ ?_⟩
  · rw [hreg.ncard_commonNeighbors_of_adj hadj, hfin_inf hadj.ne]
  · rw [hreg.ncard_commonNeighbors_of_not_adj hne hnadj, hfin_inf hne]

end SymplecticGraph

section SpreadCompleteUnion

variable {K W : Type*} [DivisionRing K] [AddCommGroup W] [Module K W]

/-- The union of the complete subspace graphs on the members of a family $S$ of subspaces of $W$:
$\bigcup_{U \in S} \binom{U}{2}$. -/
def spreadCompleteUnion (S : Set (Submodule K W)) : Set (Submodule K W) :=
  ⋃ U ∈ S, {e : Submodule K W | e ≤ U ∧ Module.finrank K e = 2}

/-- Definitional unfolding of `PaperLib.SubspaceGraph.spreadCompleteUnion`. -/
theorem spreadCompleteUnion_def (S : Set (Submodule K W)) :
    spreadCompleteUnion S =
      ⋃ U ∈ S, {e : Submodule K W | e ≤ U ∧ Module.finrank K e = 2} := by rfl

@[grind =]
theorem mem_spreadCompleteUnion_iff {S : Set (Submodule K W)} {e : Submodule K W} :
    e ∈ spreadCompleteUnion S ↔ ∃ U ∈ S, e ≤ U ∧ Module.finrank K e = 2 := by
  simp only [spreadCompleteUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Equivalence with `PaperLib.SubspaceGraph.spreadUnion` applied to the complete subspace graph on
each member of $S$. -/
theorem spreadCompleteUnion_eq_spreadUnion (S : Set (Submodule K W)) :
    spreadCompleteUnion S = spreadUnion S (fun U ↦ completeGraph K U) := by
  ext e; rw [mem_spreadCompleteUnion_iff, mem_spreadUnion_iff]; constructor
  · rintro ⟨U, hUS, heU, hdim⟩; refine ⟨U, hUS, e.comap U.subtype, ?_, ?_⟩
    · rw [mem_completeGraph_iff, (Submodule.comapSubtypeEquivOfLe heU).finrank_eq]; exact hdim
    · rw [Submodule.map_comap_subtype, inf_eq_right.mpr heU]
  · rintro ⟨U, hUS, e', he', rfl⟩; rw [mem_completeGraph_iff] at he'
    refine ⟨U, hUS, Submodule.map_subtype_le U e', ?_⟩
    rwa [(Submodule.equivMapOfInjective U.subtype U.injective_subtype e').symm.finrank_eq]

/-- Every `spreadCompleteUnion S` is a subspace graph. -/
theorem isSubspaceGraph_spreadCompleteUnion (S : Set (Submodule K W)) :
    IsSubspaceGraph (spreadCompleteUnion S) :=
  isSubspaceGraph_iff.mpr fun _ he ↦ (mem_spreadCompleteUnion_iff.mp he).choose_spec.2.2

/-- Two vertices are adjacent in `spreadCompleteUnion S` iff they are distinct and contained in a
common member of $S$. -/
theorem adj_spreadCompleteUnion_iff {S : Set (Submodule K W)} {X Y : Vertex K W} :
    Adj (spreadCompleteUnion S) X Y ↔ X ≠ Y ∧ ∃ U ∈ S, X.val ≤ U ∧ Y.val ≤ U := by
  rw [adj_iff, mem_spreadCompleteUnion_iff]
  refine ⟨fun ⟨hne, U, hUS, hle, _⟩ ↦
    ⟨hne, U, hUS, le_sup_left.trans hle, le_sup_right.trans hle⟩, ?_⟩
  rintro ⟨hne, U, hUS, hXU, hYU⟩; exact ⟨hne, U, hUS, sup_le hXU hYU, finrank_sup_vertex hne⟩

/-- For a $1$-spread $S$ (whose members are $1$-dimensional lines), `spreadCompleteUnion S` is the
empty subspace graph. -/
theorem spreadCompleteUnion_of_isSpread_one {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread 1 S) : spreadCompleteUnion S = emptyGraph K W := by
  ext e; rw [mem_spreadCompleteUnion_iff, mem_emptyGraph_iff, iff_false]
  rintro ⟨U, hUS, heU, hdim⟩
  have : FiniteDimensional K U :=
    Module.finite_of_finrank_pos (by rw [hS.1.1 U hUS]; exact Nat.zero_lt_one)
  have hmono := Submodule.finrank_mono heU; rw [hdim, hS.1.1 U hUS] at hmono; omega

private lemma closedNhd_spreadCompleteUnion_iff_of_mem {n : ℕ} {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread n S) {U : Submodule K W} (hUS : U ∈ S)
    {X : Vertex K W} (hXU : X.val ≤ U) (Y : Vertex K W) :
    Y ∈ closedNhd (spreadCompleteUnion S) X ↔ Y.val ≤ U := by
  rw [mem_closedNhd_iff, adj_spreadCompleteUnion_iff]; constructor
  · rintro (rfl | ⟨_, U', hU'S, hXU', hYU'⟩)
    · exact hXU
    · exact ((exists_unique_mem_spread_of_vertex hS X).unique ⟨hU'S, hXU'⟩ ⟨hUS, hXU⟩) ▸ hYU'
  · intro hYU; by_cases hYX : Y = X
    · exact Or.inl hYX
    · exact Or.inr ⟨Ne.symm hYX, U, hUS, hXU, hYU⟩

/-- For an $n$-spread $S$ with $n \ge 1$, `spreadCompleteUnion S` is $(n - 1)$-regular. -/
theorem isRegular_spreadCompleteUnion {n : ℕ} (hn : 1 ≤ n) {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread n S) : IsRegular (spreadCompleteUnion S) (n - 1) := by
  refine isRegular_iff.mpr ⟨isSubspaceGraph_spreadCompleteUnion S, fun X ↦ ?_⟩
  obtain ⟨U, ⟨hUS, hXU⟩, -⟩ := exists_unique_mem_spread_of_vertex hS X
  exact ⟨U, by rw [hS.1.1 U hUS]; omega, closedNhd_spreadCompleteUnion_iff_of_mem hS hUS hXU⟩

private lemma nhdSubspace_spreadCompleteUnion_eq {n : ℕ} (hn : 1 ≤ n) {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread n S) {U : Submodule K W} (hUS : U ∈ S)
    {X : Vertex K W} (hXU : X.val ≤ U) : (isRegular_spreadCompleteUnion hn hS).nhdSubspace X = U :=
  ((isRegular_spreadCompleteUnion hn hS).nhdSubspace_unique
    (closedNhd_spreadCompleteUnion_iff_of_mem hS hUS hXU)).symm

/-- For a $1$-spread $S$, `spreadCompleteUnion S` is strongly regular with $k = 0$, $\mu = 0$, and
arbitrary $\ell \in \mathbb{N}$. -/
theorem isSRG_spreadCompleteUnion_one {S : Set (Submodule K W)}
    (hS : Projectivization.IsSpread 1 S) (ℓ : ℕ) : IsSRG (spreadCompleteUnion S) 0 ℓ 0 := by
  rw [spreadCompleteUnion_of_isSpread_one hS]; exact isSRG_emptyGraph ℓ

/-- **Spread-union construction**: over a finite division ring $\mathbb{F}_q$ and finite-dimensional
space $W$, for any $n$-spread $S$ with $n \ge 2$, `spreadCompleteUnion S` is strongly regular with
parameters $(v, n - 1, [n]_q - 2, 0; q)$. -/
theorem isSRG_spreadCompleteUnion [Fintype K] [FiniteDimensional K W] {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Submodule K W)} (hS : Projectivization.IsSpread n S) :
    IsSRG (spreadCompleteUnion S) (n - 1) (qBinom (Fintype.card K) n 1 - 2) 0 := by
  have hn1 : 1 ≤ n := by omega
  have hreg := isRegular_spreadCompleteUnion hn1 hS
  refine ⟨hreg, fun X Y hadj ↦ ?_, fun X Y hne hnadj ↦ ?_⟩
  · obtain ⟨U, hUS, hXU, hYU⟩ := (adj_spreadCompleteUnion_iff.mp hadj).2
    rw [hreg.ncard_commonNeighbors_of_adj hadj, nhdSubspace_spreadCompleteUnion_eq hn1 hS hUS hXU,
      nhdSubspace_spreadCompleteUnion_eq hn1 hS hUS hYU, inf_idem, hS.1.1 U hUS]
  · obtain ⟨U₁, ⟨hU₁S, hXU₁⟩, -⟩ := exists_unique_mem_spread_of_vertex hS X
    obtain ⟨U₂, ⟨hU₂S, hYU₂⟩, -⟩ := exists_unique_mem_spread_of_vertex hS Y
    have hU₁₂ : U₁ ≠ U₂ := fun heq ↦ hnadj (adj_spreadCompleteUnion_iff.mpr
      ⟨hne, U₁, hU₁S, hXU₁, heq ▸ hYU₂⟩)
    rw [hreg.ncard_commonNeighbors_of_not_adj hne hnadj,
      nhdSubspace_spreadCompleteUnion_eq hn1 hS hU₁S hXU₁,
      nhdSubspace_spreadCompleteUnion_eq hn1 hS hU₂S hYU₂,
      (hS.1.2 hU₁S hU₂S hU₁₂).eq_bot, finrank_bot, qBinom_zero_left_succ]

end SpreadCompleteUnion

section Classification

private lemma qBinom_sub_qBinom_one {q m n : ℕ} (hq : 2 ≤ q) (hmn : m ≤ n) :
    qBinom q n 1 - qBinom q m 1 = q ^ m * qBinom q (n - m) 1 := by
  have h1 : (qBinom q n 1 - qBinom q m 1) * (q - 1) = (q ^ m * qBinom q (n - m) 1) * (q - 1) := by
    have hpowm : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hpow_le : q ^ m ≤ q ^ n := Nat.pow_le_pow_right (by omega) hmn
    rw [Nat.sub_mul, qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one, mul_assoc,
      qBinom_one_right_mul_sub_one, Nat.mul_sub_left_distrib, mul_one, ← pow_add,
      Nat.add_sub_of_le hmn]; omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

private lemma coprime_qBinom_one (q : ℕ) {m : ℕ} (hm : 1 ≤ m) : Nat.Coprime q (qBinom q m 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [qBinom_succ_succ, pow_one, qBinom_zero_right]
  refine Nat.coprime_of_dvd fun p _ hpq hpdvd ↦ ?_
  exact Nat.Prime.not_dvd_one ‹_› ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpq _)).mp hpdvd)

private lemma eq_of_pow_mul_eq_pow_mul_coprime {q a b A B : ℕ} (hq : 2 ≤ q)
    (hA : Nat.Coprime q A) (hB : Nat.Coprime q B) (heq : q ^ a * A = q ^ b * B) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h2 : A = q ^ (b - a) * B := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) a)
      (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hlt.le]; exact heq)
    have hdvd : q ∣ A := by
      rw [h2, ← Nat.sub_add_cancel (by omega : 1 ≤ b - a), pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right q _) _
    have := Nat.le_of_dvd zero_lt_one (hA.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd); omega
  · rfl
  · have h2 : B = q ^ (a - b) * A := (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega : 0 < q) b)
      (by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hgt.le]; exact heq)).symm
    have hdvd : q ∣ B := by
      rw [h2, ← Nat.sub_add_cancel (by omega : 1 ≤ a - b), pow_succ']
      exact dvd_mul_of_dvd_left (dvd_mul_right q _) _
    have := Nat.le_of_dvd zero_lt_one (hB.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd); omega

private lemma not_five_mul_sq_eq_sq : ∀ q D : ℕ, 1 ≤ q → 5 * q ^ 2 ≠ D ^ 2 := by
  intro q; induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro D hq heq; have hp5 : Nat.Prime 5 := by decide
  obtain ⟨D₁, rfl⟩ := hp5.dvd_of_dvd_pow ⟨q ^ 2, heq.symm⟩
  have hq2 : q ^ 2 = 5 * D₁ ^ 2 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [heq]; ring)
  obtain ⟨q₁, rfl⟩ := hp5.dvd_of_dvd_pow ⟨D₁ ^ 2, hq2⟩
  exact ih q₁ (by omega) D₁ (by omega)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [← hq2]; ring))

private lemma exists_vertex_le_of_finrank_eq_two {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] {e : Submodule K W} (hdim : Module.finrank K e = 2) :
    ∃ X : Vertex K W, X.val ≤ e := by
  have hne_bot : e ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨w, hwe, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨lineVertex K hw0, by
    rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hwe⟩

private lemma exists_adj_and_not_adj_of_between {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {E : Set (Submodule K W)} {k : ℕ} (hreg : IsRegular E k)
    (hk1 : 1 ≤ k) (hkv : k + 2 ≤ Module.finrank K W) :
    ∃ X₀ Y₁ Y₂ : Vertex K W, Adj E X₀ Y₁ ∧ X₀ ≠ Y₂ ∧ ¬ Adj E X₀ Y₂ := by
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (M := W) (by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let X₀ : Vertex K W := lineVertex K hw₀
  obtain ⟨y₁, hy₁P, hy₁X⟩ := not_le_iff_exists_mem_notMem.mp (show ¬ hreg.nhdSubspace X₀ ≤ X₀.val
    from fun hle ↦ by
      have hm := Submodule.finrank_mono hle
      rw [hreg.finrank_nhdSubspace X₀, X₀.property] at hm; omega)
  have hy₁0 : y₁ ≠ 0 := fun h ↦ hy₁X (h ▸ X₀.val.zero_mem)
  have hne_top : hreg.nhdSubspace X₀ ≠ ⊤ := fun htop ↦ by
    have hd := hreg.finrank_nhdSubspace X₀; rw [htop, finrank_top] at hd; omega
  obtain ⟨y₂, -, hy₂P⟩ := not_le_iff_exists_mem_notMem.mp
    (show ¬ (⊤ : Submodule K W) ≤ hreg.nhdSubspace X₀ from fun h ↦ hne_top (top_le_iff.mp h))
  have hy₂0 : y₂ ≠ 0 := fun h ↦ hy₂P (h ▸ Submodule.zero_mem _)
  refine ⟨X₀, lineVertex K hy₁0, lineVertex K hy₂0, hreg.adj_iff_ne_and_le_nhdSubspace.mpr
    ⟨fun h ↦ hy₁X (h ▸ by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self y₁),
     by rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hy₁P⟩,
    fun h ↦ hy₂P (by
      rw [h]; exact hreg.le_nhdSubspace_self _
        (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self y₂)),
    fun hadj ↦ hy₂P ((hreg.adj_iff_ne_and_le_nhdSubspace.mp hadj).2
      (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self y₂))⟩

private lemma not_srg_b_eq_one_arith {q k ℓ D : ℕ} (hq : 2 ≤ q) (hk2 : 2 ≤ k)
    (hℓ_val : ℓ = qBinom q k 1 - 2) (hD1 : 1 ≤ D)
    (hDsq : ((ℓ : ℤ) - 1) ^ 2 + 4 * ((q : ℤ) * ((qBinom q k 1 : ℕ) : ℤ) - 1) = (D : ℤ) ^ 2)
    (hDpar : (2 : ℤ) ∣ ((ℓ : ℤ) - 1 - D)) : False := by
  by_cases hk_two : k = 2
  · rw [hk_two, qBinom_two_one_nat] at hℓ_val hDsq
    have hΔ5 : (ℓ : ℤ) - 1 = (q : ℤ) - 2 := by
      rw [hℓ_val, Nat.cast_sub (by omega : 2 ≤ q + 1), Nat.cast_add, Nat.cast_one]; ring
    rw [hΔ5] at hDsq; push_cast at hDsq
    exact not_five_mul_sq_eq_sq q D (by omega)
      (by exact_mod_cast (by linear_combination hDsq : (5 : ℤ) * (q : ℤ) ^ 2 = (D : ℤ) ^ 2))
  · have hk3 : 3 ≤ k := by omega
    have hq_k3 : 3 ≤ qBinom q k 1 := qBinom_one_ge_three hq hk2
    have hpar_add : (2 : ℤ) ∣ ((ℓ : ℤ) - 1 + D) :=
      (show (ℓ : ℤ) - 1 + D = ((ℓ : ℤ) - 1 - D) + 2 * D by ring) ▸ dvd_add hDpar ⟨D, rfl⟩
    obtain ⟨r, hr⟩ := hpar_add; obtain ⟨s, hs⟩ := hDpar
    have hℓz : (ℓ : ℤ) = ((qBinom q k 1 : ℕ) : ℤ) - 2 := by
      rw [hℓ_val, Nat.cast_sub (by omega)]; norm_num
    have hrs_sum : r + s = ((qBinom q k 1 : ℕ) : ℤ) - 3 := by linarith only [hr, hs, hℓz]
    have h4rs : 4 * (r * s) = ((ℓ : ℤ) - 1) ^ 2 - (D : ℤ) ^ 2 := by
      have hmul : 4 * (r * s) = (2 * r) * (2 * s) := by ring
      rw [← hr, ← hs] at hmul; linarith only [hmul]
    have hrs_prod : r * s = 1 - (q : ℤ) * ((qBinom q k 1 : ℕ) : ℤ) := by linarith only [h4rs, hDsq]
    have hprod_q : (r + (q : ℤ)) * (s + (q : ℤ)) = (q : ℤ) ^ 2 - 3 * q + 1 := by
      linear_combination hrs_prod + (q : ℤ) * hrs_sum
    have h1d : (1 : ℤ) ≤ D := by exact_mod_cast hD1
    have hrs_gt : s < r := by linarith only [hr, hs, h1d]
    have hrs_neg : r * s < 0 := by
      have h1 : (3 : ℤ) ≤ ((qBinom q k 1 : ℕ) : ℤ) := by exact_mod_cast hq_k3
      have h2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
      nlinarith only [hrs_prod, h1, h2]
    have hr_pos : 1 ≤ r := by nlinarith only [hrs_gt, hrs_neg]
    have hs_neg : s ≤ -1 := by nlinarith only [hrs_gt, hrs_neg]
    by_cases hq2 : q = 2
    · rw [hq2] at hprod_q
      have hprod2 : (r + 2) * (s + 2) = -1 := by norm_num at hprod_q; exact hprod_q
      have hdvd1 : r + 2 ∣ (1 : ℤ) := ⟨-(s + 2), by linear_combination hprod2⟩
      have hle := Int.le_of_dvd zero_lt_one hdvd1; omega
    · have hq3 : 3 ≤ q := by omega
      have hq3_val : qBinom q 3 1 = q ^ 2 + q + 1 := by
        rw [qBinom_succ_succ, pow_one, qBinom_zero_right, qBinom_two_one_nat]; ring
      have hq_mono : qBinom q 3 1 ≤ qBinom q k 1 := (qBinom_one_strictMono (by omega)).monotone hk3
      rw [hq3_val] at hq_mono
      have hr_lower : (q : ℤ) ^ 2 + q - 1 ≤ r := by
        have h1 : (q : ℤ) ^ 2 + q + 1 ≤ ((qBinom q k 1 : ℕ) : ℤ) := by exact_mod_cast hq_mono
        linarith only [hrs_sum, hs_neg, h1]
      have hq_int : (3 : ℤ) ≤ q := by exact_mod_cast hq3
      have hrq_pos : 0 < r + (q : ℤ) := by linarith only [hr_pos, hq_int]
      have hq_poly : 1 ≤ (q : ℤ) ^ 2 - 3 * q + 1 := by nlinarith only [hq_int]
      have hsq_pos : 1 ≤ s + (q : ℤ) := by nlinarith only [hprod_q, hq_poly, hrq_pos]
      have hr_upper : r + (q : ℤ) ≤ (q : ℤ) ^ 2 - 3 * q + 1 := by
        nlinarith only [hprod_q, hsq_pos, hrq_pos]
      linarith only [hr_lower, hr_upper, hq_int]

private lemma srg_discriminant_isSquare {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n)
    (hne : (2 : ℤ) * k + (n - 1 : ℤ) * ((ℓ : ℤ) - μ) ≠ 0) :
    ∃ D : ℕ, 1 ≤ D ∧ ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (D : ℤ) ^ 2 ∧
      (2 : ℤ) ∣ ((ℓ : ℤ) - μ - D) := by
  classical
  have hlk := hG.add_one_lt_k hμ hkn
  let Δ_int : ℤ := ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ)
  have hΔ_pos_int : 0 < Δ_int := by
    have h1 : (ℓ : ℤ) + 2 ≤ k := by exact_mod_cast hlk
    have h2 : Δ_int = ((ℓ : ℤ) - μ + 2) ^ 2 + 4 * ((k : ℤ) - ℓ - 1) := by dsimp [Δ_int]; ring
    nlinarith only [h1, h2, sq_nonneg ((ℓ : ℤ) - μ + 2)]
  let Δ : ℕ := Δ_int.toNat
  have hΔ_eq : (Δ : ℤ) = Δ_int := Int.toNat_of_nonneg hΔ_pos_int.le
  have hΔ_pos : 0 < Δ := by omega
  have hΔ_real : SimpleGraph.srgDiscriminant k ℓ μ = (Δ : ℝ) := by
    have hcast : ((Δ : ℤ) : ℝ) = (Δ_int : ℝ) := by rw [hΔ_eq]
    rw [SimpleGraph.srgDiscriminant_def]; push_cast [Δ_int] at hcast; linarith only [hcast]
  let f : ℕ := G.adjSpectrum.count (SimpleGraph.srgEigPos k ℓ μ)
  have hmult := hG.count_adjSpectrum_srgEigPos_eq hμ hkn
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hΔ_pos)
  rw [hΔ_real] at hmult
  let c : ℤ := (2 : ℤ) * k + (n - 1 : ℤ) * ((ℓ : ℤ) - μ)
  let m : ℤ := (n : ℤ) - 1 - 2 * f
  have hm_eq : (m : ℝ) * Real.sqrt Δ = (c : ℝ) := by
    have hf_cast : (G.adjSpectrum.count (SimpleGraph.srgEigPos k ℓ μ) : ℝ) = (f : ℝ) := rfl
    rw [hf_cast] at hmult
    have h1 : 2 * (f : ℝ) = ((n : ℝ) - 1) - (c : ℝ) / Real.sqrt Δ := by
      push_cast [c]; linarith only [hmult]
    have h2 : (c : ℝ) / Real.sqrt Δ = (m : ℝ) := by push_cast [m]; linarith only [h1]
    exact ((div_eq_iff hsqrt_pos.ne').mp h2).symm
  have hm_ne : m ≠ 0 := fun h0 ↦ hne (Int.cast_injective (α := ℝ) (by
    change (c : ℝ) = ((0 : ℤ) : ℝ); rw [← hm_eq, h0, Int.cast_zero, zero_mul]))
  let q_rat : ℚ := (c : ℚ) / (m : ℚ)
  have hq_real : (q_rat : ℝ) = Real.sqrt Δ := by
    have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
    push_cast [q_rat]; rw [div_eq_iff hm_r, mul_comm]; exact hm_eq.symm
  have hq_sq : q_rat ^ 2 = (Δ : ℚ) := by
    apply Rat.cast_injective (α := ℝ); push_cast [hq_real]; exact Real.sq_sqrt (Nat.cast_nonneg Δ)
  obtain ⟨D, hD⟩ := Rat.isSquare_natCast_iff.mp ⟨q_rat, by simpa [sq] using hq_sq.symm⟩
  have hD_pos : 1 ≤ D := by
    by_contra h0; have hD0 : D = 0 := by omega
    rw [hD0, mul_zero] at hD; omega
  have hDsq : ((ℓ : ℤ) - μ) ^ 2 + 4 * ((k : ℤ) - μ) = (D : ℤ) ^ 2 := by
    dsimp only [Δ_int] at hΔ_eq; rw [← hΔ_eq]; exact_mod_cast (show Δ = D ^ 2 by rw [sq, hD])
  refine ⟨D, hD_pos, hDsq, ?_⟩
  have hprod_even : (2 : ℤ) ∣ ((ℓ : ℤ) - μ - D) * ((ℓ : ℤ) - μ + D) := by
    rw [show ((ℓ : ℤ) - μ - D) * ((ℓ : ℤ) - μ + D) = -4 * ((k : ℤ) - μ) by linarith only [hDsq]]
    exact ⟨-2 * ((k : ℤ) - μ), by ring⟩
  rcases Int.even_mul.mp (even_iff_two_dvd.mpr hprod_even) with hsub | hadd
  · exact even_iff_two_dvd.mp hsub
  · rw [show (ℓ : ℤ) - μ - D = ((ℓ : ℤ) - μ + D) - 2 * D by ring]
    exact dvd_sub (even_iff_two_dvd.mp hadd) ⟨D, rfl⟩

/-- **Full classification of strongly regular $q$-ary graphs**: every strongly regular $q$-ary
graph $\mathcal{E}$ on a finite-dimensional space $W$ ($v = \dim_K W \ge 1$) over a finite field
$\mathbb{F}_q$ is either the disjoint union `spreadCompleteUnion S` of complete subspace graphs
on the members of a $(k + 1)$-spread $S$, or a symplectic subspace graph `symplecticGraph B`
with even $v \ge 4$, $k = v - 2$, $\mu = [v - 2]_q$, $\ell = [v - 2]_q - 2$, and $B$
alternating and nondegenerate. -/
theorem IsSRG.classification {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hv : 1 ≤ Module.finrank K W) {E : Set (Submodule K W)}
    {k ℓ μ : ℕ} (hE : IsSRG E k ℓ μ) :
    (∃ S : Set (Submodule K W),
        Projectivization.IsSpread (k + 1) S ∧ E = spreadCompleteUnion S) ∨
      (Even (Module.finrank K W) ∧ 4 ≤ Module.finrank K W ∧ k = Module.finrank K W - 2 ∧
        μ = qBinom (Fintype.card K) (Module.finrank K W - 2) 1 ∧
        ℓ = qBinom (Fintype.card K) (Module.finrank K W - 2) 1 - 2 ∧
        ∃ B : LinearMap.BilinForm K W, B.IsAlt ∧ B.Nondegenerate ∧ E = symplecticGraph B) := by
  classical
  have : Finite W := Module.finite_of_finite K
  set v := Module.finrank K W; set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hreg := hE.isRegular; have hkv : k + 1 ≤ v := hreg.le_finrank hv
  by_cases hk0 : k = 0
  · subst hk0; left
    let S : Set (Submodule K W) := Set.range (fun X : Vertex K W ↦ X.val)
    have hS : Projectivization.IsSpread 1 S :=
      ⟨⟨by rintro _ ⟨X, rfl⟩; exact X.property, by
        rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ hne
        exact disjoint_iff.mpr (vertex_inf_eq_bot fun h ↦ hne (congrArg Subtype.val h))⟩,
      fun w hw ↦ ⟨(lineVertex K hw).val, ⟨lineVertex K hw, rfl⟩,
        by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self w⟩⟩
    refine ⟨S, hS, ?_⟩
    rw [spreadCompleteUnion_of_isSpread_one hS]
    ext e; rw [mem_emptyGraph_iff, iff_false]; intro he
    have hdim := hreg.isSubspaceGraph.finrank_eq he
    obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
    have hmono := Submodule.finrank_mono ((hreg.mem_iff_le_nhdSubspace hdim hXe).mp he)
    rw [hdim, hreg.finrank_nhdSubspace X] at hmono; omega
  · by_cases hkv_top : k = v - 1
    · left
      let S : Set (Submodule K W) := {(⊤ : Submodule K W)}
      have hS : Projectivization.IsSpread (k + 1) S :=
        ⟨⟨fun U hU ↦ by rw [Set.mem_singleton_iff.mp hU, finrank_top]; omega,
          Set.pairwise_singleton _ _⟩, fun _ _ ↦ ⟨⊤, Set.mem_singleton ⊤, Submodule.mem_top⟩⟩
      refine ⟨S, hS, ?_⟩
      ext e; rw [mem_spreadCompleteUnion_iff]
      refine ⟨fun he ↦ ⟨⊤, Set.mem_singleton ⊤, le_top, hreg.isSubspaceGraph.finrank_eq he⟩,
        fun ⟨_, _, _, hdim⟩ ↦ ?_⟩
      obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
      have hPtop : hreg.nhdSubspace X = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hreg.finrank_nhdSubspace]; omega)
      exact (hreg.mem_iff_le_nhdSubspace hdim hXe).mpr (hPtop ▸ le_top)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      obtain ⟨X₀, Y₁, Y₂, hadj₁, hne₂, hnadj₂⟩ :=
        exists_adj_and_not_adj_of_between hreg hk1 (by omega)
      by_cases hμ0 : μ = 0
      · left
        have hnhd_eq : ∀ {X Y : Vertex K W}, Y.val ≤ hreg.nhdSubspace X →
            hreg.nhdSubspace X = hreg.nhdSubspace Y := by
          intro X Y hYX; by_cases hXY : X = Y
          · rw [hXY]
          · have hsub : hreg.nhdSubspace Y ≤ hreg.nhdSubspace X := by
              by_contra hnot
              obtain ⟨z, hzY, hzX⟩ := not_le_iff_exists_mem_notMem.mp hnot
              have hz0 : z ≠ 0 := fun h ↦ hzX (h ▸ Submodule.zero_mem _)
              let Z : Vertex K W := lineVertex K hz0
              have hzZ : z ∈ Z.val := by
                dsimp only [Z]; rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self z
              have hXZ : X ≠ Z := fun h ↦ hzX (by rw [h]; exact hreg.le_nhdSubspace_self Z hzZ)
              have hYZ : Y ≠ Z := fun h ↦ hzX (hYX (by rw [h]; exact hzZ))
              have hnadj : ¬ Adj E X Z := fun h ↦
                hzX ((hreg.adj_iff_ne_and_le_nhdSubspace.mp h).2 hzZ)
              have hZ_sub : Z.val ≤ hreg.nhdSubspace Y := by
                rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hzY
              have hmem : Y ∈ (simpleGraph E).commonNeighbors X Z :=
                ⟨simpleGraph_adj.mpr (hreg.adj_iff_ne_and_le_nhdSubspace.mpr ⟨hXY, hYX⟩),
                 simpleGraph_adj.mpr (hreg.adj_iff_ne_and_le_nhdSubspace.mpr
                   ⟨Ne.symm hYZ, hreg.le_nhdSubspace_comm.mp hZ_sub⟩)⟩
              have hpos : 0 < ((simpleGraph E).commonNeighbors X Z).ncard :=
                (Set.ncard_pos (Set.toFinite _)).mpr ⟨Y, hmem⟩
              rw [hE.ncard_commonNeighbors_of_not_adj hXZ hnadj, hμ0] at hpos; omega
            exact (Submodule.eq_of_le_of_finrank_eq hsub
              ((hreg.finrank_nhdSubspace Y).trans (hreg.finrank_nhdSubspace X).symm)).symm
        let S : Set (Submodule K W) := Set.range hreg.nhdSubspace
        have hS : Projectivization.IsSpread (k + 1) S :=
          ⟨⟨by rintro _ ⟨X, rfl⟩; exact hreg.finrank_nhdSubspace X, by
            rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩ hne
            rw [Submodule.disjoint_def]; intro z hzX hzY; by_contra hz0
            have hZX : (lineVertex K hz0).val ≤ hreg.nhdSubspace X := by
              rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hzX
            have hZY : (lineVertex K hz0).val ≤ hreg.nhdSubspace Y := by
              rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hzY
            exact hne ((hnhd_eq hZX).trans (hnhd_eq hZY).symm)⟩,
          fun w hw0 ↦ ⟨hreg.nhdSubspace (lineVertex K hw0), ⟨lineVertex K hw0, rfl⟩,
            hreg.le_nhdSubspace_self _
              (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self w)⟩⟩
        refine ⟨S, hS, ?_⟩
        ext e; rw [mem_spreadCompleteUnion_iff]
        refine ⟨fun he ↦ ?_, fun ⟨_, ⟨X, rfl⟩, heP, hdim⟩ ↦ ?_⟩
        · have hdim := hreg.isSubspaceGraph.finrank_eq he
          obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
          exact ⟨hreg.nhdSubspace X, ⟨X, rfl⟩, (hreg.mem_iff_le_nhdSubspace hdim hXe).mp he, hdim⟩
        · obtain ⟨Y, hYe⟩ := exists_vertex_le_of_finrank_eq_two hdim
          exact (hreg.mem_iff_le_nhdSubspace hdim hYe).mpr ((hnhd_eq (hYe.trans heP)) ▸ heP)
      · right
        let a := Module.finrank K ↥(hreg.nhdSubspace X₀ ⊓ hreg.nhdSubspace Y₁)
        let b := Module.finrank K ↥(hreg.nhdSubspace X₀ ⊓ hreg.nhdSubspace Y₂)
        have ha2 : 2 ≤ a := hreg.two_le_finrank_nhdSubspace_inf_of_adj hadj₁
        have hak : a ≤ k + 1 := by
          have := Submodule.finrank_mono (inf_le_left :
            hreg.nhdSubspace X₀ ⊓ hreg.nhdSubspace Y₁ ≤ hreg.nhdSubspace X₀)
          rwa [hreg.finrank_nhdSubspace X₀] at this
        have hℓ_eq : ℓ + 2 = qBinom q a 1 := by
          rw [← hE.ncard_commonNeighbors_of_adj hadj₁,
            hreg.ncard_commonNeighbors_add_two_of_adj hadj₁]
        have hμ_eq : μ = qBinom q b 1 := by
          rw [← hE.ncard_commonNeighbors_of_not_adj hne₂ hnadj₂,
            hreg.ncard_commonNeighbors_of_not_adj hne₂ hnadj₂]
        have hb1 : 1 ≤ b := by
          by_contra hb0; have hb_eq : b = 0 := by omega
          rw [hb_eq, qBinom_zero_left_succ] at hμ_eq; omega
        have : Fintype (Vertex K W) := Fintype.ofFinite _
        have hG : (simpleGraph E).IsSRGWith (qBinom q v 1) (qBinom q (k + 1) 1 - 1) ℓ μ :=
          hE.isSRGWith_simpleGraph
        have hpar := SimpleGraph.IsSRGWith.param_eq (simpleGraph E) hG (Nat.qBinom_pos q (by omega))
        have hk_cl : qBinom q (k + 1) 1 - 1 = q * qBinom q k 1 := qBinom_succ_one_sub_one q k
        have hℓ1 : ℓ + 1 = q * qBinom q (a - 1) 1 := by
          have ha3 : 3 ≤ qBinom q a 1 := qBinom_one_ge_three hq ha2
          have : a = (a - 1) + 1 := by omega
          rw [← qBinom_succ_one_sub_one, ← this]; omega
        have hrhs : (qBinom q v 1 - (qBinom q (k + 1) 1 - 1) - 1) * μ =
            q ^ (k + 1) * (qBinom q b 1 * qBinom q (v - k - 1) 1) := by
          have h1 : 1 ≤ qBinom q (k + 1) 1 := Nat.qBinom_pos q (by omega)
          have hsub : qBinom q v 1 - (qBinom q (k + 1) 1 - 1) - 1 =
              qBinom q v 1 - qBinom q (k + 1) 1 := by omega
          rw [hsub, qBinom_sub_qBinom_one hq hkv, hμ_eq, show v - (k + 1) = v - k - 1 by omega]
          ring
        have h_ak : a ≤ k := by
          by_contra hak_not; have ha_eq : a = k + 1 := by omega
          rw [ha_eq, Nat.add_sub_cancel] at hℓ1
          have hlhs0 : (qBinom q (k + 1) 1 - 1) * ((qBinom q (k + 1) 1 - 1) - ℓ - 1) = 0 := by
            rw [show (qBinom q (k + 1) 1 - 1) - ℓ - 1 = (qBinom q (k + 1) 1 - 1) - (ℓ + 1) by omega,
              hk_cl, hℓ1, Nat.sub_self, mul_zero]
          have hrhs_pos : 0 < q ^ (k + 1) * (qBinom q b 1 * qBinom q (v - k - 1) 1) :=
            Nat.mul_pos (pow_pos (by omega) _) (Nat.mul_pos (Nat.qBinom_pos q (by omega))
              (Nat.qBinom_pos q (by omega)))
          rw [hlhs0, hrhs] at hpar; omega
        have hlhs : (qBinom q (k + 1) 1 - 1) * ((qBinom q (k + 1) 1 - 1) - ℓ - 1) =
            q ^ (a + 1) * (qBinom q k 1 * qBinom q (k - a + 1) 1) := by
          rw [show (qBinom q (k + 1) 1 - 1) - ℓ - 1 = (qBinom q (k + 1) 1 - 1) - (ℓ + 1) by omega,
            hk_cl, hℓ1, ← Nat.mul_sub_left_distrib, qBinom_sub_qBinom_one hq (by omega : a - 1 ≤ k),
            show k - (a - 1) = k - a + 1 by omega, ← show 1 + (1 + (a - 1)) = a + 1 by omega,
            pow_add, pow_add, pow_one]; ring
        rw [hlhs, hrhs] at hpar
        have ha_eq_k : a = k := by
          have h1 := eq_of_pow_mul_eq_pow_mul_coprime hq
            ((coprime_qBinom_one q hk1).mul_right (coprime_qBinom_one q (by omega)))
            ((coprime_qBinom_one q hb1).mul_right (coprime_qBinom_one q (by omega))) hpar
          omega
        have hk2 : 2 ≤ k := ha_eq_k ▸ ha2
        have hcancel : qBinom q k 1 = qBinom q b 1 * qBinom q (v - k - 1) 1 := by
          rw [ha_eq_k, Nat.sub_self, zero_add, qBinom_succ_succ, qBinom_zero_left_succ, mul_zero,
            zero_add, qBinom_zero_right, mul_one] at hpar
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) hpar
        have hnot_both : ¬ (2 ≤ b ∧ 2 ≤ v - k - 1) := by
          rintro ⟨hb2, hd2⟩; set d := v - k - 1
          have hmul : (qBinom q k 1 * (q - 1)) * (q - 1) =
              (qBinom q b 1 * (q - 1)) * (qBinom q d 1 * (q - 1)) := by rw [hcancel]; ring
          rw [qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one,
            qBinom_one_right_mul_sub_one] at hmul
          have hmul_z : (((q ^ k - 1) * (q - 1) : ℕ) : ℤ) =
              (((q ^ b - 1) * (q ^ d - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow k q (by omega)),
            Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (Nat.one_le_pow b q (by omega)),
            Nat.cast_sub (Nat.one_le_pow d q (by omega)), Nat.cast_one] at hmul_z
          push_cast at hmul_z
          have hmul_exp : (q : ℤ) ^ k * (q : ℤ) - (q : ℤ) ^ k -
              ((q : ℤ) ^ b * (q : ℤ) ^ d - (q : ℤ) ^ b - (q : ℤ) ^ d) = (q : ℤ) := by
            linear_combination hmul_z
          have h1 : (q : ℤ) ^ 2 * (q : ℤ) ^ (b + d - 2) = (q : ℤ) ^ b * (q : ℤ) ^ d := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : 2 ≤ b + d)]
          have h2 : (q : ℤ) ^ 2 * (q : ℤ) ^ (b - 2) = (q : ℤ) ^ b := by
            rw [← pow_add, Nat.add_sub_of_le hb2]
          have h3 : (q : ℤ) ^ 2 * (q : ℤ) ^ (d - 2) = (q : ℤ) ^ d := by
            rw [← pow_add, Nat.add_sub_of_le hd2]
          have h4 : (q : ℤ) ^ 2 * (q : ℤ) ^ (k - 1) = (q : ℤ) ^ k * (q : ℤ) := by
            rw [← pow_add, show 2 + (k - 1) = k + 1 by omega, pow_succ]
          have h5 : (q : ℤ) ^ 2 * (q : ℤ) ^ (k - 2) = (q : ℤ) ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hk2]
          have hq_eq : (q : ℤ) = (q : ℤ) ^ 2 * ((q : ℤ) ^ (k - 1) - (q : ℤ) ^ (k - 2) -
              (q : ℤ) ^ (b + d - 2) + (q : ℤ) ^ (b - 2) + (q : ℤ) ^ (d - 2)) := by
            simp only [mul_add, mul_sub, h1, h2, h3, h4, h5]; linarith only [hmul_exp]
          have hle := Int.le_of_dvd (by exact_mod_cast (by omega : 0 < q)) ⟨_, hq_eq⟩
          have hqz : (2 : ℤ) ≤ q := by exact_mod_cast hq
          nlinarith only [hqz, hle]
        have hnot_b1 : b ≠ 1 := by
          intro hb1_eq
          rw [hb1_eq, qBinom_succ_succ, qBinom_zero_left_succ, mul_zero, zero_add,
            qBinom_zero_right, one_mul] at hcancel
          have hv_eq : v = 2 * k + 1 := by have := qBinom_one_injective (by omega) hcancel; omega
          have hμ_one : μ = 1 := by
            rw [hμ_eq, hb1_eq, qBinom_succ_succ, qBinom_zero_left_succ, mul_zero, zero_add,
              qBinom_zero_right]
          have hℓ_val : ℓ = qBinom q k 1 - 2 := by rw [ha_eq_k] at hℓ_eq; omega
          have hℓ_ge1 : 1 ≤ ℓ := by have := qBinom_one_ge_three hq hk2; omega
          have hkcl_lt : (qBinom q (k + 1) 1 - 1) + 1 < qBinom q v 1 := by
            rw [Nat.sub_add_cancel (Nat.qBinom_pos q (by omega)), hv_eq]
            exact qBinom_one_strictMono (by omega) (by omega)
          have hne_z : (2 : ℤ) * (qBinom q (k + 1) 1 - 1 : ℕ) +
              ((qBinom q v 1 : ℕ) - 1 : ℤ) * ((ℓ : ℤ) - μ) ≠ 0 := by
            have hpos1 : (0 : ℤ) < (qBinom q (k + 1) 1 - 1 : ℕ) := by
              rw [hk_cl]; exact_mod_cast Nat.mul_pos (by omega) (Nat.qBinom_pos q (by omega))
            have hnv : (1 : ℤ) ≤ (qBinom q v 1 : ℕ) := by
              exact_mod_cast Nat.qBinom_pos q (by omega : 1 ≤ v)
            have hℓz1 : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ_ge1
            have hnonneg2 : 0 ≤ ((qBinom q v 1 : ℕ) - 1 : ℤ) * ((ℓ : ℤ) - μ) :=
              mul_nonneg (by linarith only [hnv])
                (by rw [hμ_one, Nat.cast_one]; linarith only [hℓz1])
            linarith only [hpos1, hnonneg2]
          obtain ⟨D, hD1, hDsq, hDpar⟩ := srg_discriminant_isSquare hG (by omega) hkcl_lt hne_z
          rw [hμ_one, Nat.cast_one] at hDsq hDpar
          rw [show ((qBinom q (k + 1) 1 - 1 : ℕ) : ℤ) = (q : ℤ) * ((qBinom q k 1 : ℕ) : ℤ) by
            rw [hk_cl, Nat.cast_mul]] at hDsq
          exact not_srg_b_eq_one_arith hq hk2 hℓ_val hD1 hDsq hDpar
        have hvk_eq : v - k - 1 = 1 := by omega
        have hk_v2 : k = v - 2 := by omega
        have hb_eq_k : b = v - 2 := by
          rw [hvk_eq, qBinom_succ_succ, qBinom_zero_left_succ, mul_zero, zero_add,
            qBinom_zero_right, mul_one] at hcancel
          have := qBinom_one_injective (by omega) hcancel; omega
        have hμ_val : μ = qBinom q (v - 2) 1 := by rw [hμ_eq, hb_eq_k]
        have hℓ_val : ℓ = qBinom q (v - 2) 1 - 2 := by rw [ha_eq_k, hk_v2] at hℓ_eq; omega
        obtain ⟨heven, B, hAlt, hNdeg, hB_orth⟩ := exists_alternating_nondegenerate_of_nullPolarity
          (by omega) hreg.nhdSubspace (fun X ↦ by rw [hreg.finrank_nhdSubspace X]; omega)
          hreg.le_nhdSubspace_self (fun _ _ ↦ hreg.le_nhdSubspace_comm)
        refine ⟨heven, by omega, hk_v2, hμ_val, hℓ_val, B, hAlt, hNdeg, ?_⟩
        ext e; rw [mem_symplecticGraph_iff]
        refine ⟨fun he ↦ ⟨hreg.isSubspaceGraph.finrank_eq he, fun x hx y hy ↦ ?_⟩,
          fun ⟨hdim, hB⟩ ↦ ?_⟩
        · by_cases hx0 : x = 0
          · subst hx0; simp
          · have hXe : (lineVertex K hx0).val ≤ e := by
              rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; exact hx
            have heP := (hreg.mem_iff_le_nhdSubspace (hreg.isSubspaceGraph.finrank_eq he) hXe).mp he
            rw [hB_orth (lineVertex K hx0)] at heP
            exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (heP hy)) x
              (by rw [coe_lineVertex]; exact Submodule.mem_span_singleton_self x)
        · obtain ⟨X, hXe⟩ := exists_vertex_le_of_finrank_eq_two hdim
          obtain ⟨x, _, hspan⟩ := exists_span_singleton_eq X
          have hxe : x ∈ e := hXe (hspan ▸ Submodule.mem_span_singleton_self x)
          refine (hreg.mem_iff_le_nhdSubspace hdim hXe).mpr ?_
          rw [hB_orth X]; intro y hy z hz
          rw [← hspan, Submodule.mem_span_singleton] at hz; obtain ⟨c, rfl⟩ := hz
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB x hxe y hy, mul_zero]

/-- If a strongly regular $q$-ary graph on a finite-dimensional space $W$ ($v \ge 1$) satisfies
$\ell = \mu$, then it is either the empty subspace graph or the complete subspace graph. -/
theorem IsSRG.eq_empty_or_complete_of_eq {K W : Type*} [Field K] [Finite K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (hv : 1 ≤ Module.finrank K W)
    {E : Set (Submodule K W)} {k ℓ : ℕ} (hE : IsSRG E k ℓ ℓ) :
    E = emptyGraph K W ∨ E = completeGraph K W := by
  have : Fintype K := Fintype.ofFinite K; have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rcases hE.classification hv with ⟨S, hS, rfl⟩ | ⟨_, hv4, _, hμ, hℓ, _⟩
  · have hkv : k + 1 ≤ Module.finrank K W := hE.isRegular.le_finrank hv
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl (spreadCompleteUnion_of_isSpread_one hS)
    · by_cases hkv_top : k = Module.finrank K W - 1
      · right; ext e; rw [mem_spreadCompleteUnion_iff, mem_completeGraph_iff]
        refine ⟨fun ⟨_, _, _, hdim⟩ ↦ hdim, fun hdim ↦ ?_⟩
        have hne_bot : e ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
        obtain ⟨w, _, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨U, hUS, _⟩ := hS.2 w hw0
        have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hS.1.1 U hUS]; omega)
        exact ⟨U, hUS, hUtop ▸ le_top, hdim⟩
      · exfalso
        have hsrg := isSRG_spreadCompleteUnion (K := K) (W := W) (by omega : 2 ≤ k + 1) hS
        obtain ⟨X₀, Y₁, Y₂, hadj₁, hXY₂, hnadj₂⟩ :=
          exists_adj_and_not_adj_of_between hsrg.isRegular (Nat.pos_of_ne_zero hk0) (by omega)
        have h1 : ℓ = qBinom (Fintype.card K) (k + 1) 1 - 2 := by
          rw [← hE.ncard_commonNeighbors_of_adj hadj₁, hsrg.ncard_commonNeighbors_of_adj hadj₁]
        have h2 : ℓ = 0 := by
          rw [← hE.ncard_commonNeighbors_of_not_adj hXY₂ hnadj₂,
            hsrg.ncard_commonNeighbors_of_not_adj hXY₂ hnadj₂]
        have h3 := qBinom_one_ge_three hq (by omega : 2 ≤ k + 1); omega
  · exfalso
    have h3 : 3 ≤ qBinom (Fintype.card K) (Module.finrank K W - 2) 1 :=
      qBinom_one_ge_three hq (by omega)
    omega

end Classification

section Witnesses

/-- The standard symplectic alternating bilinear form
$\omega(x, y) = x_0 y_3 - x_3 y_0 + x_1 y_2 - x_2 y_1$ on `Fin 4 → K` over any commutative ring
`K`, obtained as the isometric pullback of `LinearMap.BilinForm.symplecticFinFour` along the
coordinate permutation `Equiv.swap 1 2 * Equiv.swap 2 3`. -/
def stdSymplecticForm (K : Type*) [CommRing K] : LinearMap.BilinForm K (Fin 4 → K) :=
  LinearMap.BilinForm.comp (LinearMap.BilinForm.symplecticFinFour K)
    (LinearEquiv.piCongrLeft K (fun _ ↦ K)
      (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)).toLinearMap
    (LinearEquiv.piCongrLeft K (fun _ ↦ K)
      (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)).toLinearMap

private lemma piCongrLeft_perm_coords {K : Type*} [CommRing K] (z : Fin 4 → K) :
    let σ := LinearEquiv.piCongrLeft K (fun _ ↦ K)
      (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)
    σ z 0 = z 0 ∧ σ z 1 = z 3 ∧ σ z 2 = z 1 ∧ σ z 3 = z 2 := by
  dsimp only
  simp only [LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft'_symm_apply,
    Equiv.piCongrLeft'_symm_apply, Equiv.symm_symm]
  have h0 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3).symm 0 = 0 := by decide
  have h1 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3).symm 1 = 3 := by decide
  have h2 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3).symm 2 = 1 := by decide
  have h3 : (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3).symm 3 = 2 := by decide
  rw [h0, h1, h2, h3]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Definitional unfolding of `PaperLib.SubspaceGraph.stdSymplecticForm`. -/
theorem stdSymplecticForm_def (K : Type*) [CommRing K] :
    stdSymplecticForm K =
      LinearMap.mk₂ K (fun x y ↦ x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y z ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring) := by
  apply LinearMap.BilinForm.ext
  intro x y
  rw [stdSymplecticForm, LinearMap.BilinForm.comp_apply,
    LinearMap.BilinForm.symplecticFinFour_apply]
  simp only [LinearMap.mk₂_apply, LinearEquiv.coe_toLinearMap]
  rw [(piCongrLeft_perm_coords x).1, (piCongrLeft_perm_coords x).2.1,
    (piCongrLeft_perm_coords x).2.2.1, (piCongrLeft_perm_coords x).2.2.2,
    (piCongrLeft_perm_coords y).1, (piCongrLeft_perm_coords y).2.1,
    (piCongrLeft_perm_coords y).2.2.1, (piCongrLeft_perm_coords y).2.2.2]
  ring

@[simp, grind =]
theorem stdSymplecticForm_apply {K : Type*} [CommRing K] (x y : Fin 4 → K) :
    stdSymplecticForm K x y = x 0 * y 3 - x 3 * y 0 + x 1 * y 2 - x 2 * y 1 := by
  rw [stdSymplecticForm_def]; rfl

/-- `stdSymplecticForm K` is alternating. -/
theorem isAlt_stdSymplecticForm (K : Type*) [CommRing K] : (stdSymplecticForm K).IsAlt :=
  fun x ↦ LinearMap.BilinForm.isAlt_symplecticFinFour K
    (LinearEquiv.piCongrLeft K (fun _ ↦ K)
      (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3) x)

/-- `stdSymplecticForm K` is nondegenerate on `Fin 4 → K` over any field `K`. -/
theorem nondegenerate_stdSymplecticForm (K : Type*) [Field K] :
    (stdSymplecticForm K).Nondegenerate := by
  let σ := LinearEquiv.piCongrLeft K (fun _ ↦ K)
    (Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3)
  refine ⟨fun x hx ↦ σ.injective ?_, fun y hy ↦ σ.injective ?_⟩
  · rw [map_zero]
    exact (LinearMap.BilinForm.nondegenerate_symplecticFinFour K).1 (σ x) fun y ↦ by
      obtain ⟨y', rfl⟩ := σ.surjective y
      exact hx y'
  · rw [map_zero]
    exact (LinearMap.BilinForm.nondegenerate_symplecticFinFour K).2 (σ y) fun x ↦ by
      obtain ⟨x', rfl⟩ := σ.surjective x
      exact hy x'

/-- Positive symplectic witness: `symplecticGraph (stdSymplecticForm (ZMod 2))` on
`Fin 4 → ZMod 2` is strongly regular with parameters $(4, 2, 1, 3; 2)$. -/
theorem isSRG_symplecticGraph_zmod_two_fin_four :
    IsSRG (symplecticGraph (stdSymplecticForm (ZMod 2))) 2 1 3 := by
  have hv : 4 ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by rw [Module.finrank_fin_fun]
  simpa [Module.finrank_fin_fun, ZMod.card, qBinom_two_one_nat] using
    isSRG_symplecticGraph (isAlt_stdSymplecticForm (ZMod 2))
      (nondegenerate_stdSymplecticForm (ZMod 2)) hv

/-- Non-spread separation witness: the symplectic SRG on `Fin 4 → ZMod 2` is not equal to
`spreadCompleteUnion S` for any $n$-spread $S$. -/
theorem symplecticGraph_zmod_two_fin_four_ne_spreadCompleteUnion :
    ∀ (n : ℕ) (S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))),
      Projectivization.IsSpread n S →
        symplecticGraph (stdSymplecticForm (ZMod 2)) ≠ spreadCompleteUnion S := by
  intro n S hS heq
  have hreg₁ : IsRegular (symplecticGraph (stdSymplecticForm (ZMod 2))) 2 :=
    isSRG_symplecticGraph_zmod_two_fin_four.isRegular
  have hw : (![(1 : ZMod 2), 0, 0, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hne : Nonempty (Vertex (ZMod 2) (Fin 4 → ZMod 2)) := ⟨lineVertex (ZMod 2) hw⟩
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn0_eq : n = 0 := by omega
    obtain ⟨U, hUS, hmem⟩ := hS.2 _ hw
    have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hS.1.1 U hUS, hn0_eq])
    rw [hbot, Submodule.mem_bot] at hmem; exact hw hmem
  · have hreg₂ : IsRegular (spreadCompleteUnion S) 0 := by
      rw [spreadCompleteUnion_of_isSpread_one hS]; exact isRegular_emptyGraph
    rw [← heq] at hreg₂; exact absurd (hreg₁.param_eq hreg₂ hne) (by decide)
  · have hreg₂ : IsRegular (spreadCompleteUnion S) (n - 1) :=
      isRegular_spreadCompleteUnion (by omega) hS
    rw [← heq] at hreg₂
    have hn_eq : n = 3 := by have := hreg₁.param_eq hreg₂ hne; omega
    have hdvd : 3 ∣ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := hn_eq ▸ hS.dvd_finrank (by omega)
    rw [Module.finrank_fin_fun] at hdvd; exact absurd hdvd (by decide)

/-- Positive complete witness on $\mathbb{F}_2^3$: `completeGraph` is strongly regular with
$k = 2$, $\ell = 5$, and $\mu = 0$. -/
theorem isSRG_completeGraph_zmod_two_fin_three :
    IsSRG (completeGraph (ZMod 2) (Fin 3 → ZMod 2)) 2 5 0 := by
  have hv : 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  simpa [Module.finrank_fin_fun, ZMod.card, qBinom_two_three_one] using
    isSRG_completeGraph (K := ZMod 2) (W := Fin 3 → ZMod 2) hv 0

/-- Positive empty witness on $\mathbb{F}_2^3$: `emptyGraph` is strongly regular with
$(3, 0, 0, 0; 2)$. -/
theorem isSRG_emptyGraph_zmod_two_fin_three :
    IsSRG (emptyGraph (ZMod 2) (Fin 3 → ZMod 2)) 0 0 0 := isSRG_emptyGraph 0

/-- Negative witness on $\mathbb{F}_2^3$: there exists a subspace graph on `Fin 3 → ZMod 2` that
is not strongly regular for any parameters $(k, \ell, \mu)$. -/
theorem exists_isSubspaceGraph_not_isSRG_zmod_two_fin_three :
    ∃ E : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2)),
      IsSubspaceGraph E ∧ ∀ k ℓ μ : ℕ, ¬ IsSRG E k ℓ μ := by
  obtain ⟨e₀, he₀, hnotreg⟩ := exists_isSubspaceGraph_not_isRegular_zmod_two_fin_three
  exact ⟨{e₀}, he₀, fun k _ _ hE ↦ hnotreg k hE.isRegular⟩

end Witnesses

end PaperLib.SubspaceGraph
