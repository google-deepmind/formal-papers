/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Grassmann Graphs, Subspace Intervals, Lines, and Maximal Cliques

This module constructs the Grassmann graph $\Gamma_k(V)$ (`Grassmannian.grassmannGraph`) on the
subspace Grassmannian $\mathrm{Gr}_K(k, V)$ over an arbitrary division ring $K$, develops the
geometry and Gaussian $q$-binomial enumeration of subspace intervals, stars, tops, and Grassmann
lines, and proves Chow's classification of the maximal cliques of $\Gamma_k(V)$ in the
non-degenerate range $1 < k < \dim_K V - 1$ together with concrete geometric witnesses on
$\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `Grassmannian.grassmannGraph`, `Grassmannian.grassmannGraphMapIso`: the Grassmann graph on
  $\mathrm{Gr}_K(k, V)$ and graph isomorphisms induced by $K$-linear equivalences.
- `Grassmannian.interval`, `Grassmannian.starSet`, `Grassmannian.topSet`, `Grassmannian.IsLine`:
  subspace intervals, stars, tops, and Grassmann lines.

## Main results

- `Grassmannian.grassmannGraph_adj`, `Grassmannian.grassmannGraph_adj_iff_ne_and_finrank_inf_eq`,
  `Grassmannian.grassmannGraph_adj_iff_finrank_sup_eq`, `Grassmannian.grassmannGraph_zero_eq_top`,
  `Grassmannian.grassmannGraph_one_eq_top`, `Grassmannian.grassmannGraph_finrank_sub_one_eq_top`,
  `Grassmannian.preconnected_grassmannGraph`, `Grassmannian.connected_grassmannGraph`: adjacency
  criteria, completeness in degenerate ranks, and connectedness of $\Gamma_k(V)$.
- `Grassmannian.exists_ne_mem_of_isLine`, `Grassmannian.interval_eq_interval_iff_of_line`,
  `Grassmannian.nonempty_starSet_inter_topSet_iff_le`,
  `Grassmannian.nonempty_starSet_inter_topSet_iff_isLine`: line incidence geometry.
- `Grassmannian.natCard_grassmannian`, `Grassmannian.natCard_interval`,
  `Grassmannian.natCard_starSet`, `Grassmannian.natCard_topSet`, `Grassmannian.natCard_of_isLine`,
  `Grassmannian.natCard_of_isLine_eq_card_add_one`: Gaussian $q$-binomial cardinalities over finite
  division rings.
- `Grassmannian.isClique_starSet`, `Grassmannian.isClique_topSet`,
  `Grassmannian.subsingleton_starSet_inter_starSet`, `Grassmannian.starSet_eq_starSet_iff`,
  `Grassmannian.subsingleton_topSet_inter_topSet`, `Grassmannian.topSet_eq_topSet_iff`,
  `Grassmannian.subset_starSet_or_topSet`, `Grassmannian.maximal_isClique_starSet`,
  `Grassmannian.maximal_isClique_topSet`, `Grassmannian.maximal_isClique_grassmannGraph_iff`,
  `Grassmannian.grassmannGraph_zmod_two_fin_four_ne_top`,
  `Grassmannian.exists_maximal_starSet_ne_topSet_zmod_two_fin_four`: cliques, Chow's maximal clique
  classification for $1 < k < \dim_K V - 1$, and $\mathbb{F}_2^4$ witnesses.

## References

- W.-L. Chow, *On the geometry of algebraic homogeneous spaces*, Ann. of Math. (2) **50** (1949),
  32–67, `doi:10.2307/1969351`.
- A. E. Brouwer, A. M. Cohen, and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  `doi:10.1007/978-3-642-74341-2`.
- M. Pankov, *Grassmannians of Classical Buildings*, World Scientific, 2010, Chapter 3,
  `doi:10.1142/7844`.
* Edyta Bartnicka, *Tops of graphs of projective codes*, arXiv:2509.17958 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Grassmannian

section SubspaceHelpers

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

private lemma inf_lt_left_of_ne {k : ℕ} {W₁ W₂ : Grassmannian K k V} (hne : W₁ ≠ W₂) :
    W₁.submodule ⊓ W₂.submodule < W₁.submodule := by
  refine lt_of_le_of_ne inf_le_left fun heq ↦ hne (Grassmannian.ext ?_)
  exact Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq)
    (W₁.finrank_submodule.trans W₂.finrank_submodule.symm)

private lemma left_lt_sup_of_ne {k : ℕ} {W₁ W₂ : Grassmannian K k V} (hne : W₁ ≠ W₂) :
    W₁.submodule < W₁.submodule ⊔ W₂.submodule := by
  refine lt_of_le_of_ne le_sup_left fun heq ↦ hne (Grassmannian.ext ?_)
  exact (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans_eq heq.symm)
    (W₂.finrank_submodule.trans W₁.finrank_submodule.symm)).symm

private lemma finrank_sup_span_singleton_of_notMem {H : Submodule K V} [FiniteDimensional K H]
    {v : V} (hv : v ∉ H) :
    Module.finrank K ↥(H ⊔ K ∙ v) = Module.finrank K H + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ H.zero_mem)
  have hfd : FiniteDimensional K ↥(K ∙ v) := Module.Finite.span_of_finite K (Set.finite_singleton v)
  have hinf : H ⊓ (K ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (hv (by simpa [smul_smul, inv_mul_cancel₀ hc] using H.smul_mem c⁻¹ hx.1)).elim
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq H (K ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
  exact hadd

private lemma exists_intermediate_finrank_eq_add {S U : Submodule K V} [FiniteDimensional K U]
    (hSU : S ≤ U) {d : ℕ} (hd : Module.finrank K S + d ≤ Module.finrank K U) :
    ∃ M : Submodule K V,
      S ≤ M ∧ M ≤ U ∧ FiniteDimensional K M ∧ Module.finrank K M = Module.finrank K S + d := by
  induction d with
  | zero =>
    exact ⟨S, le_rfl, hSU, Submodule.finiteDimensional_of_le hSU, (Nat.add_zero _).symm⟩
  | succ d ih =>
    obtain ⟨M, hSM, hMU, hfdM, hdimM⟩ := ih (Nat.le_of_succ_le hd)
    have hnotle : ¬ U ≤ M := fun hUM ↦ by
      rw [le_antisymm hMU hUM] at hdimM
      omega
    obtain ⟨v, hvU, hvM⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hM'U : M ⊔ K ∙ v ≤ U :=
      sup_le hMU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
    refine ⟨M ⊔ K ∙ v, hSM.trans le_sup_left, hM'U, Submodule.finiteDimensional_of_le hM'U, ?_⟩
    rw [finrank_sup_span_singleton_of_notMem hvM, hdimM, add_assoc]

private lemma exists_intermediate_grassmannian {S U : Submodule K V} [FiniteDimensional K U]
    (hSU : S ≤ U) {r : ℕ} (hSr : Module.finrank K S ≤ r) (hrU : r ≤ Module.finrank K U) :
    ∃ W : Grassmannian K r V, S ≤ W.submodule ∧ W.submodule ≤ U := by
  obtain ⟨M, hSM, hMU, hfdM, hdimM⟩ := exists_intermediate_finrank_eq_add hSU
    (d := r - Module.finrank K S) (by omega)
  exact ⟨⟨M, hfdM, by omega⟩, hSM, hMU⟩

end SubspaceHelpers

/-! ### Grassmann graph, completeness, and connectedness -/

section GrassmannGraph

/-- The Grassmann graph $\Gamma_k(V)$ on the subspace Grassmannian $\mathrm{Gr}_K(k, V)$ over a
division ring $K$, in which two $k$-dimensional subspaces $W_1, W_2$ are adjacent if and only if
$\dim_K(W_1 \sqcap W_2) + 1 = k$. -/
def grassmannGraph (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] : SimpleGraph (Grassmannian K k V) where
  Adj W₁ W₂ := Module.finrank K ↥(W₁.submodule ⊓ W₂.submodule) + 1 = k
  symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
  loopless := ⟨fun W h ↦ by rw [inf_idem, W.finrank_submodule] at h; omega⟩

/-- Definitional unfolding of `Grassmannian.grassmannGraph`. -/
theorem grassmannGraph_def (K : Type*) [DivisionRing K] (k : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] :
    grassmannGraph K k V =
      { Adj := fun W₁ W₂ ↦ Module.finrank K ↥(W₁.submodule ⊓ W₂.submodule) + 1 = k
        symm := ⟨fun _ _ h ↦ by rwa [inf_comm]⟩
        loopless := ⟨fun W h ↦ by rw [inf_idem, W.finrank_submodule] at h; omega⟩ } := by rfl

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Adjacency in `Grassmannian.grassmannGraph` holds if and only if
$\dim_K(W_1 \sqcap W_2) + 1 = k$. -/
@[simp, grind =]
theorem grassmannGraph_adj {k : ℕ} {W₁ W₂ : Grassmannian K k V} :
    (grassmannGraph K k V).Adj W₁ W₂ ↔
      Module.finrank K ↥(W₁.submodule ⊓ W₂.submodule) + 1 = k := by rfl

/-- For $1 \le k$, two $k$-planes $W_1, W_2 \in \mathrm{Gr}_K(k, V)$ are adjacent in
`Grassmannian.grassmannGraph` if and only if $W_1 \ne W_2$ and
$\dim_K(W_1 \sqcap W_2) = k - 1$. -/
theorem grassmannGraph_adj_iff_ne_and_finrank_inf_eq {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ : Grassmannian K k V} :
    (grassmannGraph K k V).Adj W₁ W₂ ↔
      W₁ ≠ W₂ ∧ Module.finrank K ↥(W₁.submodule ⊓ W₂.submodule) = k - 1 := by
  refine ⟨fun h ↦ ⟨(grassmannGraph K k V).ne_of_adj h, ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · rw [grassmannGraph_adj] at h
    omega
  · rw [grassmannGraph_adj, h, Nat.sub_add_cancel hk]

/-- Two $k$-planes $W_1, W_2 \in \mathrm{Gr}_K(k, V)$ are adjacent in
`Grassmannian.grassmannGraph` if and only if $\dim_K(W_1 \sqcup W_2) = k + 1$. -/
theorem grassmannGraph_adj_iff_finrank_sup_eq {k : ℕ} {W₁ W₂ : Grassmannian K k V} :
    (grassmannGraph K k V).Adj W₁ W₂ ↔
      Module.finrank K ↥(W₁.submodule ⊔ W₂.submodule) = k + 1 := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁.submodule W₂.submodule
  rw [W₁.finrank_submodule, W₂.finrank_submodule] at hmod
  rw [grassmannGraph_adj]
  omega

/-- Graph isomorphism $\Gamma_k(V) \simeq_g \Gamma_k(W)$ induced by a $K$-linear equivalence
$e : V \simeq_K W$. -/
def grassmannGraphMapIso {k : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) : grassmannGraph K k V ≃g grassmannGraph K k W where
  toEquiv := mapEquiv e
  map_rel_iff' {U₁ U₂} := by
    rw [grassmannGraph_adj, grassmannGraph_adj, mapEquiv_submodule, mapEquiv_submodule,
      ← Submodule.map_inf e.toLinearMap e.injective,
      ← ((U₁.submodule ⊓ U₂.submodule).equivMapOfInjective e.toLinearMap e.injective).finrank_eq]

/-- Forward evaluation of `Grassmannian.grassmannGraphMapIso`. -/
@[simp, grind =]
theorem grassmannGraphMapIso_apply {k : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Grassmannian K k V) :
    grassmannGraphMapIso e U = mapEquiv e U := by rfl

/-- Inverse evaluation of `Grassmannian.grassmannGraphMapIso`. -/
@[simp, grind =]
theorem grassmannGraphMapIso_symm_apply {k : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (U : Grassmannian K k W) :
    (grassmannGraphMapIso e).symm U = (mapEquiv e).symm U := by rfl

/-- `Grassmannian.grassmannGraphMapIso` carries the identity linear equivalence to the identity
graph isomorphism. -/
@[simp]
theorem grassmannGraphMapIso_refl {k : ℕ} :
    grassmannGraphMapIso (k := k) (LinearEquiv.refl K V) = SimpleGraph.Iso.refl := by
  ext U x; simp

/-- Functoriality of `Grassmannian.grassmannGraphMapIso` under composition of linear
equivalences. -/
theorem grassmannGraphMapIso_trans {k : ℕ} {W Z : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] Z) :
    grassmannGraphMapIso (k := k) (e₁.trans e₂) =
      (grassmannGraphMapIso e₁).trans (grassmannGraphMapIso e₂) := by
  ext U x; simp

/-- At rank $k = 0$, the Grassmann graph $\Gamma_0(V)$ on the subsingleton $\mathrm{Gr}_K(0, V)$
equals the complete graph $\top$. -/
theorem grassmannGraph_zero_eq_top : grassmannGraph K 0 V = ⊤ := by
  ext W₁ W₂
  exact ⟨fun h ↦ h.ne, fun h ↦ (h (subsingleton_zero.elim W₁ W₂)).elim⟩

/-- At rank $k = 1$ (projective space), the Grassmann graph $\Gamma_1(V)$ equals the complete graph
$\top$. -/
theorem grassmannGraph_one_eq_top : grassmannGraph K 1 V = ⊤ := by
  ext W₁ W₂
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  have hfin := Submodule.finrank_lt_finrank_of_lt (inf_lt_left_of_ne hne)
  rw [grassmannGraph_adj]
  rw [W₁.finrank_submodule] at hfin
  omega

/-- Over a finite-dimensional space $V$, the hyperplane Grassmann graph
$\Gamma_{\dim_K V - 1}(V)$ equals the complete graph $\top$. -/
theorem grassmannGraph_finrank_sub_one_eq_top [FiniteDimensional K V] :
    grassmannGraph K (Module.finrank K V - 1) V = ⊤ := by
  rcases eq_or_ne (Module.finrank K V) 0 with hn0 | hn
  · rw [hn0]
    exact grassmannGraph_zero_eq_top
  · ext W₁ W₂
    refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt (left_lt_sup_of_ne hne)
    have hfin_le := Submodule.finrank_le (W₁.submodule ⊔ W₂.submodule)
    have hadd : Module.finrank K V - 1 + 1 = Module.finrank K V :=
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    rw [grassmannGraph_adj_iff_finrank_sup_eq, hadd]
    rw [W₁.finrank_submodule] at hfin_lt
    exact le_antisymm hfin_le (by omega)

/-- Over any division ring $K$ and left $K$-module $V$, the Grassmann graph $\Gamma_k(V)$ is
preconnected: every pair of $k$-dimensional subspaces is connected by a walk in $\Gamma_k(V)$. -/
theorem preconnected_grassmannGraph {k : ℕ} :
    (grassmannGraph K k V).Preconnected := by
  intro W₁ W₂
  suffices ∀ d : ℕ, ∀ U : Grassmannian K k V,
      k - Module.finrank K ↥(U.submodule ⊓ W₂.submodule) = d →
      (grassmannGraph K k V).Reachable U W₂ from this _ W₁ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hd
    have hle_inf : Module.finrank K ↥(U.submodule ⊓ W₂.submodule) ≤ k :=
      (Submodule.finrank_mono inf_le_left).trans_eq U.finrank_submodule
    -- Step 1: if the intersection has rank `k`, then `U = W₂`.
    rcases eq_or_ne d 0 with rfl | hd0
    · have hinf_eq : U.submodule ⊓ W₂.submodule = U.submodule :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [U.finrank_submodule]; omega)
      have hUW₂ : U = W₂ := Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
        (inf_eq_left.mp hinf_eq) (U.finrank_submodule.trans W₂.finrank_submodule.symm))
      exact hUW₂ ▸ SimpleGraph.Reachable.rfl
    -- Step 2: extend `U ⊓ W₂` to a `(k - 1)`-subspace `H ≤ U` and adjoin `v ∈ W₂ \ U`.
    · obtain ⟨H, hIH, hHU⟩ := exists_intermediate_grassmannian (r := k - 1)
        (inf_le_left : U.submodule ⊓ W₂.submodule ≤ U.submodule) (by omega)
        (by rw [U.finrank_submodule]; omega)
      have hnotle : ¬ W₂.submodule ≤ U.submodule := fun hW₂U ↦ by
        rw [inf_eq_right.mpr hW₂U, W₂.finrank_submodule] at hd
        omega
      obtain ⟨v, hvW₂, hvU⟩ := not_le_iff_exists_mem_notMem.mp hnotle
      have hvH : v ∉ H.submodule := fun hv ↦ hvU (hHU hv)
      have hfdv : FiniteDimensional K ↥(K ∙ v) :=
        Module.Finite.span_of_finite K (Set.finite_singleton v)
      let W' : Grassmannian K k V :=
        ⟨H.submodule ⊔ K ∙ v, inferInstance, by
          rw [finrank_sup_span_singleton_of_notMem hvH, H.finrank_submodule]
          omega⟩
      have hneUW' : U ≠ W' := fun heq ↦
        hvU (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      -- Step 3: `U` and `W'` are adjacent, and `W'` strictly increases intersection with `W₂`.
      have hadj : (grassmannGraph K k V).Adj U W' := by
        have h1 : k - 1 ≤ Module.finrank K ↥(U.submodule ⊓ W'.submodule) :=
          H.finrank_submodule ▸ Submodule.finrank_mono (le_inf hHU le_sup_left)
        have h2 := Submodule.finrank_lt_finrank_of_lt (inf_lt_left_of_ne hneUW')
        rw [grassmannGraph_adj]
        rw [U.finrank_submodule] at h2
        omega
      have hinc : U.submodule ⊓ W₂.submodule < W'.submodule ⊓ W₂.submodule := by
        refine lt_of_le_of_ne (le_inf (hIH.trans le_sup_left) inf_le_right) fun heq ↦ hvU ?_
        have hmem : v ∈ W'.submodule ⊓ W₂.submodule :=
          ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self v), hvW₂⟩
        exact (heq ▸ hmem).1
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hinc
      exact hadj.reachable.trans (ih _ (by omega) W' rfl)

/-- Over a finite-dimensional space $V$ with $k \le \dim_K V$, the Grassmann graph $\Gamma_k(V)$ is
connected. -/
theorem connected_grassmannGraph [FiniteDimensional K V] {k : ℕ} (hk : k ≤ Module.finrank K V) :
    (grassmannGraph K k V).Connected := by
  obtain ⟨W, _, _⟩ := exists_intermediate_grassmannian (r := k) (bot_le : (⊥ : Submodule K V) ≤ ⊤)
    (by simp) (by simpa using hk)
  exact { preconnected := preconnected_grassmannGraph, nonempty := ⟨W⟩ }

end GrassmannGraph

/-! ### Subspace intervals, stars, tops, and Grassmann lines -/

section IntervalsAndLines

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The subspace interval $[S, U]_k := \{W \in \mathrm{Gr}_K(k, V) \mid S \le W \le U\}$ of
$k$-dimensional subspaces sandwiched between $S$ and $U$. -/
def interval (k : ℕ) (S U : Submodule K V) : Set (Grassmannian K k V) :=
  {W | S ≤ W.submodule ∧ W.submodule ≤ U}

/-- Definitional unfolding of `Grassmannian.interval`. -/
theorem interval_def (k : ℕ) (S U : Submodule K V) :
    interval k S U = {W | S ≤ W.submodule ∧ W.submodule ≤ U} := by rfl

/-- Membership characterization for `Grassmannian.interval`. -/
@[simp, grind =]
theorem mem_interval_iff {k : ℕ} {S U : Submodule K V} {W : Grassmannian K k V} :
    W ∈ interval k S U ↔ S ≤ W.submodule ∧ W.submodule ≤ U := by rfl

/-- The star $[S\rangle_k := \{W \in \mathrm{Gr}_K(k, V) \mid S \le W\}$ of all $k$-dimensional
subspaces containing $S$. -/
def starSet (k : ℕ) (S : Submodule K V) : Set (Grassmannian K k V) := {W | S ≤ W.submodule}

/-- Definitional unfolding of `Grassmannian.starSet`. -/
theorem starSet_def (k : ℕ) (S : Submodule K V) : starSet k S = {W | S ≤ W.submodule} := by rfl

/-- Membership characterization for `Grassmannian.starSet`. -/
@[simp, grind =]
theorem mem_starSet_iff {k : ℕ} {S : Submodule K V} {W : Grassmannian K k V} :
    W ∈ starSet k S ↔ S ≤ W.submodule := by rfl

/-- Every star $[S\rangle_k$ coincides with the upper interval $[S, \top]_k$. -/
theorem starSet_eq_interval_top (k : ℕ) (S : Submodule K V) :
    starSet k S = interval k S ⊤ := by ext W; simp

/-- The top $\langle U]_k := \{W \in \mathrm{Gr}_K(k, V) \mid W \le U\}$ of all $k$-dimensional
subspaces contained in $U$. -/
def topSet (k : ℕ) (U : Submodule K V) : Set (Grassmannian K k V) := {W | W.submodule ≤ U}

/-- Definitional unfolding of `Grassmannian.topSet`. -/
theorem topSet_def (k : ℕ) (U : Submodule K V) : topSet k U = {W | W.submodule ≤ U} := by rfl

/-- Membership characterization for `Grassmannian.topSet`. -/
@[simp, grind =]
theorem mem_topSet_iff {k : ℕ} {U : Submodule K V} {W : Grassmannian K k V} :
    W ∈ topSet k U ↔ W.submodule ≤ U := by rfl

/-- Every top $\langle U]_k$ coincides with the lower interval $[\bot, U]_k$. -/
theorem topSet_eq_interval_bot (k : ℕ) (U : Submodule K V) :
    topSet k U = interval k ⊥ U := by ext W; simp

/-- The intersection of the star $[S\rangle_k$ and the top $\langle U]_k$ equals the subspace
interval $[S, U]_k$. -/
theorem starSet_inter_topSet_eq_interval (k : ℕ) (S U : Submodule K V) :
    starSet k S ∩ topSet k U = interval k S U := by rfl

/-- A subset $L \subseteq \mathrm{Gr}_K(k, V)$ is a Grassmann line if $L = [S, U]_k$ for nested
subspaces $S \le U \le V$ with $U$ finite-dimensional, $\dim_K S + 1 = k$, and
$\dim_K U = k + 1$. -/
def IsLine {k : ℕ} (L : Set (Grassmannian K k V)) : Prop :=
  ∃ S U : Submodule K V, S ≤ U ∧ FiniteDimensional K U ∧ Module.finrank K S + 1 = k ∧
    Module.finrank K U = k + 1 ∧ L = interval k S U

/-- Definitional unfolding of `Grassmannian.IsLine`. -/
theorem isLine_def {k : ℕ} (L : Set (Grassmannian K k V)) :
    IsLine L = (∃ S U : Submodule K V, S ≤ U ∧ FiniteDimensional K U ∧
      Module.finrank K S + 1 = k ∧ Module.finrank K U = k + 1 ∧ L = interval k S U) := by rfl

/-- Equivalence characterization of `Grassmannian.IsLine`. -/
theorem isLine_iff {k : ℕ} {L : Set (Grassmannian K k V)} :
    IsLine L ↔ ∃ S U : Submodule K V, S ≤ U ∧ FiniteDimensional K U ∧
      Module.finrank K S + 1 = k ∧ Module.finrank K U = k + 1 ∧ L = interval k S U := by rfl

/-- Any interval $[S, U]_k$ with $S \le U$, $U$ finite-dimensional, $\dim_K S + 1 = k$, and
$\dim_K U = k + 1$ is a Grassmann line. -/
theorem isLine_interval {k : ℕ} {S U : Submodule K V} (hSU : S ≤ U) [FiniteDimensional K U]
    (hS : Module.finrank K S + 1 = k) (hU : Module.finrank K U = k + 1) :
    IsLine (interval k S U) :=
  ⟨S, U, hSU, inferInstance, hS, hU, rfl⟩

/-- For $1 \le k$, a subset $L \subseteq \mathrm{Gr}_K(k, V)$ is a Grassmann line if and only if
$L = [S, U]_k$ for some $S \in \mathrm{Gr}_K(k - 1, V)$ and $U \in \mathrm{Gr}_K(k + 1, V)$ with
$S \le U$. -/
theorem isLine_iff_exists_grassmannian {k : ℕ} (hk : 1 ≤ k) {L : Set (Grassmannian K k V)} :
    IsLine L ↔
      ∃ (S : Grassmannian K (k - 1) V) (U : Grassmannian K (k + 1) V),
        S.submodule ≤ U.submodule ∧ L = interval k S.submodule U.submodule := by
  rw [isLine_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, U, hSU, hfdU, hS, hU, rfl⟩
    exact ⟨⟨S, Submodule.finiteDimensional_of_le hSU, by omega⟩, ⟨U, hfdU, hU⟩, hSU, rfl⟩
  · rintro ⟨S, U, hSU, rfl⟩
    exact ⟨S.submodule, U.submodule, hSU, inferInstance, by rw [S.finrank_submodule]; omega,
      U.finrank_submodule, rfl⟩

/-- Every Grassmann line $L \subseteq \mathrm{Gr}_K(k, V)$ contains at least two distinct
$k$-dimensional subspaces $W_1 \ne W_2$. -/
theorem exists_ne_mem_of_isLine {k : ℕ} {L : Set (Grassmannian K k V)} (hL : IsLine L) :
    ∃ W₁ W₂ : Grassmannian K k V, W₁ ≠ W₂ ∧ W₁ ∈ L ∧ W₂ ∈ L := by
  obtain ⟨S, U, hSU, hfdU, hS, hU, rfl⟩ := hL
  have hfdS : FiniteDimensional K S := Submodule.finiteDimensional_of_le hSU
  obtain ⟨W₁, hSW₁, hW₁U⟩ := exists_intermediate_grassmannian (r := k) hSU (by omega) (by omega)
  have hnotle : ¬ U ≤ W₁.submodule := fun hUW₁ ↦ by
    have hdim := W₁.finrank_submodule; rw [le_antisymm hW₁U hUW₁, hU] at hdim; omega
  obtain ⟨v, hvU, hvW₁⟩ := not_le_iff_exists_mem_notMem.mp hnotle
  have hvS : v ∉ S := fun hv ↦ hvW₁ (hSW₁ hv)
  have hSUv : S ⊔ K ∙ v ≤ U :=
    sup_le hSU (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))
  let W₂ : Grassmannian K k V :=
    ⟨S ⊔ K ∙ v, Submodule.finiteDimensional_of_le hSUv, by
      rw [finrank_sup_span_singleton_of_notMem hvS, hS]⟩
  have hne : W₁ ≠ W₂ := fun h ↦
    hvW₁ (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
  exact ⟨W₁, W₂, hne, ⟨hSW₁, hW₁U⟩, ⟨le_sup_left, hSUv⟩⟩

/-- Every Grassmann line is nonempty. -/
theorem IsLine.nonempty {k : ℕ} {L : Set (Grassmannian K k V)} (hL : IsLine L) :
    L.Nonempty := by
  obtain ⟨W₁, _, _, hW₁, _⟩ := exists_ne_mem_of_isLine hL
  exact ⟨W₁, hW₁⟩

/-- Any two distinct points $W_1 \ne W_2$ of a Grassmann line $[S, U]_k$ satisfy
$W_1 \sqcap W_2 = S$ and $W_1 \sqcup W_2 = U$. -/
theorem inf_eq_and_sup_eq_of_mem_interval_of_ne {k : ℕ} {S U : Submodule K V}
    [FiniteDimensional K U] (hS : Module.finrank K S + 1 = k) (hU : Module.finrank K U = k + 1)
    {W₁ W₂ : Grassmannian K k V} (hW₁ : W₁ ∈ interval k S U) (hW₂ : W₂ ∈ interval k S U)
    (hne : W₁ ≠ W₂) :
    W₁.submodule ⊓ W₂.submodule = S ∧ W₁.submodule ⊔ W₂.submodule = U := by
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left_of_ne hne)
  rw [W₁.finrank_submodule] at hfin_lt
  have hinf_eq : W₁.submodule ⊓ W₂.submodule = S :=
    (Submodule.eq_of_le_of_finrank_le (le_inf hW₁.1 hW₂.1) (by omega)).symm
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq W₁.submodule W₂.submodule
  rw [hinf_eq, W₁.finrank_submodule, W₂.finrank_submodule] at hmod
  exact ⟨hinf_eq, Submodule.eq_of_le_of_finrank_eq (sup_le hW₁.2 hW₂.2) (by omega)⟩

private lemma iInf_and_iSup_interval_of_line {k : ℕ} {S U : Submodule K V}
    (hSU : S ≤ U) [FiniteDimensional K U] (hS : Module.finrank K S + 1 = k)
    (hU : Module.finrank K U = k + 1) :
    (⨅ W ∈ interval k S U, W.submodule) = S ∧ (⨆ W ∈ interval k S U, W.submodule) = U := by
  obtain ⟨W₁, W₂, hne, hW₁, hW₂⟩ := exists_ne_mem_of_isLine (isLine_interval hSU hS hU)
  obtain ⟨hinf, hsup⟩ := inf_eq_and_sup_eq_of_mem_interval_of_ne hS hU hW₁ hW₂ hne
  refine ⟨le_antisymm ?_ (le_iInf₂ fun W hW ↦ hW.1), le_antisymm (iSup₂_le fun W hW ↦ hW.2) ?_⟩
  · exact (le_inf (biInf_le (fun W : Grassmannian K k V ↦ W.submodule) hW₁)
      (biInf_le (fun W : Grassmannian K k V ↦ W.submodule) hW₂)).trans_eq hinf
  · exact hsup.symm.trans_le (sup_le (le_biSup (fun W : Grassmannian K k V ↦ W.submodule) hW₁)
      (le_biSup (fun W : Grassmannian K k V ↦ W.submodule) hW₂))

/-- Two Grassmann line intervals $[S_1, U_1]_k$ and $[S_2, U_2]_k$ are equal as sets if and only if
$S_1 = S_2$ and $U_1 = U_2$. -/
theorem interval_eq_interval_iff_of_line {k : ℕ} {S₁ U₁ S₂ U₂ : Submodule K V}
    (hSU₁ : S₁ ≤ U₁) [FiniteDimensional K U₁] (hS₁ : Module.finrank K S₁ + 1 = k)
    (hU₁ : Module.finrank K U₁ = k + 1) (hSU₂ : S₂ ≤ U₂) [FiniteDimensional K U₂]
    (hS₂ : Module.finrank K S₂ + 1 = k) (hU₂ : Module.finrank K U₂ = k + 1) :
    interval k S₁ U₁ = interval k S₂ U₂ ↔ S₁ = S₂ ∧ U₁ = U₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have h₁ := iInf_and_iSup_interval_of_line hSU₁ hS₁ hU₁
  have h₂ := iInf_and_iSup_interval_of_line hSU₂ hS₂ hU₂
  rw [heq] at h₁
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

/-- For $1 \le k$, $S \in \mathrm{Gr}_K(k - 1, V)$, and $U \in \mathrm{Gr}_K(k + 1, V)$, the
intersection $[S\rangle_k \cap \langle U]_k$ is nonempty if and only if $S \le U$. -/
theorem nonempty_starSet_inter_topSet_iff_le {k : ℕ} (hk : 1 ≤ k)
    (S : Grassmannian K (k - 1) V) (U : Grassmannian K (k + 1) V) :
    (starSet k S.submodule ∩ topSet k U.submodule).Nonempty ↔ S.submodule ≤ U.submodule := by
  rw [starSet_inter_topSet_eq_interval]
  refine ⟨fun ⟨W, hSW, hWU⟩ ↦ hSW.trans hWU, fun hSU ↦ ?_⟩
  exact (isLine_interval hSU (by rw [S.finrank_submodule]; omega) U.finrank_submodule).nonempty

/-- For $1 \le k$, $S \in \mathrm{Gr}_K(k - 1, V)$, and $U \in \mathrm{Gr}_K(k + 1, V)$, the
intersection $[S\rangle_k \cap \langle U]_k$ is nonempty if and only if it is a Grassmann line. -/
theorem nonempty_starSet_inter_topSet_iff_isLine {k : ℕ} (hk : 1 ≤ k)
    (S : Grassmannian K (k - 1) V) (U : Grassmannian K (k + 1) V) :
    (starSet k S.submodule ∩ topSet k U.submodule).Nonempty ↔
      IsLine (starSet k S.submodule ∩ topSet k U.submodule) := by
  refine ⟨fun hne ↦ ?_, IsLine.nonempty⟩
  have hSU := (nonempty_starSet_inter_topSet_iff_le hk S U).mp hne
  rw [starSet_inter_topSet_eq_interval]
  exact isLine_interval hSU (by rw [S.finrank_submodule]; omega) U.finrank_submodule

end IntervalsAndLines

/-! ### Finite-division-ring cardinalities -/

section Cardinalities

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a finite division ring $K$ and a finite-dimensional left $K$-vector space $V$, the
cardinality of $\mathrm{Gr}_K(k, V)$ is the Gaussian $q$-binomial coefficient
$\binom{\dim_K V}{k}_{|K|}$. -/
theorem natCard_grassmannian [Finite K] [FiniteDimensional K V] {k : ℕ} :
    Nat.card (Grassmannian K k V) = qBinom (Nat.card K) (Module.finrank K V) k := by
  let e : Grassmannian K k V ≃ {b : Submodule K V // Module.finrank K b = k} :=
    { toFun := fun W ↦ ⟨W.submodule, W.finrank_submodule⟩
      invFun := fun b ↦ ⟨b.val, inferInstance, b.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (Submodule.natCard_finrank_eq k)

/-- Over a finite division ring $K$, for nested subspaces $S \le U \le V$ with $U$
finite-dimensional and $d \in \mathbb{N}$, the cardinality of the subspace interval
$[S, U]_{\dim_K S + d}$ is $\binom{\dim_K U - \dim_K S}{d}_{|K|}$. -/
theorem natCard_interval [Finite K] {S U : Submodule K V} [FiniteDimensional K U]
    (hSU : S ≤ U) (d : ℕ) :
    Nat.card (interval (Module.finrank K S + d) S U) =
      qBinom (Nat.card K) (Module.finrank K U - Module.finrank K S) d := by
  have hdimS : Module.finrank K ↥(S.comap U.subtype) = Module.finrank K S :=
    (Submodule.comapSubtypeEquivOfLe hSU).finrank_eq
  let e :
      interval (Module.finrank K S + d) S U ≃
        {u : Submodule K U //
          S.comap U.subtype ≤ u ∧ u ≤ (⊤ : Submodule K U) ∧
            Module.finrank K u = Module.finrank K ↥(S.comap U.subtype) + d} :=
    { toFun := fun W ↦
        ⟨W.val.submodule.comap U.subtype, Submodule.comap_mono W.property.1, le_top, by
          rw [(Submodule.comapSubtypeEquivOfLe W.property.2).finrank_eq, W.val.finrank_submodule,
              hdimS]⟩
      invFun := fun u ↦
        ⟨⟨u.val.map U.subtype,
          Module.Finite.equiv (u.val.equivMapOfInjective U.subtype U.injective_subtype), by
          rw [← (u.val.equivMapOfInjective U.subtype U.injective_subtype).finrank_eq,
              u.property.2.2,
            hdimS]⟩,
          (inf_eq_right.mpr hSU).symm.trans_le
            (Submodule.map_comap_subtype U S ▸ Submodule.map_mono u.property.1),
          Submodule.map_subtype_le U u.val⟩
      left_inv := fun W ↦ Subtype.ext (Grassmannian.ext
        ((Submodule.map_comap_subtype U W.val.submodule).trans (inf_eq_right.mpr W.property.2)))
      right_inv := fun u ↦ Subtype.ext
        (Submodule.comap_map_eq_of_injective U.injective_subtype u.val) }
  rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq (le_top : S.comap U.subtype ≤ ⊤),
    finrank_top, hdimS]

private lemma natCard_interval_of_eq [Finite K] {S U : Submodule K V} [FiniteDimensional K U]
    (hSU : S ≤ U) {k d : ℕ} (hk : k = Module.finrank K S + d) :
    Nat.card (interval k S U) =
      qBinom (Nat.card K) (Module.finrank K U - Module.finrank K S) d := by
  subst hk; exact natCard_interval hSU d

/-- Over a finite division ring $K$ and a finite-dimensional left $K$-vector space $V$, for any
$S \in \mathrm{Gr}_K(s, V)$ and $d \in \mathbb{N}$, the cardinality of the star $[S\rangle_{s + d}$
is $\binom{\dim_K V - s}{d}_{|K|}$. -/
theorem natCard_starSet [Finite K] [FiniteDimensional K V] {s : ℕ}
    (S : Grassmannian K s V) (d : ℕ) :
    Nat.card (starSet (s + d) S.submodule) =
      qBinom (Nat.card K) (Module.finrank K V - s) d := by
  rw [starSet_eq_interval_top,
    natCard_interval_of_eq (le_top : S.submodule ≤ ⊤) (d := d) (by rw [S.finrank_submodule]),
    finrank_top, S.finrank_submodule]

/-- Over a finite division ring $K$, for any $U \in \mathrm{Gr}_K(m, V)$ and $k \in \mathbb{N}$,
the cardinality of the top $\langle U]_k$ is $\binom{m}{k}_{|K|}$. -/
theorem natCard_topSet [Finite K] {m : ℕ} (U : Grassmannian K m V) (k : ℕ) :
    Nat.card (topSet k U.submodule) = qBinom (Nat.card K) m k := by
  rw [topSet_eq_interval_bot,
    natCard_interval_of_eq (bot_le : ⊥ ≤ U.submodule) (d := k) (by simp),
    finrank_bot, U.finrank_submodule, Nat.sub_zero]

/-- Over a finite division ring $K$, every Grassmann line $L \subseteq \mathrm{Gr}_K(k, V)$ has
cardinality $|K| + 1$. -/
theorem natCard_of_isLine [Finite K] {k : ℕ} {L : Set (Grassmannian K k V)} (hL : IsLine L) :
    Nat.card L = Nat.card K + 1 := by
  obtain ⟨S, U, hSU, hfdU, hS, hU, rfl⟩ := hL
  rw [natCard_interval_of_eq hSU hS.symm, show Module.finrank K U - Module.finrank K S = 2 by omega,
    qBinom_succ_succ (Nat.card K) 1 0, qBinom_self, qBinom_zero_right, pow_one, mul_one]

/-- `Fintype.card` corollary of `Grassmannian.natCard_of_isLine`: over a finite division ring $K$,
every Grassmann line $L \subseteq \mathrm{Gr}_K(k, V)$ has cardinality `Fintype.card K + 1`. -/
theorem natCard_of_isLine_eq_card_add_one [Fintype K] {k : ℕ} {L : Set (Grassmannian K k V)}
    (hL : IsLine L) :
    Nat.card L = Fintype.card K + 1 := by
  rw [natCard_of_isLine hL, Nat.card_eq_fintype_card]

end Cardinalities

/-! ### Cliques and Chow's classification of maximal cliques -/

section CliquesAndMaximalCliques

variable {K : Type*} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V]

private lemma isClique_starSet_of_finrank_succ {k : ℕ} {S : Submodule K V}
    (hS : Module.finrank K S + 1 = k) :
    (grassmannGraph K k V).IsClique (starSet k S) := by
  intro W₁ hW₁ W₂ hW₂ hne
  have h1 := Submodule.finrank_mono (le_inf hW₁ hW₂)
  have h2 := Submodule.finrank_lt_finrank_of_lt (inf_lt_left_of_ne hne)
  rw [grassmannGraph_adj]
  rw [W₁.finrank_submodule] at h2
  omega

/-- For $1 \le k$ and any $S \in \mathrm{Gr}_K(k - 1, V)$, the star $[S\rangle_k$ is a clique of
`Grassmannian.grassmannGraph`. -/
theorem isClique_starSet {k : ℕ} (hk : 1 ≤ k) (S : Grassmannian K (k - 1) V) :
    (grassmannGraph K k V).IsClique (starSet k S.submodule) :=
  isClique_starSet_of_finrank_succ (by rw [S.finrank_submodule]; omega)

/-- For any finite-dimensional subspace $U \le V$ with $\dim_K U = k + 1$, the top $\langle U]_k$
is a clique of `Grassmannian.grassmannGraph`. -/
theorem isClique_topSet {k : ℕ} {U : Submodule K V} [FiniteDimensional K U]
    (hU : Module.finrank K U = k + 1) :
    (grassmannGraph K k V).IsClique (topSet k U) := by
  intro W₁ hW₁ W₂ hW₂ hne
  have h1 := Submodule.finrank_lt_finrank_of_lt (left_lt_sup_of_ne hne)
  have h2 := Submodule.finrank_mono (sup_le (mem_topSet_iff.mp hW₁) (mem_topSet_iff.mp hW₂))
  rw [grassmannGraph_adj_iff_finrank_sup_eq]
  rw [W₁.finrank_submodule] at h1
  omega

/-- For any $U \in \mathrm{Gr}_K(k + 1, V)$, the top $\langle U]_k$ is a clique of
`Grassmannian.grassmannGraph`. -/
theorem isClique_topSet_submodule {k : ℕ} (U : Grassmannian K (k + 1) V) :
    (grassmannGraph K k V).IsClique (topSet k U.submodule) :=
  isClique_topSet U.finrank_submodule

/-- Every Grassmann line is a clique of `Grassmannian.grassmannGraph`. -/
theorem IsLine.isClique {k : ℕ} {L : Set (Grassmannian K k V)} (hL : IsLine L) :
    (grassmannGraph K k V).IsClique L := by
  obtain ⟨S, U, _, hfdU, _, hU, rfl⟩ := hL
  exact (isClique_topSet hU).subset fun _ hW ↦ hW.2

/-- For $1 \le k$ and distinct $S_1 \ne S_2$ in $\mathrm{Gr}_K(k - 1, V)$, the intersection
$[S_1\rangle_k \cap [S_2\rangle_k$ of their stars has at most one element. -/
theorem subsingleton_starSet_inter_starSet {k : ℕ} (hk : 1 ≤ k)
    {S₁ S₂ : Grassmannian K (k - 1) V} (hS : S₁ ≠ S₂) :
    (starSet k S₁.submodule ∩ starSet k S₂.submodule).Subsingleton := by
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt (left_lt_sup_of_ne hS)
  rw [S₁.finrank_submodule] at hfin_lt
  intro W₁ hW₁ W₂ hW₂
  have heq₁ : S₁.submodule ⊔ S₂.submodule = W₁.submodule :=
    Submodule.eq_of_le_of_finrank_le (sup_le hW₁.1 hW₁.2) (by rw [W₁.finrank_submodule]; omega)
  have heq₂ : S₁.submodule ⊔ S₂.submodule = W₂.submodule :=
    Submodule.eq_of_le_of_finrank_le (sup_le hW₂.1 hW₂.2) (by rw [W₂.finrank_submodule]; omega)
  exact Grassmannian.ext (heq₁.symm.trans heq₂)

private lemma eq_of_starSet_subset_starSet [FiniteDimensional K V] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < Module.finrank K V) {S₁ S₂ : Grassmannian K (k - 1) V}
    (hsub : starSet k S₁.submodule ⊆ starSet k S₂.submodule) : S₁ = S₂ := by
  by_contra hne
  obtain ⟨U, hS₁U, _⟩ := exists_intermediate_grassmannian (r := k + 1)
    (le_top : S₁.submodule ≤ ⊤) (by rw [S₁.finrank_submodule]; omega)
    (by rw [finrank_top]; omega)
  obtain ⟨W₁, W₂, hWne, hW₁, hW₂⟩ := exists_ne_mem_of_isLine
    (isLine_interval hS₁U (by rw [S₁.finrank_submodule]; omega) U.finrank_submodule)
  exact hWne ((subsingleton_starSet_inter_starSet hk hne)
    ⟨hW₁.1, hsub hW₁.1⟩ ⟨hW₂.1, hsub hW₂.1⟩)

/-- Over a finite-dimensional space $V$ with $1 \le k < \dim_K V$, two stars $[S_1\rangle_k$ and
$[S_2\rangle_k$ ($S_1, S_2 \in \mathrm{Gr}_K(k - 1, V)$) are equal if and only if $S_1 = S_2$. -/
theorem starSet_eq_starSet_iff [FiniteDimensional K V] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k < Module.finrank K V) {S₁ S₂ : Grassmannian K (k - 1) V} :
    starSet k S₁.submodule = starSet k S₂.submodule ↔ S₁ = S₂ :=
  ⟨fun h ↦ eq_of_starSet_subset_starSet hk hkn h.subset, fun h ↦ by rw [h]⟩

/-- For distinct $U_1 \ne U_2$ in $\mathrm{Gr}_K(k + 1, V)$, the intersection
$\langle U_1]_k \cap \langle U_2]_k$ of their tops has at most one element. -/
theorem subsingleton_topSet_inter_topSet {k : ℕ}
    {U₁ U₂ : Grassmannian K (k + 1) V} (hU : U₁ ≠ U₂) :
    (topSet k U₁.submodule ∩ topSet k U₂.submodule).Subsingleton := by
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left_of_ne hU)
  rw [U₁.finrank_submodule] at hfin_lt
  intro W₁ hW₁ W₂ hW₂
  have heq₁ : W₁.submodule = U₁.submodule ⊓ U₂.submodule :=
    Submodule.eq_of_le_of_finrank_le (le_inf hW₁.1 hW₁.2) (by rw [W₁.finrank_submodule]; omega)
  have heq₂ : W₂.submodule = U₁.submodule ⊓ U₂.submodule :=
    Submodule.eq_of_le_of_finrank_le (le_inf hW₂.1 hW₂.2) (by rw [W₂.finrank_submodule]; omega)
  exact Grassmannian.ext (heq₁.trans heq₂.symm)

private lemma eq_of_topSet_subset_topSet {k : ℕ} (hk : 1 ≤ k)
    {U₁ U₂ : Grassmannian K (k + 1) V}
    (hsub : topSet k U₁.submodule ⊆ topSet k U₂.submodule) : U₁ = U₂ := by
  by_contra hne
  obtain ⟨S, _, hSU₁⟩ := exists_intermediate_grassmannian (r := k - 1)
    (bot_le : ⊥ ≤ U₁.submodule) (by simp) (by rw [U₁.finrank_submodule]; omega)
  obtain ⟨W₁, W₂, hWne, hW₁, hW₂⟩ := exists_ne_mem_of_isLine
    (isLine_interval hSU₁ (by rw [S.finrank_submodule]; omega) U₁.finrank_submodule)
  exact hWne ((subsingleton_topSet_inter_topSet hne)
    ⟨hW₁.2, hsub hW₁.2⟩ ⟨hW₂.2, hsub hW₂.2⟩)

/-- For $1 \le k$, two tops $\langle U_1]_k$ and $\langle U_2]_k$
($U_1, U_2 \in \mathrm{Gr}_K(k + 1, V)$) are equal if and only if $U_1 = U_2$. -/
theorem topSet_eq_topSet_iff {k : ℕ} (hk : 1 ≤ k) {U₁ U₂ : Grassmannian K (k + 1) V} :
    topSet k U₁.submodule = topSet k U₂.submodule ↔ U₁ = U₂ :=
  ⟨fun h ↦ eq_of_topSet_subset_topSet hk h.subset, fun h ↦ by rw [h]⟩

private lemma mem_starSet_or_topSet_of_adj_pair {k : ℕ} (hk : 1 ≤ k)
    {W₁ W₂ W : Grassmannian K k V} (hadj₁₂ : (grassmannGraph K k V).Adj W₁ W₂)
    (hWW₁ : W = W₁ ∨ (grassmannGraph K k V).Adj W W₁)
    (hWW₂ : W = W₂ ∨ (grassmannGraph K k V).Adj W W₂) :
    W₁.submodule ⊓ W₂.submodule ≤ W.submodule ∨
      W.submodule ≤ W₁.submodule ⊔ W₂.submodule := by
  rcases hWW₁ with rfl | hadj₁
  · exact Or.inl inf_le_left
  · rcases hWW₂ with rfl | hadj₂
    · exact Or.inl inf_le_right
    · have hdimS := ((grassmannGraph_adj_iff_ne_and_finrank_inf_eq hk).mp hadj₁₂).2
      have hdimA₁ := ((grassmannGraph_adj_iff_ne_and_finrank_inf_eq hk).mp hadj₁).2
      have hdimA₂ := ((grassmannGraph_adj_iff_ne_and_finrank_inf_eq hk).mp hadj₂).2
      rcases eq_or_ne (W.submodule ⊓ W₁.submodule) (W.submodule ⊓ W₂.submodule) with hEq | hNe
      · have hEqS : W.submodule ⊓ W₁.submodule = W₁.submodule ⊓ W₂.submodule :=
          Submodule.eq_of_le_of_finrank_eq (le_inf inf_le_right (hEq.trans_le inf_le_right))
            (hdimA₁.trans hdimS.symm)
        exact Or.inl (hEqS ▸ inf_le_left)
      · have hlt : W.submodule ⊓ W₁.submodule <
            (W.submodule ⊓ W₁.submodule) ⊔ (W.submodule ⊓ W₂.submodule) :=
          lt_of_le_of_ne le_sup_left fun heq ↦ hNe
            (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans_eq heq.symm)
              (hdimA₂.trans hdimA₁.symm)).symm
        have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
        rw [hdimA₁] at hfin_lt
        have hEqW : (W.submodule ⊓ W₁.submodule) ⊔ (W.submodule ⊓ W₂.submodule) = W.submodule :=
          Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
            (by rw [W.finrank_submodule]; omega)
        exact Or.inr (hEqW ▸ sup_le (inf_le_right.trans le_sup_left)
          (inf_le_right.trans le_sup_right))

private lemma subset_starSet_or_topSet_of_isClique_of_nontrivial {k : ℕ} (hk : 1 ≤ k)
    {C : Set (Grassmannian K k V)} (hC : (grassmannGraph K k V).IsClique C)
    (hnt : C.Nontrivial) :
    (∃ S : Grassmannian K (k - 1) V, C ⊆ starSet k S.submodule) ∨
      (∃ U : Grassmannian K (k + 1) V, C ⊆ topSet k U.submodule) := by
  -- Step 1: pick two distinct vertices `W₁ ≠ W₂` in `C` to determine candidate `S₀` and `U₀`.
  obtain ⟨W₁, hW₁C, W₂, hW₂C, hne₁₂⟩ := hnt
  have hadj₁₂ := hC hW₁C hW₂C hne₁₂
  let S₀ : Grassmannian K (k - 1) V :=
    ⟨W₁.submodule ⊓ W₂.submodule, inferInstance,
      ((grassmannGraph_adj_iff_ne_and_finrank_inf_eq hk).mp hadj₁₂).2⟩
  let U₀ : Grassmannian K (k + 1) V :=
    ⟨W₁.submodule ⊔ W₂.submodule, inferInstance, grassmannGraph_adj_iff_finrank_sup_eq.mp hadj₁₂⟩
  -- Step 2: every `W ∈ C` belongs to the star of `S₀` or the top of `U₀`.
  have htri : ∀ W ∈ C, S₀.submodule ≤ W.submodule ∨ W.submodule ≤ U₀.submodule := fun W hWC ↦
    mem_starSet_or_topSet_of_adj_pair hk hadj₁₂
      ((eq_or_ne W W₁).imp_right (hC hWC hW₁C)) ((eq_or_ne W W₂).imp_right (hC hWC hW₂C))
  -- Step 3: if `C` is not contained in `starSet k S₀`, a witness `W₃ ∉ starSet k S₀` forces
  -- every `W₄ ∈ C` into `topSet k U₀`.
  by_cases hstar : C ⊆ starSet k S₀.submodule
  · exact Or.inl ⟨S₀, hstar⟩
  · refine Or.inr ⟨U₀, fun W₄ hW₄C ↦ ?_⟩
    by_contra hnotU₀
    obtain ⟨W₃, hW₃C, hnotS₀⟩ := Set.not_subset.mp hstar
    rw [mem_starSet_iff] at hnotS₀
    rw [mem_topSet_iff] at hnotU₀
    have hW₃U₀ := (htri W₃ hW₃C).resolve_left hnotS₀
    have hS₀W₄ := (htri W₄ hW₄C).resolve_right hnotU₀
    have hdim₃₄ := ((grassmannGraph_adj_iff_ne_and_finrank_inf_eq hk).mp
      (hC hW₃C hW₄C fun h ↦ hnotU₀ (h ▸ hW₃U₀))).2
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (inf_le_right : U₀.submodule ⊓ W₄.submodule ≤ W₄.submodule)
        fun heq ↦ hnotU₀ (inf_eq_right.mp heq))
    rw [W₄.finrank_submodule] at hfin_lt
    have hU₀W₄_eq : S₀.submodule = U₀.submodule ⊓ W₄.submodule :=
      Submodule.eq_of_le_of_finrank_le (le_inf (inf_le_left.trans le_sup_left) hS₀W₄)
        (by rw [S₀.finrank_submodule]; omega)
    have hW₃W₄_eq : W₃.submodule ⊓ W₄.submodule = S₀.submodule :=
      Submodule.eq_of_le_of_finrank_eq
        ((inf_le_inf_right W₄.submodule hW₃U₀).trans_eq hU₀W₄_eq.symm)
        (hdim₃₄.trans S₀.finrank_submodule.symm)
    exact hnotS₀ (hW₃W₄_eq ▸ inf_le_left)

/-- Over a finite-dimensional space $V$ with $1 \le k$ and $k + 1 \le \dim_K V$, every clique $C$ of
`Grassmannian.grassmannGraph` is contained either in a star $[S\rangle_k$
($S \in \mathrm{Gr}_K(k - 1, V)$) or in a top $\langle U]_k$ ($U \in \mathrm{Gr}_K(k + 1, V)$). -/
theorem subset_starSet_or_topSet [FiniteDimensional K V] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank K V) {C : Set (Grassmannian K k V)}
    (hC : (grassmannGraph K k V).IsClique C) :
    (∃ S : Grassmannian K (k - 1) V, C ⊆ starSet k S.submodule) ∨
      (∃ U : Grassmannian K (k + 1) V, C ⊆ topSet k U.submodule) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨W₀, hW₀C⟩
  · obtain ⟨U, _, _⟩ := exists_intermediate_grassmannian (r := k + 1)
      (bot_le : (⊥ : Submodule K V) ≤ ⊤) (by simp) (by simpa using hkn)
    exact Or.inr ⟨U, Set.empty_subset _⟩
  · rcases C.subsingleton_or_nontrivial with hsub | hnt
    · obtain ⟨S, _, hSW₀⟩ := exists_intermediate_grassmannian (r := k - 1)
        (bot_le : ⊥ ≤ W₀.submodule) (by simp) (by rw [W₀.finrank_submodule]; omega)
      exact Or.inl ⟨S, fun W hWC ↦ (hsub hWC hW₀C) ▸ hSW₀⟩
    · exact subset_starSet_or_topSet_of_isClique_of_nontrivial hk hC hnt

/-- Over a finite-dimensional space $V$ with $1 \le k$ and $k + 1 < \dim_K V$, every star
$[S\rangle_k$ ($S \in \mathrm{Gr}_K(k - 1, V)$) is a maximal clique of
`Grassmannian.grassmannGraph`. -/
theorem maximal_isClique_starSet [FiniteDimensional K V] {k : ℕ} (hk : 1 ≤ k)
    (hkn : k + 1 < Module.finrank K V) (S : Grassmannian K (k - 1) V) :
    Maximal (grassmannGraph K k V).IsClique (starSet k S.submodule) := by
  refine ⟨isClique_starSet hk S, fun C hC hsub ↦ ?_⟩
  rcases subset_starSet_or_topSet hk hkn.le hC with ⟨S', hCS'⟩ | ⟨U, hCU⟩
  · exact eq_of_starSet_subset_starSet hk (by omega) (hsub.trans hCS') ▸ hCS'
  · exfalso
    obtain ⟨W₀, hSW₀, _⟩ := exists_intermediate_grassmannian (r := k)
      (le_top : S.submodule ≤ ⊤) (by rw [S.finrank_submodule]; omega)
      (by rw [finrank_top]; omega)
    have hSU : S.submodule ≤ U.submodule := hSW₀.trans (hCU (hsub hSW₀))
    have hnotle : ¬ (⊤ : Submodule K V) ≤ U.submodule := fun htop ↦ by
      have hdim := U.finrank_submodule; rw [top_unique htop, finrank_top] at hdim; omega
    obtain ⟨v, -, hvU⟩ := not_le_iff_exists_mem_notMem.mp hnotle
    have hvS : v ∉ S.submodule := fun hv ↦ hvU (hSU hv)
    let W : Grassmannian K k V :=
      ⟨S.submodule ⊔ K ∙ v, inferInstance, by
        rw [finrank_sup_span_singleton_of_notMem hvS, S.finrank_submodule]; omega⟩
    have hWS : W ∈ starSet k S.submodule := mem_starSet_iff.mpr le_sup_left
    exact hvU (hCU (hsub hWS) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))

/-- For $1 < k$ and any $U \in \mathrm{Gr}_K(k + 1, V)$, the top $\langle U]_k$ is a maximal clique
of `Grassmannian.grassmannGraph`. -/
theorem maximal_isClique_topSet {k : ℕ} (hk : 1 < k) (U : Grassmannian K (k + 1) V) :
    Maximal (grassmannGraph K k V).IsClique (topSet k U.submodule) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨isClique_topSet_submodule U, fun C hC hsub ↦ ?_⟩
  -- Step 1: produce two distinct points `W₁ ≠ W₂` inside `topSet k U.submodule ⊆ C`.
  obtain ⟨S₀, _, hS₀U⟩ := exists_intermediate_grassmannian (r := k - 1)
    (bot_le : ⊥ ≤ U.submodule) (by simp) (by rw [U.finrank_submodule]; omega)
  obtain ⟨W₁, W₂, hWne, hW₁, hW₂⟩ := exists_ne_mem_of_isLine
    (isLine_interval hS₀U (by rw [S₀.finrank_submodule]; omega) U.finrank_submodule)
  -- Step 2: classify `C` into a star or a top; rule out the star via a complement in `U`.
  rcases subset_starSet_or_topSet_of_isClique_of_nontrivial hk1 hC
    ⟨W₁, hsub hW₁.2, W₂, hsub hW₂.2, hWne⟩ with ⟨S, hCS⟩ | ⟨U', hCU'⟩
  · exfalso
    obtain ⟨v, hvS, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (S.submodule_ne_bot_of_one_le (by omega))
    have hvU : v ∈ U.submodule := ((hCS (hsub hW₁.2)).trans hW₁.2) hvS
    have hvu0 : (⟨v, hvU⟩ : U.submodule) ≠ 0 := fun h ↦ hv0 (congr_arg Subtype.val h)
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (K ∙ (⟨v, hvU⟩ : U.submodule))
    have hdimQ : Module.finrank K Q = k := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hQ
      rw [finrank_span_singleton hvu0, U.finrank_submodule] at hsum; omega
    let W : Grassmannian K k V :=
      ⟨Q.map U.submodule.subtype,
        Module.Finite.equiv (Q.equivMapOfInjective U.submodule.subtype
          U.submodule.injective_subtype), by
        rw [← (Q.equivMapOfInjective U.submodule.subtype
          U.submodule.injective_subtype).finrank_eq, hdimQ]⟩
    have hWU : W ∈ topSet k U.submodule := mem_topSet_iff.mpr (Submodule.map_subtype_le _ Q)
    obtain ⟨q, hqQ, hqv⟩ := Submodule.mem_map.mp (hCS (hsub hWU) hvS)
    have hq_eq : q = ⟨v, hvU⟩ := Subtype.ext hqv
    have hmem_bot : (⟨v, hvU⟩ : U.submodule) ∈ (⊥ : Submodule K U.submodule) :=
      hQ.disjoint.eq_bot ▸ ⟨Submodule.mem_span_singleton_self _, hq_eq ▸ hqQ⟩
    exact hvu0 ((Submodule.mem_bot K).mp hmem_bot)
  · exact eq_of_topSet_subset_topSet hk1 (hsub.trans hCU') ▸ hCU'

/-- **Classification of Maximal Cliques of Grassmann Graphs**: over any division ring $K$ and
finite-dimensional left $K$-vector space $V$ with $1 < k$ and $k + 1 < \dim_K V$, a subset
$C \subseteq \mathrm{Gr}_K(k, V)$ is a maximal clique of `Grassmannian.grassmannGraph` if and only
if $C$ is either a star $[S\rangle_k$ ($S \in \mathrm{Gr}_K(k - 1, V)$) or a top $\langle U]_k$
($U \in \mathrm{Gr}_K(k + 1, V)$). -/
theorem maximal_isClique_grassmannGraph_iff [FiniteDimensional K V] {k : ℕ}
    (hk : 1 < k) (hkn : k + 1 < Module.finrank K V) {C : Set (Grassmannian K k V)} :
    Maximal (grassmannGraph K k V).IsClique C ↔
      (∃ S : Grassmannian K (k - 1) V, C = starSet k S.submodule) ∨
        (∃ U : Grassmannian K (k + 1) V, C = topSet k U.submodule) := by
  refine ⟨fun hmax ↦ ?_, ?_⟩
  · rcases subset_starSet_or_topSet (by omega) hkn.le hmax.prop with ⟨S, hCS⟩ | ⟨U, hCU⟩
    · exact Or.inl ⟨S, hmax.eq_of_subset (isClique_starSet (by omega) S) hCS⟩
    · exact Or.inr ⟨U, hmax.eq_of_subset (isClique_topSet_submodule U) hCU⟩
  · rintro (⟨S, rfl⟩ | ⟨U, rfl⟩)
    · exact maximal_isClique_starSet (by omega) hkn S
    · exact maximal_isClique_topSet hk U

end CliquesAndMaximalCliques

/-! ### Concrete geometric witnesses over $\mathbb{F}_2^4$ -/

section ZModTwoFinFourWitnesses

private def coordInclusion {K : Type*} [DivisionRing K] (r n : ℕ) :
    (Fin r → K) →ₗ[K] (Fin n → K) where
  toFun u j := if hj : j.val < r then u ⟨j.val, hj⟩ else 0
  map_add' u v := by ext j; by_cases hj : j.val < r <;> simp [hj]
  map_smul' c u := by ext j; by_cases hj : j.val < r <;> simp [hj]

private lemma coordInclusion_injective {K : Type*} [DivisionRing K] {r n : ℕ} (h : r ≤ n) :
    Function.Injective (coordInclusion r n : (Fin r → K) →ₗ[K] (Fin n → K)) := by
  intro u v huv; ext ⟨i, hi⟩
  simpa [coordInclusion, hi] using congr_fun huv ⟨i, hi.trans_le h⟩

private def coordSubspace {K : Type*} [DivisionRing K] {r n : ℕ} (h : r ≤ n) :
    Grassmannian K r (Fin n → K) :=
  (ofFinrankEq (Module.finrank_fin_fun K : Module.finrank K (Fin r → K) = r)).map
    (coordInclusion r n) (coordInclusion_injective h)

private lemma mem_coordSubspace_iff {K : Type*} [DivisionRing K] {r n : ℕ} (h : r ≤ n)
    (x : Fin n → K) :
    x ∈ (coordSubspace (K := K) h).submodule ↔ ∀ j : Fin n, r ≤ j.val → x j = 0 := by
  unfold coordSubspace
  rw [map_submodule, ofFinrankEq_submodule, Submodule.map_top, LinearMap.mem_range]
  refine ⟨?_, fun hx ↦ ⟨fun i ↦ x ⟨i.val, i.isLt.trans_le h⟩, ?_⟩⟩
  · rintro ⟨u, rfl⟩ j hj
    have hnot : ¬ j.val < r := by omega
    simp [coordInclusion, hnot]
  · ext j
    by_cases hjr : j.val < r
    · simp [coordInclusion, hjr]
    · simp [coordInclusion, hjr, hx j (not_lt.mp hjr)]

/-- Concrete non-completeness witness in the non-degenerate range $1 < 2 < 4 - 1$: the Grassmann
graph $\Gamma_2(\mathbb{F}_2^4)$ is not complete, as two complementary coordinate $2$-planes meet in
dimension $0 \ne 1$. -/
theorem grassmannGraph_zmod_two_fin_four_ne_top :
    grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2) ≠ ⊤ := by
  let f₂ : (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun u j ↦ if j = 2 then u 0 else if j = 3 then u 1 else 0
      map_add' := fun u v ↦ by
        ext j; by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;> simp [h2, h3]
      map_smul' := fun c u ↦ by
        ext j; by_cases h2 : j = 2 <;> by_cases h3 : j = 3 <;> simp [h2, h3] }
  have hf₂ : Function.Injective f₂ := by
    intro u v huv; ext i; fin_cases i
    · simpa [f₂] using congr_fun huv 2
    · simpa [f₂] using congr_fun huv 3
  let W₁ : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) := coordSubspace (by decide : 2 ≤ 4)
  let W₂ : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) :=
    (ofFinrankEq (Module.finrank_fin_fun (ZMod 2) :
      Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2)).map f₂ hf₂
  have hinf : W₁.submodule ⊓ W₂.submodule = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx₂⟩
    have hx₁' := (mem_coordSubspace_iff (K := ZMod 2) (by decide : 2 ≤ 4) x).mp hx₁
    obtain ⟨u, -, rfl⟩ := (mem_map f₂ hf₂ _).mp hx₂
    ext j; fin_cases j
    · rfl
    · rfl
    · exact hx₁' 2 (by decide)
    · exact hx₁' 3 (by decide)
  have hne : W₁ ≠ W₂ := fun heq ↦ by
    rw [← heq, inf_idem] at hinf
    exact (W₁.submodule_ne_bot_of_one_le (by decide)) hinf
  intro htop
  have hadj : (grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2)).Adj W₁ W₂ := by
    rw [htop]; exact hne
  rw [grassmannGraph_adj, hinf, finrank_bot] at hadj; omega

/-- Concrete example on $\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$: there exist
a $1$-dimensional subspace $S$ and a $3$-dimensional subspace $U$ of $\mathbb{F}_2^4$ such that the
star $[S\rangle_2$ and the top $\langle U]_2$ are distinct maximal cliques of
$\Gamma_2(\mathbb{F}_2^4)$, each of cardinality $7$, intersecting in a Grassmann line of cardinality
$3$. -/
theorem exists_maximal_starSet_ne_topSet_zmod_two_fin_four :
    ∃ (S : Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2))
      (U : Grassmannian (ZMod 2) 3 (Fin 4 → ZMod 2)),
      Maximal (grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2)).IsClique (starSet 2 S.submodule) ∧
        Maximal (grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2)).IsClique (topSet 2 U.submodule) ∧
        starSet 2 S.submodule ≠ topSet 2 U.submodule ∧
        Nat.card (starSet 2 S.submodule) = 7 ∧
        Nat.card (topSet 2 U.submodule) = 7 ∧
        IsLine (starSet 2 S.submodule ∩ topSet 2 U.submodule) ∧
        Nat.card ↥(starSet 2 S.submodule ∩ topSet 2 U.submodule) = 3 := by
  let S : Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2) := coordSubspace (by decide : 1 ≤ 4)
  let U : Grassmannian (ZMod 2) 3 (Fin 4 → ZMod 2) := coordSubspace (by decide : 3 ≤ 4)
  have hSU : S.submodule ≤ U.submodule := fun x hx ↦ by
    rw [mem_coordSubspace_iff (K := ZMod 2)] at hx ⊢
    exact fun j hj ↦ hx j (by omega)
  have hdim4 : 2 + 1 < Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  have hmaxS :
      Maximal (grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2)).IsClique (starSet 2 S.submodule) :=
    maximal_isClique_starSet (by decide) hdim4 S
  have hmaxU :
      Maximal (grassmannGraph (ZMod 2) 2 (Fin 4 → ZMod 2)).IsClique (topSet 2 U.submodule) :=
    maximal_isClique_topSet (by decide : 1 < 2) U
  have hcardS : Nat.card (starSet 2 S.submodule) = 7 := (natCard_starSet S 1).trans
    (by rw [Nat.card_zmod, Module.finrank_fin_fun]; exact qBinom_two_three_one)
  have hcardU : Nat.card (topSet 2 U.submodule) = 7 := by
    rw [natCard_topSet U 2, Nat.card_zmod]
    exact (qBinom_symm (2 : ℕ) (by decide : 1 ≤ 3)).trans qBinom_two_three_one
  have hline : IsLine (starSet 2 S.submodule ∩ topSet 2 U.submodule) := by
    rw [starSet_inter_topSet_eq_interval]
    exact isLine_interval hSU (by rw [S.finrank_submodule]) U.finrank_submodule
  have hcardL : Nat.card ↥(starSet 2 S.submodule ∩ topSet 2 U.submodule) = 3 := by
    rw [natCard_of_isLine hline, Nat.card_zmod]
  have hne : starSet 2 S.submodule ≠ topSet 2 U.submodule := fun heq ↦ by
    rw [← heq, Set.inter_self] at hcardL; omega
  exact ⟨S, U, hmaxS, hmaxU, hne, hcardS, hcardU, hline, hcardL⟩

end ZModTwoFinFourWitnesses

end Grassmannian
