/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic

/-!
# Symmetric Graph Weights with Self-Loops, Chung–Yau Coverings, and Quotient Graphs

This module develops the general reusable theory of symmetric locally summable weighted graphs
$(V, w)$ allowing self-loops, Chung–Yau coverings allowing infinite fibers, strong and regular
coverings, automorphism subgroups and group-invariant weights, and quotient weighted graphs modulo
group actions with finite orbits, extending Chung–Yau (1999) and Karlsson–Kashaeva (2025).

## Main declarations

- **Symmetric, regular, and loop-free support graphs**: `WeightedGraph.IsSymmWeight`,
  `WeightedGraph.IsGraphWeight.isSymmWeight`, `WeightedGraph.weightedDegree_nonneg_of_isSymmWeight`,
  `WeightedGraph.weightedDegree_pos_of_diag_pos`, `WeightedGraph.IsRegularWeight`,
  `WeightedGraph.loopFreeSupportGraph`, `WeightedGraph.weightedDegree_pos_of_connected`.
- **Chung–Yau coverings**: `WeightedGraph.IsCoveringWith`, `WeightedGraph.IsCovering`,
  `WeightedGraph.isCoveringWith_of_equiv`, `WeightedGraph.isCoveringWith_id`,
  `WeightedGraph.weightedDegree_eq_of_isCoveringWith`,
  `WeightedGraph.weightedDegree_eq_of_proj_eq`,
  `WeightedGraph.weightedDegree_pos_iff_of_isCoveringWith`,
  `WeightedGraph.card_fiber_mul_lam_eq_of_pos`,
  `WeightedGraph.card_fiber_mul_lam_eq_of_connected`,
  `WeightedGraph.exists_const_lam_eq_div_card_of_connected`,
  `WeightedGraph.lam_div_lam_eq_inv_card_of_preimage_singleton`,
  `WeightedGraph.weight_eq_of_preimage_singleton`.
- **Strong and regular coverings**: `WeightedGraph.CoversStronglyRegularlyAt`,
  `WeightedGraph.CoversStronglyRegularly`,
  `WeightedGraph.coversStronglyRegularlyAt_of_singleton_of_transitive`.
- **Automorphisms and finite-orbit quotient graphs**: `WeightedGraph.weightAutSubgroup`,
  `WeightedGraph.IsWeightInvariant`, `WeightedGraph.isWeightInvariant_of_le_weightAutSubgroup`,
  `WeightedGraph.orbitQuotMk`, `WeightedGraph.quotientWeight`,
  `WeightedGraph.finite_preimage_orbitQuotMk`, `WeightedGraph.card_preimage_orbitQuotMk_pos`,
  `WeightedGraph.isSymmWeight_quotientWeight`, `WeightedGraph.isCoveringWith_orbitQuotMk`,
  `WeightedGraph.isCovering_orbitQuotMk`.
- **Nontrivial positive and negative witnesses**: `WeightedGraph.exists_isSymmWeight_nat`,
  `WeightedGraph.exists_not_isSymmWeight_fin2`, `WeightedGraph.exists_isRegularWeight_fin2`,
  `WeightedGraph.exists_not_isRegularWeight_fin2`, `WeightedGraph.exists_isCovering_fin2`,
  `WeightedGraph.exists_not_isCovering_fin2`,
  `WeightedGraph.exists_coversStronglyRegularly_fin2`,
  `WeightedGraph.exists_not_coversStronglyRegularly_fin2`.

## References

- F. Chung and S.-T. Yau, *Coverings, heat kernels and spanning trees*, Electron. J. Combin. 6
  (1999), Research Paper 12.
- A. Karlsson and K. Kashaeva, *On the heat kernel of a Cayley graph of $\mathrm{PSL}_2\mathbb{Z}$*,
  arXiv:2506.02340 (2025).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Symmetric Locally Summable Weights Allowing Self-Loops -/

section SymmWeight

variable {V : Type*}

/-- A weight function $w : V \to V \to \mathbb{R}$ is symmetric and locally summable (allowing
self-loops) if it is nonnegative, symmetric, and summable in the second variable at every vertex
$x \in V$. -/
def IsSymmWeight (w : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x, Summable (w x)

lemma isSymmWeight_def (w : V → V → ℝ) :
    IsSymmWeight w = ((∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x, Summable (w x)) :=
  rfl

@[simp, grind =] lemma isSymmWeight_iff (w : V → V → ℝ) :
    IsSymmWeight w ↔ (∀ x y, 0 ≤ w x y) ∧ (∀ x y, w x y = w y x) ∧ ∀ x, Summable (w x) :=
  Iff.rfl

lemma IsSymmWeight.nonneg {w : V → V → ℝ} (hw : IsSymmWeight w) (x y : V) : 0 ≤ w x y :=
  hw.1 x y

lemma IsSymmWeight.symm {w : V → V → ℝ} (hw : IsSymmWeight w) (x y : V) : w x y = w y x :=
  hw.2.1 x y

lemma IsSymmWeight.summable {w : V → V → ℝ} (hw : IsSymmWeight w) (x : V) : Summable (w x) :=
  hw.2.2 x

lemma IsSymmWeight.summable_left {w : V → V → ℝ} (hw : IsSymmWeight w) (y : V) :
    Summable (fun x ↦ w x y) :=
  (hw.summable y).congr fun x ↦ hw.symm y x

/-- Every loopless locally summable graph weight (`IsGraphWeight`) satisfies `IsSymmWeight`. -/
theorem IsGraphWeight.isSymmWeight {w : V → V → ℝ} (hw : IsGraphWeight w) : IsSymmWeight w :=
  ⟨hw.nonneg, hw.symm, hw.summable⟩

/-- On a finite vertex type, every nonnegative symmetric weight satisfies `IsSymmWeight`. -/
theorem isSymmWeight_of_finite [Finite V] {w : V → V → ℝ} (hnn : ∀ x y, 0 ≤ w x y)
    (hsym : ∀ x y, w x y = w y x) : IsSymmWeight w :=
  ⟨hnn, hsym, fun _ ↦ Summable.of_finite⟩

/-- Under a symmetric locally summable weight $w$, every vertex has nonnegative weighted degree. -/
theorem weightedDegree_nonneg_of_isSymmWeight {w : V → V → ℝ} (hw : IsSymmWeight w) (x : V) :
    0 ≤ weightedDegree w x := by
  rw [weightedDegree_def]
  exact tsum_nonneg (hw.nonneg x)

lemma IsSymmWeight.le_weightedDegree {w : V → V → ℝ} (hw : IsSymmWeight w) (x y : V) :
    w x y ≤ weightedDegree w x := by
  rw [weightedDegree_def]
  exact (hw.summable x).le_tsum y fun z _ ↦ hw.nonneg x z

/-- If a symmetric locally summable weight has a strictly positive self-loop $w(u, u) > 0$, then
the weighted degree at $u$ is strictly positive. -/
theorem weightedDegree_pos_of_diag_pos {w : V → V → ℝ} (hw : IsSymmWeight w) {u : V}
    (huu : 0 < w u u) : 0 < weightedDegree w u :=
  huu.trans_le (hw.le_weightedDegree u u)

/-- A symmetric locally summable weight $w : V \to V \to \mathbb{R}$ is $k$-regular if every
vertex $x \in V$ has weighted degree $k$. -/
def IsRegularWeight (w : V → V → ℝ) (k : ℝ) : Prop :=
  IsSymmWeight w ∧ ∀ x, weightedDegree w x = k

lemma isRegularWeight_def (w : V → V → ℝ) (k : ℝ) :
    IsRegularWeight w k = (IsSymmWeight w ∧ ∀ x, weightedDegree w x = k) :=
  rfl

@[simp, grind =] lemma isRegularWeight_iff (w : V → V → ℝ) (k : ℝ) :
    IsRegularWeight w k ↔ IsSymmWeight w ∧ ∀ x, weightedDegree w x = k :=
  Iff.rfl

lemma IsRegularWeight.isSymmWeight {w : V → V → ℝ} {k : ℝ} (h : IsRegularWeight w k) :
    IsSymmWeight w :=
  h.1

lemma IsRegularWeight.weightedDegree_eq {w : V → V → ℝ} {k : ℝ} (h : IsRegularWeight w k)
    (x : V) : weightedDegree w x = k :=
  h.2 x

/-- The loop-free combinatorial support graph of a symmetric locally summable weight $w$, with
distinct vertices $x \ne y$ adjacent when $w(x, y) > 0$. -/
def loopFreeSupportGraph (w : V → V → ℝ) (hw : IsSymmWeight w) : SimpleGraph V where
  Adj x y := x ≠ y ∧ 0 < w x y
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [hw.symm]; exact h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] lemma loopFreeSupportGraph_adj (w : V → V → ℝ) (hw : IsSymmWeight w) (x y : V) :
    (loopFreeSupportGraph w hw).Adj x y ↔ x ≠ y ∧ 0 < w x y :=
  Iff.rfl

/-- For a loopless graph weight (`IsGraphWeight`), `loopFreeSupportGraph` coincides with
`supportGraph`. -/
theorem loopFreeSupportGraph_eq_supportGraph {w : V → V → ℝ} (hw : IsGraphWeight w) :
    loopFreeSupportGraph w hw.isSymmWeight = supportGraph w hw := by
  ext x y
  rw [loopFreeSupportGraph_adj, supportGraph_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hxy ↦ by subst hxy; rw [hw.diag] at h; exact lt_irrefl 0 h, h⟩⟩

/-- On a connected nontrivial symmetric locally summable weighted graph, every vertex has strictly
positive weighted degree. -/
theorem weightedDegree_pos_of_connected {w : V → V → ℝ} (hw : IsSymmWeight w) [Nontrivial V]
    (hc : (loopFreeSupportGraph w hw).Connected) (u : V) : 0 < weightedDegree w u := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p⟩ := hc u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ y _ hadj _ =>
    have hy : 0 < w u y := ((loopFreeSupportGraph_adj w hw u y).mp hadj).2
    exact hy.trans_le (hw.le_weightedDegree u y)

end SymmWeight

/-! ### Chung–Yau Coverings of Weighted Graphs -/

section Covering

variable {V_tilde V : Type*}

/-- A map $\pi : \tilde{V} \to V$ is a Chung–Yau covering of weighted graphs from
$(\tilde{V}, \tilde{w})$ to $(V, w)$ with scaling function $\lambda : V \to (0, \infty)$ if $\pi$
is surjective and $\sum_{x \in \pi^{-1}(u)} \tilde{w}(x, y) = \lambda(\pi(y))\, w(u, \pi(y))$ for
all $u \in V$ and $y \in \tilde{V}$. -/
def IsCoveringWith (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (π : V_tilde → V)
    (lam : V → ℝ) : Prop :=
  Function.Surjective π ∧ (∀ u, 0 < lam u) ∧
    ∀ (u : V) (y : V_tilde), (∑' x : π ⁻¹' {u}, w_tilde x y) = lam (π y) * w u (π y)

lemma isCoveringWith_def (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (π : V_tilde → V)
    (lam : V → ℝ) :
    IsCoveringWith w_tilde w π lam =
      (Function.Surjective π ∧ (∀ u, 0 < lam u) ∧
        ∀ (u : V) (y : V_tilde), (∑' x : π ⁻¹' {u}, w_tilde x y) = lam (π y) * w u (π y)) :=
  rfl

@[simp, grind =] lemma isCoveringWith_iff (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ)
    (π : V_tilde → V) (lam : V → ℝ) :
    IsCoveringWith w_tilde w π lam ↔
      Function.Surjective π ∧ (∀ u, 0 < lam u) ∧
        ∀ (u : V) (y : V_tilde), (∑' x : π ⁻¹' {u}, w_tilde x y) = lam (π y) * w u (π y) :=
  Iff.rfl

lemma IsCoveringWith.surjective {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (h : IsCoveringWith w_tilde w π lam) :
    Function.Surjective π :=
  h.1

lemma IsCoveringWith.lam_pos {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (h : IsCoveringWith w_tilde w π lam) (u : V) :
    0 < lam u :=
  h.2.1 u

lemma IsCoveringWith.tsum_fiber_eq {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (h : IsCoveringWith w_tilde w π lam) (u : V)
    (y : V_tilde) :
    (∑' x : π ⁻¹' {u}, w_tilde x y) = lam (π y) * w u (π y) :=
  h.2.2 u y

/-- Summability along any fiber $\pi^{-1}(u)$ of the left-variable slice $x \mapsto \tilde{w}(x, y)$
for a symmetric locally summable weight $\tilde{w}$. -/
theorem IsSymmWeight.summable_fiber {w_tilde : V_tilde → V_tilde → ℝ}
    (hw_tilde : IsSymmWeight w_tilde) (π : V_tilde → V) (u : V) (y : V_tilde) :
    Summable (fun x : π ⁻¹' {u} ↦ w_tilde x y) :=
  (hw_tilde.summable_left y).comp_injective Subtype.val_injective

/-- Summability along any fiber $\pi^{-1}(v)$ of the right-variable slice
$y \mapsto \tilde{w}(x, y)$ for a symmetric locally summable weight $\tilde{w}$. -/
theorem IsSymmWeight.summable_fiber_right {w_tilde : V_tilde → V_tilde → ℝ}
    (hw_tilde : IsSymmWeight w_tilde) (π : V_tilde → V) (x : V_tilde) (v : V) :
    Summable (fun y : π ⁻¹' {v} ↦ w_tilde x y) :=
  (hw_tilde.summable x).comp_injective Subtype.val_injective

/-- Symmetric right-variable fiber sum for a covering between symmetric weights:
$\sum_{y \in \pi^{-1}(v)} \tilde{w}(x, y) = \lambda(\pi(x))\, w(\pi(x), v)$. -/
theorem IsCoveringWith.tsum_fiber_right_eq {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hcov : IsCoveringWith w_tilde w π lam)
    (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w) (x : V_tilde) (v : V) :
    (∑' y : π ⁻¹' {v}, w_tilde x y) = lam (π x) * w (π x) v := by
  have hcongr : (∑' y : π ⁻¹' {v}, w_tilde x y) = ∑' y : π ⁻¹' {v}, w_tilde y x :=
    tsum_congr fun y ↦ hw_tilde.symm x y
  rw [hcongr, hcov.tsum_fiber_eq v x, hw.symm v (π x)]

/-- A map $\pi : \tilde{V} \to V$ is a covering of weighted graphs from $(\tilde{V}, \tilde{w})$
to $(V, w)$ if there exists a positive scaling function $\lambda : V \to (0, \infty)$ satisfying
`IsCoveringWith w_tilde w π lam`. -/
def IsCovering (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (π : V_tilde → V) : Prop :=
  ∃ lam, IsCoveringWith w_tilde w π lam

lemma isCovering_def (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (π : V_tilde → V) :
    IsCovering w_tilde w π = ∃ lam, IsCoveringWith w_tilde w π lam :=
  rfl

@[simp, grind =] lemma isCovering_iff (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ)
    (π : V_tilde → V) :
    IsCovering w_tilde w π ↔ ∃ lam, IsCoveringWith w_tilde w π lam :=
  Iff.rfl

lemma IsCoveringWith.isCovering {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (h : IsCoveringWith w_tilde w π lam) :
    IsCovering w_tilde w π :=
  ⟨lam, h⟩

/-- Any weight-preserving bijection $e : \tilde{V} \simeq V$ is a covering with constant scaling
function $\lambda \equiv 1$. -/
theorem isCoveringWith_of_equiv {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    (e : V_tilde ≃ V) (he : ∀ x y, w_tilde x y = w (e x) (e y)) :
    IsCoveringWith w_tilde w e (fun _ ↦ 1) := by
  refine ⟨e.surjective, fun _ ↦ zero_lt_one, fun u y ↦ ?_⟩
  rw [one_mul, tsum_eq_single (⟨e.symm u, by simp⟩ : e ⁻¹' {u})]
  · rw [he, e.apply_symm_apply]
  · intro z hz
    exfalso
    apply hz
    ext
    have hzu : e z.val = u := z.property
    exact e.injective (by simp [hzu])

/-- Any weight-preserving bijection $e : \tilde{V} \simeq V$ is a covering of weighted graphs. -/
theorem isCovering_of_equiv {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ} (e : V_tilde ≃ V)
    (he : ∀ x y, w_tilde x y = w (e x) (e y)) : IsCovering w_tilde w e :=
  (isCoveringWith_of_equiv e he).isCovering

/-- The identity map on $(V, w)$ is a covering with constant scaling function $\lambda \equiv 1$.
-/
theorem isCoveringWith_id (w : V → V → ℝ) : IsCoveringWith w w id (fun _ ↦ 1) :=
  isCoveringWith_of_equiv (Equiv.refl V) (fun _ _ ↦ rfl)

/-- The identity map on $(V, w)$ is a covering of weighted graphs. -/
theorem isCovering_id (w : V → V → ℝ) : IsCovering w w id :=
  (isCoveringWith_id w).isCovering

/-- For a covering $\pi : (\tilde{V}, \tilde{w}) \to (V, w)$ of symmetric locally summable
weighted graphs with scaling function $\lambda$, the weighted vertex degrees satisfy
$\deg_{\tilde{w}}(x) = \lambda(\pi(x))\, \deg_w(\pi(x))$ for every $x \in \tilde{V}$. -/
theorem weightedDegree_eq_of_isCoveringWith {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) (x : V_tilde) :
    weightedDegree w_tilde x = lam (π x) * weightedDegree w (π x) := by
  rw [weightedDegree_def, ← ((hw_tilde.summable x).hasSum.tsum_fiberwise π).tsum_eq]
  simp_rw [hcov.tsum_fiber_right_eq hw_tilde hw x, tsum_mul_left, ← weightedDegree_def]

/-- Two vertices in the same fiber of a covering of symmetric locally summable weighted graphs have
equal weighted degrees. -/
theorem weightedDegree_eq_of_proj_eq {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) {x y : V_tilde} (hxy : π x = π y) :
    weightedDegree w_tilde x = weightedDegree w_tilde y := by
  rw [weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov x,
    weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov y, hxy]

/-- Across a covering of symmetric locally summable weighted graphs, a vertex $x \in \tilde{V}$
has strictly positive weighted degree if and only if $\pi(x)$ does in $V$. -/
theorem weightedDegree_pos_iff_of_isCoveringWith {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam) (x : V_tilde) :
    0 < weightedDegree w_tilde x ↔ 0 < weightedDegree w (π x) := by
  rw [weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov x]
  exact mul_pos_iff_of_pos_left (hcov.lam_pos (π x))

private lemma tsum_subtype_eq_sum_toFinset {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) : (∑' x : s, f x) = ∑ x ∈ hs.toFinset, f x := by
  let e : s ≃ ↑hs.toFinset := Equiv.subtypeEquivRight fun x ↦ hs.mem_toFinset.symm
  exact (e.tsum_eq (fun x : ↑hs.toFinset ↦ f x)).trans (Finset.tsum_subtype hs.toFinset f)

/-- Every finite fiber $\pi^{-1}(\{u\})$ of a surjective map has strictly positive cardinality. -/
theorem card_fiber_pos_of_surjective {π : V_tilde → V} (hsurj : Function.Surjective π) {u : V}
    (hu : (π ⁻¹' {u}).Finite) : 0 < Nat.card (π ⁻¹' {u}) := by
  obtain ⟨x, hx⟩ := hsurj u
  have hne : Nonempty (π ⁻¹' {u}) := ⟨⟨x, hx⟩⟩
  have hfin : Finite (π ⁻¹' {u}) := hu.to_subtype
  exact Nat.card_pos

/-- Across any positive-weight edge $w(u, v) > 0$ between vertices with finite fibers, a covering
of symmetric weighted graphs satisfies $|\pi^{-1}(u)|\,\lambda(u) = |\pi^{-1}(v)|\,\lambda(v)$. -/
theorem card_fiber_mul_lam_eq_of_pos {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) {u v : V} (hu : (π ⁻¹' {u}).Finite)
    (hv : (π ⁻¹' {v}).Finite) (huv : 0 < w u v) :
    (Nat.card (π ⁻¹' {u}) : ℝ) * lam u = (Nat.card (π ⁻¹' {v}) : ℝ) * lam v := by
  have h1 : ∑ y ∈ hv.toFinset, ∑ x ∈ hu.toFinset, w_tilde x y =
      (Nat.card (π ⁻¹' {v}) : ℝ) * lam v * w u v := by
    have hstep : ∀ y ∈ hv.toFinset, ∑ x ∈ hu.toFinset, w_tilde x y = lam v * w u v := by
      intro y hy
      have hπy : π y = v := by simpa using hv.mem_toFinset.mp hy
      rw [← tsum_subtype_eq_sum_toFinset hu (fun x ↦ w_tilde x y), hcov.tsum_fiber_eq u y, hπy]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul,
      ← Nat.card_eq_card_finite_toFinset hv, mul_assoc]
  have h2 : ∑ x ∈ hu.toFinset, ∑ y ∈ hv.toFinset, w_tilde x y =
      (Nat.card (π ⁻¹' {u}) : ℝ) * lam u * w u v := by
    have hstep : ∀ x ∈ hu.toFinset, ∑ y ∈ hv.toFinset, w_tilde x y = lam u * w u v := by
      intro x hx
      have hπx : π x = u := by simpa using hu.mem_toFinset.mp hx
      rw [← tsum_subtype_eq_sum_toFinset hv (fun y ↦ w_tilde x y),
        hcov.tsum_fiber_right_eq hw_tilde hw x v, hπx]
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul,
      ← Nat.card_eq_card_finite_toFinset hu, mul_assoc]
  rw [Finset.sum_comm, h2] at h1
  exact mul_right_cancel₀ huv.ne' h1

/-- For a covering with finite fibers over a symmetric weighted graph $(V, w)$ with connected
loop-free support graph, the product $|\pi^{-1}(u)|\,\lambda(u)$ is constant across all $u \in V$.
-/
theorem card_fiber_mul_lam_eq_of_connected {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde) (hw : IsSymmWeight w)
    (hcov : IsCoveringWith w_tilde w π lam) (hc : (loopFreeSupportGraph w hw).Connected)
    (hfin : ∀ u, (π ⁻¹' {u}).Finite) (u v : V) :
    (Nat.card (π ⁻¹' {u}) : ℝ) * lam u = (Nat.card (π ⁻¹' {v}) : ℝ) * lam v := by
  obtain ⟨p⟩ := hc u v
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have hpos : 0 < w a b := ((loopFreeSupportGraph_adj w hw a b).mp hab).2
    exact (card_fiber_mul_lam_eq_of_pos hw_tilde hw hcov (hfin a) (hfin b) hpos).trans ih

/-- For a covering with finite fibers over a nonempty connected symmetric weighted graph $(V, w)$,
there exists a constant $c > 0$ such that $\lambda(u) = c / |\pi^{-1}(u)|$ for every $u \in V$. -/
theorem exists_const_lam_eq_div_card_of_connected [Nonempty V] {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam)
    (hc : (loopFreeSupportGraph w hw).Connected) (hfin : ∀ u, (π ⁻¹' {u}).Finite) :
    ∃ c > 0, ∀ u : V, lam u = c / (Nat.card (π ⁻¹' {u}) : ℝ) := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hcpos : 0 < (Nat.card (π ⁻¹' {u₀}) : ℝ) * lam u₀ :=
    mul_pos (Nat.cast_pos.mpr (card_fiber_pos_of_surjective hcov.surjective (hfin u₀)))
      (hcov.lam_pos u₀)
  refine ⟨(Nat.card (π ⁻¹' {u₀}) : ℝ) * lam u₀, hcpos, fun u ↦ ?_⟩
  have hune : (Nat.card (π ⁻¹' {u}) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_fiber_pos_of_surjective hcov.surjective (hfin u))).ne'
  rw [← card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hc hfin u u₀, mul_comm,
    mul_div_cancel_right₀ _ hune]

/-- When a finite-fiber covering over a connected symmetric weighted graph has a singleton fiber
$\pi^{-1}(\{u_0\}) = \{x_0\}$, we have $\lambda(u_0) = |\pi^{-1}(u_0)|\,\lambda(u_0)$ and
$\lambda(v) / \lambda(u_0) = 1 / |\pi^{-1}(v)|$ for every $v \in V$. -/
theorem lam_div_lam_eq_inv_card_of_preimage_singleton {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {π : V_tilde → V} {lam : V → ℝ} (hw_tilde : IsSymmWeight w_tilde)
    (hw : IsSymmWeight w) (hcov : IsCoveringWith w_tilde w π lam)
    (hc : (loopFreeSupportGraph w hw).Connected) (hfin : ∀ u, (π ⁻¹' {u}).Finite)
    {u₀ : V} {x₀ : V_tilde} (hx₀ : π ⁻¹' {u₀} = {x₀}) :
    lam u₀ = (Nat.card (π ⁻¹' {u₀}) : ℝ) * lam u₀ ∧
      ∀ v : V, lam v / lam u₀ = 1 / (Nat.card (π ⁻¹' {v}) : ℝ) := by
  have hcard1 : Nat.card (π ⁻¹' {u₀}) = 1 := by
    rw [hx₀, Nat.card_coe_set_eq, Set.ncard_singleton]
  refine ⟨by rw [hcard1, Nat.cast_one, one_mul], fun v ↦ ?_⟩
  have heq := card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hc hfin v u₀
  rw [hcard1, Nat.cast_one, one_mul] at heq
  have hvne : (Nat.card (π ⁻¹' {v}) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_fiber_pos_of_surjective hcov.surjective (hfin v))).ne'
  have hlam0 : lam u₀ ≠ 0 := (hcov.lam_pos u₀).ne'
  field_simp [hvne, hlam0]
  linarith

/-- When the fiber $\pi^{-1}(\{u_0\})$ of a covering is the singleton $\{x_0\}$, the covering
identity at $u_0$ simplifies to $\tilde{w}(x_0, y) = \lambda(\pi(y))\, w(u_0, \pi(y))$. -/
theorem weight_eq_of_preimage_singleton {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ}
    {π : V_tilde → V} {lam : V → ℝ} (hcov : IsCoveringWith w_tilde w π lam) {u₀ : V}
    {x₀ : V_tilde} (hx₀ : π ⁻¹' {u₀} = {x₀}) (y : V_tilde) :
    w_tilde x₀ y = lam (π y) * w u₀ (π y) := by
  have hmem : π x₀ = u₀ := by
    have : x₀ ∈ π ⁻¹' {u₀} := hx₀ ▸ Set.mem_singleton x₀
    simpa using this
  have hsub : ∀ z : π ⁻¹' {u₀}, z = ⟨x₀, hmem⟩ := fun z ↦ Subtype.ext (by
    have hz : (z : V_tilde) ∈ ({x₀} : Set V_tilde) := hx₀ ▸ z.property
    simpa using hz)
  rw [← hcov.tsum_fiber_eq u₀ y, tsum_eq_single (⟨x₀, hmem⟩ : π ⁻¹' {u₀})]
  intro z hz
  exact (hz (hsub z)).elim

end Covering

/-! ### Strong and Regular Coverings -/

section StrongRegularCovering

variable {V_tilde V : Type*}

/-- A weighted graph $(\tilde{V}, \tilde{w})$ covers $(V, w)$ strongly and regularly with
distinguished vertex $u_0 \in V$ if for every $x \in \tilde{V}$ there exists a covering
$\pi_x : \tilde{V} \to V$ whose fiber over $u_0$ is the singleton $\{x\}$. -/
def CoversStronglyRegularlyAt (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (u₀ : V) : Prop :=
  ∀ x : V_tilde, ∃ π_x : V_tilde → V, IsCovering w_tilde w π_x ∧ π_x ⁻¹' {u₀} = {x}

lemma coversStronglyRegularlyAt_def (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) (u₀ : V) :
    CoversStronglyRegularlyAt w_tilde w u₀ =
      ∀ x : V_tilde, ∃ π_x : V_tilde → V, IsCovering w_tilde w π_x ∧ π_x ⁻¹' {u₀} = {x} :=
  rfl

@[simp, grind =] lemma coversStronglyRegularlyAt_iff (w_tilde : V_tilde → V_tilde → ℝ)
    (w : V → V → ℝ) (u₀ : V) :
    CoversStronglyRegularlyAt w_tilde w u₀ ↔
      ∀ x : V_tilde, ∃ π_x : V_tilde → V, IsCovering w_tilde w π_x ∧ π_x ⁻¹' {u₀} = {x} :=
  Iff.rfl

/-- A weighted graph $(\tilde{V}, \tilde{w})$ covers $(V, w)$ strongly and regularly if there
exists a distinguished vertex $u_0 \in V$ satisfying `CoversStronglyRegularlyAt w_tilde w u₀`. -/
def CoversStronglyRegularly (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) : Prop :=
  ∃ u₀ : V, CoversStronglyRegularlyAt w_tilde w u₀

lemma coversStronglyRegularly_def (w_tilde : V_tilde → V_tilde → ℝ) (w : V → V → ℝ) :
    CoversStronglyRegularly w_tilde w = ∃ u₀ : V, CoversStronglyRegularlyAt w_tilde w u₀ :=
  rfl

@[simp, grind =] lemma coversStronglyRegularly_iff (w_tilde : V_tilde → V_tilde → ℝ)
    (w : V → V → ℝ) :
    CoversStronglyRegularly w_tilde w ↔ ∃ u₀ : V, CoversStronglyRegularlyAt w_tilde w u₀ :=
  Iff.rfl

lemma CoversStronglyRegularlyAt.coversStronglyRegularly {w_tilde : V_tilde → V_tilde → ℝ}
    {w : V → V → ℝ} {u₀ : V} (h : CoversStronglyRegularlyAt w_tilde w u₀) :
    CoversStronglyRegularly w_tilde w :=
  ⟨u₀, h⟩

end StrongRegularCovering

/-! ### Automorphisms, Invariant Weights, and Quotient Weighted Graphs -/

section QuotientGraph

variable {V_tilde V : Type*}

/-- The automorphism subgroup $\mathrm{Aut}(V, w)$ of a weighted graph $(V, w)$, consisting of
permutations $\sigma$ of $V$ preserving the weight function $w(\sigma(u), \sigma(v)) = w(u, v)$. -/
def weightAutSubgroup (w : V → V → ℝ) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ u v, w (σ u) (σ v) = w u v}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ u v := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hσ, hτ]
  inv_mem' {σ} hσ u v := by
    have h := hσ (σ⁻¹ u) (σ⁻¹ v)
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using h.symm

lemma weightAutSubgroup_def (w : V → V → ℝ) :
    (weightAutSubgroup w : Set (Equiv.Perm V)) = {σ | ∀ u v, w (σ u) (σ v) = w u v} :=
  rfl

@[simp, grind =] lemma mem_weightAutSubgroup_iff {w : V → V → ℝ} {σ : Equiv.Perm V} :
    σ ∈ weightAutSubgroup w ↔ ∀ u v, w (σ u) (σ v) = w u v :=
  Iff.rfl

/-- A weight function $\tilde{w} : \tilde{V} \to \tilde{V} \to \mathbb{R}$ is $G$-invariant under
a group action of $G$ on $\tilde{V}$ if $\tilde{w}(g \cdot x, g \cdot y) = \tilde{w}(x, y)$ for
all $g \in G$ and $x, y \in \tilde{V}$. -/
def IsWeightInvariant (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) : Prop :=
  ∀ (g : G) (x y : V_tilde), w_tilde (g • x) (g • y) = w_tilde x y

lemma isWeightInvariant_def (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) :
    IsWeightInvariant G w_tilde =
      ∀ (g : G) (x y : V_tilde), w_tilde (g • x) (g • y) = w_tilde x y :=
  rfl

@[simp, grind =] lemma isWeightInvariant_iff (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) :
    IsWeightInvariant G w_tilde ↔
      ∀ (g : G) (x y : V_tilde), w_tilde (g • x) (g • y) = w_tilde x y :=
  Iff.rfl

/-- Any subgroup $H \le \mathrm{Aut}(\tilde{V}, \tilde{w})$ acts weight-invariantly on
$\tilde{V}$. -/
theorem isWeightInvariant_of_le_weightAutSubgroup {w_tilde : V_tilde → V_tilde → ℝ}
    {H : Subgroup (Equiv.Perm V_tilde)} (hH : H ≤ weightAutSubgroup w_tilde) :
    IsWeightInvariant H w_tilde :=
  fun g x y ↦ hH g.property x y

/-- Precomposing a covering $\pi : (\tilde{V}, \tilde{w}) \to (V, w)$ with the action of
$g \in G$ for a $G$-invariant weight $\tilde{w}$ yields another covering with the same scaling
function $\lambda$. -/
theorem IsCoveringWith.comp_smul {G : Type*} [Group G] [MulAction G V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ} {π : V_tilde → V} {lam : V → ℝ}
    (hcov : IsCoveringWith w_tilde w π lam) (hinv : IsWeightInvariant G w_tilde) (g : G) :
    IsCoveringWith w_tilde w (fun x ↦ π (g • x)) lam := by
  refine ⟨hcov.surjective.comp (MulAction.surjective g), hcov.lam_pos, fun u y ↦ ?_⟩
  let e : (fun x ↦ π (g • x)) ⁻¹' {u} ≃ π ⁻¹' {u} :=
    { toFun := fun z ↦ ⟨g • z.val, z.property⟩
      invFun := fun z ↦ ⟨g⁻¹ • z.val, by
        have hz : π z.val = u := z.property
        simp [hz]⟩
      left_inv := fun z ↦ Subtype.ext (inv_smul_smul g z.val)
      right_inv := fun z ↦ Subtype.ext (smul_inv_smul g z.val) }
  calc (∑' x : (fun x ↦ π (g • x)) ⁻¹' {u}, w_tilde x y)
      = ∑' x : (fun x ↦ π (g • x)) ⁻¹' {u}, w_tilde (g • x.val) (g • y) :=
        tsum_congr fun x ↦ (hinv g x.val y).symm
    _ = ∑' z : π ⁻¹' {u}, w_tilde z.val (g • y) := e.tsum_eq (fun z ↦ w_tilde z.val (g • y))
    _ = lam (π (g • y)) * w u (π (g • y)) := hcov.tsum_fiber_eq u (g • y)

/-- If a covering $\pi : (\tilde{V}, \tilde{w}) \to (V, w)$ has singleton fiber
$\pi^{-1}(\{u_0\}) = \{x_0\}$ and a group $G$ acting weight-invariantly on $(\tilde{V}, \tilde{w})$
can map every $x \in \tilde{V}$ to $x_0$, then $(\tilde{V}, \tilde{w})$ covers $(V, w)$ strongly
and regularly at $u_0$. -/
theorem coversStronglyRegularlyAt_of_singleton_of_transitive {G : Type*} [Group G]
    [MulAction G V_tilde] {w_tilde : V_tilde → V_tilde → ℝ} {w : V → V → ℝ} {π : V_tilde → V}
    {lam : V → ℝ} (hcov : IsCoveringWith w_tilde w π lam) (hinv : IsWeightInvariant G w_tilde)
    {u₀ : V} {x₀ : V_tilde} (hx₀ : π ⁻¹' {u₀} = {x₀})
    (htrans : ∀ x : V_tilde, ∃ g : G, g • x = x₀) :
    CoversStronglyRegularlyAt w_tilde w u₀ := by
  intro x
  obtain ⟨g, hgx⟩ := htrans x
  refine ⟨fun z ↦ π (g • z), (hcov.comp_smul hinv g).isCovering, ?_⟩
  ext z
  calc (z ∈ (fun z ↦ π (g • z)) ⁻¹' {u₀})
      ↔ g • z ∈ π ⁻¹' {u₀} := Iff.rfl
    _ ↔ g • z = x₀ := by rw [hx₀, Set.mem_singleton_iff]
    _ ↔ g • z = g • x := by rw [hgx]
    _ ↔ z = x := (MulAction.injective g).eq_iff
    _ ↔ z ∈ ({x} : Set V_tilde) := Set.mem_singleton_iff.symm

/-- The canonical projection from $\tilde{V}$ to the orbit space $\tilde{V} / G$. -/
def orbitQuotMk (G : Type*) [Group G] [MulAction G V_tilde] :
    V_tilde → MulAction.orbitRel.Quotient G V_tilde :=
  Quotient.mk (MulAction.orbitRel G V_tilde)

lemma orbitQuotMk_def (G : Type*) [Group G] [MulAction G V_tilde] (x : V_tilde) :
    orbitQuotMk G x = Quotient.mk (MulAction.orbitRel G V_tilde) x :=
  rfl

@[simp, grind =] lemma orbitQuotMk_smul (G : Type*) [Group G] [MulAction G V_tilde]
    (g : G) (x : V_tilde) :
    orbitQuotMk G (g • x) = orbitQuotMk G x :=
  MulAction.orbitRel.Quotient.quotient_smul_eq

/-- The fiber of `orbitQuotMk G` over the orbit of $x \in \tilde{V}$ is `MulAction.orbit G x`. -/
theorem preimage_orbitQuotMk_eq_orbit (G : Type*) [Group G] [MulAction G V_tilde] (x : V_tilde) :
    orbitQuotMk G ⁻¹' {orbitQuotMk G x} = MulAction.orbit G x := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, orbitQuotMk_def, Quotient.eq]
  rfl

/-- If every $G$-orbit in $\tilde{V}$ is finite, then every fiber of `orbitQuotMk G` is finite. -/
theorem finite_preimage_orbitQuotMk (G : Type*) [Group G] [MulAction G V_tilde]
    (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite)
    (u : MulAction.orbitRel.Quotient G V_tilde) :
    (orbitQuotMk G ⁻¹' {u}).Finite := by
  induction u using Quotient.inductionOn with
  | h x =>
    change (orbitQuotMk G ⁻¹' {orbitQuotMk G x}).Finite
    rw [preimage_orbitQuotMk_eq_orbit]
    exact horb x

/-- When all $G$-orbits in $\tilde{V}$ are finite, every fiber of `orbitQuotMk G` has strictly
positive cardinality. -/
theorem card_preimage_orbitQuotMk_pos (G : Type*) [Group G] [MulAction G V_tilde]
    (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite)
    (u : MulAction.orbitRel.Quotient G V_tilde) :
    0 < Nat.card (orbitQuotMk G ⁻¹' {u}) :=
  card_fiber_pos_of_surjective Quotient.mk_surjective (finite_preimage_orbitQuotMk G horb u)

/-- The quotient weight function on $\tilde{V} / G$ obtained by summing $\tilde{w}(x, y)$ over
$(x, y) \in \pi^{-1}(u) \times \pi^{-1}(v)$. -/
noncomputable def quotientWeight (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) (u v : MulAction.orbitRel.Quotient G V_tilde) : ℝ :=
  ∑' p : (orbitQuotMk G ⁻¹' {u}) × (orbitQuotMk G ⁻¹' {v}), w_tilde p.1 p.2

lemma quotientWeight_def (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) (u v : MulAction.orbitRel.Quotient G V_tilde) :
    quotientWeight G w_tilde u v =
      ∑' p : (orbitQuotMk G ⁻¹' {u}) × (orbitQuotMk G ⁻¹' {v}), w_tilde p.1 p.2 :=
  rfl

/-- Evaluation of `quotientWeight` as a finite double sum when both fibers are finite. -/
theorem quotientWeight_eq_sum_toFinset (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) {u v : MulAction.orbitRel.Quotient G V_tilde}
    (hu : (orbitQuotMk G ⁻¹' {u}).Finite) (hv : (orbitQuotMk G ⁻¹' {v}).Finite) :
    quotientWeight G w_tilde u v =
      ∑ x ∈ hu.toFinset, ∑ y ∈ hv.toFinset, w_tilde x y := by
  rw [quotientWeight_def]
  let eu : (orbitQuotMk G ⁻¹' {u}) ≃ ↑hu.toFinset :=
    Equiv.subtypeEquivRight fun x ↦ hu.mem_toFinset.symm
  let ev : (orbitQuotMk G ⁻¹' {v}) ≃ ↑hv.toFinset :=
    Equiv.subtypeEquivRight fun y ↦ hv.mem_toFinset.symm
  exact ((eu.prodCongr ev).tsum_eq (fun p ↦ w_tilde p.1.val p.2.val)).trans
    (by
      rw [Summable.of_finite.tsum_prod]
      simp_rw [Finset.tsum_subtype]
      exact (tsum_fintype (fun x : ↑hu.toFinset ↦ ∑ y ∈ hv.toFinset, w_tilde x y)).trans
        (Finset.sum_coe_sort hu.toFinset (fun x ↦ ∑ y ∈ hv.toFinset, w_tilde x y)))

/-- Evaluation of `quotientWeight` as a finite double sum when all $G$-orbits are finite. -/
theorem quotientWeight_eq_sum (G : Type*) [Group G] [MulAction G V_tilde]
    (w_tilde : V_tilde → V_tilde → ℝ) (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite)
    (u v : MulAction.orbitRel.Quotient G V_tilde) :
    quotientWeight G w_tilde u v =
      ∑ x ∈ (finite_preimage_orbitQuotMk G horb u).toFinset,
        ∑ y ∈ (finite_preimage_orbitQuotMk G horb v).toFinset, w_tilde x y :=
  quotientWeight_eq_sum_toFinset G w_tilde (finite_preimage_orbitQuotMk G horb u)
    (finite_preimage_orbitQuotMk G horb v)

/-- When $\tilde{w}$ is a symmetric locally summable weight and all $G$-orbits are finite, the
quotient weight `quotientWeight G w_tilde` is symmetric and locally summable on $\tilde{V} / G$. -/
theorem isSymmWeight_quotientWeight {G : Type*} [Group G] [MulAction G V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} (hw_tilde : IsSymmWeight w_tilde)
    (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite) :
    IsSymmWeight (quotientWeight G w_tilde) := by
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u ↦ ?_⟩
  · rw [quotientWeight_def]
    exact tsum_nonneg fun p ↦ hw_tilde.nonneg p.1 p.2
  · rw [quotientWeight_eq_sum G w_tilde horb u v, quotientWeight_eq_sum G w_tilde horb v u,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hw_tilde.symm x y
  · let fu := finite_preimage_orbitQuotMk G horb u
    have hfun : quotientWeight G w_tilde u =
        fun v ↦ ∑ x ∈ fu.toFinset, ∑' y : orbitQuotMk G ⁻¹' {v}, w_tilde x y := by
      ext v
      rw [quotientWeight_eq_sum G w_tilde horb u v]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      exact (tsum_subtype_eq_sum_toFinset (finite_preimage_orbitQuotMk G horb v)
        (w_tilde x)).symm
    rw [hfun]
    exact summable_sum fun x _ ↦
      ((hw_tilde.summable x).hasSum.tsum_fiberwise (orbitQuotMk G)).summable

/-- **Quotient covering theorem**: if $G$ acts on $\tilde{V}$ with finite orbits and preserves
$\tilde{w}$, then the canonical quotient map $\pi : \tilde{V} \to \tilde{V} / G$ is a covering of
weighted graphs onto $(\tilde{V} / G, \text{`quotientWeight`})$ with scaling function
$\lambda(v) = 1 / |\pi^{-1}(v)|$. -/
theorem isCoveringWith_orbitQuotMk (G : Type*) [Group G] [MulAction G V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} (hinv : IsWeightInvariant G w_tilde)
    (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite) :
    IsCoveringWith w_tilde (quotientWeight G w_tilde) (orbitQuotMk G)
      (fun v ↦ 1 / (Nat.card (orbitQuotMk G ⁻¹' {v}) : ℝ)) := by
  refine ⟨Quotient.mk_surjective, fun v ↦ ?_, fun u y ↦ ?_⟩
  · exact one_div_pos.mpr (Nat.cast_pos.mpr (card_preimage_orbitQuotMk_pos G horb v))
  · let fu := finite_preimage_orbitQuotMk G horb u
    let fv := finite_preimage_orbitQuotMk G horb (orbitQuotMk G y)
    have hconst_g : ∀ g : G,
        ∑ x ∈ fu.toFinset, w_tilde x (g • y) = ∑ x ∈ fu.toFinset, w_tilde x y := by
      intro g
      refine Finset.sum_bij (fun x _ ↦ g⁻¹ • x) ?_ ?_ ?_ ?_
      · intro x hx
        have hqx : orbitQuotMk G x = u := fu.mem_toFinset.mp hx
        exact fu.mem_toFinset.mpr (by simpa using hqx)
      · intro a _ b _ hab
        exact MulAction.injective g⁻¹ hab
      · intro z hz
        have hqz : orbitQuotMk G z = u := fu.mem_toFinset.mp hz
        refine ⟨g • z, fu.mem_toFinset.mpr (by simpa using hqz), inv_smul_smul g z⟩
      · intro x _
        rw [← hinv g (g⁻¹ • x) y, smul_inv_smul]
    have hq : quotientWeight G w_tilde u (orbitQuotMk G y) =
        (Nat.card (orbitQuotMk G ⁻¹' {orbitQuotMk G y}) : ℝ) *
          ∑ x ∈ fu.toFinset, w_tilde x y := by
      rw [quotientWeight_eq_sum_toFinset G w_tilde fu fv, Finset.sum_comm]
      have hconst : ∀ y' ∈ fv.toFinset,
          ∑ x ∈ fu.toFinset, w_tilde x y' = ∑ x ∈ fu.toFinset, w_tilde x y := by
        intro y' hy'
        have horb_y' : y' ∈ MulAction.orbit G y := by
          have hmem : y' ∈ orbitQuotMk G ⁻¹' {orbitQuotMk G y} := fv.mem_toFinset.mp hy'
          rwa [preimage_orbitQuotMk_eq_orbit] at hmem
        obtain ⟨g, rfl⟩ := horb_y'
        exact hconst_g g
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        ← Nat.card_eq_card_finite_toFinset fv]
    have hcard_ne : (Nat.card (orbitQuotMk G ⁻¹' {orbitQuotMk G y}) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_preimage_orbitQuotMk_pos G horb (orbitQuotMk G y))).ne'
    dsimp only
    rw [tsum_subtype_eq_sum_toFinset fu (fun x ↦ w_tilde x y), hq, one_div,
      inv_mul_cancel_left₀ hcard_ne]

/-- Under a weight-invariant group action with finite orbits, the canonical orbit projection
`orbitQuotMk G` is a covering onto the quotient weighted graph. -/
theorem isCovering_orbitQuotMk (G : Type*) [Group G] [MulAction G V_tilde]
    {w_tilde : V_tilde → V_tilde → ℝ} (hinv : IsWeightInvariant G w_tilde)
    (horb : ∀ x : V_tilde, (MulAction.orbit G x).Finite) :
    IsCovering w_tilde (quotientWeight G w_tilde) (orbitQuotMk G) :=
  (isCoveringWith_orbitQuotMk G hinv horb).isCovering

end QuotientGraph

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Nontrivial positive witness on $\mathbb{N}$ for `IsSymmWeight` with a nonzero self-loop,
hence separating `IsSymmWeight` from loopless `IsGraphWeight`. -/
theorem exists_isSymmWeight_nat :
    ∃ w : ℕ → ℕ → ℝ, IsSymmWeight w ∧ 0 < w 0 0 ∧ ¬ IsGraphWeight w := by
  let w : ℕ → ℕ → ℝ := fun m n ↦ if m = 0 ∧ n = 0 then 1 else 0
  have hw : IsSymmWeight w := by
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [w]; split_ifs <;> norm_num
    · dsimp only [w]; simp [and_comm]
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      dsimp only [w]; simp [hn0]
  refine ⟨w, hw, by norm_num [w], fun hg ↦ ?_⟩
  have h0 : w 0 0 = 0 := hg.diag 0
  norm_num [w] at h0

/-- Nontrivial negative witness on `Fin 2` for `IsSymmWeight`: an asymmetric weight function. -/
theorem exists_not_isSymmWeight_fin2 : ∃ w : Fin 2 → Fin 2 → ℝ, ¬ IsSymmWeight w := by
  refine ⟨fun u v ↦ if u = 0 ∧ v = 1 then 1 else 0, fun hw ↦ ?_⟩
  have h := hw.symm 0 1
  norm_num at h

/-- Nontrivial positive witness on `Fin 2` for `IsRegularWeight` with degree $2$. -/
theorem exists_isRegularWeight_fin2 : ∃ w : Fin 2 → Fin 2 → ℝ, IsRegularWeight w 2 := by
  refine ⟨fun _ _ ↦ 1, isSymmWeight_of_finite (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl),
    fun u ↦ ?_⟩
  rw [weightedDegree_def, tsum_fintype]
  norm_num

/-- Nontrivial negative witness on `Fin 2` for `IsRegularWeight`: a non-regular symmetric weight
with degrees $3$ and $2$. -/
theorem exists_not_isRegularWeight_fin2 :
    ∃ w : Fin 2 → Fin 2 → ℝ, IsSymmWeight w ∧ ∀ k : ℝ, ¬ IsRegularWeight w k := by
  let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 0 then 2 else 1
  have hw : IsSymmWeight w := by
    refine isSymmWeight_of_finite (fun u v ↦ ?_) (fun u v ↦ ?_)
    · dsimp only [w]; split_ifs <;> norm_num
    · dsimp only [w]; simp [and_comm]
  refine ⟨w, hw, fun k hk ↦ ?_⟩
  have h0 : weightedDegree w 0 = k := hk.weightedDegree_eq 0
  have h1 : weightedDegree w 1 = k := hk.weightedDegree_eq 1
  rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two] at h0 h1
  norm_num [w] at h0 h1
  linarith

/-- Nontrivial positive witness on `Fin 2` for `IsCovering` via the transposition swap. -/
theorem exists_isCovering_fin2 :
    ∃ (w_tilde w : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → Fin 2),
      IsSymmWeight w_tilde ∧ IsSymmWeight w ∧ IsCovering w_tilde w π := by
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hw : IsSymmWeight w := isSymmWeight_of_finite (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
  exact ⟨w, w, Equiv.swap (0 : Fin 2) 1, hw, hw,
    isCovering_of_equiv (Equiv.swap (0 : Fin 2) 1) (fun _ _ ↦ rfl)⟩

/-- Nontrivial negative witness on `Fin 2` for `IsCovering`: two connected symmetric weighted
graphs (one with degrees $3, 2$ and one $2$-regular) admitting no covering map. -/
theorem exists_not_isCovering_fin2 :
    ∃ w_tilde w : Fin 2 → Fin 2 → ℝ,
      IsSymmWeight w_tilde ∧ IsSymmWeight w ∧ ∀ π : Fin 2 → Fin 2, ¬ IsCovering w_tilde w π := by
  let w_tilde : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = 0 ∧ v = 0 then 2 else 1
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  have hw_tilde : IsSymmWeight w_tilde := by
    refine isSymmWeight_of_finite (fun u v ↦ ?_) (fun u v ↦ ?_)
    · dsimp only [w_tilde]; split_ifs <;> norm_num
    · dsimp only [w_tilde]; simp [and_comm]
  have hw : IsSymmWeight w := isSymmWeight_of_finite (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
  have hc : (loopFreeSupportGraph w hw).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable ⟨huv, zero_lt_one⟩
  refine ⟨w_tilde, w, hw_tilde, hw, fun π ⟨lam, hcov⟩ ↦ ?_⟩
  have hinj : Function.Injective π := Finite.injective_iff_surjective.mpr hcov.surjective
  have hcard : ∀ v : Fin 2, Nat.card (π ⁻¹' {v}) = 1 := by
    intro v
    obtain ⟨x, rfl⟩ := hcov.surjective v
    have hset : π ⁻¹' {π x} = {x} := by ext z; simp [hinj.eq_iff]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hlam : lam (π 0) = lam (π 1) := by
    have heq := card_fiber_mul_lam_eq_of_connected hw_tilde hw hcov hc
      (fun v ↦ Set.toFinite _) (π 0) (π 1)
    simpa [hcard] using heq
  have hd0 : weightedDegree w_tilde 0 = 3 := by
    rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
    norm_num [w_tilde]
  have hd1 : weightedDegree w_tilde 1 = 2 := by
    rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
    norm_num [w_tilde]
  have hdw : ∀ v : Fin 2, weightedDegree w v = 2 := by
    intro v
    rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
    norm_num [w]
  have heq0 := weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov 0
  have heq1 := weightedDegree_eq_of_isCoveringWith hw_tilde hw hcov 1
  rw [hd0, hdw, hlam] at heq0
  rw [hd1, hdw] at heq1
  linarith

/-- Nontrivial positive witness on `Fin 2` for `CoversStronglyRegularly`. -/
theorem exists_coversStronglyRegularly_fin2 :
    ∃ w_tilde w : Fin 2 → Fin 2 → ℝ,
      IsSymmWeight w_tilde ∧ IsSymmWeight w ∧ CoversStronglyRegularly w_tilde w := by
  let w : Fin 2 → Fin 2 → ℝ := fun u v ↦ if u = v then 0 else 1
  have hw : IsSymmWeight w := by
    refine isSymmWeight_of_finite (fun u v ↦ ?_) (fun u v ↦ ?_)
    · dsimp only [w]; split_ifs <;> norm_num
    · dsimp only [w]; simp [eq_comm]
  have hcov : IsCoveringWith w w id (fun _ ↦ 1) := isCoveringWith_id w
  have hinv : IsWeightInvariant (Equiv.Perm (Fin 2)) w := by
    intro σ a b
    change w (σ a) (σ b) = w a b
    dsimp only [w]
    simp [σ.injective.eq_iff]
  have h0 : (id : Fin 2 → Fin 2) ⁻¹' {0} = {0} := by ext z; simp
  refine ⟨w, w, hw, hw, ⟨0, coversStronglyRegularlyAt_of_singleton_of_transitive
    hcov hinv h0 (fun x ↦ ⟨Equiv.swap x 0, Equiv.swap_apply_left x 0⟩)⟩⟩

/-- Nontrivial negative witness on `Fin 2` for `CoversStronglyRegularly`. -/
theorem exists_not_coversStronglyRegularly_fin2 :
    ∃ w_tilde w : Fin 2 → Fin 2 → ℝ,
      IsSymmWeight w_tilde ∧ IsSymmWeight w ∧ ¬ CoversStronglyRegularly w_tilde w := by
  obtain ⟨w_tilde, w, hw_tilde, hw, hnot⟩ := exists_not_isCovering_fin2
  refine ⟨w_tilde, w, hw_tilde, hw, ?_⟩
  rintro ⟨u₀, hu₀⟩
  obtain ⟨π, hcov, -⟩ := hu₀ 0
  exact hnot π hcov

end Witnesses

end WeightedGraph
