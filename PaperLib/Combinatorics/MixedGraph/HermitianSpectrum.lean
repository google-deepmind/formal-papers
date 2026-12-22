module

public import PaperLib.Combinatorics.MixedGraph.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Multiplicative Walk Cohomology, Hermitian Adjacency Matrices, and Monostore Spectra

This module develops multiplicative walk cohomology on simple graphs and the complex spectral theory
of mixed graphs via $\alpha$-Hermitian adjacency matrices $H_\alpha(X)$ ($\alpha \in \mathbb{C}$):

1. **Multiplicative walk cohomology (`SimpleGraph`)**: `SimpleGraph.walkProd`, reversal laws, cycle
   reduction, rooted/componentwise potentials, and unit-potential coboundary converse.
2. **Unitary diagonal gauge conjugation (`Matrix`, `SimpleGraph`)**: unitarity of unimodular
   `Matrix.diagonal s` and invariance of `charpoly`, `spectrum ℂ`, `IsHermitian`, eigenvalues, and
   closed-walk entry products.
3. **$\alpha$-Hermitian adjacency matrices, moments, and symmetries (`MixedGraph`)**:
   `MixedGraph.hermitianAdjMatrix`, `MixedGraph.hermitianEigenvalues₀`, algebraic-multiplicity
   spectrum `MixedGraph.alphaSpectrum`, trace moments, symmetries, `MixedGraph.walkWeight`, and
   `MixedGraph.IsMonostore`.
4. **Abudayah–Alomari–Sander monostore cospectrality**: closed-walk characterization, unitary
   diagonal gauge cospectrality, global gauge characterization, and mixed-forest spectra.

## Main declarations

- `SimpleGraph.walkProd`, `SimpleGraph.forall_walk_walkProd_eq_one_iff_forall_isCycle`,
  `SimpleGraph.Connected.exists_walkProd_potential`,
  `SimpleGraph.exists_walkProd_potential_of_forall_isCycle`,
  `SimpleGraph.walkProd_eq_one_of_unit_potential`,
  `SimpleGraph.walkProd_conjTranspose_diagonal_mul_mul_diagonal_closed`
- `Matrix.conjTranspose_diagonal_mul_diagonal`, `Matrix.diagonal_mul_conjTranspose_diagonal`,
  `Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply`,
  `Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal`,
  `Matrix.spectrum_conjTranspose_diagonal_mul_mul_diagonal`,
  `Matrix.IsHermitian.conjTranspose_diagonal_mul_mul_diagonal`,
  `Matrix.IsHermitian.eigenvalues₀_conjTranspose_diagonal_mul_mul_diagonal`,
  `Matrix.IsHermitian.eigenvalues_conjTranspose_diagonal_mul_mul_diagonal`
- `MixedGraph.hermitianAdjMatrix`, `MixedGraph.isHermitian_hermitianAdjMatrix`,
  `MixedGraph.hermitianEigenvalues₀`, `MixedGraph.alphaSpectrum`, `MixedGraph.card_alphaSpectrum`,
  `MixedGraph.roots_charpoly_hermitianAdjMatrix_eq_map_alphaSpectrum`,
  `MixedGraph.mem_alphaSpectrum_iff_mem_spectrum`, `MixedGraph.sum_hermitianEigenvalues₀`,
  `MixedGraph.trace_sq_hermitianAdjMatrix`,
  `MixedGraph.sum_sq_hermitianEigenvalues₀_of_norm_eq_one`,
  `MixedGraph.trace_cube_hermitianAdjMatrix`, `MixedGraph.sum_cube_hermitianEigenvalues₀`,
  `MixedGraph.Iso.charpoly_hermitianAdjMatrix_eq`, `MixedGraph.Iso.hermitianEigenvalues₀_eq`,
  `MixedGraph.Iso.alphaSpectrum_eq`, `MixedGraph.walkWeight`, `MixedGraph.IsMonostore`,
  `MixedGraph.IsMonostore.exists_unitary_diagonal_conj_adjMatrix`,
  `MixedGraph.IsMonostore.hermitianEigenvalues₀_eq`, `MixedGraph.IsMonostore.alphaSpectrum_eq`,
  `MixedGraph.IsMonostore.alphaSpectrum_eq_ofSimpleGraph`,
  `MixedGraph.isMonostore_iff_exists_unitary_diagonal_conj_adjMatrix`,
  `MixedGraph.hermitianEigenvalues₀_of_isAcyclic`, `MixedGraph.alphaSpectrum_of_isAcyclic`

## References

* Omar Alomari, Mohammad Abudayah, Manal Ghanem, *The $\gamma$-Signless Laplacian Adjacency
  Matrix of Mixed Graphs*, arXiv:2205.12359 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### 1. Multiplicative Walk Cohomology on Simple Graphs -/

namespace SimpleGraph

section WalkProd
variable {V M : Type*} [Monoid M]
/-- Ordered product `w v₀ v₁ * ⋯ * w v_{ℓ-1} v_ℓ` of edge weights along a walk in `G`. -/
def walkProd (G : SimpleGraph V) (w : V → V → M) : ∀ {u v : V}, G.Walk u v → M
  | _, _, .nil => 1
  | _, _, @Walk.cons _ _ u y _ _ p => w u y * G.walkProd w p

/-- The walk product of `.nil` is `1`. -/
@[simp] theorem walkProd_nil (G : SimpleGraph V) (w : V → V → M) (u : V) :
    G.walkProd w (.nil : G.Walk u u) = 1 := rfl

/-- Consing `(u, v)` onto a walk left-multiplies its walk product by `w u v`. -/
@[simp] theorem walkProd_cons (G : SimpleGraph V) (w : V → V → M) {u v x : V}
    (h : G.Adj u v) (p : G.Walk v x) : G.walkProd w (.cons h p) = w u v * G.walkProd w p := rfl

private lemma walkProd_copy (G : SimpleGraph V) (w : V → V → M) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    G.walkProd w (p.copy hu hv) = G.walkProd w p := by subst hu hv; rfl

/-- Walk products are multiplicative under `Walk.append`. -/
@[simp] theorem walkProd_append (G : SimpleGraph V) (w : V → V → M) {u v x : V}
    (p : G.Walk u v) (q : G.Walk v x) :
    G.walkProd w (p.append q) = G.walkProd w p * G.walkProd w q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, mul_assoc]

/-- **Coboundary converse for multiplicative walk cohomology**: if a unit-valued potential
`s : V → Mˣ` satisfies `(s v : M) = (s u : M) * w u v` on every edge of `G`, then every closed
walk in `G` has walk product `1`. -/
theorem walkProd_eq_one_of_unit_potential {G : SimpleGraph V} {w : V → V → M} {s : V → Mˣ}
    (hs : ∀ ⦃u v : V⦄, G.Adj u v → (s v : M) = (s u : M) * w u v) :
    ∀ ⦃u : V⦄ (p : G.Walk u u), G.walkProd w p = 1 := by
  have hwalk : ∀ ⦃u v : V⦄ (p : G.Walk u v), (s v : M) = (s u : M) * G.walkProd w p := by
    intro u v p; induction p with
    | nil => exact (mul_one _).symm
    | cons hadj _ ih => rw [walkProd_cons, ih, hs hadj, mul_assoc]
  intro u p
  calc G.walkProd w p = (↑(s u)⁻¹ * (s u : M)) * G.walkProd w p := by rw [Units.inv_mul, one_mul]
    _ = ↑(s u)⁻¹ * ((s u : M) * G.walkProd w p) := mul_assoc _ _ _
    _ = ↑(s u)⁻¹ * (s u : M) := by rw [← hwalk p]
    _ = 1 := Units.inv_mul (s u)
end WalkProd

section ReciprocalWalkCohomology
variable {V M : Type*} [Monoid M] {G : SimpleGraph V} {w : V → V → M}
/-- Under reciprocal edge weights `w u v * w v u = 1`, `walkProd w p * walkProd w p.reverse = 1`. -/
theorem walkProd_mul_walkProd_reverse (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1)
    {u v : V} (p : G.Walk u v) : G.walkProd w p * G.walkProd w p.reverse = 1 := by
  induction p with
  | nil => simp
  | @cons u y _ h q ih =>
    rw [walkProd_cons, Walk.reverse_cons, walkProd_append, walkProd_cons, walkProd_nil, mul_one]
    calc (w u y * G.walkProd w q) * (G.walkProd w q.reverse * w y u)
        = w u y * (G.walkProd w q * G.walkProd w q.reverse) * w y u := by simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, hw h]

/-- Under reciprocal edge weights `w u v * w v u = 1`, `walkProd w p.reverse * walkProd w p = 1`. -/
theorem walkProd_reverse_mul_walkProd (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1)
    {u v : V} (p : G.Walk u v) : G.walkProd w p.reverse * G.walkProd w p = 1 := by
  simpa using walkProd_mul_walkProd_reverse hw p.reverse

/-- Under reciprocal edge weights on `G`, every `G.walkProd w p` is a unit in `M`. -/
theorem isUnit_walkProd (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1) {u v : V}
    (p : G.Walk u v) : IsUnit (G.walkProd w p) :=
  ⟨⟨G.walkProd w p, G.walkProd w p.reverse,
    walkProd_mul_walkProd_reverse hw p, walkProd_reverse_mul_walkProd hw p⟩, rfl⟩

/-- **Cycle reduction for multiplicative walk cohomology**: under `w u v * w v u = 1`, every closed
walk in `G` has walk product `1` if and only if every simple cycle in `G` has walk product `1`. -/
theorem forall_walk_walkProd_eq_one_iff_forall_isCycle
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1) :
    (∀ ⦃u : V⦄ (p : G.Walk u u), G.walkProd w p = 1) ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.walkProd w c = 1 := by
  refine ⟨fun h _ c _ ↦ h c, fun hcyc ↦ ?_⟩
  classical
  have hsplit_aux : ∀ {a b : V} (q : G.Walk a b), ¬ q.support.Nodup →
      ∃ v₀, ∃ (q₁ : G.Walk a v₀) (q₂ : G.Walk v₀ v₀) (q₃ : G.Walk v₀ b),
        0 < q₂.length ∧ q = q₁.append (q₂.append q₃) := by
    intro a b q hq; induction q with
    | nil => simp at hq
    | @cons x _ _ hxy r ihr =>
      rw [Walk.support_cons, List.nodup_cons] at hq
      by_cases hxr : x ∈ r.support
      · refine ⟨x, .nil, .cons hxy (r.takeUntil x hxr), r.dropUntil x hxr, by simp, ?_⟩
        simp only [Walk.nil_append, Walk.cons_append]
        exact congrArg (Walk.cons hxy) (r.take_spec hxr).symm
      · obtain ⟨v₀, r₁, r₂, r₃, hr₂, hr⟩ := ihr fun hr ↦ hq ⟨hxr, hr⟩
        exact ⟨v₀, .cons hxy r₁, r₂, r₃, hr₂, by rw [hr]; simp⟩
  suffices ∀ n, ∀ ⦃u : V⦄ (p : G.Walk u u), p.length = n → G.walkProd w p = 1 from
    fun _ p ↦ this p.length p rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p hlen
    rcases p with _ | @⟨_, x, _, h₁, p₁⟩; · rfl
    rcases p₁ with _ | @⟨_, y, _, h₂, p₂⟩; · exact (G.loopless.irrefl u h₁).elim
    rcases p₂ with _ | @⟨_, z, _, h₃, p₃⟩; · simp [hw h₁]
    let q : G.Walk x u := .cons h₂ (.cons h₃ p₃)
    by_cases hnodup : q.support.Nodup
    · exact hcyc (Walk.cons h₁ q) (Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa using (Walk.isPath_def q).mpr hnodup, by simp [q]⟩)
    · obtain ⟨v₀, q₁, q₂, q₃, hq₂pos, hqeq⟩ := hsplit_aux q hnodup
      let p' : G.Walk u u := .cons h₁ (q₁.append q₃)
      have hsum : p'.length + q₂.length = n := by
        rw [← hlen]; change p'.length + q₂.length = (Walk.cons h₁ q).length
        rw [hqeq]; simp only [p', Walk.length_cons, Walk.length_append]; omega
      have hp'pos : 0 < p'.length := by simp [p']
      have hq₂one : G.walkProd w q₂ = 1 := ih q₂.length (by omega) q₂ rfl
      have hp'one : G.walkProd w p' = 1 := ih p'.length (by omega) p' rfl
      change G.walkProd w (Walk.cons h₁ q) = 1
      rw [hqeq, walkProd_cons, walkProd_append, walkProd_append, hq₂one, one_mul,
        ← walkProd_append, ← walkProd_cons]; exact hp'one

/-- Walk-independence of `walkProd` when all closed walks have product `1`. -/
theorem walkProd_eq_of_forall_closed_walk (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1)
    (hclosed : ∀ ⦃u : V⦄ (p : G.Walk u u), G.walkProd w p = 1) {u v : V} (p₁ p₂ : G.Walk u v) :
    G.walkProd w p₁ = G.walkProd w p₂ := by
  have hloop : G.walkProd w p₁ * G.walkProd w p₂.reverse = 1 := by
    rw [← walkProd_append]; exact hclosed (p₁.append p₂.reverse)
  calc G.walkProd w p₁ = G.walkProd w p₁ * (G.walkProd w p₂.reverse * G.walkProd w p₂) := by
          rw [walkProd_reverse_mul_walkProd hw p₂, mul_one]
    _ = (G.walkProd w p₁ * G.walkProd w p₂.reverse) * G.walkProd w p₂ := (mul_assoc _ _ _).symm
    _ = G.walkProd w p₂ := by rw [hloop, one_mul]

/-- **Rooted multiplicative potential on connected simple graphs**: if `G` is connected, `w` has
reciprocal edge weights, and every simple cycle has walk product `1`, then any root `r : V` yields
`s : V → M` with `s r = 1`, walk-inverse identity, and coboundary law `s v = s u * w u v`. -/
theorem Connected.exists_walkProd_potential (hconn : G.Connected)
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1)
    (hcyc : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.walkProd w c = 1) (r : V) :
    ∃ s : V → M, s r = 1 ∧ (∀ v, s v * G.walkProd w (hconn.preconnected v r).some = 1) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → s v = s u * w u v) := by
  have hclosed := (forall_walk_walkProd_eq_one_iff_forall_isCycle hw).mpr hcyc
  refine ⟨fun v ↦ G.walkProd w (hconn.preconnected r v).some,
    walkProd_eq_of_forall_closed_walk hw hclosed _ .nil,
    fun v ↦ by rw [← walkProd_append]; exact hclosed _, fun u v huv ↦ ?_⟩
  have heq := walkProd_eq_of_forall_closed_walk hw hclosed (hconn.preconnected r v).some
    ((hconn.preconnected r u).some.append (.cons huv .nil))
  rwa [walkProd_append, walkProd_cons, walkProd_nil, mul_one] at heq

/-- **Componentwise multiplicative potential on arbitrary simple graphs**: if `w` has reciprocal
edge weights and every simple cycle has walk product `1`, then there exists `s : V → M` realized by
walks in `G` satisfying `s v = s u * w u v` on every edge. -/
theorem exists_walkProd_potential_of_forall_isCycle
    (hw : ∀ ⦃u v : V⦄, G.Adj u v → w u v * w v u = 1)
    (hcyc : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.walkProd w c = 1) :
    ∃ s : V → M, (∀ v, ∃ (r : V) (p : G.Walk r v), s v = G.walkProd w p) ∧
      (∀ ⦃u v : V⦄, G.Adj u v → s v = s u * w u v) := by
  have hclosed := (forall_walk_walkProd_eq_one_iff_forall_isCycle hw).mpr hcyc
  let rep : G.ConnectedComponent → V := fun c ↦ c.exists_rep.choose
  have hrep : ∀ v : V, G.Reachable (rep (G.connectedComponentMk v)) v := fun v ↦
    ConnectedComponent.eq.mp (G.connectedComponentMk v).exists_rep.choose_spec
  refine ⟨fun v ↦ G.walkProd w (hrep v).some, fun v ↦ ⟨_, (hrep v).some, rfl⟩, fun u v huv ↦ ?_⟩
  have hroot : rep (G.connectedComponentMk v) = rep (G.connectedComponentMk u) :=
    congrArg rep (ConnectedComponent.sound huv.reachable).symm
  have heq := walkProd_eq_of_forall_closed_walk hw hclosed ((hrep v).some.copy hroot rfl)
    ((hrep u).some.append (.cons huv .nil))
  rwa [walkProd_copy, walkProd_append, walkProd_cons, walkProd_nil, mul_one] at heq
end ReciprocalWalkCohomology
end SimpleGraph

/-! ### 2. Unitary Diagonal Gauge Conjugation Helpers -/

namespace Matrix
section UnitaryDiagonal
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

/-- Unitary relation `(diagonal s)ᴴ * diagonal s = 1` for unimodular `s : V → ℂ`. -/
theorem conjTranspose_diagonal_mul_diagonal {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1) :
    (diagonal s)ᴴ * diagonal s = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]; ext u v; by_cases huv : u = v
  · subst huv; simpa using star_mul_self_of_norm_eq_one (hs u)
  · simp [huv]

/-- Unitary relation `diagonal s * (diagonal s)ᴴ = 1` for unimodular `s : V → ℂ`. -/
theorem diagonal_mul_conjTranspose_diagonal {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1) :
    diagonal s * (diagonal s)ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]; ext u v; by_cases huv : u = v
  · subst huv; simpa using mul_star_self_of_norm_eq_one (hs u)
  · simp [huv]

/-- Entrywise evaluation of `((diagonal s)ᴴ * B * diagonal s) u v`. -/
theorem conjTranspose_diagonal_mul_mul_diagonal_apply (s : V → ℂ) (B : Matrix V V ℂ)
    (u v : V) : ((diagonal s)ᴴ * B * diagonal s) u v = star (s u) * B u v * s v := by
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]

/-- Unitary diagonal conjugation preserves `Matrix.charpoly`. -/
theorem charpoly_conjTranspose_diagonal_mul_mul_diagonal {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1)
    (B : Matrix V V ℂ) : ((diagonal s)ᴴ * B * diagonal s).charpoly = B.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, diagonal_mul_conjTranspose_diagonal hs, Matrix.one_mul]

/-- Unitary diagonal conjugation preserves `spectrum ℂ`. -/
theorem spectrum_conjTranspose_diagonal_mul_mul_diagonal {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1)
    (B : Matrix V V ℂ) : spectrum ℂ ((diagonal s)ᴴ * B * diagonal s) = spectrum ℂ B := by
  ext z; simp only [mem_spectrum_iff_isRoot_charpoly,
    charpoly_conjTranspose_diagonal_mul_mul_diagonal hs]

/-- Diagonal star-conjugation preserves `Matrix.IsHermitian`. -/
theorem IsHermitian.conjTranspose_diagonal_mul_mul_diagonal {B : Matrix V V ℂ}
    (hB : B.IsHermitian) (s : V → ℂ) : ((diagonal s)ᴴ * B * diagonal s).IsHermitian :=
  isHermitian_conjTranspose_mul_mul (diagonal s) hB

/-- Unitary diagonal conjugation preserves sorted eigenvalues `eigenvalues₀`. -/
theorem IsHermitian.eigenvalues₀_conjTranspose_diagonal_mul_mul_diagonal {B : Matrix V V ℂ}
    (hB : B.IsHermitian) {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1) :
    (hB.conjTranspose_diagonal_mul_mul_diagonal s).eigenvalues₀ = hB.eigenvalues₀ := by
  rw [← List.ofFn_inj, ← sort_roots_charpoly_eq_eigenvalues₀,
    ← sort_roots_charpoly_eq_eigenvalues₀, charpoly_conjTranspose_diagonal_mul_mul_diagonal hs]

/-- Unitary diagonal conjugation preserves indexed eigenvalues `eigenvalues`. -/
theorem IsHermitian.eigenvalues_conjTranspose_diagonal_mul_mul_diagonal {B : Matrix V V ℂ}
    (hB : B.IsHermitian) {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1) :
    (hB.conjTranspose_diagonal_mul_mul_diagonal s).eigenvalues = hB.eigenvalues :=
  (eigenvalues_eq_eigenvalues_iff _ _).mpr (charpoly_conjTranspose_diagonal_mul_mul_diagonal hs B)
end UnitaryDiagonal
end Matrix

namespace SimpleGraph
section UnitaryDiagonalWalk
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Along any walk `W : G.Walk u v`, conjugating `B` by a unimodular diagonal matrix `diagonal s`
multiplies the entry walk product by `star (s u)` on the left and `s v` on the right. -/
theorem walkProd_conjTranspose_diagonal_mul_mul_diagonal {G : SimpleGraph V} {s : V → ℂ}
    (hs : ∀ v, ‖s v‖ = 1) (B : Matrix V V ℂ) {u v : V} (W : G.Walk u v) :
    G.walkProd (fun a b ↦ ((Matrix.diagonal s)ᴴ * B * Matrix.diagonal s) a b) W =
      star (s u) * G.walkProd (fun a b ↦ B a b) W * s v := by
  have hstar : ∀ x : V, star (s x) * s x = 1 := fun x ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hs x, Complex.ofReal_one, one_pow]
  have hmul : ∀ x : V, s x * star (s x) = 1 := fun x ↦ by rw [mul_comm, hstar x]
  induction W with
  | @nil u => rw [walkProd_nil, walkProd_nil, mul_one, hstar u]
  | @cons a b c _ W' ih =>
    rw [walkProd_cons, walkProd_cons, Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, ih]
    calc star (s a) * B a b * s b * (star (s b) * G.walkProd (fun x y ↦ B x y) W' * s c)
        = star (s a) * B a b * (s b * star (s b)) * G.walkProd (fun x y ↦ B x y) W' * s c := by
          ring
      _ = star (s a) * (B a b * G.walkProd (fun x y ↦ B x y) W') * s c := by rw [hmul b]; ring

/-- Unitary diagonal conjugation preserves entry walk products along all closed walks in `G`. -/
theorem walkProd_conjTranspose_diagonal_mul_mul_diagonal_closed {G : SimpleGraph V} {s : V → ℂ}
    (hs : ∀ v, ‖s v‖ = 1) (B : Matrix V V ℂ) {u : V} (W : G.Walk u u) :
    G.walkProd (fun a b ↦ ((Matrix.diagonal s)ᴴ * B * Matrix.diagonal s) a b) W =
      G.walkProd (fun a b ↦ B a b) W := by
  have hstar : star (s u) * s u = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', hs u, Complex.ofReal_one, one_pow]
  rw [walkProd_conjTranspose_diagonal_mul_mul_diagonal hs B W]
  calc star (s u) * G.walkProd (fun a b ↦ B a b) W * s u
      = (star (s u) * s u) * G.walkProd (fun a b ↦ B a b) W := by ring
    _ = G.walkProd (fun a b ↦ B a b) W := by rw [hstar, one_mul]
end UnitaryDiagonalWalk
end SimpleGraph

/-! ### 3. $\alpha$-Hermitian Adjacency Matrices, Spectral Moments, and Monostore Graphs -/

namespace MixedGraph
private lemma star_mul_self_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

private lemma mul_star_self_unit {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj', hz, Complex.ofReal_one, one_pow]

section HermitianAdjMatrix
variable {V : Type*}
section ExplicitX
variable (X : MixedGraph V) (α : ℂ) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
/-- The $\alpha$-Hermitian adjacency matrix $H_\alpha(X) \in M_V(\mathbb{C})$ assigning `1` to
digons, `α` to forward arcs, `star α` to backward arcs, and `0` to non-edges. -/
noncomputable def hermitianAdjMatrix : Matrix V V ℂ :=
  Matrix.of fun u v ↦
    if X.digon.Adj u v then 1 else if X.arc u v then α else if X.arc v u then star α else 0

/-- Definitional unfolding of `MixedGraph.hermitianAdjMatrix`. -/
lemma hermitianAdjMatrix_def : X.hermitianAdjMatrix α = Matrix.of fun u v ↦
    if X.digon.Adj u v then 1 else if X.arc u v then α else if X.arc v u then star α else 0 := rfl

/-- Entrywise evaluation of `X.hermitianAdjMatrix α`. -/
@[simp] theorem hermitianAdjMatrix_apply (u v : V) : X.hermitianAdjMatrix α u v =
    if X.digon.Adj u v then 1 else if X.arc u v then α else if X.arc v u then star α else 0 := rfl

/-- Every diagonal entry of `X.hermitianAdjMatrix α` is `0`. -/
theorem hermitianAdjMatrix_diag (v : V) : X.hermitianAdjMatrix α v v = 0 := by simp

/-- At `α = 1`, `X.hermitianAdjMatrix 1` equals `X.underlyingGraph.adjMatrix ℂ`. -/
theorem hermitianAdjMatrix_one : X.hermitianAdjMatrix 1 = X.underlyingGraph.adjMatrix ℂ := by
  ext u v; simp only [hermitianAdjMatrix_apply, star_one, SimpleGraph.adjMatrix_apply,
    underlyingGraph_adj]
  by_cases hd : X.digon.Adj u v <;> by_cases ha : X.arc u v <;> by_cases ha' : X.arc v u <;>
    simp [hd, ha, ha']

/-- Reversing all arcs of `X` replaces `α` by `star α` in `hermitianAdjMatrix`. -/
theorem hermitianAdjMatrix_reverse :
    X.reverse.hermitianAdjMatrix α = X.hermitianAdjMatrix (star α) := by
  ext u v; simp only [hermitianAdjMatrix_apply, reverse_digon, reverse_arc, star_star]
  by_cases hd : X.digon.Adj u v; · simp [hd]
  by_cases ha : X.arc u v <;> simp_all [X.arc_asymm]

/-- Reversing all arcs of `X` transposes `X.hermitianAdjMatrix α`. -/
theorem hermitianAdjMatrix_reverse_eq_transpose :
    X.reverse.hermitianAdjMatrix α = (X.hermitianAdjMatrix α)ᵀ := by
  ext u v; simp only [hermitianAdjMatrix_apply, reverse_digon, reverse_arc, Matrix.transpose_apply]
  by_cases hd : X.digon.Adj u v; · simp [hd, hd.symm]
  have hd' : ¬ X.digon.Adj v u := fun h ↦ hd h.symm; simp [hd, hd']

/-- Replacing `α` by `star α` transposes `X.hermitianAdjMatrix α`. -/
theorem hermitianAdjMatrix_star : X.hermitianAdjMatrix (star α) = (X.hermitianAdjMatrix α)ᵀ := by
  rw [← hermitianAdjMatrix_reverse, hermitianAdjMatrix_reverse_eq_transpose]

/-- **Unconditional Hermiticity**: `X.hermitianAdjMatrix α` is Hermitian for every `α : ℂ`. -/
theorem isHermitian_hermitianAdjMatrix : (X.hermitianAdjMatrix α).IsHermitian := by
  ext u v; simp only [Matrix.conjTranspose_apply, hermitianAdjMatrix_apply]
  by_cases hd : X.digon.Adj u v; · simp [hd, hd.symm]
  have hd' : ¬ X.digon.Adj v u := fun h ↦ hd h.symm
  by_cases ha : X.arc u v; · simp [hd, hd', ha, X.arc_asymm ha]
  by_cases ha' : X.arc v u <;> simp [hd, hd', ha, ha']

/-- Entrywise complex conjugation of `X.hermitianAdjMatrix α` yields
`X.hermitianAdjMatrix (star α)`. -/
theorem hermitianAdjMatrix_map_star :
    (X.hermitianAdjMatrix α).map star = X.hermitianAdjMatrix (star α) := by
  rw [hermitianAdjMatrix_star]
  ext u v; exact (X.isHermitian_hermitianAdjMatrix α).apply v u

private lemma hermitianAdjMatrix_symm (u v : V) :
    X.hermitianAdjMatrix α v u = star (X.hermitianAdjMatrix α u v) :=
  ((X.isHermitian_hermitianAdjMatrix α).apply v u).symm

private lemma norm_sq_hermitianAdjMatrix_apply (u v : V) :
    ‖X.hermitianAdjMatrix α u v‖ ^ 2 = (if X.digon.Adj u v then (1 : ℝ) else 0) +
      (if X.arc u v then ‖α‖ ^ 2 else 0) + (if X.arc v u then ‖α‖ ^ 2 else 0) := by
  by_cases hd : X.digon.Adj u v; · simp [hd, X.disjoint_digon_arc hd, X.disjoint_digon_arc_symm hd]
  by_cases ha : X.arc u v; · simp [hd, ha, X.arc_asymm ha]
  by_cases ha' : X.arc v u <;> simp [hd, ha, ha']
end ExplicitX

section ImplicitX
variable {X : MixedGraph V} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
/-- Digon entries of `X.hermitianAdjMatrix α` equal `1`. -/
theorem hermitianAdjMatrix_of_digon (α : ℂ) {u v : V} (h : X.digon.Adj u v) :
    X.hermitianAdjMatrix α u v = 1 := by simp [h]

/-- Forward arc entries of `X.hermitianAdjMatrix α` equal `α`. -/
theorem hermitianAdjMatrix_of_arc (α : ℂ) {u v : V} (h : X.arc u v) :
    X.hermitianAdjMatrix α u v = α := by simp [X.not_digon_of_arc h, h]

/-- Backward arc entries of `X.hermitianAdjMatrix α` equal `star α`. -/
theorem hermitianAdjMatrix_of_arc_symm (α : ℂ) {u v : V} (h : X.arc v u) :
    X.hermitianAdjMatrix α u v = star α := by simp [X.not_digon_of_arc_symm h, X.arc_asymm h, h]

/-- Non-edge entries of `X.hermitianAdjMatrix α` equal `0`. -/
theorem hermitianAdjMatrix_of_not_adj (α : ℂ) {u v : V} (h : ¬ X.underlyingGraph.Adj u v) :
    X.hermitianAdjMatrix α u v = 0 := by
  rw [underlyingGraph_adj] at h; push Not at h; simp [h.1, h.2.1, h.2.2]

/-- When `‖α‖ = 1`, every edge of `X.underlyingGraph` has unit-modulus entry in `H_α(X)`. -/
theorem norm_hermitianAdjMatrix_apply_of_adj {α : ℂ} (hα : ‖α‖ = 1) {u v : V}
    (h : X.underlyingGraph.Adj u v) : ‖X.hermitianAdjMatrix α u v‖ = 1 := by
  rcases h with hd | ha | ha'
  · rw [X.hermitianAdjMatrix_of_digon α hd, norm_one]
  · rw [X.hermitianAdjMatrix_of_arc α ha, hα]
  · rw [X.hermitianAdjMatrix_of_arc_symm α ha', norm_star, hα]

/-- For any `α : ℂ`, every edge of `X.underlyingGraph` has `‖H_α(X) u v‖ ≤ max 1 ‖α‖`. -/
theorem norm_hermitianAdjMatrix_apply_le_max_one_norm (α : ℂ) {u v : V}
    (h : X.underlyingGraph.Adj u v) : ‖X.hermitianAdjMatrix α u v‖ ≤ max 1 ‖α‖ := by
  rcases h with hd | ha | ha'
  · rw [X.hermitianAdjMatrix_of_digon α hd, norm_one]; exact le_max_left 1 ‖α‖
  · rw [X.hermitianAdjMatrix_of_arc α ha]; exact le_max_right 1 ‖α‖
  · rw [X.hermitianAdjMatrix_of_arc_symm α ha', norm_star]; exact le_max_right 1 ‖α‖

/-- When `‖α‖ = 1`, opposite entries across any edge of `X.underlyingGraph` multiply to `1`. -/
theorem hermitianAdjMatrix_mul_symm_of_adj {α : ℂ} (hα : ‖α‖ = 1) {u v : V}
    (h : X.underlyingGraph.Adj u v) :
    X.hermitianAdjMatrix α u v * X.hermitianAdjMatrix α v u = 1 := by
  rw [X.hermitianAdjMatrix_symm α u v]; exact mul_star_self_unit
    (X.norm_hermitianAdjMatrix_apply_of_adj hα h)
end ImplicitX

/-- Equal mixed graphs on `V` have equal $\alpha$-Hermitian adjacency matrices regardless of
decidability instances. -/
theorem hermitianAdjMatrix_congr {X Y : MixedGraph V} (α : ℂ)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc] (h : X = Y) :
    X.hermitianAdjMatrix α = Y.hermitianAdjMatrix α := by
  subst h; ext u v; simp only [hermitianAdjMatrix_apply]; congr!

/-- The $\alpha$-Hermitian adjacency matrix of `⊥` is `0`. -/
@[simp] theorem hermitianAdjMatrix_bot (α : ℂ) : (⊥ : MixedGraph V).hermitianAdjMatrix α = 0 := by
  ext; simp

/-- On `ofSimpleGraph G`, `hermitianAdjMatrix α` equals `G.adjMatrix ℂ` for all `α : ℂ`. -/
@[simp] theorem hermitianAdjMatrix_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℂ) :
    (ofSimpleGraph G).hermitianAdjMatrix α = G.adjMatrix ℂ := by
  ext; simp [SimpleGraph.adjMatrix_apply]
end HermitianAdjMatrix

section FiniteSpectraAndMoments
variable {V : Type*} [Fintype V]
/-- The trace of `X.hermitianAdjMatrix α` vanishes. -/
@[simp] theorem trace_hermitianAdjMatrix (X : MixedGraph V) (α : ℂ)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] : (X.hermitianAdjMatrix α).trace = 0 := by
  simp [Matrix.trace]

section DecidableFinite
variable [DecidableEq V]
section ExplicitFinite
variable (X : MixedGraph V) (α : ℂ) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
/-- Decreasingly sorted real eigenvalues of `X.hermitianAdjMatrix α` on `Fin (Fintype.card V)`. -/
noncomputable def hermitianEigenvalues₀ : Fin (Fintype.card V) → ℝ :=
  (X.isHermitian_hermitianAdjMatrix α).eigenvalues₀

/-- Definitional unfolding of `MixedGraph.hermitianEigenvalues₀`. -/
lemma hermitianEigenvalues₀_def :
    X.hermitianEigenvalues₀ α = (X.isHermitian_hermitianAdjMatrix α).eigenvalues₀ := rfl

/-- `X.hermitianEigenvalues₀ α` is antitone. -/
theorem hermitianEigenvalues₀_antitone : Antitone (X.hermitianEigenvalues₀ α) :=
  (X.isHermitian_hermitianAdjMatrix α).eigenvalues₀_antitone

/-- Vertex-indexed real eigenvalues of `X.hermitianAdjMatrix α`. -/
noncomputable def hermitianEigenvalues : V → ℝ :=
  (X.isHermitian_hermitianAdjMatrix α).eigenvalues

/-- Definitional unfolding of `MixedGraph.hermitianEigenvalues`. -/
lemma hermitianEigenvalues_def :
    X.hermitianEigenvalues α = (X.isHermitian_hermitianAdjMatrix α).eigenvalues := rfl

/-- Real $\alpha$-spectrum $\sigma_\alpha(X)$ of `X.hermitianAdjMatrix α`, defined as the multiset
of real eigenvalues counted with algebraic multiplicity. -/
noncomputable def alphaSpectrum : Multiset ℝ :=
  Multiset.map (X.hermitianEigenvalues₀ α) Finset.univ.val

/-- Definitional unfolding of `MixedGraph.alphaSpectrum`. -/
lemma alphaSpectrum_def :
    X.alphaSpectrum α = Multiset.map (X.hermitianEigenvalues₀ α) Finset.univ.val := rfl

/-- The $\alpha$-spectrum multiset of `X` has cardinality `Fintype.card V`. -/
@[simp] theorem card_alphaSpectrum : (X.alphaSpectrum α).card = Fintype.card V := by
  simp [alphaSpectrum_def]

/-- The complex characteristic polynomial roots of `X.hermitianAdjMatrix α` coincide with
`(X.alphaSpectrum α).map Complex.ofReal`. -/
theorem roots_charpoly_hermitianAdjMatrix_eq_map_alphaSpectrum :
    (X.hermitianAdjMatrix α).charpoly.roots = (X.alphaSpectrum α).map Complex.ofReal := by
  rw [alphaSpectrum_def, Multiset.map_map]
  exact (X.isHermitian_hermitianAdjMatrix α).roots_charpoly_eq_eigenvalues₀

/-- Taking real parts of the complex roots of `(X.hermitianAdjMatrix α).charpoly` recovers
`X.alphaSpectrum α`. -/
theorem map_re_roots_charpoly_hermitianAdjMatrix :
    (X.hermitianAdjMatrix α).charpoly.roots.map Complex.re = X.alphaSpectrum α := by
  rw [roots_charpoly_hermitianAdjMatrix_eq_map_alphaSpectrum, Multiset.map_map]; simp

/-- A real scalar `r` belongs to `X.alphaSpectrum α` if and only if `(r : ℂ)` lies in
`spectrum ℂ (X.hermitianAdjMatrix α)`. -/
theorem mem_alphaSpectrum_iff_mem_spectrum {r : ℝ} :
    r ∈ X.alphaSpectrum α ↔ (r : ℂ) ∈ spectrum ℂ (X.hermitianAdjMatrix α) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    roots_charpoly_hermitianAdjMatrix_eq_map_alphaSpectrum,
    Multiset.mem_map_of_injective Complex.ofReal_injective]

/-- Arc reversal preserves `(X.hermitianAdjMatrix α).charpoly`. -/
@[simp] theorem charpoly_hermitianAdjMatrix_reverse :
    (X.reverse.hermitianAdjMatrix α).charpoly = (X.hermitianAdjMatrix α).charpoly := by
  rw [hermitianAdjMatrix_reverse_eq_transpose, Matrix.charpoly_transpose]

/-- Complex conjugation of `α` preserves `(X.hermitianAdjMatrix α).charpoly`. -/
theorem charpoly_hermitianAdjMatrix_star :
    (X.hermitianAdjMatrix (star α)).charpoly = (X.hermitianAdjMatrix α).charpoly := by
  rw [hermitianAdjMatrix_star, Matrix.charpoly_transpose]

/-- Arc reversal preserves the decreasingly sorted eigenvalues `X.hermitianEigenvalues₀ α`. -/
@[simp] theorem hermitianEigenvalues₀_reverse :
    X.reverse.hermitianEigenvalues₀ α = X.hermitianEigenvalues₀ α := by
  rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, charpoly_hermitianAdjMatrix_reverse]

/-- Complex conjugation of `α` preserves `X.hermitianEigenvalues₀ α`. -/
theorem hermitianEigenvalues₀_star :
    X.hermitianEigenvalues₀ (star α) = X.hermitianEigenvalues₀ α := by
  rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, charpoly_hermitianAdjMatrix_star]

/-- Arc reversal preserves `X.alphaSpectrum α`. -/
@[simp] theorem alphaSpectrum_reverse : X.reverse.alphaSpectrum α = X.alphaSpectrum α := by
  rw [alphaSpectrum_def, alphaSpectrum_def, hermitianEigenvalues₀_reverse]

/-- Complex conjugation of `α` preserves `X.alphaSpectrum α`. -/
theorem alphaSpectrum_star : X.alphaSpectrum (star α) = X.alphaSpectrum α := by
  rw [alphaSpectrum_def, alphaSpectrum_def, hermitianEigenvalues₀_star]

private lemma trace_pow_hermitianAdjMatrix_eq_sum_pow (k : ℕ) :
    (X.hermitianAdjMatrix α ^ k).trace = ∑ i, ((X.hermitianEigenvalues₀ α i : ℂ) ^ k) := by
  let hH := X.isHermitian_hermitianAdjMatrix α
  let U : Matrix V V ℂ := hH.eigenvectorUnitary
  let D : Matrix V V ℂ := Matrix.diagonal (Complex.ofReal ∘ X.hermitianEigenvalues α)
  have hspec : X.hermitianAdjMatrix α = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, hermitianEigenvalues_def] using hH.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hpow : ∀ m : ℕ, X.hermitianAdjMatrix α ^ m = U * D ^ m * star U := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one]
      exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
    | succ m ih =>
      calc X.hermitianAdjMatrix α ^ (m + 1)
          = (U * D ^ m * star U) * (U * D * star U) := by rw [pow_succ, ih, ← hspec]
        _ = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * D ^ (m + 1) * star U := by
            rw [hU, Matrix.mul_one, pow_succ]; simp [Matrix.mul_assoc]
  have htr : (X.hermitianAdjMatrix α ^ k).trace =
      ∑ v : V, ((X.hermitianEigenvalues α v : ℂ) ^ k) := by
    rw [hpow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.diagonal_pow, Matrix.trace_diagonal]; rfl
  exact htr.trans (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _
    fun _ ↦ rfl)

/-- **First spectral moment**: `∑ i, X.hermitianEigenvalues₀ α i = 0`. -/
@[simp] theorem sum_hermitianEigenvalues₀ : ∑ i, X.hermitianEigenvalues₀ α i = 0 := by
  have h := X.trace_pow_hermitianAdjMatrix_eq_sum_pow α 1
  rw [pow_one, trace_hermitianAdjMatrix] at h
  exact Complex.ofReal_injective (by simpa using h.symm)

/-- **Second trace moment**: `tr(H_α(X)^2) = 2 * digonCount + 2 * arcCount * ‖α‖^2`. -/
theorem trace_sq_hermitianAdjMatrix :
    (X.hermitianAdjMatrix α ^ 2).trace =
      ((2 * (X.digonCount : ℝ) + 2 * (X.arcCount : ℝ) * ‖α‖ ^ 2 : ℝ) : ℂ) := by
  have hentry : ∀ u v : V, X.hermitianAdjMatrix α u v * X.hermitianAdjMatrix α v u =
      ((‖X.hermitianAdjMatrix α u v‖ ^ 2 : ℝ) : ℂ) := fun u v ↦ by
    rw [X.hermitianAdjMatrix_symm α u v, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsum_real : ∑ u : V, ∑ v : V, ‖X.hermitianAdjMatrix α u v‖ ^ 2 =
      2 * (X.digonCount : ℝ) + 2 * (X.arcCount : ℝ) * ‖α‖ ^ 2 := by
    simp_rw [norm_sq_hermitianAdjMatrix_apply, Finset.sum_add_distrib]
    have hdig : ∑ u : V, ∑ v : V, (if X.digon.Adj u v then (1 : ℝ) else 0) =
        2 * (X.digonCount : ℝ) := by
      have hdeg : ∀ u : V, ∑ v : V, (if X.digon.Adj u v then (1 : ℝ) else 0) =
          (X.digon.degree u : ℝ) := fun u ↦ by
        have hflt : Finset.univ.filter (X.digon.Adj u) = X.digon.neighborFinset u := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        simp [Finset.sum_boole, hflt, X.digon.card_neighborFinset_eq_degree]
      simp_rw [hdeg]; norm_cast
      rw [X.digon.sum_degrees_eq_twice_card_edges, digonCount_def, digonFinset_def]
    have harc₁ : ∑ u : V, ∑ v : V, (if X.arc u v then ‖α‖ ^ 2 else 0) =
        (X.arcCount : ℝ) * ‖α‖ ^ 2 := by
      rw [← Fintype.sum_prod_type' (fun u v ↦ if X.arc u v then ‖α‖ ^ 2 else 0),
        ← Finset.sum_filter, ← arcFinset_def, Finset.sum_const, nsmul_eq_mul, arcCount_def]
    rw [hdig, harc₁, Finset.sum_comm (f := fun u v ↦ if X.arc v u then ‖α‖ ^ 2 else 0), harc₁]
    ring
  rw [sq]; change ∑ u : V, (X.hermitianAdjMatrix α * X.hermitianAdjMatrix α) u u = _
  simp_rw [Matrix.mul_apply, hentry]; rw [← hsum_real]; push_cast; rfl

/-- **Second eigenvalue moment**: `∑ i, μᵢ^2 = 2 * digonCount + 2 * arcCount * ‖α‖^2`. -/
theorem sum_sq_hermitianEigenvalues₀ :
    ∑ i, X.hermitianEigenvalues₀ α i ^ 2 =
      2 * (X.digonCount : ℝ) + 2 * (X.arcCount : ℝ) * ‖α‖ ^ 2 := by
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum]; simp_rw [Complex.ofReal_pow]
  rw [← X.trace_pow_hermitianAdjMatrix_eq_sum_pow α 2, X.trace_sq_hermitianAdjMatrix α]

/-- **Third trace moment**: `tr(H_α(X)^3)` equals the triple vertex sum of cyclic entry products
`H_α(X) u v * H_α(X) v w * H_α(X) w u`. -/
theorem trace_cube_hermitianAdjMatrix :
    (X.hermitianAdjMatrix α ^ 3).trace =
      ∑ u : V, ∑ v : V, ∑ w : V,
        X.hermitianAdjMatrix α u v * X.hermitianAdjMatrix α v w * X.hermitianAdjMatrix α w u := by
  rw [pow_three]
  change ∑ u : V,
      (X.hermitianAdjMatrix α * (X.hermitianAdjMatrix α * X.hermitianAdjMatrix α)) u u = _
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

/-- **Third eigenvalue moment (complex trace form)**: `tr(H_α(X)^3) = ↑(∑ i, μᵢ^3)`. -/
theorem trace_cube_hermitianAdjMatrix_eq_sum_cube :
    (X.hermitianAdjMatrix α ^ 3).trace = ((∑ i, X.hermitianEigenvalues₀ α i ^ 3 : ℝ) : ℂ) := by
  rw [X.trace_pow_hermitianAdjMatrix_eq_sum_pow α 3, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow]

/-- **Third eigenvalue moment**: `∑ i, μᵢ^3 = (tr(H_α(X)^3)).re`. -/
theorem sum_cube_hermitianEigenvalues₀ :
    ∑ i, X.hermitianEigenvalues₀ α i ^ 3 = ((X.hermitianAdjMatrix α ^ 3).trace).re := by
  rw [X.trace_cube_hermitianAdjMatrix_eq_sum_cube α, Complex.ofReal_re]
end ExplicitFinite

/-- On `ofSimpleGraph G`, `hermitianEigenvalues₀ α` is independent of `α` (`= ... 1`). -/
theorem hermitianEigenvalues₀_ofSimpleGraph_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℂ) : (ofSimpleGraph G).hermitianEigenvalues₀ α =
      (ofSimpleGraph G).hermitianEigenvalues₀ 1 := by
  rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    hermitianAdjMatrix_ofSimpleGraph, hermitianAdjMatrix_ofSimpleGraph]

/-- On `ofSimpleGraph G`, `alphaSpectrum α` equals `(ofSimpleGraph G).alphaSpectrum 1`. -/
theorem alphaSpectrum_ofSimpleGraph_eq_one (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℂ) :
    (ofSimpleGraph G).alphaSpectrum α = (ofSimpleGraph G).alphaSpectrum 1 := by
  rw [alphaSpectrum_def, alphaSpectrum_def, hermitianEigenvalues₀_ofSimpleGraph_eq_one]

/-- When `‖α‖ = 1`, `∑ i, X.hermitianEigenvalues₀ α i ^ 2 = 2 * X.edgeCount`. -/
theorem sum_sq_hermitianEigenvalues₀_of_norm_eq_one {X : MixedGraph V} {α : ℂ}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hα : ‖α‖ = 1) :
    ∑ i, X.hermitianEigenvalues₀ α i ^ 2 = 2 * (X.edgeCount : ℝ) := by
  rw [X.sum_sq_hermitianEigenvalues₀ α, hα, one_pow, mul_one, ← mul_add]
  exact_mod_cast congrArg (2 * ·) X.digonCount_add_arcCount_eq_edgeCount

/-- Equal mixed graphs on `V` have equal sorted eigenvalues regardless of decidability instances. -/
theorem hermitianEigenvalues₀_congr {X Y : MixedGraph V} (α : ℂ)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc] (h : X = Y) :
    X.hermitianEigenvalues₀ α = Y.hermitianEigenvalues₀ α := by
  rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hermitianAdjMatrix_congr α h]

/-- Equal mixed graphs on `V` have equal $\alpha$-spectra regardless of decidability instances. -/
theorem alphaSpectrum_congr {X Y : MixedGraph V} (α : ℂ)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    [DecidableRel Y.digon.Adj] [DecidableRel Y.arc] (h : X = Y) :
    X.alphaSpectrum α = Y.alphaSpectrum α := by
  rw [alphaSpectrum_def, alphaSpectrum_def, hermitianEigenvalues₀_congr α h]
end DecidableFinite
end FiniteSpectraAndMoments

section WalkWeightAndMonostore
variable {V : Type*}
section ExplicitWalk
variable (X : MixedGraph V) (α : ℂ) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
/-- Walk $\alpha$-weight $h_\alpha(W) = \prod_{j=1}^\ell H_\alpha(X)_{v_{j-1}, v_j}$ along a walk
in `X.underlyingGraph`. -/
noncomputable def walkWeight {u v : V} (W : X.underlyingGraph.Walk u v) : ℂ :=
  X.underlyingGraph.walkProd (fun a b ↦ X.hermitianAdjMatrix α a b) W

/-- Definitional unfolding of `MixedGraph.walkWeight`. -/
lemma walkWeight_def {u v : V} (W : X.underlyingGraph.Walk u v) :
    X.walkWeight α W = X.underlyingGraph.walkProd (fun a b ↦ X.hermitianAdjMatrix α a b) W := rfl

/-- The walk $\alpha$-weight of `.nil` is `1`. -/
@[simp] theorem walkWeight_nil (u : V) :
    X.walkWeight α (.nil : X.underlyingGraph.Walk u u) = 1 := rfl

/-- Consing `(u, v)` onto `W` multiplies `X.walkWeight α W` by `X.hermitianAdjMatrix α u v`. -/
@[simp] theorem walkWeight_cons {u v w : V} (h : X.underlyingGraph.Adj u v)
    (W : X.underlyingGraph.Walk v w) :
    X.walkWeight α (.cons h W) = X.hermitianAdjMatrix α u v * X.walkWeight α W := rfl

/-- Walk $\alpha$-weights are multiplicative under `Walk.append`. -/
@[simp] theorem walkWeight_append {u v w : V} (W₁ : X.underlyingGraph.Walk u v)
    (W₂ : X.underlyingGraph.Walk v w) :
    X.walkWeight α (W₁.append W₂) = X.walkWeight α W₁ * X.walkWeight α W₂ :=
  X.underlyingGraph.walkProd_append _ W₁ W₂

/-- Reversing a walk conjugates its $\alpha$-weight. -/
theorem walkWeight_reverse {u v : V} (W : X.underlyingGraph.Walk u v) :
    X.walkWeight α W.reverse = star (X.walkWeight α W) := by
  induction W with
  | nil => simp
  | @cons u y _ _ _ ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, walkWeight_cons, walkWeight_nil, mul_one,
      ih, X.hermitianAdjMatrix_symm α u y, walkWeight_cons, star_mul, mul_comm]

/-- `X` is **$\alpha$-monostore** if every simple cycle in `X.underlyingGraph` has weight `1`. -/
def IsMonostore : Prop :=
  ∀ ⦃u : V⦄ (C : X.underlyingGraph.Walk u u), C.IsCycle → X.walkWeight α C = 1

/-- Definitional unfolding of `MixedGraph.IsMonostore`. -/
lemma isMonostore_def : X.IsMonostore α =
    ∀ ⦃u : V⦄ (C : X.underlyingGraph.Walk u u), C.IsCycle → X.walkWeight α C = 1 := rfl

/-- Cycle characterization of `MixedGraph.IsMonostore`. -/
theorem isMonostore_iff : X.IsMonostore α ↔
    ∀ ⦃u : V⦄ (C : X.underlyingGraph.Walk u u), C.IsCycle → X.walkWeight α C = 1 := .rfl

/-- Every mixed forest (`X.underlyingGraph.IsAcyclic`) is $\alpha$-monostore for all `α : ℂ`. -/
theorem isMonostore_of_isAcyclic (h : X.underlyingGraph.IsAcyclic) : X.IsMonostore α :=
  fun _ C hC ↦ (h C hC).elim

private lemma walkWeight_star_eq_star {u v : V} (W : X.underlyingGraph.Walk u v) :
    X.walkWeight (star α) W = star (X.walkWeight α W) := by
  induction W with
  | nil => simp
  | @cons a b _ _ _ ih =>
    have hentry : X.hermitianAdjMatrix (star α) a b = star (X.hermitianAdjMatrix α a b) := by
      rw [hermitianAdjMatrix_star, Matrix.transpose_apply, X.hermitianAdjMatrix_symm α a b]
    rw [walkWeight_cons, walkWeight_cons, hentry, ih, star_mul, mul_comm]

/-- `X` is `(star α)`-monostore if and only if `X` is `α`-monostore. -/
theorem isMonostore_star_iff : X.IsMonostore (star α) ↔ X.IsMonostore α := by
  refine ⟨fun h u C hC ↦ ?_, fun h u C hC ↦ by rw [walkWeight_star_eq_star, h C hC, star_one]⟩
  have hc := congrArg star (h C hC)
  rwa [walkWeight_star_eq_star, star_star, star_one] at hc
end ExplicitWalk

private lemma IsMonostore.reverse {X : MixedGraph V} {α : ℂ}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (h : X.IsMonostore α) :
    X.reverse.IsMonostore α := by
  let f : X.reverse.underlyingGraph →g X.underlyingGraph :=
    ⟨id, fun hadj ↦ by rwa [← underlyingGraph_reverse]⟩
  have hwalk : ∀ {u v : V} (W : X.reverse.underlyingGraph.Walk u v),
      X.reverse.walkWeight α W = X.walkWeight (star α) (W.map f) := by
    intro u v W; induction W with
    | nil => rfl
    | cons _ _ ih =>
      rw [SimpleGraph.Walk.map_cons, walkWeight_cons, walkWeight_cons, ih,
        hermitianAdjMatrix_reverse]; rfl
  intro u C hC; rw [hwalk]
  exact ((isMonostore_star_iff X α).mpr h) _ (hC.map Function.injective_id)

/-- `X.reverse` is `α`-monostore if and only if `X` is `α`-monostore. -/
@[simp] theorem isMonostore_reverse_iff (X : MixedGraph V) (α : ℂ)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] : X.reverse.IsMonostore α ↔ X.IsMonostore α :=
  ⟨fun h ↦ h.reverse, fun h ↦ h.reverse⟩

/-- When `‖α‖ = 1`, every walk in `X.underlyingGraph` satisfies `‖X.walkWeight α W‖ = 1`. -/
theorem norm_walkWeight_eq_one {X : MixedGraph V} {α : ℂ}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hα : ‖α‖ = 1) {u v : V}
    (W : X.underlyingGraph.Walk u v) : ‖X.walkWeight α W‖ = 1 := by
  induction W with
  | nil => simp
  | cons h _ ih =>
    rw [walkWeight_cons, norm_mul, X.norm_hermitianAdjMatrix_apply_of_adj hα h, ih, one_mul]

/-- Every walk in `ofSimpleGraph G` has $\alpha$-weight `1`. -/
@[simp] theorem walkWeight_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℂ)
    {u v : V} (W : (ofSimpleGraph G).underlyingGraph.Walk u v) :
    (ofSimpleGraph G).walkWeight α W = 1 := by
  induction W with
  | nil => rfl
  | @cons a b _ h _ ih =>
    have hadj : G.Adj a b := by simpa using h
    rw [walkWeight_cons, ih, mul_one, hermitianAdjMatrix_ofSimpleGraph, SimpleGraph.adjMatrix_apply]
    simp [hadj]

/-- Every embedded simple graph `ofSimpleGraph G` is $\alpha$-monostore for all `α : ℂ`. -/
@[simp] theorem isMonostore_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℂ) :
    (ofSimpleGraph G).IsMonostore α := fun _ C _ ↦ walkWeight_ofSimpleGraph G α C

/-- **Closed-triangle walk formula for `tr(H_α(X)^3)`**: the trace of `X.hermitianAdjMatrix α ^ 3`
equals the sum of walk weights `X.walkWeight α (u → v → w → u)` over all directed triangle walks
in `X.underlyingGraph`. -/
theorem trace_cube_hermitianAdjMatrix_eq_sum_triangle_walkWeight [Fintype V] [DecidableEq V]
    (X : MixedGraph V) (α : ℂ) [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (X.hermitianAdjMatrix α ^ 3).trace =
      ∑ t : {t : V × V × V // X.underlyingGraph.Adj t.1 t.2.1 ∧
          X.underlyingGraph.Adj t.2.1 t.2.2 ∧ X.underlyingGraph.Adj t.2.2 t.1},
        X.walkWeight α (.cons t.property.1 (.cons t.property.2.1 (.cons t.property.2.2 .nil))) := by
  let f : V × V × V → ℂ := fun t ↦
    X.hermitianAdjMatrix α t.1 t.2.1 * X.hermitianAdjMatrix α t.2.1 t.2.2 *
      X.hermitianAdjMatrix α t.2.2 t.1
  let P : V × V × V → Prop := fun t ↦
    X.underlyingGraph.Adj t.1 t.2.1 ∧ X.underlyingGraph.Adj t.2.1 t.2.2 ∧
      X.underlyingGraph.Adj t.2.2 t.1
  have hprod : (X.hermitianAdjMatrix α ^ 3).trace = ∑ t : V × V × V, f t := by
    rw [X.trace_cube_hermitianAdjMatrix α]
    calc ∑ u : V, ∑ v : V, ∑ w : V, f (u, v, w)
        = ∑ u : V, ∑ p : V × V, f (u, p) :=
          Finset.sum_congr rfl fun u _ ↦ (Fintype.sum_prod_type' (fun v w ↦ f (u, v, w))).symm
      _ = ∑ t : V × V × V, f t := (Fintype.sum_prod_type' (fun u p ↦ f (u, p))).symm
  have hflt : ∑ t ∈ Finset.univ.filter P, f t = ∑ t : V × V × V, f t :=
    Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
      rw [Finset.mem_filter] at ht
      by_cases h1 : X.underlyingGraph.Adj t.1 t.2.1
      · by_cases h2 : X.underlyingGraph.Adj t.2.1 t.2.2
        · have h3 : ¬ X.underlyingGraph.Adj t.2.2 t.1 := fun h3 ↦ ht ⟨Finset.mem_univ t, h1, h2, h3⟩
          dsimp only [f]; rw [X.hermitianAdjMatrix_of_not_adj α h3, mul_zero]
        · dsimp only [f]; rw [X.hermitianAdjMatrix_of_not_adj α h2, mul_zero, zero_mul]
      · dsimp only [f]; rw [X.hermitianAdjMatrix_of_not_adj α h1, zero_mul, zero_mul]
  rw [hprod, ← hflt]; symm
  exact Finset.sum_bij (fun (t : {t // P t}) _ ↦ t.val)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun t ht ↦ ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ by simp [f, mul_assoc])
end WalkWeightAndMonostore

section IsoInvariance
variable {V W : Type*} {X : MixedGraph V} {Y : MixedGraph W}
  [DecidableRel X.digon.Adj] [DecidableRel X.arc] [DecidableRel Y.digon.Adj] [DecidableRel Y.arc]
/-- Reindexing `X.hermitianAdjMatrix α` along `φ : X.Iso Y` yields `Y.hermitianAdjMatrix α`. -/
theorem Iso.reindex_hermitianAdjMatrix (φ : X.Iso Y) (α : ℂ) :
    Matrix.reindex φ.toEquiv φ.toEquiv (X.hermitianAdjMatrix α) = Y.hermitianAdjMatrix α := by
  ext u v; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hermitianAdjMatrix_apply]
  have hd : X.digon.Adj (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔ Y.digon.Adj u v := by
    simp [← φ.map_digon_iff, ← Iso.coe_toEquiv]
  have ha₁ : X.arc (φ.toEquiv.symm u) (φ.toEquiv.symm v) ↔ Y.arc u v := by
    simp [← φ.map_arc_iff, ← Iso.coe_toEquiv]
  have ha₂ : X.arc (φ.toEquiv.symm v) (φ.toEquiv.symm u) ↔ Y.arc v u := by
    simp [← φ.map_arc_iff, ← Iso.coe_toEquiv]
  by_cases hduv : Y.digon.Adj u v <;> by_cases hauv : Y.arc u v <;> by_cases havu : Y.arc v u <;>
    simp [hd, ha₁, ha₂, hduv, hauv, havu]

private lemma Iso.walkWeight_map (φ : X.Iso Y) (α : ℂ) {u v : V} (W : X.underlyingGraph.Walk u v) :
    Y.walkWeight α (W.map φ.toUnderlyingGraphIso.toHom) = X.walkWeight α W := by
  induction W with
  | nil => rfl
  | @cons a b _ _ _ ih =>
    rw [SimpleGraph.Walk.map_cons, walkWeight_cons, walkWeight_cons, ih]
    exact congrArg (· * X.walkWeight α _) (by
      rw [← φ.reindex_hermitianAdjMatrix α]; simp [← Iso.coe_toEquiv])

/-- Mixed-graph isomorphisms preserve and reflect `IsMonostore`. -/
theorem Iso.isMonostore_iff (φ : X.Iso Y) (α : ℂ) : X.IsMonostore α ↔ Y.IsMonostore α :=
  ⟨fun hX _ C hC ↦ φ.symm.walkWeight_map α C ▸ hX _ (hC.map φ.symm.toUnderlyingGraphIso.injective),
    fun hY _ C hC ↦ φ.walkWeight_map α C ▸ hY _ (hC.map φ.toUnderlyingGraphIso.injective)⟩

/-- Isomorphic finite mixed graphs have identical $\alpha$-Hermitian characteristic polynomials. -/
theorem Iso.charpoly_hermitianAdjMatrix_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : X.Iso Y) (α : ℂ) :
    (X.hermitianAdjMatrix α).charpoly = (Y.hermitianAdjMatrix α).charpoly := by
  rw [← e.reindex_hermitianAdjMatrix α, Matrix.charpoly_reindex]

/-- Isomorphic finite mixed graphs have identical sorted $\alpha$-Hermitian eigenvalues. -/
theorem Iso.hermitianEigenvalues₀_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : X.Iso Y) (α : ℂ) : ∀ i : Fin (Fintype.card V), X.hermitianEigenvalues₀ α i =
      Y.hermitianEigenvalues₀ α (Fin.cast (Fintype.card_congr e.toEquiv) i) := fun i ↦ by
  have hlist : List.ofFn (X.hermitianEigenvalues₀ α) = List.ofFn (Y.hermitianEigenvalues₀ α) := by
    rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, e.charpoly_hermitianAdjMatrix_eq α]
  have hiW : i.val < (List.ofFn (Y.hermitianEigenvalues₀ α)).length := by
    rw [List.length_ofFn, ← Fintype.card_congr e.toEquiv]; exact i.isLt
  have hget : (List.ofFn (X.hermitianEigenvalues₀ α))[i.val]'(by simp) =
      (List.ofFn (Y.hermitianEigenvalues₀ α))[i.val]'hiW := by simp [hlist]
  simpa [Fin.cast] using hget

/-- Isomorphic finite mixed graphs have equal $\alpha$-spectra (with algebraic multiplicity). -/
theorem Iso.alphaSpectrum_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : X.Iso Y) (α : ℂ) : X.alphaSpectrum α = Y.alphaSpectrum α := by
  rw [← map_re_roots_charpoly_hermitianAdjMatrix, ← map_re_roots_charpoly_hermitianAdjMatrix,
    e.charpoly_hermitianAdjMatrix_eq α]
end IsoInvariance

/-! ### 4. Abudayah–Alomari–Sander Monostore Spectrum Theorem and Global Gauge Equivalence -/

section MonostoreSpectrum
variable {V : Type*}
/-- **Closed-walk characterization of $\alpha$-monostoricity**: when `‖α‖ = 1`, `X` is
$\alpha$-monostore iff every closed walk in `X.underlyingGraph` has $\alpha$-weight `1`. -/
theorem isMonostore_iff_forall_closed_walk {X : MixedGraph V} {α : ℂ}
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (hα : ‖α‖ = 1) :
    X.IsMonostore α ↔ ∀ ⦃u : V⦄ (W : X.underlyingGraph.Walk u u), X.walkWeight α W = 1 :=
  (X.underlyingGraph.forall_walk_walkProd_eq_one_iff_forall_isCycle
    fun _ _ h ↦ X.hermitianAdjMatrix_mul_symm_of_adj hα h).symm

private lemma walkProd_adjMatrix_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (W : G.Walk u v) : G.walkProd (fun a b ↦ G.adjMatrix ℂ a b) W = 1 := by
  induction W with
  | nil => rfl
  | cons h _ ih =>
    rw [SimpleGraph.walkProd_cons, ih, mul_one, SimpleGraph.adjMatrix_apply]; simp [h]

section FiniteGauge
variable [Fintype V] [DecidableEq V]
section ImplicitFiniteGauge
variable {X : MixedGraph V} {α : ℂ} [DecidableRel X.digon.Adj] [DecidableRel X.arc]
private lemma hermitianAdjMatrix_eq_conj_of_potential {s : V → ℂ} (hs : ∀ v, ‖s v‖ = 1)
    (hpot : ∀ ⦃u v : V⦄, X.underlyingGraph.Adj u v → s v = s u * X.hermitianAdjMatrix α u v) :
    X.hermitianAdjMatrix α =
      (Matrix.diagonal s)ᴴ * X.underlyingGraph.adjMatrix ℂ * Matrix.diagonal s := by
  ext u v; rw [Matrix.conjTranspose_diagonal_mul_mul_diagonal_apply, SimpleGraph.adjMatrix_apply]
  by_cases hadj : X.underlyingGraph.Adj u v
  · simp only [hadj, ↓reduceIte, mul_one, hpot hadj]
    rw [← mul_assoc, star_mul_self_unit (hs u), one_mul]
  · rw [X.hermitianAdjMatrix_of_not_adj α hadj]; simp only [hadj, ↓reduceIte, mul_zero, zero_mul]

/-- **Abudayah–Alomari–Sander unitary diagonal conjugation**: for any finite $\alpha$-monostore
mixed graph `X` and `‖α‖ = 1`, `X.hermitianAdjMatrix α` is unitarily diagonally conjugate to
`X.underlyingGraph.adjMatrix ℂ`. -/
theorem IsMonostore.exists_unitary_diagonal_conj_adjMatrix (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    ∃ s : V → ℂ, (∀ v, ‖s v‖ = 1) ∧ X.hermitianAdjMatrix α =
      (Matrix.diagonal s)ᴴ * X.underlyingGraph.adjMatrix ℂ * Matrix.diagonal s := by
  obtain ⟨s, hswalk, hpot⟩ := X.underlyingGraph.exists_walkProd_potential_of_forall_isCycle
    (fun _ _ h ↦ X.hermitianAdjMatrix_mul_symm_of_adj hα h) hm
  have hs : ∀ v, ‖s v‖ = 1 := fun v ↦ by
    obtain ⟨_, p, hp⟩ := hswalk v; rw [hp]; exact X.norm_walkWeight_eq_one hα p
  exact ⟨s, hs, hermitianAdjMatrix_eq_conj_of_potential hs hpot⟩

/-- **Abudayah–Alomari–Sander characteristic polynomial theorem** (`‖α‖ = 1`). -/
theorem IsMonostore.charpoly_hermitianAdjMatrix_eq (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    (X.hermitianAdjMatrix α).charpoly = (X.underlyingGraph.adjMatrix ℂ).charpoly := by
  obtain ⟨s, hs, hH⟩ := hm.exists_unitary_diagonal_conj_adjMatrix hα
  rw [hH, Matrix.charpoly_conjTranspose_diagonal_mul_mul_diagonal hs]

/-- **Abudayah–Alomari–Sander sorted eigenvalue theorem** (`‖α‖ = 1`). -/
theorem IsMonostore.hermitianEigenvalues₀_eq (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    X.hermitianEigenvalues₀ α = (ofSimpleGraph X.underlyingGraph).hermitianEigenvalues₀ α := by
  rw [hermitianEigenvalues₀_def, hermitianEigenvalues₀_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀,
    hm.charpoly_hermitianAdjMatrix_eq hα, hermitianAdjMatrix_ofSimpleGraph]

/-- If `X` is $\alpha$-monostore and `‖α‖ = 1`, `X.hermitianEigenvalues α` agrees with `Γ(X)`. -/
theorem IsMonostore.hermitianEigenvalues_eq (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    X.hermitianEigenvalues α = (ofSimpleGraph X.underlyingGraph).hermitianEigenvalues α := by
  rw [hermitianEigenvalues_def, hermitianEigenvalues_def,
    Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff, hm.charpoly_hermitianAdjMatrix_eq hα,
    hermitianAdjMatrix_ofSimpleGraph]

/-- **Abudayah–Alomari–Sander monostore cospectrality** (`‖α‖ = 1`). -/
theorem IsMonostore.alphaSpectrum_eq_ofSimpleGraph (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    X.alphaSpectrum α = (ofSimpleGraph X.underlyingGraph).alphaSpectrum α := by
  rw [alphaSpectrum_def, alphaSpectrum_def, hm.hermitianEigenvalues₀_eq hα]

/-- **Abudayah–Alomari–Sander spectrum theorem** (`X.alphaSpectrum α = ... 1` for `‖α‖ = 1`). -/
theorem IsMonostore.alphaSpectrum_eq (hm : X.IsMonostore α) (hα : ‖α‖ = 1) :
    X.alphaSpectrum α = (ofSimpleGraph X.underlyingGraph).alphaSpectrum 1 :=
  (hm.alphaSpectrum_eq_ofSimpleGraph hα).trans (alphaSpectrum_ofSimpleGraph_eq_one _ α)

/-- **Global gauge characterization** of $\alpha$-monostoricity (`‖α‖ = 1`). -/
theorem isMonostore_iff_exists_unitary_diagonal_conj_adjMatrix (hα : ‖α‖ = 1) :
    X.IsMonostore α ↔ ∃ s : V → ℂ, (∀ v, ‖s v‖ = 1) ∧ X.hermitianAdjMatrix α =
      (Matrix.diagonal s)ᴴ * X.underlyingGraph.adjMatrix ℂ * Matrix.diagonal s := by
  refine ⟨fun hm ↦ hm.exists_unitary_diagonal_conj_adjMatrix hα, ?_⟩
  rintro ⟨s, hs, hH⟩ u C _
  have hfn : (fun a b ↦ X.hermitianAdjMatrix α a b) = fun a b ↦
      ((Matrix.diagonal s)ᴴ * X.underlyingGraph.adjMatrix ℂ * Matrix.diagonal s) a b := by rw [hH]
  rw [walkWeight_def, hfn, SimpleGraph.walkProd_conjTranspose_diagonal_mul_mul_diagonal_closed hs,
    walkProd_adjMatrix_eq_one]

/-- Every finite mixed forest shares the sorted eigenvalues of `Γ(X)` when `‖α‖ = 1`. -/
theorem hermitianEigenvalues₀_of_isAcyclic (h : X.underlyingGraph.IsAcyclic) (hα : ‖α‖ = 1) :
    X.hermitianEigenvalues₀ α = (ofSimpleGraph X.underlyingGraph).hermitianEigenvalues₀ α :=
  (X.isMonostore_of_isAcyclic α h).hermitianEigenvalues₀_eq hα

/-- Every finite mixed forest has $\alpha$-spectrum equal to that of `Γ(X)` when `‖α‖ = 1`. -/
theorem alphaSpectrum_of_isAcyclic (h : X.underlyingGraph.IsAcyclic) (hα : ‖α‖ = 1) :
    X.alphaSpectrum α = (ofSimpleGraph X.underlyingGraph).alphaSpectrum 1 :=
  (X.isMonostore_of_isAcyclic α h).alphaSpectrum_eq hα
end ImplicitFiniteGauge
end FiniteGauge
end MonostoreSpectrum
end MixedGraph
