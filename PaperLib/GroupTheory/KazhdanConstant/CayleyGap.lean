module

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.Combinatorics.Graph.Serre.Dist

import PaperLib.GroupTheory.PropertyTau.Basic
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Regular Serre Multigraphs, Cayley Spectral Gaps, and the DHRV Inequalities

This module develops the spectral and metric theory of finite Serre multigraphs and Cayley
multigraphs of finite groups, bridging quantitative Kazhdan constants `Group.kazhdanConstant G S`
with normalized Laplacian spectral gaps `Group.cayleySpectralGap G S`:

1. **Finite Serre multigraphs (`namespace TauCeti.SerreGraph`)**: out-degree `outDegree`,
   `d`-regularity `IsRegularOfDegree`, adjacency and random-walk normalized adjacency matrices
   `adjMatrix` and `normAdjMatrix`, normalized spectral gap `spectralGap` on the mean-zero subspace
   `ℓ²₀(V)`, the Dirichlet form identity `spectralGap_eq_sInf_dirichlet`, universal `[0, 2]` bounds,
   connectedness characterization `spectralGap_pos_iff_connected`, orthonormal eigenbasis
   diagonalization `spectralGap_eq_one_sub_sup_of_orthonormal_eigenbasis`, expander predicate
   `IsExpander`, and natural-number diameter `diam`.
2. **Cayley Serre multigraphs and DHRV comparison (`namespace Group`)**: the `2|S|`-regular Cayley
   Serre multigraph `cayleyMultigraph G S`, generation criterion `connected_cayleyMultigraph_iff`,
   shortest-path distance and diameter agreement with `SimpleGraph.mulCayley`
   (`cayleyMultigraph_dist_eq_mulCayley_dist`), the de la Harpe–Robertson–Valette comparison
   inequalities (`kazhdanConstant_sq_div_le_cayleySpectralGap`,
   `cayleySpectralGap_le_kazhdanConstant_sq_div_two`,
   `kazhdanConstant_sq_bounds_cayleySpectralGap`), character diagonalization on finite abelian
   groups (`cayleySpectralGap_eq_one_sub_sup_of_characters`), and explicit evaluations and bounds on
   `Equiv.Perm (Fin n)` (`cayleySpectralGap_perm_fin_two`,
   `cayleySpectralGap_perm_swap_finRotate_le`).

## Main declarations

* `TauCeti.SerreGraph.outDegree`, `TauCeti.SerreGraph.IsRegularOfDegree`
* `TauCeti.SerreGraph.adjMatrix`, `TauCeti.SerreGraph.normAdjMatrix`
* `TauCeti.SerreGraph.spectralGap`, `TauCeti.SerreGraph.IsExpander`
* `TauCeti.SerreGraph.spectralGap_eq_sInf_dirichlet`,
  `TauCeti.SerreGraph.spectralGap_pos_iff_connected`,
  `TauCeti.SerreGraph.spectralGap_eq_one_sub_sup_of_orthonormal_eigenbasis`
* `TauCeti.SerreGraph.diam`, `TauCeti.SerreGraph.dist_le_diam`,
  `TauCeti.SerreGraph.diam_le_iff`, `TauCeti.SerreGraph.exists_dist_eq_diam`
* `Group.cayleyMultigraph`, `Group.cayleySpectralGap`
* `Group.isRegularOfDegree_cayleyMultigraph`, `Group.connected_cayleyMultigraph_iff`,
  `Group.cayleyMultigraph_dist_eq_mulCayley_dist`
* `Group.kazhdanConstant_sq_div_le_cayleySpectralGap`,
  `Group.cayleySpectralGap_le_kazhdanConstant_sq_div_two`,
  `Group.kazhdanConstant_sq_bounds_cayleySpectralGap`
* `Group.cayleySpectralGap_eq_one_sub_sup_of_characters`
* `Group.cayleySpectralGap_perm_fin_two`, `Group.cayleySpectralGap_perm_swap_finRotate_le`

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

universe u v

/-! ### Finite Serre multigraphs, normalized adjacency, spectral gap, and diameter -/

namespace TauCeti.SerreGraph

/-- Bijection on darts induced by the involutive reversal `Γ.rev`. -/
private def revEquiv (Γ : SerreGraph.{u, v}) : Γ.E ≃ Γ.E where
  toFun := Γ.rev
  invFun := Γ.rev
  left_inv := Γ.rev_rev
  right_inv := Γ.rev_rev

/-- Out-degree of a vertex `u : Γ.V` in a Serre multigraph `Γ`, equal to
`{e : Γ.E | Γ.src e = u}.ncard` (which returns `0` if infinite). -/
noncomputable def outDegree (Γ : SerreGraph.{u, v}) (u : Γ.V) : ℕ :=
  {e : Γ.E | Γ.src e = u}.ncard

/-- Definitional unfolding of `TauCeti.SerreGraph.outDegree`. -/
theorem outDegree_def (Γ : SerreGraph.{u, v}) (u : Γ.V) :
    Γ.outDegree u = {e : Γ.E | Γ.src e = u}.ncard := (rfl)

/-- Finset filter formula for `TauCeti.SerreGraph.outDegree`. -/
theorem outDegree_eq_card_filter (Γ : SerreGraph.{u, v}) [Fintype Γ.E] [DecidableEq Γ.V]
    (u : Γ.V) :
    Γ.outDegree u = (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = u).card := by
  rw [outDegree_def, ← Set.ncard_coe_finset]
  congr 1; ext e; simp

/-- A Serre multigraph `Γ` is `d`-regular if it has finitely many darts and every vertex has
out-degree `d`. -/
def IsRegularOfDegree (Γ : SerreGraph.{u, v}) (d : ℕ) : Prop :=
  Finite Γ.E ∧ ∀ u : Γ.V, Γ.outDegree u = d

/-- Definitional unfolding of `TauCeti.SerreGraph.IsRegularOfDegree`. -/
theorem isRegularOfDegree_def (Γ : SerreGraph.{u, v}) (d : ℕ) :
    Γ.IsRegularOfDegree d ↔ Finite Γ.E ∧ ∀ u : Γ.V, Γ.outDegree u = d := Iff.rfl

@[simp, grind =]
theorem isRegularOfDegree_iff {Γ : SerreGraph.{u, v}} {d : ℕ} :
    Γ.IsRegularOfDegree d ↔ Finite Γ.E ∧ ∀ u : Γ.V, Γ.outDegree u = d := Iff.rfl

private theorem isEmpty_E_of_isRegularOfDegree_zero {Γ : SerreGraph.{u, v}}
    (hreg : Γ.IsRegularOfDegree 0) : IsEmpty Γ.E := ⟨fun e ↦ by
  have _ : Finite Γ.E := hreg.1
  have h0 : {e' : Γ.E | Γ.src e' = Γ.src e}.ncard = 0 := hreg.2 (Γ.src e)
  have hpos : 0 < {e' : Γ.E | Γ.src e' = Γ.src e}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, rfl⟩
  omega⟩

private theorem nonempty_E_of_isRegularOfDegree_pos {Γ : SerreGraph.{u, v}}
    [Nonempty Γ.V] {d : ℕ} (hd : 0 < d) (hreg : Γ.IsRegularOfDegree d) : Nonempty Γ.E := by
  obtain ⟨u₀⟩ := ‹Nonempty Γ.V›
  have _ : Finite Γ.E := hreg.1
  have hpos : 0 < {e : Γ.E | Γ.src e = u₀}.ncard := by rw [← outDegree_def, hreg.2 u₀]; exact hd
  obtain ⟨e, _⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  exact ⟨e⟩

/-- Adjacency matrix of a Serre multigraph `Γ` with entries in a semiring `R`, whose `(u, v)`-entry
counts darts with source `u` and target `v` via `Set.ncard`. -/
noncomputable def adjMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Semiring R] :
    Matrix Γ.V Γ.V R :=
  Matrix.of fun u v ↦ ({e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard : R)

/-- Definitional unfolding of `TauCeti.SerreGraph.adjMatrix`. -/
theorem adjMatrix_def (Γ : SerreGraph.{u, v}) (R : Type*) [Semiring R] :
    Γ.adjMatrix R = Matrix.of fun u v ↦ ({e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard : R) := (rfl)

@[simp, grind =]
theorem adjMatrix_apply (Γ : SerreGraph.{u, v}) (R : Type*) [Semiring R]
    (u v : Γ.V) :
    Γ.adjMatrix R u v = ({e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard : R) := (rfl)

/-- The adjacency matrix of any Serre multigraph is symmetric via dart reversal. -/
theorem isSymm_adjMatrix (Γ : SerreGraph.{u, v}) (R : Type*) [Semiring R] :
    (Γ.adjMatrix R).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, adjMatrix_apply]
  congr 1
  rw [← Set.ncard_image_of_injective _ Γ.rev_injective]
  congr 1; ext e
  refine ⟨fun ⟨d, hd, hrev⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨Γ.rev e, ?_, Γ.rev_rev e⟩⟩
  · subst hrev; exact ⟨(Γ.src_rev d).trans hd.2, (Γ.tgt_rev d).trans hd.1⟩
  · exact ⟨(Γ.src_rev e).trans hv, (Γ.tgt_rev e).trans hu⟩

/-- Each row sum of `Γ.adjMatrix R` equals the out-degree `(Γ.outDegree u : R)`. -/
theorem sum_adjMatrix_apply (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (R : Type*) [Semiring R] (u : Γ.V) :
    ∑ v : Γ.V, Γ.adjMatrix R u v = (Γ.outDegree u : R) := by
  classical
  let _ := Fintype.ofFinite Γ.E
  suffices hnat : ∑ v : Γ.V, {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard = Γ.outDegree u by
    simp only [adjMatrix_apply, ← Nat.cast_sum, hnat]
  have hcell (v : Γ.V) :
      {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard =
        ((Finset.univ.filter fun e : Γ.E ↦ Γ.src e = u).filter fun e ↦ Γ.tgt e = v).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  simp_rw [hcell]
  rw [outDegree_eq_card_filter, Finset.card_eq_sum_card_fiberwise
    (f := Γ.tgt) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]

private theorem sum_darts_by_src {α : Type*} [AddCommMonoid α]
    (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E] (g : Γ.V → α) :
    ∑ e : Γ.E, g (Γ.src e) = ∑ u : Γ.V, Γ.outDegree u • g u := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Γ.src) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  calc
    ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦ Γ.src e = u), g (Γ.src e)
        = ∑ _e ∈ Finset.univ.filter (fun e : Γ.E ↦ Γ.src e = u), g u :=
          Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    _ = Γ.outDegree u • g u := by rw [Finset.sum_const, outDegree_eq_card_filter]

private theorem sum_darts_by_tgt {α : Type*} [AddCommMonoid α]
    (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E] (g : Γ.V → α) :
    ∑ e : Γ.E, g (Γ.tgt e) = ∑ u : Γ.V, Γ.outDegree u • g u := by
  calc
    ∑ e : Γ.E, g (Γ.tgt e) = ∑ e : Γ.E, g (Γ.tgt (Γ.revEquiv e)) :=
      (Equiv.sum_comp Γ.revEquiv fun e ↦ g (Γ.tgt e)).symm
    _ = ∑ e : Γ.E, g (Γ.src e) := Finset.sum_congr rfl fun e _ ↦ by simp [revEquiv]
    _ = ∑ u : Γ.V, Γ.outDegree u • g u := sum_darts_by_src Γ g

private theorem sum_darts_src_tgt {α : Type*} [AddCommMonoid α]
    (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Fintype Γ.E] (h : Γ.V → Γ.V → α) :
    ∑ e : Γ.E, h (Γ.src e) (Γ.tgt e) =
      ∑ u : Γ.V, ∑ v : Γ.V, {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard • h u v := by
  classical
  rw [← Fintype.sum_prod_type' (fun u v ↦ {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard • h u v),
    ← Finset.sum_fiberwise_of_maps_to (g := fun e : Γ.E ↦ (Γ.src e, Γ.tgt e))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ _ ↦ ?_
  have hcard : (Finset.univ.filter fun e : Γ.E ↦ (Γ.src e, Γ.tgt e) = (u, v)).card =
      {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [Prod.ext_iff]
  calc
    ∑ e ∈ Finset.univ.filter (fun e : Γ.E ↦ (Γ.src e, Γ.tgt e) = (u, v)), h (Γ.src e) (Γ.tgt e)
        = ∑ _e ∈ Finset.univ.filter (fun e : Γ.E ↦ (Γ.src e, Γ.tgt e) = (u, v)), h u v :=
          Finset.sum_congr rfl fun e he ↦ by
            obtain ⟨hu, hv⟩ := Prod.mk.inj (Finset.mem_filter.mp he).2; rw [hu, hv]
    _ = {e : Γ.E | Γ.src e = u ∧ Γ.tgt e = v}.ncard • h u v := by rw [Finset.sum_const, hcard]

/-- Random-walk normalized adjacency matrix of a Serre multigraph `Γ`, with `(u, v)` entry
`(Γ.outDegree u)⁻¹ * Γ.adjMatrix ℝ u v` when `Γ.outDegree u ≠ 0` and `0` otherwise. -/
noncomputable def normAdjMatrix (Γ : SerreGraph.{u, v}) : Matrix Γ.V Γ.V ℝ :=
  Matrix.of fun u v ↦
    if Γ.outDegree u = 0 then 0 else (Γ.outDegree u : ℝ)⁻¹ * Γ.adjMatrix ℝ u v

/-- Definitional unfolding of `TauCeti.SerreGraph.normAdjMatrix`. -/
theorem normAdjMatrix_def (Γ : SerreGraph.{u, v}) :
    Γ.normAdjMatrix = Matrix.of fun u v ↦
      if Γ.outDegree u = 0 then 0 else (Γ.outDegree u : ℝ)⁻¹ * Γ.adjMatrix ℝ u v := (rfl)

@[simp, grind =]
theorem normAdjMatrix_apply (Γ : SerreGraph.{u, v}) (u v : Γ.V) :
    Γ.normAdjMatrix u v =
      if Γ.outDegree u = 0 then 0 else (Γ.outDegree u : ℝ)⁻¹ * Γ.adjMatrix ℝ u v := (rfl)

/-- On a `d`-regular Serre multigraph with `0 < d`, `Γ.normAdjMatrix = d⁻¹ • Γ.adjMatrix ℝ`. -/
theorem normAdjMatrix_of_isRegularOfDegree {Γ : SerreGraph.{u, v}} {d : ℕ}
    (hd : 0 < d) (hreg : Γ.IsRegularOfDegree d) :
    Γ.normAdjMatrix = (d : ℝ)⁻¹ • Γ.adjMatrix ℝ := by
  ext u v; simp [normAdjMatrix_apply, hreg.2 u, hd.ne']

/-- On any `d`-regular Serre multigraph, `Γ.normAdjMatrix` is symmetric. -/
theorem isSymm_normAdjMatrix_of_isRegularOfDegree {Γ : SerreGraph.{u, v}} {d : ℕ}
    (hreg : Γ.IsRegularOfDegree d) : Γ.normAdjMatrix.IsSymm := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : Γ.normAdjMatrix = 0 := by ext u v; simp [normAdjMatrix_apply, hreg.2 u]
    rw [hzero]; exact Matrix.isSymm_zero
  · rw [normAdjMatrix_of_isRegularOfDegree hd hreg]; exact (Γ.isSymm_adjMatrix ℝ).smul _

/-- Normalized Laplacian spectral gap of a vertex-finite Serre multigraph `Γ` on the mean-zero
complex `ℓ²` subspace `{f : Γ.V → ℂ | ∑ u, f u = 0 ∧ ∑ u, ‖f u‖ ^ 2 = 1}`, set equal to `0` when
`Γ.E` is empty (or when `|Γ.V| ≤ 1`). -/
noncomputable def spectralGap (Γ : SerreGraph.{u, v}) [Finite Γ.V] : ℝ := by
  classical
  let _ := Fintype.ofFinite Γ.V
  exact if IsEmpty Γ.E then 0 else
    sInf {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
      r = 1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re}

/-- Unfolding of `TauCeti.SerreGraph.spectralGap` under `Fintype Γ.V`. -/
theorem spectralGap_def (Γ : SerreGraph.{u, v}) [Fintype Γ.V]
    [Decidable (IsEmpty Γ.E)] :
    Γ.spectralGap =
      if IsEmpty Γ.E then 0 else
        sInf {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
          r = 1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re} := by
  dsimp only [spectralGap]
  have hfin : Fintype.ofFinite Γ.V = ‹Fintype Γ.V› := Subsingleton.elim _ _
  have hdec : Classical.propDecidable (IsEmpty Γ.E) = ‹Decidable (IsEmpty Γ.E)› :=
    Subsingleton.elim _ _
  rw [hfin, hdec]

@[simp]
theorem spectralGap_of_isEmpty (Γ : SerreGraph.{u, v}) [Finite Γ.V] [IsEmpty Γ.E] :
    Γ.spectralGap = 0 := by
  classical
  let _ := Fintype.ofFinite Γ.V
  simp only [spectralGap_def, ‹IsEmpty Γ.E›, ↓reduceIte]

private theorem spectralGap_of_subsingleton (Γ : SerreGraph.{u, v}) [Finite Γ.V]
    [Subsingleton Γ.V] : Γ.spectralGap = 0 := by
  classical
  let _ := Fintype.ofFinite Γ.V
  rw [spectralGap_def]
  split_ifs with hemp
  · rfl
  · have hset :
        {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
          r = 1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re} = ∅ := by
      ext r; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, hf0, hf1, _⟩
      rcases isEmpty_or_nonempty Γ.V with hV | hne
      · simp at hf1
      · obtain ⟨u₀⟩ := hne
        have : Unique Γ.V := uniqueOfSubsingleton u₀
        rw [Fintype.sum_unique] at hf0 hf1; simp [hf0] at hf1
    rw [hset, Real.sInf_empty]

private theorem sum_darts_norm_sq {Γ : SerreGraph.{u, v}} [Fintype Γ.V] [Fintype Γ.E] {d : ℕ}
    (hreg : Γ.IsRegularOfDegree d) (f : Γ.V → ℂ) (hf1 : ∑ u : Γ.V, ‖f u‖ ^ 2 = 1) :
    (∑ e : Γ.E, ‖f (Γ.src e)‖ ^ 2 = (d : ℝ)) ∧ (∑ e : Γ.E, ‖f (Γ.tgt e)‖ ^ 2 = (d : ℝ)) := by
  have hval : ∑ u : Γ.V, Γ.outDegree u • ‖f u‖ ^ 2 = (d : ℝ) := by
    calc
      ∑ u : Γ.V, Γ.outDegree u • ‖f u‖ ^ 2 = ∑ u : Γ.V, (d : ℝ) * ‖f u‖ ^ 2 :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hreg.2 u, nsmul_eq_mul]
      _ = (d : ℝ) * ∑ u : Γ.V, ‖f u‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (d : ℝ) := by rw [hf1, mul_one]
  exact ⟨(sum_darts_by_src Γ _).trans hval, (sum_darts_by_tgt Γ _).trans hval⟩

private theorem dirichlet_identity_of_isRegularOfDegree {Γ : SerreGraph.{u, v}}
    [Fintype Γ.V] [Fintype Γ.E] {d : ℕ} (hd : 0 < d) (hreg : Γ.IsRegularOfDegree d)
    (f : Γ.V → ℂ) (hf1 : ∑ u : Γ.V, ‖f u‖ ^ 2 = 1) :
    1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re =
      (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  obtain ⟨hsrc, htgt⟩ := sum_darts_norm_sq hreg f hf1
  have hsub_sq (z w : ℂ) : ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hcross : ∑ e : Γ.E, (f (Γ.tgt e) * star (f (Γ.src e))).re =
      ∑ u : Γ.V, ∑ v : Γ.V, Γ.adjMatrix ℝ u v * (f v * star (f u)).re := by
    rw [sum_darts_src_tgt Γ (fun u v ↦ (f v * star (f u)).re)]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [nsmul_eq_mul, adjMatrix_apply]
  have hexpand : ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2 =
      2 * (d : ℝ) - 2 * ∑ u : Γ.V, ∑ v : Γ.V, Γ.adjMatrix ℝ u v * (f v * star (f u)).re := by
    simp_rw [hsub_sq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, htgt, hsrc, ← Finset.mul_sum, hcross]; ring
  have hnorm_sum : ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re =
      (d : ℝ)⁻¹ * ∑ u : Γ.V, ∑ v : Γ.V, Γ.adjMatrix ℝ u v * (f v * star (f u)).re := by
    rw [normAdjMatrix_of_isRegularOfDegree hd hreg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_assoc]
  rw [hexpand, hnorm_sum]; field_simp [hd_ne]

private theorem exists_mean_zero_unit_fn {V : Type u} [Fintype V] [Nontrivial V] :
    ∃ f : V → ℂ, (∑ u : V, f u = 0) ∧ (∑ u : V, ‖f u‖ ^ 2 = 1) := by
  classical
  obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne V
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let f : V → ℂ := fun u ↦ if u = u₁ then c else if u = u₂ then -c else 0
  have hsum : ∑ u : V, f u = 0 := by
    rw [Fintype.sum_eq_add u₁ u₂ hne fun u ⟨hu1, hu2⟩ ↦ by simp [f, hu1, hu2]]
    simp [f, hne.symm]
  have hc_sq : ‖c‖ ^ 2 = (1 : ℝ) / 2 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    simp [c, Complex.norm_real, inv_pow, Real.sq_sqrt h2]
  have hnorm : ∑ u : V, ‖f u‖ ^ 2 = 1 := by
    rw [Fintype.sum_eq_add u₁ u₂ hne fun u ⟨hu1, hu2⟩ ↦ by simp [f, hu1, hu2]]
    simp only [f, ↓reduceIte, hne.symm, norm_neg, hc_sq]; norm_num
  exact ⟨f, hsum, hnorm⟩

/-- **Dirichlet form representation of the spectral gap.** On a `d`-regular finite Serre multigraph
with `0 < d` and at least two vertices, `Γ.spectralGap` equals the infimum of the normalized edge
Dirichlet energy `(2 * d)⁻¹ * ∑ e, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2` over unit mean-zero functions
`f : Γ.V → ℂ`. -/
theorem spectralGap_eq_sInf_dirichlet {Γ : SerreGraph.{u, v}} [Fintype Γ.V] [Fintype Γ.E]
    [Nontrivial Γ.V] {d : ℕ} (hd : 0 < d) (hreg : Γ.IsRegularOfDegree d) :
    Γ.spectralGap =
      sInf {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
        r = (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2} := by
  classical
  have _ : Nonempty Γ.E := nonempty_E_of_isRegularOfDegree_pos hd hreg
  have hnot_empty : ¬ IsEmpty Γ.E := not_isEmpty_of_nonempty Γ.E
  simp only [spectralGap_def, hnot_empty, ↓reduceIte]
  congr 1; ext r
  refine ⟨?_, ?_⟩ <;> rintro ⟨f, hf0, hf1, rfl⟩
  · exact ⟨f, hf0, hf1, dirichlet_identity_of_isRegularOfDegree hd hreg f hf1⟩
  · exact ⟨f, hf0, hf1, (dirichlet_identity_of_isRegularOfDegree hd hreg f hf1).symm⟩

/-- On any `d`-regular vertex-finite Serre multigraph, `0 ≤ Γ.spectralGap`. -/
theorem spectralGap_nonneg {Γ : SerreGraph.{u, v}} [Finite Γ.V] {d : ℕ}
    (hreg : Γ.IsRegularOfDegree d) : 0 ≤ Γ.spectralGap := by
  classical
  let _ := Fintype.ofFinite Γ.V
  have _ : Finite Γ.E := hreg.1
  let _ := Fintype.ofFinite Γ.E
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty Γ.E := isEmpty_E_of_isRegularOfDegree_zero hreg
    simp
  · rcases subsingleton_or_nontrivial Γ.V with hsub | hnt
    · rw [spectralGap_of_subsingleton]
    · rw [spectralGap_eq_sInf_dirichlet hd hreg]
      exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On any `d`-regular vertex-finite Serre multigraph, `Γ.spectralGap ≤ 2`. -/
theorem spectralGap_le_two {Γ : SerreGraph.{u, v}} [Finite Γ.V] {d : ℕ}
    (hreg : Γ.IsRegularOfDegree d) : Γ.spectralGap ≤ 2 := by
  classical
  let _ := Fintype.ofFinite Γ.V
  have _ : Finite Γ.E := hreg.1
  let _ := Fintype.ofFinite Γ.E
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsEmpty Γ.E := isEmpty_E_of_isRegularOfDegree_zero hreg
    simp
  · rcases subsingleton_or_nontrivial Γ.V with hsub | hnt
    · rw [spectralGap_of_subsingleton]; norm_num
    · rw [spectralGap_eq_sInf_dirichlet hd hreg]
      obtain ⟨f₀, hf₀_sum, hf₀_norm⟩ := exists_mean_zero_unit_fn (V := Γ.V)
      obtain ⟨hsrc, htgt⟩ := sum_darts_norm_sq hreg f₀ hf₀_norm
      let S_dir : Set ℝ :=
        {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
          r = (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2}
      have hbdd : BddBelow S_dir := ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
      refine (csInf_le hbdd ⟨f₀, hf₀_sum, hf₀_norm, rfl⟩).trans ?_
      have hterm (e : Γ.E) : ‖f₀ (Γ.tgt e) - f₀ (Γ.src e)‖ ^ 2 ≤
          2 * (‖f₀ (Γ.tgt e)‖ ^ 2 + ‖f₀ (Γ.src e)‖ ^ 2) := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (f₀ (Γ.tgt e)) (f₀ (Γ.src e))) 2
        nlinarith [sq_nonneg (‖f₀ (Γ.tgt e)‖ - ‖f₀ (Γ.src e)‖)]
      have hsum_le : ∑ e : Γ.E, ‖f₀ (Γ.tgt e) - f₀ (Γ.src e)‖ ^ 2 ≤ 4 * (d : ℝ) := by
        calc
          ∑ e : Γ.E, ‖f₀ (Γ.tgt e) - f₀ (Γ.src e)‖ ^ 2
              ≤ ∑ e : Γ.E, 2 * (‖f₀ (Γ.tgt e)‖ ^ 2 + ‖f₀ (Γ.src e)‖ ^ 2) :=
                Finset.sum_le_sum fun e _ ↦ hterm e
          _ = 2 * (∑ e : Γ.E, ‖f₀ (Γ.tgt e)‖ ^ 2 + ∑ e : Γ.E, ‖f₀ (Γ.src e)‖ ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = 4 * (d : ℝ) := by rw [htgt, hsrc]; ring
      exact (inv_mul_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mpr (by linarith)

/-- **Connectedness characterization via positive spectral gap.** A `d`-regular vertex-finite
Serre multigraph on at least two vertices has strictly positive spectral gap if and only if it is
connected. -/
theorem spectralGap_pos_iff_connected {Γ : SerreGraph.{u, v}} [Finite Γ.V]
    [Nontrivial Γ.V] {d : ℕ} (hreg : Γ.IsRegularOfDegree d) :
    0 < Γ.spectralGap ↔ Γ.Connected := by
  classical
  let _ := Fintype.ofFinite Γ.V
  have _ : Finite Γ.E := hreg.1
  let _ := Fintype.ofFinite Γ.E
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : IsEmpty Γ.E := isEmpty_E_of_isRegularOfDegree_zero hreg
    rw [spectralGap_of_isEmpty]
    refine ⟨fun h ↦ False.elim (lt_irrefl 0 h), fun hconn ↦ ?_⟩
    obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne Γ.V
    obtain ⟨p⟩ := (Γ.preconnected_iff.mp (Γ.connected_iff.mp hconn).2) u₁ u₂
    exact False.elim (hne (Γ.eq_of_path_of_forall_src_eq_tgt (fun e ↦ hemp.elim e) p))
  · rw [spectralGap_eq_sInf_dirichlet hd hreg]
    let S_dir : Set ℝ :=
      {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
        r = (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2}
    change 0 < sInf S_dir ↔ Γ.Connected
    refine ⟨fun hpos ↦ ?_, fun hconn ↦ ?_⟩
    · by_contra hdis
      have hnot_pre : ¬ Γ.Preconnected := fun hpre ↦
        hdis (Γ.connected_iff.mpr ⟨inferInstance, hpre⟩)
      rw [Γ.preconnected_iff] at hnot_pre
      push Not at hnot_pre
      obtain ⟨u₀, v₀, huv_empty⟩ := hnot_pre
      let C : Finset Γ.V := Finset.univ.filter fun x ↦ Nonempty (Γ.Path u₀ x)
      have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, ⟨Quiver.Path.nil⟩⟩
      have hv₀C : v₀ ∉ C := fun hv ↦ huv_empty.false (Finset.mem_filter.mp hv).2.some
      have hC_lt : C.card < Fintype.card Γ.V :=
        Finset.card_lt_card ⟨Finset.subset_univ C, fun hsub ↦ hv₀C (hsub (Finset.mem_univ v₀))⟩
      have hC_closed (e : Γ.E) : Γ.src e ∈ C ↔ Γ.tgt e ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p⟩ ↦ ⟨p.cons (Γ.dart e)⟩,
          fun ⟨q⟩ ↦ ⟨q.cons ⟨Γ.rev e, Γ.src_rev e, Γ.tgt_rev e⟩⟩⟩
      let a : ℝ := ((Fintype.card Γ.V - C.card : ℕ) : ℝ)
      let b : ℝ := -(C.card : ℝ)
      let g : Γ.V → ℝ := fun x ↦ if x ∈ C then a else b
      have hsum_g : ∑ x : Γ.V, g x = 0 := by
        rw [← Finset.sum_add_sum_compl C]
        have h1 : ∑ x ∈ C, g x = (C.card : ℝ) * a := by
          calc
            ∑ x ∈ C, g x = ∑ _x ∈ C, a := Finset.sum_congr rfl fun x hx ↦ by simp [g, hx]
            _ = (C.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ x ∈ Cᶜ, g x = a * b := by
          calc
            ∑ x ∈ Cᶜ, g x = ∑ _x ∈ Cᶜ, b :=
              Finset.sum_congr rfl fun x hx ↦ by simp [g, Finset.mem_compl.mp hx]
            _ = a * b := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl]
        rw [h1, h2]; dsimp only [b]; ring
      have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
      let N : ℝ := ∑ x : Γ.V, (g x) ^ 2
      have hN_pos : 0 < N := by
        have hle := Finset.single_le_sum (f := fun x ↦ (g x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u₀)
        have hgu₀ : g u₀ = a := by simp [g, hu₀C]
        nlinarith
      let f : Γ.V → ℂ := fun x ↦ (((Real.sqrt N)⁻¹ * g x : ℝ) : ℂ)
      have hf_sum : ∑ x : Γ.V, f x = 0 := by
        simp only [f, ← Complex.ofReal_sum, ← Finset.mul_sum, hsum_g, mul_zero, Complex.ofReal_zero]
      have hf_norm : ∑ x : Γ.V, ‖f x‖ ^ 2 = 1 := by
        have hterm (x : Γ.V) : ‖f x‖ ^ 2 = N⁻¹ * (g x) ^ 2 := by
          simp [f, Complex.norm_real, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le, sq_abs]
        simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hN_pos.ne'
      have hf_edge (e : Γ.E) : f (Γ.tgt e) - f (Γ.src e) = 0 := by
        by_cases hs : Γ.src e ∈ C
        · simp [f, g, hs, (hC_closed e).mp hs]
        · simp [f, g, hs, mt (hC_closed e).mpr hs]
      have h0_mem : (0 : ℝ) ∈ S_dir := ⟨f, hf_sum, hf_norm, by simp [hf_edge]⟩
      have hbdd : BddBelow S_dir := ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
      exact (csInf_le hbdd h0_mem).not_gt hpos
    · let K : Set (EuclideanSpace ℂ Γ.V) :=
        {f : EuclideanSpace ℂ Γ.V | ∑ u : Γ.V, f u = 0} ∩ Metric.sphere 0 1
      have hK_closed : IsClosed {f : EuclideanSpace ℂ Γ.V | ∑ u : Γ.V, f u = 0} :=
        isClosed_eq (by fun_prop) continuous_const
      have hK_compact : IsCompact K :=
        (isCompact_sphere (0 : EuclideanSpace ℂ Γ.V) 1).inter_left hK_closed
      obtain ⟨f_wit, hf_wit_sum, hf_wit_norm⟩ := exists_mean_zero_unit_fn (V := Γ.V)
      let v_wit : EuclideanSpace ℂ Γ.V := WithLp.toLp 2 f_wit
      have hv_wit_mem : v_wit ∈ K := by
        refine ⟨hf_wit_sum, mem_sphere_zero_iff_norm.mpr ?_⟩
        have hsq : ‖v_wit‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq v_wit).trans hf_wit_norm
        nlinarith [norm_nonneg v_wit]
      let Φ : EuclideanSpace ℂ Γ.V → ℝ := fun f ↦
        (2 * (d : ℝ))⁻¹ * ∑ e : Γ.E, ‖f (Γ.tgt e) - f (Γ.src e)‖ ^ 2
      have hΦ_cont : Continuous Φ := by fun_prop
      obtain ⟨f₀, hf₀_mem, hf₀_min⟩ :=
        hK_compact.exists_isMinOn ⟨v_wit, hv_wit_mem⟩ hΦ_cont.continuousOn
      have hΦ_pos : 0 < Φ f₀ := by
        have hΦ_nn : 0 ≤ Φ f₀ :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine lt_of_le_of_ne hΦ_nn fun hzero ↦ ?_
        have hsum0 : ∑ e : Γ.E, ‖f₀ (Γ.tgt e) - f₀ (Γ.src e)‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hzero.symm).resolve_left (inv_ne_zero (by positivity))
        have hedge0 : ∀ e : Γ.E, f₀ (Γ.tgt e) = f₀ (Γ.src e) := fun e ↦
          sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
            (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 e (Finset.mem_univ e)
        have hpath_const : ∀ {x y : Γ.V}, Γ.Path x y → f₀ x = f₀ y := by
          intro x y p; induction p with
          | nil => rfl
          | cons _ e ih =>
            exact ih.trans ((congrArg f₀ e.property.1.symm).trans
              ((hedge0 e.val).symm.trans (congrArg f₀ e.property.2)))
        obtain ⟨⟨u₀⟩, hpre⟩ := Γ.connected_iff.mp hconn
        have hconst : ∀ u : Γ.V, f₀ u = f₀ u₀ := fun u ↦
          hpath_const ((Γ.preconnected_iff.mp hpre u u₀).some)
        have hcard_mul : (Fintype.card Γ.V : ℂ) * f₀ u₀ = 0 := by
          calc
            (Fintype.card Γ.V : ℂ) * f₀ u₀ = ∑ _u : Γ.V, f₀ u₀ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = ∑ u : Γ.V, f₀ u := Finset.sum_congr rfl fun u _ ↦ (hconst u).symm
            _ = 0 := hf₀_mem.1
        have hf₀_u₀ : f₀ u₀ = 0 :=
          (mul_eq_zero.mp hcard_mul).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        have hf₀_zero : f₀ = 0 := by ext u; rw [hconst u, hf₀_u₀, PiLp.zero_apply]
        have hnorm1 : ‖f₀‖ = 1 := mem_sphere_zero_iff_norm.mp hf₀_mem.2
        simp [hf₀_zero] at hnorm1
      refine hΦ_pos.trans_le (le_csInf ⟨Φ v_wit, f_wit, hf_wit_sum, hf_wit_norm, rfl⟩ ?_)
      rintro r ⟨f, hf0, hf1, rfl⟩
      let v : EuclideanSpace ℂ Γ.V := WithLp.toLp 2 f
      have hv_mem : v ∈ K := by
        refine ⟨hf0, mem_sphere_zero_iff_norm.mpr ?_⟩
        have hsq : ‖v‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq v).trans hf1
        nlinarith [norm_nonneg v]
      exact hf₀_min hv_mem

/-- Nonemptiness of `Finset.univ.erase i₀` for an orthonormal basis of `EuclideanSpace ℂ Γ.V` when
`Γ.V` is nontrivial. -/
theorem univ_erase_nonempty_of_orthonormalBasis {Γ : SerreGraph.{u, v}} [Fintype Γ.V]
    [Nontrivial Γ.V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ Γ.V)) (i₀ : ι) :
    (Finset.univ.erase i₀).Nonempty := by
  have hfr := Module.finrank_eq_card_basis b.toBasis
  rw [finrank_euclideanSpace] at hfr
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (hfr ▸ Fintype.one_lt_card)
  obtain ⟨j, hj⟩ := exists_ne i₀
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

/-- **Orthonormal eigenbasis formula for the spectral gap.** If `Γ` is a `d`-regular (`0 < d`)
finite Serre multigraph on at least two vertices and `b` is an orthonormal basis of
`EuclideanSpace ℂ Γ.V` with `b i₀` constant on `Γ.V` and `Γ.normAdjMatrix` acting on each `b i`
with real eigenvalue `lam i`, then `Γ.spectralGap = 1 - max_{i ≠ i₀} lam i`. -/
theorem spectralGap_eq_one_sub_sup_of_orthonormal_eigenbasis
    {Γ : SerreGraph.{u, v}} [Fintype Γ.V] [Nontrivial Γ.V] {d : ℕ}
    (hd : 0 < d) (hreg : Γ.IsRegularOfDegree d) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ Γ.V)) (i₀ : ι)
    (hb₀ : ∀ u v : Γ.V, b i₀ u = b i₀ v) (lam : ι → ℝ)
    (hlam : ∀ (i : ι) (u : Γ.V),
      ∑ v : Γ.V, (Γ.normAdjMatrix u v : ℂ) * b i v = (lam i : ℂ) * b i u) :
    Γ.spectralGap =
      1 - (Finset.univ.erase i₀).sup' (univ_erase_nonempty_of_orthonormalBasis b i₀) lam := by
  classical
  have _ : Finite Γ.E := hreg.1
  let _ := Fintype.ofFinite Γ.E
  have _ : Nonempty Γ.E := nonempty_E_of_isRegularOfDegree_pos hd hreg
  have hnot_empty : ¬ IsEmpty Γ.E := not_isEmpty_of_nonempty Γ.E
  simp only [spectralGap_def, hnot_empty, ↓reduceIte]
  let hne := univ_erase_nonempty_of_orthonormalBasis b i₀
  let s' : Finset ι := Finset.univ.erase i₀
  let M : ℝ := s'.sup' hne lam
  obtain ⟨u₀⟩ := (inferInstance : Nonempty Γ.V)
  have hc_ne : b i₀ u₀ ≠ 0 := fun hc0 ↦ by
    have hb₀_zero : b i₀ = 0 := by ext u; rw [hb₀ u u₀, hc0, PiLp.zero_apply]
    have h1 : ‖b i₀‖ = 1 := b.norm_eq_one i₀
    simp [hb₀_zero] at h1
  have hmean_iff (f : EuclideanSpace ℂ Γ.V) : (∑ u : Γ.V, f u = 0) ↔ b.repr f i₀ = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ u : Γ.V, f u = 0) ↔ ∑ u : Γ.V, f u * star (b i₀ u) = 0
    have hpull : ∑ u : Γ.V, f u * star (b i₀ u) = (∑ u : Γ.V, f u) * star (b i₀ u₀) :=
      (Finset.sum_congr rfl fun u _ ↦ by rw [hb₀ u u₀]).trans (Finset.sum_mul _ _ _).symm
    rw [hpull, mul_eq_zero, star_eq_zero]
    exact ⟨Or.inl, fun h ↦ h.resolve_right hc_ne⟩
  let T : EuclideanSpace ℂ Γ.V →ₗ[ℂ] EuclideanSpace ℂ Γ.V :=
    { toFun f := WithLp.toLp 2 fun u ↦ ∑ v : Γ.V, (Γ.normAdjMatrix u v : ℂ) * f v
      map_add' f g := by ext u; simp [mul_add, Finset.sum_add_distrib]
      map_smul' c f := by
        ext u; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hT_basis (i : ι) : T (b i) = (lam i : ℂ) • b i := by ext u; exact hlam i u
  have hquad (f : EuclideanSpace ℂ Γ.V) :
      ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re =
        ∑ i : ι, lam i * ‖b.repr f i‖ ^ 2 := by
    have hinner_lhs :
        (⟪f, T f⟫_ℂ).re = ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change ((∑ v : Γ.V, (Γ.normAdjMatrix u v : ℂ) * f v) * star (f u)).re = _
      rw [Finset.sum_mul, Complex.re_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [mul_assoc, Complex.re_ofReal_mul]
    have hTf : T f = ∑ i : ι, (b.repr f i * (lam i : ℂ)) • b i := by
      conv_lhs => rw [← b.sum_repr f, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hT_basis i, smul_smul]
    have hinner_rhs : (⟪f, T f⟫_ℂ).re = ∑ i : ι, lam i * ‖b.repr f i‖ ^ 2 := by
      rw [hTf]
      nth_rw 1 [← b.sum_repr f]
      rw [inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [inner_smul_left, inner_smul_right, b.inner_eq_zero hji]; simp)
        (fun hi ↦ False.elim (hi (Finset.mem_univ i))),
        inner_smul_left, inner_smul_right, b.inner_eq_one, mul_one]
      have hmul :
          (starRingEnd ℂ) (b.repr f i) * (b.repr f i * (lam i : ℂ)) =
            (lam i : ℂ) * ((‖b.repr f i‖ ^ 2 : ℝ) : ℂ) := by
        calc
          (starRingEnd ℂ) (b.repr f i) * (b.repr f i * (lam i : ℂ))
              = (lam i : ℂ) * (b.repr f i * (starRingEnd ℂ) (b.repr f i)) := by ring
          _ = (lam i : ℂ) * ((‖b.repr f i‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hinner_lhs.symm.trans hinner_rhs
  let S_spec : Set ℝ :=
    {r : ℝ | ∃ f : Γ.V → ℂ, (∑ u : Γ.V, f u = 0) ∧ (∑ u : Γ.V, ‖f u‖ ^ 2 = 1) ∧
      r = 1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re}
  have hlb : ∀ r ∈ S_spec, 1 - M ≤ r := by
    rintro r ⟨f_raw, hf0, hf1, rfl⟩
    let f : EuclideanSpace ℂ Γ.V := WithLp.toLp 2 f_raw
    have hc0 : b.repr f i₀ = 0 := (hmean_iff f).mp hf0
    have hparseval : ∑ i ∈ s', ‖b.repr f i‖ ^ 2 = 1 := by
      have hfull : ∑ i : ι, ‖b.repr f i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
        exact hf1
      rwa [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖b.repr f i‖ ^ 2) (Finset.mem_univ i₀),
        hc0, norm_zero, sq, mul_zero, zero_add] at hfull
    have hq_erase :
        ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f_raw v * star (f_raw u)).re =
          ∑ i ∈ s', lam i * ‖b.repr f i‖ ^ 2 := by
      change ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (f v * star (f u)).re = _
      rw [hquad f, ← Finset.add_sum_erase Finset.univ (fun i ↦ lam i * ‖b.repr f i‖ ^ 2)
        (Finset.mem_univ i₀), hc0, norm_zero, sq, mul_zero, mul_zero, zero_add]
    have hle_M : ∑ i ∈ s', lam i * ‖b.repr f i‖ ^ 2 ≤ M :=
      (Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' lam hi) (sq_nonneg _)).trans_eq
        (by rw [← Finset.mul_sum, hparseval, mul_one])
    linarith
  obtain ⟨i_max, hi_max_mem, hi_max_eq⟩ := Finset.exists_mem_eq_sup' hne lam
  have hi_ne : i_max ≠ i₀ := (Finset.mem_erase.mp hi_max_mem).1
  have hmem_max : 1 - M ∈ S_spec := by
    refine ⟨fun u ↦ b i_max u, ?_, ?_, ?_⟩
    · rw [hmean_iff (b i_max), OrthonormalBasis.repr_apply_apply, b.inner_eq_ite]
      simp [hi_ne.symm]
    · rw [← EuclideanSpace.norm_sq_eq, b.norm_eq_one i_max, one_pow]
    · change 1 - M =
          1 - ∑ u : Γ.V, ∑ v : Γ.V, Γ.normAdjMatrix u v * (b i_max v * star (b i_max u)).re
      rw [hquad (b i_max), Finset.sum_eq_single i_max
        (fun j _ hji ↦ by rw [OrthonormalBasis.repr_apply_apply, b.inner_eq_ite]; simp [hji])
        (fun hi ↦ False.elim (hi (Finset.mem_univ i_max)))]
      rw [OrthonormalBasis.repr_apply_apply, b.inner_eq_one, norm_one, one_pow, mul_one]
      dsimp only [M, s']
      rw [hi_max_eq]
  exact le_antisymm (csInf_le ⟨1 - M, hlb⟩ hmem_max) (le_csInf ⟨1 - M, hmem_max⟩ hlb)

/-- A vertex-finite Serre multigraph `Γ` is an `ε`-expander if its normalized spectral gap is at
least `ε`. -/
def IsExpander (Γ : SerreGraph.{u, v}) [Finite Γ.V] (ε : ℝ) : Prop :=
  ε ≤ Γ.spectralGap

/-- Definitional unfolding of `TauCeti.SerreGraph.IsExpander`. -/
theorem isExpander_def (Γ : SerreGraph.{u, v}) [Finite Γ.V] (ε : ℝ) :
    Γ.IsExpander ε ↔ ε ≤ Γ.spectralGap := Iff.rfl

@[simp, grind =]
theorem isExpander_iff {Γ : SerreGraph.{u, v}} [Finite Γ.V] {ε : ℝ} :
    Γ.IsExpander ε ↔ ε ≤ Γ.spectralGap := Iff.rfl

/-- Antitonicity of `TauCeti.SerreGraph.IsExpander` in the expansion threshold `ε₁ ≤ ε₂`. -/
theorem IsExpander.mono {Γ : SerreGraph.{u, v}} [Finite Γ.V] {ε₁ ε₂ : ℝ}
    (h : Γ.IsExpander ε₂) (hle : ε₁ ≤ ε₂) : Γ.IsExpander ε₁ :=
  hle.trans h

/-- Natural-number diameter of a vertex-finite Serre multigraph `Γ`, defined as the supremum of
`Γ.dist u v` over all vertex pairs `(u, v)` (`0` when `Γ.V` is empty or pairs are unreachable). -/
noncomputable def diam (Γ : SerreGraph.{u, v}) [Finite Γ.V] : ℕ :=
  let _ := Fintype.ofFinite Γ.V
  Finset.univ.sup fun p : Γ.V × Γ.V ↦ Γ.dist p.1 p.2

/-- Definitional unfolding of `TauCeti.SerreGraph.diam`. -/
theorem diam_def (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    Γ.diam = sSup (insert 0 (Set.range fun p : Γ.V × Γ.V ↦ Γ.dist p.1 p.2)) := by
  let _ := Fintype.ofFinite Γ.V
  rw [diam]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p _ ↦ le_csSup ((Set.finite_range _).insert 0).bddAbove ?_
    exact Set.mem_insert_of_mem 0 ⟨p, rfl⟩
  · refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro _ (rfl | ⟨p, rfl⟩)
    · exact Nat.zero_le _
    · exact Finset.le_sup (f := fun q : Γ.V × Γ.V ↦ Γ.dist q.1 q.2) (Finset.mem_univ p)

/-- Every pairwise distance `Γ.dist u v` is bounded above by `Γ.diam`. -/
theorem dist_le_diam (Γ : SerreGraph.{u, v}) [Finite Γ.V] (u v : Γ.V) :
    Γ.dist u v ≤ Γ.diam := by
  let _ := Fintype.ofFinite Γ.V
  exact Finset.le_sup (f := fun p : Γ.V × Γ.V ↦ Γ.dist p.1 p.2) (Finset.mem_univ (u, v))

/-- Characterization of upper bounds on `Γ.diam`. -/
theorem diam_le_iff {Γ : SerreGraph.{u, v}} [Finite Γ.V] {k : ℕ} :
    Γ.diam ≤ k ↔ ∀ u v : Γ.V, Γ.dist u v ≤ k := by
  let _ := Fintype.ofFinite Γ.V
  rw [diam, Finset.sup_le_iff]
  exact ⟨fun h u v ↦ h (u, v) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- In any nonempty vertex-finite Serre multigraph, some pair of vertices realizes `Γ.diam`. -/
theorem exists_dist_eq_diam (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Nonempty Γ.V] :
    ∃ u v : Γ.V, Γ.dist u v = Γ.diam := by
  let _ := Fintype.ofFinite Γ.V
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Γ.V × Γ.V))
    Finset.univ_nonempty fun p : Γ.V × Γ.V ↦ Γ.dist p.1 p.2
  exact ⟨p.1, p.2, hp.symm⟩

end TauCeti.SerreGraph

/-! ### Cayley Serre multigraphs, DHRV inequalities, and abelian character diagonalization -/

namespace Group

/-- The `2|S|`-regular Cayley Serre multigraph `Cay(G, S)` of a group `G` with respect to a subset
`S : Set G`, with vertex type `G`, dart type `G × S × Bool`, source `(g, s, b) ↦ g`, and reversal
`(g, s, true) ↦ (g * s, s, false)`, `(g, s, false) ↦ (g * s⁻¹, s, true)`. -/
@[expose, instance_reducible] def cayleyMultigraph (G : Type u) [Group G] (S : Set G) :
    TauCeti.SerreGraph.{u, u} where
  V := G
  E := G × S × Bool
  src e := e.1
  rev e := if e.2.2 then (e.1 * e.2.1.val, e.2.1, false) else (e.1 * e.2.1.val⁻¹, e.2.1, true)
  rev_rev := by rintro ⟨g, s, _ | _⟩ <;> simp
  rev_ne := by rintro ⟨g, s, _ | _⟩ <;> simp

@[simp]
theorem cayleyMultigraph_src (G : Type u) [Group G] (S : Set G) (e : G × S × Bool) :
    (cayleyMultigraph G S).src e = e.1 := (rfl)

@[simp]
theorem cayleyMultigraph_rev_true (G : Type u) [Group G] (S : Set G) (g : G) (s : S) :
    (cayleyMultigraph G S).rev (g, s, true) = (g * s.val, s, false) := (rfl)

@[simp]
theorem cayleyMultigraph_rev_false (G : Type u) [Group G] (S : Set G) (g : G) (s : S) :
    (cayleyMultigraph G S).rev (g, s, false) = (g * s.val⁻¹, s, true) := (rfl)

@[simp]
theorem cayleyMultigraph_tgt_true (G : Type u) [Group G] (S : Set G) (g : G) (s : S) :
    (cayleyMultigraph G S).tgt (g, s, true) = g * s.val := (rfl)

@[simp]
theorem cayleyMultigraph_tgt_false (G : Type u) [Group G] (S : Set G) (g : G) (s : S) :
    (cayleyMultigraph G S).tgt (g, s, false) = g * s.val⁻¹ := (rfl)

/-- Vertex finiteness instance for `Group.cayleyMultigraph`. -/
instance instFiniteCayleyMultigraphV (G : Type u) [Group G] [Finite G] (S : Set G) :
    Finite (cayleyMultigraph G S).V :=
  inferInstanceAs (Finite G)

/-- Dart finiteness instance for `Group.cayleyMultigraph`. -/
instance instFiniteCayleyMultigraphE (G : Type u) [Group G] [Finite G] (S : Set G) :
    Finite (cayleyMultigraph G S).E := by
  have : Finite S := Set.toFinite S
  exact inferInstanceAs (Finite (G × S × Bool))

/-- Vertex `Fintype` instance for `Group.cayleyMultigraph`. -/
instance instFintypeCayleyMultigraphV (G : Type u) [Group G] [Fintype G] (S : Set G) :
    Fintype (cayleyMultigraph G S).V :=
  inferInstanceAs (Fintype G)

/-- Dart `Fintype` instance for `Group.cayleyMultigraph`. -/
instance instFintypeCayleyMultigraphE (G : Type u) [Group G] [Fintype G] (S : Set G)
    [Fintype S] : Fintype (cayleyMultigraph G S).E :=
  inferInstanceAs (Fintype (G × S × Bool))

/-- For a finite group `G` and subset `S : Set G`, `cayleyMultigraph G S` is
`(2 * S.ncard)`-regular. -/
theorem isRegularOfDegree_cayleyMultigraph (G : Type u) [Group G] [Finite G] (S : Set G) :
    (cayleyMultigraph G S).IsRegularOfDegree (2 * S.ncard) := by
  classical
  let _ := Fintype.ofFinite G
  refine ⟨inferInstance, fun g ↦ ?_⟩
  rw [TauCeti.SerreGraph.outDegree_eq_card_filter]
  let φ : S × Bool ↪ G × S × Bool :=
    ⟨fun p ↦ (g, p.1, p.2), fun p q h ↦ by cases p; cases q; simpa using h⟩
  have hfilter : (Finset.univ.filter fun e : G × S × Bool ↦ e.1 = g) = Finset.univ.map φ := by
    ext ⟨x, s, b⟩; simp [φ, eq_comm]
  change (Finset.univ.filter fun e : G × S × Bool ↦ e.1 = g).card = 2 * S.ncard
  rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    Set.ncard_eq_toFinset_card']
  simp [mul_comm]

/-- Finset specialization of `Group.isRegularOfDegree_cayleyMultigraph`. -/
theorem isRegularOfDegree_cayleyMultigraph_coe (G : Type u) [Group G] [Finite G] (F : Finset G) :
    (cayleyMultigraph G (F : Set G)).IsRegularOfDegree (2 * F.card) := by
  simpa [Set.ncard_coe_finset] using isRegularOfDegree_cayleyMultigraph G (F : Set G)

private theorem nonempty_path_cayleyMultigraph_iff {G : Type u} [Group G] {S : Set G} {u v : G} :
    Nonempty ((cayleyMultigraph G S).Path u v) ↔ u⁻¹ * v ∈ Subgroup.closure S := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨p⟩
    induction p with
    | nil => simp
    | @cons x y p' e ih =>
      obtain ⟨⟨g, s, b⟩, rfl, htgt⟩ := e
      cases b
      · simp only [cayleyMultigraph_tgt_false] at htgt; subst htgt
        rw [show u⁻¹ * (g * s.val⁻¹) = (u⁻¹ * g) * s.val⁻¹ by group]
        exact mul_mem ih (inv_mem (Subgroup.subset_closure s.property))
      · simp only [cayleyMultigraph_tgt_true] at htgt; subst htgt
        rw [show u⁻¹ * (g * s.val) = (u⁻¹ * g) * s.val by group]
        exact mul_mem ih (Subgroup.subset_closure s.property)
  · suffices hgen : ∀ x ∈ Subgroup.closure S, ∀ a : G,
        Nonempty ((cayleyMultigraph G S).Path a (a * x)) by
      simpa using hgen (u⁻¹ * v) hmem u
    intro x hx
    refine Subgroup.closure_induction
      (fun s hs a ↦ ⟨((cayleyMultigraph G S).dart (a, ⟨s, hs⟩, true)).toPath⟩)
      (fun a ↦ by simpa using ⟨Quiver.Path.nil⟩)
      (fun x y _ _ ihx ihy a ↦ by
        obtain ⟨px⟩ := ihx a; obtain ⟨py⟩ := ihy (a * x)
        rw [← mul_assoc]; exact ⟨px.comp py⟩)
      (fun x _ ihx a ↦ by
        obtain ⟨px⟩ := ihx (a * x⁻¹)
        rw [inv_mul_cancel_right] at px; exact ⟨px.reverse⟩) hx

/-- `cayleyMultigraph G S` is connected if and only if `S` generates `G`. -/
theorem connected_cayleyMultigraph_iff (G : Type u) [Group G] (S : Set G) :
    (cayleyMultigraph G S).Connected ↔ Subgroup.closure S = ⊤ := by
  rw [TauCeti.SerreGraph.connected_iff, TauCeti.SerreGraph.preconnected_iff]
  refine ⟨fun ⟨_, hpre⟩ ↦ eq_top_iff.mpr fun g _ ↦ ?_, fun htop ↦ ⟨⟨1⟩, fun u v ↦ ?_⟩⟩
  · simpa using nonempty_path_cayleyMultigraph_iff.mp (hpre 1 g)
  · exact nonempty_path_cayleyMultigraph_iff.mpr (htop ▸ Subgroup.mem_top _)

private theorem exists_walk_mulCayley_le_length {G : Type u} [Group G] {S : Set G} {u v : G}
    (p : (cayleyMultigraph G S).Path u v) :
    ∃ w : (SimpleGraph.mulCayley S).Walk u v, w.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons x y p' e ih =>
    obtain ⟨w', hw'⟩ := ih
    by_cases hxy : x = y
    · subst hxy; exact ⟨w', hw'.trans (Nat.le_succ _)⟩
    · have hadj : (SimpleGraph.mulCayley S).Adj x y := by
        rw [SimpleGraph.mulCayley_adj]
        refine ⟨hxy, ?_⟩
        obtain ⟨⟨g, s, b⟩, rfl, htgt⟩ := e
        cases b
        · simp only [cayleyMultigraph_tgt_false] at htgt; subst htgt; right; simp [s.property]
        · simp only [cayleyMultigraph_tgt_true] at htgt; subst htgt; left; simp [s.property]
      refine ⟨w'.append hadj.toWalk, ?_⟩
      have hlen1 : (w'.append hadj.toWalk).length = w'.length + 1 := by simp
      exact hlen1.trans_le (Nat.add_le_add_right hw' 1)

private theorem exists_path_cayleyMultigraph_eq_length {G : Type u} [Group G] {S : Set G} {u v : G}
    (w : (SimpleGraph.mulCayley S).Walk u v) :
    ∃ p : (cayleyMultigraph G S).Path u v, p.length = w.length := by
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hadj w' ih =>
    obtain ⟨p', hp'⟩ := ih
    obtain ⟨_, hmem | hmem⟩ := (SimpleGraph.mulCayley_adj S x y).mp hadj
    · let d : Quiver.Hom (V := (cayleyMultigraph G S).V) x y :=
        ⟨(x, ⟨x⁻¹ * y, hmem⟩, true), rfl, mul_inv_cancel_left x y⟩
      refine ⟨d.toPath.comp p', ?_⟩
      rw [Quiver.Path.length_comp, hp', SimpleGraph.Walk.length_cons]
      change 1 + w'.length = w'.length + 1; omega
    · let d : Quiver.Hom (V := (cayleyMultigraph G S).V) x y :=
        ⟨(x, ⟨y⁻¹ * x, hmem⟩, false), rfl, by change x * (y⁻¹ * x)⁻¹ = y; group⟩
      refine ⟨d.toPath.comp p', ?_⟩
      rw [Quiver.Path.length_comp, hp', SimpleGraph.Walk.length_cons]
      change 1 + w'.length = w'.length + 1; omega

/-- Shortest-path distances in `Group.cayleyMultigraph G S` and `SimpleGraph.mulCayley S` agree
identically on all pairs of group elements (both returning `0` when unreachable). -/
theorem cayleyMultigraph_dist_eq_mulCayley_dist (G : Type u) [Group G] (S : Set G) (u v : G) :
    (cayleyMultigraph G S).dist u v = (SimpleGraph.mulCayley S).dist u v := by
  rcases isEmpty_or_nonempty ((cayleyMultigraph G S).Path u v) with hemp | hne
  · have hnot_reach : ¬ (SimpleGraph.mulCayley S).Reachable u v := fun ⟨w⟩ ↦ by
      obtain ⟨p, _⟩ := exists_path_cayleyMultigraph_eq_length w
      exact hemp.false p
    rw [TauCeti.SerreGraph.dist_of_isEmpty hemp,
      SimpleGraph.dist_eq_zero_of_not_reachable hnot_reach]
  · have hreach : (SimpleGraph.mulCayley S).Reachable u v := by
      obtain ⟨p⟩ := hne; obtain ⟨w, _⟩ := exists_walk_mulCayley_le_length p; exact ⟨w⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      obtain ⟨p, hp⟩ := exists_path_cayleyMultigraph_eq_length w
      exact (TauCeti.SerreGraph.dist_le_length p).trans_eq (hp.trans hw)
    · obtain ⟨p, hp⟩ := TauCeti.SerreGraph.exists_length_eq_dist hne
      obtain ⟨w, hw⟩ := exists_walk_mulCayley_le_length p
      exact (SimpleGraph.dist_le w).trans (hw.trans_eq hp)

/-- Every pairwise distance in `SimpleGraph.mulCayley S` is bounded by the diameter of
`Group.cayleyMultigraph G S`. -/
theorem dist_mulCayley_le_diam_cayleyMultigraph (G : Type u) [Group G] [Finite G] (S : Set G)
    (u v : G) :
    (SimpleGraph.mulCayley S).dist u v ≤ (cayleyMultigraph G S).diam := by
  rw [← cayleyMultigraph_dist_eq_mulCayley_dist]
  exact (cayleyMultigraph G S).dist_le_diam u v

/-- Upper-bound characterization of `(Group.cayleyMultigraph G S).diam` in terms of
`SimpleGraph.mulCayley` distances. -/
theorem diam_cayleyMultigraph_le_iff_mulCayley {G : Type u} [Group G] [Finite G] {S : Set G}
    {k : ℕ} :
    (cayleyMultigraph G S).diam ≤ k ↔ ∀ u v : G, (SimpleGraph.mulCayley S).dist u v ≤ k :=
  TauCeti.SerreGraph.diam_le_iff.trans
    (forall₂_congr fun u v ↦ by rw [cayleyMultigraph_dist_eq_mulCayley_dist])

/-- Normalized spectral gap `gap(Cay(G, S))` of the `2|S|`-regular Cayley Serre multigraph of a
finite group `G` with respect to `S : Set G`. -/
noncomputable def cayleySpectralGap (G : Type u) [Group G] [Finite G] (S : Set G) : ℝ :=
  (cayleyMultigraph G S).spectralGap

/-- Definitional unfolding of `Group.cayleySpectralGap`. -/
theorem cayleySpectralGap_def (G : Type u) [Group G] [Finite G] (S : Set G) :
    cayleySpectralGap G S = (cayleyMultigraph G S).spectralGap := (rfl)

private theorem cayley_dirichlet_sum_eq {G : Type u} [Group G] [Fintype G] {S : Set G} [Fintype S]
    (f : G → ℂ) :
    ∑ e : (cayleyMultigraph G S).E,
        ‖f ((cayleyMultigraph G S).tgt e) - f ((cayleyMultigraph G S).src e)‖ ^ 2 =
      2 * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2 := by
  change ∑ e : G × S × Bool,
      ‖f ((cayleyMultigraph G S).tgt e) - f ((cayleyMultigraph G S).src e)‖ ^ 2 = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool, cayleyMultigraph_src,
    cayleyMultigraph_tgt_true, cayleyMultigraph_tgt_false, Finset.sum_add_distrib]
  have hinv_sum (s : S) :
      ∑ g : G, ‖f (g * s.val⁻¹) - f g‖ ^ 2 = ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.mulRight s.val)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change ‖f ((g * s.val) * s.val⁻¹) - f (g * s.val)‖ ^ 2 = _
    rw [mul_inv_cancel_right, norm_sub_rev]
  simp_rw [hinv_sum, ← two_mul]

private theorem cayleySpectralGap_eq_sInf {G : Type u} [Group G] [Fintype G] [Nontrivial G]
    {S : Set G} [Fintype S] (hS : S.Nonempty) :
    cayleySpectralGap G S =
      sInf {r : ℝ | ∃ f : G → ℂ, (∑ g : G, f g = 0) ∧ (∑ g : G, ‖f g‖ ^ 2 = 1) ∧
        r = (2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2} := by
  have hS_pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS
  have hd_pos : 0 < 2 * S.ncard := by omega
  rw [cayleySpectralGap_def,
    TauCeti.SerreGraph.spectralGap_eq_sInf_dirichlet hd_pos
      (isRegularOfDegree_cayleyMultigraph G S)]
  have hfactor (X : ℝ) : (2 * ((2 * S.ncard : ℕ) : ℝ))⁻¹ * (2 * X) = (2 * (S.ncard : ℝ))⁻¹ * X := by
    push_cast; ring
  congr 1; ext r
  refine ⟨?_, ?_⟩ <;> rintro ⟨f, hf0, hf1, rfl⟩
  · refine ⟨f, hf0, hf1, ?_⟩
    rw [cayley_dirichlet_sum_eq (G := G) (S := S) f]; exact hfactor _
  · refine ⟨f, hf0, hf1, ?_⟩
    rw [cayley_dirichlet_sum_eq (G := G) (S := S) f]; exact (hfactor _).symm

private theorem kazhdanConstant_sq_le_sum_cayley {G : Type u} [Group G] [Fintype G]
    {S : Set G} [Fintype S] (hS : S.Nonempty) (f : G → ℂ) (hf0 : ∑ g : G, f g = 0)
    (hf1 : ∑ g : G, ‖f g‖ ^ 2 = 1) :
    kazhdanConstant G S ^ 2 ≤ ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2 := by
  let φ : G →* Equiv.Perm G :=
    { toFun x := Equiv.mulRight x⁻¹
      map_one' := by ext g; simp
      map_mul' x y := by ext g; simp [Equiv.Perm.mul_def, mul_assoc] }
  let ρ := ContRepresentation.ofPerm φ
  have hρ : ρ.IsUnitary := ContRepresentation.isUnitary_ofPerm φ
  let v : EuclideanSpace ℂ G := WithLp.toLp 2 f
  have hv_orth : v ∈ ρ.invariantsᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hconst : ∀ g : G, w g = w 1 := fun g ↦
      ContRepresentation.ofPerm_invariant_eq_const
        (fun i j ↦ ⟨j⁻¹ * i, by change i * (j⁻¹ * i)⁻¹ = j; group⟩) hw g 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc
      ∑ g : G, v g * star (w g) = ∑ g : G, f g * star (w 1) :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hconst g]
      _ = (∑ g : G, f g) * star (w 1) := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hf0, zero_mul]
  let σ := hρ.invariantsOrthogonal
  let v' : ρ.invariantsᗮ := ⟨v, hv_orth⟩
  have hv'_norm : ‖v'‖ = 1 := by
    change ‖v‖ = 1
    have hsq : ‖v‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq v).trans hf1
    nlinarith [norm_nonneg v]
  obtain ⟨s₀, hs₀, hkaz⟩ := exists_mem_kazhdanConstant_mul_norm_le_of_finite hS σ
    hρ.isUnitary_invariantsOrthogonal hρ.invariants_invariantsOrthogonal v'
  rw [hv'_norm, mul_one, ← Submodule.norm_coe, AddSubgroupClass.coe_sub,
    ContRepresentation.IsUnitary.coe_invariantsOrthogonal_apply] at hkaz
  have hdisp_sq (s : G) : ‖ρ s v - v‖ ^ 2 = ∑ g : G, ‖f (g * s) - f g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change ‖ρ s v g - f g‖ ^ 2 = _
    rw [ContRepresentation.ofPerm_apply_apply]
    simp [φ, v]
  let s₀' : S := ⟨s₀, hs₀⟩
  let term : S → ℝ := fun s ↦ ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2
  calc
    kazhdanConstant G S ^ 2 ≤ ‖ρ s₀ v - v‖ ^ 2 :=
      pow_le_pow_left₀ (kazhdanConstant_nonneg G S) hkaz 2
    _ = term s₀' := hdisp_sq s₀
    _ ≤ ∑ s : S, term s :=
      Finset.single_le_sum (f := term) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ s₀')

/-- **de la Harpe–Robertson–Valette lower bound.** For any nontrivial finite group `G` and nonempty
subset `S ⊆ G`, `kazhdanConstant G S ^ 2 / (2 * S.ncard) ≤ cayleySpectralGap G S`. -/
theorem kazhdanConstant_sq_div_le_cayleySpectralGap {G : Type u} [Group G] [Finite G]
    [Nontrivial G] {S : Set G} (hS : S.Nonempty) :
    kazhdanConstant G S ^ 2 / (2 * (S.ncard : ℝ)) ≤ cayleySpectralGap G S := by
  classical
  let _ := Fintype.ofFinite G
  rw [cayleySpectralGap_eq_sInf hS]
  obtain ⟨f_wit, hf_wit0, hf_wit1⟩ := TauCeti.SerreGraph.exists_mean_zero_unit_fn (V := G)
  refine le_csInf ⟨_, f_wit, hf_wit0, hf_wit1, rfl⟩ ?_
  rintro r ⟨f, hf0, hf1, rfl⟩
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (kazhdanConstant_sq_le_sum_cayley hS f hf0 hf1)
    (inv_nonneg.mpr (by positivity))

private theorem cayleySpectralGap_mul_norm_sq_le {G : Type u} [Group G] [Fintype G] [Nontrivial G]
    {S : Set G} [Fintype S] (hS : S.Nonempty) (f : G → ℂ) (hf0 : ∑ g : G, f g = 0) :
    cayleySpectralGap G S * ∑ g : G, ‖f g‖ ^ 2 ≤
      (2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2 := by
  let N : ℝ := ∑ g : G, ‖f g‖ ^ 2
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
  · change cayleySpectralGap G S * N ≤ _
    rw [← hN0, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · let c : ℝ := (Real.sqrt N)⁻¹
    let f₁ : G → ℂ := fun g ↦ (c : ℂ) * f g
    have hf₁0 : ∑ g : G, f₁ g = 0 := by simp only [f₁, ← Finset.mul_sum, hf0, mul_zero]
    have hf₁1 : ∑ g : G, ‖f₁ g‖ ^ 2 = 1 := by
      have hterm (g : G) : ‖f₁ g‖ ^ 2 = N⁻¹ * ‖f g‖ ^ 2 := by
        simp [f₁, Complex.norm_real, mul_pow, c, inv_pow, Real.sq_sqrt hN_pos.le]
      simp_rw [hterm, ← Finset.mul_sum]; exact inv_mul_cancel₀ hN_pos.ne'
    have hbdd : BddBelow
        {r : ℝ | ∃ h : G → ℂ, (∑ g : G, h g = 0) ∧ (∑ g : G, ‖h g‖ ^ 2 = 1) ∧
          r = (2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ∑ g : G, ‖h (g * s.val) - h g‖ ^ 2} :=
      ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
    have hle := csInf_le hbdd ⟨f₁, hf₁0, hf₁1, rfl⟩
    rw [← cayleySpectralGap_eq_sInf hS] at hle
    have hscale (s : S) (g : G) :
        ‖f₁ (g * s.val) - f₁ g‖ ^ 2 = N⁻¹ * ‖f (g * s.val) - f g‖ ^ 2 := by
      rw [show f₁ (g * s.val) - f₁ g = (c : ℂ) * (f (g * s.val) - f g) by dsimp [f₁]; ring]
      simp [Complex.norm_real, mul_pow, c, inv_pow, Real.sq_sqrt hN_pos.le]
    simp_rw [hscale, ← Finset.mul_sum] at hle
    change cayleySpectralGap G S * N ≤ _
    have hN_ne : N ≠ 0 := hN_pos.ne'
    calc
      cayleySpectralGap G S * N
          ≤ ((2 * (S.ncard : ℝ))⁻¹ * (N⁻¹ * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2)) * N :=
            mul_le_mul_of_nonneg_right hle hN_pos.le
      _ = ((2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2) * (N⁻¹ * N) := by
            ring
      _ = (2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ∑ g : G, ‖f (g * s.val) - f g‖ ^ 2 := by
            rw [inv_mul_cancel₀ hN_ne, mul_one]

/-- **de la Harpe–Robertson–Valette upper bound.** For any nontrivial finite group `G` and nonempty
subset `S ⊆ G`, `cayleySpectralGap G S ≤ kazhdanConstant G S ^ 2 / 2`. -/
theorem cayleySpectralGap_le_kazhdanConstant_sq_div_two {G : Type u} [Group G] [Finite G]
    [Nontrivial G] {S : Set G} (hS : S.Nonempty) :
    cayleySpectralGap G S ≤ kazhdanConstant G S ^ 2 / 2 := by
  classical
  let _ := Fintype.ofFinite G
  set γ : ℝ := cayleySpectralGap G S
  have hγ_nn : 0 ≤ γ :=
    TauCeti.SerreGraph.spectralGap_nonneg (isRegularOfDegree_cayleyMultigraph G S)
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
  · rw [← hγ0]; positivity
  · let F : Finset G := S.toFinset
    have hF_coe : (F : Set G) = S := Set.coe_toFinset S
    let δ : ℝ := Real.sqrt (2 * γ)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hKP : (⊤ : Subgroup G).IsKazhdanPair.{u} F δ := by
      rw [Subgroup.isKazhdanPair_def]
      rintro H _ _ _ π hπ ⟨ξ, hξ1, hF⟩
      rw [ContRepresentation.invariants_restrict_top]
      by_contra hnot; push Not at hnot
      have hinv : π.invariants = ⊥ := eq_bot_iff.mpr fun v hv ↦
        not_not.mp fun hv0 ↦ hnot v hv0 hv
      have hsum_orbit : ∑ g : G, π g ξ = 0 := by
        have hmem : (∑ g : G, π g ξ) ∈ π.invariants := fun h ↦ by
          rw [map_sum]
          simp_rw [show ∀ g : G, π h (π g ξ) = π (h * g) ξ from fun g ↦ by
            rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]]
          exact Equiv.sum_comp (Equiv.mulLeft h) fun g ↦ π g ξ
        rwa [hinv, Submodule.mem_bot] at hmem
      let W : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : G ↦ π g ξ)
      have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      let b := stdOrthonormalBasis ℂ W
      let w : G → W := fun g ↦ ⟨π g ξ, Submodule.subset_span ⟨g, rfl⟩⟩
      let coeff : Fin (Module.finrank ℂ W) → G → ℂ := fun j g ↦ b.repr (w g) j
      have hcoeff_zero (j : Fin (Module.finrank ℂ W)) : ∑ g : G, coeff j g = 0 := by
        have hw_sum : ∑ g : G, w g = 0 := Subtype.ext (by simp [w, hsum_orbit])
        simp only [coeff, OrthonormalBasis.repr_apply_apply, ← inner_sum, hw_sum, inner_zero_right]
      have hnorm_sum :
          ∑ j : Fin (Module.finrank ℂ W), ∑ g : G, ‖coeff j g‖ ^ 2 = (Fintype.card G : ℝ) := by
        rw [Finset.sum_comm]
        have hg_norm (g : G) : ∑ j : Fin (Module.finrank ℂ W), ‖coeff j g‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
          change ‖π g ξ‖ ^ 2 = 1
          rw [hπ.norm_map, hξ1, one_pow]
        simp_rw [hg_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hdisp_sum :
          ∑ j : Fin (Module.finrank ℂ W), ∑ s : S, ∑ g : G,
            ‖coeff j (g * s.val) - coeff j g‖ ^ 2 =
              (Fintype.card G : ℝ) * ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2 := by
        calc
          ∑ j : Fin (Module.finrank ℂ W), ∑ s : S, ∑ g : G,
              ‖coeff j (g * s.val) - coeff j g‖ ^ 2
              = ∑ s : S, ∑ g : G, ∑ j : Fin (Module.finrank ℂ W),
                  ‖coeff j (g * s.val) - coeff j g‖ ^ 2 := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : S, ∑ _g : G, ‖π s.val ξ - ξ‖ ^ 2 := by
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
                have hdiff (j : Fin (Module.finrank ℂ W)) :
                    coeff j (g * s.val) - coeff j g = (b.repr (w (g * s.val) - w g)) j := by
                  rw [map_sub, PiLp.sub_apply]
                simp_rw [hdiff, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
                change ‖π (g * s.val) ξ - π g ξ‖ ^ 2 = ‖π s.val ξ - ξ‖ ^ 2
                rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
                  ← map_sub, hπ.norm_map]
          _ = (Fintype.card G : ℝ) * ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2 := by
                simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rw [Finset.mul_sum]
      have hray_sum :
          γ * (Fintype.card G : ℝ) ≤
            (2 * (S.ncard : ℝ))⁻¹ * ((Fintype.card G : ℝ) * ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2) := by
        conv_lhs => rw [← hnorm_sum, Finset.mul_sum]
        conv_rhs => rw [← hdisp_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ cayleySpectralGap_mul_norm_sq_le hS (coeff j)
          (hcoeff_zero j)
      have hcardG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have havg_ge : γ ≤ (2 * (S.ncard : ℝ))⁻¹ * ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2 := by
        refine le_of_mul_le_mul_right ?_ hcardG_pos
        linarith
      have _ : Nonempty S := hS.to_subtype
      have hsum_lt : ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2 < (S.ncard : ℝ) * (2 * γ) := by
        have hlt_each : ∀ s ∈ (Finset.univ : Finset S), ‖π s.val ξ - ξ‖ ^ 2 < 2 * γ := fun s _ ↦
          (pow_lt_pow_left₀ (hF s.val (Set.mem_toFinset.mpr s.property)) (norm_nonneg _)
            two_ne_zero).trans_eq (Real.sq_sqrt (by positivity))
        calc
          ∑ s : S, ‖π s.val ξ - ξ‖ ^ 2
              < ∑ _s : S, (2 * γ) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_each
          _ = (S.ncard : ℝ) * (2 * γ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hS_pos : 0 < 2 * (S.ncard : ℝ) := by
        have : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS; positivity
      exact havg_ge.not_gt ((inv_mul_lt_iff₀ hS_pos).mpr (by linarith))
    have hkaz_ge : δ ≤ kazhdanConstant G S := hF_coe ▸ kazhdanConstant_ge_of_isKazhdanPair hKP
    have hsq : 2 * γ ≤ kazhdanConstant G S ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ hδ_pos.le hkaz_ge 2)
    linarith

/-- **de la Harpe–Robertson–Valette two-sided comparison inequalities.** For any nontrivial finite
group `G` and nonempty subset `S ⊆ G`,
`kazhdanConstant G S ^ 2 / (2 * S.ncard) ≤ cayleySpectralGap G S ≤ kazhdanConstant G S ^ 2 / 2`. -/
theorem kazhdanConstant_sq_bounds_cayleySpectralGap {G : Type u} [Group G] [Finite G]
    [Nontrivial G] {S : Set G} (hS : S.Nonempty) :
    kazhdanConstant G S ^ 2 / (2 * (S.ncard : ℝ)) ≤ cayleySpectralGap G S ∧
      cayleySpectralGap G S ≤ kazhdanConstant G S ^ 2 / 2 :=
  ⟨kazhdanConstant_sq_div_le_cayleySpectralGap hS,
    cayleySpectralGap_le_kazhdanConstant_sq_div_two hS⟩

/-- Finset specialization of `Group.kazhdanConstant_sq_bounds_cayleySpectralGap`. -/
theorem kazhdanConstant_sq_bounds_cayleySpectralGap_coe {G : Type u} [Group G] [Finite G]
    [Nontrivial G] {F : Finset G} (hF : F.Nonempty) :
    kazhdanConstant G (F : Set G) ^ 2 / (2 * (F.card : ℝ)) ≤ cayleySpectralGap G (F : Set G) ∧
      cayleySpectralGap G (F : Set G) ≤ kazhdanConstant G (F : Set G) ^ 2 / 2 := by
  simpa [Set.ncard_coe_finset] using
    kazhdanConstant_sq_bounds_cayleySpectralGap (Finset.coe_nonempty.mpr hF)

/-- Nonemptiness of `Finset.univ.erase i₀` when `Fintype.card ι = Fintype.card A` for a nontrivial
finite type `A`. -/
theorem univ_erase_nonempty_of_card_eq {A : Type u} [Fintype A] [Nontrivial A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = Fintype.card A) (i₀ : ι) :
    (Finset.univ.erase i₀).Nonempty := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ Fintype.one_lt_card)
  obtain ⟨j, hj⟩ := exists_ne i₀
  exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩

/-- **Character diagonalization formula for finite abelian Cayley multigraphs.** For a nontrivial
finite commutative group `A`, nonempty `S : Finset A`, and a complete family of orthogonal unit-norm
characters `χ : ι → (A →* ℂ)` with `χ i₀ = 1`, the Cayley spectral gap equals
`1 - max_{i ≠ i₀} |S|⁻¹ * ∑ s ∈ S, Re (χ i s)`. -/
theorem cayleySpectralGap_eq_one_sub_sup_of_characters
    {A : Type u} [CommGroup A] [Fintype A] [Nontrivial A] {S : Finset A} (hS : S.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = Fintype.card A)
    (χ : ι → A →* ℂ) (hnorm : ∀ (i : ι) (a : A), ‖χ i a‖ = 1)
    (horth : ∀ i j : ι, i ≠ j → ∑ a : A, χ i a * star (χ j a) = 0)
    (i₀ : ι) (hi₀ : ∀ a : A, χ i₀ a = 1) :
    cayleySpectralGap A (S : Set A) =
      1 - (Finset.univ.erase i₀).sup' (univ_erase_nonempty_of_card_eq hcard i₀)
        (fun i ↦ (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ i s).re) := by
  classical
  have hcardA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℂ := ((Real.sqrt (Fintype.card A : ℝ))⁻¹ : ℝ)
  let e : ι → EuclideanSpace ℂ A := fun i ↦ WithLp.toLp 2 fun a ↦ c * χ i a
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    by_cases hij : i = j
    · subst hij
      have hc_sq : ‖c‖ ^ 2 = (Fintype.card A : ℝ)⁻¹ := by
        simp [c, Complex.norm_real, inv_pow, Real.sq_sqrt hcardA_pos.le]
      have hterm (a : A) : e i a * star (e i a) = (Fintype.card A : ℂ)⁻¹ := by
        change (c * χ i a) * star (c * χ i a) = _
        have h1 : (c * χ i a) * star (c * χ i a) = (c * star c) * (χ i a * star (χ i a)) := by
          rw [star_mul]; ring
        rw [h1]
        simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm i a,
          one_pow, Complex.ofReal_one, mul_one, hc_sq, Complex.ofReal_inv, Complex.ofReal_natCast]
      simp only [↓reduceIte]
      change ∑ a : A, e i a * star (e i a) = 1
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · simp only [hij, ↓reduceIte]
      have hpull : ∑ a : A, e j a * star (e i a) =
          (c * star c) * ∑ a : A, χ j a * star (χ i a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (c * χ j a) * star (c * χ i a) = _
        rw [star_mul]; ring
      change ∑ a : A, e j a * star (e i a) = 0
      rw [hpull, horth j i (Ne.symm hij), mul_zero]
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  let v_bas : Module.Basis ι ℂ (EuclideanSpace ℂ A) :=
    basisOfLinearIndependentOfCardEqFinrank he_ortho.linearIndependent
      (hcard.trans finrank_euclideanSpace.symm)
  have hv_coe : (v_bas : ι → EuclideanSpace ℂ A) = e :=
    coe_basisOfLinearIndependentOfCardEqFinrank he_ortho.linearIndependent _
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ A) := v_bas.toOrthonormalBasis (by rwa [hv_coe])
  have hb_coe : (b : ι → EuclideanSpace ℂ A) = e :=
    (Module.Basis.coe_toOrthonormalBasis _ _).trans hv_coe
  have hb₀ : ∀ a₁ a₂ : A, b i₀ a₁ = b i₀ a₂ := fun a₁ a₂ ↦ by
    rw [hb_coe]; change c * χ i₀ a₁ = c * χ i₀ a₂; rw [hi₀ a₁, hi₀ a₂]
  have hd_pos : 0 < 2 * S.card := by have := Finset.card_pos.mpr hS; omega
  have hreg : (cayleyMultigraph A (S : Set A)).IsRegularOfDegree (2 * S.card) :=
    isRegularOfDegree_cayleyMultigraph_coe A S
  let lam : ι → ℝ := fun i ↦ (S.card : ℝ)⁻¹ * ∑ s ∈ S, (χ i s).re
  have hlam : ∀ (i : ι) (a₁ : A),
      ∑ a₂ : A, ((cayleyMultigraph A (S : Set A)).normAdjMatrix a₁ a₂ : ℂ) * b i a₂ =
        (lam i : ℂ) * b i a₁ := by
    intro i a₁
    have hadj_act :
        ∑ a₂ : A, ((cayleyMultigraph A (S : Set A)).adjMatrix ℝ a₁ a₂ : ℂ) * b i a₂ =
          ∑ s ∈ S, (b i (a₁ * s) + b i (a₁ * s⁻¹)) := by
      have hdart_sum := TauCeti.SerreGraph.sum_darts_src_tgt (cayleyMultigraph A (S : Set A))
        (fun x y : A ↦ if x = a₁ then b i y else 0)
      have hrhs :
          ∑ x : A, ∑ y : A,
              {d : (cayleyMultigraph A (S : Set A)).E |
                (cayleyMultigraph A (S : Set A)).src d = x ∧
                (cayleyMultigraph A (S : Set A)).tgt d = y}.ncard •
                  (if x = a₁ then b i y else 0) =
            ∑ a₂ : A, ((cayleyMultigraph A (S : Set A)).adjMatrix ℝ a₁ a₂ : ℂ) * b i a₂ := by
        rw [Finset.sum_eq_single a₁ (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hx])
          (fun ha₁ ↦ False.elim (ha₁ (Finset.mem_univ a₁)))]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        simp [TauCeti.SerreGraph.adjMatrix_apply, nsmul_eq_mul]
      have hlhs :
          ∑ d : (cayleyMultigraph A (S : Set A)).E,
              (if (cayleyMultigraph A (S : Set A)).src d = a₁ then
                b i ((cayleyMultigraph A (S : Set A)).tgt d) else 0) =
            ∑ s ∈ S, (b i (a₁ * s) + b i (a₁ * s⁻¹)) := by
        let eqv : A × ↥(S : Set A) × Bool ≃ (cayleyMultigraph A (S : Set A)).E := Equiv.refl _
        rw [← eqv.sum_comp]
        change ∑ d : A × ↥(S : Set A) × Bool,
          (if d.1 = a₁ then b i ((cayleyMultigraph A (S : Set A)).tgt (eqv d)) else 0) = _
        rw [Fintype.sum_prod_type, Finset.sum_eq_single a₁
          (fun x _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hx])
          (fun ha₁ ↦ False.elim (ha₁ (Finset.mem_univ a₁)))]
        simp only [↓reduceIte]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        have hpair (s : S) :
            b i ((cayleyMultigraph A (S : Set A)).tgt (eqv (a₁, s, true))) +
              b i ((cayleyMultigraph A (S : Set A)).tgt (eqv (a₁, s, false))) =
            b i (a₁ * s.val) + b i (a₁ * s.val⁻¹) := rfl
        simp_rw [hpair]
        exact Finset.sum_attach S fun s ↦ b i (a₁ * s) + b i (a₁ * s⁻¹)
      exact hrhs.symm.trans (hdart_sum.symm.trans hlhs)
    rw [TauCeti.SerreGraph.normAdjMatrix_of_isRegularOfDegree hd_pos hreg]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, hadj_act]
    have hchar_inv (s : A) : χ i s⁻¹ = star (χ i s) := by
      rw [map_inv]; refine inv_eq_of_mul_eq_one_right ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm i s, one_pow,
        Complex.ofReal_one]
    have hchar_step (s : A) :
        b i (a₁ * s) + b i (a₁ * s⁻¹) = (2 * ((χ i s).re : ℂ)) * b i a₁ := by
      rw [hb_coe]
      change c * χ i (a₁ * s) + c * χ i (a₁ * s⁻¹) = (2 * ((χ i s).re : ℂ)) * (c * χ i a₁)
      rw [map_mul, map_mul, hchar_inv s,
        show c * (χ i a₁ * χ i s) + c * (χ i a₁ * star (χ i s)) =
          (χ i s + star (χ i s)) * (c * χ i a₁) by ring,
        Complex.star_def, Complex.add_conj]
      push_cast; ring
    simp_rw [hchar_step, ← Finset.sum_mul, ← Finset.mul_sum]
    have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    dsimp only [lam]; push_cast; field_simp [hS_ne]
  exact TauCeti.SerreGraph.spectralGap_eq_one_sub_sup_of_orthonormal_eigenbasis
    hd_pos hreg b i₀ hb₀ lam hlam

/-! ### Explicit evaluations and sharpness bounds on `Equiv.Perm (Fin n)` -/

/-- Exact evaluation on `Equiv.Perm (Fin 2)`: the Cayley Serre multigraph with respect to the
single transposition `{Equiv.swap 0 1}` achieves the maximal spectral gap `2`. -/
theorem cayleySpectralGap_perm_fin_two :
    cayleySpectralGap (Equiv.Perm (Fin 2)) {Equiv.swap 0 1} = 2 := by
  have : Nontrivial (Equiv.Perm (Fin 2)) :=
    ⟨⟨Equiv.swap 0 1, 1, fun h ↦ by
      simpa using congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h⟩⟩
  obtain ⟨hlb, hub⟩ :=
    kazhdanConstant_sq_bounds_cayleySpectralGap
      (Set.singleton_nonempty (Equiv.swap (0 : Fin 2) 1))
  rw [kazhdanConstant_perm_fin_two.1] at hlb hub
  rw [Set.ncard_singleton, Nat.cast_one] at hlb
  linarith

/-- **Coxeter-cycle spectral gap decay on `Equiv.Perm (Fin n)`.** For every `n ≥ 2`, the Cayley
Serre multigraph of `Equiv.Perm (Fin n)` on `{Equiv.swap 0 1, finRotate n}` has spectral gap at
most `2 * Real.pi ^ 2 / n ^ 2`. -/
theorem cayleySpectralGap_perm_swap_finRotate_le {n : ℕ} (hn : 2 ≤ n) :
    cayleySpectralGap (Equiv.Perm (Fin n))
      {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n} ≤
        2 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let S : Set (Equiv.Perm (Fin n)) := {Equiv.swap i₀ i₁, finRotate n}
  have : Nontrivial (Equiv.Perm (Fin n)) :=
    ⟨⟨Equiv.swap i₀ i₁, 1, fun h ↦ by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ i₀ : ℕ)) h
      simp [i₀, i₁] at h0⟩⟩
  have hub := cayleySpectralGap_le_kazhdanConstant_sq_div_two
    (⟨Equiv.swap i₀ i₁, Or.inl rfl⟩ : S.Nonempty)
  have hsq : kazhdanConstant (Equiv.Perm (Fin n)) S ^ 2 ≤ (2 * Real.pi / (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (kazhdanConstant_nonneg _ _) (kazhdanConstant_perm_swap_finRotate_le hn) 2
  calc
    cayleySpectralGap (Equiv.Perm (Fin n)) S
        ≤ kazhdanConstant (Equiv.Perm (Fin n)) S ^ 2 / 2 := hub
    _ ≤ (2 * Real.pi / (n : ℝ)) ^ 2 / 2 := by linarith
    _ = 2 * Real.pi ^ 2 / (n : ℝ) ^ 2 := by ring

end Group

end
