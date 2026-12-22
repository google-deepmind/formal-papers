module

public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Cast

/-!
# Spectral Tensors, Regularity, Cut Connectivity, and Odd-Colorable Uniform Hypergraphs

This module develops spectral hypergraph theory on the canonical set-based hypergraph carrier
`Hypergraph V` together with the order-`r` hypermatrix carrier `Hypermatrix r V R` from
`PaperLib.LinearAlgebra.NonnegativeTensor.Basic`.

## Main declarations

- **Regularity & finite edge finsets**: `Hypergraph.IsRegularOfDegree`, `Hypergraph.IsRegular`,
  `Hypergraph.edgeFinset`, `Hypergraph.incEdgeFinset`, `Hypergraph.card_edgeFinset`,
  `Hypergraph.card_incEdgeFinset`, `Hypergraph.degree_pos_of_mem_edge`,
  `Hypergraph.IsUniform.sum_degree_eq_mul_size_univ`.
- **Cooper–Dutle & Qi spectral tensors**: `Hypergraph.adjTensor`, `Hypergraph.degTensor`,
  `Hypergraph.lapTensor`, `Hypergraph.signlessLapTensor`, `Hypergraph.spectralRadius`,
  `Hypergraph.signlessLapSpectralRadius`, `Hypergraph.lapSpectralRadius`,
  `Hypergraph.nikiforovSpectralRadius`, with symmetry and entrywise nonnegativity.
- **Contractions, homogeneous forms & regular spectra**: `Hypergraph.contract_adjTensor_apply`,
  `Hypergraph.eval_adjTensor`, `Hypergraph.eval_adjTensor_uniformVec`,
  `Hypergraph.IsRegularOfDegree.spectralRadius_eq`,
  `Hypergraph.IsRegularOfDegree.signlessLapSpectralRadius_eq`,
  `Hypergraph.isRegular_of_isEigenvector_adjTensor_const`,
  `Hypergraph.degree_eq_of_isEigenvector_signlessLapTensor_const`,
  `Hypergraph.avg_degree_le_rpow_mean_degree`.
- **Connectivity cuts & odd-colorable spectra**: `Hypergraph.isConnected_iff_forall_cut`,
  `Hypergraph.isConnected_iff_forall_cut_adjTensor_pos`,
  `Hypergraph.isConnected_iff_forall_cut_signlessLapTensor_pos`, `Hypergraph.IsOddColorable`,
  `Hypergraph.isOddColorable_iff_exists_fin`,
  `Hypergraph.isEigenvalue_lapTensor_iff_signlessLapTensor_of_isOddColorable`,
  `Hypergraph.lapSpectralRadius_eq_signlessLapSpectralRadius_of_isOddColorable`.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### Section 1: Regularity and finite edge finsets -/

section RegularityAndFinsets

variable {V : Type*}

/-- A hypergraph `H` is *regular of degree `d`* if every vertex `v ∈ V(H)` has degree `d`. -/
def IsRegularOfDegree (H : Hypergraph V) (d : ℕ) : Prop := ∀ v ∈ V(H), H.degree v = d

lemma isRegularOfDegree_def (H : Hypergraph V) (d : ℕ) :
    H.IsRegularOfDegree d ↔ ∀ v ∈ V(H), H.degree v = d := Iff.rfl

@[simp, grind =] theorem isRegularOfDegree_iff (H : Hypergraph V) (d : ℕ) :
    H.IsRegularOfDegree d ↔ ∀ v ∈ V(H), H.degree v = d := Iff.rfl

/-- When `V(H) = Set.univ`, `H` is regular of degree `d` iff every `v : V` has `H.degree v = d`. -/
theorem isRegularOfDegree_iff_of_vertexSet_eq_univ {H : Hypergraph V} (hV : V(H) = Set.univ)
    (d : ℕ) : H.IsRegularOfDegree d ↔ ∀ v : V, H.degree v = d := by
  simp [isRegularOfDegree_iff, hV]

/-- A hypergraph `H` is *regular* if there exists `d : ℕ` such that every vertex in `V(H)` has
degree `d`. -/
def IsRegular (H : Hypergraph V) : Prop := ∃ d : ℕ, H.IsRegularOfDegree d

lemma isRegular_def (H : Hypergraph V) : H.IsRegular ↔ ∃ d : ℕ, H.IsRegularOfDegree d := Iff.rfl

@[simp, grind =] theorem isRegular_iff (H : Hypergraph V) :
    H.IsRegular ↔ ∃ d : ℕ, H.IsRegularOfDegree d := Iff.rfl

theorem IsRegularOfDegree.isRegular {H : Hypergraph V} {d : ℕ} (hd : H.IsRegularOfDegree d) :
    H.IsRegular := ⟨d, hd⟩

/-- On a nonempty vertex set `V(H)`, `H` is regular iff all vertices in `V(H)` share the same
degree. -/
theorem isRegular_iff_forall_degree_eq_on {H : Hypergraph V} (hne : V(H).Nonempty) :
    H.IsRegular ↔ ∀ u ∈ V(H), ∀ v ∈ V(H), H.degree u = H.degree v := by
  refine ⟨fun ⟨d, hd⟩ u hu v hv ↦ (hd u hu).trans (hd v hv).symm, fun h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := hne
  exact ⟨H.degree u₀, fun v hv ↦ (h u₀ hu₀ v hv).symm⟩

/-- On a nonempty vertex type `V` with `V(H) = Set.univ`, `H` is regular iff all vertices in `V`
have the same degree. -/
theorem isRegular_iff_forall_degree_eq [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ) :
    H.IsRegular ↔ ∀ u v : V, H.degree u = H.degree v := by
  have hne : V(H).Nonempty := hV.symm ▸ Set.univ_nonempty
  simpa [hV] using H.isRegular_iff_forall_degree_eq_on hne

/-- Any vertex belonging to a hyperedge `e ∈ E(H)` in a hypergraph with finite `V(H)` has positive
degree. -/
theorem degree_pos_of_mem_edge {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) {v : V} (hv : v ∈ e) : 0 < H.degree v := by
  rw [degree_def, Set.ncard_pos (H.finite_incEdges hV v)]
  exact ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩

/-- For a hypergraph `H` on a `[Fintype V]`, the finset of all hyperedges viewed as `Finset V`. -/
noncomputable def edgeFinset [Fintype V] (H : Hypergraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun s : Finset V ↦ (s : Set V) ∈ E(H)

lemma edgeFinset_def [Fintype V] (H : Hypergraph V) :
    H.edgeFinset = by classical exact Finset.univ.filter fun s : Finset V ↦ (s : Set V) ∈ E(H) :=
  rfl

@[simp, grind =] theorem mem_edgeFinset [Fintype V] {H : Hypergraph V} {s : Finset V} :
    s ∈ H.edgeFinset ↔ (s : Set V) ∈ E(H) := by classical simp [edgeFinset_def]

/-- The cardinality of `H.edgeFinset` equals `H.size`. -/
theorem card_edgeFinset [Fintype V] (H : Hypergraph V) : #H.edgeFinset = H.size := by
  classical
  rw [size_def,
    Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H)))]
  refine Finset.card_bij (fun s _ ↦ (s : Set V))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr (mem_edgeFinset.mp hs))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
  have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
  exact ⟨(Set.toFinite e).toFinset, mem_edgeFinset.mpr (by simpa using heE), by simp⟩

/-- For a hypergraph `H` on `[Fintype V]` and `i : V`, the finset of hyperedges containing `i`. -/
noncomputable def incEdgeFinset [Fintype V] (H : Hypergraph V) (i : V) : Finset (Finset V) := by
  classical exact H.edgeFinset.filter fun s ↦ i ∈ s

lemma incEdgeFinset_def [Fintype V] (H : Hypergraph V) (i : V) :
    H.incEdgeFinset i = by classical exact H.edgeFinset.filter fun s ↦ i ∈ s := rfl

@[simp, grind =] theorem mem_incEdgeFinset [Fintype V] {H : Hypergraph V} {i : V} {s : Finset V} :
    s ∈ H.incEdgeFinset i ↔ (s : Set V) ∈ E(H) ∧ i ∈ s := by classical simp [incEdgeFinset_def]

/-- The cardinality of `H.incEdgeFinset i` equals `H.degree i`. -/
theorem card_incEdgeFinset [Fintype V] (H : Hypergraph V) (i : V) :
    #(H.incEdgeFinset i) = H.degree i := by
  classical
  rw [degree_def,
    Set.ncard_eq_toFinset_card (H.incEdges i) (H.finite_incEdges (Set.toFinite V(H)) i)]
  refine Finset.card_bij (fun s _ ↦ (s : Set V))
    (fun s hs ↦ (Set.Finite.mem_toFinset _).mpr (by
      rcases mem_incEdgeFinset.mp hs with ⟨hE, hi⟩
      exact mem_incEdges_iff.mpr ⟨hE, hi⟩))
    (fun _ _ _ _ h ↦ Finset.coe_injective h) (fun e he ↦ ?_)
  rcases mem_incEdges_iff.mp ((Set.Finite.mem_toFinset _).mp he) with ⟨heE, hie⟩
  exact ⟨(Set.toFinite e).toFinset, mem_incEdgeFinset.mpr ⟨by simpa using heE, by simpa using hie⟩,
    by simp⟩

/-- On `[Fintype V]`, every hyperedge `s ∈ H.edgeFinset` of an `r`-uniform hypergraph has
cardinality `#s = r`. -/
theorem IsUniform.card_eq_of_mem_edgeFinset [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform r) {s : Finset V} (hs : s ∈ H.edgeFinset) : #s = r := by
  rw [← Set.ncard_coe_finset s]; exact hU.ncard_eq (mem_edgeFinset.mp hs)

/-- Handshaking over all of `V` (`[Fintype V]`): for an `r`-uniform hypergraph `H`,
`∑ v : V, H.degree v = r * H.size`. -/
theorem IsUniform.sum_degree_eq_mul_size_univ [Fintype V] {H : Hypergraph V} {r : ℕ}
    (hU : H.IsUniform r) : ∑ v : V, H.degree v = r * H.size := by
  classical
  have hsub : (Set.toFinite V(H)).toFinset ⊆ Finset.univ := Finset.subset_univ _
  rw [← hU.sum_degree_eq_mul_size (Set.toFinite V(H)), ← Finset.sum_subset hsub]
  intro v _ hv; exact H.degree_eq_zero_of_notMem (by simpa using hv)

end RegularityAndFinsets

/-! ### Section 2: Cooper–Dutle and Qi spectral hypergraph tensors -/

section SpectralTensorDefs

variable {V : Type*}

/-- The Cooper–Dutle order-`r` adjacency hypermatrix `𝒜(H)` of a hypergraph `H`: its entry at
`m : Fin r → V` is `1 / (r - 1)!` if `Set.range m ∈ E(H)`, and `0` otherwise. -/
noncomputable def adjTensor (r : ℕ) (H : Hypergraph V) : Hypermatrix r V ℝ :=
  fun m ↦ by classical exact if Set.range m ∈ E(H) then 1 / ((r - 1).factorial : ℝ) else 0

lemma adjTensor_def (r : ℕ) (H : Hypergraph V) :
    H.adjTensor r =
      fun m ↦ by classical exact if Set.range m ∈ E(H) then 1 / ((r - 1).factorial : ℝ) else 0 :=
  rfl

@[simp, grind =] theorem adjTensor_apply (r : ℕ) (H : Hypergraph V) (m : Fin r → V) :
    H.adjTensor r m =
      by classical exact if Set.range m ∈ E(H) then 1 / ((r - 1).factorial : ℝ) else 0 := rfl

/-- The adjacency tensor `H.adjTensor r` is symmetric. -/
theorem isSymmetric_adjTensor (r : ℕ) (H : Hypergraph V) : (H.adjTensor r).IsSymmetric := by
  intro σ m; classical
  have hrange : Set.range (m ∘ σ) = Set.range m := by
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
  simp only [adjTensor_apply, hrange]

/-- The adjacency tensor `H.adjTensor r` is entrywise nonnegative. -/
theorem isNonneg_adjTensor (r : ℕ) (H : Hypergraph V) : (H.adjTensor r).IsNonneg := fun m ↦ by
  classical rw [adjTensor_apply]; split_ifs; exacts [by positivity, le_rfl]

/-- The order-`r` degree diagonal tensor `𝒟(H)` of a hypergraph `H`, with diagonal entries
`H.degree v` (`0` when `r = 0`). -/
noncomputable def degTensor (r : ℕ) (H : Hypergraph V) : Hypermatrix r V ℝ := by
  classical exact Hypermatrix.diagonalTensor r (fun v : V ↦ (H.degree v : ℝ))

lemma degTensor_def (r : ℕ) (H : Hypergraph V) :
    H.degTensor r =
      by classical exact Hypermatrix.diagonalTensor r (fun v : V ↦ (H.degree v : ℝ)) := rfl

/-- Entry formula for `H.degTensor r` when `0 < r`. -/
theorem degTensor_apply_of_pos {r : ℕ} (hr : 0 < r) (H : Hypergraph V) (m : Fin r → V) :
    H.degTensor r m =
      by classical exact
        if ∀ j : Fin r, m j = m ⟨0, hr⟩ then (H.degree (m ⟨0, hr⟩) : ℝ) else 0 := by
  classical rw [degTensor_def, Hypermatrix.diagonalTensor_apply_of_pos hr]

theorem isSymmetric_degTensor (r : ℕ) (H : Hypergraph V) : (H.degTensor r).IsSymmetric := by
  classical rw [degTensor_def]; exact Hypermatrix.isSymmetric_diagonalTensor r _

theorem isNonneg_degTensor (r : ℕ) (H : Hypergraph V) : (H.degTensor r).IsNonneg := by
  classical
  rw [degTensor_def]; exact Hypermatrix.isNonneg_diagonalTensor r fun _ ↦ Nat.cast_nonneg _

/-- Qi's order-`r` Laplacian tensor `ℒ(H) = 𝒟(H) - 𝒜(H)` of a hypergraph `H`. -/
noncomputable def lapTensor (r : ℕ) (H : Hypergraph V) : Hypermatrix r V ℝ :=
  H.degTensor r - H.adjTensor r

lemma lapTensor_def (r : ℕ) (H : Hypergraph V) :
    H.lapTensor r = H.degTensor r - H.adjTensor r := rfl

@[simp, grind =] theorem lapTensor_apply (r : ℕ) (H : Hypergraph V) (m : Fin r → V) :
    H.lapTensor r m = H.degTensor r m - H.adjTensor r m := rfl

theorem isSymmetric_lapTensor (r : ℕ) (H : Hypergraph V) : (H.lapTensor r).IsSymmetric :=
  (H.isSymmetric_degTensor r).sub (H.isSymmetric_adjTensor r)

/-- Qi's order-`r` signless Laplacian tensor `𝒬(H) = 𝒟(H) + 𝒜(H)` of a hypergraph `H`. -/
noncomputable def signlessLapTensor (r : ℕ) (H : Hypergraph V) : Hypermatrix r V ℝ :=
  H.degTensor r + H.adjTensor r

lemma signlessLapTensor_def (r : ℕ) (H : Hypergraph V) :
    H.signlessLapTensor r = H.degTensor r + H.adjTensor r := rfl

@[simp, grind =] theorem signlessLapTensor_apply (r : ℕ) (H : Hypergraph V) (m : Fin r → V) :
    H.signlessLapTensor r m = H.degTensor r m + H.adjTensor r m := rfl

theorem isSymmetric_signlessLapTensor (r : ℕ) (H : Hypergraph V) :
    (H.signlessLapTensor r).IsSymmetric :=
  (H.isSymmetric_degTensor r).add (H.isSymmetric_adjTensor r)

theorem isNonneg_signlessLapTensor (r : ℕ) (H : Hypergraph V) :
    (H.signlessLapTensor r).IsNonneg :=
  (H.isNonneg_degTensor r).add (H.isNonneg_adjTensor r)

/-- The order-`r` adjacency spectral radius `ρ(H) = ρ(𝒜(H))` of `H`. -/
noncomputable def spectralRadius [Fintype V] (r : ℕ) (H : Hypergraph V) : ℝ :=
  (H.adjTensor r).spectralRadius

lemma spectralRadius_def [Fintype V] (r : ℕ) (H : Hypergraph V) :
    H.spectralRadius r = (H.adjTensor r).spectralRadius := rfl

theorem spectralRadius_nonneg [Fintype V] (r : ℕ) (H : Hypergraph V) : 0 ≤ H.spectralRadius r :=
  Hypermatrix.spectralRadius_nonneg (H.adjTensor r)

/-- The order-`r` signless Laplacian spectral radius `ρ(𝒬(H))` of `H`. -/
noncomputable def signlessLapSpectralRadius [Fintype V] (r : ℕ) (H : Hypergraph V) : ℝ :=
  (H.signlessLapTensor r).spectralRadius

lemma signlessLapSpectralRadius_def [Fintype V] (r : ℕ) (H : Hypergraph V) :
    H.signlessLapSpectralRadius r = (H.signlessLapTensor r).spectralRadius := rfl

theorem signlessLapSpectralRadius_nonneg [Fintype V] (r : ℕ) (H : Hypergraph V) :
    0 ≤ H.signlessLapSpectralRadius r :=
  Hypermatrix.spectralRadius_nonneg (H.signlessLapTensor r)

/-- The order-`r` Laplacian spectral radius `ρ(ℒ(H))` of `H`. -/
noncomputable def lapSpectralRadius [Fintype V] (r : ℕ) (H : Hypergraph V) : ℝ :=
  (H.lapTensor r).spectralRadius

lemma lapSpectralRadius_def [Fintype V] (r : ℕ) (H : Hypergraph V) :
    H.lapSpectralRadius r = (H.lapTensor r).spectralRadius := rfl

theorem lapSpectralRadius_nonneg [Fintype V] (r : ℕ) (H : Hypergraph V) :
    0 ≤ H.lapSpectralRadius r :=
  Hypermatrix.spectralRadius_nonneg (H.lapTensor r)

/-- Nikiforov's unnormalized order-`r` spectral radius `(r - 1)! * ρ(H)`. -/
noncomputable def nikiforovSpectralRadius [Fintype V] (r : ℕ) (H : Hypergraph V) : ℝ :=
  ((r - 1).factorial : ℝ) * H.spectralRadius r

lemma nikiforovSpectralRadius_def [Fintype V] (r : ℕ) (H : Hypergraph V) :
    H.nikiforovSpectralRadius r = ((r - 1).factorial : ℝ) * H.spectralRadius r := rfl

theorem nikiforovSpectralRadius_nonneg [Fintype V] (r : ℕ) (H : Hypergraph V) :
    0 ≤ H.nikiforovSpectralRadius r :=
  mul_nonneg (Nat.cast_nonneg _) (H.spectralRadius_nonneg r)

end SpectralTensorDefs

/-! ### Section 3: Combinatorial contractions, homogeneous forms, and regular spectra -/

section ContractionAndRegularSpectra

private lemma injective_of_range_eq_finset {V : Type*} {r : ℕ} {s : Finset V} (hs : #s = r)
    {m : Fin r → V} (hm : Set.range m = (s : Set V)) : Function.Injective m := by
  let f : Fin r → s := fun j ↦ ⟨m j, Finset.mem_coe.mp (hm ▸ Set.mem_range_self j)⟩
  have hsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Subtype.ext hj⟩
  have hinj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by simp [hs]⟩).1
  exact fun _ _ h ↦ hinj (Subtype.ext h)

private lemma range_cons_eq_iff {V : Type*} [DecidableEq V] {k : ℕ} {i : V} {s : Finset V}
    (hs : #s = k + 1) (hi : i ∈ s) (m : Fin k → V) :
    Set.range (Fin.cons i m : Fin (k + 1) → V) = (s : Set V) ↔
      Set.range m = ((s.erase i : Finset V) : Set V) := by
  constructor
  · intro hrange
    have hinj := injective_of_range_eq_finset hs hrange
    ext v; simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff,
      Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Finset.mem_coe.mp (hrange ▸ ⟨j.succ, by simp⟩),
        fun h ↦ Fin.succ_ne_zero j (hinj (by simpa using h))⟩
    · rintro ⟨hvs, hvne⟩
      obtain ⟨t, ht⟩ := hrange.symm ▸ Finset.mem_coe.mpr hvs
      exact Fin.cases (fun h0 ↦ (hvne h0.symm).elim) (fun j hj ↦ ⟨j, hj⟩) t ht
  · intro hrange
    ext v; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
    change (i = v ∨ v ∈ Set.range m) ↔ v ∈ (s : Set V)
    rw [hrange, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hvi : v = i
    · subst hvi; simp [hi]
    · simp [hvi, Ne.symm hvi]

private lemma card_tuples_range_eq {V : Type*} [Fintype V] {k : ℕ} (t : Finset V) (ht : #t = k) :
    #(by classical exact Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))) =
      k.factorial := by
  classical
  have heq : (Finset.univ.filter (fun m : Fin k → V ↦ Set.range m = (t : Set V))).card =
      Fintype.card (Fin k ≃ t) := by
    refine Finset.card_bij
      (fun (m : Fin k → V) hm ↦ Equiv.ofBijective
        (fun j : Fin k ↦ (⟨m j, Finset.mem_coe.mp
          ((Finset.mem_filter.mp hm).2 ▸ Set.mem_range_self j)⟩ : t))
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun _ _ h ↦ injective_of_range_eq_finset ht (Finset.mem_filter.mp hm).2
            (congrArg Subtype.val h), by simp [ht]⟩))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun j ↦ congrArg Subtype.val (Equiv.congr_fun h j))
      (fun e _ ↦ ⟨fun j ↦ (e j : V), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext v; simp only [Set.mem_range, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp⟩⟩⟩,
        by ext j; rfl⟩)
  rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [ht])), Fintype.card_fin]

private lemma prod_comp_of_range_eq_finset {V R : Type*} [CommMonoid R] {k : ℕ} {t : Finset V}
    (ht : #t = k) {m : Fin k → V} (hm : Set.range m = (t : Set V)) (x : V → R) :
    ∏ j : Fin k, x (m j) = ∏ v ∈ t, x v :=
  Finset.prod_bij (fun j _ ↦ m j) (fun j _ ↦ Finset.mem_coe.mp (hm ▸ Set.mem_range_self j))
    (fun _ _ _ _ h ↦ injective_of_range_eq_finset ht hm h)
    (fun v hv ↦ by
      obtain ⟨j, hj⟩ := hm.symm ▸ Finset.mem_coe.mpr hv; exact ⟨j, Finset.mem_univ _, hj⟩)
    (fun _ _ ↦ rfl)

variable {V : Type*} [Fintype V]

/-- Combinatorial contraction formula for the adjacency tensor of an `r`-uniform hypergraph
(`1 ≤ r`): `(𝒜(H) x)_i = ∑_{e ∈ incEdgeFinset i} ∏_{v ∈ e \ {i}} x_v`. -/
theorem contract_adjTensor_apply {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r)
    (x : V → ℝ) (i : V) :
    Hypermatrix.contract (H.adjTensor r) x i =
      ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ (by classical exact e.erase i), x v := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Hypermatrix.contract_apply_succ]
  have hfact_ne : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  let c : ℝ := 1 / (k.factorial : ℝ)
  have hterm : ∀ m : Fin k → V, H.adjTensor (k + 1) (Fin.cons i m) * ∏ j : Fin k, x (m j) =
      ∑ e ∈ H.incEdgeFinset i, if Set.range (Fin.cons i m : Fin (k + 1) → V) = (e : Set V) then
        c * ∏ j : Fin k, x (m j) else 0 := fun m ↦ by
    rw [adjTensor_apply, Nat.add_sub_cancel]
    by_cases hE : Set.range (Fin.cons i m : Fin (k + 1) → V) ∈ E(H)
    · let e₀ : Finset V := (Set.toFinite (Set.range (Fin.cons i m : Fin (k + 1) → V))).toFinset
      have he₀_coe : (e₀ : Set V) = Set.range (Fin.cons i m : Fin (k + 1) → V) :=
        Set.Finite.coe_toFinset _
      have he₀_mem : e₀ ∈ H.incEdgeFinset i :=
        mem_incEdgeFinset.mpr ⟨he₀_coe.symm ▸ hE, Finset.mem_coe.mp (he₀_coe ▸ ⟨0, by simp⟩)⟩
      rw [ite_eq_left hE, Finset.sum_eq_single e₀]
      · simp [he₀_coe, c]
      · exact fun e _ hne ↦ ite_eq_right fun heq ↦
          hne (Finset.coe_injective (heq.symm.trans he₀_coe.symm))
      · exact fun hnot ↦ (hnot he₀_mem).elim
    · rw [ite_eq_right hE, zero_mul]
      exact (Finset.sum_eq_zero fun e he ↦ by
        split_ifs with heq
        · exact (hE (heq.symm ▸ (mem_incEdgeFinset.mp he).1)).elim
        · rfl).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hie : i ∈ e := (mem_incEdgeFinset.mp he).2
  have hcard_e : #e = k + 1 :=
    hU.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)
  have hcard_erase : #(e.erase i) = k := by
    rw [Finset.card_erase_of_mem hie, hcard_e, Nat.add_sub_cancel]
  simp_rw [range_cons_eq_iff hcard_e hie]
  rw [← Finset.sum_filter,
    Finset.sum_congr rfl fun m hm ↦ by
      rw [prod_comp_of_range_eq_finset hcard_erase (Finset.mem_filter.mp hm).2 x],
    Finset.sum_const, card_tuples_range_eq (e.erase i) hcard_erase, nsmul_eq_mul, ← mul_assoc]
  simp only [c, mul_one_div_cancel hfact_ne, one_mul]

/-- Contracting `H.adjTensor r` (`1 ≤ r`, `H.IsUniform r`) with the all-ones vector gives the
vertex degrees. -/
theorem contract_adjTensor_one {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r)
    (i : V) : Hypermatrix.contract (H.adjTensor r) (1 : V → ℝ) i = (H.degree i : ℝ) := by
  rw [H.contract_adjTensor_apply hr hU]; simp [H.card_incEdgeFinset i]

/-- Homogeneous form of `H.adjTensor r` (`1 ≤ r`, `H.IsUniform r`):
`eval (H.adjTensor r) x = r * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v`. -/
theorem eval_adjTensor {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) (x : V → ℝ) :
    Hypermatrix.eval (H.adjTensor r) x = (r : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
  classical
  rw [Hypermatrix.eval_eq_sum_mul_contract hr]
  simp_rw [H.contract_adjTensor_apply hr hU, Finset.mul_sum]
  have hstep : ∀ i : V, (∑ e ∈ H.incEdgeFinset i, x i * ∏ v ∈ e.erase i, x v) =
      ∑ e ∈ H.edgeFinset, if i ∈ e then ∏ v ∈ e, x v else 0 := fun i ↦ by
    rw [incEdgeFinset_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hie
    · exact Finset.mul_prod_erase e x hie
    · rfl
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, hU.card_eq_of_mem_edgeFinset he]

/-- Evaluating `H.adjTensor r` on the all-ones vector gives the sum of vertex degrees. -/
theorem eval_adjTensor_one {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) :
    Hypermatrix.eval (H.adjTensor r) (1 : V → ℝ) = ∑ i : V, (H.degree i : ℝ) := by
  rw [Hypermatrix.eval_eq_sum_mul_contract hr]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [H.contract_adjTensor_one hr hU i]

/-- Evaluating `H.adjTensor r` on `Hypermatrix.uniformVec r V` gives the average vertex degree. -/
theorem eval_adjTensor_uniformVec [Nonempty V] {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) :
    Hypermatrix.eval (H.adjTensor r) (Hypermatrix.uniformVec r V) =
      (1 / (Fintype.card V : ℝ)) * ∑ i : V, (H.degree i : ℝ) := by
  have hc : Hypermatrix.uniformVec r V =
      ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (r : ℝ))) • (1 : V → ℝ) := by
    funext i; simp [Hypermatrix.uniformVec_apply]
  rw [hc, Hypermatrix.eval_smul_right, H.eval_adjTensor_one hr hU]
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcard.le, div_mul_cancel₀ (-1) hr_ne,
    Real.rpow_neg_one, one_div]

/-- Contracting `H.degTensor r` (`1 ≤ r`) with `x` at `i` gives `H.degree i * x i ^ (r - 1)`. -/
theorem contract_degTensor_apply {r : ℕ} (hr : 1 ≤ r) (H : Hypergraph V) (x : V → ℝ) (i : V) :
    Hypermatrix.contract (H.degTensor r) x i = (H.degree i : ℝ) * x i ^ (r - 1) := by
  classical rw [degTensor_def, Hypermatrix.contract_diagonalTensor_apply hr]

/-- Homogeneous form of `H.degTensor r` (`1 ≤ r`): `∑ i, H.degree i * x i ^ r`. -/
theorem eval_degTensor {r : ℕ} (hr : 1 ≤ r) (H : Hypergraph V) (x : V → ℝ) :
    Hypermatrix.eval (H.degTensor r) x = ∑ i : V, (H.degree i : ℝ) * x i ^ r := by
  classical rw [degTensor_def, Hypermatrix.eval_diagonalTensor hr]

/-- Contracting `H.signlessLapTensor r` (`1 ≤ r`, `H.IsUniform r`) with `x` at `i`. -/
theorem contract_signlessLapTensor_apply {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) (x : V → ℝ) (i : V) :
    Hypermatrix.contract (H.signlessLapTensor r) x i =
      (H.degree i : ℝ) * x i ^ (r - 1) +
        ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ (by classical exact e.erase i), x v := by
  rw [signlessLapTensor_def, Hypermatrix.contract_add, Pi.add_apply,
    H.contract_degTensor_apply hr, H.contract_adjTensor_apply hr hU]

/-- Homogeneous form of `H.signlessLapTensor r` (`1 ≤ r`, `H.IsUniform r`). -/
theorem eval_signlessLapTensor {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r)
    (x : V → ℝ) :
    Hypermatrix.eval (H.signlessLapTensor r) x =
      (∑ i : V, (H.degree i : ℝ) * x i ^ r) + (r : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
  rw [signlessLapTensor_def, Hypermatrix.eval_add, H.eval_degTensor hr, H.eval_adjTensor hr hU]

/-- Contracting `H.lapTensor r` (`1 ≤ r`, `H.IsUniform r`) with `x` at `i`. -/
theorem contract_lapTensor_apply {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r)
    (x : V → ℝ) (i : V) :
    Hypermatrix.contract (H.lapTensor r) x i =
      (H.degree i : ℝ) * x i ^ (r - 1) -
        ∑ e ∈ H.incEdgeFinset i, ∏ v ∈ (by classical exact e.erase i), x v := by
  rw [lapTensor_def, Hypermatrix.contract_sub, Pi.sub_apply,
    H.contract_degTensor_apply hr, H.contract_adjTensor_apply hr hU]

/-- Homogeneous form of `H.lapTensor r` (`1 ≤ r`, `H.IsUniform r`). -/
theorem eval_lapTensor {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V} (hU : H.IsUniform r) (x : V → ℝ) :
    Hypermatrix.eval (H.lapTensor r) x =
      (∑ i : V, (H.degree i : ℝ) * x i ^ r) - (r : ℝ) * ∑ e ∈ H.edgeFinset, ∏ v ∈ e, x v := by
  rw [lapTensor_def, Hypermatrix.eval_sub, H.eval_degTensor hr, H.eval_adjTensor hr hU]

private lemma spectralRadius_eq_of_isNonneg_rowSum_eq [Nonempty V] {r : ℕ} (hr : 1 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i : V, Hypermatrix.contract A (1 : V → ℝ) i = B) : A.spectralRadius = B := by
  have h1_ne : (1 : V → ℝ) ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; simpa using congrFun h0 v₀
  have heig : A.IsEigenvector B (1 : V → ℝ) :=
    ⟨h1_ne, funext fun i ↦ by rw [hrow i]; simp [Hypermatrix.powVec_apply]⟩
  refine le_antisymm (by
    rw [Hypermatrix.spectralRadius_def]
    refine Real.sSup_le ?_ hB
    rintro _ ⟨μ, ⟨z, hz_ne, hz_eq⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    obtain ⟨i₁, hi₁⟩ : ∃ i : V, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun j ↦ ‖z j‖) ⟨i₁, Finset.mem_univ i₁⟩
    have hpk : 0 < ‖z i₀‖ ^ k :=
      pow_pos (lt_of_lt_of_le (norm_pos_iff.mpr hi₁) (hmax i₁ (Finset.mem_univ i₁))) k
    have heq := congrFun hz_eq i₀
    simp only [Nat.add_sub_cancel, Hypermatrix.contract_apply_succ, Hypermatrix.toComplex_apply,
      Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at heq
    have hnorm : ‖μ‖ * ‖z i₀‖ ^ k ≤ Hypermatrix.contract A (1 : V → ℝ) i₀ * ‖z i₀‖ ^ k := by
      calc ‖μ‖ * ‖z i₀‖ ^ k = ‖μ * z i₀ ^ k‖ := by rw [norm_mul, norm_pow]
        _ = ‖∑ m : Fin k → V, (A (Fin.cons i₀ m) : ℂ) * ∏ j : Fin k, z (m j)‖ := by rw [heq]
        _ ≤ ∑ m : Fin k → V, ‖(A (Fin.cons i₀ m) : ℂ) * ∏ j : Fin k, z (m j)‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin k → V, A (Fin.cons i₀ m) * ‖z i₀‖ ^ k := Finset.sum_le_sum fun m _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA _), norm_prod]
            refine mul_le_mul_of_nonneg_left ?_ (hA _)
            exact (by gcongr with j; exact hmax (m j) (Finset.mem_univ _) :
              (∏ j : Fin k, ‖z (m j)‖) ≤ ∏ _j : Fin k, ‖z i₀‖).trans_eq (by simp)
        _ = Hypermatrix.contract A (1 : V → ℝ) i₀ * ‖z i₀‖ ^ k := by
            simp [← Finset.sum_mul, Hypermatrix.contract_apply_succ]
    exact (le_of_mul_le_mul_right hnorm hpk).trans_eq (hrow i₀))
    (by simpa [abs_of_nonneg hB] using Hypermatrix.abs_le_spectralRadius hr heig.isEigenvalue)

/-- The adjacency spectral radius of a `d`-regular `r`-uniform hypergraph (`1 ≤ r`) on a nonempty
finite vertex type `V` with `V(H) = Set.univ` equals `d`. -/
theorem IsRegularOfDegree.spectralRadius_eq [Nonempty V] {r d : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r)
    (hd : H.IsRegularOfDegree d) : H.spectralRadius r = (d : ℝ) := by
  have hdeg := (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hd
  exact spectralRadius_eq_of_isNonneg_rowSum_eq hr (H.isNonneg_adjTensor r) (Nat.cast_nonneg d)
    fun i ↦ by rw [H.contract_adjTensor_one hr hU i, hdeg i]

/-- The signless Laplacian spectral radius of a `d`-regular `r`-uniform hypergraph (`1 ≤ r`) on a
nonempty finite vertex type `V` with `V(H) = Set.univ` equals `2 * d`. -/
theorem IsRegularOfDegree.signlessLapSpectralRadius_eq [Nonempty V] {r d : ℕ} (hr : 1 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r)
    (hd : H.IsRegularOfDegree d) : H.signlessLapSpectralRadius r = 2 * (d : ℝ) := by
  have hdeg := (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV d).mp hd
  refine spectralRadius_eq_of_isNonneg_rowSum_eq hr (H.isNonneg_signlessLapTensor r)
    (by positivity) fun i ↦ ?_
  rw [signlessLapTensor_def, Hypermatrix.contract_add, Pi.add_apply,
    H.contract_degTensor_apply hr, H.contract_adjTensor_one hr hU, hdeg i]; simp [two_mul]

/-- If an `r`-uniform hypergraph (`1 ≤ r`) with `V(H) = Set.univ` admits a nonzero constant
eigenvector of `H.adjTensor r`, then `H` is regular. -/
theorem isRegular_of_isEigenvector_adjTensor_const {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform r) {μ c : ℝ} (hc : c ≠ 0)
    (heig : (H.adjTensor r).IsEigenvector μ (fun _ : V ↦ c)) : H.IsRegular := by
  have hconst : (fun _ : V ↦ c) = c • (1 : V → ℝ) := funext fun _ ↦ by simp
  have hdeg_eq : ∀ i : V, (H.degree i : ℝ) = μ := fun i ↦ by
    have hi := congrFun heig.2 i
    rw [hconst, Hypermatrix.contract_smul_right hr, Pi.smul_apply, smul_eq_mul,
      H.contract_adjTensor_one hr hU i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Hypermatrix.powVec_apply] at hi
    exact mul_left_cancel₀ (pow_ne_zero (r - 1) hc) (by linarith)
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v₀⟩⟩
  · exact ⟨0, fun v _ ↦ (IsEmpty.false v).elim⟩
  · exact ⟨H.degree v₀, (H.isRegularOfDegree_iff_of_vertexSet_eq_univ hV _).mpr fun i ↦
      Nat.cast_injective (R := ℝ) ((hdeg_eq i).trans (hdeg_eq v₀).symm)⟩

/-- If an `r`-uniform hypergraph (`1 ≤ r`) admits a nonzero constant eigenvector of
`H.signlessLapTensor r`, then all vertices of `V` have equal degree. -/
theorem degree_eq_of_isEigenvector_signlessLapTensor_const {r : ℕ} (hr : 1 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) {μ c : ℝ} (hc : c ≠ 0)
    (heig : (H.signlessLapTensor r).IsEigenvector μ (fun _ : V ↦ c)) (i j : V) :
    H.degree i = H.degree j := by
  have hconst : (fun _ : V ↦ c) = c • (1 : V → ℝ) := funext fun _ ↦ by simp
  have hdeg_eq : ∀ v : V, 2 * (H.degree v : ℝ) = μ := fun v ↦ by
    have hv := congrFun heig.2 v
    rw [hconst, Hypermatrix.contract_smul_right hr, Pi.smul_apply, smul_eq_mul,
      signlessLapTensor_def, Hypermatrix.contract_add, Pi.add_apply,
      H.contract_degTensor_apply hr, H.contract_adjTensor_one hr hU v] at hv
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, one_pow, mul_one,
      Hypermatrix.powVec_apply] at hv
    exact mul_left_cancel₀ (pow_ne_zero (r - 1) hc) (by linarith)
  have heq := (hdeg_eq i).trans (hdeg_eq j).symm
  exact Nat.cast_injective (R := ℝ) (by linarith : (H.degree i : ℝ) = (H.degree j : ℝ))

/-- Power-mean inequality comparing the arithmetic mean degree with the `r / (r - 1)`-power mean
degree (`2 ≤ r`). -/
theorem avg_degree_le_rpow_mean_degree [Nonempty V] {r : ℕ} (hr : 2 ≤ r) (H : Hypergraph V) :
    (1 / (Fintype.card V : ℝ)) * (∑ i : V, (H.degree i : ℝ)) ≤
      ((1 / (Fintype.card V : ℝ)) *
        ∑ i : V, (H.degree i : ℝ) ^ ((r : ℝ) / ((r : ℝ) - 1))) ^
        (((r : ℝ) - 1) / (r : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  set q : ℝ := (r : ℝ) / ((r : ℝ) - 1)
  have hq_ge : 1 ≤ q := (one_le_div hr1_pos).mpr (by linarith)
  have hsum_w : ∑ _i : V, (1 / n) = 1 := by simp [Finset.sum_const, nsmul_eq_mul, n]
  have hpm := Real.arith_mean_le_rpow_mean (Finset.univ : Finset V) (fun _ ↦ 1 / n)
    (fun i ↦ (H.degree i : ℝ)) (fun _ _ ↦ by positivity) hsum_w (fun _ _ ↦ Nat.cast_nonneg _) hq_ge
  simpa [Finset.mul_sum, show 1 / q = ((r : ℝ) - 1) / (r : ℝ) by rw [one_div, inv_div]] using hpm

end ContractionAndRegularSpectra

/-! ### Section 4: Hypergraph connectivity cut characterizations -/

section ConnectivityCuts

variable {V : Type*}

/-- Cut characterization of hypergraph connectivity on a nonempty vertex type `V` with
`V(H) = Set.univ`: `H` is connected iff every proper nonempty subset `I ⊂ V` is crossed by some
hyperedge `e ∈ E(H)`. -/
theorem isConnected_iff_forall_cut [Nonempty V] {H : Hypergraph V} (hV : V(H) = Set.univ) :
    H.IsConnected ↔ ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
      ∃ e ∈ E(H), (∃ x ∈ e, x ∈ I) ∧ (∃ y ∈ e, y ∉ I) := by
  constructor
  · intro hConn I ⟨u, huI⟩ hI_ne
    have hnot : ¬ ∀ v : V, v ∈ I := fun hall ↦ hI_ne (Set.eq_univ_of_forall hall)
    push Not at hnot; obtain ⟨v, hvI⟩ := hnot
    obtain ⟨w⟩ := (H.isConnected_iff_exists_walk.mp hConn).2 (by simp [hV]) (by simp [hV])
    have hstep : ∀ {a b : V} (p : H.Walk a b), a ∈ I → b ∉ I →
        ∃ e ∈ E(H), (∃ x ∈ e, x ∈ I) ∧ (∃ y ∈ e, y ∉ I) := by
      intro a b p ha hb
      induction p with
      | nil _ => exact (hb ha).elim
      | @cons a₁ a₂ _ e he ha₁ ha₂ _ _ ih =>
        by_cases ha₂I : a₂ ∈ I
        · exact ih ha₂I hb
        · exact ⟨e, he, ⟨a₁, ha₁, ha⟩, ⟨a₂, ha₂, ha₂I⟩⟩
    exact hstep w huI hvI
  · intro hcut; rw [isConnected_def]
    refine ⟨hV.symm ▸ Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
    have hIuniv : H.componentOf u = Set.univ := by
      by_contra hne
      obtain ⟨e, he, ⟨x, hxe, hxI⟩, ⟨y, hye, hyI⟩⟩ :=
        hcut (H.componentOf u) ⟨u, H.mem_componentOf_self (by simp [hV])⟩ hne
      exact hyI (mem_componentOf_iff.mpr
        ((mem_componentOf_iff.mp hxI).trans (VertReachable.of_mem_edgeSet he hxe hye)))
    exact mem_componentOf_iff.mp (hIuniv.symm ▸ Set.mem_univ v)

/-- Given a hyperedge `e ∈ E(H)` in an `r`-uniform hypergraph (`2 ≤ r`) that crosses a cut `I`,
there exists a tuple `m : Fin r → V` with `Set.range m = e`, `m 0 ∈ I`, and some `m j ∉ I`. -/
theorem exists_tuple_range_eq_of_edge_cut {r : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hU : H.IsUniform r) {e : Set V} (he : e ∈ E(H)) {I : Set V}
    (hx : ∃ x ∈ e, x ∈ I) (hy : ∃ y ∈ e, y ∉ I) :
    ∃ m : Fin r → V, Set.range m = e ∧ m ⟨0, by omega⟩ ∈ I ∧ ∃ j : Fin r, m j ∉ I := by
  classical
  have : Fintype e := (hU.finite_of_mem he).fintype
  have hcard_e : Fintype.card e = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hU.ncard_eq he
  obtain ⟨x, hxe, hxI⟩ := hx; obtain ⟨y, hye, hyI⟩ := hy
  let eqv : Fin r ≃ e := (Fintype.equivFinOfCardEq hcard_e).symm
  let σ : Equiv.Perm (Fin r) := Equiv.swap ⟨0, by omega⟩ (eqv.symm ⟨x, hxe⟩)
  let m : Fin r → V := fun j ↦ (eqv (σ j) : V)
  refine ⟨m, ?_, by simp [m, σ, hxI], ⟨σ.symm (eqv.symm ⟨y, hye⟩), by simpa [m] using hyI⟩⟩
  ext v; simp only [Set.mem_range, m]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eqv (σ j)).property, fun hv ↦ ⟨σ.symm (eqv.symm ⟨v, hv⟩), by simp⟩⟩

/-- Cut characterization of hypergraph connectivity in terms of positive entries of
`H.adjTensor r`. -/
theorem isConnected_iff_forall_cut_adjTensor_pos [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    H.IsConnected ↔ ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
      ∃ m : Fin r → V, 0 < H.adjTensor r m ∧ m ⟨0, by omega⟩ ∈ I ∧ ∃ j : Fin r, m j ∉ I := by
  rw [H.isConnected_iff_forall_cut hV]
  refine forall₃_congr fun I _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨e, he, hx, hy⟩
    obtain ⟨m, hrange, hm0, j, hmj⟩ := H.exists_tuple_range_eq_of_edge_cut hr hU he hx hy
    refine ⟨m, ?_, hm0, j, hmj⟩
    classical rw [adjTensor_apply, hrange, ite_eq_left he]; positivity
  · rintro ⟨m, hpos, hm0, j, hmj⟩
    classical rw [adjTensor_apply] at hpos
    have hE : Set.range m ∈ E(H) := by by_contra hnot; simp [hnot] at hpos
    exact ⟨Set.range m, hE, ⟨m ⟨0, by omega⟩, Set.mem_range_self _, hm0⟩,
      ⟨m j, Set.mem_range_self _, hmj⟩⟩

/-- Cut characterization of hypergraph connectivity in terms of positive entries of
`H.signlessLapTensor r`. -/
theorem isConnected_iff_forall_cut_signlessLapTensor_pos [Nonempty V] {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform r) :
    H.IsConnected ↔ ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
      ∃ m : Fin r → V,
        0 < H.signlessLapTensor r m ∧ m ⟨0, by omega⟩ ∈ I ∧ ∃ j : Fin r, m j ∉ I := by
  rw [H.isConnected_iff_forall_cut_adjTensor_pos hr hV hU]
  refine forall₃_congr fun I _ _ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, hpos, hm0, j, hmj⟩
    exact ⟨m, add_pos_of_nonneg_of_pos (H.isNonneg_degTensor r m) hpos, hm0, j, hmj⟩
  · rintro ⟨m, hpos, hm0, j, hmj⟩
    have hdeg0 : H.degTensor r m = 0 := by
      classical
      rw [degTensor_def]
      exact Hypermatrix.diagonalTensor_apply_of_ne _ (fun h ↦ hmj (h ▸ hm0))
    rw [signlessLapTensor_apply, hdeg0, zero_add] at hpos
    exact ⟨m, hpos, hm0, j, hmj⟩

end ConnectivityCuts

/-! ### Section 5: Odd-colorable uniform hypergraphs and Yuan–Qi–Shao–Chen spectral equality -/

section OddColorable

variable {V : Type*}

/-- A hypergraph `H` is *`r`-odd-colorable* (Nikiforov 2016) if `2 ≤ r`, `r` is even, and there
exists a coloring `φ : V → ZMod r` such that the sum of colors over every finite hyperedge
`e ∈ E(H)` equals `r / 2` in `ZMod r`. -/
def IsOddColorable (H : Hypergraph V) (r : ℕ) : Prop :=
  2 ≤ r ∧ Even r ∧
    ∃ φ : V → ZMod r, ∀ e ∈ E(H), ∀ he : e.Finite, ∑ v ∈ he.toFinset, φ v = ((r / 2 : ℕ) : ZMod r)

lemma isOddColorable_def (H : Hypergraph V) (r : ℕ) :
    H.IsOddColorable r ↔ 2 ≤ r ∧ Even r ∧
      ∃ φ : V → ZMod r,
        ∀ e ∈ E(H), ∀ he : e.Finite, ∑ v ∈ he.toFinset, φ v = ((r / 2 : ℕ) : ZMod r) := Iff.rfl

@[simp, grind =] theorem isOddColorable_iff (H : Hypergraph V) (r : ℕ) :
    H.IsOddColorable r ↔ 2 ≤ r ∧ Even r ∧
      ∃ φ : V → ZMod r,
        ∀ e ∈ E(H), ∀ he : e.Finite, ∑ v ∈ he.toFinset, φ v = ((r / 2 : ℕ) : ZMod r) := Iff.rfl

/-- Equivalence between `Hypergraph.IsOddColorable` and the `Fin r` modular-sum formulation
`(∑ v ∈ e, (φ v : ℕ)) % r = r / 2`. -/
theorem isOddColorable_iff_exists_fin (H : Hypergraph V) (r : ℕ) :
    H.IsOddColorable r ↔ 2 ≤ r ∧ Even r ∧
      ∃ φ : V → Fin r,
        ∀ e ∈ E(H), ∀ he : e.Finite, (∑ v ∈ he.toFinset, (φ v : ℕ)) % r = r / 2 := by
  refine and_congr_right fun hr ↦ and_congr_right fun _ ↦ ?_
  have : NeZero r := ⟨by omega⟩
  have hr2_lt : r / 2 < r := Nat.div_lt_self (by omega) (by decide)
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun v ↦ ⟨(φ v).val, ZMod.val_lt (φ v)⟩, fun e he hfin ↦ ?_⟩
    have hsum : ((∑ v ∈ hfin.toFinset, (φ v).val : ℕ) : ZMod r) = ((r / 2 : ℕ) : ZMod r) := by
      simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hφ e he hfin
    simpa [Nat.mod_eq_of_lt hr2_lt] using (ZMod.natCast_eq_natCast_iff' _ _ r).mp hsum
  · rintro ⟨φ, hφ⟩
    refine ⟨fun v ↦ ((φ v : ℕ) : ZMod r), fun e he hfin ↦ ?_⟩
    have hmod : (∑ v ∈ hfin.toFinset, (φ v : ℕ)) % r = (r / 2) % r := by
      rw [hφ e he hfin, Nat.mod_eq_of_lt hr2_lt]
    simpa [Nat.cast_sum] using (ZMod.natCast_eq_natCast_iff' _ _ r).mpr hmod

private lemma exp_two_pi_I_mul_div_eq_neg_one {r n : ℕ} (hr : 2 ≤ r) (heven : Even r)
    (hmod : n % r = r / 2) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (r : ℂ)) = -1 := by
  obtain ⟨k, hk⟩ := heven
  have hr_eq : r = 2 * k := by omega
  set q : ℕ := n / r
  have hdiv : n = 2 * k * q + k := by
    have h := (Nat.div_add_mod n r).symm
    rw [hmod, show r / 2 = k by omega, show n / r = q from rfl, hr_eq] at h; exact h
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / (r : ℂ) =
      (q : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
    rw [hdiv, hr_eq]; push_cast; field_simp [hk_ne]
  rw [harg, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
    Complex.exp_pi_mul_I]

/-- **Yuan–Qi–Shao–Chen complex spectrum equality**: for an `r`-odd-colorable `r`-uniform
hypergraph `H` on a finite vertex type `V`, the Laplacian tensor `ℒ(H)` and signless Laplacian
tensor `𝒬(H)` have identical complex eigenvalues. -/
theorem isEigenvalue_lapTensor_iff_signlessLapTensor_of_isOddColorable [Fintype V] {r : ℕ}
    {H : Hypergraph V} (hU : H.IsUniform r) (hOdd : H.IsOddColorable r) (μ : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex (H.lapTensor r)) μ ↔
      Hypermatrix.IsEigenvalue (R := ℂ) (Hypermatrix.toComplex (H.signlessLapTensor r)) μ := by
  classical
  obtain ⟨hr, heven, φ, hφ⟩ := (H.isOddColorable_iff_exists_fin r).mp hOdd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
  let c : ℂ := 2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ)
  let ω : V → ℂ := fun v ↦ Complex.exp (c * ((φ v : ℕ) : ℂ))
  have hω_ne : ∀ v : V, ω v ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hω_pow : ∀ v : V, ω v ^ (k + 1) = 1 := fun v ↦ by
    dsimp only [ω, c]; rw [← Complex.exp_natCast_mul]
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [show ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ) * ((φ v : ℕ) : ℂ)) =
        ((φ v : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hne],
      Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hω_edge : ∀ (i : V) (m : Fin k → V),
      Set.range (Fin.cons i m : Fin (k + 1) → V) ∈ E(H) → ∏ j : Fin k, ω (m j) = -(ω i ^ k) := by
    intro i m hE
    let e : Set V := Set.range (Fin.cons i m : Fin (k + 1) → V)
    have hfin : e.Finite := hU.finite_of_mem hE
    have hcard : #hfin.toFinset = k + 1 := by
      rw [← Set.ncard_eq_toFinset_card e hfin]; exact hU.ncard_eq hE
    have hprod_all : ω i * ∏ j : Fin k, ω (m j) = -1 := by
      rw [show ω i * ∏ j : Fin k, ω (m j) =
          ∏ t : Fin (k + 1), ω ((Fin.cons i m : Fin (k + 1) → V) t) by rw [Fin.prod_univ_succ]; rfl,
        prod_comp_of_range_eq_finset hcard (Set.Finite.coe_toFinset hfin).symm ω]
      dsimp only [ω, c]
      rw [← Complex.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum, div_mul_eq_mul_div]
      exact exp_two_pi_I_mul_div_eq_neg_one hr heven (hφ e hE hfin)
    exact mul_left_cancel₀ (hω_ne i) (by rw [hprod_all, mul_neg, ← pow_succ', hω_pow i])
  have hgauge : ∀ (z : V → ℂ) (i : V),
      Hypermatrix.contract (R := ℂ) (Hypermatrix.toComplex (H.lapTensor (k + 1)))
          (fun v ↦ ω v * z v) i =
        ω i ^ k * Hypermatrix.contract (R := ℂ)
          (Hypermatrix.toComplex (H.signlessLapTensor (k + 1))) z i := fun z i ↦ by
    simp only [Hypermatrix.contract_apply_succ, Hypermatrix.toComplex_apply, lapTensor_apply,
      signlessLapTensor_apply, Complex.ofReal_sub, Complex.ofReal_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    let f : (Fin k → V) → Fin (k + 1) → V := fun m ↦ Fin.cons i m
    have hdeg_term :
        (∑ m : Fin k → V, (H.degTensor (k + 1) (f m) : ℂ) * ∏ j : Fin k, (ω (m j) * z (m j))) =
          ∑ m : Fin k → V,
            ω i ^ k * ((H.degTensor (k + 1) (f m) : ℂ) * ∏ j : Fin k, z (m j)) :=
      Finset.sum_congr rfl fun m _ ↦ by
        rw [H.degTensor_apply_of_pos (Nat.succ_pos k)]
        by_cases hall : ∀ j : Fin (k + 1), f m j = f m ⟨0, Nat.succ_pos k⟩
        · have hm_eq : ∀ j : Fin k, m j = i := fun j ↦ by simpa [f] using hall j.succ
          rw [ite_eq_left hall]; simp only [Finset.prod_mul_distrib, hm_eq, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]; ring
        · rw [ite_eq_right hall]; simp
    have hadj_term :
        (∑ m : Fin k → V, (H.adjTensor (k + 1) (f m) : ℂ) * ∏ j : Fin k, (ω (m j) * z (m j))) =
          -(∑ m : Fin k → V,
            ω i ^ k * ((H.adjTensor (k + 1) (f m) : ℂ) * ∏ j : Fin k, z (m j))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [adjTensor_apply]
      by_cases hE : Set.range (f m) ∈ E(H)
      · rw [ite_eq_left hE]; simp only [Finset.prod_mul_distrib, hω_edge i m hE]; ring
      · rw [ite_eq_right hE]; simp
    exact (congrArg₂ (· - ·) hdeg_term hadj_term).trans
      (by rw [sub_neg_eq_add, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add])
  constructor
  · rintro ⟨z', hz'_ne, hz'_eq⟩
    let z : V → ℂ := fun v ↦ (ω v)⁻¹ * z' v
    have hz_eq' : (fun v ↦ ω v * z v) = z' :=
      funext fun v ↦ by simp [z, mul_inv_cancel_left₀ (hω_ne v)]
    refine ⟨z, fun hz0 ↦ hz'_ne (hz_eq' ▸ funext fun v ↦ by simp [hz0]), funext fun i ↦ ?_⟩
    have hi := congrFun hz'_eq i
    rw [← hz_eq', hgauge z i] at hi
    simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply,
      mul_pow] at hi ⊢
    exact mul_left_cancel₀ (pow_ne_zero k (hω_ne i)) (by linear_combination hi)
  · rintro ⟨z, hz_ne, hz_eq⟩
    refine ⟨fun v ↦ ω v * z v, fun hz'0 ↦ hz_ne (funext fun v ↦
      (mul_eq_zero.mp (congrFun hz'0 v)).resolve_left (hω_ne v)), funext fun i ↦ ?_⟩
    rw [hgauge z i, hz_eq]
    simp only [Nat.add_sub_cancel, Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply, mul_pow]
    ring

/-- **Yuan–Qi–Shao–Chen spectral radius equality**: if an `r`-uniform hypergraph `H` on a finite
vertex type `V` is `r`-odd-colorable, then `ρ(ℒ(H)) = ρ(𝒬(H))`. -/
theorem lapSpectralRadius_eq_signlessLapSpectralRadius_of_isOddColorable [Fintype V] {r : ℕ}
    {H : Hypergraph V} (hU : H.IsUniform r) (hOdd : H.IsOddColorable r) :
    H.lapSpectralRadius r = H.signlessLapSpectralRadius r := by
  rw [lapSpectralRadius_def, signlessLapSpectralRadius_def,
    Hypermatrix.spectralRadius_def, Hypermatrix.spectralRadius_def]
  congr 1; ext t
  simp only [Set.mem_ofPred_eq,
    H.isEigenvalue_lapTensor_iff_signlessLapTensor_of_isOddColorable hU hOdd]

end OddColorable

/-! ### Section 6: `[Nontrivial]` separation witnesses -/

section NonVacuityWitnesses

/-- `[Nontrivial]` positive and negative witnesses for `Hypergraph.IsRegular`:
the single `4`-edge hypergraph on `Fin 4` is `1`-regular (`4`-uniform), whereas the single `2`-edge
hypergraph on `Fin 3` is not regular. -/
theorem exists_isRegular_and_not_isRegular_fin_four :
    (∃ H : Hypergraph (Fin 4), H.IsUniform 4 ∧ H.IsRegularOfDegree 1 ∧ H.IsRegular) ∧
      ∃ H : Hypergraph (Fin 3), E(H).Nonempty ∧ H.IsUniform 2 ∧ ¬ H.IsRegular := by
  refine ⟨?_, ?_⟩
  · let H : Hypergraph (Fin 4) :=
      { vertexSet := Set.univ, edgeSet := {Set.univ},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    have hreg : H.IsRegularOfDegree 1 := fun v _ ↦ by
      have hinc : H.incEdges v = {Set.univ} := by
        ext e; simp only [H, mem_incEdges_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.mem_univ v⟩⟩
      rw [degree_def, hinc, Set.ncard_singleton]
    exact ⟨H, by rintro e rfl; exact ⟨Set.toFinite _, by simp⟩, hreg, hreg.isRegular⟩
  · let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {{0, 1}},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨{0, 1}, rfl⟩,
      by rintro e rfl; exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩, fun hreg ↦ ?_⟩
    have h0 : H.degree 0 = 1 := by
      have hinc : H.incEdges 0 = {{0, 1}} := by
        ext e; simp only [H, mem_incEdges_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ by simp⟩⟩
      rw [degree_def, hinc, Set.ncard_singleton]
    have h2 : H.degree 2 = 0 := by
      have hinc : H.incEdges 2 = ∅ := by
        ext e; simp only [H, mem_incEdges_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨rfl, hmem⟩; simp at hmem
      rw [degree_def, hinc, Set.ncard_empty]
    have heq := (H.isRegular_iff_forall_degree_eq rfl).mp hreg 0 2
    omega

/-- `[Nontrivial]` positive and negative witnesses for `Hypergraph.IsOddColorable`:
the single `4`-edge hypergraph on `Fin 4` is `4`-uniform and `4`-odd-colorable, whereas the
`2`-uniform triangle `K_3` on `Fin 3` is `2`-regular yet not `2`-odd-colorable. -/
theorem exists_isOddColorable_and_not_isOddColorable :
    (∃ H : Hypergraph (Fin 4), E(H).Nonempty ∧ H.IsUniform 4 ∧ H.IsOddColorable 4) ∧
      ∃ H : Hypergraph (Fin 3),
        E(H).Nonempty ∧ H.IsUniform 2 ∧ H.IsRegularOfDegree 2 ∧ ¬ H.IsOddColorable 2 := by
  refine ⟨?_, ?_⟩
  · let H : Hypergraph (Fin 4) :=
      { vertexSet := Set.univ, edgeSet := {Set.univ},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨Set.univ, rfl⟩, by rintro e rfl; exact ⟨Set.toFinite _, by simp⟩,
      by decide, ⟨2, rfl⟩, ![2, 0, 0, 0], fun e he hfin ↦ ?_⟩
    rcases Set.mem_singleton_iff.mp he with rfl
    rw [show hfin.toFinset = Finset.univ by ext x; simp]; decide
  · let H : Hypergraph (Fin 3) :=
      { vertexSet := Set.univ, edgeSet := {{0, 1}, {1, 2}, {0, 2}},
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
    refine ⟨H, ⟨{0, 1}, Or.inl rfl⟩,
      by rintro e (rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, by rw [Set.ncard_pair (by decide)]⟩,
      fun v _ ↦ ?_, ?_⟩
    · rw [← H.card_incEdgeFinset v]
      have hinc : ∀ u : Fin 3, H.incEdgeFinset u =
          ({({0, 1} : Finset (Fin 3)), {1, 2}, {0, 2}} : Finset (Finset (Fin 3))).filter
            fun s ↦ u ∈ s := fun u ↦ by
        ext s; simp only [mem_incEdgeFinset, H, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine and_congr_left fun _ ↦ ⟨?_, ?_⟩ <;> rintro (h | h | h)
        · exact Or.inl (Finset.coe_injective (by simpa using h))
        · exact Or.inr (Or.inl (Finset.coe_injective (by simpa using h)))
        · exact Or.inr (Or.inr (Finset.coe_injective (by simpa using h)))
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inl (by simp [h]))
        · exact Or.inr (Or.inr (by simp [h]))
      rw [hinc v]; fin_cases v <;> decide
    · rintro ⟨-, -, φ, hφ⟩
      have hpair : ∀ (a b : Fin 3), a ≠ b → ({a, b} : Set (Fin 3)) ∈ E(H) → φ a + φ b = 1 :=
        fun a b hab he ↦ by
          have hsum := hφ {a, b} he (Set.toFinite _)
          rw [show (Set.toFinite ({a, b} : Set (Fin 3))).toFinset = {a, b} by ext x; simp,
            Finset.sum_pair hab] at hsum; simpa using hsum
      have hsum : (φ 0 + φ 1) + (φ 1 + φ 2) + (φ 0 + φ 2) = 1 + 1 + 1 := by
        rw [hpair 0 1 (by decide) (Or.inl rfl), hpair 1 2 (by decide) (Or.inr (Or.inl rfl)),
          hpair 0 2 (by decide) (Or.inr (Or.inr rfl))]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      have hzero : (φ 0 + φ 1) + (φ 1 + φ 2) + (φ 0 + φ 2) = (0 : ZMod 2) := by
        calc (φ 0 + φ 1) + (φ 1 + φ 2) + (φ 0 + φ 2)
            = (φ 0 + φ 0) + (φ 1 + φ 1) + (φ 2 + φ 2) := by ring
          _ = 0 := by simp [h2]
      rw [hzero] at hsum; exact (by decide : (0 : ZMod 2) ≠ 1 + 1 + 1) hsum

end NonVacuityWitnesses

end Hypergraph
