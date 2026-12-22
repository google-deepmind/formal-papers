module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.Ends
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Preferential Attachment Recursive Trees and Genealogical Ray Structure

Develops deterministic graph-theoretic and Ionescu–Tulcea measure-theoretic foundations connecting
preferential attachment recursive trees to Crump–Mode–Jagers (CMJ) branching processes:
`SimpleGraph` local-finiteness/ray/end invariance, `RecursiveParentSeq` out-degrees and recursive
trees, Ulam–Harris genealogical trees `cmjGenealogicalGraph`, and `preferentialAttachmentLaw`.

## Main declarations

- `PaperLib.SimpleGraph.nonempty_locallyFinite_iff_not_exists_isStar_infinite`,
  `PaperLib.SimpleGraph.Iso.nonempty_locallyFinite_iff`,
  `PaperLib.SimpleGraph.Iso.exists_isStar_infinite_iff`,
  `PaperLib.SimpleGraph.Iso.existsUnique_isRay_iff`, `PaperLib.SimpleGraph.Iso.graphEndEquiv`,
  `PaperLib.SimpleGraph.Iso.isOneEnded_iff`, `PaperLib.SimpleGraph.IsTree.exists_isRay_root`,
  `PaperLib.SimpleGraph.IsTree.isOneEnded_of_existsUnique_isRay`
- `PaperLib.ProbabilityTheory.RecursiveParentSeq`, `PaperLib.ProbabilityTheory.recursiveOutDegree`,
  `PaperLib.ProbabilityTheory.recursivePrefixOutDegree`,
  `PaperLib.ProbabilityTheory.recursiveOutDegreeInf`,
  `PaperLib.ProbabilityTheory.recursiveTreeGraphFin`,
  `PaperLib.ProbabilityTheory.isTree_recursiveTreeGraphFin`,
  `PaperLib.ProbabilityTheory.recursiveTreeGraph`,
  `PaperLib.ProbabilityTheory.isTree_recursiveTreeGraph`,
  `PaperLib.ProbabilityTheory.nonempty_locallyFinite_recursiveTreeGraph_iff`,
  `PaperLib.ProbabilityTheory.cmjGenealogicalGraph`,
  `PaperLib.ProbabilityTheory.isTree_cmjGenealogicalGraph`,
  `PaperLib.ProbabilityTheory.cmjGenealogicalGraph_isRay_exists_cons`,
  `PaperLib.ProbabilityTheory.exists_isRay_cmjGenealogicalGraph`
- `PaperLib.ProbabilityTheory.preferentialAttachmentKernel`,
  `PaperLib.ProbabilityTheory.preferentialAttachmentLaw`,
  `PaperLib.ProbabilityTheory.preferentialAttachmentLaw_cylinder`,
  `PaperLib.ProbabilityTheory.preferentialAttachmentLaw_real_cylinder`,
  `PaperLib.ProbabilityTheory.ext_recursiveParentSeq_of_cylinder`,
  `PaperLib.ProbabilityTheory.eq_preferentialAttachmentLaw_of_cylinder_prod`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W : Type*}

/-- A simple graph admits a `LocallyFinite` structure iff every vertex neighborhood is finite. -/
theorem nonempty_locallyFinite_iff_forall_finite_neighborSet (G : SimpleGraph V) :
    Nonempty G.LocallyFinite ↔ ∀ v : V, (G.neighborSet v).Finite :=
  ⟨fun ⟨h⟩ v ↦ let _ := h v; Set.toFinite (G.neighborSet v), fun h ↦ ⟨fun v ↦ (h v).fintype⟩⟩

/-- A simple graph contains an infinite star subgraph iff some vertex has infinite neighborhood. -/
theorem exists_isStar_infinite_iff_exists_infinite_neighborSet (G : SimpleGraph V) :
    (∃ S : G.Subgraph, S.IsStar ∧ S.verts.Infinite) ↔ ∃ c : V, (G.neighborSet c).Infinite := by
  refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨G.fullStarSubgraph c, G.isStar_fullStarSubgraph c,
    (G.infinite_verts_fullStarSubgraph_iff c).mpr hc⟩⟩
  rintro ⟨S, hS, hinf⟩; obtain ⟨c, hcS, hc⟩ := Subgraph.isStar_iff_exists_center.mp hS
  refine ⟨c, fun hfin ↦ hinf ((hfin.insert c).subset fun v hv ↦ ?_)⟩
  by_cases hvc : v = c
  · subst hvc; exact Set.mem_insert v _
  · exact Set.mem_insert_of_mem c (S.adj_sub ((hc c v).mpr ⟨hcS, hv, Ne.symm hvc, Or.inl rfl⟩))

/-- A simple graph is locally finite iff it contains no infinite star subgraph. -/
theorem nonempty_locallyFinite_iff_not_exists_isStar_infinite (G : SimpleGraph V) :
    Nonempty G.LocallyFinite ↔ ¬ ∃ S : G.Subgraph, S.IsStar ∧ S.verts.Infinite := by
  rw [nonempty_locallyFinite_iff_forall_finite_neighborSet,
    exists_isStar_infinite_iff_exists_infinite_neighborSet]; push Not; rfl

private lemma Iso.finite_neighborSet_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (hv : (G.neighborSet v).Finite) : (H.neighborSet (e v)).Finite :=
  (hv.image e).subset fun w hw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw),
    e.apply_symm_apply w⟩

/-- Isomorphic simple graphs are locally finite together. -/
theorem Iso.nonempty_locallyFinite_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Nonempty G.LocallyFinite ↔ Nonempty H.LocallyFinite := by
  rw [nonempty_locallyFinite_iff_forall_finite_neighborSet G,
    nonempty_locallyFinite_iff_forall_finite_neighborSet H]
  exact ⟨fun h w ↦ by simpa using Iso.finite_neighborSet_map e (e.symm w) (h (e.symm w)),
    fun h v ↦ by simpa using Iso.finite_neighborSet_map e.symm (e v) (h (e v))⟩

/-- Isomorphic simple graphs contain infinite star subgraphs together. -/
theorem Iso.exists_isStar_infinite_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ S : G.Subgraph, S.IsStar ∧ S.verts.Infinite) ↔
      ∃ S : H.Subgraph, S.IsStar ∧ S.verts.Infinite := by
  rw [← not_iff_not, ← nonempty_locallyFinite_iff_not_exists_isStar_infinite G,
    ← nonempty_locallyFinite_iff_not_exists_isStar_infinite H, Iso.nonempty_locallyFinite_iff e]

/-- Rooted graph isomorphism invariance of existence and uniqueness of a rooted ray. -/
theorem Iso.existsUnique_isRay_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r₀ : V} {r₀' : W} (hr₀ : e r₀ = r₀') :
    (∃! r : ℕ → V, G.IsRay r ∧ r 0 = r₀) ↔ ∃! r' : ℕ → W, H.IsRay r' ∧ r' 0 = r₀' := by
  subst hr₀; refine (Equiv.piCongrRight fun _ : ℕ ↦ e.toEquiv).existsUnique_congr fun r ↦ ?_
  simp only [Equiv.piCongrRight_apply, isRay_iff, RelIso.coe_fn_toEquiv]
  refine and_congr (and_congr ?_ (forall_congr' fun _ ↦ e.map_rel_iff.symm)) e.injective.eq_iff.symm
  exact ⟨fun h ↦ e.injective.comp h, fun h _ _ hab ↦ h (congrArg e hab)⟩

/-- Bijection on Halin–Diestel graph ends induced by a graph isomorphism `e : G ≃g H`. -/
def Iso.graphEndEquiv {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.GraphEnd ≃ H.GraphEnd where
  toFun := PaperLib.SimpleGraph.GraphEnd.map e.toHom e.injective
  invFun := PaperLib.SimpleGraph.GraphEnd.map e.symm.toHom e.symm.injective
  left_inv ω := ω.ind fun r ↦
    congrArg Ray.toEnd (Subtype.ext (funext fun n ↦ e.symm_apply_apply (r.val n)))
  right_inv ω' := ω'.ind fun r' ↦
    congrArg Ray.toEnd (Subtype.ext (funext fun n ↦ e.apply_symm_apply (r'.val n)))

/-- Definitional characterization of `PaperLib.SimpleGraph.Iso.graphEndEquiv` on ray ends. -/
lemma Iso.graphEndEquiv_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (r : G.Ray) :
    Iso.graphEndEquiv e r.toEnd = (e.mapRay r).toEnd := by rfl

@[simp, grind =] lemma Iso.graphEndEquiv_toEnd {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : G.Ray) : Iso.graphEndEquiv e r.toEnd = (e.mapRay r).toEnd := by rfl

/-- One-endedness is invariant under graph isomorphism. -/
theorem Iso.isOneEnded_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsOneEnded ↔ H.IsOneEnded := by
  simp only [_root_.SimpleGraph.isOneEnded_iff]
  exact ⟨fun ⟨u⟩ ↦ ⟨@Equiv.unique _ _ u (Iso.graphEndEquiv e.symm)⟩,
    fun ⟨u⟩ ↦ ⟨@Equiv.unique _ _ u (Iso.graphEndEquiv e)⟩⟩

/-- Every infinite locally finite tree admits a ray rooted at any prescribed vertex `o`. -/
theorem IsTree.exists_isRay_root {G : SimpleGraph V} (hT : G.IsTree) [Infinite V]
    (hlf : Nonempty G.LocallyFinite) (o : V) : ∃ r : ℕ → V, G.IsRay r ∧ r 0 = o := by
  have hfin := (nonempty_locallyFinite_iff_forall_finite_neighborSet G).mp hlf
  rcases hT.connected.exists_infinite_neighborSet_or_exists_isRay with ⟨v, hv⟩ | ⟨r, hr⟩
  · exact (hv (hfin v)).elim
  · let R : G.Ray := ⟨r, hr⟩
    have hmem : PaperLib.SimpleGraph.ContainsRayOfEnd (le_refl G) R.toEnd :=
      (PaperLib.SimpleGraph.containsRayOfEnd_iff (le_refl G)).mpr
        ⟨R, congrArg Ray.toEnd (Subtype.ext rfl)⟩
    obtain ⟨R', hR'0, _⟩ := (PaperLib.SimpleGraph.containsRootedRayOfEnd_iff (le_refl G)).mp
      ((PaperLib.SimpleGraph.IsTree.containsRayOfEnd_iff_containsRootedRayOfEnd
        (le_refl G) hT o R.toEnd).mp hmem)
    exact ⟨R'.val, R'.property, hR'0⟩

/-- Any tree `G` possessing a unique rooted ray from a root `o` is one-ended. -/
theorem IsTree.isOneEnded_of_existsUnique_isRay {G : SimpleGraph V} (hT : G.IsTree) {o : V}
    (h : ∃! r : ℕ → V, G.IsRay r ∧ r 0 = o) : G.IsOneEnded := by
  obtain ⟨r₀, ⟨hr₀, _⟩, huniq⟩ := h; let R₀ : G.Ray := ⟨r₀, hr₀⟩
  rw [isOneEnded_iff_nonempty_and_subsingleton]
  refine ⟨⟨R₀.toEnd⟩, ⟨fun ω₁ ω₂ ↦ ?_⟩⟩
  suffices hall : ∀ ω : G.GraphEnd, ω = R₀.toEnd from (hall ω₁).trans (hall ω₂).symm
  intro ω
  have hmem : PaperLib.SimpleGraph.ContainsRayOfEnd (le_refl G) ω :=
    ω.ind fun r ↦ (PaperLib.SimpleGraph.containsRayOfEnd_iff (le_refl G)).mpr
      ⟨r, congrArg Ray.toEnd (Subtype.ext rfl)⟩
  obtain ⟨r, hr_root, hr_end⟩ := (PaperLib.SimpleGraph.containsRootedRayOfEnd_iff (le_refl G)).mp
    ((PaperLib.SimpleGraph.IsTree.containsRayOfEnd_iff_containsRootedRayOfEnd
      (le_refl G) hT o ω).mp hmem)
  have heq : r = R₀ := Subtype.ext (huniq r.val ⟨r.property, hr_root⟩)
  have hofLe : PaperLib.SimpleGraph.Ray.ofLe (le_refl G) r = r := Subtype.ext rfl
  rw [← hr_end, hofLe, heq]

end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory

/-! ### Parent Trajectory Space and Out-Degrees -/

/-- Recursive tree parent trajectory space $\Pi = \prod_{n=0}^\infty \{0, \dots, n\}$. -/
abbrev RecursiveParentSeq : Type := ∀ n : ℕ, Fin (n + 1)

/-- Step-`n` out-degree $\mathrm{deg}_n^+(\pi, m) = |\{k < n : \pi_k = m\}|$ of vertex `m`. -/
def recursiveOutDegree (π : RecursiveParentSeq) (n m : ℕ) : ℕ :=
  ((Finset.range n).filter fun k ↦ (π k : ℕ) = m).card

/-- Definitional unfolding of `recursiveOutDegree`. -/
theorem recursiveOutDegree_def (π : RecursiveParentSeq) (n m : ℕ) :
    recursiveOutDegree π n m = ((Finset.range n).filter fun k ↦ (π k : ℕ) = m).card := by rfl

@[simp, grind =] theorem recursiveOutDegree_zero (π : RecursiveParentSeq) (m : ℕ) :
    recursiveOutDegree π 0 m = 0 := by simp [recursiveOutDegree_def]

@[simp, grind =] theorem recursiveOutDegree_succ (π : RecursiveParentSeq) (n m : ℕ) :
    recursiveOutDegree π (n + 1) m =
      recursiveOutDegree π n m + if (π n : ℕ) = m then 1 else 0 := by
  simp only [recursiveOutDegree_def, Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Nat.add_comm]

private lemma recursiveOutDegree_eq_zero_of_le (π : RecursiveParentSeq) {n m : ℕ} (h : n ≤ m) :
    recursiveOutDegree π n m = 0 := by
  rw [recursiveOutDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk; have := Finset.mem_range.mp hk; have := (π k).isLt; omega

/-- Monotonicity of `n ↦ recursiveOutDegree π n m`. -/
theorem recursiveOutDegree_mono (π : RecursiveParentSeq) (m : ℕ) :
    Monotone (fun n ↦ recursiveOutDegree π n m) := fun _ _ h ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- Every step-`n` out-degree is at most `n`. -/
theorem recursiveOutDegree_le (π : RecursiveParentSeq) (n m : ℕ) :
    recursiveOutDegree π n m ≤ n := by
  simpa [recursiveOutDegree_def] using
    Finset.card_filter_le (Finset.range n) (fun k ↦ (π k : ℕ) = m)

/-- Locality of `recursiveOutDegree π n m` in the prefix `(π 0, ..., π (n - 1))`. -/
theorem recursiveOutDegree_congr {π₁ π₂ : RecursiveParentSeq} {n : ℕ}
    (h : ∀ k < n, π₁ k = π₂ k) (m : ℕ) :
    recursiveOutDegree π₁ n m = recursiveOutDegree π₂ n m := by
  simp only [recursiveOutDegree_def]
  exact congrArg Finset.card (Finset.filter_congr fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)])

/-- The step-`n` out-degrees over `{0, ..., n}` sum to `n`. -/
theorem sum_recursiveOutDegree_range_succ (π : RecursiveParentSeq) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), recursiveOutDegree π n j = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, recursiveOutDegree_eq_zero_of_le π le_rfl, add_zero]
    simp_rw [recursiveOutDegree_succ, Finset.sum_add_distrib, ih]
    simp [Finset.mem_range.mpr (π n).isLt]

/-- Step-`n` out-degree $\mathrm{deg}_n^+(p, m)$ computed from `p : ∀ k : Fin N, Fin (k.1 + 1)`. -/
def recursivePrefixOutDegree {N : ℕ} (p : ∀ k : Fin N, Fin (k.val + 1)) (n m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter fun k ↦ k.val < n ∧ (p k : ℕ) = m).card

/-- Definitional unfolding of `recursivePrefixOutDegree`. -/
theorem recursivePrefixOutDegree_def {N : ℕ} (p : ∀ k : Fin N, Fin (k.val + 1)) (n m : ℕ) :
    recursivePrefixOutDegree p n m =
      ((Finset.univ : Finset (Fin N)).filter fun k ↦ k.val < n ∧ (p k : ℕ) = m).card := by rfl

@[simp, grind =] theorem recursivePrefixOutDegree_zero {N : ℕ} (p : ∀ k : Fin N, Fin (k.val + 1))
    (m : ℕ) : recursivePrefixOutDegree p 0 m = 0 := by simp [recursivePrefixOutDegree_def]

/-- Agreement between `recursiveOutDegree π n m` and `recursivePrefixOutDegree` for `n ≤ N`. -/
theorem recursiveOutDegree_eq_recursivePrefixOutDegree (π : RecursiveParentSeq) {N n : ℕ}
    (hn : n ≤ N) (m : ℕ) :
    recursiveOutDegree π n m = recursivePrefixOutDegree (fun k : Fin N ↦ π k.val) n m := by
  simp only [recursiveOutDegree_def, recursivePrefixOutDegree_def]
  refine Finset.card_bij (fun k hk ↦ ⟨k, Nat.lt_of_lt_of_le (Finset.mem_range.mp
      (Finset.mem_filter.mp hk).1) hn⟩)
    (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ congrArg Fin.val h) fun k hk ↦ ?_
  · obtain ⟨hkr, hkm⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hkr, hkm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk.2⟩, rfl⟩

private lemma recursivePrefixOutDegree_castSucc {N : ℕ} (p : ∀ k : Fin (N + 1), Fin (k.val + 1))
    {n : ℕ} (hn : n ≤ N) (m : ℕ) :
    recursivePrefixOutDegree (fun k : Fin N ↦ p k.castSucc) n m =
      recursivePrefixOutDegree p n m := by
  simp only [recursivePrefixOutDegree_def]
  refine Finset.card_bij (fun k _ ↦ k.castSucc)
    (fun k hk ↦ by simpa using hk) (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h) fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨⟨k.val, Nat.lt_of_lt_of_le hk.1 hn⟩, by simp [hk.1, hk.2], rfl⟩

/-- For `n ≤ N`, the prefix out-degrees `recursivePrefixOutDegree p n j` over `j ≤ n` sum to `n`. -/
theorem sum_recursivePrefixOutDegree_range_succ {N : ℕ} (p : ∀ k : Fin N, Fin (k.val + 1))
    {n : ℕ} (hn : n ≤ N) : ∑ j ∈ Finset.range (n + 1), recursivePrefixOutDegree p n j = n := by
  let π : RecursiveParentSeq := fun k ↦ if hk : k < N then p ⟨k, hk⟩ else 0
  have heq : ∀ j, recursivePrefixOutDegree p n j = recursiveOutDegree π n j := fun j ↦ by
    rw [recursiveOutDegree_eq_recursivePrefixOutDegree π hn j]; congr 1; ext k; simp [π, k.isLt]
  simp_rw [heq, sum_recursiveOutDegree_range_succ]

/-- Asymptotic out-degree $\mathrm{deg}_\infty^+(\pi, m) = |\{k \in \mathbb{N} : \pi_k = m\}|$. -/
def recursiveOutDegreeInf (π : RecursiveParentSeq) (m : ℕ) : ℕ∞ :=
  ENat.card {k : ℕ // (π k : ℕ) = m}

/-- Definitional unfolding of `recursiveOutDegreeInf`. -/
theorem recursiveOutDegreeInf_def (π : RecursiveParentSeq) (m : ℕ) :
    recursiveOutDegreeInf π m = ENat.card {k : ℕ // (π k : ℕ) = m} := by rfl

/-- The asymptotic out-degree equals the supremum of step-`n` out-degrees over `n : ℕ`. -/
theorem recursiveOutDegreeInf_eq_iSup (π : RecursiveParentSeq) (m : ℕ) :
    recursiveOutDegreeInf π m = ⨆ n : ℕ, (recursiveOutDegree π n m : ℕ∞) := by
  change {k : ℕ | (π k : ℕ) = m}.encard = _
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · by_cases hfin : {k : ℕ | (π k : ℕ) = m}.Finite
    · obtain ⟨N, hN⟩ := hfin.bddAbove
      have hsub : hfin.toFinset ⊆ (Finset.range (N + 1)).filter (fun k ↦ (π k : ℕ) = m) :=
        fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (hN (hfin.mem_toFinset.mp hk))), hfin.mem_toFinset.mp hk⟩
      exact hfin.encard_eq_coe_toFinset_card.trans_le ((Nat.cast_le.mpr
        (Finset.card_le_card hsub)).trans
        (le_iSup (fun n : ℕ ↦ (recursiveOutDegree π n m : ℕ∞)) (N + 1)))
    · have hinf : {k : ℕ | (π k : ℕ) = m}.Infinite := hfin
      rw [hinf.encard_eq, top_le_iff]; by_contra hne
      lift (⨆ n : ℕ, (recursiveOutDegree π n m : ℕ∞)) to ℕ using hne with M hM
      obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq (M + 1)
      have hsub : F ⊆ (Finset.range (F.sup id + 1)).filter (fun k ↦ (π k : ℕ) = m) := fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)), hFsub hk⟩
      have hle : ((M + 1 : ℕ) : ℕ∞) ≤ (M : ℕ∞) := hM ▸ (Nat.cast_le.mpr
        (hFcard ▸ Finset.card_le_card hsub)).trans
        (le_iSup (fun n : ℕ ↦ (recursiveOutDegree π n m : ℕ∞)) (F.sup id + 1))
      exact absurd (Nat.cast_le.mp hle) (by omega)
  · rw [recursiveOutDegree_def, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun k hk ↦ (Finset.mem_filter.mp hk).2

/-- The asymptotic out-degree also equals $\sup_{n \ge m} \mathrm{deg}_n^+(\pi, m)$. -/
theorem recursiveOutDegreeInf_eq_biSup_ge (π : RecursiveParentSeq) (m : ℕ) :
    recursiveOutDegreeInf π m = ⨆ (n : ℕ) (_ : m ≤ n), (recursiveOutDegree π n m : ℕ∞) := by
  rw [recursiveOutDegreeInf_eq_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_)
    (iSup₂_le fun n _ ↦ le_iSup (fun k : ℕ ↦ (recursiveOutDegree π k m : ℕ∞)) n)
  by_cases hmn : m ≤ n
  · exact le_iSup₂_of_le n hmn le_rfl
  · rw [recursiveOutDegree_eq_zero_of_le π (by omega)]; exact bot_le

/-- Vertex `m` has finite asymptotic out-degree iff `{k : ℕ | (π k : ℕ) = m}` is finite. -/
theorem recursiveOutDegreeInf_lt_top_iff (π : RecursiveParentSeq) (m : ℕ) :
    recursiveOutDegreeInf π m < ⊤ ↔ {k : ℕ | (π k : ℕ) = m}.Finite := by
  change {k : ℕ | (π k : ℕ) = m}.encard < ⊤ ↔ _; exact Set.encard_lt_top_iff

/-! ### Finite and Infinite Recursive Trees -/

/-- Finite recursive tree $\mathcal{T}_n(\pi)$ on `Fin (n + 1)` with edges `{π k, k + 1}`
(`k < n`). -/
@[expose] def recursiveTreeGraphFin (π : RecursiveParentSeq) (n : ℕ) :
    SimpleGraph (Fin (n + 1)) where
  Adj a b := (∃ k < n, a.val = (π k).val ∧ b.val = k + 1) ∨ (∃ k < n, b.val = (π k).val ∧
      a.val = k + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro a (⟨k, _, _, _⟩ | ⟨k, _, _, _⟩) <;> { have := (π k).isLt; omega }⟩

/-- Definitional unfolding of `recursiveTreeGraphFin`. -/
theorem recursiveTreeGraphFin_def (π : RecursiveParentSeq) (n : ℕ) :
    recursiveTreeGraphFin π n =
      { Adj := fun a b ↦
          (∃ k < n, a.val = (π k).val ∧ b.val = k + 1) ∨ (∃ k < n, b.val = (π k).val ∧
              a.val = k + 1)
        symm := (recursiveTreeGraphFin π n).symm
        loopless := (recursiveTreeGraphFin π n).loopless } := rfl

@[simp, grind =] theorem recursiveTreeGraphFin_adj (π : RecursiveParentSeq) (n : ℕ)
    (a b : Fin (n + 1)) : (recursiveTreeGraphFin π n).Adj a b ↔
      (∃ k < n, a.val = (π k).val ∧ b.val = k + 1) ∨ (∃ k < n, b.val = (π k).val ∧
          a.val = k + 1) := Iff.rfl

private def recursiveTreeGraphFinSuccHom (π : RecursiveParentSeq) (n : ℕ) :
    recursiveTreeGraphFin π n →g recursiveTreeGraphFin π (n + 1) where
  toFun := Fin.castSucc
  map_rel' := by rintro a b (⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩)
                 · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
                 · exact Or.inr ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩

/-- Every finite recursive tree `recursiveTreeGraphFin π n` is a tree (by induction on `n`). -/
theorem isTree_recursiveTreeGraphFin (π : RecursiveParentSeq) (n : ℕ) :
    (recursiveTreeGraphFin π n).IsTree := by
  induction n with
  | zero =>
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact SimpleGraph.IsTree.of_subsingleton
  | succ n ih =>
    have h0 : ∀ x : Fin (n + 2), (recursiveTreeGraphFin π (n + 1)).Reachable 0 x := fun x ↦ by
      rcases Fin.eq_castSucc_or_eq_last x with ⟨x', rfl⟩ | rfl
      · obtain ⟨p⟩ := ih.connected 0 x'
        exact (p.map (recursiveTreeGraphFinSuccHom π n)).reachable
      · obtain ⟨p⟩ := ih.connected 0 (π n)
        exact (p.map (recursiveTreeGraphFinSuccHom π n)).reachable.trans
          (SimpleGraph.Adj.reachable (Or.inl ⟨n, Nat.lt_succ_self n, rfl, rfl⟩))
    refine ⟨(SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ (h0 u).symm.trans (h0 v), ⟨0⟩⟩,
      SimpleGraph.isAcyclic_of_forall_adj_le_eq Fin.val fun x u w hxu hxw hle₁ hle₂ ↦ ?_⟩
    have hpar : ∀ {y : Fin (n + 2)}, (recursiveTreeGraphFin π (n + 1)).Adj x y → y.val ≤ x.val →
        y.val = (π (x.val - 1)).val := by
      rintro y (⟨k, _, h1, h2⟩ | ⟨k, _, h1, h2⟩) hy
      · have := (π k).isLt; omega
      · have hk : k = x.val - 1 := by omega
        exact hk ▸ h1
    exact Fin.ext ((hpar hxu hle₁).trans (hpar hxw hle₂).symm)

/-- Infinite recursive tree $\mathcal{T}_\infty(\pi)$ on `ℕ` with edges `{π k, k + 1}` (`k : ℕ`). -/
@[expose] def recursiveTreeGraph (π : RecursiveParentSeq) : SimpleGraph ℕ where
  Adj a b := (∃ k : ℕ, a = (π k).val ∧ b = k + 1) ∨ (∃ k : ℕ, b = (π k).val ∧ a = k + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro a (⟨k, _, _⟩ | ⟨k, _, _⟩) <;> { have := (π k).isLt; omega }⟩

/-- Definitional unfolding of `recursiveTreeGraph`. -/
theorem recursiveTreeGraph_def (π : RecursiveParentSeq) :
    recursiveTreeGraph π =
      { Adj := fun a b ↦ (∃ k : ℕ, a = (π k).val ∧ b = k + 1) ∨ (∃ k : ℕ, b = (π k).val ∧ a = k + 1)
        symm := (recursiveTreeGraph π).symm
        loopless := (recursiveTreeGraph π).loopless } := rfl

@[simp, grind =] theorem recursiveTreeGraph_adj (π : RecursiveParentSeq) (a b : ℕ) :
    (recursiveTreeGraph π).Adj a b ↔
      (∃ k : ℕ, a = (π k).val ∧ b = k + 1) ∨ (∃ k : ℕ, b = (π k).val ∧ a = k + 1) := Iff.rfl

private def recursiveTreeGraphFinHom (π : RecursiveParentSeq) (n : ℕ) :
    recursiveTreeGraphFin π n →g recursiveTreeGraph π where
  toFun a := a.val
  map_rel' := by rintro a b (⟨k, _, h1, h2⟩ | ⟨k, _, h1, h2⟩)
                 · exact Or.inl ⟨k, h1, h2⟩
                 · exact Or.inr ⟨k, h1, h2⟩

/-- The infinite recursive tree `recursiveTreeGraph π` is a tree. -/
theorem isTree_recursiveTreeGraph (π : RecursiveParentSeq) :
    (recursiveTreeGraph π).IsTree := by
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩,
    SimpleGraph.isAcyclic_of_forall_adj_le_eq (id : ℕ → ℕ) fun x u w hxu hxw hle₁ hle₂ ↦ ?_⟩
  · obtain ⟨p⟩ := (isTree_recursiveTreeGraphFin π (max u v)).connected
      ⟨u, Nat.lt_succ_of_le (le_max_left u v)⟩ ⟨v, Nat.lt_succ_of_le (le_max_right u v)⟩
    exact ⟨p.map (recursiveTreeGraphFinHom π (max u v))⟩
  · dsimp only [id_eq] at hle₁ hle₂
    have hpar : ∀ {y : ℕ}, (recursiveTreeGraph π).Adj x y → y ≤ x → y = (π (x - 1)).val := by
      rintro y (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩) hy
      · have := (π k).isLt; omega
      · obtain rfl : x = k + 1 := h2; exact h1
    exact (hpar hxu hle₁).trans (hpar hxw hle₂).symm

/-- The neighbor set of root `0` in `recursiveTreeGraph π` is `{k + 1 | (π k : ℕ) = 0}`. -/
@[simp, grind =] theorem neighborSet_recursiveTreeGraph_zero (π : RecursiveParentSeq) :
    (recursiveTreeGraph π).neighborSet 0 = (fun k : ℕ ↦ k + 1) '' {k : ℕ | (π k : ℕ) = 0} := by
  ext x
  simp only [SimpleGraph.mem_neighborSet, recursiveTreeGraph_adj, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨k, hk, hx⟩ ↦ Or.inl ⟨k, hk.symm, hx.symm⟩⟩
  rintro (⟨k, hk, rfl⟩ | ⟨_, _, h0⟩)
  · exact ⟨k, hk.symm, rfl⟩
  · omega

/-- The neighbor set of `m + 1` in `recursiveTreeGraph π` is
`insert (π m) {k + 1 | π k = m + 1}`. -/
@[simp, grind =] theorem neighborSet_recursiveTreeGraph_succ (π : RecursiveParentSeq) (m : ℕ) :
    (recursiveTreeGraph π).neighborSet (m + 1) =
      insert (π m : ℕ) ((fun k : ℕ ↦ k + 1) '' {k : ℕ | (π k : ℕ) = m + 1}) := by
  ext x
  simp only [SimpleGraph.mem_neighborSet, recursiveTreeGraph_adj, Set.mem_insert_iff,
    Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, rfl, hkm⟩)
    · exact Or.inr ⟨k, hk.symm, rfl⟩
    · have hk : k = m := by omega
      exact Or.inl (hk ▸ rfl)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inr ⟨m, rfl, rfl⟩
    · exact Or.inl ⟨k, hk.symm, rfl⟩

/-- Exact neighborhood description for `m ≥ 1` in `recursiveTreeGraph π`. -/
theorem neighborSet_recursiveTreeGraph_of_one_le (π : RecursiveParentSeq) {m : ℕ} (hm : 1 ≤ m) :
    (recursiveTreeGraph π).neighborSet m =
      insert (π (m - 1) : ℕ) ((fun k : ℕ ↦ k + 1) '' {k : ℕ | (π k : ℕ) = m}) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 d, neighborSet_recursiveTreeGraph_succ]; rfl

/-- `m` has finite neighborhood in `recursiveTreeGraph π` iff `{k | (π k : ℕ) = m}` is finite. -/
theorem finite_neighborSet_recursiveTreeGraph_iff (π : RecursiveParentSeq) (m : ℕ) :
    ((recursiveTreeGraph π).neighborSet m).Finite ↔ {k : ℕ | (π k : ℕ) = m}.Finite := by
  cases m with
  | zero => rw [neighborSet_recursiveTreeGraph_zero, Set.finite_image_iff Nat.succ_injective.injOn]
  | succ m => rw [neighborSet_recursiveTreeGraph_succ, Set.finite_insert,
      Set.finite_image_iff Nat.succ_injective.injOn]

/-- `recursiveTreeGraph π` is locally finite iff every vertex has finite asymptotic out-degree. -/
theorem nonempty_locallyFinite_recursiveTreeGraph_iff (π : RecursiveParentSeq) :
    Nonempty (recursiveTreeGraph π).LocallyFinite ↔ ∀ m : ℕ, recursiveOutDegreeInf π m < ⊤ := by
  rw [PaperLib.SimpleGraph.nonempty_locallyFinite_iff_forall_finite_neighborSet]
  exact forall_congr' fun m ↦ (finite_neighborSet_recursiveTreeGraph_iff π m).trans
    (recursiveOutDegreeInf_lt_top_iff π m).symm

/-- `recursiveTreeGraph π` is locally finite iff it contains no infinite star subgraph. -/
theorem nonempty_locallyFinite_recursiveTreeGraph_iff_not_exists_isStar_infinite
    (π : RecursiveParentSeq) : Nonempty (recursiveTreeGraph π).LocallyFinite ↔
      ¬ ∃ S : (recursiveTreeGraph π).Subgraph, S.IsStar ∧ S.verts.Infinite :=
  PaperLib.SimpleGraph.nonempty_locallyFinite_iff_not_exists_isStar_infinite _

/-! ### Ulam–Harris Genealogical Trees -/

/-- Ulam–Harris genealogical graph on `V : Set (List ℕ)` (`[]` root, `j :: u` child `j` of `u`). -/
@[expose] def cmjGenealogicalGraph (V : Set (List ℕ)) : SimpleGraph V where
  Adj u w := (∃ j : ℕ, w.val = j :: u.val) ∨ (∃ j : ℕ, u.val = j :: w.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by rintro u (⟨_, h⟩ | ⟨_, h⟩) <;> { have := congrArg List.length h; simp at this }⟩

/-- Definitional unfolding of `cmjGenealogicalGraph`. -/
theorem cmjGenealogicalGraph_def (V : Set (List ℕ)) :
    cmjGenealogicalGraph V =
      { Adj := fun u w ↦ (∃ j : ℕ, w.val = j :: u.val) ∨ (∃ j : ℕ, u.val = j :: w.val)
        symm := (cmjGenealogicalGraph V).symm
        loopless := (cmjGenealogicalGraph V).loopless } := rfl

@[simp, grind =] theorem cmjGenealogicalGraph_adj {V : Set (List ℕ)} (u w : V) :
    (cmjGenealogicalGraph V).Adj u w ↔
      (∃ j : ℕ, w.val = j :: u.val) ∨ (∃ j : ℕ, u.val = j :: w.val) := Iff.rfl

private lemma isAcyclic_cmjGenealogicalGraph (V : Set (List ℕ)) :
    (cmjGenealogicalGraph V).IsAcyclic :=
  SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun v : V ↦ v.val.length) fun v u w hvu hvw h₁ h₂ ↦ by
    have hpar : ∀ {z : V}, (cmjGenealogicalGraph V).Adj v z → z.val.length ≤ v.val.length →
        z.val = v.val.tail := by
      rintro z (⟨_, h⟩ | ⟨_, h⟩) hz
      · have hlen := congrArg List.length h; simp at hlen; omega
      · rw [h]; rfl
    exact Subtype.ext ((hpar hvu h₁).trans (hpar hvw h₂).symm)

/-- When `V` contains `[]` and is suffix-closed, `cmjGenealogicalGraph V` is a tree. -/
theorem isTree_cmjGenealogicalGraph {V : Set (List ℕ)} (hroot : [] ∈ V)
    (hsuf : ∀ ⦃u w : List ℕ⦄, w ∈ V → u <:+ w → u ∈ V) : (cmjGenealogicalGraph V).IsTree := by
  refine ⟨(SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨[], hroot⟩⟩⟩, isAcyclic_cmjGenealogicalGraph V⟩
  have hreach : ∀ (u : List ℕ) (hu : u ∈ V),
      (cmjGenealogicalGraph V).Reachable ⟨[], hroot⟩ ⟨u, hu⟩ := by
    intro u; induction u with
    | nil => intro _; exact .rfl
    | cons j u ih =>
      intro hju
      exact (ih (hsuf hju ⟨[j], rfl⟩)).trans (SimpleGraph.Adj.reachable (Or.inl ⟨j, rfl⟩))
  exact fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ (hreach u hu).symm.trans (hreach w hw)

private lemma finite_neighborSet_cmjGenealogicalGraph_iff {V : Set (List ℕ)} (u : V) :
    ((cmjGenealogicalGraph V).neighborSet u).Finite ↔ {j : ℕ | j :: u.val ∈ V}.Finite := by
  let f : {j : ℕ | j :: u.val ∈ V} → V := fun j ↦ ⟨j.val :: u.val, j.property⟩
  have hfinj : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (List.cons.inj (congrArg Subtype.val h)).1
  have hpar : {w : V | ∃ j : ℕ, u.val = j :: w.val}.Subsingleton :=
    fun _ ⟨_, h₁⟩ _ ⟨_, h₂⟩ ↦ Subtype.ext (List.cons.inj (h₁.symm.trans h₂)).2
  have hnei : (cmjGenealogicalGraph V).neighborSet u =
      Set.range f ∪ {w : V | ∃ j, u.val = j :: w.val} := by
    ext ⟨w, hw⟩
    simp only [SimpleGraph.mem_neighborSet, cmjGenealogicalGraph_adj, mem_union, mem_range,
      Subtype.exists, mem_ofPred_eq, f]
    exact or_congr ⟨fun ⟨j, h⟩ ↦ ⟨j, h ▸ hw, Subtype.ext h.symm⟩,
      fun ⟨j, _, h⟩ ↦ ⟨j, (congrArg Subtype.val h).symm⟩⟩ Iff.rfl
  rw [hnei, Set.finite_union, and_iff_left hpar.finite, Set.finite_range_iff hfinj]
  exact ⟨fun h ↦ h, fun h ↦ h.to_subtype⟩

/-- `cmjGenealogicalGraph V` is locally finite iff every `u ∈ V` has finitely many children. -/
theorem nonempty_locallyFinite_cmjGenealogicalGraph_iff (V : Set (List ℕ)) :
    Nonempty (cmjGenealogicalGraph V).LocallyFinite ↔ ∀ u ∈ V, {j : ℕ | j :: u ∈ V}.Finite := by
  rw [PaperLib.SimpleGraph.nonempty_locallyFinite_iff_forall_finite_neighborSet]
  exact ⟨fun h u hu ↦ (finite_neighborSet_cmjGenealogicalGraph_iff ⟨u, hu⟩).mp (h ⟨u, hu⟩),
    fun h ⟨u, hu⟩ ↦ (finite_neighborSet_cmjGenealogicalGraph_iff ⟨u, hu⟩).mpr (h u hu)⟩

/-- Every ray `r` in `cmjGenealogicalGraph V` rooted at `[]` steps strictly by generation. -/
theorem cmjGenealogicalGraph_isRay_exists_cons {V : Set (List ℕ)} {r : ℕ → V}
    (hr : (cmjGenealogicalGraph V).IsRay r) (hr0 : (r 0).val = []) (k : ℕ) :
    ∃ j : ℕ, (r (k + 1)).val = j :: (r k).val := by
  induction k with
  | zero =>
    rcases (cmjGenealogicalGraph_adj (r 0) (r 1)).mp (hr.2 0) with ⟨j, hj⟩ | ⟨_, hj⟩
    · exact ⟨j, hj⟩
    · rw [hr0] at hj; cases hj
  | succ k ih =>
    obtain ⟨j₀, hj₀⟩ := ih
    rcases (cmjGenealogicalGraph_adj (r (k + 1)) (r (k + 2))).mp (hr.2 (k + 1)) with
      ⟨j, hj⟩ | ⟨_, hj⟩
    · exact ⟨j, hj⟩
    · rw [hj₀] at hj; have := hr.1 (Subtype.ext (List.cons.inj hj).2); omega

/-- Every ray `r` in `cmjGenealogicalGraph V` with `(r 0).1 = []` satisfies `(r k).1.length = k`. -/
theorem cmjGenealogicalGraph_isRay_length {V : Set (List ℕ)} {r : ℕ → V}
    (hr : (cmjGenealogicalGraph V).IsRay r) (hr0 : (r 0).val = []) (k : ℕ) :
    (r k).val.length = k := by
  induction k with
  | zero => simp [hr0]
  | succ k ih => obtain ⟨j, hj⟩ := cmjGenealogicalGraph_isRay_exists_cons hr hr0 k; simp [hj, ih]

/-- Along a ray `r` with `(r 0).1 = []`, `(r (k + m)).1` prepends a length-`m` word to `(r k).1`. -/
theorem cmjGenealogicalGraph_isRay_exists_append {V : Set (List ℕ)} {r : ℕ → V}
    (hr : (cmjGenealogicalGraph V).IsRay r) (hr0 : (r 0).val = []) (k m : ℕ) :
    ∃ u : List ℕ, u.length = m ∧ (r (k + m)).val = u ++ (r k).val := by
  induction m with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ m ih =>
    obtain ⟨u, hlen, hu⟩ := ih; obtain ⟨j, hj⟩ := cmjGenealogicalGraph_isRay_exists_cons hr hr0 _
    exact ⟨j :: u, by simp [hlen], by rw [Nat.add_succ, hj, hu, List.cons_append]⟩

/-- Along a ray `r` in `cmjGenealogicalGraph V` with `(r 0).1 = []`, `(r k).1 <:+ (r (k + m)).1`. -/
theorem cmjGenealogicalGraph_isRay_isSuffix_add {V : Set (List ℕ)} {r : ℕ → V}
    (hr : (cmjGenealogicalGraph V).IsRay r) (hr0 : (r 0).val = []) (k m : ℕ) :
    (r k).val <:+ (r (k + m)).val := by
  obtain ⟨u, -, hu⟩ := cmjGenealogicalGraph_isRay_exists_append hr hr0 k m; exact ⟨u, hu.symm⟩

/-- Kőnig's lemma for Ulam–Harris trees: infinite locally finite suffix-closed `V` has a ray. -/
theorem exists_isRay_cmjGenealogicalGraph {V : Set (List ℕ)} (hroot : [] ∈ V)
    (hsuf : ∀ ⦃u w : List ℕ⦄, w ∈ V → u <:+ w → u ∈ V) (hinf : V.Infinite)
    (hlf : ∀ u ∈ V, {j : ℕ | j :: u ∈ V}.Finite) :
    ∃ r : ℕ → V, (cmjGenealogicalGraph V).IsRay r ∧ r 0 = ⟨[], hroot⟩ := by
  have : Infinite V := hinf.to_subtype
  exact PaperLib.SimpleGraph.IsTree.exists_isRay_root (isTree_cmjGenealogicalGraph hroot hsuf)
    ((nonempty_locallyFinite_cmjGenealogicalGraph_iff V).mpr hlf) ⟨[], hroot⟩

/-! ### Preferential Attachment Markov Trajectory Measure and Benchmarks -/

private def paIicOutDegree {n : ℕ} (p : Π i : Finset.Iic n, Fin (i + 1)) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = m).card

private lemma paIicOutDegree_eq_recursivePrefixOutDegree {n : ℕ}
    (m : ∀ k : Fin (n + 2), Fin (k.val + 1)) (j : ℕ) :
    paIicOutDegree (fun i : Finset.Iic n ↦ m ⟨i.val, Nat.lt_succ_of_le (Nat.le_succ_of_le
      (Finset.mem_Iic.mp i.property))⟩) j = recursivePrefixOutDegree m (n + 1) j := by
  simp only [paIicOutDegree, recursivePrefixOutDegree_def]
  refine Finset.card_bij
    (fun i _ ↦ ⟨i.val, Nat.lt_succ_of_le (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩)
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj h)) fun k hk ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property), hi⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hk.1)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩

/-- Step-`n` Markov transition kernel `preferentialAttachmentKernel f n` from prefixes
`p : Π i : Finset.Iic n, Fin (i + 1)` to `Fin (n + 2)`. -/
def preferentialAttachmentKernel (f : ℕ → ℝ) (n : ℕ) :
    Kernel (Π i : Finset.Iic n, Fin (i + 1)) (Fin (n + 2)) where
  toFun p :=
    if ∀ j : Fin (n + 2), 0 < f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.val).card
    then ∑ m : Fin (n + 2), ENNReal.ofReal
      (f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = m.val).card /
        ∑ j : Fin (n + 2), f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.val).card) •
        Measure.dirac m
    else Measure.dirac 0
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `preferentialAttachmentKernel`. -/
theorem preferentialAttachmentKernel_def (f : ℕ → ℝ) (n : ℕ) (p : Π i : Finset.Iic n, Fin (i + 1)) :
    preferentialAttachmentKernel f n p =
      if ∀ j : Fin (n + 2), 0 < f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.val).card
      then ∑ m : Fin (n + 2), ENNReal.ofReal
        (f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = m.val).card /
          ∑ j : Fin (n + 2), f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = j.val).card) •
          Measure.dirac m
      else Measure.dirac 0 := by rfl

/-- `preferentialAttachmentKernel f n` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelPreferentialAttachmentKernel (f : ℕ → ℝ) (n : ℕ) :
    IsMarkovKernel (preferentialAttachmentKernel f n) where
  isProbabilityMeasure p := by
    constructor; rw [preferentialAttachmentKernel_def]; split_ifs with hpos
    · let S := ∑ j : Fin (n + 2), f (paIicOutDegree p j.val)
      have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hpos j) Finset.univ_nonempty
      have hnn : ∀ m : Fin (n + 2), 0 ≤ f (paIicOutDegree p m.val) / S :=
        fun m ↦ div_nonneg (hpos m).le hS.le
      have hm : (∑ m : Fin (n + 2), ENNReal.ofReal (f (paIicOutDegree p m.val) / S) •
          Measure.dirac m) Set.univ =
          ∑ m : Fin (n + 2), ENNReal.ofReal (f (paIicOutDegree p m.val) / S) := by simp
      change (∑ m : Fin (n + 2), ENNReal.ofReal (f (paIicOutDegree p m.val) / S) •
        Measure.dirac m) Set.univ = 1
      rw [hm, ← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hnn m), ← Finset.sum_div,
        div_self hS.ne', ENNReal.ofReal_one]
    · simp

/-- Exact singleton transition probability of `preferentialAttachmentKernel f n` when `f > 0`. -/
theorem preferentialAttachmentKernel_apply_singleton {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (n : ℕ)
    (p : Π i : Finset.Iic n, Fin (i + 1)) (m : Fin (n + 2)) :
    preferentialAttachmentKernel f n p {m} =
      ENNReal.ofReal (f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) = m.val).card /
        ∑ j : Fin (n + 2), f (Finset.univ.filter fun k : Finset.Iic n ↦ (p k : ℕ) =
            j.val).card) := by
  rw [preferentialAttachmentKernel_def, ite_eq_left (fun _ ↦ hf _)]
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton m), Set.indicator_apply]

/-- Preferential attachment trajectory law $\mathbb{P}_f$ on `RecursiveParentSeq`. -/
def preferentialAttachmentLaw (f : ℕ → ℝ) : Measure RecursiveParentSeq :=
  Kernel.trajMeasure (Measure.dirac (0 : Fin 1)) (preferentialAttachmentKernel f)

/-- Definitional unfolding of `preferentialAttachmentLaw`. -/
theorem preferentialAttachmentLaw_def (f : ℕ → ℝ) :
    preferentialAttachmentLaw f =
      Kernel.trajMeasure (Measure.dirac (0 : Fin 1)) (preferentialAttachmentKernel f) := by rfl

/-- `preferentialAttachmentLaw f` is unconditionally a probability measure. -/
instance instIsProbabilityMeasurePreferentialAttachmentLaw (f : ℕ → ℝ) :
    IsProbabilityMeasure (preferentialAttachmentLaw f) := by
  rw [preferentialAttachmentLaw_def]; infer_instance

/-- Every finite-prefix cylinder `{π : RecursiveParentSeq | ∀ n : Fin N, π n.1 = m n}` is
measurable. -/
theorem measurableSet_recursiveCylinder {N : ℕ} (m : ∀ n : Fin N, Fin (n.val + 1)) :
    MeasurableSet {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} := by
  have heq : {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
      ⋂ n : Fin N, (fun π : RecursiveParentSeq ↦ π n.val) ⁻¹' {m n} := by ext π; simp
  exact heq ▸ MeasurableSet.iInter fun n ↦ (measurable_pi_apply n.val) (MeasurableSet.singleton _)

/-- Measurability into `RecursiveParentSeq` from measurability of all finite-prefix cylinder
preimages. -/
theorem measurable_recursiveParentSeq_of_cylinder {α : Type*} [MeasurableSpace α]
    {g : α → RecursiveParentSeq}
    (h : ∀ (N : ℕ) (m : ∀ n : Fin N, Fin (n.val + 1)),
      MeasurableSet (g ⁻¹' {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n})) :
    Measurable g := by
  refine measurable_pi_iff.mpr fun n s _ ↦ ?_; classical
  rw [show (fun a ↦ g a n) ⁻¹' s =
      ⋃ y : Fin (n + 1), if y ∈ s then (fun a ↦ g a n) ⁻¹' {y} else ∅ by ext; simp]
  refine MeasurableSet.iUnion fun y ↦ ?_; split_ifs
  · have heq : (fun a ↦ g a n) ⁻¹' {y} =
        ⋃ (m : {m : ∀ i : Fin (n + 1), Fin (i.val + 1) // m (Fin.last n) = y}),
          g ⁻¹' {π : RecursiveParentSeq | ∀ i : Fin (n + 1), π i.val = m.val i} := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        Subtype.exists]
      exact ⟨fun ha ↦ ⟨fun i ↦ g a i.val, ha, fun _ ↦ rfl⟩,
        fun ⟨_, hm, hall⟩ ↦ by simpa [hm] using hall (Fin.last n)⟩
    exact heq ▸ MeasurableSet.iUnion fun m ↦ h (n + 1) m.val
  · exact MeasurableSet.empty

private lemma frestrictLe_preimage_singleton_eq_cylinder (M : ℕ)
    (m : ∀ n : Fin (M + 1), Fin (n.val + 1)) :
    frestrictLe M ⁻¹' ({fun i : Finset.Iic M ↦ m ⟨i.val, Nat.lt_succ_of_le
        (Finset.mem_Iic.mp i.property)⟩} :
        Set (Π i : Finset.Iic M, Fin (i + 1))) =
      {π : RecursiveParentSeq | ∀ n : Fin (M + 1), π n.val = m n} := by
  ext π; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, frestrictLe_apply,
    Set.mem_ofPred_eq]
  exact ⟨fun h n ↦ h ⟨n.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp n.isLt)⟩,
    fun h i ↦ h ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩⟩

/-- **Exact finite-prefix cylinder product formula** for `preferentialAttachmentLaw f` (`f > 0`). -/
theorem preferentialAttachmentLaw_cylinder {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (N : ℕ)
    (m : ∀ n : Fin N, Fin (n.val + 1)) :
    preferentialAttachmentLaw f {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
      ENNReal.ofReal (∏ n : Fin N, (f (recursivePrefixOutDegree m n.val (m n).val) /
        ∑ j ∈ Finset.range (n.val + 1), f (recursivePrefixOutDegree m n.val j))) := by
  induction N with
  | zero =>
    rw [show {π : RecursiveParentSeq | ∀ n : Fin 0, π n.val = m n} = Set.univ by ext; simp]; simp
  | succ M ih =>
    cases M with
    | zero =>
      let p₀ : Π i : Finset.Iic 0, Fin (i.val + 1) :=
        fun i ↦ m ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
      have : Subsingleton (Π i : Finset.Iic 0, Fin (i.val + 1)) := ⟨fun x y ↦ funext fun i ↦ Fin.ext
        (by have := (x i).isLt; have := (y i).isLt; have := Finset.mem_Iic.mp i.property; omega)⟩
      rw [← frestrictLe_preimage_singleton_eq_cylinder 0 m,
        ← Measure.map_apply (measurable_frestrictLe (X := fun n : ℕ ↦ Fin (n + 1)) 0)
          (MeasurableSet.singleton p₀),
        show ({p₀} : Set _) = Set.univ from Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x p₀,
        measure_univ, Fin.prod_univ_one]
      simp [div_self (hf 0).ne']
    | succ M =>
      let m' : ∀ n : Fin (M + 1), Fin (n.val + 1) := fun n ↦ m n.castSucc
      let pM : Π i : Finset.Iic M, Fin (i.val + 1) :=
        fun i ↦ m' ⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
      let lastVal : Fin (M + 2) := m (Fin.last (M + 1))
      have hproj : Measurable (fun π : RecursiveParentSeq ↦
          (frestrictLe (π := fun n : ℕ ↦ Fin (n + 1)) M π, π (M + 1))) := by fun_prop
      have hset : {π : RecursiveParentSeq | ∀ n : Fin (M + 2), π n.val = m n} =
          (fun π ↦ (frestrictLe (π := fun n : ℕ ↦ Fin (n + 1)) M π, π (M + 1))) ⁻¹'
            ({pM} ×ˢ {lastVal}) := by
        ext π; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          funext_iff, frestrictLe_apply, pM, m', lastVal]
        refine ⟨fun h ↦ ⟨fun i ↦
            h (⟨i.val, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩ : Fin (M + 1)).castSucc,
            h (Fin.last (M + 1))⟩, fun ⟨h1, h2⟩ n ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last n with ⟨k, rfl⟩ | rfl
        · exact h1 ⟨k.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp k.isLt)⟩
        · exact h2
      have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun n : ℕ ↦ Fin (n + 1)) (μ₀ := Measure.dirac (0 : Fin 1))
        (κ := preferentialAttachmentKernel f) (a := M)
      rw [← preferentialAttachmentLaw_def f] at hcomp
      rw [hset, ← Measure.map_apply hproj ((MeasurableSet.singleton pM).prod
        (MeasurableSet.singleton lastVal)), ← hcomp,
        Measure.compProd_apply_prod (MeasurableSet.singleton pM) (MeasurableSet.singleton lastVal),
        lintegral_singleton,
        Measure.map_apply (measurable_frestrictLe (X := fun n : ℕ ↦ Fin (n + 1)) M)
          (MeasurableSet.singleton pM),
        frestrictLe_preimage_singleton_eq_cylinder M m', ih m',
        preferentialAttachmentKernel_apply_singleton hf M pM lastVal]
      have hd : ∀ j : ℕ, paIicOutDegree pM j = recursivePrefixOutDegree m (M + 1) j :=
        paIicOutDegree_eq_recursivePrefixOutDegree m
      have hsum_eq : ∑ j : Fin (M + 2), f (paIicOutDegree pM j.val) =
          ∑ j ∈ Finset.range (M + 2), f (recursivePrefixOutDegree m (M + 1) j) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (paIicOutDegree pM j)) (M + 2)]
        exact Finset.sum_congr rfl fun j _ ↦ congrArg f (hd j)
      have hprod_nn : 0 ≤ ∏ n : Fin (M + 1), (f (recursivePrefixOutDegree m' n.val (m' n).val) /
          ∑ j ∈ Finset.range (n.val + 1), f (recursivePrefixOutDegree m' n.val j)) :=
        Finset.prod_nonneg fun n _ ↦ div_nonneg (hf _).le (Finset.sum_pos (fun _ _ ↦ hf _)
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))).le
      change ENNReal.ofReal (f (paIicOutDegree pM lastVal.val) /
          ∑ j : Fin (M + 2), f (paIicOutDegree pM j.val)) * _ = _
      rw [mul_comm, ← ENNReal.ofReal_mul hprod_nn, hd lastVal.val, hsum_eq]
      congr 1; symm; rw [Fin.prod_univ_castSucc]; congr 1
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hcast := fun j ↦ recursivePrefixOutDegree_castSucc m (Nat.le_of_lt n.isLt) j
      simp only [m', Fin.val_castSucc, hcast]

/-- Real-valued cylinder product formula `(preferentialAttachmentLaw f).real` when `f > 0`. -/
theorem preferentialAttachmentLaw_real_cylinder {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (N : ℕ)
    (m : ∀ n : Fin N, Fin (n.val + 1)) :
    (preferentialAttachmentLaw f).real {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
      ∏ n : Fin N, (f (recursivePrefixOutDegree m n.val (m n).val) /
        ∑ j ∈ Finset.range (n.val + 1), f (recursivePrefixOutDegree m n.val j)) := by
  rw [Measure.real, preferentialAttachmentLaw_cylinder hf N m, ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun n _ ↦ div_nonneg (hf _).le
    (Finset.sum_pos (fun _ _ ↦ hf _) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))).le

/-- Finite measures on `RecursiveParentSeq` agreeing on all finite-prefix cylinders are equal. -/
theorem ext_recursiveParentSeq_of_cylinder {μ ν : Measure RecursiveParentSeq} [IsFiniteMeasure μ]
    (h : ∀ (N : ℕ) (m : ∀ n : Fin N, Fin (n.val + 1)),
      μ {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
        ν {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n}) : μ = ν := by
  have huniv_eq : μ Set.univ = ν Set.univ := by
    simpa [show {π : RecursiveParentSeq | ∀ n : Fin 0, π n.val = n.elim0} = Set.univ
      by ext; simp] using h 0 (fun n ↦ n.elim0)
  refine ext_of_generate_finite (measurableCylinders fun n : ℕ ↦ Fin (n + 1))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun t ht ↦ ?_) huniv_eq
  classical
  obtain ⟨a, S, -, rfl⟩ : ∃ a : ℕ, ∃ S : Set (Π i : Finset.Iic a, Fin (i.val + 1)),
      MeasurableSet S ∧ t = cylinder (Finset.Iic a) S := by simpa [measurableCylinders_nat] using ht
  have hcyl : cylinder (Finset.Iic a) S = ⋃ p ∈ S.toFinset,
      (frestrictLe (π := fun n : ℕ ↦ Fin (n + 1)) a ⁻¹'
        ({p} : Set (Π i : Finset.Iic a, Fin (i.val + 1)))) := by ext; simp [cylinder, frestrictLe]
  have hdisj : PairwiseDisjoint (S.toFinset : Set (Π i : Finset.Iic a, Fin (i.val + 1)))
      (fun p ↦ frestrictLe (π := fun n : ℕ ↦ Fin (n + 1)) a ⁻¹'
        ({p} : Set (Π i : Finset.Iic a, Fin (i.val + 1)))) :=
    fun _ _ _ _ hne ↦ Disjoint.preimage _ (Set.disjoint_singleton.mpr hne)
  have hm : ∀ p ∈ S.toFinset, MeasurableSet (frestrictLe (π := fun n : ℕ ↦ Fin (n + 1)) a ⁻¹'
      ({p} : Set (Π i : Finset.Iic a, Fin (i.val + 1)))) :=
    fun p _ ↦ (measurable_frestrictLe (X := fun n : ℕ ↦ Fin (n + 1)) a) (MeasurableSet.singleton p)
  rw [hcyl, measure_biUnion_finset hdisj hm, measure_biUnion_finset hdisj hm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let mp : ∀ n : Fin (a + 1), Fin (n.val + 1) :=
    fun n ↦ p ⟨n.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp n.isLt)⟩
  have hp : (fun i : Finset.Iic a ↦ mp ⟨i.val, Nat.lt_succ_of_le
      (Finset.mem_Iic.mp i.property)⟩) = p := rfl
  rw [← hp, frestrictLe_preimage_singleton_eq_cylinder a mp, h (a + 1) mp]

/-- Finite measure agreeing with `preferentialAttachmentLaw f` on cylinders equals it. -/
theorem eq_preferentialAttachmentLaw_of_cylinder_eq {f : ℕ → ℝ} {μ : Measure RecursiveParentSeq}
    [IsFiniteMeasure μ] (h : ∀ (N : ℕ) (m : ∀ n : Fin N, Fin (n.val + 1)),
      μ {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
        preferentialAttachmentLaw f {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n}) :
    μ = preferentialAttachmentLaw f := ext_recursiveParentSeq_of_cylinder h

/-- **Uniqueness characterization of `preferentialAttachmentLaw f`** (`f > 0`). -/
theorem eq_preferentialAttachmentLaw_of_cylinder_prod {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    {μ : Measure RecursiveParentSeq} :
    μ = preferentialAttachmentLaw f ↔ ∀ (N : ℕ) (m : ∀ n : Fin N, Fin (n.val + 1)),
      μ {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} =
        ENNReal.ofReal (∏ n : Fin N, (f (recursivePrefixOutDegree m n.val (m n).val) /
          ∑ j ∈ Finset.range (n.val + 1), f (recursivePrefixOutDegree m n.val j))) := by
  refine ⟨fun h N m ↦ h ▸ preferentialAttachmentLaw_cylinder hf N m, fun h ↦ ?_⟩
  have huniv : μ Set.univ = 1 := by
    simpa [show {π : RecursiveParentSeq | ∀ n : Fin 0, π n.val = n.elim0} = Set.univ
      by ext; simp] using h 0 (fun n ↦ n.elim0)
  have : IsFiniteMeasure μ := ⟨huniv ▸ ENNReal.one_lt_top⟩
  exact eq_preferentialAttachmentLaw_of_cylinder_eq fun N m ↦
    (h N m).trans (preferentialAttachmentLaw_cylinder hf N m).symm

/-- Star trajectory `fun _ ↦ 0` produces a non-locally-finite recursive tree. -/
theorem not_nonempty_locallyFinite_recursiveTreeGraph_const_zero :
    ¬ Nonempty (recursiveTreeGraph fun _ ↦ 0).LocallyFinite := by
  rw [nonempty_locallyFinite_recursiveTreeGraph_iff]; intro h
  exact (by simpa using Set.infinite_univ : {k : ℕ | ((0 : Fin (k + 1)) : ℕ) = 0}.Infinite)
    ((recursiveOutDegreeInf_lt_top_iff (fun _ ↦ 0) 0).mp (h 0))

/-- Linear trajectory `fun k ↦ Fin.last k` produces a locally finite one-ended recursive tree. -/
theorem isOneEnded_recursiveTreeGraph_last :
    Nonempty (recursiveTreeGraph fun k ↦ Fin.last k).LocallyFinite ∧
      (∃! r : ℕ → ℕ, (recursiveTreeGraph fun k ↦ Fin.last k).IsRay r ∧ r 0 = 0) ∧
      (recursiveTreeGraph fun k ↦ Fin.last k).IsOneEnded := by
  let π : RecursiveParentSeq := fun k ↦ Fin.last k
  have hlf : Nonempty (recursiveTreeGraph π).LocallyFinite :=
    (nonempty_locallyFinite_recursiveTreeGraph_iff π).mpr fun m ↦
      (recursiveOutDegreeInf_lt_top_iff π m).mpr ((Set.finite_singleton m).subset fun _ hk ↦ hk)
  have hadj_iff : ∀ a b : ℕ, (recursiveTreeGraph π).Adj a b ↔ a + 1 = b ∨ b + 1 = a := fun a b ↦ by
    simp only [recursiveTreeGraph_adj, π, Fin.val_last]
    exact or_congr ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨a, rfl, rfl⟩⟩
      ⟨by rintro ⟨_, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨b, rfl, rfl⟩⟩
  have hray : ∃! r : ℕ → ℕ, (recursiveTreeGraph π).IsRay r ∧ r 0 = 0 := by
    refine ⟨id, ⟨⟨Function.injective_id, fun n ↦ (hadj_iff n (n + 1)).mpr (Or.inl rfl)⟩, rfl⟩, ?_⟩
    rintro r ⟨⟨hinj, hadj⟩, hr0⟩
    have hpair : ∀ n : ℕ, r n = n ∧ r (n + 1) = n + 1 := fun n ↦ by
      induction n with
      | zero => refine ⟨hr0, ?_⟩; rcases (hadj_iff _ _).mp (hadj 0) with h | h <;> omega
      | succ n ih =>
        refine ⟨ih.2, ?_⟩; rcases (hadj_iff _ _).mp (hadj (n + 1)) with h | h
        · omega
        · have := hinj (show r (n + 1 + 1) = r n by omega); omega
    exact funext fun n ↦ (hpair n).1
  exact ⟨hlf, hray,
    PaperLib.SimpleGraph.IsTree.isOneEnded_of_existsUnique_isRay
      (isTree_recursiveTreeGraph π) hray⟩

/-- Uniform recursive tree (`f = 1`): every length-`N` cylinder has probability `(N!)⁻¹`. -/
theorem preferentialAttachmentLaw_real_cylinder_const_one (N : ℕ)
    (m : ∀ n : Fin N, Fin (n.val + 1)) :
    (preferentialAttachmentLaw fun _ ↦ 1).real
        {π : RecursiveParentSeq | ∀ n : Fin N, π n.val = m n} = (N.factorial : ℝ)⁻¹ := by
  rw [preferentialAttachmentLaw_real_cylinder (fun _ ↦ one_pos) N m]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun n ↦ m n.castSucc)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.factorial_succ]
    push_cast; field_simp

end PaperLib.ProbabilityTheory
