module

public import PaperLib.Combinatorics.Digraph.LineDigraph
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.Twin

import Mathlib.Data.Fin.Basic

/-!
# Determining Sets, Determining Number, and Directed Line Digraph Automorphisms

This module develops determining sets, the determining number, and the automorphism group of
directed line digraphs on canonical `Mathlib` `Digraph V` carriers, reusing `Digraph.Iso`,
`Digraph.edist`, `Digraph.SameOutNeighbor`, `Digraph.LineVertex`, and `Digraph.lineDigraph` from
`PaperLib.Combinatorics.Digraph.{Basic,LineDigraph,Metric,Twin}`:

1. **Determining sets and determining number (`Digraph.IsDeterminingSet`,
   `Digraph.determiningNum`)**: sets `S : Set V` fixed pointwise only by `RelIso.refl D.Adj`,
   equivalence with separating pairs of automorphisms, superset closure, `Set.univ`,
   arc-reversal invariance, distance and in-ball separation criteria, finite attainment, and
   isomorphism invariance.
2. **Directed line digraph automorphisms (`Digraph.lineDigraphAutHom`,
   `Digraph.lineDigraphAutMulEquiv`)**:
   the canonical automorphism homomorphism `(D.Iso D) →* (D.lineDigraph.Iso D.lineDigraph)`
   lifting `φ` to `φ.lineDigraphIso` on `Digraph.LineVertex D`, injectivity whenever every vertex
   belongs to an arc, and the full multiplicative group isomorphism
   `(D.Iso D) ≃* (D.lineDigraph.Iso D.lineDigraph)` whenever `D` has no sources and no sinks.
3. **Witnesses**: concrete positive and negative witnesses on `Fin 3`.

## Main declarations

- `Digraph.IsDeterminingSet`, `Digraph.isDeterminingSet_iff_eq_of_eqOn`,
  `Digraph.IsDeterminingSet.mono`, `Digraph.isDeterminingSet_univ`,
  `Digraph.IsDeterminingSet.of_forall_edist_eq`,
  `Digraph.IsDeterminingSet.of_forall_inBall_inter_eq`, `Digraph.determiningNum`,
  `Digraph.exists_finset_card_eq_determiningNum`, `Digraph.determiningNum_eq_zero_iff`,
  `Digraph.Iso.determiningNum_eq`
- `Digraph.lineDigraphAutHom`, `Digraph.lineDigraphAutHom_apply`,
  `Digraph.lineDigraphAutHom_injective`, `Digraph.lineDigraphAutMulEquiv`,
  `Digraph.lineDigraphAutMulEquiv_apply`

## References

* Debra Boutin, Victoria Horan Goliber, Mikko Pelto, *Identifying Codes on Directed De Bruijn
  Graphs*, arXiv:1412.5842 (2014) (source licensed under CC0 1.0).
-/

@[expose] public section

open Function Set

namespace Digraph

section DeterminingSets

variable {V W : Type*}

/-- A subset `S : Set V` is a *determining set* of a digraph `D` if the only automorphism
`φ : D.Iso D` fixing `S` pointwise is the identity automorphism `RelIso.refl D.Adj`. -/
def IsDeterminingSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ φ : D.Iso D, (∀ s ∈ S, φ s = s) → φ = RelIso.refl D.Adj

/-- Definitional unfolding of `Digraph.IsDeterminingSet`. -/
lemma isDeterminingSet_def (D : Digraph V) (S : Set V) :
    D.IsDeterminingSet S = (∀ φ : D.Iso D, (∀ s ∈ S, φ s = s) → φ = RelIso.refl D.Adj) := rfl

/-- Characterization of `Digraph.IsDeterminingSet`: any two automorphisms agreeing pointwise on `S`
coincide everywhere. -/
@[grind =]
theorem isDeterminingSet_iff_eq_of_eqOn (D : Digraph V) (S : Set V) :
    D.IsDeterminingSet S ↔ ∀ φ ψ : D.Iso D, (∀ s ∈ S, φ s = ψ s) → φ = ψ := by
  refine ⟨fun h φ ψ hEq ↦ ?_, fun h φ hfix ↦ h φ (RelIso.refl D.Adj) hfix⟩
  have hfix : ∀ s ∈ S, (φ.trans ψ.symm) s = s := fun s hs ↦ by
    simp only [RelIso.trans_apply]
    rw [hEq s hs]
    exact ψ.symm_apply_apply s
  have hid := h (φ.trans ψ.symm) hfix
  ext v
  have hv := DFunLike.congr_fun hid v
  simp only [RelIso.trans_apply, RelIso.refl_apply] at hv
  exact ψ.symm.injective (hv.trans (ψ.symm_apply_apply v).symm)

/-- Supersets of a determining set are determining sets. -/
theorem IsDeterminingSet.mono {D : Digraph V} {S T : Set V} (hS : D.IsDeterminingSet S)
    (hST : S ⊆ T) : D.IsDeterminingSet T := fun φ hfix ↦
  hS φ fun s hs ↦ hfix s (hST hs)

/-- `Set.univ` is always a determining set. -/
@[simp]
theorem isDeterminingSet_univ (D : Digraph V) : D.IsDeterminingSet Set.univ := fun _ hfix ↦
  RelIso.ext fun v ↦ hfix v (Set.mem_univ v)

/-- Arc reversal preserves and reflects determining sets. -/
@[simp]
theorem isDeterminingSet_reverse_iff (D : Digraph V) (S : Set V) :
    D.reverse.IsDeterminingSet S ↔ D.IsDeterminingSet S := by
  let revAut : (D.Iso D) ≃ (D.reverse.Iso D.reverse) :=
    { toFun := fun φ ↦ ⟨φ.toEquiv, fun {_ _} ↦ φ.map_rel_iff⟩
      invFun := fun ψ ↦ ⟨ψ.toEquiv, fun {_ _} ↦ ψ.map_rel_iff⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨fun h φ hfix ↦ ?_, fun h ψ hfix ↦ ?_⟩
  · have hid := h (revAut φ) hfix
    exact RelIso.ext fun v ↦ DFunLike.congr_fun hid v
  · have hid := h (revAut.symm ψ) hfix
    exact RelIso.ext fun v ↦ DFunLike.congr_fun hid v

/-- Any set `S` that separates every pair of vertices by extended directed distances from `S` is a
determining set. -/
theorem IsDeterminingSet.of_forall_edist_eq {D : Digraph V} {S : Set V}
    (h : ∀ ⦃u v : V⦄, (∀ s ∈ S, D.edist s u = D.edist s v) → u = v) :
    D.IsDeterminingSet S := fun φ hfix ↦ RelIso.ext fun v ↦ h fun s hs ↦ by
  have heq := φ.edist_eq s v
  rw [hfix s hs] at heq
  exact heq

/-- Any set `S` that separates every pair of vertices by `{u | D.edist u v ≤ t} ∩ S` is a
determining set. -/
theorem IsDeterminingSet.of_forall_inBall_inter_eq {D : Digraph V} {t : ℕ} {S : Set V}
    (h : ∀ ⦃u v : V⦄, {w : V | D.edist w u ≤ t} ∩ S = {w : V | D.edist w v ≤ t} ∩ S → u = v) :
    D.IsDeterminingSet S := fun φ hfix ↦ RelIso.ext fun v ↦ h (by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, RelIso.refl_apply]
  refine ⟨fun ⟨hd, hs⟩ ↦ ⟨?_, hs⟩, fun ⟨hd, hs⟩ ↦ ⟨?_, hs⟩⟩
  · have heq := φ.edist_eq s v
    rw [hfix s hs] at heq
    rwa [heq] at hd
  · have heq := φ.edist_eq s v
    rw [hfix s hs] at heq
    rwa [← heq] at hd)

/-- Digraph isomorphisms preserve and reflect determining sets. -/
theorem Iso.isDeterminingSet_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (S : Set V) : E.IsDeterminingSet (φ '' S) ↔ D.IsDeterminingSet S := by
  let conjAut : (D.Iso D) ≃ (E.Iso E) :=
    { toFun := fun α ↦ (φ.symm.trans α).trans φ
      invFun := fun β ↦ (φ.trans β).trans φ.symm
      left_inv := fun α ↦ RelIso.ext fun v ↦ by simp
      right_inv := fun β ↦ RelIso.ext fun w ↦ by simp }
  refine ⟨fun h α hfix ↦ ?_, fun h β hfix ↦ ?_⟩
  · have hfix' : ∀ w ∈ φ '' S, conjAut α w = w := by
      rintro w ⟨s, hs, rfl⟩
      simp [conjAut, hfix s hs]
    have hid := h (conjAut α) hfix'
    ext v
    have hv : φ (α v) = φ v := by
      simpa [conjAut] using DFunLike.congr_fun hid (φ v)
    exact φ.injective hv
  · have hfix' : ∀ s ∈ S, conjAut.symm β s = s := fun s hs ↦ by
      simp [conjAut, hfix (φ s) ⟨s, hs, rfl⟩]
    have hid := h (conjAut.symm β) hfix'
    ext w
    have hv : φ.symm (β w) = φ.symm w := by
      simpa [conjAut] using DFunLike.congr_fun hid (φ.symm w)
    exact φ.symm.injective hv

/-- The *determining number* `Det(D)` of a digraph `D`: the minimum cardinality of a finite
determining finset of `D` (taking `0` if none exists). -/
noncomputable def determiningNum (D : Digraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, D.IsDeterminingSet (S : Set V) ∧ S.card = k}

/-- Definitional unfolding of `Digraph.determiningNum`. -/
lemma determiningNum_def (D : Digraph V) :
    D.determiningNum =
      sInf {k | ∃ S : Finset V, D.IsDeterminingSet (S : Set V) ∧ S.card = k} := rfl

/-- Every finite digraph admits a determining finset realizing `D.determiningNum`. -/
theorem exists_finset_card_eq_determiningNum [Finite V] (D : Digraph V) :
    ∃ S : Finset V, D.IsDeterminingSet (S : Set V) ∧ S.card = D.determiningNum := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, D.IsDeterminingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

/-- The determining number of `D` is at most the cardinality of any determining finset. -/
theorem determiningNum_le_of_isDeterminingSet {D : Digraph V} {S : Finset V}
    (hS : D.IsDeterminingSet (S : Set V)) : D.determiningNum ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- Lower bound on `D.determiningNum` from a uniform lower bound on all determining finsets. -/
theorem le_determiningNum_of_forall_le [Finite V] {D : Digraph V} {m : ℕ}
    (h : ∀ S : Finset V, D.IsDeterminingSet (S : Set V) → m ≤ S.card) :
    m ≤ D.determiningNum := by
  obtain ⟨S, hS, hcard⟩ := D.exists_finset_card_eq_determiningNum
  exact hcard ▸ h S hS

/-- A finite digraph has determining number `0` if and only if its automorphism group is a
subsingleton (trivial). -/
theorem determiningNum_eq_zero_iff [Finite V] (D : Digraph V) :
    D.determiningNum = 0 ↔ Subsingleton (D.Iso D) := by
  constructor
  · intro h0
    obtain ⟨S, hS, hcard⟩ := D.exists_finset_card_eq_determiningNum
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (hcard.trans h0)
    rw [hS0, Finset.coe_empty] at hS
    exact ⟨fun φ ψ ↦ (hS φ fun _ h ↦ h.elim).trans (hS ψ fun _ h ↦ h.elim).symm⟩
  · intro hsub
    refine Nat.eq_zero_of_le_zero ?_
    exact D.determiningNum_le_of_isDeterminingSet (S := ∅) fun φ _ ↦ Subsingleton.elim _ _

/-- Digraph isomorphisms preserve `Digraph.determiningNum`. -/
theorem Iso.determiningNum_eq {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.determiningNum = E.determiningNum := by
  rw [determiningNum_def, determiningNum_def]
  congr 1
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map φ.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map φ.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (φ.isDeterminingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using
      (Iso.isDeterminingSet_image_iff (D := E) (E := D) φ.symm (T : Set W)).mpr hT

end DeterminingSets

section LineDigraph

variable {V : Type*}

/-- Canonical group homomorphism lifting every automorphism `φ ∈ Aut(D)` to an automorphism of
the directed line digraph `D.lineDigraph` via `(u, v) ↦ (φ u, φ v)`. -/
def lineDigraphAutHom (D : Digraph V) :
    (D.Iso D) →* (D.lineDigraph.Iso D.lineDigraph) where
  toFun φ := φ.lineDigraphIso
  map_one' := RelIso.ext fun _ ↦ LineVertex.ext rfl rfl
  map_mul' _ _ := RelIso.ext fun _ ↦ LineVertex.ext rfl rfl

/-- Evaluation of `Digraph.lineDigraphAutHom`. -/
@[simp, grind =]
theorem lineDigraphAutHom_apply (D : Digraph V) (φ : D.Iso D) (e : LineVertex D) :
    D.lineDigraphAutHom φ e = ⟨(φ e.tail, φ e.head), φ.map_rel_iff.mpr e.adj⟩ := rfl

/-- `Digraph.lineDigraphAutHom` is injective whenever every vertex of `D` is incident to at
least one directed arc. -/
theorem lineDigraphAutHom_injective {D : Digraph V}
    (hinc : ∀ v : V, (∃ u : V, D.Adj u v) ∨ (∃ w : V, D.Adj v w)) :
    Function.Injective D.lineDigraphAutHom := by
  intro φ ψ hEq
  ext v
  rcases hinc v with ⟨u, huv⟩ | ⟨w, hvw⟩
  · exact congrArg LineVertex.head (DFunLike.congr_fun hEq ⟨(u, v), huv⟩)
  · exact congrArg LineVertex.tail (DFunLike.congr_fun hEq ⟨(v, w), hvw⟩)

private lemma lineDigraph_sameOutNeighbor_iff {D : Digraph V}
    (hsink : ∀ v : V, ∃ w : V, D.Adj v w) (e₁ e₂ : LineVertex D) :
    D.lineDigraph.SameOutNeighbor e₁ e₂ ↔ e₁.head = e₂.head := by
  rw [sameOutNeighbor_iff]
  refine ⟨fun h ↦ ?_, fun h e ↦ by simp [lineDigraph_adj, h]⟩
  obtain ⟨w, hw⟩ := hsink e₁.head
  have h1 : D.lineDigraph.Adj e₁ ⟨(e₁.head, w), hw⟩ := rfl
  exact ((h ⟨(e₁.head, w), hw⟩).mp h1).symm

private noncomputable def lineDigraphDescendFun {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v)
    (α : D.lineDigraph.Iso D.lineDigraph) (v : V) : V :=
  (α ⟨((hsrc v).choose, v), (hsrc v).choose_spec⟩).head

private lemma lineDigraphDescendFun_eq_snd {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v) (hsink : ∀ v : V, ∃ w : V, D.Adj v w)
    (α : D.lineDigraph.Iso D.lineDigraph) {u v : V} (huv : D.Adj u v) :
    (α ⟨(u, v), huv⟩).head = lineDigraphDescendFun hsrc α v := by
  have hsame : D.lineDigraph.SameOutNeighbor ⟨(u, v), huv⟩
      ⟨((hsrc v).choose, v), (hsrc v).choose_spec⟩ :=
    (lineDigraph_sameOutNeighbor_iff hsink _ _).mpr rfl
  have hmap := (α.sameOutNeighbor_iff _ _).mpr hsame
  exact (lineDigraph_sameOutNeighbor_iff hsink _ _).mp hmap

private lemma lineDigraphDescendFun_eq_fst {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v)
    (α : D.lineDigraph.Iso D.lineDigraph) {v w : V} (hvw : D.Adj v w) :
    (α ⟨(v, w), hvw⟩).tail = lineDigraphDescendFun hsrc α v := by
  have hadj : D.lineDigraph.Adj ⟨((hsrc v).choose, v), (hsrc v).choose_spec⟩ ⟨(v, w), hvw⟩ := rfl
  exact (α.map_rel_iff.mpr hadj).symm

private noncomputable def lineDigraphDescend {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v) (hsink : ∀ v : V, ∃ w : V, D.Adj v w)
    (α : D.lineDigraph.Iso D.lineDigraph) : D.Iso D where
  toFun := lineDigraphDescendFun hsrc α
  invFun := lineDigraphDescendFun hsrc α.symm
  left_inv v := by
    have huv := (hsrc v).choose_spec
    have he' : (α ⟨((hsrc v).choose, v), huv⟩).head = lineDigraphDescendFun hsrc α v :=
      lineDigraphDescendFun_eq_snd hsrc hsink α huv
    let e' := α ⟨((hsrc v).choose, v), huv⟩
    have hsymm : α.symm e' = ⟨((hsrc v).choose, v), huv⟩ := α.symm_apply_apply _
    have hf : (α.symm ⟨(e'.tail, lineDigraphDescendFun hsrc α v), he' ▸ e'.adj⟩).head = v := by
      have heq : (⟨(e'.tail, lineDigraphDescendFun hsrc α v), he' ▸ e'.adj⟩ :
          LineVertex D) = e' :=
        LineVertex.ext rfl he'.symm
      rw [heq, hsymm]
      rfl
    exact (lineDigraphDescendFun_eq_snd hsrc hsink α.symm (he' ▸ e'.adj)).symm.trans hf
  right_inv v := by
    have huv := (hsrc v).choose_spec
    let e' := α.symm ⟨((hsrc v).choose, v), huv⟩
    have h1 : e'.head = lineDigraphDescendFun hsrc α.symm v :=
      lineDigraphDescendFun_eq_snd hsrc hsink α.symm huv
    have heq : (⟨(e'.tail, lineDigraphDescendFun hsrc α.symm v), h1 ▸ e'.adj⟩ :
        LineVertex D) = e' := LineVertex.ext rfl h1.symm
    have hf : (α ⟨(e'.tail, lineDigraphDescendFun hsrc α.symm v), h1 ▸ e'.adj⟩).head = v := by
      rw [heq]
      exact (congrArg LineVertex.head (α.apply_symm_apply _)).trans rfl
    exact (lineDigraphDescendFun_eq_snd hsrc hsink α (h1 ▸ e'.adj)).symm.trans hf
  map_rel_iff' := by
    intro u v
    constructor
    · intro hadj
      have hfst : (α.symm ⟨(lineDigraphDescendFun hsrc α u,
          lineDigraphDescendFun hsrc α v), hadj⟩).tail =
          lineDigraphDescendFun hsrc α.symm (lineDigraphDescendFun hsrc α u) :=
        lineDigraphDescendFun_eq_fst hsrc α.symm hadj
      have hsnd : (α.symm ⟨(lineDigraphDescendFun hsrc α u,
          lineDigraphDescendFun hsrc α v), hadj⟩).head =
          lineDigraphDescendFun hsrc α.symm (lineDigraphDescendFun hsrc α v) :=
        lineDigraphDescendFun_eq_snd hsrc hsink α.symm hadj
      have hlinv : ∀ x, lineDigraphDescendFun hsrc α.symm
          (lineDigraphDescendFun hsrc α x) = x := fun x ↦ by
        have hx := (hsrc x).choose_spec
        have h1 := lineDigraphDescendFun_eq_snd hsrc hsink α hx
        let e' := α ⟨((hsrc x).choose, x), hx⟩
        have he' : e'.head = lineDigraphDescendFun hsrc α x := h1
        have heq : (⟨(e'.tail, lineDigraphDescendFun hsrc α x), he' ▸ e'.adj⟩ :
            LineVertex D) = e' := LineVertex.ext rfl he'.symm
        have h2 := lineDigraphDescendFun_eq_snd hsrc hsink α.symm (he' ▸ e'.adj)
        rw [heq] at h2
        have h3 : (α.symm e').head = x :=
          (congrArg LineVertex.head (α.symm_apply_apply _)).trans rfl
        exact h2.symm.trans h3
      have htail : (α.symm ⟨(lineDigraphDescendFun hsrc α u,
          lineDigraphDescendFun hsrc α v), hadj⟩).tail = u := hfst.trans (hlinv u)
      have hhead : (α.symm ⟨(lineDigraphDescendFun hsrc α u,
          lineDigraphDescendFun hsrc α v), hadj⟩).head = v := hsnd.trans (hlinv v)
      have hadj_uv := (α.symm ⟨(lineDigraphDescendFun hsrc α u,
        lineDigraphDescendFun hsrc α v), hadj⟩).adj
      simpa [htail, hhead] using hadj_uv
    · intro huv
      have h1 := lineDigraphDescendFun_eq_fst hsrc α huv
      have h2 := lineDigraphDescendFun_eq_snd hsrc hsink α huv
      change D.Adj (lineDigraphDescendFun hsrc α u) (lineDigraphDescendFun hsrc α v)
      rw [← h1, ← h2]
      exact (α ⟨(u, v), huv⟩).adj

end LineDigraph

end Digraph

end -- close @[expose] public section temporarily; reopen plain public section

public section

namespace Digraph

section LineDigraphEquiv

variable {V : Type*}

/-- Canonical multiplicative group isomorphism `(D.Iso D) ≃* (D.lineDigraph.Iso D.lineDigraph)`
for any digraph `D` having no sources (`∀ v, ∃ u, D.Adj u v`) and no sinks
(`∀ v, ∃ w, D.Adj v w`). -/
noncomputable def lineDigraphAutMulEquiv {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v) (hsink : ∀ v : V, ∃ w : V, D.Adj v w) :
    (D.Iso D) ≃* (D.lineDigraph.Iso D.lineDigraph) where
  toFun := D.lineDigraphAutHom
  invFun := lineDigraphDescend hsrc hsink
  left_inv φ := by
    apply RelIso.ext
    intro v
    change lineDigraphDescendFun hsrc (D.lineDigraphAutHom φ) v = φ v
    dsimp only [lineDigraphDescendFun]
    rfl
  right_inv α := by
    apply RelIso.ext
    intro e
    apply LineVertex.ext
    · exact (lineDigraphDescendFun_eq_fst hsrc α e.adj).symm
    · exact (lineDigraphDescendFun_eq_snd hsrc hsink α e.adj).symm
  map_mul' := D.lineDigraphAutHom.map_mul

/-- Forward evaluation of `Digraph.lineDigraphAutMulEquiv`. -/
@[simp, grind =]
theorem lineDigraphAutMulEquiv_apply {D : Digraph V}
    (hsrc : ∀ v : V, ∃ u : V, D.Adj u v) (hsink : ∀ v : V, ∃ w : V, D.Adj v w)
    (φ : D.Iso D) :
    lineDigraphAutMulEquiv hsrc hsink φ = D.lineDigraphAutHom φ := by
  rfl

end LineDigraphEquiv

section Witnesses

/-- Positive and negative determining witnesses on `Fin 3`: in the directed `3`-cycle
`0 → 1 → 2 → 0`, `{0}` is a determining set of cardinality `1`, whereas `∅` is not determining. -/
theorem exists_determining_witness_fin_three :
    ∃ D : Digraph (Fin 3),
      D.IsDeterminingSet ({0} : Set (Fin 3)) ∧ ¬ D.IsDeterminingSet (∅ : Set (Fin 3)) := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hdet : D.IsDeterminingSet ({0} : Set (Fin 3)) := by
    intro φ hfix
    have h0 : φ 0 = 0 := hfix 0 (Set.mem_singleton 0)
    have h1 : φ 1 = 1 := by
      have hadj : D.Adj (φ 0) (φ 1) := φ.map_rel_iff.mpr rfl
      rw [h0] at hadj
      exact hadj
    have h2 : φ 2 = 2 := by
      have hadj : D.Adj (φ 1) (φ 2) := φ.map_rel_iff.mpr rfl
      rw [h1] at hadj
      exact hadj
    ext v
    fin_cases v
    · exact congrArg Fin.val h0
    · exact congrArg Fin.val h1
    · exact congrArg Fin.val h2
  let rot : D.Iso D :=
    { toFun := fun v ↦ v + 1
      invFun := fun v ↦ v - 1
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ by simp
      map_rel_iff' := by intro u v; simp [D] }
  have hnot : ¬ D.IsDeterminingSet (∅ : Set (Fin 3)) := by
    intro h
    have hid := h rot fun _ hm ↦ hm.elim
    have h0 := DFunLike.congr_fun hid 0
    exact absurd h0 (by decide)
  exact ⟨D, hdet, hnot⟩

end Witnesses

end Digraph

end
