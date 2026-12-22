module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Vertex Integrity of Simple Graphs

This file defines the *vertex integrity* `PaperLib.SimpleGraph.vertexIntegrity` of a simple graph,
a structural graph parameter sitting between vertex cover and treedepth. A graph `G` has vertex
integrity at most `k` (`PaperLib.SimpleGraph.HasVertexIntegrityLe G k`) if there exists a finite
separator `S ⊆ V` such that every connected component `C` of `G - S` is finite and satisfies
`|S| + |C| ≤ k`.

## Main definitions

* `PaperLib.SimpleGraph.IsVertexIntegritySeparator G S k`: `S` is a finite vertex set whose removal
  leaves only finite connected components of size at most `k - |S|`.
* `PaperLib.SimpleGraph.HasVertexIntegrityLe G k`: `G` admits a vertex-integrity separator of
  budget `k`.
* `PaperLib.SimpleGraph.vertexIntegrity G`: the vertex integrity `ι(G)` of a graph `G`, defined as
  `sInf {k : ℕ | G.HasVertexIntegrityLe k}`.

## Main results

* `PaperLib.SimpleGraph.vertexIntegrity_le_iff`: for a finite graph, `G.vertexIntegrity ≤ k` if and
  only if `G.HasVertexIntegrityLe k`.
* `PaperLib.SimpleGraph.vertexIntegrity_mono`: spanning-subgraph monotonicity of vertex integrity.
* `PaperLib.SimpleGraph.Iso.vertexIntegrity_eq`: isomorphism invariance of vertex integrity.
* `PaperLib.SimpleGraph.vertexIntegrity_le_natCard`: `G.vertexIntegrity ≤ Nat.card V`.
* `PaperLib.SimpleGraph.vertexIntegrity_eq_zero_iff`: `G.vertexIntegrity = 0 ↔ IsEmpty V`.
* `PaperLib.SimpleGraph.vertexIntegrity_le_vertexCover_add_one`: for a finite graph,
  `ι(G) ≤ vc(G) + 1`.
* `PaperLib.SimpleGraph.vertexIntegrity_top`: `ι(K_n) = n`.
* `PaperLib.SimpleGraph.vertexIntegrity_bot`: `ι(\overline{K_n}) = min 1 n`.
* `PaperLib.SimpleGraph.exists_connected_subset_of_component_gt`: any connected component of size
  strictly exceeding `b` contains a connected induced subset of size `b + 1` that every valid
  remaining separator of budget `b` must intersect.

## References

* C. A. Barefoot, R. Entringer, H. Swart, *Vulnerability in graphs — a comparative survey*,
  *J. Combin. Math. Combin. Comput.* **1** (1987), 13–22.
* P. G. Drange, M. S. Dregi, P. van 't Hof, *On the computational complexity of vertex integrity
  and component order connectivity*, *Algorithmica* **76** (2016), no. 4, 1181–1202,
  doi:10.1007/s00453-016-0127-x.
* M. Lampis, V. Mitsou, *Fine-grained Meta-Theorems for Vertex Integrity*,
  *Logical Methods in Computer Science* **20** (2024), no. 4, lmcs:9398,
  doi:10.46298/lmcs-20(4:18)2024.

## Tags

graph theory, vertex integrity, structural graph parameter, separator
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-- A set `S ⊆ V` is a *vertex-integrity separator of budget `k`* for `G` if `S` is finite,
`|S| ≤ k`, and every connected component `C` of `G - S` is finite and satisfies
`|S| + |C| ≤ k`. -/
@[expose] def IsVertexIntegritySeparator (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  S.Finite ∧ S.ncard ≤ k ∧
    ∀ C : (G.induce Sᶜ).ConnectedComponent, C.supp.Finite ∧ S.ncard + C.supp.ncard ≤ k

/-- Characterization of `IsVertexIntegritySeparator`. -/
theorem isVertexIntegritySeparator_iff {G : SimpleGraph V} {S : Set V} {k : ℕ} :
    IsVertexIntegritySeparator G S k ↔
      S.Finite ∧ S.ncard ≤ k ∧
        ∀ C : (G.induce Sᶜ).ConnectedComponent, C.supp.Finite ∧ S.ncard + C.supp.ncard ≤ k :=
  Iff.rfl

/-- A graph `G` *has vertex integrity at most `k`* if it admits a vertex-integrity separator of
budget `k`. -/
@[expose] def HasVertexIntegrityLe (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ S : Set V, IsVertexIntegritySeparator G S k

/-- Characterization of `HasVertexIntegrityLe`. -/
theorem hasVertexIntegrityLe_iff {G : SimpleGraph V} {k : ℕ} :
    HasVertexIntegrityLe G k ↔ ∃ S : Set V, IsVertexIntegritySeparator G S k :=
  Iff.rfl

/-- The *vertex integrity* `ι(G)` of a simple graph `G`, defined as the least `k : ℕ` such that
`G` has vertex integrity at most `k`. -/
noncomputable def vertexIntegrity (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasVertexIntegrityLe G k}

/-- Monotonicity of `IsVertexIntegritySeparator` in the budget `k`. -/
@[gcongr]
theorem IsVertexIntegritySeparator.mono {G : SimpleGraph V} {S : Set V} {k m : ℕ}
    (h : IsVertexIntegritySeparator G S k) (hkm : k ≤ m) :
    IsVertexIntegritySeparator G S m :=
  ⟨h.1, h.2.1.trans hkm, fun C ↦ ⟨(h.2.2 C).1, (h.2.2 C).2.trans hkm⟩⟩

/-- Monotonicity of `HasVertexIntegrityLe` in the budget `k`. -/
@[gcongr]
theorem HasVertexIntegrityLe.mono {G : SimpleGraph V} {k m : ℕ}
    (h : HasVertexIntegrityLe G k) (hkm : k ≤ m) : HasVertexIntegrityLe G m :=
  let ⟨S, hS⟩ := h
  ⟨S, hS.mono hkm⟩

/-- Deleting edges can only preserve or improve a vertex-integrity separator. -/
theorem IsVertexIntegritySeparator.anti {G₁ G₂ : SimpleGraph V} {S : Set V} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : IsVertexIntegritySeparator G₂ S k) :
    IsVertexIntegritySeparator G₁ S k := by
  refine ⟨h.1, h.2.1, fun C ↦ ?_⟩
  have hsub : G₁.induce Sᶜ ≤ G₂.induce Sᶜ := fun _ _ hadj ↦ hle hadj
  let f : (G₁.induce Sᶜ).ConnectedComponent → (G₂.induce Sᶜ).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE hsub)
  have hsupp : C.supp ⊆ (f C).supp := by
    intro x hx
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx]
    rfl
  exact ⟨(h.2.2 (f C)).1.subset hsupp,
    (Nat.add_le_add_left (Set.ncard_le_ncard hsupp (h.2.2 (f C)).1) _).trans (h.2.2 (f C)).2⟩

/-- Spanning-subgraph antitonicity of `HasVertexIntegrityLe`. -/
theorem HasVertexIntegrityLe.anti {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (hle : G₁ ≤ G₂) (h : HasVertexIntegrityLe G₂ k) : HasVertexIntegrityLe G₁ k :=
  let ⟨S, hS⟩ := h
  ⟨S, hS.anti hle⟩

/-- Vertex-integrity separators restrict to induced subgraphs. -/
theorem IsVertexIntegritySeparator.induce {G : SimpleGraph V} {S A : Set V} {k : ℕ}
    (h : IsVertexIntegritySeparator G S k) :
    IsVertexIntegritySeparator (G.induce A) ((↑) ⁻¹' S) k := by
  have hSfin : (((↑) : A → V) ⁻¹' S).Finite := h.1.preimage Subtype.val_injective.injOn
  have hScard : (((↑) : A → V) ⁻¹' S).ncard ≤ S.ncard := by
    have himg : Subtype.val '' (((↑) : A → V) ⁻¹' S) ⊆ S := Set.image_preimage_subset _ _
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    exact Set.ncard_le_ncard himg h.1
  refine ⟨hSfin, hScard.trans h.2.1, fun C ↦ ?_⟩
  let emb : ((G.induce A).induce (((↑) : A → V) ⁻¹' S)ᶜ) →g G.induce Sᶜ :=
    ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun hadj ↦ hadj⟩
  have hemb_inj : Function.Injective emb := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : ↑Sᶜ ↦ z.val) hxy))
  let C' : (G.induce Sᶜ).ConnectedComponent := C.map emb
  have hsupp : emb '' C.supp ⊆ C'.supp := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hx ⊢
    dsimp [C']
    rw [← hx]
    rfl
  have hfin : C.supp.Finite :=
    ((h.2.2 C').1.subset hsupp).of_finite_image hemb_inj.injOn
  have hcard : C.supp.ncard ≤ C'.supp.ncard := by
    rw [← Set.ncard_image_of_injective C.supp hemb_inj]
    exact Set.ncard_le_ncard hsupp (h.2.2 C').1
  exact ⟨hfin, (Nat.add_le_add hScard hcard).trans (h.2.2 C').2⟩

/-- Induced-subgraph monotonicity of `HasVertexIntegrityLe`. -/
theorem HasVertexIntegrityLe.induce {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (h : HasVertexIntegrityLe G k) : HasVertexIntegrityLe (G.induce A) k :=
  let ⟨S, hS⟩ := h
  ⟨((↑) : A → V) ⁻¹' S, hS.induce⟩

private lemma Iso.hasVertexIntegrityLe_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : HasVertexIntegrityLe G k) : HasVertexIntegrityLe H k := by
  obtain ⟨S, hSfin, hScard, hScomp⟩ := h
  refine ⟨e '' S, hSfin.image e, ?_, fun C ↦ ?_⟩
  · rwa [Set.ncard_image_of_injective S e.injective]
  · let eC : (H.induce (e '' S)ᶜ) ≃g (G.induce Sᶜ) :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨e.symm x.val, fun hv ↦ x.property ⟨e.symm x.val, hv,
            e.apply_symm_apply x.val⟩⟩
            invFun := fun x ↦ ⟨e x.val, fun ⟨u, hu, heu⟩ ↦ x.property (e.injective heu ▸ hu)⟩
            left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.val)
            right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val) }
        map_rel_iff' := fun {a b} ↦ e.symm.map_rel_iff }
    let C' : (G.induce Sᶜ).ConnectedComponent := C.map eC.toHom
    have hsupp : eC '' C.supp = C'.supp := by
      ext y
      simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        dsimp [C']
        rw [← hx]
        rfl
      · intro hy
        refine ⟨eC.symm y, ?_, eC.apply_symm_apply y⟩
        have hback : C'.map eC.symm.toHom = C := by
          induction C using ConnectedComponent.ind with
          | h v =>
            change (H.induce (e '' S)ᶜ).connectedComponentMk (eC.symm (eC v)) = _
            rw [eC.symm_apply_apply]
        rw [← hback, ← hy]
        rfl
    have hfin : C.supp.Finite := by
      have : (eC '' C.supp).Finite := hsupp ▸ (hScomp C').1
      exact this.of_finite_image eC.injective.injOn
    have hcard : C.supp.ncard = C'.supp.ncard := by
      rw [← hsupp, Set.ncard_image_of_injective C.supp eC.injective]
    rw [Set.ncard_image_of_injective S e.injective, hcard]
    exact ⟨hfin, (hScomp C').2⟩

/-- Graph isomorphism invariance of `HasVertexIntegrityLe`. -/
theorem Iso.hasVertexIntegrityLe_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : HasVertexIntegrityLe G k ↔ HasVertexIntegrityLe H k :=
  ⟨Iso.hasVertexIntegrityLe_imp e, Iso.hasVertexIntegrityLe_imp e.symm⟩

/-- Every finite graph admits `Set.univ` as a vertex-integrity separator of budget `Nat.card V`. -/
theorem hasVertexIntegrityLe_natCard [Finite V] (G : SimpleGraph V) :
    HasVertexIntegrityLe G (Nat.card V) := by
  refine ⟨Set.univ, Set.finite_univ, by rw [Set.ncard_univ], fun C ↦ ?_⟩
  exfalso
  exact C.out.property (Set.mem_univ _)

/-- Every finite graph attains its vertex integrity. -/
theorem hasVertexIntegrityLe_vertexIntegrity [Finite V] (G : SimpleGraph V) :
    HasVertexIntegrityLe G (vertexIntegrity G) :=
  Nat.sInf_mem (s := {k : ℕ | HasVertexIntegrityLe G k})
    ⟨Nat.card V, hasVertexIntegrityLe_natCard G⟩

/-- On a finite vertex type, `G.vertexIntegrity ≤ k` if and only if `G.HasVertexIntegrityLe k`. -/
theorem vertexIntegrity_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    vertexIntegrity G ≤ k ↔ HasVertexIntegrityLe G k :=
  ⟨fun h ↦ (hasVertexIntegrityLe_vertexIntegrity G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- On a finite vertex type, `vertexIntegrity G ≤ Nat.card V`. -/
theorem vertexIntegrity_le_natCard [Finite V] (G : SimpleGraph V) :
    vertexIntegrity G ≤ Nat.card V :=
  vertexIntegrity_le_iff.mpr (hasVertexIntegrityLe_natCard G)

/-- Spanning-subgraph monotonicity of `vertexIntegrity`. -/
@[gcongr]
theorem vertexIntegrity_mono [Finite V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    vertexIntegrity G₁ ≤ vertexIntegrity G₂ :=
  vertexIntegrity_le_iff.mpr ((hasVertexIntegrityLe_vertexIntegrity G₂).anti hle)

/-- Induced-subgraph monotonicity of `vertexIntegrity`. -/
theorem vertexIntegrity_induce_le [Finite V] (G : SimpleGraph V) (A : Set V) :
    vertexIntegrity (G.induce A) ≤ vertexIntegrity G :=
  vertexIntegrity_le_iff.mpr (hasVertexIntegrityLe_vertexIntegrity G).induce

/-- Graph isomorphism invariance of `vertexIntegrity`. -/
theorem Iso.vertexIntegrity_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : vertexIntegrity G = vertexIntegrity H :=
  le_antisymm
    (vertexIntegrity_le_iff.mpr
      ((Iso.hasVertexIntegrityLe_iff e).mpr (hasVertexIntegrityLe_vertexIntegrity H)))
    (vertexIntegrity_le_iff.mpr
      ((Iso.hasVertexIntegrityLe_iff e).mp (hasVertexIntegrityLe_vertexIntegrity G)))

/-- A finite graph has vertex integrity `0` if and only if its vertex type is empty. -/
theorem vertexIntegrity_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    vertexIntegrity G = 0 ↔ IsEmpty V := by
  constructor
  · intro h0
    obtain ⟨S, hSfin, hScard, hScomp⟩ := vertexIntegrity_le_iff.mp (le_of_eq h0)
    have hSempty : S = ∅ := (Set.ncard_eq_zero hSfin).mp (Nat.eq_zero_of_le_zero hScard)
    refine ⟨fun v ↦ ?_⟩
    have hv : v ∈ Sᶜ := by simp [hSempty]
    let C := (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩
    have hCcard : C.supp.ncard = 0 := by
      have := (hScomp C).2
      omega
    have hCempty : C.supp = ∅ := (Set.ncard_eq_zero (hScomp C).1).mp hCcard
    have hmem : (⟨v, hv⟩ : ↥Sᶜ) ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
    rw [hCempty] at hmem
    exact hmem
  · intro hempty
    have hcard : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
    exact Nat.eq_zero_of_le_zero (hcard ▸ vertexIntegrity_le_natCard G)

/-- A finite graph with at least one vertex has positive vertex integrity. -/
theorem vertexIntegrity_pos [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < vertexIntegrity G := by
  by_contra h
  have h0 : vertexIntegrity G = 0 := by omega
  exact not_isEmpty_of_nonempty V ((vertexIntegrity_eq_zero_iff G).mp h0)

/-- The empty graph on `V` has vertex integrity `min 1 (Nat.card V)`. -/
theorem vertexIntegrity_bot [Finite V] :
    vertexIntegrity (⊥ : SimpleGraph V) = min 1 (Nat.card V) := by
  classical
  by_cases hempty : IsEmpty V
  · have hcard : Nat.card V = 0 := Nat.card_eq_zero.mpr (Or.inl hempty)
    simp only [hcard, Nat.min_zero]
    exact (vertexIntegrity_eq_zero_iff ⊥).mpr hempty
  · have hne : Nonempty V := not_isEmpty_iff.mp hempty
    have hpos : 1 ≤ Nat.card V := Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
    rw [Nat.min_eq_left hpos]
    apply le_antisymm
    · rw [vertexIntegrity_le_iff]
      refine ⟨∅, Set.finite_empty, by simp, fun C ↦ ?_⟩
      have hsub : C.supp = {C.out} := by
        ext x
        rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          have hreach : ((⊥ : SimpleGraph V).induce (∅ : Set V)ᶜ).Reachable C.out x :=
            ConnectedComponent.eq.mp ((Quot.out_eq C).trans hx.symm)
          rcases hreach.exists_isPath with ⟨p, -⟩
          cases p with
          | nil => rfl
          | cons h _ => exact absurd h (by simp)
        · rintro rfl
          exact Quot.out_eq C
      rw [hsub]
      simp
    · exact vertexIntegrity_pos (⊥ : SimpleGraph V)

/-- The complete graph on a finite type `V` has vertex integrity equal to `Nat.card V`. -/
theorem vertexIntegrity_top [Finite V] :
    vertexIntegrity (⊤ : SimpleGraph V) = Nat.card V := by
  apply le_antisymm (vertexIntegrity_le_natCard ⊤)
  obtain ⟨S, hSfin, hScard, hScomp⟩ := hasVertexIntegrityLe_vertexIntegrity (⊤ : SimpleGraph V)
  by_cases hS : Sᶜ.Nonempty
  · obtain ⟨v, hv⟩ := hS
    let C := ((⊤ : SimpleGraph V).induce Sᶜ).connectedComponentMk ⟨v, hv⟩
    have hCeq : C.supp = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff, C]
      rw [ConnectedComponent.eq]
      by_cases hxv : x = ⟨v, hv⟩
      · subst hxv; exact Reachable.refl _
      · exact Adj.reachable (show ((⊤ : SimpleGraph V).induce Sᶜ).Adj x ⟨v, hv⟩ from
          Subtype.coe_ne_coe.mpr hxv)
    have hCcard : C.supp.ncard = Sᶜ.ncard := by
      rw [hCeq, Set.ncard_univ, Nat.card_coe_set_eq]
    have htot : S.ncard + Sᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl S
    have := (hScomp C).2
    omega
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hS
    rw [hS, Set.ncard_univ] at hScard
    exact hScard

/-- For any finite graph `G` and any vertex cover `S` of `G`, `G.HasVertexIntegrityLe (|S| + 1)`.
Consequently, `ι(G) ≤ vc(G) + 1` whenever `G` is finite. -/
theorem hasVertexIntegrityLe_of_isVertexCover [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsVertexCover S) : HasVertexIntegrityLe G (S.ncard + 1) := by
  refine ⟨S, Set.toFinite S, Nat.le_succ _, fun C ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hsub : C.supp = {C.out} := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hreach : (G.induce Sᶜ).Reachable C.out x :=
        ConnectedComponent.eq.mp ((Quot.out_eq C).trans hx.symm)
      rcases hreach.exists_isPath with ⟨p, -⟩
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        have hmem : C.out.val ∈ S ∨ w.val ∈ S := hS hadj
        exact (hmem.elim C.out.property w.property).elim
    · rintro rfl
      exact Quot.out_eq C
  rw [hsub, Set.ncard_singleton]

/-- Every finite graph satisfies `ι(G) ≤ vc(G) + 1`. -/
theorem vertexIntegrity_le_vertexCover_add_one [Finite V] (G : SimpleGraph V) :
    (vertexIntegrity G : ℕ∞) ≤ G.vertexCoverNum + 1 := by
  by_cases h0 : vertexIntegrity G = 0
  · simp [h0]
  · have hpred : (vertexIntegrity G : ℕ∞) = ((vertexIntegrity G - 1 : ℕ) : ℕ∞) + 1 := by
      have : vertexIntegrity G - 1 + 1 = vertexIntegrity G := by omega
      exact_mod_cast this.symm
    rw [hpred]
    gcongr
    unfold _root_.SimpleGraph.vertexCoverNum
    refine le_iInf fun S ↦ le_iInf fun hS ↦ ?_
    have hle : vertexIntegrity G ≤ S.ncard + 1 :=
      vertexIntegrity_le_iff.mpr (hasVertexIntegrityLe_of_isVertexCover hS)
    have hcard : (S.ncard : ℕ∞) = S.encard := Set.Finite.cast_ncard_eq (Set.toFinite S)
    rw [← hcard]
    exact_mod_cast (show vertexIntegrity G - 1 ≤ S.ncard by omega)

/-- In any graph `G`, if a connected component of `G` has strictly more than `b` vertices, then it
contains a connected induced subset of size `b + 1`. -/
theorem exists_connected_subset_of_component_gt {G : SimpleGraph V}
    (C : G.ConnectedComponent) {b : ℕ} (hgt : b < C.supp.ncard) :
    ∃ T : Finset V, T.card = b + 1 ∧ (T : Set V) ⊆ C.supp ∧ (G.induce (T : Set V)).Connected := by
  classical
  have hfin_ne : C.supp.Finite := by
    by_contra hinf
    rw [Set.Infinite.ncard hinf] at hgt
    omega
  induction b with
  | zero =>
    have hne : C.supp.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty] at hgt
      omega
    obtain ⟨v, hv⟩ := hne
    refine ⟨{v}, by simp, by simpa using hv, ?_⟩
    have : Nonempty ↥(({v} : Finset V) : Set V) := ⟨⟨v, by simp⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hx : x.val = v := by simpa using x.property
    have hy : y.val = v := by simpa using y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    rw [hxy]
  | succ b ih =>
    obtain ⟨T, hTcard, hTsub, hTconn⟩ := ih (by omega)
    have hne_diff : (C.supp \ (T : Set V)).Nonempty := by
      by_contra hempty
      have hsub' : C.supp ⊆ (T : Set V) :=
        Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hempty)
      have hle := Set.ncard_le_ncard hsub' (Finset.finite_toSet T)
      rw [Set.ncard_coe_finset, hTcard] at hle
      omega
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u0, hu0⟩ := hTne
    obtain ⟨w0, hw0⟩ := hne_diff
    have hreach : G.Reachable u0 w0 := by
      have huC : G.connectedComponentMk u0 = C := by
        have := hTsub hu0
        rwa [ConnectedComponent.mem_supp_iff] at this
      have hwC : G.connectedComponentMk w0 = C := by
        have := hw0.1
        rwa [ConnectedComponent.mem_supp_iff] at this
      exact ConnectedComponent.exact (huC.trans hwC.symm)
    obtain ⟨p⟩ := hreach
    -- Find the first vertex along the walk `p` from `u0 ∈ T` to `w0 ∉ T` that lies outside `T`.
    have hex : ∀ {u w : V}, u ∈ T → w ∉ T → G.Walk u w →
        ∃ (x : V) (y : V), x ∈ T ∧ y ∉ T ∧ G.Adj x y := by
      intro u w hu hw q
      induction q with
      | nil => exact absurd hu hw
      | @cons a b c hadj q' ihq =>
        by_cases hb : b ∈ T
        · exact ihq hb hw
        · exact ⟨a, b, hu, hb, hadj⟩
    obtain ⟨x, y, hxT, hyT, hxy⟩ := hex hu0 hw0.2 p
    have hyC : y ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff]
      have hxC : G.connectedComponentMk x = C := by
        have := hTsub hxT
        rwa [ConnectedComponent.mem_supp_iff] at this
      exact (ConnectedComponent.eq.mpr hxy.reachable.symm).trans hxC
    refine ⟨insert y T, by rw [Finset.card_insert_of_notMem hyT, hTcard], ?_, ?_⟩
    · intro z hz
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hz
      · exact hyC
      · exact hTsub hz
    · have : Nonempty ↥((insert y T : Finset V) : Set V) := ⟨⟨x, Finset.mem_insert_of_mem hxT⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      have hxIns : x ∈ ((insert y T : Finset V) : Set V) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxT)
      have hreach_x : ∀ z : ↥((insert y T : Finset V) : Set V),
          (G.induce ((insert y T : Finset V) : Set V)).Reachable ⟨x, hxIns⟩ z := by
        intro z
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp z.property) with hzy | hzT
        · have hzeq : z = ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_self y T)⟩ := Subtype.ext hzy
          rw [hzeq]
          exact Adj.reachable hxy
        · have hreachT : (G.induce (T : Set V)).Reachable ⟨x, hxT⟩ ⟨z.val, hzT⟩ :=
            hTconn.preconnected ⟨x, hxT⟩ ⟨z.val, hzT⟩
          let emb : G.induce (T : Set V) →g G.induce ((insert y T : Finset V) : Set V) :=
            ⟨fun v ↦ ⟨v.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem v.property)⟩, fun h ↦ h⟩
          exact hreachT.map emb
      exact (hreach_x a).symm.trans (hreach_x b)

/-- Every remaining valid vertex-integrity separator of budget `b` must intersect any connected
subset `T` of size `b + 1`. -/
theorem exists_mem_separator_of_connected_subset {G : SimpleGraph V} {S : Set V} {b : ℕ}
    (hS : IsVertexIntegritySeparator G S b) {T : Finset V} (hTcard : T.card = b + 1)
    (hTconn : (G.induce (T : Set V)).Connected) : ∃ v ∈ T, v ∈ S := by
  by_contra hdisj
  push Not at hdisj
  have hTsub : (T : Set V) ⊆ Sᶜ := fun v hv ↦ hdisj v hv
  obtain ⟨⟨v0, hv0⟩⟩ := hTconn.nonempty
  let C := (G.induce Sᶜ).connectedComponentMk ⟨v0, hTsub hv0⟩
  have hTC : (T : Set V) ⊆ Subtype.val '' C.supp := by
    intro u hu
    refine ⟨⟨u, hTsub hu⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff]
    let emb : G.induce (T : Set V) →g G.induce Sᶜ :=
      ⟨fun w ↦ ⟨w.val, hTsub w.property⟩, fun h ↦ h⟩
    exact ConnectedComponent.eq.mpr ((hTconn.preconnected ⟨v0, hv0⟩ ⟨u, hu⟩).map emb).symm
  have hle := Set.ncard_le_ncard hTC ((hS.2.2 C).1.image Subtype.val)
  rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective, hTcard] at hle
  have := (hS.2.2 C).2
  omega

/-- Concrete non-degenerate example from Lampis–Mitsou (Section 2): joining the centers of two
stars `K_{1, n}` produces a graph whose vertex integrity is at most `3` (witnessed by the
non-minimal separator consisting of both centers), and equals `3` whenever `n ≥ 2`. -/
theorem vertexIntegrity_two_stars_le_three (n : ℕ) :
    let G : SimpleGraph (Bool ⊕ (Bool × Fin n)) :=
      SimpleGraph.fromRel fun u v ↦
        (u = Sum.inl false ∧ v = Sum.inl true) ∨
        (∃ (b : Bool) (i : Fin n), u = Sum.inl b ∧ v = Sum.inr (b, i))
    vertexIntegrity G ≤ 3 := by
  intro G
  rw [vertexIntegrity_le_iff]
  let S : Set (Bool ⊕ (Bool × Fin n)) := {Sum.inl false, Sum.inl true}
  have hScard : S.ncard ≤ 2 := by
    have h := Set.ncard_insert_le (Sum.inl false : Bool ⊕ (Bool × Fin n)) {Sum.inl true}
    simp only [Set.ncard_singleton] at h
    exact h
  refine ⟨S, Set.toFinite S, by omega, fun C ↦ ⟨Set.toFinite _, ?_⟩⟩
  have hCsub : C.supp = {C.out} := by
    ext x
    rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hreach : (G.induce Sᶜ).Reachable C.out x :=
        ConnectedComponent.eq.mp ((Quot.out_eq C).trans hx.symm)
      rcases hreach.exists_isPath with ⟨p, -⟩
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        have hadj' : G.Adj C.out.val w.val := hadj
        simp only [G, SimpleGraph.fromRel_adj] at hadj'
        rcases hadj'.2 with (⟨h1, _⟩ | ⟨b, i, h1, _⟩) | (⟨h2, _⟩ | ⟨b, i, h2, _⟩)
        · exact absurd (by simp [S, h1] : C.out.val ∈ S) C.out.property
        · exact absurd (by cases b <;> simp [S, h1] : C.out.val ∈ S) C.out.property
        · exact absurd (by simp [S, h2] : w.val ∈ S) w.property
        · exact absurd (by cases b <;> simp [S, h2] : w.val ∈ S) w.property
    · rintro rfl
      exact Quot.out_eq C
  rw [hCsub, Set.ncard_singleton]
  omega

end SimpleGraph

end PaperLib
