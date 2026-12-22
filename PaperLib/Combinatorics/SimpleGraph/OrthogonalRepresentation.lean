module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# General-Position Orthogonal Representations of Simple Graphs

Given a simple graph `G` on a vertex type `V` and a commutative ring `R`, a family of vectors
`c : V → Fin d → R` is an *orthogonal representation* (`PaperLib.SimpleGraph.IsOrthogonalRep`) if
`c u ⬝ᵥ c v = 0` for every pair of distinct non-adjacent vertices `u, v`. It is in *general
position* (`PaperLib.SimpleGraph.IsGeneralPositionOrthogonalRep`) if, in addition, every finite
subfamily of at most `d` vectors is `R`-linearly independent.

Under standard Lean axioms, this module provides:
1. **Standard-dimension and complete-graph base cases**
   (`hasGeneralPositionOrthogonalRep_card`, `hasGeneralPositionOrthogonalRep_one_of_top`):
   every finite graph on `n` vertices admits a general-position orthogonal representation in `R^n`,
   and the complete graph `⊤` admits one in `R^1`.
2. **Lovász–Saks–Schrijver necessity / connectivity lower bound**
   (`HasGeneralPositionOrthogonalRep.isVertexConnected`): for `1 ≤ d ≤ Fintype.card V`, any finite
   graph admitting a general-position orthogonal representation in `ℝ^d` is
   `(Fintype.card V - d)`-vertex-connected.
3. **Sharpness counterexamples** (`not_hasGeneralPositionOrthogonalRep_bot_fin_two`,
   `hasGeneralPositionOrthogonalRep_zero_and_not_isVertexConnected`): dropping connectivity on
   `⊥` over `Fin 2` rules out `ℝ^1` representations, while dropping `1 ≤ d` at `d = 0` violates
   `(n - d)`-vertex-connectivity.

See `PaperLib.Combinatorics.SimpleGraph.LovaszSaksSchrijver` for the unconditional proof of the
converse sufficiency direction over `ℝ`.

## Main definitions

- `PaperLib.SimpleGraph.IsOrthogonalRep`: orthogonality on distinct non-adjacent vertex pairs.
- `PaperLib.SimpleGraph.IsGeneralPositionOrthogonalRep`: orthogonality plus linear independence of
  all subsets of size `≤ d`.
- `PaperLib.SimpleGraph.HasGeneralPositionOrthogonalRep`: existence of a general-position orthogonal
  representation in `R^d`.

## Main results

- `PaperLib.SimpleGraph.hasGeneralPositionOrthogonalRep_card`: orthonormal basis representation at
  `d = Fintype.card V`.
- `PaperLib.SimpleGraph.hasGeneralPositionOrthogonalRep_one_of_top`: `1`-dimensional representation
  of `⊤`.
- `PaperLib.SimpleGraph.HasGeneralPositionOrthogonalRep.isVertexConnected`: necessity of
  `(n - d)`-vertex-connectivity over `ℝ`.
- `PaperLib.SimpleGraph.not_hasGeneralPositionOrthogonalRep_bot_fin_two`: sharpness of vertex
  connectivity.
- `PaperLib.SimpleGraph.hasGeneralPositionOrthogonalRep_zero_and_not_isVertexConnected`: sharpness
  of `1 ≤ d`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
  doi:10.1109/TIT.1979.1055985
* L. Lovász, M. Saks, and A. Schrijver, *Orthogonal representations and connectivity of graphs*,
  Linear Algebra Appl. 114/115 (1989), 439–454. doi:10.1016/0024-3795(89)90475-8
* L. Lovász, M. Saks, and A. Schrijver, *A correction: "Orthogonal representations and connectivity
  of graphs"*, Linear Algebra Appl. 313 (2000), 101–105. doi:10.1016/S0024-3795(00)00107-5
* Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*,
  arXiv:2610.34273 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.SimpleGraph

open Matrix
open scoped RealInnerProductSpace

/-- An *orthogonal representation* of `G : SimpleGraph V` in `R^d` assigns a vector
`c v : Fin d → R` to each vertex so that distinct non-adjacent vertices have zero dot product. -/
@[expose] def IsOrthogonalRep {V : Type u} (G : _root_.SimpleGraph V) {R : Type*}
    [CommSemiring R] {d : ℕ} (c : V → Fin d → R) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → dotProduct (c u) (c v) = 0

@[simp]
theorem isOrthogonalRep_top {V : Type u} {R : Type*} [CommSemiring R] {d : ℕ}
    (c : V → Fin d → R) : IsOrthogonalRep (⊤ : _root_.SimpleGraph V) c :=
  fun _ _ huv hna ↦ absurd huv hna

@[simp]
theorem isOrthogonalRep_zero {V : Type u} (G : _root_.SimpleGraph V) {R : Type*}
    [CommSemiring R] {d : ℕ} : IsOrthogonalRep G (fun _ _ ↦ (0 : R) : V → Fin d → R) :=
  fun _ _ _ _ ↦ by simp [dotProduct]

/-- A *general-position orthogonal representation* of `G` in `R^d` is an orthogonal representation
whose subfamilies of cardinality at most `d` are `R`-linearly independent. -/
structure IsGeneralPositionOrthogonalRep {V : Type u} (G : _root_.SimpleGraph V) (R : Type*)
    [CommRing R] {d : ℕ} (c : V → Fin d → R) : Prop where
  /-- Distinct non-adjacent vertices are orthogonal. -/
  orthogonal : IsOrthogonalRep G c
  /-- Every finite vertex subset of size `≤ d` maps to `R`-linearly independent vectors. -/
  generalPosition : ∀ S : Finset V, S.card ≤ d → LinearIndependent R (fun v : S ↦ c v.val)

/-- Existence of a general-position orthogonal representation of `G` in `R^d`. -/
@[expose] def HasGeneralPositionOrthogonalRep {V : Type u} (G : _root_.SimpleGraph V) (R : Type*)
    [CommRing R] (d : ℕ) : Prop :=
  ∃ c : V → Fin d → R, IsGeneralPositionOrthogonalRep G R c

theorem IsGeneralPositionOrthogonalRep.map_ringHom {V : Type u} {G : _root_.SimpleGraph V}
    {R S : Type*} [CommRing R] [CommRing S] {d : ℕ} {c : V → Fin d → R}
    (h : IsGeneralPositionOrthogonalRep G R c) (f : R →+* S)
    (hlin : ∀ A : Finset V, A.card ≤ d → LinearIndependent S (fun v : A ↦ fun j ↦ f (c v.val j))) :
    IsGeneralPositionOrthogonalRep G S (fun v j ↦ f (c v j)) where
  orthogonal u v huv hna := by
    have h0 := h.orthogonal huv hna
    simp only [dotProduct] at h0 ⊢
    simp_rw [← map_mul]
    rw [← map_sum, h0, map_zero]
  generalPosition := hlin

/-- **Orthonormal-basis base case (`d = |V|`)**: every finite graph `G` admits a general-position
orthogonal representation in `R^(Fintype.card V)`. -/
theorem hasGeneralPositionOrthogonalRep_card {V : Type u} [Fintype V] (G : _root_.SimpleGraph V)
    (R : Type*) [CommRing R] : HasGeneralPositionOrthogonalRep G R (Fintype.card V) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c : V → Fin (Fintype.card V) → R := fun v ↦ Pi.single (e v) 1
  refine ⟨c, ⟨fun u v huv _ ↦ ?_, fun S _ ↦ ?_⟩⟩
  · have hne : e u ≠ e v := e.injective.ne huv
    simp only [c, dotProduct, Pi.single_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hju : j = e u
    · subst hju; simp [hne]
    · simp [hju]
  · rw [linearIndependent_iff']
    intro s g hg v hv
    have heval := congrFun hg (e v.val)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, c,
      Pi.single_apply] at heval
    rw [Finset.sum_eq_single v] at heval
    · simpa using heval
    · intro w _ hw
      have hne : e v.val ≠ e w.val := e.injective.ne (Subtype.coe_ne_coe.mpr hw.symm)
      by_cases heq : e v.val = e w.val
      · exact absurd heq hne
      · simp [heq]
    · intro hnot; exact absurd hv hnot

/-- **Complete-graph base case (`d = 1`)**: over any commutative ring `R`, the complete
graph `⊤` on `V` admits a general-position orthogonal representation in `R^1`. -/
theorem hasGeneralPositionOrthogonalRep_one_of_top (V : Type u) (R : Type*) [CommRing R] :
    HasGeneralPositionOrthogonalRep (⊤ : _root_.SimpleGraph V) R 1 := by
  refine ⟨fun _ _ ↦ 1, ⟨fun u v huv hna ↦ absurd huv hna, fun S hS ↦ ?_⟩⟩
  rw [linearIndependent_iff']
  intro s g hg v hv
  have hs_le : s.card ≤ 1 := by
    have hsub : s.map (Function.Embedding.subtype (· ∈ S)) ⊆ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.property
    simpa using (Finset.card_le_card hsub).trans hS
  have heval := congrFun hg 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single v] at heval
  · exact heval
  · intro w hw hne
    exfalso
    have hcard2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨v, hv, w, hw, hne.symm⟩
    omega
  · intro hnot; exact absurd hv hnot

/-- **Lovász–Saks–Schrijver necessity (connectivity from orthogonal representation)**: if
`1 ≤ d ≤ Fintype.card V` and `G` admits a general-position orthogonal representation in `ℝ^d`, then
`G` is `(Fintype.card V - d)`-vertex-connected. -/
theorem HasGeneralPositionOrthogonalRep.isVertexConnected {V : Type u} [Fintype V]
    {G : _root_.SimpleGraph V} {d : ℕ} (hd1 : 1 ≤ d) (hdV : d ≤ Fintype.card V)
    (hrep : HasGeneralPositionOrthogonalRep G ℝ d) :
    G.IsVertexConnected ((Fintype.card V - d : ℕ) : ℕ∞) := by
  classical
  obtain ⟨c, hc_orth, hc_gp⟩ := hrep
  rw [_root_.SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, fun s hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : (Fintype.card V - d) + 1 ≤ Fintype.card V)
  · by_contra hnot
    let S : Finset V := Finset.univ.filter (· ∈ s)
    have hS_coe : (S : Set V) = s := by ext x; simp [S]
    have hS_lt : S.card < Fintype.card V - d := by
      rw [← hS_coe, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
      exact hs
    let A : Finset V := (Finset.univ \ S).filter fun w ↦
      ∃ hw : w ∉ s, (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩
    let B : Finset V := (Finset.univ \ S) \ A
    have hu_mem : u ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, ?_⟩, hu, .rfl⟩
      simpa [S] using hu
    have hv_mem : v ∈ B := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
        by simpa [S] using hv⟩, ?_⟩
      intro hvA
      obtain ⟨_, hw, hr⟩ := Finset.mem_filter.mp hvA
      exact hnot hr
    have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    have hAB_card : A.card + B.card = Fintype.card V - S.card := by
      have hsub : A ⊆ Finset.univ \ S := Finset.filter_subset _ _
      have h1 : A.card + B.card = (Finset.univ \ S).card := by
        dsimp [B]
        rw [Finset.card_sdiff_of_subset hsub, Nat.add_sub_of_le (Finset.card_le_card hsub)]
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hAB_orth : ∀ a ∈ A, ∀ b ∈ B, dotProduct (c a) (c b) = 0 := by
      intro a ha b hb
      have hab_ne : a ≠ b := fun heq ↦ (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
      have hnot_adj : ¬ G.Adj a b := by
        intro hadj
        obtain ⟨_, ha_s, hra⟩ := Finset.mem_filter.mp ha
        have hb_s : b ∉ s := by
          have hb_notS := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
          simpa [S] using hb_notS
        have hadj_ind : (G.induce sᶜ).Adj ⟨a, ha_s⟩ ⟨b, hb_s⟩ := hadj
        have hrb : (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨b, hb_s⟩ := hra.trans hadj_ind.reachable
        exact (Finset.mem_sdiff.mp hb).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hb_s, hrb⟩)
      exact hc_orth hab_ne hnot_adj
    obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq (min_le_right d A.card)
    obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq (min_le_right d B.card)
    let eL : (Fin d → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
    let cE : V → EuclideanSpace ℝ (Fin d) := fun w ↦ eL (c w)
    have hliA : LinearIndependent ℝ (fun x : A' ↦ cE x.val) :=
      (hc_gp A' (hA'_card.trans_le (min_le_left d A.card))).map' eL.toLinearMap eL.ker
    have hliB : LinearIndependent ℝ (fun y : B' ↦ cE y.val) :=
      (hc_gp B' (hB'_card.trans_le (min_le_left d B.card))).map' eL.toLinearMap eL.ker
    let WA : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun x : A' ↦ cE x.val)
    let WB : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun y : B' ↦ cE y.val)
    have hfrA : Module.finrank ℝ WA = min d A.card := by
      rw [finrank_span_eq_card hliA, Fintype.card_coe, hA'_card]
    have hfrB : Module.finrank ℝ WB = min d B.card := by
      rw [finrank_span_eq_card hliB, Fintype.card_coe, hB'_card]
    have hdisj : Disjoint WA WB := by
      rw [Submodule.disjoint_def]
      intro z hzA hzB
      have horth_y : ∀ y : B', ⟪z, cE y.val⟫ = 0 := fun y ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ ⟪w, cE y.val⟫ = 0) ?_ ?_ ?_ ?_ hzA
        · rintro _ ⟨x, rfl⟩
          rw [PiLp.inner_apply]
          have h0 := hAB_orth x.val (hA'_sub x.property) y.val (hB'_sub y.property)
          simp only [dotProduct] at h0
          rw [← h0]
          exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · simp
        · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_left, h₁, h₂, add_zero]
        · intro r w _ hw; rw [inner_smul_left]; simp [hw]
      have horth_self : ⟪z, z⟫ = 0 := by
        refine Submodule.span_induction (p := fun w _ ↦ ⟪z, w⟫ = 0) ?_ ?_ ?_ ?_ hzB
        · rintro _ ⟨y, rfl⟩; exact horth_y y
        · simp
        · intro w₁ w₂ _ _ h₁ h₂; rw [inner_add_right, h₁, h₂, add_zero]
        · intro r w _ hw; rw [inner_smul_right, hw, mul_zero]
      exact inner_self_eq_zero.mp horth_self
    have hsum_le : Module.finrank ℝ WA + Module.finrank ℝ WB ≤ d := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq WA WB
      rw [hdisj.eq_bot, finrank_bot ℝ (EuclideanSpace ℝ (Fin d)), add_zero] at h1
      calc Module.finrank ℝ WA + Module.finrank ℝ WB
          = Module.finrank ℝ (WA ⊔ WB : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := h1.symm
        _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        _ = d := finrank_euclideanSpace_fin
    rw [hfrA, hfrB] at hsum_le
    omega

/-- **Sharpness of `(n - d)`-vertex-connectivity**: the disconnected graph `⊥` on `Fin 2` has no
general-position orthogonal representation in `ℝ^1`. -/
theorem not_hasGeneralPositionOrthogonalRep_bot_fin_two :
    ¬ HasGeneralPositionOrthogonalRep (⊥ : _root_.SimpleGraph (Fin 2)) ℝ 1 := by
  intro hrep
  have hconn := hrep.isVertexConnected le_rfl (by decide)
  rw [Fintype.card_fin, show ((2 - 1 : ℕ) : ℕ∞) = 1 from rfl,
    _root_.SimpleGraph.isVertexConnected_iff] at hconn
  have h := @hconn.2 ∅ (by simp) ⟨0, by simp⟩ ⟨1, by simp⟩
  obtain ⟨p⟩ := h
  cases p with
  | cons hadj _ => exact hadj

/-- **Sharpness of `1 ≤ d`**: at `d = 0`, `⊥` on `Fin 2` vacuously admits a general-position
orthogonal representation in `ℝ^0`, yet is not `(2 - 0)`-vertex-connected. -/
theorem hasGeneralPositionOrthogonalRep_zero_and_not_isVertexConnected :
    HasGeneralPositionOrthogonalRep (⊥ : _root_.SimpleGraph (Fin 2)) ℝ 0 ∧
      ¬ (⊥ : _root_.SimpleGraph (Fin 2)).IsVertexConnected 2 := by
  refine ⟨⟨fun _ _ ↦ 0, ⟨fun _ _ _ _ ↦ by simp [dotProduct], fun S hS ↦ ?_⟩⟩, ?_⟩
  · have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
    subst h0
    rw [linearIndependent_iff']
    intro s _ _ v _
    exact False.elim (Finset.notMem_empty v.val v.property)
  · intro hconn
    have hcard := hconn.add_one_le_card
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
    norm_cast at hcard

end PaperLib.SimpleGraph
