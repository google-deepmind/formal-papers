/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Support

/-!
# Asymptotic Enumeration of Unlabeled Simple Graphs

Unlabeled simple graphs on `Fin n` as isomorphism classes under `Equiv.Perm (Fin n)`,
Burnside's lemma, the Harary–Palmer asymptotic formula `u_n ~ 2 ^ n.choose 2 / n!`,
asymptotic rigidity (`almostAll_isRigid`, `almostAllUnlabeled_isRigid`), and the
labeled–unlabeled asymptotic density equivalence bridge:

1. **Graph isomorphism setoid & unlabeled graphs**: `isoSetoid`, `UnlabeledGraph`,
   `unlabeledGraphCount`, small-order values `n = 0, 1, 2`, permutation action
   `isoSetoid_iff_exists_perm_map`, and orbit–stabilizer lower bound
   `two_pow_choose_two_le_factorial_mul_unlabeledGraphCount`.
2. **Burnside's lemma & Harary–Palmer asymptotic**:
   `factorial_mul_unlabeledGraphCount_eq_sum_card_fix`, edge-orbit decomposition
   `edgeOrbitSetoid` and `edgeOrbitCount`, non-identity fixed-graph bound
   `choose_two_sub_edgeOrbitCount_ge`, tail vanishing `tendsto_sum_nonid_fix_div_two_pow`,
   `tendsto_unlabeledGraphCount_div`, and `isEquivalent_unlabeledGraphCount`.
3. **Graph rigidity & unlabeled asymptotic density one**: `IsRigid`, `almostAll_isRigid`,
   `unlabeledCount`, `AlmostAllUnlabeledIn`, `AlmostAllUnlabeled`, `liftUnlabeled`,
   `almostAllUnlabeled_isRigid`, and the equivalence bridge
   `almostAll_iff_almostAllUnlabeled` (plus `almostAllUnlabeled_connected`).
4. **Small-order and non-vacuity witnesses**: `unlabeledGraphCount_two`,
   `not_isRigid_top_fin_three`, `almostAllUnlabeled_true`, `not_almostAllUnlabeled_false`.

## Main declarations

- `SimpleGraph.isoSetoid`, `SimpleGraph.UnlabeledGraph`, `SimpleGraph.unlabeledGraphCount` and API
- `SimpleGraph.isoSetoid_iff_exists_perm_map`,
  `SimpleGraph.two_pow_choose_two_le_factorial_mul_unlabeledGraphCount`
- `SimpleGraph.factorial_mul_unlabeledGraphCount_eq_sum_card_fix`,
  `SimpleGraph.edgeOrbitSetoid`, `SimpleGraph.edgeOrbitCount`,
  `SimpleGraph.natCard_fix_perm_eq_two_pow_edgeOrbitCount`,
  `SimpleGraph.two_mul_edgeOrbitCount_le`, `SimpleGraph.choose_two_sub_edgeOrbitCount_ge`,
  `SimpleGraph.tendsto_sum_nonid_fix_div_two_pow`,
  `SimpleGraph.tendsto_unlabeledGraphCount_div`,
  `SimpleGraph.isEquivalent_unlabeledGraphCount`
- `SimpleGraph.IsRigid`, `SimpleGraph.Iso.isRigid_iff`, `SimpleGraph.almostAll_isRigid`
- `SimpleGraph.unlabeledCount`, `SimpleGraph.AlmostAllUnlabeledIn`,
  `SimpleGraph.AlmostAllUnlabeled`, `SimpleGraph.liftUnlabeled` and API
- `SimpleGraph.factorial_mul_unlabeledNonRigidCount_le`,
  `SimpleGraph.almostAllUnlabeled_isRigid`, `SimpleGraph.almostAll_iff_almostAllUnlabeled`,
  `SimpleGraph.almostAllUnlabeled_of_almostAll`, `SimpleGraph.almostAll_of_almostAllUnlabeled`,
  `SimpleGraph.almostAllUnlabeled_connected`
- `SimpleGraph.unlabeledGraphCount_two`, `SimpleGraph.not_isRigid_top_fin_three`,
  `SimpleGraph.almostAllUnlabeled_true`, `SimpleGraph.not_almostAllUnlabeled_false`

## References

* Johann A. Makowsky, Vsevolod Rakita, *On Weakly Distinguishing Graph Polynomials*,
  arXiv:1810.13300 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

open Filter Asymptotics
open scoped Topology Finset

/-! ### Graph Isomorphism Setoid and Unlabeled Graphs -/

/-- The graph isomorphism equivalence relation on `SimpleGraph V`, where `G` and `H` are
related iff `Nonempty (G ≃g H)`. -/
def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv :=
    ⟨fun _ ↦ ⟨Iso.refl⟩,
     fun ⟨e⟩ ↦ ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Definitional unfolding lemma for `SimpleGraph.isoSetoid`. -/
theorem isoSetoid_def (V : Type*) (G H : SimpleGraph V) :
    (isoSetoid V).r G H = Nonempty (G ≃g H) := rfl

/-- Two simple graphs on `V` are related under `isoSetoid V` iff they are isomorphic. -/
@[simp, grind =]
theorem isoSetoid_iff {V : Type*} (G H : SimpleGraph V) :
    (isoSetoid V).r G H ↔ Nonempty (G ≃g H) := Iff.rfl

/-- The type of unlabeled simple graphs on `n` vertices, defined as isomorphism classes of
`SimpleGraph (Fin n)`. -/
abbrev UnlabeledGraph (n : ℕ) : Type :=
  Quotient (isoSetoid (Fin n))

/-- Definitional unfolding lemma for `SimpleGraph.UnlabeledGraph`. -/
theorem unlabeledGraph_def (n : ℕ) :
    UnlabeledGraph n = Quotient (isoSetoid (Fin n)) := rfl

noncomputable instance instFintypeUnlabeledGraph (n : ℕ) : Fintype (UnlabeledGraph n) := by
  classical
  exact Quotient.fintype (isoSetoid (Fin n))

noncomputable instance instDecidableEqUnlabeledGraph (n : ℕ) :
    DecidableEq (UnlabeledGraph n) := by
  classical
  exact Quotient.decidableEq

instance instNonemptyUnlabeledGraph (n : ℕ) : Nonempty (UnlabeledGraph n) :=
  ⟨Quotient.mk (isoSetoid (Fin n)) ⊥⟩

instance instInhabitedUnlabeledGraph (n : ℕ) : Inhabited (UnlabeledGraph n) :=
  ⟨Quotient.mk (isoSetoid (Fin n)) ⊥⟩

/-- The number `u_n` of unlabeled simple graphs on `n` vertices. -/
noncomputable def unlabeledGraphCount (n : ℕ) : ℕ :=
  Nat.card (UnlabeledGraph n)

/-- Definitional unfolding lemma for `SimpleGraph.unlabeledGraphCount`. -/
theorem unlabeledGraphCount_def (n : ℕ) :
    unlabeledGraphCount n = Nat.card (UnlabeledGraph n) := rfl

/-- For every `n : ℕ`, there is at least one unlabeled simple graph on `n` vertices. -/
theorem unlabeledGraphCount_pos (n : ℕ) : 0 < unlabeledGraphCount n :=
  Nat.card_pos

private lemma unlabeledGraphCount_eq_one_of_subsingleton {n : ℕ}
    [Subsingleton (SimpleGraph (Fin n))] : unlabeledGraphCount n = 1 := by
  rw [unlabeledGraphCount_def]
  have : Subsingleton (UnlabeledGraph n) :=
    ⟨Quotient.ind₂ fun G H ↦ by rw [Subsingleton.elim G H]⟩
  exact Nat.card_unique

/-- There is a unique unlabeled simple graph on `0` vertices. -/
@[simp]
theorem unlabeledGraphCount_zero : unlabeledGraphCount 0 = 1 :=
  unlabeledGraphCount_eq_one_of_subsingleton

/-- There is a unique unlabeled simple graph on `1` vertex. -/
@[simp]
theorem unlabeledGraphCount_one : unlabeledGraphCount 1 = 1 :=
  unlabeledGraphCount_eq_one_of_subsingleton

private lemma simpleGraph_fin_two_eq_top_of_adj {G : SimpleGraph (Fin 2)} (h : G.Adj 0 1) :
    G = ⊤ := by
  ext u v
  fin_cases u <;> fin_cases v
  · simp
  · simp [h]
  · simp [h.symm]
  · simp

private lemma simpleGraph_fin_two_eq_bot_of_not_adj {G : SimpleGraph (Fin 2)} (h : ¬ G.Adj 0 1) :
    G = ⊥ := by
  ext u v
  fin_cases u <;> fin_cases v
  · simp
  · simp [h]
  · simp [show ¬ G.Adj 1 0 from fun h10 ↦ h ((G.adj_comm 1 0).mp h10)]
  · simp

/-- There are `2` unlabeled simple graphs on `2` vertices (the edgeless graph and `K₂`). -/
theorem unlabeledGraphCount_two : unlabeledGraphCount 2 = 2 := by
  rw [unlabeledGraphCount_def]
  let φ : UnlabeledGraph 2 ≃ Bool :=
    { toFun := Quotient.lift
        (fun G : SimpleGraph (Fin 2) ↦ by classical exact decide (G.Adj 0 1))
        fun G H ⟨e⟩ ↦ by
          classical
          have he : G.Adj 0 1 ↔ H.Adj 0 1 := by
            have h01 : H.Adj (e 0) (e 1) ↔ H.Adj 0 1 := by
              have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
              have hmem : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
              rcases hmem (e 0) with h0 | h0 <;> rcases hmem (e 1) with h1 | h1 <;>
                simp_all [H.adj_comm]
            exact e.map_rel_iff.symm.trans h01
          simp [he]
      invFun := fun b ↦
        if b then Quotient.mk (isoSetoid (Fin 2)) (⊤ : SimpleGraph (Fin 2))
        else Quotient.mk (isoSetoid (Fin 2)) (⊥ : SimpleGraph (Fin 2))
      left_inv := Quotient.ind fun G ↦ by
        classical
        dsimp only
        by_cases hG01 : G.Adj 0 1
        · simp only [Quotient.lift_mk, decide_eq_true_eq.mpr hG01, ↓reduceIte]
          rw [simpleGraph_fin_two_eq_top_of_adj hG01]
        · simp only [Quotient.lift_mk, decide_eq_false_iff_not.mpr hG01, Bool.false_eq_true,
            ↓reduceIte]
          rw [simpleGraph_fin_two_eq_bot_of_not_adj hG01]
      right_inv := fun b ↦ by
        classical
        cases b <;> simp [top_adj] }
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma map_perm_eq_iff {V : Type*} (G H : SimpleGraph V) (σ : Equiv.Perm V) :
    G.map σ.toEmbedding = H ↔ ∀ u v : V, G.Adj u v ↔ H.Adj (σ u) (σ v) := by
  constructor
  · rintro rfl u v
    exact (SimpleGraph.map_adj_apply (G := G) (f := σ.toEmbedding)).symm
  · intro h
    ext x y
    rw [SimpleGraph.map_adj]
    refine ⟨?_, fun hxy ↦ ⟨σ.symm x, σ.symm y, (h _ _).mpr (by simpa using hxy), ?_, ?_⟩⟩
    · rintro ⟨u', v', huv, rfl, rfl⟩
      exact (h u' v').mp huv
    all_goals simp

/-- Two simple graphs on `V` are isomorphic iff one is obtained from the other by permuting
vertices via some `σ : Equiv.Perm V`. -/
theorem isoSetoid_iff_exists_perm_map {V : Type*} (G H : SimpleGraph V) :
    (isoSetoid V).r G H ↔ ∃ σ : Equiv.Perm V, G.map σ.toEmbedding = H := by
  rw [isoSetoid_iff]
  refine ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv, (map_perm_eq_iff G H e.toEquiv).mpr fun _ _ ↦ e.map_rel_iff.symm⟩,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨Iso.map σ G⟩⟩

/-- Orbit–stabilizer counting lower bound: `2 ^ n.choose 2 ≤ n! * unlabeledGraphCount n`. -/
theorem two_pow_choose_two_le_factorial_mul_unlabeledGraphCount (n : ℕ) :
    2 ^ n.choose 2 ≤ n.factorial * unlabeledGraphCount n := by
  classical
  let f : Equiv.Perm (Fin n) × UnlabeledGraph n → SimpleGraph (Fin n) :=
    fun p ↦ p.2.out.map p.1.toEmbedding
  have hf_surj : Function.Surjective f := fun G ↦ by
    let C : UnlabeledGraph n := Quotient.mk (isoSetoid (Fin n)) G
    obtain ⟨σ, hσ⟩ := (isoSetoid_iff_exists_perm_map C.out G).mp
      (Quotient.exact (Quotient.out_eq C))
    exact ⟨(σ, C), hσ⟩
  calc 2 ^ n.choose 2 = Fintype.card (SimpleGraph (Fin n)) := (card_simpleGraph_fin n).symm
    _ ≤ Fintype.card (Equiv.Perm (Fin n) × UnlabeledGraph n) :=
        Fintype.card_le_of_surjective f hf_surj
    _ = n.factorial * unlabeledGraphCount n := by
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
          unlabeledGraphCount_def, Fintype.card_eq_nat_card]

/-! ### Burnside's Lemma, Edge-Orbit Bounds, and Harary–Palmer Asymptotic -/

@[instance_reducible]
private def permGraphMulAction (V : Type*) : MulAction (Equiv.Perm V) (SimpleGraph V) where
  smul σ G := G.map σ.toEmbedding
  one_smul G := (map_perm_eq_iff G G 1).mpr fun _ _ ↦ Iff.rfl
  mul_smul σ τ G := by
    change G.map (σ * τ).toEmbedding = (G.map τ.toEmbedding).map σ.toEmbedding
    rw [map_perm_eq_iff]
    intro u v
    have hτ : (G.map τ.toEmbedding).Adj (τ u) (τ v) ↔ G.Adj u v := SimpleGraph.map_adj_apply
    have hσ : ((G.map τ.toEmbedding).map σ.toEmbedding).Adj (σ (τ u)) (σ (τ v)) ↔
        (G.map τ.toEmbedding).Adj (τ u) (τ v) := SimpleGraph.map_adj_apply
    simpa [Equiv.Perm.mul_apply] using (hσ.trans hτ).symm

section Burnside

attribute [local instance] permGraphMulAction

/-- **Burnside's lemma on simple graphs**: `n! * unlabeledGraphCount n` equals the sum over all
permutations `σ : Equiv.Perm (Fin n)` of the number of labeled graphs fixed by `σ`. -/
theorem factorial_mul_unlabeledGraphCount_eq_sum_card_fix (n : ℕ) :
    n.factorial * unlabeledGraphCount n =
      ∑ σ : Equiv.Perm (Fin n),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (SimpleGraph (Fin n))
  have hquot : Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin n))
      (SimpleGraph (Fin n)))) = unlabeledGraphCount n := by
    rw [unlabeledGraphCount_def, ← Fintype.card_eq_nat_card]
    refine Fintype.card_congr
      { toFun := Quotient.lift (Quotient.mk (isoSetoid (Fin n))) fun G H h ↦ by
          obtain ⟨σ, hσ⟩ := MulAction.orbitRel_apply.mp h
          exact Quotient.sound
            ((isoSetoid (Fin n)).symm ((isoSetoid_iff_exists_perm_map H G).mpr ⟨σ, hσ⟩))
        invFun := Quotient.lift (Quotient.mk _) fun G H h ↦ by
          obtain ⟨σ, hσ⟩ := (isoSetoid_iff_exists_perm_map G H).mp h
          exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨σ⁻¹, by
            change H.map σ⁻¹.toEmbedding = G
            rw [← hσ, SimpleGraph.map_map]
            have hcomp : ((⇑σ⁻¹.toEmbedding : Fin n → Fin n) ∘ ⇑σ.toEmbedding) = id := by
              ext x; simp
            rw [hcomp, SimpleGraph.map_id]⟩)
        left_inv := Quotient.ind fun _ ↦ rfl
        right_inv := Quotient.ind fun _ ↦ rfl }
  have hsum : (∑ σ : Equiv.Perm (Fin n),
      Fintype.card (MulAction.fixedBy (SimpleGraph (Fin n)) σ)) =
      ∑ σ : Equiv.Perm (Fin n),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Fintype.card_eq_nat_card]
    rfl
  rw [← hsum, hburn, hquot, Fintype.card_perm, Fintype.card_fin, mul_comm]

end Burnside

/-- The equivalence relation on non-diagonal pairs `{e : Sym2 V // ¬ e.IsDiag}` generated by
repeated application of a permutation `σ : Equiv.Perm V`. -/
def edgeOrbitSetoid {V : Type*} (σ : Equiv.Perm V) : Setoid {e : Sym2 V // ¬ e.IsDiag} where
  r e₁ e₂ := ∃ k : ℤ, e₁.val.map (⇑(σ ^ k)) = e₂.val
  iseqv :=
    ⟨fun _ ↦ ⟨0, by simp⟩,
     fun ⟨k, hk⟩ ↦ ⟨-k, by
       rw [← hk, Sym2.map_map]
       have hcomp : ((σ ^ (-k) : Equiv.Perm V) : V → V) ∘ ((σ ^ k : Equiv.Perm V) : V → V) =
           id := by
         ext x
         change ((σ ^ (-k) * σ ^ k : Equiv.Perm V) x) = x
         rw [← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
       rw [hcomp, Sym2.map_id, id_eq]⟩,
     fun ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₂ + k₁, by
       rw [← h₂, ← h₁, Sym2.map_map]
       have hcomp : ((σ ^ k₂ : Equiv.Perm V) : V → V) ∘ ((σ ^ k₁ : Equiv.Perm V) : V → V) =
           ⇑(σ ^ (k₂ + k₁)) := by
         ext x
         change ((σ ^ k₂ * σ ^ k₁ : Equiv.Perm V) x) = (σ ^ (k₂ + k₁)) x
         rw [← zpow_add]
       rw [hcomp]⟩⟩

/-- Definitional unfolding lemma for `SimpleGraph.edgeOrbitSetoid`. -/
theorem edgeOrbitSetoid_def {V : Type*} (σ : Equiv.Perm V)
    (e₁ e₂ : {e : Sym2 V // ¬ e.IsDiag}) :
    (edgeOrbitSetoid σ).r e₁ e₂ = (∃ k : ℤ, e₁.val.map (⇑(σ ^ k)) = e₂.val) := rfl

/-- The number of edge orbits of `σ : Equiv.Perm V` on `{e : Sym2 V // ¬ e.IsDiag}`. -/
noncomputable def edgeOrbitCount {V : Type*} (σ : Equiv.Perm V) : ℕ :=
  Nat.card (Quotient (edgeOrbitSetoid σ))

/-- Definitional unfolding lemma for `SimpleGraph.edgeOrbitCount`. -/
theorem edgeOrbitCount_def {V : Type*} (σ : Equiv.Perm V) :
    edgeOrbitCount σ = Nat.card (Quotient (edgeOrbitSetoid σ)) := rfl

private lemma map_mem_edgeSet_perm_zpow {V : Type*} {G : SimpleGraph V} {σ : Equiv.Perm V}
    (hG : G.map σ.toEmbedding = G) (k : ℤ) (e : Sym2 V) :
    e.map (⇑(σ ^ k)) ∈ G.edgeSet ↔ e ∈ G.edgeSet := by
  have hpow : ∀ (τ : Equiv.Perm V), (∀ x : Sym2 V, x.map τ ∈ G.edgeSet ↔ x ∈ G.edgeSet) →
      ∀ m : ℕ, ∀ x : Sym2 V, x.map (⇑(τ ^ m)) ∈ G.edgeSet ↔ x ∈ G.edgeSet := fun τ hτ m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have hcomp : (⇑(τ ^ (m + 1)) : V → V) = ⇑τ ∘ ⇑(τ ^ m) := by
        ext v; rw [pow_succ', Equiv.Perm.mul_apply, Function.comp_apply]
      rw [hcomp, ← Sym2.map_map, hτ, ih]
  have h1 : ∀ x : Sym2 V, x.map σ ∈ G.edgeSet ↔ x ∈ G.edgeSet := fun x ↦ by
    induction x using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, Sym2.map_mk]
      exact ((map_perm_eq_iff G G σ).mp hG u v).symm
  cases k with
  | ofNat n => simpa using hpow σ h1 n e
  | negSucc n =>
    have hinv : ∀ x : Sym2 V, x.map (⇑σ⁻¹) ∈ G.edgeSet ↔ x ∈ G.edgeSet := fun x ↦ by
      have hcomp : (⇑σ : V → V) ∘ ⇑σ⁻¹ = id := by ext v; exact σ.apply_symm_apply v
      have := h1 (x.map (⇑σ⁻¹))
      rw [Sym2.map_map, hcomp, Sym2.map_id, id_eq] at this
      exact this.symm
    rw [zpow_negSucc]; simpa [← inv_pow] using hpow σ⁻¹ hinv (n + 1) e

/-- The number of simple graphs on a finite vertex type `V` fixed by `σ : Equiv.Perm V` equals
`2 ^ edgeOrbitCount σ`. -/
theorem natCard_fix_perm_eq_two_pow_edgeOrbitCount {V : Type*} [Finite V] (σ : Equiv.Perm V) :
    Nat.card {G : SimpleGraph V // G.map σ.toEmbedding = G} = 2 ^ edgeOrbitCount σ := by
  classical
  have := Fintype.ofFinite V
  let φ : {G : SimpleGraph V // G.map σ.toEmbedding = G} ≃
      (Quotient (edgeOrbitSetoid σ) → Bool) :=
    { toFun := fun G ↦ Quotient.lift
        (fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ decide (e.val ∈ G.val.edgeSet))
        fun e₁ e₂ ⟨k, hk⟩ ↦ by
          rw [decide_eq_decide, ← hk]
          exact (map_mem_edgeSet_perm_zpow G.property k e₁.val).symm
      invFun := fun f ↦
        ⟨{ Adj := fun u v ↦ ∃ h : u ≠ v,
             f (Quotient.mk (edgeOrbitSetoid σ) ⟨s(u, v), by simpa using h⟩) = true
           symm := ⟨fun u v ⟨h, hf⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hf⟩⟩
           loopless := ⟨fun u ⟨h, _⟩ ↦ h rfl⟩ },
         (map_perm_eq_iff _ _ σ).mpr fun u v ↦ by
           constructor
           · rintro ⟨huv, hf⟩
             refine ⟨σ.injective.ne huv, ?_⟩
             have hrel : (edgeOrbitSetoid σ).r
                 ⟨s(u, v), by simpa using huv⟩
                 ⟨s(σ u, σ v), by simpa using σ.injective.ne huv⟩ := ⟨1, by simp⟩
             rwa [← Quotient.sound hrel]
           · rintro ⟨hσuv, hf⟩
             have huv : u ≠ v := fun h ↦ hσuv (congrArg σ h)
             refine ⟨huv, ?_⟩
             have hrel : (edgeOrbitSetoid σ).r
                 ⟨s(u, v), by simpa using huv⟩
                 ⟨s(σ u, σ v), by simpa using hσuv⟩ := ⟨1, by simp⟩
             rwa [Quotient.sound hrel]⟩
      left_inv := fun G ↦ by
        apply Subtype.ext; ext u v
        exact ⟨fun ⟨_, hf⟩ ↦ by simpa using hf, fun huv ↦ ⟨huv.ne, by simpa using huv⟩⟩
      right_inv := fun f ↦ by
        ext q
        induction q using Quotient.inductionOn with
        | _ e =>
          rcases e with ⟨e, he⟩
          induction e using Sym2.ind with
          | _ u v => simp [show u ≠ v by simpa using he] }
  rw [Nat.card_congr φ, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, edgeOrbitCount_def]

/-- Every permutation `σ : Equiv.Perm V` has at most `(Fintype.card V).choose 2` edge orbits. -/
theorem edgeOrbitCount_le_choose_two {V : Type*} [Fintype V] (σ : Equiv.Perm V) :
    edgeOrbitCount σ ≤ (Fintype.card V).choose 2 := by
  classical
  rw [edgeOrbitCount_def, ← Sym2.card_subtype_not_diag, ← Fintype.card_eq_nat_card]
  exact Fintype.card_le_of_surjective _ Quotient.mk_surjective

/-- Edge-orbit counting inequality: `2 * edgeOrbitCount σ ≤ (Fintype.card V).choose 2 + s`,
where `s` is the number of non-diagonal pairs fixed by `σ`. -/
theorem two_mul_edgeOrbitCount_le {V : Type*} [Fintype V] (σ : Equiv.Perm V) :
    2 * edgeOrbitCount σ ≤
      (Fintype.card V).choose 2 +
        Nat.card {e : {e : Sym2 V // ¬ e.IsDiag} // e.val.map σ = e.val} := by
  classical
  let E := {e : Sym2 V // ¬ e.IsDiag}
  let O := Quotient (edgeOrbitSetoid σ)
  have hsum_fib : (Fintype.card V).choose 2 =
      ∑ o : O, Fintype.card {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} := by
    calc (Fintype.card V).choose 2 = Fintype.card E := Sym2.card_subtype_not_diag.symm
      _ = Fintype.card (Σ o : O, {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o}) :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (edgeOrbitSetoid σ))).symm
      _ = ∑ o : O, Fintype.card {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} :=
          Fintype.card_sigma
  let Ofix := Finset.univ.filter (fun o : O ↦ o.out.val.map σ = o.out.val)
  have hfix_le : #Ofix ≤ Nat.card {e : {e : Sym2 V // ¬ e.IsDiag} // e.val.map σ = e.val} := by
    rw [← Fintype.card_eq_nat_card, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun o ↦ ⟨o.val.out, (Finset.mem_filter.mp o.property).2⟩) fun o₁ o₂ h ↦ Subtype.ext ?_
    have hout : o₁.val.out = o₂.val.out :=
        congrArg (fun x : {e : E // e.val.map σ = e.val} ↦ x.val) h
    rw [← Quotient.out_eq o₁.val, ← Quotient.out_eq o₂.val, hout]
  have hbound : ∑ o : O, (if o ∈ Ofix then 1 else 2) ≤ (Fintype.card V).choose 2 := by
    rw [hsum_fib]
    refine Finset.sum_le_sum fun o _ ↦ ?_
    by_cases ho : o ∈ Ofix
    · have : Nonempty {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} :=
        ⟨⟨o.out, Quotient.out_eq o⟩⟩
      have h1 : 1 ≤ Fintype.card {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} :=
        Fintype.card_pos
      simp [ho, h1]
    · have hne : o.out.val.map σ ≠ o.out.val := by simpa [Ofix] using ho
      let e₁ : E := ⟨o.out.val.map σ, (Sym2.isDiag_map σ.injective).not.mpr o.out.property⟩
      have hrel : (edgeOrbitSetoid σ).r o.out e₁ := ⟨1, by simp [e₁]⟩
      have he₁ : Quotient.mk (edgeOrbitSetoid σ) e₁ = o :=
        (Quotient.sound hrel).symm.trans (Quotient.out_eq o)
      have h2 : 2 ≤ Fintype.card {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} :=
        Nat.succ_le_of_lt <| Fintype.one_lt_card_iff.mpr ⟨⟨o.out, Quotient.out_eq o⟩,
          ⟨e₁, he₁⟩, fun h ↦ hne <|
            congrArg (fun x : {e : E // Quotient.mk (edgeOrbitSetoid σ) e = o} ↦ x.val.val) h
              |>.symm⟩
      simp [ho, h2]
  have hsplit : ∑ o : O, (if o ∈ Ofix then 1 else 2) + #Ofix = 2 * Fintype.card O := by
    have hsum1 : ∑ o : O, (if o ∈ Ofix then 1 else 0) = #Ofix := by simp
    calc ∑ o : O, (if o ∈ Ofix then 1 else 2) + #Ofix
        = ∑ o : O, ((if o ∈ Ofix then 1 else 2) + (if o ∈ Ofix then 1 else 0)) := by
          rw [← hsum1, ← Finset.sum_add_distrib]
      _ = ∑ _o : O, 2 := Finset.sum_congr rfl fun o _ ↦ by by_cases ho : o ∈ Ofix <;> simp [ho]
      _ = 2 * Fintype.card O := by simp [Finset.sum_const, mul_comm]
  have hcardO : edgeOrbitCount σ = Fintype.card O := by
    rw [edgeOrbitCount_def, Nat.card_eq_fintype_card]
  omega

private lemma natCard_fixedEdge_le {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    Nat.card {e : {e : Sym2 V // ¬ e.IsDiag} // e.val.map σ = e.val} ≤
      (Fintype.card V - #σ.supportFinset).choose 2 + #σ.supportFinset / 2 := by
  classical
  let E := {e : Sym2 V // ¬ e.IsDiag}
  let FixE := Finset.univ.filter (fun e : E ↦ e.val.map σ = e.val)
  let S₁ := FixE.filter (fun e : E ↦ ∀ x ∈ e.val, σ x = x)
  let S₂ := FixE.filter (fun e : E ↦ ∃ x ∈ e.val, σ x ≠ x)
  have hsub : FixE ⊆ S₁ ∪ S₂ := fun e he ↦ by
    by_cases h : ∀ x ∈ e.val, σ x = x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h⟩)
    · push Not at h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h⟩)
  have hS₁ : #S₁ ≤ (Fintype.card V - #σ.supportFinset).choose 2 := by
    let F := {x : V // σ x = x}
    have hF : Fintype.card F = Fintype.card V - #σ.supportFinset := by
      have h1 : Fintype.card F = #(σ.supportFinsetᶜ) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_compl.mpr (by simpa using hx)⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, by simpa using Finset.mem_compl.mp hx⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, Finset.card_compl]
    let g : S₁ → {e : Sym2 F // ¬ e.IsDiag} := fun ⟨e, he⟩ ↦
      ⟨e.val.attachWith (Finset.mem_filter.mp he).2, fun hd ↦ e.property <| by
        have hmap := hd.map (f := Subtype.val)
        rwa [Sym2.attachWith_map_subtypeVal] at hmap⟩
    have hg_inj : Function.Injective g := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦
      Subtype.ext <| Subtype.ext <| by
        have hmap := congrArg (Sym2.map Subtype.val) (congrArg Subtype.val h)
        simpa [g] using hmap
    rw [← hF, ← Sym2.card_subtype_not_diag, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective g hg_inj
  have hS₂ : #S₂ ≤ #σ.supportFinset / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    let T (e : E) : Finset V := e.val.toFinset
    have hpair_swap : ∀ e ∈ S₂, ∀ u v : V, e.val = s(u, v) → σ u = v ∧ σ v = u := by
      intro e he u v heuv
      have hefix : e.val.map σ = e.val := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hmove : ∃ x ∈ e.val, σ x ≠ x := (Finset.mem_filter.mp he).2
      rcases Sym2.eq_iff.mp (by simpa [heuv] using hefix : s(σ u, σ v) = s(u, v)) with
        ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exfalso
        rcases hmove with ⟨x, hx, hnx⟩
        rw [heuv, Sym2.mem_iff] at hx
        rcases hx with rfl | rfl <;> contradiction
      · exact ⟨hu, hv⟩
    have hT_sub : S₂.biUnion T ⊆ σ.supportFinset := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨⟨e, he_diag⟩, he, hxe⟩
      rw [Sym2.mem_toFinset] at hxe
      induction e using Sym2.ind with
      | _ u v =>
        have hswap := hpair_swap ⟨s(u, v), he_diag⟩ he u v rfl
        have hne : u ≠ v := by simpa using he_diag
        rw [Sym2.mem_iff] at hxe
        rw [Equiv.Perm.mem_supportFinset_iff]
        rcases hxe with rfl | rfl
        · exact hswap.1.symm ▸ hne.symm
        · exact hswap.2.symm ▸ hne
    have hT_disj : (S₂ : Set E).PairwiseDisjoint T := by
      intro ⟨e₁, hd₁⟩ he₁ ⟨e₂, hd₂⟩ he₂ hne12
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Sym2.mem_toFinset] at hx₁ hx₂
      have heq_of : ∀ (e : E), e ∈ S₂ → x ∈ e.val → e.val = s(x, σ x) := fun e he hx ↦ by
        obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
        have huv' : e.val = s(u, v) := huv.symm
        have hsw := hpair_swap e he u v huv'
        rw [huv', Sym2.mem_iff] at hx
        rcases hx with rfl | rfl
        · rw [huv', hsw.1]
        · rw [huv', hsw.2, Sym2.eq_swap]
      exact hne12 (Subtype.ext ((heq_of ⟨e₁, hd₁⟩ he₁ hx₁).trans
        (heq_of ⟨e₂, hd₂⟩ he₂ hx₂).symm))
    calc #S₂ * 2 = ∑ _e ∈ S₂, 2 := by simp [Finset.sum_const]
      _ = ∑ e ∈ S₂, #(T e) := Finset.sum_congr rfl fun e _ ↦
          (Sym2.card_toFinset_of_not_isDiag e.val e.property).symm
      _ = #(S₂.biUnion T) := (Finset.card_biUnion hT_disj).symm
      _ ≤ #σ.supportFinset := Finset.card_le_card hT_sub
  rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hS₁ hS₂))

private lemma two_mul_choose_two_int (m : ℕ) :
    ((2 * m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · have h := Nat.choose_two_right m
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [h, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    zify [show 1 ≤ m by omega] at h2
    exact h2

/-- For any permutation `σ : Equiv.Perm V` on a finite vertex type, the deficit
`(Fintype.card V).choose 2 - edgeOrbitCount σ` is at least
`#σ.support * (Fintype.card V - 2) / 4`. -/
theorem choose_two_sub_edgeOrbitCount_ge {V : Type*} [Fintype V] [DecidableEq V]
    (σ : Equiv.Perm V) :
    #σ.supportFinset * (Fintype.card V - 2) / 4 ≤ (Fintype.card V).choose 2 - edgeOrbitCount σ := by
  by_cases hn2 : Fintype.card V < 2
  · simp [show Fintype.card V - 2 = 0 by omega]
  have hn2' : 2 ≤ Fintype.card V := by omega
  have hk_le : #σ.supportFinset ≤ Fintype.card V := by
      simpa using Finset.card_le_univ σ.supportFinset
  have horb_le : edgeOrbitCount σ ≤ (Fintype.card V).choose 2 := edgeOrbitCount_le_choose_two σ
  have htwo_orb := two_mul_edgeOrbitCount_le σ
  have hfix := natCard_fixedEdge_le σ
  have hfour_z : ((#σ.supportFinset * (Fintype.card V - 2) : ℕ) : ℤ) ≤
      ((4 * ((Fintype.card V).choose 2 - edgeOrbitCount σ) : ℕ) : ℤ) := by
    set n : ℕ := Fintype.card V
    set k : ℕ := #σ.supportFinset
    set s : ℕ := Nat.card {e : {e : Sym2 V // ¬ e.IsDiag} // e.val.map σ = e.val}
    have h4_nat : 2 * (n.choose 2 : ℤ) - 2 * (s : ℤ) ≤
        ((4 * (n.choose 2 - edgeOrbitCount σ) : ℕ) : ℤ) := by
      zify [horb_le]
      have h2o : 2 * (edgeOrbitCount σ : ℤ) ≤ (n.choose 2 : ℤ) + (s : ℤ) := by
        exact_mod_cast htwo_orb
      linarith
    have hs_z : 2 * (s : ℤ) ≤ ((2 * (n - k).choose 2 : ℕ) : ℤ) + (k : ℤ) := by
      have hdiv : 2 * (k / 2) ≤ k := by omega
      have : 2 * s ≤ 2 * (n - k).choose 2 + k := by omega
      exact_mod_cast this
    have hn_z := two_mul_choose_two_int n
    have hnk_z := two_mul_choose_two_int (n - k)
    have hnk_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by exact_mod_cast Int.ofNat_sub hk_le
    rw [hnk_cast] at hnk_z
    have halg : (k : ℤ) * ((n : ℤ) - 2) ≤
        (n : ℤ) * ((n : ℤ) - 1) - ((n : ℤ) - k) * ((n : ℤ) - k - 1) - (k : ℤ) := by
      have hquad : (0 : ℤ) ≤ (k : ℤ) * ((n : ℤ) - (k : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg k) (by exact_mod_cast Nat.zero_le (n - k))
      linarith [show (n : ℤ) * ((n : ℤ) - 1) - ((n : ℤ) - k) * ((n : ℤ) - k - 1) - (k : ℤ) =
        (k : ℤ) * ((n : ℤ) - 2) + (k : ℤ) * ((n : ℤ) - k) by ring]
    zify [hn2']
    push_cast at h4_nat hn_z hnk_z hs_z
    linarith
  have hfour : #σ.supportFinset * (Fintype.card V - 2) ≤
      4 * ((Fintype.card V).choose 2 - edgeOrbitCount σ) := by
    exact_mod_cast hfour_z
  exact Nat.div_le_of_le_mul (by omega)

private lemma card_filter_support_perm_le (n k : ℕ) :
    #(Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #σ.supportFinset = k) ≤ n ^ k := by
  classical
  let P := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ #σ.supportFinset = k
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : P ⊆ S.biUnion permsOfFinset := fun σ hσ ↦ Finset.mem_biUnion.mpr
    ⟨σ.supportFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (Finset.mem_filter.mp hσ).2⟩,
      mem_perms_of_finset_iff.mpr (by intro x hx; exact Equiv.Perm.mem_supportFinset_iff.mpr hx)⟩
  calc #P ≤ #(S.biUnion permsOfFinset) := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ S, #(permsOfFinset s) := Finset.card_biUnion_le
    _ = ∑ _s ∈ S, k.factorial := Finset.sum_congr rfl fun s hs ↦ by
        rw [card_perms_of_finset, (Finset.mem_powersetCard.mp hs).2]
    _ = n.choose k * k.factorial := by
        simp [S, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    _ ≤ n ^ k := Nat.descFactorial_le_pow n k

/-- The sum over all non-identity permutations `σ ≠ 1` of the number of labeled simple graphs on
`Fin n` fixed by `σ`, divided by `2 ^ n.choose 2`, tends to `0` as `n → ∞`. -/
theorem tendsto_sum_nonid_fix_div_two_pow :
    Tendsto
      (fun n ↦
        ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
          (2 : ℝ) ^ n.choose 2)
      atTop (nhds 0) := by
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) / (2 : ℝ) ^ ((n - 2) / 4)
  have hr4_le : ∀ n ≥ 5, r n ^ 4 ≤ 32 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := fun n hn ↦ by
    have h4 : n - 5 ≤ ((n - 2) / 4) * 4 := by omega
    have hpow : (2 : ℝ) ^ (n - 5) ≤ ((2 : ℝ) ^ ((n - 2) / 4)) ^ 4 := by
      rw [← pow_mul]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) h4
    have h2n : (2 : ℝ) ^ n = 32 * (2 : ℝ) ^ (n - 5) := by
      have : n = 5 + (n - 5) := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hpos5 : (0 : ℝ) < (2 : ℝ) ^ (n - 5) := by positivity
    calc r n ^ 4 = (n : ℝ) ^ 4 / ((2 : ℝ) ^ ((n - 2) / 4)) ^ 4 := by dsimp [r]; rw [div_pow]
      _ ≤ (n : ℝ) ^ 4 / (2 : ℝ) ^ (n - 5) := div_le_div_of_nonneg_left (by positivity) hpos5 hpow
      _ = 32 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n) := by rw [h2n]; field_simp [hpos5.ne']
  have hnr2_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) * r n ^ 2) atTop (nhds 0) := by
    have hlim6 : Tendsto (fun n : ℕ ↦ 32 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_div_two_pow 6).const_mul (32 : ℝ)
    rw [Metric.tendsto_atTop] at hlim6 ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlim6 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨max N₁ 5, fun n hn ↦ ?_⟩
    have hn5 : 5 ≤ n := le_of_max_le_right hn
    have hdist : 32 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n) < ε ^ 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ 32 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n))] using hN₁ n (le_of_max_le_left hn)
    have hsq_lt : ((n : ℝ) * r n ^ 2) ^ 2 < ε ^ 2 := by
      calc ((n : ℝ) * r n ^ 2) ^ 2 = (n : ℝ) ^ 2 * r n ^ 4 := by ring
        _ ≤ (n : ℝ) ^ 2 * (32 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n)) :=
            mul_le_mul_of_nonneg_left (hr4_le n hn5) (sq_nonneg _)
        _ = 32 * ((n : ℝ) ^ 6 / (2 : ℝ) ^ n) := by ring
        _ < ε ^ 2 := hdist
    have hnn : 0 ≤ (n : ℝ) * r n ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  have hr_le_one : ∀ᶠ n in atTop, r n ≤ 1 := by
    have hlim4 : Tendsto (fun n : ℕ ↦ 32 * ((n : ℝ) ^ 4 / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_div_two_pow 4).const_mul (32 : ℝ)
    filter_upwards [eventually_ge_atTop 5, hlim4.eventually (Iio_mem_nhds zero_lt_one)] with n hn h4
    have hr_nn : 0 ≤ r n := by dsimp [r]; positivity
    have hr4 : r n ^ 4 ≤ 1 ^ 4 := (hr4_le n hn).trans (by norm_num; exact h4.le)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num : (0 : ℝ) ≤ 1) hr4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnr2_tendsto
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 5, hr_le_one] with n _ hr1
  let E := Finset.univ.erase (1 : Equiv.Perm (Fin n))
  have hmaps : ∀ σ ∈ E, #σ.supportFinset ∈ Finset.Icc 2 n := fun σ hσ ↦ Finset.mem_Icc.mpr
    ⟨Equiv.Perm.two_le_card_supportFinset_of_ne_one (Finset.mem_erase.mp hσ).1,
      by simpa using Finset.card_le_univ σ.supportFinset⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.Icc 2 n)
    (g := fun σ : Equiv.Perm (Fin n) ↦ #σ.supportFinset)
    (f := fun σ : Equiv.Perm (Fin n) ↦
      (Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℝ) /
        (2 : ℝ) ^ n.choose 2) hmaps
  have hsum_le :
      ((∑ σ ∈ E, Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
        (2 : ℝ) ^ n.choose 2 ≤ ∑ k ∈ Finset.Icc 2 n, r n ^ k := by
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    rw [← hfib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hterm : ∀ σ ∈ E.filter (fun σ ↦ #σ.supportFinset = k),
        (Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℝ) /
          (2 : ℝ) ^ n.choose 2 ≤ 1 / ((2 : ℝ) ^ ((n - 2) / 4)) ^ k := fun σ hσ ↦ by
      have hsub_ge := choose_two_sub_edgeOrbitCount_ge σ
      rw [Fintype.card_fin, (Finset.mem_filter.mp hσ).2] at hsub_ge
      have hmul_div : k * ((n - 2) / 4) ≤ k * (n - 2) / 4 :=
        Nat.le_div_iff_mul_le (by norm_num) |>.mpr
          (by rw [mul_assoc]; exact Nat.mul_le_mul_left k (Nat.div_mul_le_self (n - 2) 4))
      have horb_le : edgeOrbitCount σ ≤ n.choose 2 := by simpa using edgeOrbitCount_le_choose_two σ
      have hexp : edgeOrbitCount σ + k * ((n - 2) / 4) ≤ n.choose 2 := by omega
      rw [natCard_fix_perm_eq_two_pow_edgeOrbitCount,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast show 2 ^ edgeOrbitCount σ * (2 ^ ((n - 2) / 4)) ^ k ≤ 2 ^ n.choose 2 by
        rw [← pow_mul, mul_comm ((n - 2) / 4) k, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) hexp
    have hcard_fib : #(E.filter (fun σ ↦ #σ.supportFinset = k)) ≤ n ^ k :=
      (Finset.card_le_card fun σ hσ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩).trans (card_filter_support_perm_le n k)
    calc ∑ σ ∈ E with #σ.supportFinset = k,
            (Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℝ) /
              (2 : ℝ) ^ n.choose 2
        ≤ ∑ _σ ∈ E.filter (fun σ ↦ #σ.supportFinset = k),
            1 / ((2 : ℝ) ^ ((n - 2) / 4)) ^ k := Finset.sum_le_sum hterm
      _ = (#(E.filter (fun σ ↦ #σ.supportFinset = k)) : ℝ) *
            (1 / ((2 : ℝ) ^ ((n - 2) / 4)) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ k * (1 / ((2 : ℝ) ^ ((n - 2) / 4)) ^ k) := by
          gcongr; exact_mod_cast hcard_fib
      _ = r n ^ k := by dsimp [r]; rw [div_pow]; ring
  calc ((∑ σ ∈ E, Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
        (2 : ℝ) ^ n.choose 2
      ≤ ∑ k ∈ Finset.Icc 2 n, r n ^ k := hsum_le
    _ ≤ ∑ _k ∈ Finset.Icc 2 n, r n ^ 2 := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_of_le_one (by dsimp [r]; positivity) hr1 (Finset.mem_Icc.mp hk).1
    _ = (#(Finset.Icc 2 n) : ℝ) * r n ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * r n ^ 2 := by
        gcongr
        exact_mod_cast (by rw [Nat.card_Icc]; omega : #(Finset.Icc 2 n) ≤ n)

/-- **Harary–Palmer asymptotic**: the ratio of unlabeled simple graphs `unlabeledGraphCount n` to
`2 ^ n.choose 2 / n!` tends to `1` as `n → ∞`. -/
theorem tendsto_unlabeledGraphCount_div :
    Tendsto
      (fun n ↦ (unlabeledGraphCount n : ℝ) / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)))
      atTop (nhds 1) := by
  have hcongr : ∀ n : ℕ,
      (unlabeledGraphCount n : ℝ) / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) =
        1 + ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
              Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
            (2 : ℝ) ^ n.choose 2 := fun n ↦ by
    have hburn_split : n.factorial * unlabeledGraphCount n =
        2 ^ n.choose 2 + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
      rw [factorial_mul_unlabeledGraphCount_eq_sum_card_fix,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n)))]
      congr 1
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun G ↦
        (map_perm_eq_iff G G 1).mpr fun _ _ ↦ Iff.rfl), natCard_simpleGraph, Fintype.card_fin]
    have hnat : (n.factorial : ℝ) * (unlabeledGraphCount n : ℝ) = (2 : ℝ) ^ n.choose 2 +
        ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) := by
      exact_mod_cast hburn_split
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2_ne : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
    field_simp [hn_fac, h2_ne]
    rw [mul_comm]
    exact hnat
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).add tendsto_sum_nonid_fix_div_two_pow).congr
    fun n ↦ (hcongr n).symm

/-- Asymptotic equivalence: `unlabeledGraphCount n ~ 2 ^ n.choose 2 / n!` as `n → ∞`. -/
theorem isEquivalent_unlabeledGraphCount :
    (fun n ↦ (unlabeledGraphCount n : ℝ)) ~[atTop]
      fun n ↦ (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr tendsto_unlabeledGraphCount_div
  filter_upwards with n
  have hn_fac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-! ### Graph Rigidity and Unlabeled Asymptotic Density One -/

/-- A simple graph `G` is rigid (asymmetric) if its only graph automorphism is the identity. -/
def IsRigid {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ e : G ≃g G, e = Iso.refl

/-- Definitional unfolding lemma for `SimpleGraph.IsRigid`. -/
theorem isRigid_def {V : Type*} (G : SimpleGraph V) :
    G.IsRigid = (∀ e : G ≃g G, e = Iso.refl) := rfl

/-- Characterization of `SimpleGraph.IsRigid` in terms of `G ≃g G`. -/
theorem isRigid_iff {V : Type*} (G : SimpleGraph V) :
    G.IsRigid ↔ ∀ e : G ≃g G, e = Iso.refl := Iff.rfl

/-- Graph rigidity is invariant under graph isomorphism. -/
theorem Iso.isRigid_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsRigid ↔ H.IsRigid := by
  refine ⟨fun hG ψ ↦ ?_, fun hH φ ↦ ?_⟩
  · have hcomp := hG ((e.symm.comp ψ).comp e)
    ext w
    simpa using congrArg e (DFunLike.congr_fun hcomp (e.symm w))
  · have hcomp := hH ((e.comp φ).comp e.symm)
    ext v
    simpa using congrArg e.symm (DFunLike.congr_fun hcomp (e v))

/-- Characterization of `SimpleGraph.IsRigid` via permutations fixing `G` under
`SimpleGraph.map`. -/
theorem isRigid_iff_forall_perm_map {V : Type*} (G : SimpleGraph V) :
    G.IsRigid ↔ ∀ σ : Equiv.Perm V, G.map σ.toEmbedding = G → σ = 1 := by
  refine ⟨fun hG σ hσ ↦ ?_, fun h G_aut ↦ ?_⟩
  · let e : G ≃g G :=
      { toEquiv := σ
        map_rel_iff' := fun {u v} ↦ ((map_perm_eq_iff G G σ).mp hσ u v).symm }
    ext v
    exact DFunLike.congr_fun (hG e) v
  · have hσ : G.map G_aut.toEquiv.toEmbedding = G :=
      (map_perm_eq_iff G G G_aut.toEquiv).mpr fun _ _ ↦ G_aut.map_rel_iff.symm
    ext v
    exact DFunLike.congr_fun (h G_aut.toEquiv hσ) v

private lemma card_nonRigid_le_sum_fix (n : ℕ) :
    labeledGraphCount (fun G ↦ ¬ G.IsRigid) n ≤
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
  classical
  let fixSet (σ : Equiv.Perm (Fin n)) : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ G.map σ.toEmbedding = G
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ ¬ G.IsRigid) ⊆
      (Finset.univ.erase (1 : Equiv.Perm (Fin n))).biUnion fixSet := by
    intro G hG
    have hnr := (Finset.mem_filter.mp hG).2
    rw [isRigid_iff_forall_perm_map] at hnr
    push Not at hnr
    obtain ⟨σ, hσ, hne⟩ := hnr
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  rw [labeledGraphCount_def, ← Fintype.card_eq_nat_card, Fintype.card_subtype]
  calc #(Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ ¬ G.IsRigid))
      ≤ #((Finset.univ.erase (1 : Equiv.Perm (Fin n))).biUnion fixSet) :=
        Finset.card_le_card hsub
    _ ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)), #(fixSet σ) := Finset.card_biUnion_le
    _ = ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]

/-- Almost all labeled simple graphs are rigid (have trivial automorphism group). -/
theorem almostAll_isRigid : AlmostAll (fun G ↦ G.IsRigid) := by
  refine almostAll_of_isLittleO_not <| (isLittleO_iff_tendsto' <| Eventually.of_forall fun n h ↦
    False.elim ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n.choose 2).ne' h)).mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_sum_nonid_fix_div_two_pow (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards with n
  gcongr
  exact card_nonRigid_le_sum_fix n

/-- The number of unlabeled simple graphs on `n` vertices satisfying a property `H`. -/
noncomputable def unlabeledCount (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) : ℕ :=
  Nat.card {C : UnlabeledGraph n // H C}

/-- Definitional unfolding lemma for `SimpleGraph.unlabeledCount`. -/
theorem unlabeledCount_def (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) :
    unlabeledCount H n = Nat.card {C : UnlabeledGraph n // H C} := rfl

/-- Pointwise equivalent properties on `UnlabeledGraph n` have equal unlabeled counts. -/
theorem unlabeledCount_congr {P Q : ∀ {n : ℕ}, UnlabeledGraph n → Prop} {n : ℕ}
    (h : ∀ C : UnlabeledGraph n, P C ↔ Q C) :
    unlabeledCount P n = unlabeledCount Q n :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

/-- Every unlabeled simple graph on `n` vertices satisfies `True`, giving
`unlabeledGraphCount n`. -/
@[simp]
theorem unlabeledCount_true (n : ℕ) :
    unlabeledCount (fun _ ↦ True) n = unlabeledGraphCount n := by
  rw [unlabeledCount_def, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial),
    unlabeledGraphCount_def]

/-- No unlabeled simple graph on `n` vertices satisfies `False`. -/
@[simp]
theorem unlabeledCount_false (n : ℕ) : unlabeledCount (fun _ ↦ False) n = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ x.property⟩)

/-- The number of unlabeled simple graphs on `n` vertices satisfying `H` is at most
`unlabeledGraphCount n`. -/
theorem unlabeledCount_le (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) :
    unlabeledCount H n ≤ unlabeledGraphCount n :=
  Nat.card_le_card_of_injective Subtype.val Subtype.coe_injective

/-- Monotonicity of `SimpleGraph.unlabeledCount` under pointwise implication on
`UnlabeledGraph n`. -/
theorem unlabeledCount_mono {P Q : ∀ {n : ℕ}, UnlabeledGraph n → Prop} {n : ℕ}
    (h : ∀ C : UnlabeledGraph n, P C → Q C) :
    unlabeledCount P n ≤ unlabeledCount Q n :=
  Nat.card_le_card_of_injective (fun C ↦ ⟨C.val, h C.val C.property⟩)
    fun _ _ hEq ↦ Subtype.ext (by simpa using hEq)

/-- Partition identity inside an unlabeled family `F`: splitting `F` by `H` and `¬ H` preserves
the unlabeled graph count. -/
theorem unlabeledCount_inter_add_sdiff (F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) :
    unlabeledCount (fun C ↦ F C ∧ H C) n + unlabeledCount (fun C ↦ F C ∧ ¬ H C) n =
      unlabeledCount F n := by
  classical
  rw [unlabeledCount_def, unlabeledCount_def, unlabeledCount_def]
  have e : {C : UnlabeledGraph n // F C ∧ H C} ⊕ {C : UnlabeledGraph n // F C ∧ ¬ H C} ≃
      {C : UnlabeledGraph n // F C} :=
    { toFun := Sum.elim (fun C ↦ ⟨C.val, C.property.1⟩) (fun C ↦ ⟨C.val, C.property.1⟩)
      invFun := fun C ↦ if hH : H C.val then Sum.inl ⟨C.val, C.property, hH⟩ else Sum.inr ⟨C.val,
          C.property, hH⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _, hH⟩ | ⟨_, _, hH⟩ <;> simp [hH]
      right_inv := fun ⟨C, _⟩ ↦ by by_cases hH : H C <;> simp [hH] }
  rw [← Nat.card_sum, Nat.card_congr e]

/-- Complement partition identity: the counts of unlabeled simple graphs on `n` vertices
satisfying `H` and `¬ H` sum to `unlabeledGraphCount n`. -/
theorem unlabeledCount_add_not (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) (n : ℕ) :
    unlabeledCount H n + unlabeledCount (fun C ↦ ¬ H C) n = unlabeledGraphCount n := by
  have h := unlabeledCount_inter_add_sdiff (fun _ ↦ True) H n
  rw [unlabeledCount_congr (P := fun C ↦ True ∧ H C) (Q := H)
      (fun _ ↦ ⟨And.right, fun hp ↦ ⟨trivial, hp⟩⟩),
    unlabeledCount_congr (P := fun C ↦ True ∧ ¬ H C) (Q := fun C ↦ ¬ H C)
      (fun _ ↦ ⟨And.right, fun hp ↦ ⟨trivial, hp⟩⟩),
    unlabeledCount_true] at h
  exact h

/-- Relative unlabeled asymptotic density one: almost all unlabeled simple graphs in `F` satisfy
`H` if `|F_n ∩ H_n| / |F_n| → 1` as `n → ∞`. -/
def AlmostAllUnlabeledIn (F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) : Prop :=
  Tendsto (fun n ↦ (unlabeledCount (fun C ↦ F C ∧ H C) n : ℝ) / (unlabeledCount F n : ℝ))
    atTop (nhds 1)

/-- Definitional unfolding lemma for `SimpleGraph.AlmostAllUnlabeledIn`. -/
theorem almostAllUnlabeledIn_def (F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) :
    AlmostAllUnlabeledIn F H =
      Tendsto
        (fun n ↦ (unlabeledCount (fun C ↦ F C ∧ H C) n : ℝ) / (unlabeledCount F n : ℝ))
        atTop (nhds 1) := rfl

/-- Characterization of `SimpleGraph.AlmostAllUnlabeledIn` as a limit of unlabeled count
ratios. -/
theorem almostAllUnlabeledIn_iff {F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop} :
    AlmostAllUnlabeledIn F H ↔
      Tendsto
        (fun n ↦ (unlabeledCount (fun C ↦ F C ∧ H C) n : ℝ) / (unlabeledCount F n : ℝ))
        atTop (nhds 1) := Iff.rfl

/-- If almost all unlabeled graphs in `F` satisfy `H`, then `F` is eventually nonempty. -/
theorem AlmostAllUnlabeledIn.eventually_pos {F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (h : AlmostAllUnlabeledIn F H) : ∀ᶠ n in atTop, 0 < unlabeledCount F n := by
  refine ((almostAllUnlabeledIn_iff.mp h).eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
  by_contra h0
  simp [Nat.eq_zero_of_not_pos h0] at hn

/-- Little-o criterion for `SimpleGraph.AlmostAllUnlabeledIn`: if `F` is eventually nonempty and
`|F_n \ H_n| = o(|F_n|)`, then almost all unlabeled graphs in `F` satisfy `H`. -/
theorem almostAllUnlabeledIn_of_isLittleO_sdiff {F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (hF : ∀ᶠ n in atTop, 0 < unlabeledCount F n)
    (ho : (fun n ↦ (unlabeledCount (fun C ↦ F C ∧ ¬ H C) n : ℝ)) =o[atTop]
      fun n ↦ (unlabeledCount F n : ℝ)) : AlmostAllUnlabeledIn F H := by
  rw [almostAllUnlabeledIn_iff]
  have hsub : Tendsto
      (fun n ↦ 1 - (unlabeledCount (fun C ↦ F C ∧ ¬ H C) n : ℝ) / (unlabeledCount F n : ℝ))
      atTop (nhds 1) := by simpa using tendsto_const_nhds.sub ho.tendsto_div_nhds_zero
  refine hsub.congr' (hF.mono fun n hn ↦ ?_)
  have hn' : (unlabeledCount F n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hadd : (unlabeledCount (fun C ↦ F C ∧ H C) n : ℝ) +
      (unlabeledCount (fun C ↦ F C ∧ ¬ H C) n : ℝ) = (unlabeledCount F n : ℝ) := by
    exact_mod_cast unlabeledCount_inter_add_sdiff F H n
  field_simp [hn']
  linarith

/-- Pointwise implication on an eventually nonempty unlabeled family `F` implies
`AlmostAllUnlabeledIn F H`. -/
theorem almostAllUnlabeledIn_of_imp {F H : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (hF : ∀ᶠ n in atTop, 0 < unlabeledCount F n)
    (h : ∀ {n : ℕ} (C : UnlabeledGraph n), F C → H C) : AlmostAllUnlabeledIn F H := by
  rw [almostAllUnlabeledIn_iff]
  refine tendsto_const_nhds.congr' (hF.mono fun n hn ↦ ?_)
  dsimp only
  have hn' : (unlabeledCount F n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [unlabeledCount_congr (P := fun C ↦ F C ∧ H C) (Q := F)
    (fun C ↦ ⟨And.left, fun hC ↦ ⟨hC, h C hC⟩⟩), div_self hn']

/-- Monotonicity of `SimpleGraph.AlmostAllUnlabeledIn` in the target property. -/
theorem almostAllUnlabeledIn_mono {F H₁ H₂ : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (h₁ : AlmostAllUnlabeledIn F H₁)
    (himp : ∀ {n : ℕ} (C : UnlabeledGraph n), F C → H₁ C → H₂ C) :
    AlmostAllUnlabeledIn F H₂ := by
  have hF := h₁.eventually_pos
  rw [almostAllUnlabeledIn_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (Eventually.of_forall fun n ↦ by
      gcongr; exact unlabeledCount_mono fun C hC ↦ ⟨hC.1, himp C hC.1 hC.2⟩)
    (hF.mono fun n hn ↦ by
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast unlabeledCount_mono fun C (hC : F C ∧ H₂ C) ↦ hC.1)

/-- Finite intersection closure for `SimpleGraph.AlmostAllUnlabeledIn`. -/
theorem almostAllUnlabeledIn_inter {F H₁ H₂ : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (h₁ : AlmostAllUnlabeledIn F H₁) (h₂ : AlmostAllUnlabeledIn F H₂) :
    AlmostAllUnlabeledIn F (fun C ↦ H₁ C ∧ H₂ C) := by
  have hF := h₁.eventually_pos
  rw [almostAllUnlabeledIn_iff] at h₁ h₂ ⊢
  have hlower : Tendsto
      (fun n ↦ (unlabeledCount (fun C ↦ F C ∧ H₁ C) n : ℝ) / (unlabeledCount F n : ℝ) +
        (unlabeledCount (fun C ↦ F C ∧ H₂ C) n : ℝ) / (unlabeledCount F n : ℝ) - 1)
      atTop (nhds (1 + 1 - 1)) := (h₁.add h₂).sub tendsto_const_nhds
  norm_num at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
    (hF.mono fun n hn ↦ ?_) (hF.mono fun n hn ↦ by
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast unlabeledCount_mono fun C (hC : F C ∧ (H₁ C ∧ H₂ C)) ↦ hC.1)
  classical
  have h1 := unlabeledCount_inter_add_sdiff F H₁ n
  have h2 := unlabeledCount_inter_add_sdiff F H₂ n
  have h12 := unlabeledCount_inter_add_sdiff F (fun C ↦ H₁ C ∧ H₂ C) n
  have hunion : unlabeledCount (fun C ↦ F C ∧ ¬ (H₁ C ∧ H₂ C)) n ≤
      unlabeledCount (fun C ↦ F C ∧ ¬ H₁ C) n + unlabeledCount (fun C ↦ F C ∧ ¬ H₂ C) n := by
    simp only [unlabeledCount_def, ← Fintype.card_eq_nat_card, Fintype.card_subtype]
    refine (Finset.card_le_card fun C hC ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hC ⊢
    by_cases hH₁ : H₁ C
    · exact Or.inr ⟨hC.1, fun hH₂ ↦ hC.2 ⟨hH₁, hH₂⟩⟩
    · exact Or.inl ⟨hC.1, hH₁⟩
  have hleR : (unlabeledCount (fun C ↦ F C ∧ H₁ C) n : ℝ) +
      (unlabeledCount (fun C ↦ F C ∧ H₂ C) n : ℝ) ≤
      (unlabeledCount (fun C ↦ F C ∧ (H₁ C ∧ H₂ C)) n : ℝ) + (unlabeledCount F n : ℝ) := by
    exact_mod_cast (by omega : unlabeledCount (fun C ↦ F C ∧ H₁ C) n +
      unlabeledCount (fun C ↦ F C ∧ H₂ C) n ≤
      unlabeledCount (fun C ↦ F C ∧ (H₁ C ∧ H₂ C)) n + unlabeledCount F n)
  have hcF : (0 : ℝ) < (unlabeledCount F n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : (unlabeledCount (fun C ↦ F C ∧ H₁ C) n : ℝ) +
      (unlabeledCount (fun C ↦ F C ∧ H₂ C) n : ℝ) - (unlabeledCount F n : ℝ) ≤
      (unlabeledCount (fun C ↦ F C ∧ (H₁ C ∧ H₂ C)) n : ℝ)) hcF.le
  simpa [add_div, sub_div, div_self hcF.ne'] using hdiv

/-- Global unlabeled asymptotic density one: almost all unlabeled simple graphs satisfy `H` if
`unlabeledCount H n / unlabeledGraphCount n → 1` as `n → ∞`. -/
def AlmostAllUnlabeled (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) : Prop :=
  AlmostAllUnlabeledIn (fun _ ↦ True) H

/-- Definitional unfolding lemma for `SimpleGraph.AlmostAllUnlabeled`. -/
theorem almostAllUnlabeled_def (H : ∀ {n : ℕ}, UnlabeledGraph n → Prop) :
    AlmostAllUnlabeled H = AlmostAllUnlabeledIn (fun _ ↦ True) H := rfl

/-- Characterization of `SimpleGraph.AlmostAllUnlabeled` via the ratio
`unlabeledCount H n / unlabeledGraphCount n`. -/
theorem almostAllUnlabeled_iff {H : ∀ {n : ℕ}, UnlabeledGraph n → Prop} :
    AlmostAllUnlabeled H ↔
      Tendsto (fun n ↦ (unlabeledCount H n : ℝ) / (unlabeledGraphCount n : ℝ))
        atTop (nhds 1) := by
  rw [almostAllUnlabeled_def, almostAllUnlabeledIn_iff]
  refine tendsto_congr fun n ↦ ?_
  rw [unlabeledCount_congr (Q := H) (fun _ ↦ ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩),
    unlabeledCount_true]

/-- Little-o criterion for `SimpleGraph.AlmostAllUnlabeled`: if `unlabeledCount (¬ H) n` is
`o(unlabeledGraphCount n)`, then almost all unlabeled simple graphs satisfy `H`. -/
theorem almostAllUnlabeled_of_isLittleO_not {H : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (ho : (fun n ↦ (unlabeledCount (fun C ↦ ¬ H C) n : ℝ)) =o[atTop]
      fun n ↦ (unlabeledGraphCount n : ℝ)) : AlmostAllUnlabeled H := by
  refine almostAllUnlabeledIn_of_isLittleO_sdiff
    (Eventually.of_forall fun n ↦ by rw [unlabeledCount_true]; exact unlabeledGraphCount_pos n) ?_
  refine ho.congr (fun n ↦ ?_) (fun n ↦ by rw [unlabeledCount_true])
  congr 1
  exact unlabeledCount_congr (Q := fun C ↦ True ∧ ¬ H C)
    fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩

/-- Monotonicity of `SimpleGraph.AlmostAllUnlabeled` under pointwise implication. -/
theorem almostAllUnlabeled_mono {H₁ H₂ : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (h₁ : AlmostAllUnlabeled H₁)
    (himp : ∀ {n : ℕ} (C : UnlabeledGraph n), H₁ C → H₂ C) :
    AlmostAllUnlabeled H₂ :=
  almostAllUnlabeledIn_mono h₁ fun C _ hC ↦ himp C hC

/-- Finite intersection closure for `SimpleGraph.AlmostAllUnlabeled`. -/
theorem almostAllUnlabeled_inter {H₁ H₂ : ∀ {n : ℕ}, UnlabeledGraph n → Prop}
    (h₁ : AlmostAllUnlabeled H₁) (h₂ : AlmostAllUnlabeled H₂) :
    AlmostAllUnlabeled (fun C ↦ H₁ C ∧ H₂ C) :=
  almostAllUnlabeledIn_inter h₁ h₂

/-- Non-vacuity witness: almost all unlabeled simple graphs satisfy `True`. -/
theorem almostAllUnlabeled_true : AlmostAllUnlabeled (fun _ ↦ True) :=
  almostAllUnlabeledIn_of_imp
    (Eventually.of_forall fun n ↦ by rw [unlabeledCount_true]; exact unlabeledGraphCount_pos n)
    fun _ _ ↦ trivial

/-- Non-tautology witness: it is not true that almost all unlabeled simple graphs satisfy
`False`. -/
theorem not_almostAllUnlabeled_false : ¬ AlmostAllUnlabeled (fun _ ↦ False) := by
  rw [almostAllUnlabeled_iff]
  intro h
  have h0 : Tendsto (fun n : ℕ ↦
      (unlabeledCount (fun _ ↦ False) n : ℝ) / (unlabeledGraphCount n : ℝ)) atTop (nhds 0) := by
    simp [unlabeledCount_false]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h h0
  norm_num at h10

/-- Lift of a labeled simple-graph property `P` to isomorphism classes `UnlabeledGraph n` by
existential witnessing. -/
def liftUnlabeled (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) {n : ℕ}
    (C : UnlabeledGraph n) : Prop :=
  ∃ G, Quotient.mk (isoSetoid (Fin n)) G = C ∧ P G

/-- Definitional unfolding lemma for `SimpleGraph.liftUnlabeled`. -/
theorem liftUnlabeled_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) {n : ℕ}
    (C : UnlabeledGraph n) :
    liftUnlabeled P C = (∃ G, Quotient.mk (isoSetoid (Fin n)) G = C ∧ P G) := rfl

/-- On an isomorphism-invariant property `P`, `liftUnlabeled P` evaluated at the isomorphism class
of `G` is equivalent to `P G`. -/
theorem liftUnlabeled_mk {n : ℕ} {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H)) (G : SimpleGraph (Fin n)) :
    liftUnlabeled P (Quotient.mk (isoSetoid (Fin n)) G) ↔ P G := by
  refine ⟨fun ⟨G', hG', hPG'⟩ ↦ ?_, fun hPG ↦ ⟨G, rfl, hPG⟩⟩
  obtain ⟨e⟩ := (isoSetoid_iff G' G).mp (Quotient.exact hG')
  exact (hP e).mp hPG'

/-- Pointwise equivalence of `P` and `Q` on `Fin n` implies pointwise equivalence of their lifts
to `UnlabeledGraph n`. -/
theorem liftUnlabeled_congr {n : ℕ} {P Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h : ∀ G : SimpleGraph (Fin n), P G ↔ Q G) (C : UnlabeledGraph n) :
    liftUnlabeled P C ↔ liftUnlabeled Q C :=
  ⟨fun ⟨G, hG, hPG⟩ ↦ ⟨G, hG, (h G).mp hPG⟩, fun ⟨G, hG, hQG⟩ ↦ ⟨G, hG, (h G).mpr hQG⟩⟩

/-- Lifting `True` produces the universal predicate on `UnlabeledGraph n`. -/
@[simp]
theorem liftUnlabeled_true {n : ℕ} (C : UnlabeledGraph n) :
    liftUnlabeled (fun _ ↦ True) C ↔ True := by
  refine iff_true_intro ?_
  induction C using Quotient.inductionOn with
  | _ G => exact ⟨G, rfl, trivial⟩

/-- Lifting `False` produces the empty predicate on `UnlabeledGraph n`. -/
@[simp]
theorem liftUnlabeled_false {n : ℕ} (C : UnlabeledGraph n) :
    liftUnlabeled (fun _ ↦ False) C ↔ False :=
  ⟨fun ⟨_, _, h⟩ ↦ h, False.elim⟩

/-- Lifting commutes with negation for isomorphism-invariant graph properties. -/
theorem liftUnlabeled_not {n : ℕ} {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H)) (C : UnlabeledGraph n) :
    liftUnlabeled (fun G ↦ ¬ P G) C ↔ ¬ liftUnlabeled P C := by
  induction C using Quotient.inductionOn with
  | _ G => rw [liftUnlabeled_mk (fun e ↦ not_congr (hP e)), liftUnlabeled_mk hP]

/-- Lifting commutes with conjunction when the first conjunct is isomorphism-invariant. -/
theorem liftUnlabeled_and {n : ℕ} {P Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H)) (C : UnlabeledGraph n) :
    liftUnlabeled (fun G ↦ P G ∧ Q G) C ↔ liftUnlabeled P C ∧ liftUnlabeled Q C := by
  refine ⟨fun ⟨G, hG, hp, hq⟩ ↦ ⟨⟨G, hG, hp⟩, ⟨G, hG, hq⟩⟩, fun ⟨⟨G₁, hG₁, hp⟩, ⟨G₂, hG₂, hq⟩⟩ ↦ ?_⟩
  obtain ⟨e⟩ := (isoSetoid_iff G₁ G₂).mp (Quotient.exact (hG₁.trans hG₂.symm))
  exact ⟨G₂, hG₂, (hP e).mp hp, hq⟩

section Bridge

@[instance_reducible]
private def subtypePermMulAction {n : ℕ} (R : SimpleGraph (Fin n) → Prop)
    (hR : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (R G ↔ R H)) :
    MulAction (Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n) // R G} where
  smul σ G := ⟨G.val.map σ.toEmbedding, (hR (Iso.map σ G.val)).mp G.property⟩
  one_smul G := Subtype.ext ((map_perm_eq_iff G.val G.val 1).mpr fun _ _ ↦ Iff.rfl)
  mul_smul σ τ G := Subtype.ext <| by
    change G.val.map (σ * τ).toEmbedding = (G.val.map τ.toEmbedding).map σ.toEmbedding
    rw [map_perm_eq_iff]
    intro u v
    have hτ : (G.val.map τ.toEmbedding).Adj (τ u) (τ v) ↔ G.val.Adj u v := SimpleGraph.map_adj_apply
    have hσ : ((G.val.map τ.toEmbedding).map σ.toEmbedding).Adj (σ (τ u)) (σ (τ v)) ↔
        (G.val.map τ.toEmbedding).Adj (τ u) (τ v) := SimpleGraph.map_adj_apply
    simpa [Equiv.Perm.mul_apply] using (hσ.trans hτ).symm

private lemma unlabeledGraph_out_eq {n : ℕ} (C : UnlabeledGraph n) :
    Quotient.mk (isoSetoid (Fin n)) C.out = C :=
  Quotient.out_eq (C : Quotient (isoSetoid (Fin n)))

private noncomputable def orbitQuotientEquivSubtype {n : ℕ}
    (R : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop)
    (hR : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (R G ↔ R H)) :
    Quotient (@MulAction.orbitRel (Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n) // R G} _
        (subtypePermMulAction (@R n) hR)) ≃
      {C : UnlabeledGraph n // liftUnlabeled R C} :=
  let act := subtypePermMulAction (@R n) hR
  { toFun := Quotient.lift
      (fun G : {G : SimpleGraph (Fin n) // R G} ↦
        ⟨Quotient.mk (isoSetoid (Fin n)) G.val, (liftUnlabeled_mk hR G.val).mpr G.property⟩)
      fun G₁ G₂ h ↦ Subtype.ext <| by
        obtain ⟨σ, hσ⟩ := (@MulAction.orbitRel_apply _ _ _ act _ _).mp h
        have hmap : G₂.val.map σ.toEmbedding = G₁.val := congrArg Subtype.val hσ
        exact Quotient.sound
          ((isoSetoid (Fin n)).symm ((isoSetoid_iff_exists_perm_map G₂.val G₁.val).mpr ⟨σ, hmap⟩))
    invFun := fun C ↦ Quotient.mk (@MulAction.orbitRel _ _ _ act)
      ⟨C.val.out, (liftUnlabeled_mk hR C.val.out).mp
          (by rw [unlabeledGraph_out_eq]; exact C.property)⟩
    left_inv := Quotient.ind fun G ↦ by
      refine Quotient.sound ?_
      change (@MulAction.orbitRel (Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n) // R G} _ act).r
        ⟨(Quotient.mk (isoSetoid (Fin n)) G.val).out, _⟩ G
      obtain ⟨σ, hσ⟩ := (isoSetoid_iff_exists_perm_map G.val
        (Quotient.mk (isoSetoid (Fin n)) G.val).out).mp
        ((isoSetoid (Fin n)).symm
          (Quotient.exact (Quotient.out_eq (Quotient.mk (isoSetoid (Fin n)) G.val))))
      exact (@MulAction.orbitRel_apply _ _ _ act _ _).mpr ⟨σ, Subtype.ext hσ⟩
    right_inv := fun C ↦ Subtype.ext (unlabeledGraph_out_eq C.val) }

/-- Non-rigid unlabeled graph bound:
`n! * |NR(n)| ≤ 2 * ∑_{σ ≠ 1} |Fix(σ)|`, where `NR(n)` is the set of non-rigid unlabeled graphs
on `Fin n`. -/
theorem factorial_mul_unlabeledNonRigidCount_le (n : ℕ) :
    n.factorial *
        unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n ≤
      2 * ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
  classical
  let R : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop := fun G ↦ ¬ G.IsRigid
  have hR_iso : ∀ {m : ℕ} {G H : SimpleGraph (Fin m)}, G ≃g H → (R G ↔ R H) := fun e ↦
    not_congr e.isRigid_iff
  let X := {G : SimpleGraph (Fin n) // R G}
  let act := subtypePermMulAction (@R n) hR_iso
  have hburn := @MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) X _ act inferInstance (fun _ ↦ Fintype.ofFinite _) (Fintype.ofFinite _)
  simp_rw [Fintype.card_eq_nat_card] at hburn
  have hquot_card : Nat.card (Quotient (@MulAction.orbitRel (Equiv.Perm (Fin n)) X _ act)) =
      unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n := by
    rw [unlabeledCount_def]
    exact (Nat.card_congr (orbitQuotientEquivSubtype R hR_iso)).trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun C ↦ liftUnlabeled_not
        (fun e ↦ e.isRigid_iff) C))
  have h1_fix : Nat.card (@MulAction.fixedBy (Equiv.Perm (Fin n)) X _ act 1) ≤
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} := by
    have hcard_x : Nat.card (@MulAction.fixedBy (Equiv.Perm (Fin n)) X _ act 1) =
        labeledGraphCount R n := by
      rw [labeledGraphCount_def]
      exact Nat.card_congr
        { toFun := fun G ↦ G.val
          invFun := fun G ↦ ⟨G, @MulAction.one_smul (Equiv.Perm (Fin n)) X _ act G⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcard_x]
    exact card_nonRigid_le_sum_fix n
  have hother : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card (@MulAction.fixedBy (Equiv.Perm (Fin n)) X _ act σ) ≤
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
        Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} :=
    Finset.sum_le_sum fun σ _ ↦
      Nat.card_le_card_of_injective (fun G ↦ ⟨G.val.val, congrArg Subtype.val G.property⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun x : {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} ↦ x.val) h))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin n))),
    hquot_card, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin, mul_comm] at hburn
  omega

private lemma tendsto_div_unlabeled_iff_div_asymptotic (f : ℕ → ℝ) :
    Tendsto (fun n ↦ f n / (unlabeledGraphCount n : ℝ)) atTop (nhds 0) ↔
      Tendsto (fun n ↦ f n / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))) atTop (nhds 0) := by
  constructor
  · intro hf
    refine (by simpa using hf.mul tendsto_unlabeledGraphCount_div :
      Tendsto (fun n ↦ (f n / (unlabeledGraphCount n : ℝ)) *
        ((unlabeledGraphCount n : ℝ) / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))))
        atTop (nhds 0)).congr fun n ↦ ?_
    have hu_ne : (unlabeledGraphCount n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (unlabeledGraphCount_pos n).ne'
    field_simp [hu_ne]
  · intro hf
    have hinv : Tendsto
        (fun n ↦ ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) / (unlabeledGraphCount n : ℝ))
        atTop (nhds 1) := by
      have h := tendsto_unlabeledGraphCount_div.inv₀ one_ne_zero
      rw [inv_one] at h
      exact h.congr fun n ↦ inv_div _ _
    refine (by simpa using hf.mul hinv :
      Tendsto (fun n ↦ (f n / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))) *
        (((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ)) / (unlabeledGraphCount n : ℝ)))
        atTop (nhds 0)).congr fun n ↦ ?_
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hden_ne : (2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ) ≠ 0 :=
      div_ne_zero (by positivity) hn_fac
    field_simp [hden_ne]

/-- Almost all unlabeled simple graphs are rigid (have trivial automorphism group). -/
theorem almostAllUnlabeled_isRigid :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦ G.IsRigid)) := by
  let nrCount : ℕ → ℝ := fun n ↦
    (unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n : ℝ)
  have hnr_div : Tendsto
      (fun n ↦ nrCount n / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))) atTop (nhds 0) := by
    have hupper : Tendsto (fun n ↦ 2 *
        (((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
          (2 : ℝ) ^ n.choose 2)) atTop (nhds 0) := by
      simpa using tendsto_sum_nonid_fix_div_two_pow.const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards with n
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2_ne : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
    have hnat : (n.factorial : ℝ) * nrCount n ≤ 2 *
        ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
          Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) := by
      dsimp [nrCount]
      exact_mod_cast factorial_mul_unlabeledNonRigidCount_le n
    calc nrCount n / ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))
        = (n.factorial : ℝ) * nrCount n / (2 : ℝ) ^ n.choose 2 := by field_simp [hn_fac, h2_ne]
      _ ≤ (2 * ((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ)) /
            (2 : ℝ) ^ n.choose 2 := div_le_div_of_nonneg_right hnat (by positivity)
      _ = 2 * (((∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
            Nat.card {G : SimpleGraph (Fin n) // G.map σ.toEmbedding = G} : ℕ) : ℝ) /
            (2 : ℝ) ^ n.choose 2) := mul_div_assoc _ _ _
  have hnr_u := (tendsto_div_unlabeled_iff_div_asymptotic nrCount).mpr hnr_div
  refine almostAllUnlabeled_of_isLittleO_not <| (isLittleO_iff_tendsto' <|
    Eventually.of_forall fun n h ↦ False.elim <|
      (Nat.cast_pos.mpr (unlabeledGraphCount_pos n) : (0 : ℝ) < _).ne' h).mpr hnr_u

private lemma labeledGraphCount_eq_factorial_mul_unlabeledCount_of_isRigid {n : ℕ}
    {Q : ∀ {m : ℕ}, SimpleGraph (Fin m) → Prop}
    (hQ_iso : ∀ {G H : SimpleGraph (Fin n)}, G ≃g H → (Q G ↔ Q H))
    (hQ_rig : ∀ G : SimpleGraph (Fin n), Q G → G.IsRigid) :
    labeledGraphCount Q n = n.factorial * unlabeledCount (liftUnlabeled Q) n := by
  classical
  let Y := {G : SimpleGraph (Fin n) // Q G}
  let act := subtypePermMulAction (@Q n) hQ_iso
  have hstab : ∀ G : Y, @MulAction.stabilizer (Equiv.Perm (Fin n)) Y _ act G = ⊥ := fun G ↦ by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [@MulAction.mem_stabilizer_iff _ _ _ act] at hσ
    exact (isRigid_iff_forall_perm_map G.val).mp (hQ_rig G.val G.property) σ
        (congrArg Subtype.val hσ)
  have heq_prod := @MulAction.selfEquivOrbitsQuotientProd (Equiv.Perm (Fin n)) Y _ act hstab
  rw [labeledGraphCount_def, unlabeledCount_def, Nat.card_congr heq_prod, Nat.card_prod,
    Nat.card_congr (orbitQuotientEquivSubtype Q hQ_iso),
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin,
    mul_comm]

private lemma tendsto_one_sub_div_zero_iff {a b t : ℕ → ℝ}
    (hadd : ∀ n, a n + b n = t n) (ht : ∀ n, t n ≠ 0) :
    Tendsto (fun n ↦ a n / t n) atTop (nhds 1) ↔
      Tendsto (fun n ↦ b n / t n) atTop (nhds 0) := by
  have hba : ∀ n, 1 - a n / t n = b n / t n := fun n ↦ by
    field_simp [ht n]; linarith [hadd n]
  have hab : ∀ n, 1 - b n / t n = a n / t n := fun n ↦ by
    field_simp [ht n]; linarith [hadd n]
  exact ⟨fun ha ↦ by simpa using (ha.const_sub 1).congr hba,
    fun hb ↦ by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hb).congr hab⟩

private lemma tendsto_zero_iff_of_le_add {x y z : ℕ → ℝ}
    (hx : ∀ n, 0 ≤ x n) (hxy : ∀ n, x n ≤ y n) (hyz : ∀ n, y n ≤ x n + z n)
    (hz : Tendsto z atTop (nhds 0)) :
    Tendsto x atTop (nhds 0) ↔ Tendsto y atTop (nhds 0) :=
  ⟨fun hx0 ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hx0.add hz) (Eventually.of_forall fun n ↦ (hx n).trans (hxy n))
      (Eventually.of_forall hyz),
   fun hy0 ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy0
      (Eventually.of_forall hx) (Eventually.of_forall hxy)⟩

/-- **Labeled–unlabeled asymptotic equivalence bridge**: for any isomorphism-invariant graph
property `P`, almost all labeled simple graphs satisfy `P` iff almost all unlabeled simple graphs
satisfy `liftUnlabeled P`. -/
theorem almostAll_iff_almostAllUnlabeled
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H)) :
    AlmostAll P ↔ AlmostAllUnlabeled (liftUnlabeled P) := by
  let Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop := fun G ↦ G.IsRigid ∧ ¬ P G
  have hQ_iso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (Q G ↔ Q H) := fun e ↦
    and_congr e.isRigid_iff (not_congr (hP e))
  let a : ℕ → ℝ := fun n ↦ (labeledGraphCount (fun G ↦ ¬ P G) n : ℝ) / (2 : ℝ) ^ n.choose 2
  let b : ℕ → ℝ := fun n ↦ (labeledGraphCount Q n : ℝ) / (2 : ℝ) ^ n.choose 2
  let c : ℕ → ℝ := fun n ↦ (unlabeledCount (fun C ↦ ¬ liftUnlabeled P C) n : ℝ) /
    ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))
  let d : ℕ → ℝ := fun n ↦ (unlabeledCount (liftUnlabeled Q) n : ℝ) /
    ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))
  let u : ℕ → ℝ := fun n ↦
    (unlabeledCount (fun C ↦ ¬ liftUnlabeled P C) n : ℝ) / (unlabeledGraphCount n : ℝ)
  have hb_eq_d : b = d := funext fun n ↦ by
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2_ne : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
    have hnat : (labeledGraphCount Q n : ℝ) =
        (n.factorial : ℝ) * (unlabeledCount (liftUnlabeled Q) n : ℝ) := by
      exact_mod_cast labeledGraphCount_eq_factorial_mul_unlabeledCount_of_isRigid hQ_iso
        fun _ hG ↦ hG.1
    dsimp [b, d]; rw [hnat]; field_simp [hn_fac, h2_ne]
  have hnr_lab : Tendsto
      (fun n ↦ (labeledGraphCount (fun G ↦ ¬ G.IsRigid) n : ℝ) / (2 : ℝ) ^ n.choose 2)
      atTop (nhds 0) :=
    (tendsto_one_sub_div_zero_iff
      (fun n ↦ by exact_mod_cast labeledGraphCount_add_not (fun G ↦ G.IsRigid) n)
      (fun n ↦ by positivity)).mp (almostAll_iff.mp almostAll_isRigid)
  have hnr_unlab : Tendsto
      (fun n ↦ (unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n : ℝ) /
        ((2 : ℝ) ^ n.choose 2 / (n.factorial : ℝ))) atTop (nhds 0) :=
    (tendsto_div_unlabeled_iff_div_asymptotic fun n ↦
        (unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n : ℝ)).mp <|
      (tendsto_one_sub_div_zero_iff
        (fun n ↦ by exact_mod_cast unlabeledCount_add_not (liftUnlabeled (fun G ↦ G.IsRigid)) n)
        (fun n ↦ Nat.cast_ne_zero.mpr (unlabeledGraphCount_pos n).ne')).mp
        (almostAllUnlabeled_iff.mp almostAllUnlabeled_isRigid)
  have ha_iff : Tendsto b atTop (nhds 0) ↔ Tendsto a atTop (nhds 0) :=
    tendsto_zero_iff_of_le_add (fun _ ↦ by positivity)
      (fun n ↦ by dsimp [b, a]; gcongr; exact labeledGraphCount_mono fun _ hG ↦ hG.2)
      (fun n ↦ by
        have hs := labeledGraphCount_inter_add_sdiff (fun G ↦ ¬ P G) (fun G ↦ G.IsRigid) n
        have h1 : labeledGraphCount (fun G ↦ ¬ P G ∧ G.IsRigid) n = labeledGraphCount Q n :=
          labeledGraphCount_congr fun _ ↦ and_comm
        have h2 : labeledGraphCount (fun G ↦ ¬ P G ∧ ¬ G.IsRigid) n ≤
            labeledGraphCount (fun G ↦ ¬ G.IsRigid) n := labeledGraphCount_mono fun _ h ↦ h.2
        dsimp [a, b]; rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
          labeledGraphCount (fun G ↦ ¬ P G) n ≤
            labeledGraphCount Q n + labeledGraphCount (fun G ↦ ¬ G.IsRigid) n)) (by positivity))
      hnr_lab
  have hc_iff : Tendsto d atTop (nhds 0) ↔ Tendsto c atTop (nhds 0) :=
    tendsto_zero_iff_of_le_add (fun _ ↦ by positivity)
      (fun n ↦ by
        dsimp [d, c]; gcongr
        refine unlabeledCount_mono fun C hC ↦ ?_
        rw [liftUnlabeled_and (fun e ↦ e.isRigid_iff), liftUnlabeled_not hP] at hC; exact hC.2)
      (fun n ↦ by
        have hs := unlabeledCount_inter_add_sdiff
          (fun C ↦ ¬ liftUnlabeled P C) (liftUnlabeled (fun G ↦ G.IsRigid)) n
        have h1 : unlabeledCount (fun C ↦ ¬ liftUnlabeled P C ∧
            liftUnlabeled (fun G ↦ G.IsRigid) C) n = unlabeledCount (liftUnlabeled Q) n :=
          unlabeledCount_congr fun C ↦ by
            rw [liftUnlabeled_and (fun e ↦ e.isRigid_iff), liftUnlabeled_not hP, and_comm]
        have h2 : unlabeledCount (fun C ↦ ¬ liftUnlabeled P C ∧
            ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n ≤
            unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n :=
          unlabeledCount_mono fun _ h ↦ h.2
        dsimp [c, d]; rw [← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
          unlabeledCount (fun C ↦ ¬ liftUnlabeled P C) n ≤
            unlabeledCount (liftUnlabeled Q) n +
              unlabeledCount (fun C ↦ ¬ liftUnlabeled (fun G ↦ G.IsRigid) C) n)) (by positivity))
      hnr_unlab
  have hu_iff := tendsto_div_unlabeled_iff_div_asymptotic
    fun n ↦ (unlabeledCount (fun C ↦ ¬ liftUnlabeled P C) n : ℝ)
  have hlab_iff := tendsto_one_sub_div_zero_iff (a := fun n ↦ (labeledGraphCount P n : ℝ))
    (b := fun n ↦ (labeledGraphCount (fun G ↦ ¬ P G) n : ℝ)) (t := fun n ↦ (2 : ℝ) ^ n.choose 2)
    (fun n ↦ by exact_mod_cast labeledGraphCount_add_not P n) (fun n ↦ by positivity)
  have hunlab_iff := tendsto_one_sub_div_zero_iff
    (a := fun n ↦ (unlabeledCount (liftUnlabeled P) n : ℝ))
    (b := fun n ↦ (unlabeledCount (fun C ↦ ¬ liftUnlabeled P C) n : ℝ))
    (t := fun n ↦ (unlabeledGraphCount n : ℝ))
    (fun n ↦ by exact_mod_cast unlabeledCount_add_not (liftUnlabeled P) n)
    (fun n ↦ Nat.cast_ne_zero.mpr (unlabeledGraphCount_pos n).ne')
  rw [almostAll_iff, almostAllUnlabeled_iff, hlab_iff, hunlab_iff]
  change Tendsto a atTop (nhds 0) ↔ Tendsto u atTop (nhds 0)
  rw [← ha_iff, hb_eq_d, hc_iff, ← hu_iff]

/-- If an isomorphism-invariant property holds for almost all labeled simple graphs, then its
unlabeled lift holds for almost all unlabeled simple graphs. -/
theorem almostAllUnlabeled_of_almostAll
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H))
    (h : AlmostAll P) : AlmostAllUnlabeled (liftUnlabeled P) :=
  (almostAll_iff_almostAllUnlabeled hP).mp h

/-- If the unlabeled lift of an isomorphism-invariant property holds for almost all unlabeled simple
graphs, then the property holds for almost all labeled simple graphs. -/
theorem almostAll_of_almostAllUnlabeled
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hP : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H → (P G ↔ P H))
    (h : AlmostAllUnlabeled (liftUnlabeled P)) : AlmostAll P :=
  (almostAll_iff_almostAllUnlabeled hP).mpr h

/-- Almost all unlabeled simple graphs are connected. -/
theorem almostAllUnlabeled_connected :
    AlmostAllUnlabeled (liftUnlabeled (fun G ↦ G.Connected)) :=
  almostAllUnlabeled_of_almostAll (fun e ↦ e.connected_iff) almostAll_connected

end Bridge

/-! ### Small-Order and Non-Vacuity Witnesses -/

/-- The complete graph `K₃` on `Fin 3` is not rigid: swapping vertices `0` and `1` is a
non-identity automorphism. -/
theorem not_isRigid_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsRigid := by
  intro h
  have h1 := h (Iso.completeGraph (Equiv.swap (0 : Fin 3) 1))
  have h0 : (0 : Fin 3) = Equiv.swap (0 : Fin 3) 1 0 := (DFunLike.congr_fun h1 0).symm
  simp at h0

end SimpleGraph
