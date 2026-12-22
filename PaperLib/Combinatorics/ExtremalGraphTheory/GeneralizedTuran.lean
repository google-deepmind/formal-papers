/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Generalized Turán Numbers and Even-Cycle Counts in Complete Bipartite Graphs

Reusable extremal graph theory infrastructure for generalized Turán numbers $\mathrm{ex}(n, H, F)$
and $\mathrm{ex}_{\mathrm{bip}}(n, H, F)$, the orbit-stabilizer identity for subgraph copy counts,
the dihedral automorphism group of $C_r$ ($r \ge 3$), and exact/asymptotic even-cycle counts in
complete bipartite graphs $K_{a, b}$.

## Main declarations

* Copy transport & orbit-stabilizer: `SimpleGraph.copyEquivOfIso`,
  `SimpleGraph.labelledCopyCount_iso_congr`, `SimpleGraph.copyCount_iso_congr`,
  `SimpleGraph.isBipartite_iso_congr`, `SimpleGraph.labelledCopyCount_eq_card_iso_mul_copyCount`,
  `SimpleGraph.copyCount_top_fin_two`.
* Generalized Turán numbers: `SimpleGraph.generalizedExtremalNumber`,
  `SimpleGraph.bipartiteGeneralizedExtremalNumber` with `_def`, `_le_iff`, `_iso_congr`,
  attainment, monotonicity, and
  `SimpleGraph.generalizedExtremalNumber_top_fin_two_eq_extremalNumber`.
* Cycle automorphisms: `SimpleGraph.card_iso_cycleGraph`,
  `SimpleGraph.labelledCopyCount_cycleGraph_eq`.
* Complete bipartite even-cycle counts (`SimpleGraph.IsBipartite.completeBipartiteGraph` is reused
  directly from Mathlib): `SimpleGraph.free_cycleGraph_two_mul_completeBipartiteGraph` (`_right`,
  `_fin`), `SimpleGraph.labelledCopyCount_cycleGraph_two_mul_completeBipartiteGraph`,
  `SimpleGraph.two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph`,
  `SimpleGraph.two_mul_dvd_descFactorial_mul_descFactorial`,
  `SimpleGraph.copyCount_cycleGraph_two_mul_completeBipartiteGraph`,
  `SimpleGraph.cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph` (and `_fin` versions).
* Lower bounds & asymptotics:
  `SimpleGraph.copyCount_completeBipartiteGraph_le_bipartiteGeneralizedExtremalNumber`,
  `SimpleGraph.descFactorial_mul_le_two_mul_bipartiteGeneralizedExtremalNumber`,
  `SimpleGraph.descFactorial_div_le_bipartiteGeneralizedExtremalNumber`,
  `SimpleGraph.cast_descFactorial_div_le_bipartiteGeneralizedExtremalNumber` (and non-bipartite
  counterparts), `SimpleGraph.tendsto_descFactorial_sub_div_pow`,
  `SimpleGraph.tendsto_copyCount_completeBipartiteGraph_div_pow`,
  `SimpleGraph.isLittleO_copyCount_completeBipartiteGraph_sub`,
  `SimpleGraph.eventually_le_bipartiteGeneralizedExtremalNumber_cycleGraph`,
  `SimpleGraph.eventually_le_generalizedExtremalNumber_cycleGraph`.
* Concrete witnesses on $K_{3, 3}$:
  `SimpleGraph.copyCount_cycleGraph_six_completeBipartiteGraph_fin_three`,
  `SimpleGraph.free_cycleGraph_eight_completeBipartiteGraph_fin_three`,
  `SimpleGraph.six_le_bipartiteGeneralizedExtremalNumber_six_eight`,
  `SimpleGraph.six_le_generalizedExtremalNumber_six_eight`,
  `SimpleGraph.not_free_cycleGraph_six_completeBipartiteGraph_fin_three`.
-/

public section

open Filter Finset
open scoped Topology Asymptotics

namespace SimpleGraph

/-! ### Copy-count Transport and Orbit-Stabilizer Identity -/

section CopyTransport

variable {V₁ V₂ W₁ W₂ : Type*}
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

/-- Graph isomorphisms `eH : H₁ ≃g H₂` and `eG : G₁ ≃g G₂` induce an equivalence between copies of
`H₁` in `G₁` and copies of `H₂` in `G₂`. -/
def copyEquivOfIso (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) : Copy H₁ G₁ ≃ Copy H₂ G₂ where
  toFun f := eG.toCopy.comp (f.comp eH.symm.toCopy)
  invFun g := eG.symm.toCopy.comp (g.comp eH.toCopy)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

@[simp]
lemma copyEquivOfIso_apply (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) (f : Copy H₁ G₁) (x : W₂) :
    copyEquivOfIso eH eG f x = eG (f (eH.symm x)) := by rfl

@[simp]
lemma copyEquivOfIso_symm_apply (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂) (g : Copy H₂ G₂) (x : W₁) :
    (copyEquivOfIso eH eG).symm g x = eG.symm (g (eH x)) := by rfl

/-- Isomorphic graphs have the same number of labelled copies of isomorphic pattern graphs. -/
theorem labelledCopyCount_iso_congr [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    G₁.labelledCopyCount H₁ = G₂.labelledCopyCount H₂ := by
  classical
  simpa only [labelledCopyCount] using Fintype.card_congr (copyEquivOfIso eH eG)

/-- Isomorphic graphs have the same number of unlabelled copies of isomorphic pattern graphs. -/
theorem copyCount_iso_congr [Fintype V₁] [Fintype V₂]
    (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    G₁.copyCount H₁ = G₂.copyCount H₂ := by
  classical
  let eSub : {G' : G₁.Subgraph // Nonempty (H₁ ≃g G'.coe)} ≃
      {G' : G₂.Subgraph // Nonempty (H₂ ≃g G'.coe)} :=
    { toFun := fun x ↦
        ⟨x.val.map eG.toHom,
          x.property.map fun φ ↦ ((eG.toCopy.isoSubgraphMap x.val).comp φ).comp eH.symm⟩
      invFun := fun x ↦
        ⟨x.val.map eG.symm.toHom,
          x.property.map fun ψ ↦ ((eG.symm.toCopy.isoSubgraphMap x.val).comp ψ).comp eH⟩
      left_inv := fun x ↦ Subtype.ext <| by
        dsimp only; rw [← Subgraph.map_comp,
          show eG.symm.toHom.comp eG.toHom = Hom.id by ext v; exact eG.symm_apply_apply v,
          Subgraph.map_id]
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only; rw [← Subgraph.map_comp,
          show eG.toHom.comp eG.symm.toHom = Hom.id by ext v; exact eG.apply_symm_apply v,
          Subgraph.map_id] }
  rw [copyCount, copyCount]
  exact Fintype.card_congr eSub

/-- Bipartiteness is preserved across graph isomorphisms. -/
theorem isBipartite_iso_congr (e : G₁ ≃g G₂) : G₁.IsBipartite ↔ G₂.IsBipartite :=
  ⟨fun ⟨c⟩ ↦ ⟨c.comp e.symm.toHom⟩, fun ⟨c⟩ ↦ ⟨c.comp e.toHom⟩⟩

end CopyTransport

section OrbitStabilizer

variable {V W : Type*} [Fintype V]

/-- Orbit-stabilizer identity for subgraph copies: the number of labelled copies of `H` in `G`
equals the order of `Aut(H)` times the number of unlabelled copies of `H` in `G`. -/
theorem labelledCopyCount_eq_card_iso_mul_copyCount [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H = Nat.card (H ≃g H) * G.copyCount H := by
  classical
  let T := {G' : G.Subgraph // Nonempty (H ≃g G'.coe)}
  let π : Copy H G → T := fun f ↦ ⟨f.toSubgraph, ⟨f.isoToSubgraph⟩⟩
  have hfib (G' : T) : {f : Copy H G // π f = G'} ≃ (H ≃g H) := by
    let e₀ : H ≃g G'.val.coe := G'.property.some
    refine
      { toFun := fun ⟨f, hf⟩ ↦
          let hsub : f.toSubgraph = G'.val := congrArg Subtype.val hf
          let gfun : W → G'.val.verts := fun x ↦ ⟨f x, hsub ▸ ⟨x, Set.mem_univ x, rfl⟩⟩
          let giso : H ≃g G'.val.coe :=
            { toEquiv := Equiv.ofBijective gfun
                ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
                  rw [← hsub] at hv; rcases hv with ⟨x, _, rfl⟩; exact ⟨x, rfl⟩⟩
              map_rel_iff' := by
                intro x y
                change G'.val.Adj (f x) (f y) ↔ H.Adj x y
                rw [← hsub, Copy.toSubgraph, Subgraph.map_adj]
                refine ⟨fun ⟨a, b, hab, hax, hby⟩ ↦ ?_, fun hxy ↦ ⟨x, y, hxy, rfl, rfl⟩⟩
                have ha : a = x := f.injective hax
                have hb : b = y := f.injective hby
                subst ha; subst hb; exact hab }
          e₀.symm.comp giso
        invFun := fun σ ↦
          ⟨G'.val.coeCopy.comp (e₀.comp σ).toCopy, Subtype.ext <| by
            change Subgraph.map (G'.val.hom.comp (e₀.comp σ).toHom) ⊤ = G'.val
            rw [Subgraph.map_comp, Subgraph.map_iso_top, Subgraph.map_hom_top]⟩
        left_inv := fun ⟨f, _⟩ ↦ by
          apply Subtype.ext; ext x
          change (e₀ (e₀.symm ⟨f x, _⟩)).val = f x
          rw [e₀.apply_symm_apply]
        right_inv := fun σ ↦ by
          ext x
          exact (congrArg e₀.symm (Subtype.ext rfl : (⟨(e₀ (σ x)).val, _⟩ : G'.val.verts) =
            e₀ (σ x))).trans (e₀.symm_apply_apply (σ x)) }
  have hcard (G' : T) : Nat.card {f : Copy H G // π f = G'} = Nat.card (H ≃g H) :=
    Nat.card_congr (hfib G')
  have hkey : Nat.card (Copy H G) = Nat.card (H ≃g H) * Fintype.card T := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [labelledCopyCount, Fintype.card_eq_nat_card, hkey, copyCount]

/-- The unlabelled copies of `K₂` in a finite simple graph `G` are counted by its edges. -/
theorem copyCount_top_fin_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.copyCount (⊤ : SimpleGraph (Fin 2)) = #G.edgeFinset := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin 2)) = 2 * #G.edgeFinset := by
    rw [← card_injective_hom_eq_labelledCopyCount, card_injective_top_hom, card_top_fin_two_hom]
  have haut : Nat.card ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    let e : ((⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) ≃ Equiv.Perm (Fin 2) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin 2))
  rw [hlab, haut] at horb
  omega

end OrbitStabilizer

/-! ### Generalized Turán Numbers -/

section GeneralizedExtremalNumber

/-- The generalized Turán number `ex(n, H, F)`: the maximum number of unlabelled copies of `H` in
an `F`-free simple graph on `n` vertices (`0` if no `F`-free simple graph on `n` vertices
exists). -/
noncomputable def generalizedExtremalNumber (n : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ G.copyCount H = m}

/-- The bipartite generalized Turán number `ex_bip(n, H, F)`: the maximum number of unlabelled
copies of `H` in a bipartite `F`-free simple graph on `n` vertices (`0` if none exists). -/
noncomputable def bipartiteGeneralizedExtremalNumber (n : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ F.Free G ∧ G.copyCount H = m}

/-- Definitional unfolding of `SimpleGraph.generalizedExtremalNumber`. -/
theorem generalizedExtremalNumber_def (n : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) :
    generalizedExtremalNumber n H F =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ G.copyCount H = m} := by rfl

/-- Definitional unfolding of `SimpleGraph.bipartiteGeneralizedExtremalNumber`. -/
theorem bipartiteGeneralizedExtremalNumber_def (n : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) :
    bipartiteGeneralizedExtremalNumber n H F =
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ F.Free G ∧ G.copyCount H = m} := by
  rfl

private lemma bddAbove_of_subset_copyCount_range {n : ℕ} {W : Type*} (H : SimpleGraph W)
    {s : Set ℕ} (hs : ∀ m ∈ s, ∃ G : SimpleGraph (Fin n), G.copyCount H = m) :
    BddAbove s :=
  ((Set.finite_range (fun G : SimpleGraph (Fin n) ↦ G.copyCount H)).subset
    fun m hm ↦ hs m hm).bddAbove

section BasicAPI

variable {n : ℕ} {W U : Type*} {H : SimpleGraph W} {F : SimpleGraph U}

private lemma copyCount_le_generalizedExtremalNumber_fin
    {G : SimpleGraph (Fin n)} (hF : F.Free G) :
    G.copyCount H ≤ generalizedExtremalNumber n H F :=
  le_csSup (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, h⟩ ↦ ⟨G', h⟩) ⟨G, hF, rfl⟩

private lemma copyCount_le_bipartiteGeneralizedExtremalNumber_fin
    {G : SimpleGraph (Fin n)} (hbip : G.IsBipartite) (hF : F.Free G) :
    G.copyCount H ≤ bipartiteGeneralizedExtremalNumber n H F :=
  le_csSup (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, _, h⟩ ↦ ⟨G', h⟩)
    ⟨G, hbip, hF, rfl⟩

/-- Any `F`-free simple graph on `n` vertices has at most `generalizedExtremalNumber n H F`
unlabelled copies of `H`. -/
theorem copyCount_le_generalizedExtremalNumber {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hc : Fintype.card V = n) (hF : F.Free G) :
    G.copyCount H ≤ generalizedExtremalNumber n H F := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc).toEmbedding := Iso.map _ G
  rw [copyCount_iso_congr iso .refl]
  exact copyCount_le_generalizedExtremalNumber_fin ((free_congr .refl iso).mp hF)

/-- Any bipartite `F`-free simple graph on `n` vertices has at most
`bipartiteGeneralizedExtremalNumber n H F` unlabelled copies of `H`. -/
theorem copyCount_le_bipartiteGeneralizedExtremalNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hc : Fintype.card V = n) (hbip : G.IsBipartite) (hF : F.Free G) :
    G.copyCount H ≤ bipartiteGeneralizedExtremalNumber n H F := by
  let iso : G ≃g G.map (Fintype.equivFinOfCardEq hc).toEmbedding := Iso.map _ G
  rw [copyCount_iso_congr iso .refl]
  exact copyCount_le_bipartiteGeneralizedExtremalNumber_fin
    ((isBipartite_iso_congr iso).mp hbip) ((free_congr .refl iso).mp hF)

private lemma nat_sSup_le_of_forall_mem {s : Set ℕ} {m : ℕ} (h : ∀ k ∈ s, k ≤ m) :
    sSup s ≤ m := by
  by_cases hne : s.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact bot_le

/-- The bipartite generalized Turán number is at most the unrestricted generalized Turán number. -/
theorem bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber (n : ℕ) {W U : Type*}
    (H : SimpleGraph W) (F : SimpleGraph U) :
    bipartiteGeneralizedExtremalNumber n H F ≤ generalizedExtremalNumber n H F :=
  nat_sSup_le_of_forall_mem fun _ ⟨_, _, hF, hm⟩ ↦
    hm ▸ copyCount_le_generalizedExtremalNumber_fin hF

/-- Upper-bound characterization of `generalizedExtremalNumber n H F` over `Fin n`. -/
theorem generalizedExtremalNumber_le_iff {m : ℕ} :
    generalizedExtremalNumber n H F ≤ m ↔
      ∀ G : SimpleGraph (Fin n), F.Free G → G.copyCount H ≤ m :=
  ⟨fun h _ hF ↦ (copyCount_le_generalizedExtremalNumber_fin hF).trans h,
    fun h ↦ nat_sSup_le_of_forall_mem fun _ ⟨G, hF, hk⟩ ↦ hk ▸ h G hF⟩

/-- Upper-bound characterization of `generalizedExtremalNumber n H F` over an arbitrary vertex
type `V` of cardinality `n`. -/
theorem generalizedExtremalNumber_le_iff_of_card_eq {m : ℕ} {V : Type*} [Fintype V]
    (hc : Fintype.card V = n) :
    generalizedExtremalNumber n H F ≤ m ↔
      ∀ G : SimpleGraph V, F.Free G → G.copyCount H ≤ m := by
  refine ⟨fun h G hF ↦ (copyCount_le_generalizedExtremalNumber hc hF).trans h, fun h ↦ ?_⟩
  rw [generalizedExtremalNumber_le_iff]
  intro G hF
  let iso := Iso.map (Fintype.equivFinOfCardEq hc).symm G
  rw [copyCount_iso_congr iso .refl]
  exact h _ ((free_congr .refl iso).mp hF)

/-- Upper-bound characterization of `bipartiteGeneralizedExtremalNumber n H F` over `Fin n`. -/
theorem bipartiteGeneralizedExtremalNumber_le_iff {m : ℕ} :
    bipartiteGeneralizedExtremalNumber n H F ≤ m ↔
      ∀ G : SimpleGraph (Fin n), G.IsBipartite → F.Free G → G.copyCount H ≤ m :=
  ⟨fun h _ hb hF ↦ (copyCount_le_bipartiteGeneralizedExtremalNumber_fin hb hF).trans h,
    fun h ↦ nat_sSup_le_of_forall_mem fun _ ⟨G, hb, hF, hk⟩ ↦ hk ▸ h G hb hF⟩

/-- Upper-bound characterization of `bipartiteGeneralizedExtremalNumber n H F` over an arbitrary
vertex type `V` of cardinality `n`. -/
theorem bipartiteGeneralizedExtremalNumber_le_iff_of_card_eq {m : ℕ} {V : Type*} [Fintype V]
    (hc : Fintype.card V = n) :
    bipartiteGeneralizedExtremalNumber n H F ≤ m ↔
      ∀ G : SimpleGraph V, G.IsBipartite → F.Free G → G.copyCount H ≤ m := by
  refine ⟨fun h G hb hF ↦ (copyCount_le_bipartiteGeneralizedExtremalNumber hc hb hF).trans h,
    fun h ↦ ?_⟩
  rw [bipartiteGeneralizedExtremalNumber_le_iff]
  intro G hb hF
  let iso := Iso.map (Fintype.equivFinOfCardEq hc).symm G
  rw [copyCount_iso_congr iso .refl]
  exact h _ ((isBipartite_iso_congr iso).mp hb) ((free_congr .refl iso).mp hF)

/-- Whenever at least one `F`-free graph on `Fin n` exists, the maximum
`generalizedExtremalNumber n H F` is attained by an `F`-free graph on `Fin n`. -/
theorem exists_free_copyCount_eq_generalizedExtremalNumber
    (hex : ∃ G : SimpleGraph (Fin n), F.Free G) :
    ∃ G : SimpleGraph (Fin n), F.Free G ∧ G.copyCount H = generalizedExtremalNumber n H F := by
  obtain ⟨G₀, hG₀⟩ := hex
  exact Nat.sSup_mem (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), F.Free G ∧ G.copyCount H = m})
    ⟨G₀.copyCount H, G₀, hG₀, rfl⟩
    (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, h⟩ ↦ ⟨G', h⟩)

/-- Whenever at least one bipartite `F`-free graph on `Fin n` exists, the maximum
`bipartiteGeneralizedExtremalNumber n H F` is attained by a bipartite `F`-free graph on `Fin n`. -/
theorem exists_isBipartite_free_copyCount_eq_bipartiteGeneralizedExtremalNumber
    (hex : ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ F.Free G) :
    ∃ G : SimpleGraph (Fin n),
      G.IsBipartite ∧ F.Free G ∧ G.copyCount H = bipartiteGeneralizedExtremalNumber n H F := by
  obtain ⟨G₀, hb₀, hG₀⟩ := hex
  exact Nat.sSup_mem
    (s := {m : ℕ | ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ F.Free G ∧ G.copyCount H = m})
    ⟨G₀.copyCount H, G₀, hb₀, hG₀, rfl⟩
    (bddAbove_of_subset_copyCount_range H fun _ ⟨G', _, _, h⟩ ↦ ⟨G', h⟩)

end BasicAPI

/-- `generalizedExtremalNumber` is invariant under graph isomorphisms of the target and forbidden
graphs. -/
theorem generalizedExtremalNumber_iso_congr {n : ℕ} {W₁ W₂ U₁ U₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    generalizedExtremalNumber n H₁ F₁ = generalizedExtremalNumber n H₂ F₂ := by
  rw [generalizedExtremalNumber_def, generalizedExtremalNumber_def]
  congr 1; ext m
  exact exists_congr fun _ ↦ and_congr (free_congr eF .refl) (by rw [copyCount_iso_congr .refl eH])

/-- `bipartiteGeneralizedExtremalNumber` is invariant under graph isomorphisms of the target and
forbidden graphs. -/
theorem bipartiteGeneralizedExtremalNumber_iso_congr {n : ℕ} {W₁ W₂ U₁ U₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    bipartiteGeneralizedExtremalNumber n H₁ F₁ = bipartiteGeneralizedExtremalNumber n H₂ F₂ := by
  rw [bipartiteGeneralizedExtremalNumber_def, bipartiteGeneralizedExtremalNumber_def]
  congr 1; ext m
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr (free_congr eF .refl) (by rw [copyCount_iso_congr .refl eH])

/-- If `F₁ ⊑ F₂`, then `generalizedExtremalNumber n H F₁ ≤ generalizedExtremalNumber n H F₂`. -/
theorem IsContained.generalizedExtremalNumber_le {n : ℕ} {W U₁ U₂ : Type*}
    {H : SimpleGraph W} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂} (h : F₁ ⊑ F₂) :
    generalizedExtremalNumber n H F₁ ≤ generalizedExtremalNumber n H F₂ :=
  generalizedExtremalNumber_le_iff.mpr fun _ hF₁ ↦
    copyCount_le_generalizedExtremalNumber_fin fun hF₂ ↦ hF₁ (h.trans hF₂)

/-- If `F₁ ⊑ F₂`, then
`bipartiteGeneralizedExtremalNumber n H F₁ ≤ bipartiteGeneralizedExtremalNumber n H F₂`. -/
theorem IsContained.bipartiteGeneralizedExtremalNumber_le {n : ℕ} {W U₁ U₂ : Type*}
    {H : SimpleGraph W} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂} (h : F₁ ⊑ F₂) :
    bipartiteGeneralizedExtremalNumber n H F₁ ≤ bipartiteGeneralizedExtremalNumber n H F₂ :=
  bipartiteGeneralizedExtremalNumber_le_iff.mpr fun _ hb hF₁ ↦
    copyCount_le_bipartiteGeneralizedExtremalNumber_fin hb fun hF₂ ↦ hF₁ (h.trans hF₂)

/-- Counting copies of `K₂` recovers the classical Turán extremal number:
`ex(n, K₂, F) = ex(n, F)`. -/
theorem generalizedExtremalNumber_top_fin_two_eq_extremalNumber (n : ℕ) {U : Type*}
    (F : SimpleGraph U) :
    generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) F = extremalNumber n F := by
  classical
  refine le_antisymm ?_ ?_
  · rw [generalizedExtremalNumber_le_iff]
    intro G hF
    rw [copyCount_top_fin_two]
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hF
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hF
    rw [← copyCount_top_fin_two, Fintype.card_fin]
    exact copyCount_le_generalizedExtremalNumber_fin hF

end GeneralizedExtremalNumber

/-! ### Dihedral Automorphisms of Cycle Graphs -/

section CycleGraphIso

private def cycleGraphRotIso (m : ℕ) (a : Fin (m + 3)) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toEquiv := Equiv.addLeft a
  map_rel_iff' := fun {_ _} ↦ by simp [cycleGraph_adj]

private def cycleGraphNegIso (m : ℕ) :
    cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toEquiv := Equiv.neg (Fin (m + 3))
  map_rel_iff' := by
    intro u v
    simp only [Equiv.neg_apply, cycleGraph_adj]
    rw [show -u - -v = v - u by abel, show -v - -u = u - v by abel, or_comm]

private lemma cycleGraph_adj_succ {m : ℕ} (hm : 2 ≤ m) {j : ℕ} (hj : j + 1 < m) :
    (cycleGraph m).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [cycleGraph_adj]; right; ext
  rw [Fin.sub_val_of_le (Nat.le_succ j)]; simp

private lemma cycleGraph_iso_eq_refl_of_fix_zero_one {m : ℕ}
    (τ : cycleGraph (m + 3) ≃g cycleGraph (m + 3)) (h0 : τ 0 = 0) (h1 : τ 1 = 1) :
    τ = .refl := by
  have hval : ∀ k : ℕ, (hk : k < m + 3) → τ ⟨k, hk⟩ = ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | k + 2 =>
        have hk0 : k < m + 3 := by omega
        have hk1 : k + 1 < m + 3 := by omega
        have hprev0 := ih k (by omega) hk0
        have hprev1 := ih (k + 1) (by omega) hk1
        have hmem : τ ⟨k + 2, hk⟩ ∈ (cycleGraph (m + 3)).neighborSet ⟨k + 1, hk1⟩ := by
          rw [mem_neighborSet]
          simpa only [hprev1] using τ.map_rel_iff.mpr (cycleGraph_adj_succ (by omega) hk)
        rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        have hsub : (⟨k + 1, hk1⟩ : Fin (m + 3)) - 1 = ⟨k, hk0⟩ :=
          sub_eq_of_eq_add (Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk1]))
        have hadd : (⟨k + 1, hk1⟩ : Fin (m + 3)) + 1 = ⟨k + 2, hk⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hk]
        rcases hmem with hleft | hright
        · rw [hsub, ← hprev0] at hleft
          have : (k + 2 : ℕ) = k := congrArg Fin.val (τ.injective hleft); omega
        · rw [hright, hadd]
  ext x; exact congrArg Fin.val (hval x.val x.isLt)

/-- For `r ≥ 3`, the cycle graph `cycleGraph r` has exactly `2 * r` automorphisms (the dihedral
group of order `2r`). -/
theorem card_iso_cycleGraph {r : ℕ} (hr : 3 ≤ r) :
    Nat.card (cycleGraph r ≃g cycleGraph r) = 2 * r := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have h1_ne_neg1 : (1 : Fin (m + 3)) ≠ -1 := by
    intro h
    have hval := congrArg Fin.val h
    have hneg : ((-1 : Fin (m + 3)) : ℕ) = m + 2 := by rw [Fin.val_neg]; simp
    have h1 : ((1 : Fin (m + 3)) : ℕ) = 1 := Fin.val_one' (m + 3)
    omega
  let toFun : Fin (m + 3) × Bool → (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) :=
    fun ⟨a, b⟩ ↦
      if b then (cycleGraphRotIso m a).comp (cycleGraphNegIso m) else cycleGraphRotIso m a
  have hinj : Function.Injective toFun := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have ha : a₁ = a₂ := by
      have h0 : toFun (a₁, b₁) 0 = toFun (a₂, b₂) 0 := congrArg (fun f ↦ f 0) h
      cases b₁ <;> cases b₂ <;> simpa [toFun, cycleGraphRotIso, cycleGraphNegIso] using h0
    subst ha
    have h1 : toFun (a₁, b₁) 1 = toFun (a₁, b₂) 1 := congrArg (fun f ↦ f 1) h
    cases b₁ <;> cases b₂
    · rfl
    · simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h1
      have : a₁ + 1 = a₁ + -1 := by simpa [cycleGraphRotIso, cycleGraphNegIso] using h1
      exact absurd (add_left_cancel this) h1_ne_neg1
    · simp only [toFun, Bool.false_eq_true, ↓reduceIte] at h1
      have : a₁ + -1 = a₁ + 1 := by simpa [cycleGraphRotIso, cycleGraphNegIso] using h1
      exact absurd (add_left_cancel this).symm h1_ne_neg1
    · rfl
  have hsurj : Function.Surjective toFun := by
    intro σ
    let a : Fin (m + 3) := σ 0
    let τ : cycleGraph (m + 3) ≃g cycleGraph (m + 3) := (cycleGraphRotIso m (-a)).comp σ
    have hτ0 : τ 0 = 0 := by simp [τ, cycleGraphRotIso, a]
    have hadj01 : (cycleGraph (m + 3)).Adj 0 1 := by rw [cycleGraph_adj]; right; simp
    have hτ1 : τ 1 ∈ (cycleGraph (m + 3)).neighborSet 0 := by
      rw [mem_neighborSet]; simpa only [hτ0] using τ.map_rel_iff.mpr hadj01
    rw [cycleGraph_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hτ1
    simp only [zero_sub, zero_add] at hτ1
    rcases hτ1 with hneg | hpos
    · refine ⟨(a, true), ?_⟩
      let ρ := (cycleGraphNegIso m).comp τ
      have hρ := cycleGraph_iso_eq_refl_of_fix_zero_one ρ
        (by simp [ρ, cycleGraphNegIso, hτ0]) (by simp [ρ, cycleGraphNegIso, hneg])
      ext x
      have hx : -(-a + σ x) = x := by
        simpa [ρ, τ, cycleGraphNegIso, cycleGraphRotIso] using congrArg (fun f ↦ f x) hρ
      have hσx : σ x = a + -x := calc
        σ x = a + -(-(-a + σ x)) := by abel
        _ = a + -x := by rw [hx]
      simp [toFun, cycleGraphRotIso, cycleGraphNegIso, hσx]
    · refine ⟨(a, false), ?_⟩
      have hτ := cycleGraph_iso_eq_refl_of_fix_zero_one τ hτ0 hpos
      ext x
      have hx : -a + σ x = x := by
        simpa [τ, cycleGraphRotIso] using congrArg (fun f ↦ f x) hτ
      have hσx : σ x = a + x := calc
        σ x = a + (-a + σ x) := by abel
        _ = a + x := by rw [hx]
      simp [toFun, cycleGraphRotIso, hσx]
  rw [← Nat.card_congr (Equiv.ofBijective toFun ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- For `r ≥ 3`, the number of labelled copies of `cycleGraph r` in any finite graph `G` is `2 * r`
times the number of unlabelled copies. -/
theorem labelledCopyCount_cycleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r : ℕ} (hr : 3 ≤ r) :
    G.labelledCopyCount (cycleGraph r) = 2 * r * G.copyCount (cycleGraph r) := by
  rw [labelledCopyCount_eq_card_iso_mul_copyCount, card_iso_cycleGraph hr]

end CycleGraphIso

/-! ### Even Cycles in Complete Bipartite Graphs -/

section CompleteBipartiteEvenCycles

private lemma isLeft_copy_cycleGraph_two_mul {α β : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (i : Fin (2 * m)) :
    (f i).isLeft = (decide (i.val % 2 = 0) == (f ⟨0, by omega⟩).isLeft) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => cases h0 : (f ⟨0, by omega⟩).isLeft <;> simp
  | succ k ih =>
    have hk' : k < 2 * m := by omega
    have hfadj := f.toHom.map_adj (cycleGraph_adj_succ (by omega) hk)
    have hflip : (f ⟨k + 1, hk⟩).isLeft = !(f ⟨k, hk'⟩).isLeft := by
      cases hu : f ⟨k, hk'⟩ <;> cases hv : f ⟨k + 1, hk⟩ <;> simp_all
    rw [hflip, ih hk']
    have hpar : decide ((k + 1) % 2 = 0) = !decide (k % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]
    rw [hpar]
    cases decide (k % 2 = 0) <;> cases (f ⟨0, by omega⟩).isLeft <;> rfl

private lemma isLeft_at_parity {α β : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (hr : (f ⟨0, by omega⟩).isLeft = decide (r.val = 0)) (j : Fin m) :
    (f ⟨2 * j.val + r.val, by omega⟩).isLeft = true := by
  have h := isLeft_copy_cycleGraph_two_mul hm f ⟨2 * j.val + r.val, by omega⟩
  fin_cases r <;> simp_all

private lemma isRight_at_parity {α β : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (hr : (f ⟨0, by omega⟩).isLeft = !decide (r.val = 0)) (j : Fin m) :
    (f ⟨2 * j.val + r.val, by omega⟩).isRight = true := by
  have h := isLeft_copy_cycleGraph_two_mul hm f ⟨2 * j.val + r.val, by omega⟩
  have hfalse : (f ⟨2 * j.val + r.val, by omega⟩).isLeft = false := by
    fin_cases r <;> simp_all
  cases hx : f ⟨2 * j.val + r.val, by omega⟩ <;> simp_all

private def embedSideLeft {α β : Type*} {m : ℕ}
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (h : ∀ j : Fin m, (f ⟨2 * j.val + r.val, by omega⟩).isLeft = true) : Fin m ↪ α where
  toFun j := (f ⟨2 * j.val + r.val, by omega⟩).getLeft (h j)
  inj' j₁ j₂ hj := by
    have hsum : f ⟨2 * j₁.val + r.val, by omega⟩ = f ⟨2 * j₂.val + r.val, by omega⟩ := by
      rw [← Sum.inl_getLeft _ (h j₁), ← Sum.inl_getLeft _ (h j₂)]; exact congrArg Sum.inl hj
    have hval : 2 * j₁.val + r.val = 2 * j₂.val + r.val := congrArg Fin.val (f.injective hsum)
    ext; omega

private def embedSideRight {α β : Type*} {m : ℕ}
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (h : ∀ j : Fin m, (f ⟨2 * j.val + r.val, by omega⟩).isRight = true) : Fin m ↪ β where
  toFun j := (f ⟨2 * j.val + r.val, by omega⟩).getRight (h j)
  inj' j₁ j₂ hj := by
    have hsum : f ⟨2 * j₁.val + r.val, by omega⟩ = f ⟨2 * j₂.val + r.val, by omega⟩ := by
      rw [← Sum.inr_getRight _ (h j₁), ← Sum.inr_getRight _ (h j₂)]; exact congrArg Sum.inr hj
    have hval : 2 * j₁.val + r.val = 2 * j₂.val + r.val := congrArg Fin.val (f.injective hsum)
    ext; omega

private lemma inl_embedSideLeft {α β : Type*} {m : ℕ}
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (h : ∀ j : Fin m, (f ⟨2 * j.val + r.val, by omega⟩).isLeft = true) (j : Fin m) :
    Sum.inl (embedSideLeft f r h j) = f ⟨2 * j.val + r.val, by omega⟩ :=
  Sum.inl_getLeft _ (h j)

private lemma inr_embedSideRight {α β : Type*} {m : ℕ}
    (f : Copy (cycleGraph (2 * m)) (completeBipartiteGraph α β)) (r : Fin 2)
    (h : ∀ j : Fin m, (f ⟨2 * j.val + r.val, by omega⟩).isRight = true) (j : Fin m) :
    Sum.inr (embedSideRight f r h j) = f ⟨2 * j.val + r.val, by omega⟩ :=
  Sum.inr_getRight _ (h j)

/-- If `Fintype.card α < k`, then `completeBipartiteGraph α β` is `C_{2k}`-free. -/
theorem free_cycleGraph_two_mul_completeBipartiteGraph {α β : Type*} [Fintype α] {k : ℕ}
    (hα : Fintype.card α < k) :
    (cycleGraph (2 * k)).Free (completeBipartiteGraph α β) := by
  have hk : 1 ≤ k := by omega
  rintro ⟨f⟩
  cases h0 : (f ⟨0, by omega⟩).isLeft
  · have hle := Fintype.card_le_of_embedding (embedSideLeft f 1 (isLeft_at_parity hk f 1 h0))
    rw [Fintype.card_fin] at hle; omega
  · have hle := Fintype.card_le_of_embedding (embedSideLeft f 0 (isLeft_at_parity hk f 0 h0))
    rw [Fintype.card_fin] at hle; omega

/-- If `Fintype.card β < k`, then `completeBipartiteGraph α β` is `C_{2k}`-free. -/
theorem free_cycleGraph_two_mul_completeBipartiteGraph_right {α β : Type*} [Fintype β] {k : ℕ}
    (hβ : Fintype.card β < k) :
    (cycleGraph (2 * k)).Free (completeBipartiteGraph α β) := by
  let swap : completeBipartiteGraph β α ≃g completeBipartiteGraph α β :=
    { toEquiv := Equiv.sumComm β α
      map_rel_iff' := fun {u v} ↦ by cases u <;> cases v <;> simp }
  exact (free_congr .refl swap).mp (free_cycleGraph_two_mul_completeBipartiteGraph hβ)

/-- `Fin`-indexed specialization: for `a < k`, `K_{a, b}` is `C_{2k}`-free. -/
theorem free_cycleGraph_two_mul_completeBipartiteGraph_fin {a b k : ℕ} (ha : a < k) :
    (cycleGraph (2 * k)).Free (completeBipartiteGraph (Fin a) (Fin b)) :=
  free_cycleGraph_two_mul_completeBipartiteGraph (by simpa only [Fintype.card_fin] using ha)

private lemma cycleGraph_two_mul_adj_mod_two_ne {ℓ : ℕ} {i j : Fin (2 * ℓ)}
    (h : (cycleGraph (2 * ℓ)).Adj i j) : i.val % 2 ≠ j.val % 2 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Fin.elim0 i
  have : NeZero (2 * ℓ) := ⟨by omega⟩
  have hsucc (u : Fin (2 * ℓ)) : (u + 1).val % 2 ≠ u.val % 2 := by
    have hval : (u + 1).val = (u.val + 1) % (2 * ℓ) := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < 2 * ℓ by omega)]
    rw [hval, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 ℓ)]; omega
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
  · exact (hsucc i).symm
  · exact hsucc j

private def mkCopyOfEmbeddings {α β : Type*} {ℓ : ℕ}
    (b : Bool) (eα : Fin ℓ ↪ α) (eβ : Fin ℓ ↪ β) :
    Copy (cycleGraph (2 * ℓ)) (completeBipartiteGraph α β) where
  toHom :=
    { toFun := fun i ↦
        if b then
          if i.val % 2 = 0 then .inr (eβ ⟨i.val / 2, by omega⟩)
          else .inl (eα ⟨i.val / 2, by omega⟩)
        else
          if i.val % 2 = 0 then .inl (eα ⟨i.val / 2, by omega⟩)
          else .inr (eβ ⟨i.val / 2, by omega⟩)
      map_rel' := by
        intro i j hij
        have hne := cycleGraph_two_mul_adj_mod_two_ne hij
        cases b <;> by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
          simp [hi, hj]
        all_goals omega }
  injective' := by
    intro i j hij
    cases b <;> by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp [hi, hj] at hij
    all_goals (ext; omega)

private def copyCycleGraphCompleteBipartiteEquiv {α β : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Copy (cycleGraph (2 * ℓ)) (completeBipartiteGraph α β) ≃
      Bool × (Fin ℓ ↪ α) × (Fin ℓ ↪ β) where
  toFun f :=
    if h0 : (f ⟨0, by omega⟩).isLeft then
      (false,
        embedSideLeft f 0 (isLeft_at_parity hℓ f 0 h0),
        embedSideRight f 1 (isRight_at_parity hℓ f 1 h0))
    else
      let h0f : (f ⟨0, by omega⟩).isLeft = false := Bool.eq_false_iff.mpr h0
      (true,
        embedSideLeft f 1 (isLeft_at_parity hℓ f 1 h0f),
        embedSideRight f 0 (isRight_at_parity hℓ f 0 h0f))
  invFun p := mkCopyOfEmbeddings p.1 p.2.1 p.2.2
  left_inv f := by
    ext i
    by_cases h0 : (f ⟨0, by omega⟩).isLeft
    · dsimp only; rw [dite_eq_left h0]
      change (if i.val % 2 = 0 then
          Sum.inl (embedSideLeft f 0 (isLeft_at_parity hℓ f 0 h0) ⟨i.val / 2, by omega⟩)
        else
          Sum.inr (embedSideRight f 1 (isRight_at_parity hℓ f 1 h0) ⟨i.val / 2, by omega⟩)) = f i
      by_cases hi : i.val % 2 = 0
      · rw [ite_eq_left hi, inl_embedSideLeft]; exact congrArg f (Fin.ext (by dsimp; omega))
      · rw [ite_eq_right hi, inr_embedSideRight]; exact congrArg f (Fin.ext (by dsimp; omega))
    · have h0f : (f ⟨0, by omega⟩).isLeft = false := Bool.eq_false_iff.mpr h0
      dsimp only; rw [dite_eq_right h0]
      change (if i.val % 2 = 0 then
          Sum.inr (embedSideRight f 0 (isRight_at_parity hℓ f 0 h0f) ⟨i.val / 2, by omega⟩)
        else
          Sum.inl (embedSideLeft f 1 (isLeft_at_parity hℓ f 1 h0f) ⟨i.val / 2, by omega⟩)) = f i
      by_cases hi : i.val % 2 = 0
      · rw [ite_eq_left hi, inr_embedSideRight]; exact congrArg f (Fin.ext (by dsimp; omega))
      · rw [ite_eq_right hi, inl_embedSideLeft]; exact congrArg f (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨b, eα, eβ⟩
    cases b
    · have h0 : (mkCopyOfEmbeddings false eα eβ ⟨0, by omega⟩).isLeft = true := by
        simp [mkCopyOfEmbeddings]
      dsimp only; rw [dite_eq_left h0]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext j; apply Sum.inl_injective; rw [inl_embedSideLeft]; simp [mkCopyOfEmbeddings]
      · ext j; apply Sum.inr_injective; rw [inr_embedSideRight]
        simp [mkCopyOfEmbeddings, show (2 * j.val + 1) / 2 = j.val by omega]
    · have h0 : ¬ (mkCopyOfEmbeddings true eα eβ ⟨0, by omega⟩).isLeft = true := by
        simp [mkCopyOfEmbeddings]
      dsimp only; rw [dite_eq_right h0]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext j; apply Sum.inl_injective; rw [inl_embedSideLeft]
        simp [mkCopyOfEmbeddings, show (2 * j.val + 1) / 2 = j.val by omega]
      · ext j; apply Sum.inr_injective; rw [inr_embedSideRight]; simp [mkCopyOfEmbeddings]

section Counts

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Exact labelled `C_{2ℓ}`-copy count in `completeBipartiteGraph α β` for `1 ≤ ℓ`. -/
theorem labelledCopyCount_cycleGraph_two_mul_completeBipartiteGraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (completeBipartiteGraph α β).labelledCopyCount (cycleGraph (2 * ℓ)) =
      2 * (Fintype.card α).descFactorial ℓ * (Fintype.card β).descFactorial ℓ := by
  classical
  rw [labelledCopyCount, Fintype.card_eq_nat_card,
    Nat.card_congr (copyCycleGraphCompleteBipartiteEquiv hℓ), Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_embedding_eq, Fintype.card_fin,
    mul_assoc]

/-- Cleared-denominator formula for unlabelled `C_{2ℓ}`-copies in `completeBipartiteGraph α β`
(`2 ≤ ℓ`): `2 * ℓ * N(C_{2ℓ}, K_{α, β}) = |α|_ℓ * |β|_ℓ`. -/
theorem two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * ℓ * (completeBipartiteGraph α β).copyCount (cycleGraph (2 * ℓ)) =
      (Fintype.card α).descFactorial ℓ * (Fintype.card β).descFactorial ℓ := by
  have h := (labelledCopyCount_cycleGraph_eq (completeBipartiteGraph α β) (r := 2 * ℓ)
    (by omega)).symm.trans
    (labelledCopyCount_cycleGraph_two_mul_completeBipartiteGraph (α := α) (β := β) (by omega))
  exact Nat.mul_left_cancel two_pos (by linarith)

/-- Exact natural-number formula for unlabelled `C_{2ℓ}`-copies in `completeBipartiteGraph α β`
(`2 ≤ ℓ`). -/
theorem copyCount_cycleGraph_two_mul_completeBipartiteGraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (completeBipartiteGraph α β).copyCount (cycleGraph (2 * ℓ)) =
      (Fintype.card α).descFactorial ℓ * (Fintype.card β).descFactorial ℓ / (2 * ℓ) := by
  rw [← two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph (α := α) (β := β) hℓ,
    Nat.mul_div_cancel_left _ (by omega)]

/-- Exact real-valued formula for unlabelled `C_{2ℓ}`-copies in `completeBipartiteGraph α β`
(`2 ≤ ℓ`), free of natural-number floor-division truncation. -/
theorem cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((completeBipartiteGraph α β).copyCount (cycleGraph (2 * ℓ)) : ℝ) =
      ((Fintype.card α).descFactorial ℓ : ℝ) * ((Fintype.card β).descFactorial ℓ : ℝ) /
        (2 * (ℓ : ℝ)) := by
  have hR : (2 : ℝ) * (ℓ : ℝ) *
      ((completeBipartiteGraph α β).copyCount (cycleGraph (2 * ℓ)) : ℝ) =
      ((Fintype.card α).descFactorial ℓ : ℝ) * ((Fintype.card β).descFactorial ℓ : ℝ) := by
    exact_mod_cast two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph
      (α := α) (β := β) hℓ
  rw [eq_div_iff (by positivity : (2 : ℝ) * (ℓ : ℝ) ≠ 0)]; linarith

end Counts

/-- Exact labelled `C_{2ℓ}`-copy count in `K_{a, b}` for `1 ≤ ℓ`. -/
theorem labelledCopyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (a b : ℕ) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (completeBipartiteGraph (Fin a) (Fin b)).labelledCopyCount (cycleGraph (2 * ℓ)) =
      2 * a.descFactorial ℓ * b.descFactorial ℓ := by
  simpa only [Fintype.card_fin] using
    labelledCopyCount_cycleGraph_two_mul_completeBipartiteGraph (α := Fin a) (β := Fin b) hℓ

/-- Cleared-denominator unlabelled `C_{2ℓ}`-copy count in `K_{a, b}` for `2 ≤ ℓ`. -/
theorem two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (a b : ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    2 * ℓ * (completeBipartiteGraph (Fin a) (Fin b)).copyCount (cycleGraph (2 * ℓ)) =
      a.descFactorial ℓ * b.descFactorial ℓ := by
  simpa only [Fintype.card_fin] using
    two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph (α := Fin a) (β := Fin b) hℓ

/-- Combinatorial divisibility: `2 * ℓ ∣ a.descFactorial ℓ * b.descFactorial ℓ` for `2 ≤ ℓ`. -/
theorem two_mul_dvd_descFactorial_mul_descFactorial (a b : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    2 * ℓ ∣ a.descFactorial ℓ * b.descFactorial ℓ :=
  ⟨(completeBipartiteGraph (Fin a) (Fin b)).copyCount (cycleGraph (2 * ℓ)),
    (two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin a b hℓ).symm⟩

/-- `Fin`-indexed specialization of `copyCount_cycleGraph_two_mul_completeBipartiteGraph`. -/
theorem copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (a b : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (completeBipartiteGraph (Fin a) (Fin b)).copyCount (cycleGraph (2 * ℓ)) =
      a.descFactorial ℓ * b.descFactorial ℓ / (2 * ℓ) := by
  simpa only [Fintype.card_fin] using
    copyCount_cycleGraph_two_mul_completeBipartiteGraph (α := Fin a) (β := Fin b) hℓ

/-- `Fin`-indexed real-valued formula for unlabelled `C_{2ℓ}`-copies in `K_{a, b}` (`2 ≤ ℓ`). -/
theorem cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (a b : ℕ) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    ((completeBipartiteGraph (Fin a) (Fin b)).copyCount (cycleGraph (2 * ℓ)) : ℝ) =
      (a.descFactorial ℓ : ℝ) * (b.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) := by
  simpa only [Fintype.card_fin] using
    cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph (α := Fin a) (β := Fin b) hℓ

end CompleteBipartiteEvenCycles

/-! ### Lower Bounds and Asymptotics from Unbalanced Complete Bipartite Graphs -/

section LowerBoundsAndAsymptotics

/-- For `a < k` and `2 ≤ ℓ`, `K_{a, n - a}` lower-bounds `ex_bip(n, C_{2ℓ}, C_{2k})`. -/
theorem copyCount_completeBipartiteGraph_le_bipartiteGeneralizedExtremalNumber
    {a k ℓ : ℕ} (ha : a < k) (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (completeBipartiteGraph (Fin a) (Fin (n - a))).copyCount (cycleGraph (2 * ℓ)) ≤
      bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) := by
  by_cases han : a ≤ n
  · exact copyCount_le_bipartiteGeneralizedExtremalNumber (by simp [han])
      (IsBipartite.completeBipartiteGraph (Fin a) (Fin (n - a)))
      (free_cycleGraph_two_mul_completeBipartiteGraph_fin ha)
  · rw [copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin a (n - a) hℓ,
      Nat.sub_eq_zero_of_le (by omega),
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < ℓ), mul_zero, Nat.zero_div]
    exact Nat.zero_le _

/-- Cleared-denominator lower bound on `ex_bip(n, C_{2ℓ}, C_{2k})` from `K_{k - 1, n - (k - 1)}`. -/
theorem descFactorial_mul_le_two_mul_bipartiteGeneralizedExtremalNumber
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    (k - 1).descFactorial ℓ * (n - (k - 1)).descFactorial ℓ ≤
      2 * ℓ * bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 0 < ℓ)]
  · rw [← two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (k - 1)
      (n - (k - 1)) hℓ]
    exact Nat.mul_le_mul_left (2 * ℓ)
      (copyCount_completeBipartiteGraph_le_bipartiteGeneralizedExtremalNumber (by omega) hℓ n)

/-- Cleared-denominator lower bound on `ex(n, C_{2ℓ}, C_{2k})` from `K_{k - 1, n - (k - 1)}`. -/
theorem descFactorial_mul_le_two_mul_generalizedExtremalNumber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    (k - 1).descFactorial ℓ * (n - (k - 1)).descFactorial ℓ ≤
      2 * ℓ * generalizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) :=
  (descFactorial_mul_le_two_mul_bipartiteGeneralizedExtremalNumber hℓ k n).trans
    (Nat.mul_le_mul_left (2 * ℓ)
      (bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n _ _))

/-- Natural-number division lower bound on `ex_bip(n, C_{2ℓ}, C_{2k})`. -/
theorem descFactorial_div_le_bipartiteGeneralizedExtremalNumber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    (k - 1).descFactorial ℓ * (n - (k - 1)).descFactorial ℓ / (2 * ℓ) ≤
      bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) :=
  Nat.div_le_of_le_mul (by
    simpa only [mul_comm (2 * ℓ)] using
      descFactorial_mul_le_two_mul_bipartiteGeneralizedExtremalNumber hℓ k n)

/-- Natural-number division lower bound on `ex(n, C_{2ℓ}, C_{2k})`. -/
theorem descFactorial_div_le_generalizedExtremalNumber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    (k - 1).descFactorial ℓ * (n - (k - 1)).descFactorial ℓ / (2 * ℓ) ≤
      generalizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) :=
  (descFactorial_div_le_bipartiteGeneralizedExtremalNumber hℓ k n).trans
    (bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n _ _)

/-- Real-valued lower bound on `ex_bip(n, C_{2ℓ}, C_{2k})` from `K_{k - 1, n - (k - 1)}`. -/
theorem cast_descFactorial_div_le_bipartiteGeneralizedExtremalNumber
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    ((k - 1).descFactorial ℓ : ℝ) * ((n - (k - 1)).descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) ≤
      (bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
  have hR : ((k - 1).descFactorial ℓ : ℝ) * ((n - (k - 1)).descFactorial ℓ : ℝ) ≤
      (2 : ℝ) * (ℓ : ℝ) *
        (bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) : ℝ) := by
    exact_mod_cast descFactorial_mul_le_two_mul_bipartiteGeneralizedExtremalNumber hℓ k n
  linarith

/-- Real-valued lower bound on `ex(n, C_{2ℓ}, C_{2k})` from `K_{k - 1, n - (k - 1)}`. -/
theorem cast_descFactorial_div_le_generalizedExtremalNumber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k n : ℕ) :
    ((k - 1).descFactorial ℓ : ℝ) * ((n - (k - 1)).descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) ≤
      (generalizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) : ℝ) :=
  (cast_descFactorial_div_le_bipartiteGeneralizedExtremalNumber hℓ k n).trans <| by
    exact_mod_cast bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n
      (cycleGraph (2 * ℓ)) (cycleGraph (2 * k))

/-- Normalized falling-factorial limit: `((n - c).descFactorial ℓ : ℝ) / n ^ ℓ → 1`. -/
theorem tendsto_descFactorial_sub_div_pow (c ℓ : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n - c).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ) atTop (𝓝 1) := by
  induction ℓ with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ ℓ ih =>
    have hfac : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((c + ℓ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_div_atTop_nhds_zero_nat ((c + ℓ : ℕ) : ℝ)).const_sub 1
    have hmul := hfac.mul ih
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (max (c + ℓ) 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((n - c - ℓ : ℕ) : ℝ) = (n : ℝ) - ((c + ℓ : ℕ) : ℝ) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, pow_succ', mul_div_mul_comm, sub_div,
      div_self hn0]

/-- Normalized limit of `C_{2ℓ}`-copies in `K_{a, n - a}`:
`N(C_{2ℓ}, K_{a, n - a}) / n ^ ℓ → a.descFactorial ℓ / (2 * ℓ)` as `n → ∞`. -/
theorem tendsto_copyCount_completeBipartiteGraph_div_pow (a : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Tendsto
      (fun n : ℕ ↦
        ((completeBipartiteGraph (Fin a) (Fin (n - a))).copyCount (cycleGraph (2 * ℓ)) : ℝ) /
          (n : ℝ) ^ ℓ)
      atTop (𝓝 ((a.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)))) := by
  have heq : (fun n : ℕ ↦
      ((completeBipartiteGraph (Fin a) (Fin (n - a))).copyCount (cycleGraph (2 * ℓ)) : ℝ) /
        (n : ℝ) ^ ℓ) =
      fun n : ℕ ↦ ((a.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ))) *
        (((n - a).descFactorial ℓ : ℝ) / (n : ℝ) ^ ℓ) := by
    ext n; rw [cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin a (n - a) hℓ]; ring
  rw [heq]
  simpa only [mul_one] using
    (tendsto_descFactorial_sub_div_pow a ℓ).const_mul ((a.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)))

/-- Little-`o` asymptotic formula for `C_{2ℓ}`-copies in `K_{a, n - a}`. -/
theorem isLittleO_copyCount_completeBipartiteGraph_sub (a : ℕ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (fun n : ℕ ↦
      ((completeBipartiteGraph (Fin a) (Fin (n - a))).copyCount (cycleGraph (2 * ℓ)) : ℝ) -
        ((a.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ))) * (n : ℝ) ^ ℓ)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ℓ) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have ht := (tendsto_copyCount_completeBipartiteGraph_div_pow a hℓ).sub_const
      ((a.descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)))
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (n : ℝ) ^ ℓ ≠ 0)]
  · filter_upwards [eventually_ge_atTop 1] with n hn hzero
    exact absurd hzero (by positivity)

/-- Eventual asymptotic lower bound on `ex_bip(n, C_{2ℓ}, C_{2k})` for every `ε > 0`. -/
theorem eventually_le_bipartiteGeneralizedExtremalNumber_cycleGraph
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((k - 1).descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) - ε) * (n : ℝ) ^ ℓ ≤
        (bipartiteGeneralizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) : ℝ) := by
  have hev := (tendsto_order.mp (tendsto_copyCount_completeBipartiteGraph_div_pow (k - 1) hℓ)).1
    (((k - 1).descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) - ε) (by linarith)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have h1 := ((lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ ℓ)).mp hn).le
  rw [cast_copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin (k - 1) (n - (k - 1)) hℓ] at h1
  exact h1.trans (cast_descFactorial_div_le_bipartiteGeneralizedExtremalNumber hℓ k n)

/-- Eventual asymptotic lower bound on `ex(n, C_{2ℓ}, C_{2k})` for every `ε > 0`. -/
theorem eventually_le_generalizedExtremalNumber_cycleGraph
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (((k - 1).descFactorial ℓ : ℝ) / (2 * (ℓ : ℝ)) - ε) * (n : ℝ) ^ ℓ ≤
        (generalizedExtremalNumber n (cycleGraph (2 * ℓ)) (cycleGraph (2 * k)) : ℝ) := by
  filter_upwards [eventually_le_bipartiteGeneralizedExtremalNumber_cycleGraph hℓ k hε] with n hn
  exact hn.trans <| by
    exact_mod_cast bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber n
      (cycleGraph (2 * ℓ)) (cycleGraph (2 * k))

end LowerBoundsAndAsymptotics

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `K_{3, 3}` contains exactly `6` unlabelled copies of `C_6`. -/
theorem copyCount_cycleGraph_six_completeBipartiteGraph_fin_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).copyCount (cycleGraph 6) = 6 := by
  have h := copyCount_cycleGraph_two_mul_completeBipartiteGraph_fin 3 3 (ℓ := 3) (by decide)
  norm_num [Nat.descFactorial_succ] at h; exact h

/-- Positive freeness witness: `K_{3, 3}` is `C_8`-free. -/
theorem free_cycleGraph_eight_completeBipartiteGraph_fin_three :
    (cycleGraph 8).Free (completeBipartiteGraph (Fin 3) (Fin 3)) :=
  free_cycleGraph_two_mul_completeBipartiteGraph_fin (a := 3) (b := 3) (k := 4) (by decide)

/-- Positive extremal witness: `6 ≤ ex_bip(6, C_6, C_8)`. -/
theorem six_le_bipartiteGeneralizedExtremalNumber_six_eight :
    6 ≤ bipartiteGeneralizedExtremalNumber 6 (cycleGraph 6) (cycleGraph 8) := by
  simpa only [copyCount_cycleGraph_six_completeBipartiteGraph_fin_three] using
    copyCount_le_bipartiteGeneralizedExtremalNumber (n := 6) (H := cycleGraph 6)
      (F := cycleGraph 8) (G := completeBipartiteGraph (Fin 3) (Fin 3)) (by decide)
      (IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3))
      free_cycleGraph_eight_completeBipartiteGraph_fin_three

/-- Positive extremal witness: `6 ≤ ex(6, C_6, C_8)`. -/
theorem six_le_generalizedExtremalNumber_six_eight :
    6 ≤ generalizedExtremalNumber 6 (cycleGraph 6) (cycleGraph 8) :=
  six_le_bipartiteGeneralizedExtremalNumber_six_eight.trans
    (bipartiteGeneralizedExtremalNumber_le_generalizedExtremalNumber 6 _ _)

/-- Negative witness: `K_{3, 3}` is not `C_6`-free. -/
theorem not_free_cycleGraph_six_completeBipartiteGraph_fin_three :
    ¬ (cycleGraph 6).Free (completeBipartiteGraph (Fin 3) (Fin 3)) := fun hfree ↦ by
  have hzero := copyCount_eq_zero.mpr hfree
  rw [copyCount_cycleGraph_six_completeBipartiteGraph_fin_three] at hzero
  exact absurd hzero (by decide)

end Witnesses

end SimpleGraph
