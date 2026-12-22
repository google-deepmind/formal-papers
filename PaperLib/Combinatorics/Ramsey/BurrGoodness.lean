module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.ChromaticSurplus

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Burr's Ramsey Lower Bound, Connected Ramsey Goodness, and Chvátal–Harary's Theorem

This module formalizes Burr's universal chromatic-surplus lower bound for off-diagonal two-color
graph Ramsey numbers, the notion of connected Ramsey goodness (`SimpleGraph.IsRamseyGood`),
Chvátal's tree–clique goodness theorem, universal $K_2$-goodness of connected graphs, the
structural dichotomy for $2 K_2$-free simple graphs on arbitrary vertex types, and Chvátal and
Harary's exact evaluation of $R(G, 2 K_2)$ together with the complete characterization of
$2 K_2$-good connected graphs.

## Main declarations

- **Burr's Ramsey lower bound**: `SimpleGraph.Connected.burr_le_edgeRamseyNumber₂`,
  `SimpleGraph.Connected.burr_le_edgeRamseyNumber₂_of_hasNoIsolatedVertices`.
- **Connected Ramsey goodness and basic families**: `SimpleGraph.IsRamseyGood`,
  `SimpleGraph.isRamseyGood_def`, `SimpleGraph.isRamseyGood_iff`,
  `SimpleGraph.IsRamseyGood.connected`, `SimpleGraph.IsRamseyGood.chromaticSurplus_le`,
  `SimpleGraph.IsRamseyGood.edgeRamseyNumber₂_eq`, `SimpleGraph.Iso.isRamseyGood_iff`,
  `SimpleGraph.Connected.isRamseyGood_of_edgeRamseyNumber₂_le`,
  `SimpleGraph.IsTree.isRamseyGood_completeGraph`,
  `SimpleGraph.isRamseyGood_pathGraph_completeGraph`,
  `SimpleGraph.edgeRamseyNumber₂_completeGraph_two_le`,
  `SimpleGraph.Connected.isRamseyGood_completeGraph_two`,
  `SimpleGraph.Connected.edgeRamseyNumber₂_completeGraph_two`.
- **$2 K_2$-free dichotomy and Chvátal–Harary's theorem**:
  `SimpleGraph.not_cliqueUnion_two_two_isContained_iff`,
  `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_two_two_le_of_not_adj`,
  `SimpleGraph.Connected.isRamseyGood_cliqueUnion_two_two_of_not_adj`,
  `SimpleGraph.Connected.edgeRamseyNumber₂_cliqueUnion_two_two_of_not_adj`,
  `SimpleGraph.edgeRamseyNumber₂_top_cliqueUnion_two_two`,
  `SimpleGraph.edgeRamseyNumber₂_top_two_cliqueUnion_two_two`,
  `SimpleGraph.not_isRamseyGood_top_cliqueUnion_two_two`,
  `SimpleGraph.Connected.isRamseyGood_cliqueUnion_two_two_iff`,
  `SimpleGraph.Connected.edgeRamseyNumber₂_cliqueUnion_two_two_eq_iff`,
  `SimpleGraph.IsAcyclic.exists_ne_not_adj`,
  `SimpleGraph.IsTree.isRamseyGood_cliqueUnion_two_two`,
  `SimpleGraph.IsTree.edgeRamseyNumber₂_cliqueUnion_two_two`.

## References

* Sinan Hu, Yuejian Peng, *The Ramsey Number for a Forest versus Disjoint Union of Complete
  Graphs*, arXiv:2201.04884 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Private Helpers and Extremal Block Construction -/

private lemma not_isContained_of_card_lt {A B : Type*} [Finite B]
    {F : SimpleGraph A} {Γ : SimpleGraph B} (hlt : Nat.card B < Nat.card A) :
    ¬ F ⊑ Γ := by
  rintro ⟨f⟩
  exact hlt.not_ge (Nat.card_le_card_of_injective f f.injective)

private lemma finTwoMap_injective {α : Type*} {x y : α} (hxy : x ≠ y) :
    Function.Injective (fun i : Fin 2 ↦ if i = 0 then x else y) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, (hxy hij).elim, (hxy hij.symm).elim, rfl]

private lemma two_le_card_of_ne {V : Type*} [Finite V] {x y : V} (hxy : x ≠ y) :
    2 ≤ Nat.card V := by
  simpa using Nat.card_le_card_of_injective _ (finTwoMap_injective hxy)

private lemma exists_adj_of_connected_of_two_le_card {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (hV : 2 ≤ Nat.card V) : ∃ u v : V, G.Adj u v := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have : Unique V := _root_.uniqueOfSubsingleton hG.nonempty.some
    have h1 : Nat.card V = 1 := Nat.card_unique
    omega
  obtain ⟨u, v, huv⟩ := hnt
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ => exact ⟨_, _, hadj⟩

/-- Burr's extremal disjoint-clique graph on `Fin N₀`, where distinct vertices are adjacent if and
only if they lie in the same quotient block of size `a`. -/
private def burrBlockGraph (a N₀ : ℕ) : SimpleGraph (Fin N₀) where
  Adj u v := u ≠ v ∧ u.val / a = v.val / a
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma not_isContained_burrBlockGraph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {a N₀ : ℕ} (ha_eq : a = Nat.card V - 1) (ha : 0 < a) :
    ¬ G ⊑ burrBlockGraph a N₀ := by
  rintro ⟨f⟩
  have : Nonempty V := hG.nonempty
  have hV1 : 1 ≤ Nat.card V := Nat.card_pos
  let v₀ : V := hG.nonempty.some
  have hwalk : ∀ {u v : V}, G.Walk u v → (f u).val / a = (f v).val / a := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (f.toHom.map_adj hadj).2.trans ih
  have hconst : ∀ v : V, (f v).val / a = (f v₀).val / a :=
    fun v ↦ (hwalk (hG.preconnected v₀ v).some).symm
  let φ : V → Fin a := fun v ↦ ⟨(f v).val % a, Nat.mod_lt _ ha⟩
  have hφ : Function.Injective φ := by
    intro v₁ v₂ heq
    have hmod : (f v₁).val % a = (f v₂).val % a := congrArg Fin.val heq
    have hval : (f v₁).val = (f v₂).val := by
      rw [← Nat.div_add_mod (f v₁).val a, ← Nat.div_add_mod (f v₂).val a,
        hconst v₁, hconst v₂, hmod]
    exact f.injective (Fin.ext hval)
  have hle : Nat.card V ≤ Nat.card (Fin a) := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_fin] at hle
  omega

private lemma not_isContained_compl_burrBlockGraph {W : Type*} [Finite W] [Nonempty W]
    {H : SimpleGraph W} {a N₀ : ℕ} (ha : 0 < a)
    (hk2 : 2 ≤ H.chromaticNumber.toNat) (hs_le : H.chromaticSurplus - 1 ≤ a)
    (hN₀ : N₀ = a * (H.chromaticNumber.toNat - 1) + (H.chromaticSurplus - 1)) :
    ¬ H ⊑ (burrBlockGraph a N₀)ᶜ := by
  rintro ⟨f⟩
  set k := H.chromaticNumber.toNat
  set s := H.chromaticSurplus
  have hs1 : 1 ≤ s := one_le_chromaticSurplus H
  have hdiv_lt : ∀ u : Fin N₀, u.val / a < k := fun u ↦ by
    rw [Nat.div_lt_iff_lt_mul ha]
    have hu : u.val < a * (k - 1) + (s - 1) := hN₀ ▸ u.isLt
    have hmul : a * (k - 1) + a = k * a := by
      have hk_add : (k - 1) + 1 = k := by omega
      calc a * (k - 1) + a = a * ((k - 1) + 1) := by ring
        _ = k * a := by rw [hk_add, mul_comm]
    omega
  let c : (burrBlockGraph a N₀)ᶜ.Coloring (Fin k) :=
    Coloring.mk (fun u ↦ ⟨u.val / a, hdiv_lt u⟩) fun {u v} huv hq ↦ by
      rw [compl_adj] at huv; exact huv.2 ⟨huv.1, congrArg Fin.val hq⟩
  let cH : H.Coloring (Fin k) := c.comp f.toHom
  let i_last : Fin k := ⟨k - 1, by omega⟩
  have hsurp : s ≤ Nat.card {w : W // cH w = i_last} := chromaticSurplus_le_card_fiber cH i_last
  let ψ : {w : W // cH w = i_last} → Fin (s - 1) := fun ⟨w, hw⟩ ↦
    ⟨(f w).val - a * (k - 1), by
      have hfw_div : (f w).val / a = k - 1 := congrArg Fin.val hw
      have hfw_lt : (f w).val < a * (k - 1) + (s - 1) := hN₀ ▸ (f w).isLt
      have hdm := Nat.div_add_mod (f w).val a
      rw [hfw_div] at hdm; omega⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hsub : (f w₁).val - a * (k - 1) = (f w₂).val - a * (k - 1) := congrArg Fin.val heq
    have hdiv₁ : (f w₁).val / a = k - 1 := congrArg Fin.val hw₁
    have hdiv₂ : (f w₂).val / a = k - 1 := congrArg Fin.val hw₂
    have hdm₁ := Nat.div_add_mod (f w₁).val a
    have hdm₂ := Nat.div_add_mod (f w₂).val a
    rw [hdiv₁] at hdm₁; rw [hdiv₂] at hdm₂
    have hval : (f w₁).val = (f w₂).val := by omega
    exact Subtype.ext (f.injective (Fin.ext hval))
  have hcard := Nat.card_le_card_of_injective ψ hψ
  rw [Nat.card_fin] at hcard; omega

/-! ### 2. Burr's Ramsey Lower Bound -/

section BurrLowerBound

/-- **Burr's Ramsey lower bound (1981).** For any finite connected graph `G` on `V` and any finite
simple graph `H` on `W` with `H.chromaticSurplus ≤ Nat.card V`,
`(Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus ≤ edgeRamseyNumber₂ G H`. -/
theorem Connected.burr_le_edgeRamseyNumber₂ {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hv : H.chromaticSurplus ≤ Nat.card V) :
    (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus ≤
      edgeRamseyNumber₂ G H := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have hk : H.chromaticNumber.toNat = 0 := by simp
    rw [hk, chromaticSurplus_of_isEmpty]; simp
  · have hk1 : 1 ≤ H.chromaticNumber.toNat := one_le_chromaticNumber_toNat H
    have hs1 : 1 ≤ H.chromaticSurplus := one_le_chromaticSurplus H
    have : Nonempty V := hG.nonempty
    have hV1 : 1 ≤ Nat.card V := Nat.card_pos
    rcases eq_or_lt_of_le hk1 with hk_eq | hk2
    · have hsW : H.chromaticSurplus = Nat.card W :=
        chromaticSurplus_eq_card_of_chromaticNumber_toNat_eq_one hk_eq.symm
      have havoidG : ¬ G ⊑ (⊥ : SimpleGraph (Fin (H.chromaticSurplus - 1))) :=
        not_isContained_of_card_lt (by rw [Nat.card_fin]; omega)
      have havoidH : ¬ H ⊑ (⊥ : SimpleGraph (Fin (H.chromaticSurplus - 1)))ᶜ :=
        not_isContained_of_card_lt (by rw [Nat.card_fin]; omega)
      have hlt := lt_edgeRamseyNumber₂_of_avoid havoidG havoidH
      rw [Nat.card_fin] at hlt; rw [← hk_eq]; omega
    · rcases eq_or_lt_of_le hV1 with hV_eq | hV2
      · have hW1 : 1 ≤ Nat.card W := Nat.card_pos
        have havoidG : ¬ G ⊑ (⊥ : SimpleGraph (Fin 0)) :=
          not_isContained_of_card_lt (by rw [Nat.card_fin]; omega)
        have havoidH : ¬ H ⊑ (⊥ : SimpleGraph (Fin 0))ᶜ :=
          not_isContained_of_card_lt (by rw [Nat.card_fin]; omega)
        have hlt := lt_edgeRamseyNumber₂_of_avoid havoidG havoidH
        rw [Nat.card_fin] at hlt; rw [← hV_eq]; omega
      · let N₀ := (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + (H.chromaticSurplus - 1)
        have havoidG : ¬ G ⊑ burrBlockGraph (Nat.card V - 1) N₀ :=
          not_isContained_burrBlockGraph hG rfl (by omega)
        have havoidH : ¬ H ⊑ (burrBlockGraph (Nat.card V - 1) N₀)ᶜ :=
          not_isContained_compl_burrBlockGraph (by omega) hk2 (by omega) rfl
        have hlt := lt_edgeRamseyNumber₂_of_avoid havoidG havoidH
        rw [Nat.card_fin] at hlt; omega

/-- **Unconditional Burr lower bound for targets without isolated vertices.** If `G` is a finite
connected graph with `2 ≤ Nat.card V` and `H` is a finite nonempty simple graph without isolated
vertices, then Burr's lower bound holds unconditionally (even when
`Nat.card V < H.chromaticSurplus`). -/
theorem Connected.burr_le_edgeRamseyNumber₂_of_hasNoIsolatedVertices {V W : Type*}
    [Finite V] [Finite W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hV : 2 ≤ Nat.card V) (hH : H.HasNoIsolatedVertices) :
    (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus ≤
      edgeRamseyNumber₂ G H := by
  by_cases hv : H.chromaticSurplus ≤ Nat.card V
  · exact hG.burr_le_edgeRamseyNumber₂ hv
  · push Not at hv
    set k := H.chromaticNumber.toNat
    set s := H.chromaticSurplus
    have hk2 : 2 ≤ k := hH.two_le_chromaticNumber_toNat
    have hW1 : 1 ≤ Nat.card W := Nat.card_pos
    obtain ⟨u, v, huv⟩ := exists_adj_of_connected_of_two_le_card hG hV
    have havoidG : ¬ G ⊑ (⊥ : SimpleGraph (Fin (Nat.card W - 1))) := by
      rintro ⟨f⟩
      exact f.toHom.map_adj huv
    have havoidH : ¬ H ⊑ (⊥ : SimpleGraph (Fin (Nat.card W - 1)))ᶜ :=
      not_isContained_of_card_lt (by rw [Nat.card_fin]; omega)
    have hWR : Nat.card W ≤ edgeRamseyNumber₂ G H := by
      have hlt := lt_edgeRamseyNumber₂_of_avoid havoidG havoidH
      rw [Nat.card_fin] at hlt
      omega
    have hksW : k * s ≤ Nat.card W := chromaticNumber_toNat_mul_chromaticSurplus_le H
    have hmul : (Nat.card V - 1) * (k - 1) ≤ (s - 2) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) (by omega)
    have hid : (s - 2) * (k - 1) + s + 2 * (k - 1) = k * s := by
      have hk_eq : (k - 1) + 1 = k := by omega
      have hs_eq : (s - 2) + 2 = s := by omega
      calc (s - 2) * (k - 1) + s + 2 * (k - 1)
          = (s - 2) * (k - 1) + ((s - 2) + 2) + 2 * (k - 1) := by rw [hs_eq]
        _ = ((k - 1) + 1) * ((s - 2) + 2) := by ring
        _ = k * s := by rw [hk_eq, hs_eq]
    omega

end BurrLowerBound

/-! ### 3. Connected Ramsey Goodness, Chvátal's Theorem, and Universal K₂-Goodness -/

section RamseyGoodness

/-- A simple graph `G` on `V` is **Ramsey-good** (in the sense of Burr, 1981) for a simple graph
`H` on `W` if `G` is connected, `H.chromaticSurplus ≤ Nat.card V`, and the two-color Ramsey number
`edgeRamseyNumber₂ G H` attains Burr's lower bound
`(Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus`. -/
def IsRamseyGood {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.Connected ∧ H.chromaticSurplus ≤ Nat.card V ∧
    edgeRamseyNumber₂ G H =
      (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus

/-- Definitional unfolding of `SimpleGraph.IsRamseyGood`. -/
lemma isRamseyGood_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.IsRamseyGood H =
      (G.Connected ∧ H.chromaticSurplus ≤ Nat.card V ∧
        edgeRamseyNumber₂ G H =
          (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus) := by rfl

@[simp, grind =]
theorem isRamseyGood_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.IsRamseyGood H ↔
      G.Connected ∧ H.chromaticSurplus ≤ Nat.card V ∧
        edgeRamseyNumber₂ G H =
          (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus := by rfl

/-- Every Ramsey-good guest graph `G` is connected. -/
theorem IsRamseyGood.connected {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsRamseyGood H) : G.Connected := h.1

/-- If `G` is Ramsey-good for `H`, then `H.chromaticSurplus ≤ Nat.card V`. -/
theorem IsRamseyGood.chromaticSurplus_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsRamseyGood H) : H.chromaticSurplus ≤ Nat.card V := h.2.1

/-- Exact Ramsey-number evaluation extracted from `G.IsRamseyGood H`. -/
theorem IsRamseyGood.edgeRamseyNumber₂_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.IsRamseyGood H) :
    edgeRamseyNumber₂ G H =
      (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus := h.2.2

/-- Isomorphism invariance of connected Ramsey goodness in both graph arguments. -/
theorem Iso.isRamseyGood_iff {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    G.IsRamseyGood H ↔ G'.IsRamseyGood H' := by
  rw [SimpleGraph.isRamseyGood_iff, SimpleGraph.isRamseyGood_iff, eG.connected_iff,
    eH.chromaticSurplus_eq, Nat.card_congr eG.toEquiv, edgeRamseyNumber₂_eq_of_iso eG eH,
    congrArg ENat.toNat (chromaticNumber_congr eH)]

/-- Upper-bound criterion for Ramsey goodness: a finite connected graph `G` with
`H.chromaticSurplus ≤ Nat.card V` is `H`-good whenever `edgeRamseyNumber₂ G H` does not exceed
Burr's lower bound. -/
theorem Connected.isRamseyGood_of_edgeRamseyNumber₂_le {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected)
    (hv : H.chromaticSurplus ≤ Nat.card V)
    (hle : edgeRamseyNumber₂ G H ≤
      (Nat.card V - 1) * (H.chromaticNumber.toNat - 1) + H.chromaticSurplus) :
    G.IsRamseyGood H :=
  ⟨hG, hv, le_antisymm hle (hG.burr_le_edgeRamseyNumber₂ hv)⟩

/-- **Chvátal's tree–clique goodness theorem (1977).** Every finite tree `T` is Ramsey-good for
every nonempty complete graph `⊤ : SimpleGraph (Fin m)` (`1 ≤ m`). -/
theorem IsTree.isRamseyGood_completeGraph {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {m : ℕ} (hm : 1 ≤ m) :
    T.IsRamseyGood (⊤ : SimpleGraph (Fin m)) := by
  have : Nonempty V := hT.connected.nonempty
  refine ⟨hT.connected, ?_, ?_⟩
  · rw [chromaticSurplus_top_fin hm]
    exact Nat.card_pos
  · rw [hT.edgeRamseyNumber₂_completeGraph hm, chromaticSurplus_top_fin hm,
      chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast]

/-- Every finite nonempty path graph `pathGraph (t + 1)` is Ramsey-good for
`⊤ : SimpleGraph (Fin m)` (`1 ≤ m`). -/
theorem isRamseyGood_pathGraph_completeGraph (t : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (pathGraph (t + 1)).IsRamseyGood (⊤ : SimpleGraph (Fin m)) :=
  (isTree_pathGraph_add_one t).isRamseyGood_completeGraph hm

/-- For any finite simple graph `G` on `V`, the Ramsey number against `K_2` satisfies
`edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin 2)) ≤ Nat.card V`. -/
theorem edgeRamseyNumber₂_completeGraph_two_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin 2)) ≤ Nat.card V := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ
  by_cases htop : Γ = ⊤
  · subst htop
    cases nonempty_fintype V
    let e : V ≃ Fin (Nat.card V) :=
      (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
    exact Or.inl (isContained_top_iff.mpr ⟨e.toEmbedding⟩)
  · have hmiss : ∃ u v : Fin (Nat.card V), u ≠ v ∧ ¬ Γ.Adj u v := by
      by_contra! hall
      apply htop
      ext u v
      exact ⟨Γ.ne_of_adj, hall u v⟩
    obtain ⟨u, v, huv, hnadj⟩ := hmiss
    refine Or.inr ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {i j} hij ↦ ?_⟩,
      finTwoMap_injective huv⟩⟩
    rw [compl_adj]
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, ⟨huv, hnadj⟩, ⟨huv.symm, fun h ↦ hnadj h.symm⟩, (hij rfl).elim]

/-- **Universal `K_2`-goodness of connected graphs.** Every finite connected graph `G` is
Ramsey-good for `⊤ : SimpleGraph (Fin 2)`. -/
theorem Connected.isRamseyGood_completeGraph_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.IsRamseyGood (⊤ : SimpleGraph (Fin 2)) := by
  have : Nonempty V := hG.nonempty
  have hV1 : 1 ≤ Nat.card V := Nat.card_pos
  have hs : (⊤ : SimpleGraph (Fin 2)).chromaticSurplus = 1 :=
    chromaticSurplus_top_fin (by decide)
  have hk : (⊤ : SimpleGraph (Fin 2)).chromaticNumber.toNat = 2 := by
    rw [chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast]
  refine hG.isRamseyGood_of_edgeRamseyNumber₂_le (by rw [hs]; exact hV1) ?_
  refine (edgeRamseyNumber₂_completeGraph_two_le G).trans ?_
  rw [hk, hs]
  omega

/-- For every finite connected graph `G` on `V`,
`edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin 2)) = Nat.card V`. -/
theorem Connected.edgeRamseyNumber₂_completeGraph_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : edgeRamseyNumber₂ G (⊤ : SimpleGraph (Fin 2)) = Nat.card V := by
  have : Nonempty V := hG.nonempty
  have hV1 : 1 ≤ Nat.card V := Nat.card_pos
  have heq := hG.isRamseyGood_completeGraph_two.edgeRamseyNumber₂_eq
  rw [chromaticSurplus_top_fin (by decide), chromaticNumber_top, Fintype.card_fin,
    ENat.toNat_natCast] at heq
  omega

end RamseyGoodness

/-! ### 4. 2 K₂-Free Structural Dichotomy and Chvátal–Harary's Theorem -/

section ChvatalHararyTwoK2

private lemma cliqueUnion_two_two_isContained_iff_exists_disjoint_edges {U : Type*}
    {Γ : SimpleGraph U} :
    cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ Γ ↔
      ∃ x y u w : U, Γ.Adj x y ∧ Γ.Adj u w ∧ x ≠ u ∧ x ≠ w ∧ y ≠ u ∧ y ≠ w := by
  rw [cliqueUnion_two_isContained_iff]
  constructor
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    exact ⟨f 0, g 0, f 1, g 1, hadj 0, hadj 1,
      hf.ne (by decide), hfg 0 1, (hfg 1 0).symm, hg.ne (by decide)⟩
  · rintro ⟨x, y, u, w, hxy, huw, hxu, hxw, hyu, hyw⟩
    refine ⟨fun i ↦ if i = 0 then x else u, fun i ↦ if i = 0 then y else w,
      finTwoMap_injective hxu, finTwoMap_injective hyw, fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp
      exacts [hxy.ne, hxw, hyu.symm, huw.ne]
    · fin_cases i
      exacts [hxy, huw]

/-- **Structural dichotomy for `2 K_2`-free simple graphs.** A simple graph `Γ` on an arbitrary
vertex type `U` contains no copy of `2 K_2 = cliqueUnion (fun _ : Fin 2 ↦ 2)` if and only if
either every edge of `Γ` is incident to a single center vertex `c : U` (a star configuration), or
every edge of `Γ` has both endpoints inside a finite subset `S : Set U` of cardinality at most `3`
(a triangle-supported configuration). -/
theorem not_cliqueUnion_two_two_isContained_iff {U : Type*} {Γ : SimpleGraph U} :
    ¬ cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ Γ ↔
      (∃ c : U, ∀ ⦃u v : U⦄, Γ.Adj u v → u = c ∨ v = c) ∨
        (∃ S : Set U, S.Finite ∧ S.ncard ≤ 3 ∧ ∀ ⦃u v : U⦄, Γ.Adj u v → u ∈ S ∧ v ∈ S) := by
  rw [cliqueUnion_two_two_isContained_iff_exists_disjoint_edges]
  constructor
  · intro hno
    have hmeet : ∀ {a b p q : U}, Γ.Adj a b → Γ.Adj p q →
        a = p ∨ a = q ∨ b = p ∨ b = q := by
      intro a b p q hab hpq
      by_contra! hdisj
      exact hno ⟨a, b, p, q, hab, hpq, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2⟩
    by_cases hedge : ∃ x y : U, Γ.Adj x y
    · obtain ⟨x, y, hxy⟩ := hedge
      by_cases hx_star : ∀ ⦃u v : U⦄, Γ.Adj u v → u = x ∨ v = x
      · exact Or.inl ⟨x, hx_star⟩
      · push Not at hx_star
        obtain ⟨u, v, huv, hux, hvx⟩ := hx_star
        have hy_end : ∃ w : U, Γ.Adj y w ∧ w ≠ x := by
          rcases hmeet hxy huv with rfl | rfl | rfl | rfl
          · exact (hux rfl).elim
          · exact (hvx rfl).elim
          · exact ⟨v, huv, hvx⟩
          · exact ⟨u, huv.symm, hux⟩
        obtain ⟨w, hyw, hwx⟩ := hy_end
        by_cases hy_star : ∀ ⦃p q : U⦄, Γ.Adj p q → p = y ∨ q = y
        · exact Or.inl ⟨y, hy_star⟩
        · push Not at hy_star
          obtain ⟨p, q, hpq, hpy, hqy⟩ := hy_star
          have hxpq : x = p ∨ x = q := by
            rcases hmeet hxy hpq with h | h | rfl | rfl
            exacts [Or.inl h, Or.inr h, (hpy rfl).elim, (hqy rfl).elim]
          have hwpq : w = p ∨ w = q := by
            rcases hmeet hyw hpq with rfl | rfl | h | h
            exacts [(hpy rfl).elim, (hqy rfl).elim, Or.inl h, Or.inr h]
          have hxw : Γ.Adj x w := by
            rcases hxpq with rfl | rfl <;> rcases hwpq with rfl | rfl
            exacts [(hwx rfl).elim, hpq, hpq.symm, (hwx rfl).elim]
          let S : Set U := {x, y, w}
          have hSfin : S.Finite := by simp [S]
          have hScard : S.ncard ≤ 3 :=
            (Set.ncard_insert_le x {y, w}).trans
              (Nat.add_le_add_right ((Set.ncard_insert_le y {w}).trans (by simp)) 1)
          have hmem : ∀ {a b : U}, Γ.Adj a b → a ∈ S := by
            intro a b hab
            by_contra haS
            have hax : a ≠ x := fun h ↦ haS (by simp [S, h])
            have hay : a ≠ y := fun h ↦ haS (by simp [S, h])
            have haw : a ≠ w := fun h ↦ haS (by simp [S, h])
            have hbxy : b = x ∨ b = y := by
              rcases hmeet hab hxy with h | h | h | h
              exacts [(hax h).elim, (hay h).elim, Or.inl h, Or.inr h]
            have hbyw : b = y ∨ b = w := by
              rcases hmeet hab hyw with h | h | h | h
              exacts [(hay h).elim, (haw h).elim, Or.inl h, Or.inr h]
            have hbxw : b = x ∨ b = w := by
              rcases hmeet hab hxw with h | h | h | h
              exacts [(hax h).elim, (haw h).elim, Or.inl h, Or.inr h]
            rcases hbxy with rfl | rfl
            · rcases hbyw with hxy_eq | hxw_eq
              exacts [hxy.ne hxy_eq, hwx hxw_eq.symm]
            · rcases hbxw with hyx_eq | hyw_eq
              exacts [hxy.ne hyx_eq.symm, hyw.ne hyw_eq]
          exact Or.inr ⟨S, hSfin, hScard, fun _ _ hab ↦ ⟨hmem hab, hmem hab.symm⟩⟩
    · exact Or.inr ⟨∅, Set.finite_empty, by simp, fun u v huv ↦ (hedge ⟨u, v, huv⟩).elim⟩
  · rintro (⟨c, hc⟩ | ⟨S, hSfin, hScard, hS⟩) ⟨x, y, u, w, hxy, huw, hxu, hxw, hyu, hyw⟩
    · rcases hc hxy with rfl | rfl <;> rcases hc huw with rfl | rfl
      exacts [hxu rfl, hxw rfl, hyu rfl, hyw rfl]
    · have : Finite S := hSfin
      obtain ⟨hxS, hyS⟩ := hS hxy
      obtain ⟨huS, hwS⟩ := hS huw
      let φ : Fin 4 → S
        | 0 => ⟨x, hxS⟩
        | 1 => ⟨y, hyS⟩
        | 2 => ⟨u, huS⟩
        | 3 => ⟨w, hwS⟩
      have hφ : Function.Injective φ := by
        intro i j hij
        have hv : (φ i).val = (φ j).val := congrArg Subtype.val hij
        fin_cases i <;> fin_cases j <;> dsimp [φ] at hv
        exacts [rfl, (hxy.ne hv).elim, (hxu hv).elim, (hxw hv).elim,
          (hxy.ne hv.symm).elim, rfl, (hyu hv).elim, (hyw hv).elim,
          (hxu hv.symm).elim, (hyu hv.symm).elim, rfl, (huw.ne hv).elim,
          (hxw hv.symm).elim, (hyw hv.symm).elim, (huw.ne hv.symm).elim, rfl]
      have h4 : 4 ≤ S.ncard := by
        simpa using Nat.card_le_card_of_injective φ hφ
      omega

/-- **Chvátal–Harary upper bound (1972).** If a finite simple graph `G` on `V` is non-complete
(admitting two distinct non-adjacent vertices `x ≠ y`), then
`edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) ≤ Nat.card V + 1`. -/
theorem edgeRamseyNumber₂_cliqueUnion_two_two_le_of_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) ≤ Nat.card V + 1 := by
  classical
  cases nonempty_fintype V
  set n := Nat.card V
  have hn2 : 2 ≤ n := two_le_card_of_ne hxy
  have hcardV : Fintype.card V = n := Nat.card_eq_fintype_card.symm
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ
  rw [or_iff_not_imp_right]
  intro hfree
  rcases not_cliqueUnion_two_two_isContained_iff.mp hfree with ⟨c, hc⟩ | ⟨S, hSfin, hScard, hS⟩
  · have hU_card : Fintype.card {u : Fin (n + 1) // u ≠ c} = n := by
      have h1 : (Finset.univ.erase c).card + 1 = (Finset.univ : Finset (Fin (n + 1))).card :=
        Finset.card_erase_add_one (Finset.mem_univ c)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have heq : Fintype.card {u : Fin (n + 1) // u ≠ c} = (Finset.univ.erase c).card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ by simp)
      omega
    let e : V ≃ {u : Fin (n + 1) // u ≠ c} := Fintype.equivOfCardEq (hcardV.trans hU_card.symm)
    let f : V → Fin (n + 1) := fun v ↦ (e v).val
    have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
    refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, hf_inj⟩⟩
    by_contra hnot
    have hadjc : Γᶜ.Adj (f u) (f v) := (compl_adj _ _ _).mpr ⟨hf_inj.ne hadj.ne, hnot⟩
    rcases hc hadjc with hfc | hfc
    exacts [(e u).property hfc, (e v).property hfc]
  · let Sf : Finset (Fin (n + 1)) := hSfin.toFinset
    have hSf_le : Sf.card ≤ 3 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hScard
    have huniv_ge : 3 ≤ (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S', hSfS', -, hS'card⟩ :=
      Finset.exists_subsuperset_card_eq (Finset.subset_univ Sf) hSf_le huniv_ge
    have h1lt : 1 < S'.card := by omega
    obtain ⟨s₁, hs₁, s₂, hs₂, hs₁₂⟩ := Finset.one_lt_card.mp h1lt
    have hVrem_card : Fintype.card {v : V // v ≠ x ∧ v ≠ y} = n - 2 := by
      let Vrem : Finset V := (Finset.univ.erase x).erase y
      have hy_mem : y ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
      have h1 : Vrem.card + 1 = (Finset.univ.erase x).card :=
        Finset.card_erase_add_one hy_mem
      have h2 : (Finset.univ.erase x).card + 1 = (Finset.univ : Finset V).card :=
        Finset.card_erase_add_one (Finset.mem_univ x)
      rw [Finset.card_univ, hcardV] at h2
      have heq : Fintype.card {v : V // v ≠ x ∧ v ≠ y} = Vrem.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun v ↦ by simp [Vrem, and_comm])
      omega
    have hUrem_card : Fintype.card {u : Fin (n + 1) // u ∉ S'} = n - 2 := by
      let Urem : Finset (Fin (n + 1)) := Finset.univ \ S'
      have h1 : Urem.card = (Finset.univ : Finset (Fin (n + 1))).card - S'.card :=
        Finset.card_sdiff_of_subset (Finset.subset_univ S')
      rw [Finset.card_univ, Fintype.card_fin, hS'card] at h1
      have heq : Fintype.card {u : Fin (n + 1) // u ∉ S'} = Urem.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun u ↦ by simp [Urem])
      omega
    let ψ : {v : V // v ≠ x ∧ v ≠ y} ≃ {u : Fin (n + 1) // u ∉ S'} :=
      Fintype.equivOfCardEq (hVrem_card.trans hUrem_card.symm)
    let f : V → Fin (n + 1) := fun v ↦
      if hvx : v = x then s₁ else if hvy : v = y then s₂ else (ψ ⟨v, hvx, hvy⟩).val
    have hf_mem : ∀ z : V, f z ∈ S' ↔ z = x ∨ z = y := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [f, hs₁]
      · by_cases hzy : z = y
        · subst hzy; simp [f, hzx, hs₂]
        · simp [f, hzx, hzy, (ψ ⟨z, hzx, hzy⟩).property]
    have hf_inj : Function.Injective f := by
      intro u v huv
      by_cases huS : f u ∈ S'
      · have hvS : f v ∈ S' := huv ▸ huS
        rcases (hf_mem u).mp huS with rfl | rfl <;> rcases (hf_mem v).mp hvS with rfl | rfl
        · rfl
        · simp only [f, ↓reduceDIte, hxy.symm] at huv; exact (hs₁₂ huv).elim
        · simp only [f, hxy.symm, ↓reduceDIte] at huv; exact (hs₁₂ huv.symm).elim
        · rfl
      · have hvS : f v ∉ S' := huv ▸ huS
        have hu' : u ≠ x ∧ u ≠ y := by simpa [not_or] using (hf_mem u).not.mp huS
        have hv' : v ≠ x ∧ v ≠ y := by simpa [not_or] using (hf_mem v).not.mp hvS
        simp only [f, hu'.1, hu'.2, hv'.1, hv'.2, ↓reduceDIte] at huv
        exact congrArg Subtype.val (ψ.injective (Subtype.ext huv))
    refine ⟨⟨⟨f, fun {u v} hadj ↦ ?_⟩, hf_inj⟩⟩
    by_contra hnot
    have hadjc : Γᶜ.Adj (f u) (f v) := (compl_adj _ _ _).mpr ⟨hf_inj.ne hadj.ne, hnot⟩
    obtain ⟨hfu, hfv⟩ := hS hadjc
    have hfu' : f u ∈ S' := hSfS' ((Set.Finite.mem_toFinset hSfin).mpr hfu)
    have hfv' : f v ∈ S' := hSfS' ((Set.Finite.mem_toFinset hSfin).mpr hfv)
    rcases (hf_mem u).mp hfu' with rfl | rfl <;> rcases (hf_mem v).mp hfv' with rfl | rfl
    exacts [hadj.ne rfl, hnadj hadj, hnadj hadj.symm, hadj.ne rfl]

/-- **Chvátal–Harary goodness for connected non-complete graphs.** Every finite connected graph `G`
admitting two distinct non-adjacent vertices `x ≠ y` is Ramsey-good for `2 K_2`. -/
theorem Connected.isRamseyGood_cliqueUnion_two_two_of_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    G.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 2)) := by
  have hn2 : 2 ≤ Nat.card V := two_le_card_of_ne hxy
  have hs : (cliqueUnion (fun _ : Fin 2 ↦ 2)).chromaticSurplus = 2 :=
    chromaticSurplus_cliqueUnion_two (by decide)
  have hk : (cliqueUnion (fun _ : Fin 2 ↦ 2)).chromaticNumber.toNat = 2 :=
    chromaticNumber_toNat_cliqueUnion_two 2
  refine hG.isRamseyGood_of_edgeRamseyNumber₂_le (by rw [hs]; exact hn2) ?_
  refine (edgeRamseyNumber₂_cliqueUnion_two_two_le_of_not_adj hxy hnadj).trans ?_
  rw [hk, hs]; omega

/-- **Chvátal–Harary exact Ramsey formula (1972).** For every finite connected graph `G` on `V`
with two distinct non-adjacent vertices `x ≠ y`,
`edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1`. -/
theorem Connected.edgeRamseyNumber₂_cliqueUnion_two_two_of_not_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {x y : V} (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1 := by
  have hn2 : 2 ≤ Nat.card V := two_le_card_of_ne hxy
  have heq := (hG.isRamseyGood_cliqueUnion_two_two_of_not_adj hxy hnadj).edgeRamseyNumber₂_eq
  rw [chromaticNumber_toNat_cliqueUnion_two,
    chromaticSurplus_cliqueUnion_two (by decide)] at heq
  omega

/-- Exact evaluation `R(K_n, 2 K_2) = n + 2` for every complete graph of order `2 ≤ n`. -/
theorem edgeRamseyNumber₂_top_cliqueUnion_two_two {n : ℕ} (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin n)) (cliqueUnion (fun _ : Fin 2 ↦ 2)) = n + 2 := by
  rw [edgeRamseyNumber₂_comm, edgeRamseyNumber₂_cliqueUnion_two_top (by decide) hn]; omega

/-- Concrete evaluation `R(K_2, 2 K_2) = 4`. -/
theorem edgeRamseyNumber₂_top_two_cliqueUnion_two_two :
    edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 2)) (cliqueUnion (fun _ : Fin 2 ↦ 2)) = 4 :=
  edgeRamseyNumber₂_top_cliqueUnion_two_two (by decide)

/-- Complete graphs `⊤ : SimpleGraph (Fin n)` of order `2 ≤ n` are never Ramsey-good for `2 K_2`. -/
theorem not_isRamseyGood_top_cliqueUnion_two_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ (⊤ : SimpleGraph (Fin n)).IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 2)) := by
  intro hgood
  have heq := hgood.edgeRamseyNumber₂_eq
  rw [edgeRamseyNumber₂_top_cliqueUnion_two_two hn, Nat.card_fin,
    chromaticNumber_toNat_cliqueUnion_two,
    chromaticSurplus_cliqueUnion_two (by decide)] at heq
  omega

private lemma eq_top_and_iso_fin_of_forall_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hall : ∀ x y : V, x ≠ y → G.Adj x y) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Nat.card V)))) := by
  have htop : G = ⊤ := by
    ext x y
    exact ⟨G.ne_of_adj, hall x y⟩
  subst htop
  cases nonempty_fintype V
  let eV : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨Iso.completeGraph eV⟩

/-- **Chvátal–Harary characterization of `2 K_2`-goodness.** A finite connected graph `G` on at
least `2` vertices is Ramsey-good for `2 K_2` if and only if `G` is not complete. -/
theorem Connected.isRamseyGood_cliqueUnion_two_two_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    G.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 2)) ↔ ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
  refine ⟨fun hgood ↦ ?_, fun ⟨x, y, hxy, hnadj⟩ ↦
    hG.isRamseyGood_cliqueUnion_two_two_of_not_adj hxy hnadj⟩
  by_contra! hall
  obtain ⟨eG⟩ := eq_top_and_iso_fin_of_forall_adj hall
  exact not_isRamseyGood_top_cliqueUnion_two_two hV ((eG.isRamseyGood_iff Iso.refl).mp hgood)

/-- A finite connected graph `G` on at least `2` vertices satisfies
`edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1` if and only if `G` is not
complete. -/
theorem Connected.edgeRamseyNumber₂_cliqueUnion_two_two_eq_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 2 ≤ Nat.card V) :
    edgeRamseyNumber₂ G (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1 ↔
      ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
  refine ⟨fun heq ↦ ?_, fun ⟨x, y, hxy, hnadj⟩ ↦
    hG.edgeRamseyNumber₂_cliqueUnion_two_two_of_not_adj hxy hnadj⟩
  by_contra! hall
  obtain ⟨eG⟩ := eq_top_and_iso_fin_of_forall_adj hall
  have htop := edgeRamseyNumber₂_top_cliqueUnion_two_two hV
  rw [← edgeRamseyNumber₂_eq_of_iso eG Iso.refl, heq] at htop
  omega

/-- Every acyclic graph on a vertex type `V` with `3 ≤ Nat.card V` contains two distinct
non-adjacent vertices. -/
theorem IsAcyclic.exists_ne_not_adj {V : Type*} {T : SimpleGraph V}
    (hT : T.IsAcyclic) (hV : 3 ≤ Nat.card V) :
    ∃ x y : V, x ≠ y ∧ ¬ T.Adj x y := by
  have hfin : Finite V := by
    by_contra hinf
    have : Infinite V := not_finite_iff_infinite.mp hinf
    have h0 : Nat.card V = 0 := Nat.card_eq_zero_of_infinite
    omega
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hV
  let emb : Fin 3 ↪ V := (Fin.castLEEmb hV).trans (Fintype.equivFin V).symm.toEmbedding
  have h01 : emb 0 ≠ emb 1 := emb.injective.ne (by decide)
  have h12 : emb 1 ≠ emb 2 := emb.injective.ne (by decide)
  have h02 : emb 0 ≠ emb 2 := emb.injective.ne (by decide)
  by_cases h1 : T.Adj (emb 0) (emb 1)
  · by_cases h2 : T.Adj (emb 1) (emb 2)
    · refine ⟨emb 0, emb 2, h02, fun h3 ↦ ?_⟩
      let p : T.Walk (emb 0) (emb 2) := .cons h1 h2.toWalk
      have hp : p.IsPath := h2.isPath_toWalk.cons (by simp [h01, h02])
      exact h12 (hT.eq_snd_of_adj_start hp h3 p.end_mem_support).symm
    · exact ⟨emb 1, emb 2, h12, h2⟩
  · exact ⟨emb 0, emb 1, h01, h1⟩

/-- Every finite tree `T` on at least `3` vertices is Ramsey-good for `2 K_2`. -/
theorem IsTree.isRamseyGood_cliqueUnion_two_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Nat.card V) :
    T.IsRamseyGood (cliqueUnion (fun _ : Fin 2 ↦ 2)) := by
  obtain ⟨x, y, hxy, hnadj⟩ := hT.isAcyclic.exists_ne_not_adj hV
  exact hT.connected.isRamseyGood_cliqueUnion_two_two_of_not_adj hxy hnadj

/-- For every finite tree `T` on at least `3` vertices,
`edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1`. -/
theorem IsTree.edgeRamseyNumber₂_cliqueUnion_two_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hV : 3 ≤ Nat.card V) :
    edgeRamseyNumber₂ T (cliqueUnion (fun _ : Fin 2 ↦ 2)) = Nat.card V + 1 := by
  obtain ⟨x, y, hxy, hnadj⟩ := hT.isAcyclic.exists_ne_not_adj hV
  exact hT.connected.edgeRamseyNumber₂_cliqueUnion_two_two_of_not_adj hxy hnadj

end ChvatalHararyTwoK2

end SimpleGraph
