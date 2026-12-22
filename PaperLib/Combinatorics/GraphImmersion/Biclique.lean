module

public import PaperLib.Combinatorics.GraphImmersion.Clique
public import PaperLib.Combinatorics.GraphImmersion.Conjectures
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover
public import PaperLib.Combinatorics.SimpleGraph.CriticalComplement
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Biclique and Split-Biclique Immersions, Conjectures, and Critical-Complement Lifting

This module develops reusable theory for biclique (`completeBipartiteGraph`) and
split-biclique (`splitBiclique`) immersions, the Woodall–Seymour and Split-Biclique Immersion
conjectures, and Gallai critical-complement lifting for graphs with independence number at most
`2` under standard Lean axioms:

1. **Split-biclique graphs and conjectures (`def:gi_bic_split_conjectures`)**:
   - `SimpleGraph.splitBiclique`: the split-biclique graph $K_{m,n}^m$ on `Fin m ⊕ Fin n` with a
     clique on the left `Fin m`, an independent set on the right `Fin n`, and all cross-edges.
   - `SimpleGraph.WoodallSeymourConjecture` and `SimpleGraph.SplitBicliqueImmersionConjecture`,
     with `_def`, `@[simp, grind =] _iff_fin`, universe-polymorphic `_iff` / elimination APIs,
     and conditional implications from `SimpleGraph.HadwigerConjecture` and
     `SimpleGraph.VergaraChiConjecture`.
2. **Biclique immersion combinators and unconditional $\ell = 1$ cases
   (`prop:gi_bic_combinators`)**:
   - Symmetry `completeBipartiteGraphSymmIso` ($K_{a,b} \simeq_g K_{b,a}$) and
     `HasImmersion.completeBipartiteGraph_symm` / `hasImmersion_completeBipartiteGraph_comm`.
   - Order antitonicity `HasImmersion.completeBipartiteGraph_anti_le`, clique-to-split-biclique
     and clique-to-biclique specializations, and complete-join gluing
     `hasImmersion_completeBipartiteGraph_add_of_isCompleteBetween`.
   - Elementary degree lower bound `chromaticNumber_toNat_sub_one_le_maxDegree` and unconditional
     $\ell = 1$ verifications of both conjectures (`hasMinor_completeBipartiteGraph_one_sub_one`,
     `hasStrongTotallyOddImmersion_splitBiclique_one_sub_one`, etc.).
3. **Gallai critical-complement lifting (`thm:gi_bic_vergara_lifting`)**:
   - `SimpleGraph.vergaraChiConjecture_iff_vergaraNConjecture` (Vergara's equivalence, weak),
   - `SimpleGraph.strongVergaraChiConjecture_iff_strongVergaraNConjecture` (strong Vergara
     equivalence),
   - `SimpleGraph.forall_indepNum_le_two_hasCliqueMinor_chromaticNumber_iff` (Plummer–Stiebitz–Toft
     equivalence for $\alpha \le 2$),
   - `SimpleGraph.hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half`
     (biclique $n$-to-$\chi$ lifting principle).
4. **Nontrivial benchmarks and sharpness witnesses (`rem:gi_bic_witnesses`)**:
   - `splitBiclique 2 2` vs `K₄` separation, $\ell = 1$ join witness on `cycleGraph 5`, and
     `cycleGraph 5` sharpness for Woodall–Seymour / split-biclique parameters.

## Main declarations

* `SimpleGraph.splitBiclique`, `SimpleGraph.splitBiclique_def`, `SimpleGraph.splitBiclique_adj`,
  `SimpleGraph.completeBipartiteGraph_le_splitBiclique`, `SimpleGraph.splitBiclique_le_top`,
  `SimpleGraph.splitBicliqueOneIsoCompleteBipartite`.
* `SimpleGraph.WoodallSeymourConjecture`, `SimpleGraph.SplitBicliqueImmersionConjecture`,
  `SimpleGraph.HadwigerConjecture.woodallSeymourConjecture`,
  `SimpleGraph.VergaraChiConjecture.splitBicliqueImmersionConjecture`.
* `SimpleGraph.completeBipartiteGraphSymmIso`,
  `SimpleGraph.HasImmersion.completeBipartiteGraph_symm`,
  `SimpleGraph.hasImmersion_completeBipartiteGraph_comm`,
  `SimpleGraph.HasImmersion.completeBipartiteGraph_anti_le`,
  `SimpleGraph.HasCliqueImmersion.hasImmersion_splitBiclique`,
  `SimpleGraph.HasCliqueImmersion.hasImmersion_completeBipartiteGraph`,
  `SimpleGraph.hasImmersion_completeBipartiteGraph_add_of_isCompleteBetween`.
* `SimpleGraph.chromaticNumber_toNat_sub_one_le_maxDegree`,
  `SimpleGraph.hasStrongTotallyOddImmersion_splitBiclique_one_sub_one`,
  `SimpleGraph.hasMinor_completeBipartiteGraph_one_sub_one`.
* `SimpleGraph.vergaraChiConjecture_iff_vergaraNConjecture`,
  `SimpleGraph.strongVergaraChiConjecture_iff_strongVergaraNConjecture`,
  `SimpleGraph.forall_indepNum_le_two_hasCliqueMinor_chromaticNumber_iff`,
  `SimpleGraph.hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half`.

## References

* Rong Chen, Zijian Deng, *A simple proof of the existence of complete bipartite graph immersion
  in graphs with independence number two*, arXiv:2412.04522 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Split-Biclique Graphs and Open Conjectures -/

section SplitBicliqueAndConjectures

/-- The **split-biclique graph** $K_{m,n}^m$ on `Fin m ⊕ Fin n`, obtained from the disjoint union
of a clique $K_m$ on the left part and an independent set $\overline{K_n}$ on the right part by
adding all cross-edges between the two parts. -/
def splitBiclique (m n : ℕ) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm.symm u v := by
    cases u <;> cases v <;> simp [ne_comm]
  loopless.irrefl u := by
    cases u <;> simp

/-- Definitional expansion of `SimpleGraph.splitBiclique`. -/
lemma splitBiclique_def (m n : ℕ) :
    splitBiclique m n =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inl j => i ≠ j
          | Sum.inl _, Sum.inr _ => True
          | Sum.inr _, Sum.inl _ => True
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> simp_all [ne_comm]⟩
        loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.splitBiclique`. -/
@[grind =]
lemma splitBiclique_adj {m n : ℕ} (u v : Fin m ⊕ Fin n) :
    (splitBiclique m n).Adj u v ↔
      match u, v with
      | Sum.inl i, Sum.inl j => i ≠ j
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => True
      | Sum.inr _, Sum.inr _ => False := Iff.rfl

@[simp]
lemma splitBiclique_adj_inl_inl {m n : ℕ} (i j : Fin m) :
    (splitBiclique m n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp]
lemma splitBiclique_adj_inl_inr {m n : ℕ} (i : Fin m) (j : Fin n) :
    (splitBiclique m n).Adj (Sum.inl i) (Sum.inr j) := trivial

@[simp]
lemma splitBiclique_adj_inr_inl {m n : ℕ} (i : Fin n) (j : Fin m) :
    (splitBiclique m n).Adj (Sum.inr i) (Sum.inl j) := trivial

@[simp]
lemma not_splitBiclique_adj_inr_inr {m n : ℕ} (i j : Fin n) :
    ¬ (splitBiclique m n).Adj (Sum.inr i) (Sum.inr j) := id

/-- The complete bipartite graph `K_{m,n}` is a spanning subgraph of `splitBiclique m n`. -/
theorem completeBipartiteGraph_le_splitBiclique (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≤ splitBiclique m n := by
  intro u v huv
  cases u <;> cases v <;> simp_all

/-- `splitBiclique m n` is a spanning subgraph of the complete graph on `Fin m ⊕ Fin n`. -/
theorem splitBiclique_le_top (m n : ℕ) :
    splitBiclique m n ≤ (⊤ : SimpleGraph (Fin m ⊕ Fin n)) := fun _ _ h ↦ h.ne

/-- For $m = 1$, `splitBiclique 1 n` is isomorphic to `completeBipartiteGraph (Fin 1) (Fin n)`. -/
def splitBicliqueOneIsoCompleteBipartite (n : ℕ) :
    splitBiclique 1 n ≃g completeBipartiteGraph (Fin 1) (Fin n) where
  toEquiv := Equiv.refl _
  map_rel_iff' {u v} := by
    cases u with
    | inl i => cases v with
      | inl j =>
        fin_cases i; fin_cases j
        simp
      | inr j => simp
    | inr i => cases v with
      | inl j => simp
      | inr j => simp

/-- **Woodall–Seymour Conjecture** (Woodall 2001; Seymour 2016; Kostochka–Prince 2010): every
finite simple graph $G$ contains $K_{\ell, \chi(G) - \ell}$ as a minor for every integer $\ell$ with
$1 \le \ell < \chi(G)$. Defined on `Fin n` (with universe-polymorphic characterization
`SimpleGraph.woodallSeymourConjecture_iff`). -/
def WoodallSeymourConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
    1 ≤ ℓ → ℓ < G.chromaticNumber.toNat →
      IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) G

lemma woodallSeymourConjecture_def :
    WoodallSeymourConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        1 ≤ ℓ → ℓ < G.chromaticNumber.toNat →
          IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) G := rfl

@[simp, grind =]
lemma woodallSeymourConjecture_iff_fin :
    WoodallSeymourConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        1 ≤ ℓ → ℓ < G.chromaticNumber.toNat →
          IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) G := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.WoodallSeymourConjecture`. -/
theorem woodallSeymourConjecture_iff.{u} :
    WoodallSeymourConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (ℓ : ℕ),
        1 ≤ ℓ → ℓ < G.chromaticNumber.toNat →
          IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) G := by
  refine ⟨fun h V _ G ℓ h1 hlt ↦ ?_, fun h n G ℓ h1 hlt ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ℓ h1
      (by simpa [chromaticNumber_congr iso] using hlt)
    rw [chromaticNumber_congr iso] at hfin
    exact (iso.isMinor_congr_right).mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ℓ h1
      ((chromaticNumber_congr iso).symm ▸ hlt)
    rw [chromaticNumber_congr iso] at hu
    exact (iso.isMinor_congr_right).mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.WoodallSeymourConjecture`. -/
theorem WoodallSeymourConjecture.isMinor_completeBipartiteGraph.{u}
    (h : WoodallSeymourConjecture) {V : Type u} [Finite V] (G : SimpleGraph V) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hlt : ℓ < G.chromaticNumber.toNat) :
    IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ))) G := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact woodallSeymourConjecture_iff.{u}.mp h V G ℓ h1 hlt

/-- **Split-Biclique Immersion Conjecture** (Chen–Deng 2024): every finite simple graph $G$ with
$\alpha(G) \le 2$ contains $K_{\ell, \chi(G) - \ell}^\ell$ as an immersion for every integer
$\ell$ with $1 \le \ell$ and $2\ell \le \chi(G)$. -/
def SplitBicliqueImmersionConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
    G.indepNum ≤ 2 → 1 ≤ ℓ → 2 * ℓ ≤ G.chromaticNumber.toNat →
      G.HasImmersion (splitBiclique ℓ (G.chromaticNumber.toNat - ℓ))

lemma splitBicliqueImmersionConjecture_def :
    SplitBicliqueImmersionConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        G.indepNum ≤ 2 → 1 ≤ ℓ → 2 * ℓ ≤ G.chromaticNumber.toNat →
          G.HasImmersion (splitBiclique ℓ (G.chromaticNumber.toNat - ℓ)) := rfl

@[simp, grind =]
lemma splitBicliqueImmersionConjecture_iff_fin :
    SplitBicliqueImmersionConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ℓ : ℕ),
        G.indepNum ≤ 2 → 1 ≤ ℓ → 2 * ℓ ≤ G.chromaticNumber.toNat →
          G.HasImmersion (splitBiclique ℓ (G.chromaticNumber.toNat - ℓ)) := Iff.rfl

/-- Universe-polymorphic characterization of `SimpleGraph.SplitBicliqueImmersionConjecture`. -/
theorem splitBicliqueImmersionConjecture_iff.{u} :
    SplitBicliqueImmersionConjecture ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (ℓ : ℕ),
        G.indepNum ≤ 2 → 1 ≤ ℓ → 2 * ℓ ≤ G.chromaticNumber.toNat →
          G.HasImmersion (splitBiclique ℓ (G.chromaticNumber.toNat - ℓ)) := by
  refine ⟨fun h V _ G ℓ hα h1 h2 ↦ ?_, fun h n G ℓ hα h1 h2 ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := Iso.comap e.symm G
    have hα' : (G.comap e.symm).indepNum ≤ 2 := (indepNum_congr iso) ▸ hα
    have hfin := h (Fintype.card V) (G.comap e.symm) ℓ hα' h1
      (by simpa [chromaticNumber_congr iso] using h2)
    rw [chromaticNumber_congr iso] at hfin
    exact (iso.hasImmersion_iff).mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := Iso.comap Equiv.ulift.{u} G
    have hα' : (G.comap Equiv.ulift.{u}).indepNum ≤ 2 := (indepNum_congr iso) ▸ hα
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ℓ hα' h1
      ((chromaticNumber_congr iso).symm ▸ h2)
    rw [chromaticNumber_congr iso] at hu
    exact (iso.hasImmersion_iff).mp hu

/-- Universe-polymorphic elimination of `SimpleGraph.SplitBicliqueImmersionConjecture`. -/
theorem SplitBicliqueImmersionConjecture.hasImmersion_splitBiclique.{u}
    (h : SplitBicliqueImmersionConjecture) {V : Type u} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 2) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 * ℓ ≤ G.chromaticNumber.toNat) :
    G.HasImmersion (splitBiclique ℓ (G.chromaticNumber.toNat - ℓ)) := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  exact splitBicliqueImmersionConjecture_iff.{u}.mp h V G ℓ hα h1 h2

end SplitBicliqueAndConjectures

/-! ### 2. Biclique Immersion Combinators and Unconditional $\ell = 1$ Cases -/

section BicliqueCombinators

variable {V : Type*}

/-- Canonical part-swapping isomorphism `completeBipartiteGraph α β ≃g completeBipartiteGraph β α`.
-/
def completeBipartiteGraphSymmIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp

/-- Biclique immersion is symmetric in the two parts. -/
theorem HasImmersion.completeBipartiteGraph_symm {G : SimpleGraph V} {α β : Type*}
    (h : G.HasImmersion (completeBipartiteGraph α β)) :
    G.HasImmersion (completeBipartiteGraph β α) :=
  (Iso.hasImmersion_iff_right (G := G) (completeBipartiteGraphSymmIso α β)).mp h

/-- Biclique strong immersion is symmetric in the two parts. -/
theorem HasStrongImmersion.completeBipartiteGraph_symm {G : SimpleGraph V} {α β : Type*}
    (h : G.HasStrongImmersion (completeBipartiteGraph α β)) :
    G.HasStrongImmersion (completeBipartiteGraph β α) :=
  (Iso.hasStrongImmersion_iff_right (G := G) (completeBipartiteGraphSymmIso α β)).mp h

/-- Biclique immersion symmetry biconditional. -/
theorem hasImmersion_completeBipartiteGraph_comm (G : SimpleGraph V) (α β : Type*) :
    G.HasImmersion (completeBipartiteGraph α β) ↔ G.HasImmersion (completeBipartiteGraph β α) :=
  Iso.hasImmersion_iff_right (G := G) (completeBipartiteGraphSymmIso α β)

/-- Biclique immersion is antitone in both part sizes (`Fin a₁`, `Fin b₁` vs `Fin a₂`, `Fin b₂`). -/
theorem HasImmersion.completeBipartiteGraph_anti_le {G : SimpleGraph V} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (h : G.HasImmersion (completeBipartiteGraph (Fin a₂) (Fin b₂))) :
    G.HasImmersion (completeBipartiteGraph (Fin a₁) (Fin b₁)) := by
  let ψ : completeBipartiteGraph (Fin a₁) (Fin b₁) →g completeBipartiteGraph (Fin a₂) (Fin b₂) :=
    { toFun := Sum.map (Fin.castLEEmb ha) (Fin.castLEEmb hb)
      map_rel' := by
        intro u v huv
        cases u <;> cases v <;> simp_all }
  have hψ : Function.Injective ψ := by
    intro u v huv
    cases u <;> cases v <;> simp only [ψ] at huv
    · exact congrArg Sum.inl (Fin.castLEEmb ha |>.injective (Sum.inl.inj huv))
    · exact False.elim (by cases huv)
    · exact False.elim (by cases huv)
    · exact congrArg Sum.inr (Fin.castLEEmb hb |>.injective (Sum.inr.inj huv))
  exact h.comapHom ψ hψ

private def splitBicliqueHomTop {m n k : ℕ} (hk : m + n ≤ k) :
    splitBiclique m n →g (⊤ : SimpleGraph (Fin k)) :=
  let φ : Fin m ⊕ Fin n → Fin k := fun x ↦ Fin.castLE hk (finSumFinEquiv x)
  have hφ : Function.Injective φ :=
    (Fin.castLEEmb hk).injective.comp finSumFinEquiv.injective
  ⟨φ, fun h ↦ hφ.ne h.ne⟩

/-- A `K_k`-immersion with `m + n ≤ k` yields an immersion of `splitBiclique m n`. -/
theorem HasCliqueImmersion.hasImmersion_splitBiclique {G : SimpleGraph V} {m n k : ℕ}
    (hk : m + n ≤ k) (h : G.HasCliqueImmersion k) : G.HasImmersion (splitBiclique m n) :=
  h.comapHom (splitBicliqueHomTop hk)
    ((Fin.castLEEmb hk).injective.comp finSumFinEquiv.injective)

/-- A strong `K_k`-immersion with `m + n ≤ k` yields a strong immersion of `splitBiclique m n`. -/
theorem HasStrongCliqueImmersion.hasStrongImmersion_splitBiclique {G : SimpleGraph V} {m n k : ℕ}
    (hk : m + n ≤ k) (h : G.HasStrongCliqueImmersion k) :
    G.HasStrongImmersion (splitBiclique m n) :=
  h.comapHom (splitBicliqueHomTop hk)
    ((Fin.castLEEmb hk).injective.comp finSumFinEquiv.injective)

/-- A strong totally odd `K_k`-immersion with `m + n ≤ k` yields a strong totally odd immersion of
`splitBiclique m n`. -/
theorem HasStrongTotallyOddCliqueImmersion.hasStrongTotallyOddImmersion_splitBiclique
    {G : SimpleGraph V} {m n k : ℕ} (hk : m + n ≤ k)
    (h : G.HasStrongTotallyOddCliqueImmersion k) :
    G.HasStrongTotallyOddImmersion (splitBiclique m n) :=
  h.comapHom (splitBicliqueHomTop hk)
    ((Fin.castLEEmb hk).injective.comp finSumFinEquiv.injective)

/-- A `K_k`-immersion with `a + b ≤ k` yields an immersion of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem HasCliqueImmersion.hasImmersion_completeBipartiteGraph {G : SimpleGraph V} {a b k : ℕ}
    (hk : a + b ≤ k) (h : G.HasCliqueImmersion k) :
    G.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) :=
  (h.hasImmersion_splitBiclique hk).mono_left (completeBipartiteGraph_le_splitBiclique a b)

/-- A strong `K_k`-immersion with `a + b ≤ k` yields a strong immersion of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem HasStrongCliqueImmersion.hasStrongImmersion_completeBipartiteGraph {G : SimpleGraph V}
    {a b k : ℕ} (hk : a + b ≤ k) (h : G.HasStrongCliqueImmersion k) :
    G.HasStrongImmersion (completeBipartiteGraph (Fin a) (Fin b)) :=
  (h.hasStrongImmersion_splitBiclique hk).mono_left (completeBipartiteGraph_le_splitBiclique a b)

/-- A strong totally odd `K_k`-immersion with `a + b ≤ k` yields a strong totally odd immersion of
`completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem HasStrongTotallyOddCliqueImmersion.hasStrongTotallyOddImmersion_completeBipartiteGraph
    {G : SimpleGraph V} {a b k : ℕ} (hk : a + b ≤ k)
    (h : G.HasStrongTotallyOddCliqueImmersion k) :
    G.HasStrongTotallyOddImmersion (completeBipartiteGraph (Fin a) (Fin b)) :=
  (h.hasStrongTotallyOddImmersion_splitBiclique hk).mono_left
    (completeBipartiteGraph_le_splitBiclique a b)

private abbrev bicliqueJoinBranch {V : Type*} {A B : Set V} {a₁ a₂ b₁ b₂ : ℕ}
    (fA : Fin a₁ ⊕ Fin b₁ → A) (fB : Fin a₂ ⊕ Fin b₂ → B) :
    (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂) → V
  | Sum.inl (Sum.inl i) => (fA (Sum.inl i)).val
  | Sum.inl (Sum.inr i) => (fB (Sum.inl i)).val
  | Sum.inr (Sum.inl j) => (fA (Sum.inr j)).val
  | Sum.inr (Sum.inr j) => (fB (Sum.inr j)).val

private lemma bicliqueJoinBranch_injective {V : Type*} {A B : Set V} {a₁ a₂ b₁ b₂ : ℕ}
    {fA : Fin a₁ ⊕ Fin b₁ → A} {fB : Fin a₂ ⊕ Fin b₂ → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB) (hdisj : Disjoint A B) :
    Function.Injective (bicliqueJoinBranch fA fB) := by
  intro x y hxy
  rcases x with (i | i) | (j | j) <;> rcases y with (i' | i') | (j' | j') <;>
    dsimp [bicliqueJoinBranch] at hxy
  · exact congrArg (Sum.inl ∘ Sum.inl) (by
      have := hfA (Subtype.ext hxy); exact Sum.inl.inj this)
  · exact (Set.disjoint_left.mp hdisj (fA (Sum.inl i)).property (hxy ▸ (fB
      (Sum.inl i')).property)).elim
  · exact absurd (hfA (Subtype.ext hxy)) (by simp)
  · exact (Set.disjoint_left.mp hdisj (fA (Sum.inl i)).property (hxy ▸ (fB
      (Sum.inr j')).property)).elim
  · exact (Set.disjoint_left.mp hdisj (hxy ▸ (fA (Sum.inl i')).property) (fB
      (Sum.inl i)).property).elim
  · exact congrArg (Sum.inl ∘ Sum.inr) (by
      have := hfB (Subtype.ext hxy); exact Sum.inl.inj this)
  · exact (Set.disjoint_left.mp hdisj (hxy ▸ (fA (Sum.inr j')).property) (fB
      (Sum.inl i)).property).elim
  · exact absurd (hfB (Subtype.ext hxy)) (by simp)
  · exact absurd (hfA (Subtype.ext hxy)) (by simp)
  · exact (Set.disjoint_left.mp hdisj (fA (Sum.inr j)).property (hxy ▸ (fB
      (Sum.inl i')).property)).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (by
      have := hfA (Subtype.ext hxy); exact Sum.inr.inj this)
  · exact (Set.disjoint_left.mp hdisj (fA (Sum.inr j)).property (hxy ▸ (fB
      (Sum.inr j')).property)).elim
  · exact (Set.disjoint_left.mp hdisj (hxy ▸ (fA (Sum.inl i')).property) (fB
      (Sum.inr j)).property).elim
  · exact absurd (hfB (Subtype.ext hxy)) (by simp)
  · exact (Set.disjoint_left.mp hdisj (hxy ▸ (fA (Sum.inr j')).property) (fB
      (Sum.inr j)).property).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (by
      have := hfB (Subtype.ext hxy); exact Sum.inr.inj this)

private abbrev induceValHomB {V : Type*} (G : SimpleGraph V) (S : Set V) : G.induce S →g G :=
  ⟨Subtype.val, fun h ↦ h⟩

private def bicliqueJoinWalk {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {a₁ a₂ b₁ b₂ : ℕ} (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a₁ ⊕ Fin b₁ → A} {fB : Fin a₂ ⊕ Fin b₂ → B}
    (PA : ∀ ⦃u v : Fin a₁ ⊕ Fin b₁⦄,
      (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u v →
        (G.induce A).Walk (fA u) (fA v))
    (PB : ∀ ⦃u v : Fin a₂ ⊕ Fin b₂⦄,
      (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u v →
        (G.induce B).Walk (fB u) (fB v))
    ⦃u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)⦄
    (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v) :
    G.Walk (bicliqueJoinBranch fA fB u) (bicliqueJoinBranch fA fB v) :=
  match u, v with
  | Sum.inl (Sum.inl i), Sum.inr (Sum.inl j) =>
      (PA (by simp : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj (.inl i) (.inr j))).map
        (induceValHomB G A)
  | Sum.inr (Sum.inl j), Sum.inl (Sum.inl i) =>
      (PA (by simp : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj (.inr j) (.inl i))).map
        (induceValHomB G A)
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inr j) =>
      (PB (by simp : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj (.inl i) (.inr j))).map
        (induceValHomB G B)
  | Sum.inr (Sum.inr j), Sum.inl (Sum.inr i) =>
      (PB (by simp : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj (.inr j) (.inl i))).map
        (induceValHomB G B)
  | Sum.inl (Sum.inl i), Sum.inr (Sum.inr j) =>
      (hcomp (fA (.inl i)).val (fA (.inl i)).property (fB (.inr j)).val (fB
          (.inr j)).property).toWalk
  | Sum.inr (Sum.inr j), Sum.inl (Sum.inl i) =>
      (hcomp (fA (.inl i)).val (fA (.inl i)).property (fB (.inr j)).val (fB
          (.inr j)).property).symm.toWalk
  | Sum.inl (Sum.inr i), Sum.inr (Sum.inl j) =>
      (hcomp (fA (.inr j)).val (fA (.inr j)).property (fB (.inl i)).val (fB
          (.inl i)).property).symm.toWalk
  | Sum.inr (Sum.inl j), Sum.inl (Sum.inr i) =>
      (hcomp (fA (.inr j)).val (fA (.inr j)).property (fB (.inl i)).val (fB
          (.inl i)).property).toWalk
  | Sum.inl _, Sum.inl _ => False.elim (by simp at h)
  | Sum.inr _, Sum.inr _ => False.elim (by simp at h)

private lemma bicliqueJoinWalk_mem_edges_subset {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : S} {p : (G.induce S).Walk x y} {e : Sym2 V}
    (he : e ∈ (p.map (induceValHomB G S)).edges) {z : V} (hz : z ∈ e) : z ∈ S := by
  rw [Walk.edges_map, List.mem_map] at he
  rcases he with ⟨e', _, rfl⟩
  rcases e' with ⟨u, v⟩
  rw [Sym2.map_mk, Sym2.mem_iff] at hz
  rcases hz with rfl | rfl <;> exact Subtype.prop _

private lemma bicliqueJoinWalk_isPath {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {a₁ a₂ b₁ b₂ : ℕ} (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a₁ ⊕ Fin b₁ → A} {fB : Fin a₂ ⊕ Fin b₂ → B}
    {PA : ∀ ⦃u v : Fin a₁ ⊕ Fin b₁⦄,
      (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u v →
        (G.induce A).Walk (fA u) (fA v)}
    {PB : ∀ ⦃u v : Fin a₂ ⊕ Fin b₂⦄,
      (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u v →
        (G.induce B).Walk (fB u) (fB v)}
    (hPA : ∀ ⦃u v⦄ (h : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u v), (PA h).IsPath)
    (hPB : ∀ ⦃u v⦄ (h : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u v), (PB h).IsPath)
    ⦃u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)⦄
    (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v) :
    (bicliqueJoinWalk hcomp PA PB h).IsPath := by
  cases u with
  | inl u' => cases u' with
    | inl i => cases v with
      | inl _ => exact False.elim (by simp at h)
      | inr v' => cases v' with
        | inl j => exact (hPA _).map Subtype.val_injective
        | inr j => exact Walk.IsPath.of_adj _
    | inr i => cases v with
      | inl _ => exact False.elim (by simp at h)
      | inr v' => cases v' with
        | inl j => exact Walk.IsPath.of_adj _
        | inr j => exact (hPB _).map Subtype.val_injective
  | inr u' => cases u' with
    | inl j => cases v with
      | inl v' => cases v' with
        | inl i => exact (hPA _).map Subtype.val_injective
        | inr i => exact Walk.IsPath.of_adj _
      | inr _ => exact False.elim (by simp at h)
    | inr j => cases v with
      | inl v' => cases v' with
        | inl i => exact Walk.IsPath.of_adj _
        | inr i => exact (hPB _).map Subtype.val_injective
      | inr _ => exact False.elim (by simp at h)

private lemma bicliqueJoinWalk_disj {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {a₁ a₂ b₁ b₂ : ℕ} (hdisj : Disjoint A B) (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {fA : Fin a₁ ⊕ Fin b₁ → A} {fB : Fin a₂ ⊕ Fin b₂ → B}
    (hfA : Function.Injective fA) (hfB : Function.Injective fB)
    {PA : ∀ ⦃u v : Fin a₁ ⊕ Fin b₁⦄,
      (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u v →
        (G.induce A).Walk (fA u) (fA v)}
    {PB : ∀ ⦃u v : Fin a₂ ⊕ Fin b₂⦄,
      (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u v →
        (G.induce B).Walk (fB u) (fB v)}
    (hDA : ∀ ⦃u₁ v₁ u₂ v₂⦄
      (h₁ : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u₁ v₁)
      (h₂ : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (PA h₁).edges → e ∉ (PA h₂).edges)
    (hDB : ∀ ⦃u₁ v₁ u₂ v₂⦄
      (h₁ : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u₁ v₁)
      (h₂ : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ e, e ∈ (PB h₁).edges → e ∉ (PB h₂).edges)
    ⦃u₁ v₁ u₂ v₂ : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)⦄
    (h₁ : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u₁ v₁)
    (h₂ : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) (e : Sym2 V)
    (he₁ : e ∈ (bicliqueJoinWalk hcomp PA PB h₁).edges)
    (he₂ : e ∈ (bicliqueJoinWalk hcomp PA PB h₂).edges) : False := by
  have hinj := bicliqueJoinBranch_injective hfA hfB hdisj
  have hd := Set.disjoint_left.mp hdisj
  let kind : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂) →
      (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂) → Fin 3
    | .inl (.inl _), .inr (.inl _) | .inr (.inl _), .inl (.inl _) => 0
    | .inl (.inr _), .inr (.inr _) | .inr (.inr _), .inl (.inr _) => 1
    | _, _ => 2
  have hmem_e : ∀ {x y : V} (hadj : G.Adj x y), e ∈ hadj.toWalk.edges → e = s(x, y) := by
    intro x y hadj h; simpa [Adj.toWalk] using h
  have hcross_eq : ∀ {u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)}
      (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v),
      kind u v = 2 →
      ∃ x ∈ A, ∃ y ∈ B,
        e ∈ (bicliqueJoinWalk hcomp PA PB h).edges →
        e = s(x, y) ∧ e = s(bicliqueJoinBranch fA fB u, bicliqueJoinBranch fA fB v) := by
    intro u v h hkind
    rcases u with (i | i) | (j | j) <;> rcases v with (i' | i') | (j' | j') <;>
      dsimp only [kind] at hkind
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by contradiction)
    · refine ⟨_, (fA (.inl i)).property, _, (fB (.inr j')).property, fun he ↦ ?_⟩
      have he' := hmem_e _ he; exact ⟨he', he'⟩
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · refine ⟨_, (fA (.inr j')).property, _, (fB (.inl i)).property, fun he ↦ ?_⟩
      have he' := hmem_e _ he; exact ⟨he'.trans Sym2.eq_swap, he'⟩
    · exact False.elim (by contradiction)
    · exact False.elim (by contradiction)
    · refine ⟨_, (fA (.inr j)).property, _, (fB (.inl i')).property, fun he ↦ ?_⟩
      have he' := hmem_e _ he; exact ⟨he', he'⟩
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · refine ⟨_, (fA (.inl i')).property, _, (fB (.inr j)).property, fun he ↦ ?_⟩
      have he' := hmem_e _ he; exact ⟨he'.trans Sym2.eq_swap, he'⟩
    · exact False.elim (by contradiction)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
  have hA_sub : ∀ {u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)}
      (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v),
      kind u v = 0 → ∀ {z : V}, z ∈ e →
        e ∈ (bicliqueJoinWalk hcomp PA PB h).edges → z ∈ A := by
    intro u v h hkind z hz he
    rcases u with (i | i) | (j | j) <;> rcases v with (i' | i') | (j' | j') <;>
      dsimp only [kind] at hkind <;> try contradiction
    · exact bicliqueJoinWalk_mem_edges_subset he hz
    · exact bicliqueJoinWalk_mem_edges_subset he hz
  have hB_sub : ∀ {u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)}
      (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v),
      kind u v = 1 → ∀ {z : V}, z ∈ e →
        e ∈ (bicliqueJoinWalk hcomp PA PB h).edges → z ∈ B := by
    intro u v h hkind z hz he
    rcases u with (i | i) | (j | j) <;> rcases v with (i' | i') | (j' | j') <;>
      dsimp only [kind] at hkind <;> try contradiction
    · exact bicliqueJoinWalk_mem_edges_subset he hz
    · exact bicliqueJoinWalk_mem_edges_subset he hz
  have h01 : kind u₁ v₁ = 0 → kind u₂ v₂ = 1 → False := fun k1 k2 ↦ by
    rcases e with ⟨x, y⟩
    exact hd (hA_sub h₁ k1 (Sym2.mem_mk_left x y) he₁)
      (hB_sub h₂ k2 (Sym2.mem_mk_left x y) he₂)
  have h10 : kind u₁ v₁ = 1 → kind u₂ v₂ = 0 → False := fun k1 k2 ↦ by
    rcases e with ⟨x, y⟩
    exact hd (hA_sub h₂ k2 (Sym2.mem_mk_left x y) he₂)
      (hB_sub h₁ k1 (Sym2.mem_mk_left x y) he₁)
  have h02 : kind u₁ v₁ = 0 → kind u₂ v₂ = 2 → False := fun k1 k2 ↦ by
    obtain ⟨_, _, _, hyB, hf⟩ := hcross_eq h₂ k2
    obtain ⟨heq, _⟩ := hf he₂
    exact hd (hA_sub h₁ k1 (heq ▸ Sym2.mem_mk_right _ _) he₁) hyB
  have h20 : kind u₁ v₁ = 2 → kind u₂ v₂ = 0 → False := fun k1 k2 ↦ by
    obtain ⟨_, _, _, hyB, hf⟩ := hcross_eq h₁ k1
    obtain ⟨heq, _⟩ := hf he₁
    exact hd (hA_sub h₂ k2 (heq ▸ Sym2.mem_mk_right _ _) he₂) hyB
  have h12 : kind u₁ v₁ = 1 → kind u₂ v₂ = 2 → False := fun k1 k2 ↦ by
    obtain ⟨_, hxA, _, _, hf⟩ := hcross_eq h₂ k2
    obtain ⟨heq, _⟩ := hf he₂
    exact hd hxA (hB_sub h₁ k1 (heq ▸ Sym2.mem_mk_left _ _) he₁)
  have h21 : kind u₁ v₁ = 2 → kind u₂ v₂ = 1 → False := fun k1 k2 ↦ by
    obtain ⟨_, hxA, _, _, hf⟩ := hcross_eq h₁ k1
    obtain ⟨heq, _⟩ := hf he₁
    exact hd hxA (hB_sub h₂ k2 (heq ▸ Sym2.mem_mk_left _ _) he₂)
  have h_in_A : ∀ {u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)}
      (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v),
      kind u v = 0 → e ∈ (bicliqueJoinWalk hcomp PA PB h).edges →
      ∃ (u' v' : Fin a₁ ⊕ Fin b₁)
        (h' : (completeBipartiteGraph (Fin a₁) (Fin b₁)).Adj u' v')
        (e' : Sym2 A),
        u = Sum.map Sum.inl Sum.inl u' ∧ v = Sum.map Sum.inl Sum.inl v' ∧
        e = Sym2.map Subtype.val e' ∧ e' ∈ (PA h').edges := by
    intro u v h hkind he
    rcases u with (i | i) | (j | j) <;> rcases v with (i' | i') | (j' | j') <;>
      dsimp only [kind] at hkind <;> try contradiction
    · dsimp only [bicliqueJoinWalk] at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact ⟨.inl i, .inr j', by simp, e', rfl, rfl, rfl, he'⟩
    · dsimp only [bicliqueJoinWalk] at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact ⟨.inr j, .inl i', by simp, e', rfl, rfl, rfl, he'⟩
  have h_in_B : ∀ {u v : (Fin a₁ ⊕ Fin a₂) ⊕ (Fin b₁ ⊕ Fin b₂)}
      (h : (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)).Adj u v),
      kind u v = 1 → e ∈ (bicliqueJoinWalk hcomp PA PB h).edges →
      ∃ (u' v' : Fin a₂ ⊕ Fin b₂)
        (h' : (completeBipartiteGraph (Fin a₂) (Fin b₂)).Adj u' v')
        (e' : Sym2 B),
        u = Sum.map Sum.inr Sum.inr u' ∧ v = Sum.map Sum.inr Sum.inr v' ∧
        e = Sym2.map Subtype.val e' ∧ e' ∈ (PB h').edges := by
    intro u v h hkind he
    rcases u with (i | i) | (j | j) <;> rcases v with (i' | i') | (j' | j') <;>
      dsimp only [kind] at hkind <;> try contradiction
    · dsimp only [bicliqueJoinWalk] at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact ⟨.inl i, .inr j', by simp, e', rfl, rfl, rfl, he'⟩
    · dsimp only [bicliqueJoinWalk] at he
      rw [Walk.edges_map, List.mem_map] at he
      rcases he with ⟨e', he', rfl⟩
      exact ⟨.inr j, .inl i', by simp, e', rfl, rfl, rfl, he'⟩
  have h00 : kind u₁ v₁ = 0 → kind u₂ v₂ = 0 → False := fun k1 k2 ↦ by
    obtain ⟨u₁', v₁', h₁', e₁', rfl, rfl, heq1, he₁'⟩ := h_in_A h₁ k1 he₁
    obtain ⟨u₂', v₂', h₂', e₂', rfl, rfl, heq2, he₂'⟩ := h_in_A h₂ k2 he₂
    have heq : e₁' = e₂' := Sym2.map.injective Subtype.val_injective (heq1.symm.trans heq2)
    have hne' : s(u₁', v₁') ≠ s(u₂', v₂') := fun h ↦ hne (by
      rw [Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨congrArg _ h1', congrArg _ h2'⟩
      · right; exact ⟨congrArg _ h1', congrArg _ h2'⟩)
    exact hDA h₁' h₂' hne' e₁' he₁' (heq ▸ he₂')
  have h11 : kind u₁ v₁ = 1 → kind u₂ v₂ = 1 → False := fun k1 k2 ↦ by
    obtain ⟨u₁', v₁', h₁', e₁', rfl, rfl, heq1, he₁'⟩ := h_in_B h₁ k1 he₁
    obtain ⟨u₂', v₂', h₂', e₂', rfl, rfl, heq2, he₂'⟩ := h_in_B h₂ k2 he₂
    have heq : e₁' = e₂' := Sym2.map.injective Subtype.val_injective (heq1.symm.trans heq2)
    have hne' : s(u₁', v₁') ≠ s(u₂', v₂') := fun h ↦ hne (by
      rw [Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · left; exact ⟨congrArg _ h1', congrArg _ h2'⟩
      · right; exact ⟨congrArg _ h1', congrArg _ h2'⟩)
    exact hDB h₁' h₂' hne' e₁' he₁' (heq ▸ he₂')
  have h22 : kind u₁ v₁ = 2 → kind u₂ v₂ = 2 → False := fun k1 k2 ↦ by
    obtain ⟨_, _, _, _, hf1⟩ := hcross_eq h₁ k1
    obtain ⟨_, _, _, _, hf2⟩ := hcross_eq h₂ k2
    exact hne (Sym2.map.injective hinj ((hf1 he₁).2.symm.trans (hf2 he₂).2))
  rcases hq1 : kind u₁ v₁ with ⟨k1, hk1_lt⟩
  rcases hq2 : kind u₂ v₂ with ⟨k2, hk2_lt⟩
  match k1, k2 with
  | 0, 0 => exact h00 hq1 hq2
  | 0, 1 => exact h01 hq1 hq2
  | 0, 2 => exact h02 hq1 hq2
  | 1, 0 => exact h10 hq1 hq2
  | 1, 1 => exact h11 hq1 hq2
  | 1, 2 => exact h12 hq1 hq2
  | 2, 0 => exact h20 hq1 hq2
  | 2, 1 => exact h21 hq1 hq2
  | 2, 2 => exact h22 hq1 hq2
  | _ + 3, _ => exact absurd hk1_lt (by omega)
  | _, _ + 3 => exact absurd hk2_lt (by omega)

/-- **Complete-join gluing for biclique immersions**: if disjoint sets `A` and `B` are complete to
each other in `G`, `G[A]` immerses `K_{a₁, b₁}`, and `G[B]` immerses `K_{a₂, b₂}`, then `G`
immerses `K_{a₁ + a₂, b₁ + b₂}`. -/
theorem hasImmersion_completeBipartiteGraph_add_of_isCompleteBetween
    {G : SimpleGraph V} {A B : Set V} {a₁ a₂ b₁ b₂ : ℕ}
    (hdisj : Disjoint A B) (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasImmersion (completeBipartiteGraph (Fin a₁) (Fin b₁)))
    (hB : (G.induce B).HasImmersion (completeBipartiteGraph (Fin a₂) (Fin b₂))) :
    G.HasImmersion (completeBipartiteGraph (Fin (a₁ + a₂)) (Fin (b₁ + b₂))) := by
  rcases hA with ⟨fA, hfA, PA, _, hPA_path, hPA_disj⟩
  rcases hB with ⟨fB, hfB, PB, _, hPB_path, hPB_disj⟩
  have hsum : G.HasImmersion (completeBipartiteGraph (Fin a₁ ⊕ Fin a₂) (Fin b₁ ⊕ Fin b₂)) :=
    ⟨bicliqueJoinBranch fA fB,
      IsImmersion.of_unsymmetrized (bicliqueJoinBranch_injective hfA hfB hdisj)
        (bicliqueJoinWalk hcomp PA PB) (bicliqueJoinWalk_isPath hcomp hPA_path hPB_path)
        (bicliqueJoinWalk_disj hdisj hcomp hfA hfB hPA_disj hPB_disj)⟩
  exact (Iso.hasImmersion_iff_right (G := G)
    (completeBipartiteGraphCongr finSumFinEquiv finSumFinEquiv)).mp hsum

/-- Hadwiger's Conjecture implies the Woodall–Seymour Conjecture. -/
theorem HadwigerConjecture.woodallSeymourConjecture (h : HadwigerConjecture) :
    WoodallSeymourConjecture := by
  intro n G ℓ h1 hlt
  have hkm : G.HasCliqueMinor G.chromaticNumber.toNat := h n G
  let φ : Fin ℓ ⊕ Fin (G.chromaticNumber.toNat - ℓ) → Fin G.chromaticNumber.toNat :=
    fun x ↦ Fin.castLE (by omega) (finSumFinEquiv x)
  have hφ : Function.Injective φ :=
    (Fin.castLEEmb (by omega : ℓ + (G.chromaticNumber.toNat - ℓ) ≤ G.chromaticNumber.toNat)
      ).injective.comp finSumFinEquiv.injective
  have hsub : IsMinor (completeBipartiteGraph (Fin ℓ) (Fin (G.chromaticNumber.toNat - ℓ)))
      (completeGraph (Fin G.chromaticNumber.toNat)) :=
    IsMinor.of_injective_of_adj hφ (fun {u v} huv ↦ hφ.ne huv.ne)
  exact hsub.trans hkm

/-- Vergara's $\chi$-Conjecture implies the Split-Biclique Immersion Conjecture. -/
theorem VergaraChiConjecture.splitBicliqueImmersionConjecture (h : VergaraChiConjecture) :
    SplitBicliqueImmersionConjecture := by
  intro n G ℓ hα h1 h2
  have himm : G.HasCliqueImmersion G.chromaticNumber.toNat :=
    h.hasCliqueImmersion_of_indepNum_le_two hα
  exact himm.hasImmersion_splitBiclique (by omega)

/-- Elementary degree bound: for every finite simple graph `G`, `χ(G).toNat - 1 ≤ Δ(G)`. -/
theorem chromaticNumber_toNat_sub_one_le_maxDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber.toNat - 1 ≤ G.maxDegree := by
  have hle : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
    G.chromaticNumber_le_degeneracy_add_one.trans
      (by exact_mod_cast Nat.add_le_add_right G.degeneracy_le_maxDegree 1)
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hnat : G.chromaticNumber.toNat ≤ G.maxDegree + 1 := by
    rw [← ENat.natCast_toNat hne, Nat.cast_le] at hle
    exact hle
  omega

/-- Unconditional $\ell = 1$ verification of the Split-Biclique Immersion Conjecture (for any finite
graph `G` with `2 ≤ χ(G).toNat`): `G` contains a strong totally odd immersion of
`splitBiclique 1 (χ(G).toNat - 1)` as a subgraph copy around a maximum-degree vertex. -/
theorem hasStrongTotallyOddImmersion_splitBiclique_one_sub_one [Finite V]
    (G : SimpleGraph V) (hχ : 2 ≤ G.chromaticNumber.toNat) :
    G.HasStrongTotallyOddImmersion (splitBiclique 1 (G.chromaticNumber.toNat - 1)) := by
  classical
  have := Fintype.ofFinite V
  have hne_V : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [chromaticNumber_eq_zero_of_isEmpty] at hχ
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hdeg : G.chromaticNumber.toNat - 1 ≤ (G.neighborFinset v₀).card := by
    rw [card_neighborFinset_eq_degree, ← hv₀]
    exact G.chromaticNumber_toNat_sub_one_le_maxDegree
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg
  let e : Fin (G.chromaticNumber.toNat - 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let f : Fin 1 ⊕ Fin (G.chromaticNumber.toNat - 1) → V
    | Sum.inl _ => v₀
    | Sum.inr j => (e j).val
  have hS_adj : ∀ j : Fin (G.chromaticNumber.toNat - 1), G.Adj v₀ (e j).val := fun j ↦
    (mem_neighborFinset G v₀ (e j).val).mp (hS_sub (e j).property)
  have hf_inj : Function.Injective f := by
    intro u v huv
    cases u with
    | inl i => cases v with
      | inl i' => exact congrArg Sum.inl (Subsingleton.elim i i')
      | inr j' => exact False.elim ((hS_adj j').ne huv)
    | inr j => cases v with
      | inl i' => exact False.elim ((hS_adj j).ne huv.symm)
      | inr j' => exact congrArg Sum.inr (e.injective (Subtype.ext huv))
  let φ : completeBipartiteGraph (Fin 1) (Fin (G.chromaticNumber.toNat - 1)) →g G :=
    ⟨f, by
      intro u v huv
      cases u <;> cases v <;> simp at huv
      · exact hS_adj _
      · exact (hS_adj _).symm⟩
  have hK : G.HasStrongTotallyOddImmersion
      (completeBipartiteGraph (Fin 1) (Fin (G.chromaticNumber.toNat - 1))) :=
    (Copy.hasStrongTotallyOddImmersion ⟨φ, hf_inj⟩)
  exact (Iso.hasStrongTotallyOddImmersion_iff_right
    (G := G) (splitBicliqueOneIsoCompleteBipartite (G.chromaticNumber.toNat - 1))).mpr hK

/-- Unconditional $\ell = 1$ verification of `completeBipartiteGraph 1 (χ(G).toNat - 1)` immersion.
-/
theorem hasStrongTotallyOddImmersion_completeBipartiteGraph_one_sub_one [Finite V]
    (G : SimpleGraph V) (hχ : 2 ≤ G.chromaticNumber.toNat) :
    G.HasStrongTotallyOddImmersion
      (completeBipartiteGraph (Fin 1) (Fin (G.chromaticNumber.toNat - 1))) :=
  (hasStrongTotallyOddImmersion_splitBiclique_one_sub_one G hχ).mono_left
    (completeBipartiteGraph_le_splitBiclique 1 (G.chromaticNumber.toNat - 1))

/-- Unconditional $\ell = 1$ verification of the Woodall–Seymour Conjecture: every finite simple
graph with `2 ≤ χ(G).toNat` contains `completeBipartiteGraph (Fin 1) (Fin (χ(G).toNat - 1))` as a
subgraph and hence as a minor. -/
theorem hasMinor_completeBipartiteGraph_one_sub_one [Finite V] (G : SimpleGraph V)
    (hχ : 2 ≤ G.chromaticNumber.toNat) :
    IsMinor (completeBipartiteGraph (Fin 1) (Fin (G.chromaticNumber.toNat - 1))) G := by
  classical
  have := Fintype.ofFinite V
  have hne_V : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [chromaticNumber_eq_zero_of_isEmpty] at hχ
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hdeg : G.chromaticNumber.toNat - 1 ≤ (G.neighborFinset v₀).card := by
    rw [card_neighborFinset_eq_degree, ← hv₀]
    exact G.chromaticNumber_toNat_sub_one_le_maxDegree
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdeg
  let e : Fin (G.chromaticNumber.toNat - 1) ≃ S :=
    (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let f : Fin 1 ⊕ Fin (G.chromaticNumber.toNat - 1) → V
    | Sum.inl _ => v₀
    | Sum.inr j => (e j).val
  have hS_adj : ∀ j : Fin (G.chromaticNumber.toNat - 1), G.Adj v₀ (e j).val := fun j ↦
    (mem_neighborFinset G v₀ (e j).val).mp (hS_sub (e j).property)
  have hf_inj : Function.Injective f := by
    intro u v huv
    cases u with
    | inl i => cases v with
      | inl i' => exact congrArg Sum.inl (Subsingleton.elim i i')
      | inr j' => exact False.elim ((hS_adj j').ne huv)
    | inr j => cases v with
      | inl i' => exact False.elim ((hS_adj j).ne huv.symm)
      | inr j' => exact congrArg Sum.inr (e.injective (Subtype.ext huv))
  refine IsMinor.of_injective_of_adj hf_inj ?_
  intro u v huv
  cases u <;> cases v <;> simp at huv
  · exact hS_adj _
  · exact (hS_adj _).symm

end BicliqueCombinators

/-! ### 3. Gallai Critical-Complement Lifting and Vergara's Equivalence -/

section CriticalComplementLifting

private lemma indepNum_induce_le_local {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).indepNum ≤ G.indepNum := by
  rw [← cliqueNum_compl, ← cliqueNum_compl, ← induce_compl]
  exact Gᶜ.cliqueNum_induce_le S

private lemma chromaticNumber_toNat_le_of_embedding {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.chromaticNumber.toNat ≤ H.chromaticNumber.toNat := by
  have hle : G.chromaticNumber ≤ H.chromaticNumber := chromaticNumber_mono_of_hom f.toHom
  have hfin : H.chromaticNumber ≠ ⊤ := by
    cases nonempty_fintype W
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) H.chromaticNumber_le_card
  have hfinG : G.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  rwa [← ENat.natCast_toNat hfinG, ← ENat.natCast_toNat hfin, Nat.cast_le] at hle

private lemma eq_top_of_indepNum_le_one_local {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

private lemma critical_connected_compl_indepNum_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hcrit : G.IsVertexCritical k)
    (hconn : Gᶜ.Connected) (hα : G.indepNum ≤ 2) :
    G.indepNum = 2 ∧ k ≤ (Fintype.card V + 1) / 2 := by
  have hgallai := hcrit.two_mul_sub_one_le_card_of_connected_compl hconn
  have hcard : 3 ≤ Fintype.card V := by omega
  have hnot_top : G ≠ ⊤ := by
    intro htop
    subst htop
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hreach := hconn.preconnected u v
    rcases hreach with ⟨w⟩
    cases w with
    | nil => exact huv rfl
    | cons hadj _ =>
      have hadj' : (⊤ : SimpleGraph V)ᶜ.Adj u _ := hadj
      simp at hadj'
  have h2_le : 2 ≤ G.indepNum := by
    by_contra hlt
    exact hnot_top (eq_top_of_indepNum_le_one_local (by omega))
  exact ⟨le_antisymm hα h2_le, by omega⟩

private lemma critical_lifting_induce.{u} {P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop}
    (hmono : ∀ {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
      G ↪g H → G.chromaticNumber.toNat = H.chromaticNumber.toNat → P V G → P W H)
    (hjoin : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Set V}
      [Fintype A] [Fintype B],
      Disjoint A B → A ∪ B = Set.univ → G.IsCompleteBetween A B →
      A.Nonempty → B.Nonempty →
      G.indepNum ≤ 2 → P A (G.induce A) → P B (G.induce B) → P V G)
    (hbase : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      G.indepNum ≤ 2 → G.chromaticNumber.toNat ≤ 1 → P V G)
    (hcrit : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      2 ≤ G.chromaticNumber.toNat → G.indepNum = 2 →
      G.IsVertexCritical G.chromaticNumber.toNat → Gᶜ.Connected →
      G.chromaticNumber.toNat ≤ (Fintype.card V + 1) / 2 → P V G) :
    ∀ (k : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V),
      G.chromaticNumber.toNat = k → G.indepNum ≤ 2 → P V G := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ G hk hα
    classical
    by_cases hk1 : k ≤ 1
    · exact hbase hα (hk ▸ hk1)
    have hk2 : 2 ≤ k := by omega
    obtain ⟨S, hSch, hScrit⟩ :=
      PaperLib.SimpleGraph.exists_finset_induce_isVertexCritical_of_finite G
    have hSα : (G.induce (S : Set V)).indepNum ≤ 2 :=
      (indepNum_induce_le_local G S).trans hα
    have hSk_eq : (G.induce (S : Set V)).chromaticNumber.toNat = G.chromaticNumber.toNat :=
      congrArg ENat.toNat hSch
    have hSk : (G.induce (S : Set V)).chromaticNumber.toNat = k := hSk_eq.trans hk
    have hScrit' : (G.induce (S : Set V)).IsVertexCritical k := hk ▸ hScrit
    suffices hPS : P (S : Set V) (G.induce (S : Set V)) from
      hmono (Embedding.induce (S : Set V)) hSk_eq hPS
    by_cases hconn : (G.induce (S : Set V))ᶜ.Connected
    · obtain ⟨hSα2, hSk_le⟩ := critical_connected_compl_indepNum_eq_two hk2 hScrit' hconn hSα
      exact hcrit (hSk ▸ hk2) hSα2 (hSk ▸ hScrit') hconn (hSk ▸ hSk_le)
    · have hSne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hch0 : (G.induce (S : Set V)).chromaticNumber = 0 := by
          rw [hemp, Finset.coe_empty, chromaticNumber_eq_zero_iff]; exact inferInstance
        have : (G.induce (S : Set V)).chromaticNumber.toNat = 0 := by rw [hch0]; rfl
        omega
      have : Nonempty (S : Set V) := hSne.to_subtype
      obtain ⟨A, B, hAne, hBne, hdisj, huniv, hcomp⟩ :=
        PaperLib.SimpleGraph.exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl
          hconn
      let HS := G.induce (S : Set V)
      have hadd := PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween
        (G := HS) huniv hcomp
      rw [hSk] at hadd
      have hkA_pos : 1 ≤ (HS.induce A).chromaticNumber.toNat := by
        obtain ⟨⟨a, haS⟩, haA⟩ := hAne
        have : Nonempty A := ⟨⟨⟨a, haS⟩, haA⟩⟩
        have hpos : 0 < (HS.induce A).chromaticNumber :=
          (HS.induce A).colorable_chromaticNumber_of_fintype.chromaticNumber_pos
        have hne : (HS.induce A).chromaticNumber ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (HS.induce A).chromaticNumber_le_card
        rw [← ENat.natCast_toNat hne, Nat.cast_pos] at hpos
        exact hpos
      have hkB_pos : 1 ≤ (HS.induce B).chromaticNumber.toNat := by
        obtain ⟨⟨b, hbS⟩, hbB⟩ := hBne
        have : Nonempty B := ⟨⟨⟨b, hbS⟩, hbB⟩⟩
        have hpos : 0 < (HS.induce B).chromaticNumber :=
          (HS.induce B).colorable_chromaticNumber_of_fintype.chromaticNumber_pos
        have hne : (HS.induce B).chromaticNumber ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top _) (HS.induce B).chromaticNumber_le_card
        rw [← ENat.natCast_toNat hne, Nat.cast_pos] at hpos
        exact hpos
      have hPA := ih (HS.induce A).chromaticNumber.toNat (by omega) A (HS.induce A) rfl
        ((indepNum_induce_le_local HS A).trans hSα)
      have hPB := ih (HS.induce B).chromaticNumber.toNat (by omega) B (HS.induce B) rfl
        ((indepNum_induce_le_local HS B).trans hSα)
      exact hjoin hdisj huniv hcomp hAne hBne hSα hPA hPB

/-- **Vergara's Equivalence (weak)**: `VergaraChiConjecture` holds if and only if
`VergaraNConjecture` holds. -/
theorem vergaraChiConjecture_iff_vergaraNConjecture :
    VergaraChiConjecture ↔ VergaraNConjecture := by
  refine ⟨VergaraChiConjecture.vergaraNConjecture, fun hVN ↦ ?_⟩
  rw [vergaraChiConjecture_iff.{0}]
  intro V _ G hα
  have hmain : ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
      H.chromaticNumber.toNat = k → H.indepNum ≤ 2 →
      H.HasCliqueImmersion H.chromaticNumber.toNat :=
    critical_lifting_induce.{0}
      (P := fun W _ H ↦ H.HasCliqueImmersion H.chromaticNumber.toNat)
      (fun f hch hG ↦ hch ▸ hG.mapHom f.toHom f.injective)
      (fun {W} _ H _ _ _ _ hdisj huniv hcomp _ _ _ hA hB ↦ by
        rw [PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp]
        exact hasCliqueImmersion_add_of_isCompleteBetween hdisj hcomp hA hB)
      (fun {W} _ H _ hk1 ↦ by
        by_cases h0 : H.chromaticNumber.toNat = 0
        · rw [h0]; exact hasCliqueImmersion_zero H
        · have h1 : H.chromaticNumber.toNat = 1 := by omega
          have hne : Nonempty W := by
            by_contra hemp
            rw [not_nonempty_iff] at hemp
            simp [chromaticNumber_eq_zero_of_isEmpty] at h1
          rw [h1]; exact hasCliqueImmersion_one H)
      (fun {W} _ H _ hα2 _ _ hle ↦ (hVN.hasCliqueImmersion hα2).anti_le hle)
  exact hmain G.chromaticNumber.toNat V G rfl hα.le

/-- **Strong Vergara Equivalence**: `StrongVergaraChiConjecture` holds if and only if
`StrongVergaraNConjecture` holds. -/
theorem strongVergaraChiConjecture_iff_strongVergaraNConjecture :
    StrongVergaraChiConjecture ↔ StrongVergaraNConjecture := by
  refine ⟨StrongVergaraChiConjecture.strongVergaraNConjecture, fun hSVN ↦ ?_⟩
  rw [strongVergaraChiConjecture_iff.{0}]
  intro V _ G hα
  have hmain : ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
      H.chromaticNumber.toNat = k → H.indepNum ≤ 2 →
      H.HasStrongCliqueImmersion H.chromaticNumber.toNat :=
    critical_lifting_induce.{0}
      (P := fun W _ H ↦ H.HasStrongCliqueImmersion H.chromaticNumber.toNat)
      (fun f hch hG ↦ hch ▸ hG.mapHom f.toHom f.injective)
      (fun {W} _ H _ _ _ _ hdisj huniv hcomp _ _ _ hA hB ↦ by
        rw [PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp]
        exact hasStrongCliqueImmersion_add_of_isCompleteBetween hdisj hcomp hA hB)
      (fun {W} _ H _ hk1 ↦ by
        by_cases h0 : H.chromaticNumber.toNat = 0
        · rw [h0]; exact hasStrongCliqueImmersion_zero H
        · have h1 : H.chromaticNumber.toNat = 1 := by omega
          have hne : Nonempty W := by
            by_contra hemp
            rw [not_nonempty_iff] at hemp
            simp [chromaticNumber_eq_zero_of_isEmpty] at h1
          rw [h1]; exact hasStrongCliqueImmersion_one H)
      (fun {W} _ H _ hα2 _ _ hle ↦ (hSVN.hasStrongCliqueImmersion hα2).anti_le hle)
  exact hmain G.chromaticNumber.toNat V G rfl hα.le

private lemma hasCliqueMinor_add_of_isCompleteBetween {V : Type*} {G : SimpleGraph V}
    {A B : Set V} {a b : ℕ} (hdisj : Disjoint A B) (hcomp : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    (hA : (G.induce A).HasCliqueMinor a) (hB : (G.induce B).HasCliqueMinor b) :
    G.HasCliqueMinor (a + b) := by
  rw [hasCliqueMinor_iff, isMinor_iff] at hA hB ⊢
  obtain ⟨BA, hBA⟩ := hA
  obtain ⟨BB, hBB⟩ := hB
  let e : Fin (a + b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  let Bsum : Fin (a + b) → Set V := fun i ↦ match e i with
    | Sum.inl k => Subtype.val '' BA k
    | Sum.inr k => Subtype.val '' BB k
  refine ⟨Bsum, isMinorModel_iff _ _ _ |>.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    dsimp only [Bsum]
    cases e i with
    | inl k => exact (hBA.nonempty k).image Subtype.val
    | inr k => exact (hBB.nonempty k).image Subtype.val
  · intro i
    dsimp only [Bsum]
    cases e i with
    | inl k =>
      let φ : (G.induce A).induce (BA k) ≃g G.induce (Subtype.val '' BA k) :=
        { toEquiv := Equiv.Set.image Subtype.val (BA k) Subtype.val_injective
          map_rel_iff' := Iff.rfl }
      exact φ.connected_iff.mp (hBA.connected k)
    | inr k =>
      let φ : (G.induce B).induce (BB k) ≃g G.induce (Subtype.val '' BB k) :=
        { toEquiv := Equiv.Set.image Subtype.val (BB k) Subtype.val_injective
          map_rel_iff' := Iff.rfl }
      exact φ.connected_iff.mp (hBB.connected k)
  · intro i j hij
    cases hi : e i with
    | inl k => cases hj : e j with
      | inl k' =>
        simp only [Bsum, hi, hj]
        have hne : k ≠ k' := fun hEq ↦ hij (e.injective (by rw [hi, hj, hEq]))
        exact Set.disjoint_iff.mpr (by
          rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩
          exact Set.disjoint_left.mp (hBA.disjoint hne) hu (Subtype.ext heq ▸ hv))
      | inr k' =>
        simp only [Bsum, hi, hj]
        exact hdisj.mono (by rintro _ ⟨x, _, rfl⟩; exact x.property)
            (by rintro _ ⟨y, _, rfl⟩; exact y.property)
    | inr k => cases hj : e j with
      | inl k' =>
        simp only [Bsum, hi, hj]
        exact hdisj.symm.mono
          (by rintro _ ⟨y, _, rfl⟩; exact y.property) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
      | inr k' =>
        simp only [Bsum, hi, hj]
        have hne : k ≠ k' := fun hEq ↦ hij (e.injective (by rw [hi, hj, hEq]))
        exact Set.disjoint_iff.mpr (by
          rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, heq⟩⟩
          exact Set.disjoint_left.mp (hBB.disjoint hne) hu (Subtype.ext heq ▸ hv))
  · intro i j hij
    cases hi : e i with
    | inl k => cases hj : e j with
      | inl k' =>
        simp only [Bsum, hi, hj]
        have hne : k ≠ k' := fun hEq ↦ hij (e.injective (by rw [hi, hj, hEq]))
        obtain ⟨u, hu, v, hv, hadj⟩ := hBA.exists_adj (by simpa using hne)
        exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, hadj⟩
      | inr k' =>
        simp only [Bsum, hi, hj]
        obtain ⟨u, hu⟩ := hBA.nonempty k
        obtain ⟨v, hv⟩ := hBB.nonempty k'
        exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, hcomp u.val u.property v.val v.property⟩
    | inr k => cases hj : e j with
      | inl k' =>
        simp only [Bsum, hi, hj]
        obtain ⟨u, hu⟩ := hBB.nonempty k
        obtain ⟨v, hv⟩ := hBA.nonempty k'
        exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩,
            (hcomp v.val v.property u.val u.property).symm⟩
      | inr k' =>
        simp only [Bsum, hi, hj]
        have hne : k ≠ k' := fun hEq ↦ hij (e.injective (by rw [hi, hj, hEq]))
        obtain ⟨u, hu, v, hv, hadj⟩ := hBB.exists_adj (by simpa using hne)
        exact ⟨u.val, ⟨u, hu, rfl⟩, v.val, ⟨v, hv, rfl⟩, hadj⟩

private lemma hasCliqueMinor_anti_le_local {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact (IsMinor.of_injective_of_adj (Fin.castLEEmb hle).injective
    (fun _ _ huv ↦ (Fin.castLEEmb hle).injective.ne huv)).trans h

/-- **Plummer–Stiebitz–Toft Equivalence**: Hadwiger's Conjecture restricted to finite graphs with
`α(G) ≤ 2` holds if and only if every finite graph `G` with `α(G) = 2` contains a
`K_{⌈|V|/2⌉}`-minor. -/
theorem forall_indepNum_le_two_hasCliqueMinor_chromaticNumber_iff :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum ≤ 2 → G.HasCliqueMinor G.chromaticNumber.toNat)
      ↔ (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueMinor ((n + 1) / 2)) := by
  constructor
  · intro h n G hα
    exact hasCliqueMinor_anti_le_local
      (by simpa using half_card_add_one_le_toNat_chromaticNumber_of_indepNum_le_two hα.le)
      (h n G hα.le)
  · intro h n G hα
    have hmain : ∀ (k : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
        H.chromaticNumber.toNat = k → H.indepNum ≤ 2 →
        H.HasCliqueMinor H.chromaticNumber.toNat :=
      critical_lifting_induce.{0}
        (P := fun W _ H ↦ H.HasCliqueMinor H.chromaticNumber.toNat)
        (fun f hch hG ↦ hch ▸ hG.trans (IsMinor.of_injective_of_adj f.injective
          fun _ _ hadj ↦ f.map_adj_iff.mpr hadj))
        (fun {W} _ H _ _ _ _ hdisj huniv hcomp _ _ _ hA hB ↦ by
          rw [PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp]
          exact hasCliqueMinor_add_of_isCompleteBetween hdisj hcomp hA hB)
        (fun {W} _ H _ hk1 ↦ by
          by_cases h0 : H.chromaticNumber.toNat = 0
          · rw [h0, hasCliqueMinor_iff, isMinor_iff]
            exact ⟨Fin.elim0, isMinorModel_iff _ _ _ |>.mpr
              ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
          · have h1 : H.chromaticNumber.toNat = 1 := by omega
            have hne : Nonempty W := by
              by_contra hemp
              rw [not_nonempty_iff] at hemp
              simp [chromaticNumber_eq_zero_of_isEmpty] at h1
            obtain ⟨w₀⟩ := hne
            rw [h1, hasCliqueMinor_iff, isMinor_iff]
            exact ⟨fun _ ↦ {w₀}, isMinorModel_iff _ _ _ |>.mpr
              ⟨fun _ ↦ Set.singleton_nonempty w₀, fun _ ↦
                ⟨Preconnected.of_subsingleton⟩,
                fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
                fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩⟩)
        (fun {W} _ H _ hα2 _ _ hle ↦ by
          let e := Fintype.equivFin W
          let iso : H.comap e.symm ≃g H := Iso.comap e.symm H
          have hα' : (H.comap e.symm).indepNum = 2 := (indepNum_congr iso).trans hα2
          have hm := h (Fintype.card W) (H.comap e.symm) hα'
          exact hasCliqueMinor_anti_le_local hle ((iso.isMinor_congr_right).mp hm))
    exact hmain G.chromaticNumber.toNat (Fin n) G rfl hα

private lemma hasImmersion_completeBipartiteGraph_base {W : Type*} {H : SimpleGraph W}
    (_hne : Nonempty W) {a b : ℕ} (hab : a + b ≤ 1) :
    H.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) :=
  (hasCliqueImmersion_one H).hasImmersion_completeBipartiteGraph hab

/-- **Biclique $n$-to-$\chi$ Lifting Principle**: if every finite simple graph `H` with `α(H) = 2`
immerses `K_{a,b}` whenever `a + b ≤ ⌈|V(H)| / 2⌉`, then every finite simple graph `G` with
`α(G) ≤ 2` immerses `K_{a,b}` whenever `a + b ≤ χ(G)`. -/
theorem hasImmersion_completeBipartiteGraph_chromaticNumber_of_forall_ceil_half.{u}
    (h : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (a b : ℕ),
      H.indepNum = 2 → a + b ≤ (n + 1) / 2 →
      H.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)))
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2)
    {a b : ℕ} (hab : a + b ≤ G.chromaticNumber.toNat) :
    G.HasImmersion (completeBipartiteGraph (Fin a) (Fin b)) := by
  have := Fintype.ofFinite V
  have hlift : ∀ (k : ℕ) (W : Type u) [Fintype W] (H : SimpleGraph W),
      H.chromaticNumber.toNat = k → H.indepNum ≤ 2 →
      ∀ a' b' : ℕ, a' + b' ≤ H.chromaticNumber.toNat →
        H.HasImmersion (completeBipartiteGraph (Fin a') (Fin b')) :=
    critical_lifting_induce.{u}
      (P := fun W _ H ↦ ∀ a' b' : ℕ, a' + b' ≤ H.chromaticNumber.toNat →
        H.HasImmersion (completeBipartiteGraph (Fin a') (Fin b')))
      (fun {V₀ W₀} _ _ {G₀ H₀} f hch hG a' b' hab' ↦
        (hG a' b' (hch.symm ▸ hab')).mapHom f.toHom f.injective)
      (fun {W} _ H A B _ _ hdisj huniv hcomp _ _ _ hA hB a' b' hab' ↦ by
        rw [PaperLib.SimpleGraph.toNat_chromaticNumber_eq_add_of_isCompleteBetween huniv hcomp]
          at hab'
        let k₁ := (H.induce A).chromaticNumber.toNat
        let k₂ := (H.induce B).chromaticNumber.toNat
        let a₁ := min a' k₁
        let b₁ := min b' (k₁ - a₁)
        let a₂ := a' - a₁
        let b₂ := b' - b₁
        have hsum1 : a₁ + b₁ ≤ k₁ := by omega
        have hsum2 : a₂ + b₂ ≤ k₂ := by omega
        have hadd1 : a₁ + a₂ = a' := by omega
        have hadd2 : b₁ + b₂ = b' := by omega
        have himm12 := hasImmersion_completeBipartiteGraph_add_of_isCompleteBetween hdisj hcomp
          (hA a₁ b₁ hsum1) (hB a₂ b₂ hsum2)
        rw [hadd1, hadd2] at himm12
        exact himm12)
      (fun {W} _ H _ hk1 a' b' hab' ↦ by
        by_cases h0 : H.chromaticNumber.toNat = 0
        · have ha0 : a' = 0 := by omega
          have hb0 : b' = 0 := by omega
          subst ha0; subst hb0
          exact ⟨Sum.elim Fin.elim0 Fin.elim0,
            IsImmersion.of_unsymmetrized (fun u _ ↦ u.elim Fin.elim0 Fin.elim0)
              (fun u _ _ ↦ u.elim Fin.elim0 Fin.elim0)
              (fun u _ _ ↦ u.elim Fin.elim0 Fin.elim0)
              (fun u _ _ _ _ ↦ u.elim Fin.elim0 Fin.elim0)⟩
        · have hne : Nonempty W := by
            by_contra hemp
            rw [not_nonempty_iff] at hemp
            simp [chromaticNumber_eq_zero_of_isEmpty] at h0
          exact hasImmersion_completeBipartiteGraph_base hne (by omega))
      (fun {W} _ H _ hα2 _ _ hle a' b' hab' ↦ by
        let e := Fintype.equivFin W
        let iso : H.comap e.symm ≃g H := Iso.comap e.symm H
        have hα' : (H.comap e.symm).indepNum = 2 := (indepNum_congr iso).trans hα2
        exact (iso.hasImmersion_iff).mp (h (Fintype.card W) (H.comap e.symm) a' b' hα'
          (hab'.trans hle)))
  exact hlift G.chromaticNumber.toNat V G rfl hα a b hab

end CriticalComplementLifting

/-! ### 4. Benchmarks and Sharpness Witnesses -/

section Witnesses

/-- Non-trivial separation: `splitBiclique 2 2` is strictly contained between
`completeBipartiteGraph (Fin 2) (Fin 2)` and `⊤` on `Fin 2 ⊕ Fin 2`. -/
theorem completeBipartiteGraph_lt_splitBiclique_lt_top_two_two :
    completeBipartiteGraph (Fin 2) (Fin 2) < splitBiclique 2 2 ∧
      splitBiclique 2 2 < (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)) := by
  refine ⟨lt_of_le_of_ne (completeBipartiteGraph_le_splitBiclique 2 2) fun hEq ↦ ?_,
    lt_of_le_of_ne (splitBiclique_le_top 2 2) fun hEq ↦ ?_⟩
  · have h1 : (splitBiclique 2 2).Adj (Sum.inl 0) (Sum.inl 1) := by simp
    rw [← hEq] at h1
    simp at h1
  · have h2 : (⊤ : SimpleGraph (Fin 2 ⊕ Fin 2)).Adj (Sum.inr 0) (Sum.inr 1) := by decide
    rw [← hEq] at h2
    simp at h2

/-- Concrete $\ell = 1$ verification on `cycleGraph 5` (`χ = 3`): `cycleGraph 5` contains a strong
totally odd immersion of `splitBiclique 1 2` (`K_{1,2}^1 ≃ K_{1,2}`) and contains
`completeBipartiteGraph (Fin 1) (Fin 2)` as a minor. -/
theorem cycleGraph_five_ell_one_witness :
    (cycleGraph 5).HasStrongTotallyOddImmersion (splitBiclique 1 2) ∧
      IsMinor (completeBipartiteGraph (Fin 1) (Fin 2)) (cycleGraph 5) := by
  have hχ : (cycleGraph 5).chromaticNumber.toNat = 3 := by
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) ⟨2, rfl⟩]; rfl
  have h2 : 2 ≤ (cycleGraph 5).chromaticNumber.toNat := by omega
  have h1 := hasStrongTotallyOddImmersion_splitBiclique_one_sub_one (cycleGraph 5) h2
  have h2m := hasMinor_completeBipartiteGraph_one_sub_one (cycleGraph 5) h2
  rw [hχ] at h1 h2m
  exact ⟨h1, h2m⟩

end Witnesses

end SimpleGraph
