module

public import PaperLib.Combinatorics.EdgeColoring.Distinguishing
public import PaperLib.Combinatorics.SimpleGraph.IrregularSubgraph.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Burris–Schelp Lower Bound and Conjecture for Vertex-Distinguishing Edge Colorings

This module develops the Burris–Schelp combinatorial lower-bound parameter $\pi(G)$
(`SimpleGraph.burrisSchelpBound`) built on `PaperLib.SimpleGraph.degreeMultiplicity`, its
unconditional pigeonhole lower bound $\pi(G) \le \chi'_{\mathrm{vd}}(G)$ and regular
non-complete specialization
$d + 2 \le \pi(G) \le \chi'_{\mathrm{vd}}(G) \le \chi'_{\mathrm{sd}}(G)$, and the canonical
`Prop` definitions of the Burris–Schelp conjecture (`SimpleGraph.BurrisSchelpConjectureFor` and
`SimpleGraph.BurrisSchelpConjecture`).

## Main declarations

- `SimpleGraph.burrisSchelpBound`, `SimpleGraph.burrisSchelpBound_eq_sInf_Icc`.
- `SimpleGraph.degreeMultiplicity_le_choose_card`, `SimpleGraph.burrisSchelpBound_le_card`,
  `SimpleGraph.degreeMultiplicity_le_choose_burrisSchelpBound`,
  `SimpleGraph.burrisSchelpBound_le_vdChromaticIndex`.
- `SimpleGraph.add_two_le_burrisSchelpBound_of_isRegularOfDegree`,
  `SimpleGraph.add_two_le_vdChromaticIndex_of_isRegularOfDegree`,
  `SimpleGraph.add_two_le_sdChromaticIndex_of_isRegularOfDegree`.
- `SimpleGraph.BurrisSchelpConjectureFor`, `SimpleGraph.BurrisSchelpConjecture`,
  `SimpleGraph.burrisSchelpConjecture_iff_forall_finite`.

## References

* Yuping Gao Songling Shan Guanghui Wang, *Vertex‐Distinguishing and Sum‐Distinguishing Edge
  Coloring of Regular Graphs*, arXiv:2412.05352 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

section BurrisSchelp

variable {V W : Type*}

/-- On a finite graph, `PaperLib.SimpleGraph.degreeMultiplicity G d = 0` outside
`Set.Icc G.minDegree G.maxDegree`. -/
theorem degreeMultiplicity_eq_zero_of_notMem_Icc (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hd : d ∉ Set.Icc G.minDegree G.maxDegree) :
    PaperLib.SimpleGraph.degreeMultiplicity G d = 0 := by
  rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun v _ hdeg ↦ hd ⟨hdeg ▸ G.minDegree_le_degree v, hdeg ▸ G.degree_le_maxDegree v⟩

/-- On a finite graph, `∀ d, n_d(G) ≤ k.choose d` is equivalent to restricting `d` to
`Set.Icc G.minDegree G.maxDegree`. -/
theorem forall_degreeMultiplicity_le_choose_iff_Icc (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (k : ℕ) :
    (∀ d : ℕ, PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d) ↔
      ∀ d ∈ Set.Icc G.minDegree G.maxDegree,
        PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d :=
  ⟨fun h d _ ↦ h d, fun h d ↦
    if hd : d ∈ Set.Icc G.minDegree G.maxDegree then h d hd
    else (G.degreeMultiplicity_eq_zero_of_notMem_Icc hd).symm ▸ Nat.zero_le _⟩

/-- The **Burris–Schelp combinatorial lower bound**
$\pi(G) = \inf \{k \in \mathbb{N} \mid \forall d,\; n_d(G) \le \binom{k}{d}\}$ of a simple graph
`G`. -/
noncomputable def burrisSchelpBound (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∀ d : ℕ, PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d}

lemma burrisSchelpBound_def (G : SimpleGraph V) :
    G.burrisSchelpBound =
      sInf {k : ℕ | ∀ d : ℕ, PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d} := (rfl)

/-- On a finite simple graph `G`, `G.burrisSchelpBound` equals the infimum over `k : ℕ` satisfying
`PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d` for
`G.minDegree ≤ d ≤ G.maxDegree`. -/
theorem burrisSchelpBound_eq_sInf_Icc (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] :
    G.burrisSchelpBound =
      sInf {k : ℕ | ∀ d ∈ Set.Icc G.minDegree G.maxDegree,
        PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d} := by
  simp_rw [burrisSchelpBound_def, G.forall_degreeMultiplicity_le_choose_iff_Icc]

/-- Graph isomorphisms preserve `SimpleGraph.burrisSchelpBound`. -/
theorem Iso.burrisSchelpBound_eq {G : SimpleGraph V} {H : SimpleGraph W} (ψ : G ≃g H) :
    G.burrisSchelpBound = H.burrisSchelpBound := by
  simp only [burrisSchelpBound_def, PaperLib.SimpleGraph.Iso.degreeMultiplicity_eq ψ]

private lemma self_le_choose : ∀ {n d : ℕ}, 1 ≤ d → d < n → n ≤ n.choose d
  | 0, _, _, hdn => by omega
  | 1, _, hd, hdn => by omega
  | n + 2, d, hd, hdn => by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hdn) with heq | hlt
    · have hd' : d' = n := by omega
      subst hd'
      rw [Nat.choose_succ_self_right]
    · cases d' with
      | zero => simp
      | succ d'' =>
        rw [Nat.choose_succ_succ]
        have h1 : n + 1 ≤ (n + 1).choose (d'' + 1) := self_le_choose (by omega) (by omega)
        have h2 : 1 ≤ (n + 1).choose (d'' + 1).succ := Nat.choose_pos (by omega)
        omega

/-- Whenever `G` has at most one isolated vertex
(`PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1`), `k = Fintype.card V` satisfies
`PaperLib.SimpleGraph.degreeMultiplicity G d ≤ (Fintype.card V).choose d` for every `d : ℕ`. -/
theorem degreeMultiplicity_le_choose_card {G : SimpleGraph V} [Fintype V]
    (h0 : PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1) (d : ℕ) :
    PaperLib.SimpleGraph.degreeMultiplicity G d ≤ (Fintype.card V).choose d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simpa using h0
  · by_cases hdn : d < Fintype.card V
    · rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans (self_le_choose hd_pos hdn)
    · have hzero : PaperLib.SimpleGraph.degreeMultiplicity G d = 0 := by
        rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        exact fun v _ hv ↦ by have := G.degree_lt_card_verts v; omega
      rw [hzero]
      exact Nat.zero_le _

/-- Every distinguishing-admissible graph has
`PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1`. -/
theorem IsDistinguishingAdmissible.degreeMultiplicity_zero_le_one {G : SimpleGraph V}
    (h : G.IsDistinguishingAdmissible) :
    PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1 := by
  rw [PaperLib.SimpleGraph.degreeMultiplicity_def]
  have hsub : (PaperLib.SimpleGraph.degreeLevelSet G 0).Subsingleton := fun u hu v hv ↦ by
    rw [PaperLib.SimpleGraph.mem_degreeLevelSet_iff, Nat.cast_zero,
      Set.encard_eq_zero] at hu hv
    exact (isDistinguishingAdmissible_iff.mp h).1 u v
      (fun w hw ↦ Set.eq_empty_iff_forall_notMem.mp hu w hw)
      (fun w hw ↦ Set.eq_empty_iff_forall_notMem.mp hv w hw)
  exact (Set.ncard_le_one hsub.finite).mpr hsub

/-- When `PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1` on a finite graph, the defining set of
`G.burrisSchelpBound` is nonempty. -/
theorem nonempty_burrisSchelpSet_of_degreeMultiplicity_zero_le_one {G : SimpleGraph V} [Finite V]
    (h0 : PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1) :
    {k : ℕ | ∀ d : ℕ, PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d}.Nonempty := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, G.degreeMultiplicity_le_choose_card h0⟩

/-- When `PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1`,
`G.burrisSchelpBound ≤ Fintype.card V`. -/
theorem burrisSchelpBound_le_card {G : SimpleGraph V} [Fintype V]
    (h0 : PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1) :
    G.burrisSchelpBound ≤ Fintype.card V :=
  Nat.sInf_le (G.degreeMultiplicity_le_choose_card h0)

/-- Attainment of `G.burrisSchelpBound`: whenever
`PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1` (in particular whenever
`G.IsDistinguishingAdmissible`),
`PaperLib.SimpleGraph.degreeMultiplicity G d ≤ G.burrisSchelpBound.choose d` for all `d`. -/
theorem degreeMultiplicity_le_choose_burrisSchelpBound {G : SimpleGraph V} [Finite V]
    (h0 : PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1) (d : ℕ) :
    PaperLib.SimpleGraph.degreeMultiplicity G d ≤ G.burrisSchelpBound.choose d :=
  Nat.sInf_mem (G.nonempty_burrisSchelpSet_of_degreeMultiplicity_zero_le_one h0) d

/-- Any vertex-distinguishing edge-`k`-coloring of a finite simple graph `G` satisfies the
pigeonhole bound `PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d` for every
`d : ℕ`. -/
theorem IsVDEdgeKColoring.degreeMultiplicity_le_choose {G : SimpleGraph V} [Finite V]
    {k : ℕ} {φ : G.EdgeLabeling ℕ} (hφ : G.IsVDEdgeKColoring k φ) (d : ℕ) :
    PaperLib.SimpleGraph.degreeMultiplicity G d ≤ k.choose d := by
  classical
  have := Fintype.ofFinite V
  let S : V → Finset ℕ := fun v ↦ (φ.finite_incidentColorSet v).toFinset
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d),
      S v ∈ (Finset.Icc 1 k).powersetCard d := fun v hv ↦ by
    refine Finset.mem_powersetCard.mpr ⟨fun c hc ↦ Finset.mem_Icc.mpr
      (hφ.isEdgeKColoring.incidentColorSet_subset_Icc v ((Set.Finite.mem_toFinset _).mp hc)), ?_⟩
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      hφ.isProperEdgeColoring.ncard_incidentColorSet_eq_degree v,
      (Finset.mem_filter.mp hv).2]
  have hinj : Set.InjOn S ↑(Finset.univ.filter fun v : V ↦ G.degree v = d) := fun u _ v _ huv ↦
    hφ.injective_incidentColorSet (by simpa [S] using congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) huv)
  rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter]
  calc (Finset.univ.filter fun v : V ↦ G.degree v = d).card
      ≤ ((Finset.Icc 1 k).powersetCard d).card := Finset.card_le_card_of_injOn S hmaps hinj
    _ = (Finset.Icc 1 k).card.choose d := Finset.card_powersetCard d (Finset.Icc 1 k)
    _ = k.choose d := by rw [Nat.card_Icc]; simp

/-- Unconditional pigeonhole lower bound: `(G.burrisSchelpBound : ℕ∞) ≤ G.vdChromaticIndex` for
every finite simple graph `G`. -/
theorem burrisSchelpBound_le_vdChromaticIndex (G : SimpleGraph V) [Finite V] :
    (G.burrisSchelpBound : ℕ∞) ≤ G.vdChromaticIndex :=
  le_vdChromaticIndex_iff.mpr fun _ _ hφ ↦
    Nat.cast_le.mpr (Nat.sInf_le hφ.degreeMultiplicity_le_choose)

/-- Regular non-complete lower bound on `G.burrisSchelpBound`: if `G` is `d`-regular with `1 ≤ d`
and `G ≠ ⊤`, then `d + 2 ≤ G.burrisSchelpBound`. -/
theorem add_two_le_burrisSchelpBound_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hne : G ≠ ⊤) :
    d + 2 ≤ G.burrisSchelpBound := by
  classical
  obtain ⟨u, v, huv_ne, hnadj⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall; push Not at hall
    exact hne (SimpleGraph.ext (funext₂ fun x y ↦ propext ⟨G.ne_of_adj, hall x y⟩))
  have hu_notMem : u ∉ insert v (G.neighborFinset u) := by
    rw [Finset.mem_insert, G.mem_neighborFinset]
    exact fun h ↦ h.elim (fun h ↦ huv_ne h) (G.loopless.irrefl u)
  have hv_notMem : v ∉ G.neighborFinset u := by rwa [G.mem_neighborFinset]
  have hcard_ge : d + 2 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ (insert u (insert v (G.neighborFinset u))))
    rwa [Finset.card_insert_of_notMem hu_notMem, Finset.card_insert_of_notMem hv_notMem,
      G.card_neighborFinset_eq_degree, hreg u, Finset.card_univ] at hc
  have hdeg0 : PaperLib.SimpleGraph.degreeMultiplicity G 0 ≤ 1 := by
    rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter,
      Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ by have := hreg w; omega]
    simp
  have hdeg_d : PaperLib.SimpleGraph.degreeMultiplicity G d = Fintype.card V := by
    rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter,
      Finset.filter_true_of_mem (fun w _ ↦ hreg w), Finset.card_univ]
  have hchoose : d + 2 ≤ G.burrisSchelpBound.choose d :=
    hcard_ge.trans (hdeg_d.symm ▸ G.degreeMultiplicity_le_choose_burrisSchelpBound hdeg0 d)
  by_contra hlt
  rcases lt_or_eq_of_le (show G.burrisSchelpBound ≤ d + 1 by omega) with hk_lt | hk_eq
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hk_lt' | hk_eq'
    · rw [Nat.choose_eq_zero_of_lt hk_lt'] at hchoose; omega
    · rw [hk_eq', Nat.choose_self] at hchoose; omega
  · rw [hk_eq, Nat.choose_succ_self_right] at hchoose; omega

/-- Regular non-complete lower bound on `G.vdChromaticIndex`: if `G` is `d`-regular with `1 ≤ d`
and `G ≠ ⊤`, then `(d + 2 : ℕ∞) ≤ G.vdChromaticIndex`. -/
theorem add_two_le_vdChromaticIndex_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hne : G ≠ ⊤) :
    (d + 2 : ℕ∞) ≤ G.vdChromaticIndex := by
  rw [← Nat.cast_ofNat, ← Nat.cast_add]
  exact (Nat.cast_le.mpr (add_two_le_burrisSchelpBound_of_isRegularOfDegree hreg hd hne)).trans
    G.burrisSchelpBound_le_vdChromaticIndex

/-- Regular non-complete lower bound on `G.sdChromaticIndex`: if `G` is `d`-regular with `1 ≤ d`
and `G ≠ ⊤`, then `(d + 2 : ℕ∞) ≤ G.sdChromaticIndex`. -/
theorem add_two_le_sdChromaticIndex_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) (hne : G ≠ ⊤) :
    (d + 2 : ℕ∞) ≤ G.sdChromaticIndex :=
  (add_two_le_vdChromaticIndex_of_isRegularOfDegree hreg hd hne).trans
    G.vdChromaticIndex_le_sdChromaticIndex

/-- Object-wise **Burris–Schelp conjecture** (A. C. Burris and R. H. Schelp, *J. Graph Theory*
26(2), 1997, 73–82) for a simple graph `G`: if `G` is distinguishing-admissible, then
`χ'_{vd}(G) ∈ {π(G), π(G) + 1}`. -/
def BurrisSchelpConjectureFor (G : SimpleGraph V) : Prop :=
  G.IsDistinguishingAdmissible →
    G.vdChromaticIndex = (G.burrisSchelpBound : ℕ∞) ∨
      G.vdChromaticIndex = (G.burrisSchelpBound + 1 : ℕ∞)

lemma burrisSchelpConjectureFor_def (G : SimpleGraph V) :
    G.BurrisSchelpConjectureFor =
      (G.IsDistinguishingAdmissible →
        G.vdChromaticIndex = (G.burrisSchelpBound : ℕ∞) ∨
          G.vdChromaticIndex = (G.burrisSchelpBound + 1 : ℕ∞)) := (rfl)

@[simp, grind =]
theorem burrisSchelpConjectureFor_iff {G : SimpleGraph V} :
    G.BurrisSchelpConjectureFor ↔
      (G.IsDistinguishingAdmissible →
        G.vdChromaticIndex = (G.burrisSchelpBound : ℕ∞) ∨
          G.vdChromaticIndex = (G.burrisSchelpBound + 1 : ℕ∞)) := Iff.rfl

/-- Since `π(G) ≤ χ'_{vd}(G)` holds unconditionally on finite graphs, `G.BurrisSchelpConjectureFor`
is equivalent to `G.IsDistinguishingAdmissible → G.vdChromaticIndex ≤ π(G) + 1`. -/
theorem burrisSchelpConjectureFor_iff_le {G : SimpleGraph V} [Finite V] :
    G.BurrisSchelpConjectureFor ↔
      (G.IsDistinguishingAdmissible → G.vdChromaticIndex ≤ (G.burrisSchelpBound + 1 : ℕ∞)) := by
  rw [burrisSchelpConjectureFor_iff]
  refine imp_congr_right fun _ ↦ ⟨?_, fun hle ↦ ?_⟩
  · rintro (heq | heq)
    · rw [heq]; exact le_self_add
    · exact heq.le
  · by_cases hlow : G.vdChromaticIndex ≤ (G.burrisSchelpBound : ℕ∞)
    · exact Or.inl (le_antisymm hlow G.burrisSchelpBound_le_vdChromaticIndex)
    · exact Or.inr (le_antisymm hle
        ((ENat.add_one_le_iff (ENat.natCast_ne_top _)).mpr (lt_of_not_ge hlow)))

/-- Graph isomorphisms preserve `SimpleGraph.BurrisSchelpConjectureFor`. -/
theorem Iso.burrisSchelpConjectureFor_iff {G : SimpleGraph V} {H : SimpleGraph W} (ψ : G ≃g H) :
    G.BurrisSchelpConjectureFor ↔ H.BurrisSchelpConjectureFor := by
  simp only [SimpleGraph.burrisSchelpConjectureFor_iff, ψ.isDistinguishingAdmissible_iff,
    ψ.vdChromaticIndex_eq, ψ.burrisSchelpBound_eq]

/-- The global **Burris–Schelp conjecture** (A. C. Burris and R. H. Schelp, *J. Graph Theory*
26(2), 1997, 73–82): every distinguishing-admissible finite simple graph `G` satisfies
`χ'_{vd}(G) ∈ {π(G), π(G) + 1}`. -/
def BurrisSchelpConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.BurrisSchelpConjectureFor

lemma burrisSchelpConjecture_def :
    BurrisSchelpConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.BurrisSchelpConjectureFor := (rfl)

@[simp, grind =]
theorem burrisSchelpConjecture_iff :
    BurrisSchelpConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.BurrisSchelpConjectureFor :=
  Iff.rfl

/-- Universe-polymorphic equivalence of `SimpleGraph.BurrisSchelpConjecture` over arbitrary finite
vertex types `V : Type u`. -/
theorem burrisSchelpConjecture_iff_forall_finite :
    BurrisSchelpConjecture ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
        G.BurrisSchelpConjectureFor := by
  rw [burrisSchelpConjecture_iff]
  refine ⟨fun h V _ G ↦ ?_, fun h n G ↦ ?_⟩
  · classical
    have := Fintype.ofFinite V
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.comap e.symm G
    let ψ : G ≃g G' := { toEquiv := e, map_rel_iff' := by intro a b; simp [G'] }
    exact ψ.burrisSchelpConjectureFor_iff.mpr (h (Fintype.card V) G')
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : SimpleGraph (ULift.{u} (Fin n)) := SimpleGraph.comap e G
    let ψ : G' ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact ψ.burrisSchelpConjectureFor_iff.mp (h (ULift.{u} (Fin n)) G')

/-- Non-vacuity witness for `SimpleGraph.burrisSchelpBound` and
`SimpleGraph.BurrisSchelpConjectureFor`: the empty graph on `Fin 1` has `burrisSchelpBound = 0`,
`vdChromaticIndex = 0`, and satisfies `BurrisSchelpConjectureFor`. -/
theorem burrisSchelpBound_and_conjectureFor_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).IsDistinguishingAdmissible ∧
      (⊥ : SimpleGraph (Fin 1)).burrisSchelpBound = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).vdChromaticIndex = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).BurrisSchelpConjectureFor := by
  have hadm : (⊥ : SimpleGraph (Fin 1)).IsDistinguishingAdmissible := by
    rw [isDistinguishingAdmissible_iff_degree]
    exact ⟨fun u v _ _ ↦ Subsingleton.elim u v, fun _ _ h ↦ h.elim⟩
  have hbs : (⊥ : SimpleGraph (Fin 1)).burrisSchelpBound = 0 :=
    Nat.le_zero.mp (Nat.sInf_le fun d ↦ by
      rcases d.eq_zero_or_pos with rfl | _
      · simpa using hadm.degreeMultiplicity_zero_le_one
      · rw [PaperLib.SimpleGraph.degreeMultiplicity_eq_card_filter,
          Finset.filter_eq_empty_iff.mpr fun x _ hx ↦ by simp at hx; omega]
        simp)
  have hempty : IsEmpty (⊥ : SimpleGraph (Fin 1)).edgeSet := ⟨fun ⟨_, he⟩ ↦ by simp at he⟩
  have hvd : (⊥ : SimpleGraph (Fin 1)).vdChromaticIndex = 0 := by
    rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, vdChromaticIndex_le_iff]
    exact ⟨isEmptyElim, isVDEdgeKColoring_iff.mpr
      ⟨isEdgeKColoring_iff.mpr ⟨fun e ↦ (hempty.false e).elim, fun e ↦ (hempty.false e).elim⟩,
        fun x y _ ↦ Subsingleton.elim x y⟩⟩
  refine ⟨hadm, hbs, hvd, burrisSchelpConjectureFor_iff.mpr fun _ ↦ ?_⟩
  rw [hvd, hbs]; exact Or.inl rfl

end BurrisSchelp

end SimpleGraph
