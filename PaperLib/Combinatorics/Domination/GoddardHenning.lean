module

public import PaperLib.Combinatorics.Domination.CompetitionIndependence
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Basic.Real.Basic

/-!
# Classical Families and the Goddard–Henning Competition-Independence Conjecture

Exact evaluations of the Sweller-first and Diminisher-first competition-independence numbers
$I_s(G)$ and $I_d(G)$ on edgeless, complete, star, and small path graphs under standard Lean
axioms, together with the open Goddard–Henning conjecture ($I_d(T) \le \frac{3}{4}|V(T)|$ for
finite trees of order at least $2$), unconditional proofs for all stars and trees of order at most
$5$, and sharpness of the order hypothesis $n \ge 2$.

## Main declarations (in namespace `SimpleGraph`)

- **Classical families**: `compIndepSweller_bot`, `compIndepDiminisher_bot`,
  `compIndepSweller_top`, `compIndepDiminisher_top`, `compIndepDiminisher_starGraph`,
  `compIndepSweller_starGraph_of_nontrivial`, `compIndepSweller_pathGraph_one`..`_four`,
  `compIndepDiminisher_pathGraph_one`..`_four`.
- **Goddard–Henning conjecture**: `GoddardHenningCompIndepConjecture`,
  `goddardHenningCompIndepConjecture_def`, `goddardHenningCompIndepConjecture_iff`,
  `goddardHenningCompIndepConjecture_iff_forall_fintype`,
  `goddardHenningCompIndepConjecture_iff_forall_finite`,
  `GoddardHenningCompIndepConjecture.compIndepDiminisher_le`,
  `compIndepDiminisher_starGraph_le_three_quarters`,
  `IsTree.compIndepDiminisher_le_three_quarters_of_nat_card_le_five`,
  `not_compIndepDiminisher_le_three_quarters_pathGraph_one`,
  `exists_isTree_not_compIndepDiminisher_le_three_quarters`.

## References

* Jan Petr, Julien Portier, *Bounds for the competition-independence game on trees*,
  arXiv:2303.09993 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Exact Evaluations on Classical Graph Families -/

section Families
variable {V : Type*}

/-- On an edgeless graph `⊥`, $I_s(\overline{K_n}) = n$. -/
@[simp] theorem compIndepSweller_bot [Finite V] :
    (⊥ : SimpleGraph V).compIndepSweller = Nat.card V := by
  exact le_antisymm (compIndepSweller_le_nat_card _)
    (indepDominationNumber_bot.symm.trans_le (indepDominationNumber_le_compIndepSweller _))

/-- On an edgeless graph `⊥`, $I_d(\overline{K_n}) = n$. -/
@[simp] theorem compIndepDiminisher_bot [Finite V] :
    (⊥ : SimpleGraph V).compIndepDiminisher = Nat.card V := by
  exact le_antisymm (compIndepDiminisher_le_nat_card _)
    (indepDominationNumber_bot.symm.trans_le (indepDominationNumber_le_compIndepDiminisher _))

/-- On a nonempty complete graph `⊤`, $I_s(K_n) = 1$. -/
@[simp] theorem compIndepSweller_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).compIndepSweller = 1 := by
  exact le_antisymm ((compIndepSweller_le_indepNum _).trans_eq <| by
      rw [← cliqueNum_compl, compl_top, cliqueNum_bot])
    (one_le_compIndepSweller_of_nonempty _)

/-- On a nonempty complete graph `⊤`, $I_d(K_n) = 1$. -/
@[simp] theorem compIndepDiminisher_top [Finite V] [Nonempty V] :
    (⊤ : SimpleGraph V).compIndepDiminisher = 1 := by
  exact le_antisymm ((compIndepDiminisher_le_indepNum _).trans_eq <| by
      rw [← cliqueNum_compl, compl_top, cliqueNum_bot])
    (one_le_compIndepDiminisher_of_nonempty _)

private lemma closedNeighborSet_starGraph_center (r : V) :
    (starGraph r).closedNeighborSet r = Set.univ := by
  ext v; by_cases h : v = r <;> simp [h, Ne.symm]

private lemma closedNeighborSet_starGraph_of_ne {r u : V} (hu : u ≠ r) :
    (starGraph r).closedNeighborSet u = {u, r} := by
  ext w; simp only [mem_closedNeighborSet, starGraph_adj, hu, false_or, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim Or.inl fun ⟨_, hwr⟩ ↦ Or.inr hwr,
    fun h ↦ h.elim Or.inl fun hwr ↦ Or.inr ⟨hwr ▸ hu, hwr⟩⟩

private lemma deleteClosedNeighborhood_starGraph_of_ne {r u : V} (hu : u ≠ r) :
    (starGraph r).deleteClosedNeighborhood u = ⊥ := by
  ext x y; rw [deleteClosedNeighborhood_adj, starGraph_adj, bot_adj, iff_false]
  rintro ⟨_, hxy⟩
  have hx : x.val ≠ u ∧ x.val ≠ r := by
      simpa [closedNeighborSet_starGraph_of_ne hu] using x.property
  have hy : y.val ≠ u ∧ y.val ≠ r := by
      simpa [closedNeighborSet_starGraph_of_ne hu] using y.property
  exact hxy.elim hx.2 hy.2

/-- On any finite star graph `starGraph r`, $I_d(K_{1, n-1}) = 1$. -/
@[simp] theorem compIndepDiminisher_starGraph [Finite V] (r : V) :
    (starGraph r).compIndepDiminisher = 1 := by
  have : Nonempty V := ⟨r⟩
  refine le_antisymm ?_ (starGraph r).one_le_compIndepDiminisher_of_nonempty
  have : IsEmpty {v : V // v ∉ (starGraph r).closedNeighborSet r} :=
    ⟨fun x ↦ x.property (by simp [closedNeighborSet_starGraph_center])⟩
  simpa [compIndepSweller_of_isEmpty] using
    (starGraph r).compIndepDiminisher_le_one_add_compIndepSweller r

/-- On a nontrivial finite star graph `starGraph r`, $I_s(K_{1, n-1}) = |V| - 1$. -/
theorem compIndepSweller_starGraph_of_nontrivial [Finite V] [Nontrivial V] (r : V) :
    (starGraph r).compIndepSweller = Nat.card V - 1 := by
  have : Nonempty V := ⟨r⟩
  have hcard2 : 2 ≤ Nat.card V := by
    let _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hleaf_val : ∀ {u : V}, u ≠ r →
      1 + ((starGraph r).deleteClosedNeighborhood u).compIndepDiminisher = Nat.card V - 1 := by
    intro u hu; rw [deleteClosedNeighborhood_starGraph_of_ne hu, compIndepDiminisher_bot]
    have hc := Set.ncard_compl_add_ncard ((starGraph r).closedNeighborSet u) (Set.toFinite _)
    have hpair : ((starGraph r).closedNeighborSet u).ncard = 2 := by
      rw [closedNeighborSet_starGraph_of_ne hu, Set.ncard_pair hu]
    have hcoe : Nat.card {v : V // v ∉ (starGraph r).closedNeighborSet u} =
        ((starGraph r).closedNeighborSet u)ᶜ.ncard :=
      Nat.card_coe_set_eq ((starGraph r).closedNeighborSet u)ᶜ
    omega
  obtain ⟨u₀, hu₀⟩ := exists_ne r
  refine le_antisymm ((starGraph r).compIndepSweller_le_of_forall_move fun u ↦ ?_)
    (hleaf_val hu₀ ▸ (starGraph r).one_add_compIndepDiminisher_le_compIndepSweller u₀)
  by_cases hur : u = r
  · subst hur
    have : IsEmpty {v : V // v ∉ (starGraph u).closedNeighborSet u} :=
      ⟨fun x ↦ x.property (by simp [closedNeighborSet_starGraph_center])⟩
    rw [compIndepDiminisher_of_isEmpty, Nat.add_zero]; omega
  · rw [hleaf_val hur]

/-- Exact Sweller competition-independence number of `pathGraph 1`: $I_s(P_1) = 1$. -/
@[simp] theorem compIndepSweller_pathGraph_one : (pathGraph 1).compIndepSweller = 1 := by
  exact le_antisymm ((compIndepSweller_le_card _).trans_eq (Fintype.card_fin 1))
    (one_le_compIndepSweller_of_nonempty _)

/-- Exact Diminisher competition-independence number of `pathGraph 1`: $I_d(P_1) = 1$. -/
@[simp] theorem compIndepDiminisher_pathGraph_one : (pathGraph 1).compIndepDiminisher = 1 := by
  exact le_antisymm ((compIndepDiminisher_le_card _).trans_eq (Fintype.card_fin 1))
    (one_le_compIndepDiminisher_of_nonempty _)

/-- Exact Sweller competition-independence number of `pathGraph 2`: $I_s(P_2) = 1$. -/
@[simp] theorem compIndepSweller_pathGraph_two : (pathGraph 2).compIndepSweller = 1 := by
  rw [pathGraph_two_eq_top, compIndepSweller_top]

/-- Exact Diminisher competition-independence number of `pathGraph 2`: $I_d(P_2) = 1$. -/
@[simp] theorem compIndepDiminisher_pathGraph_two : (pathGraph 2).compIndepDiminisher = 1 := by
  rw [pathGraph_two_eq_top, compIndepDiminisher_top]

private lemma pathGraph_three_eq_starGraph : pathGraph 3 = starGraph (1 : Fin 3) := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Exact Sweller competition-independence number of `pathGraph 3`: $I_s(P_3) = 2$. -/
@[simp] theorem compIndepSweller_pathGraph_three : (pathGraph 3).compIndepSweller = 2 := by
  rw [pathGraph_three_eq_starGraph, compIndepSweller_starGraph_of_nontrivial, Nat.card_fin]

/-- Exact Diminisher competition-independence number of `pathGraph 3`: $I_d(P_3) = 1$. -/
@[simp] theorem compIndepDiminisher_pathGraph_three : (pathGraph 3).compIndepDiminisher = 1 := by
  rw [pathGraph_three_eq_starGraph, compIndepDiminisher_starGraph]

/-- Exact Sweller competition-independence number of `pathGraph 4`: $I_s(P_4) = 2$. -/
@[simp] theorem compIndepSweller_pathGraph_four : (pathGraph 4).compIndepSweller = 2 := by
  exact le_antisymm ((compIndepSweller_le_indepNum _).trans indepNum_pathGraph_four.le)
    (indepDominationNumber_pathGraph_four.ge.trans (indepDominationNumber_le_compIndepSweller _))

/-- Exact Diminisher competition-independence number of `pathGraph 4`: $I_d(P_4) = 2$. -/
@[simp] theorem compIndepDiminisher_pathGraph_four : (pathGraph 4).compIndepDiminisher = 2 := by
  exact le_antisymm ((compIndepDiminisher_le_indepNum _).trans indepNum_pathGraph_four.le)
    (indepDominationNumber_pathGraph_four.ge.trans (indepDominationNumber_le_compIndepDiminisher _))
end Families

/-! ### 2. The Goddard–Henning Competition-Independence Conjecture -/

section GoddardHenning
universe u
variable {V : Type*}

/-- **Goddard–Henning Competition-Independence Conjecture** (Goddard and Henning, *J. Combin.
Math. Combin. Comput.* 104, 2018, 161–170; open): every finite tree `T` on $n \ge 2$ vertices
satisfies $I_d(T) \le \frac{3}{4} n$. -/
def GoddardHenningCompIndepConjecture : Prop :=
  ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
    T.IsTree → 2 ≤ n → (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (n : ℝ)

lemma goddardHenningCompIndepConjecture_def :
    GoddardHenningCompIndepConjecture = ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree → 2 ≤ n → (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (n : ℝ) := by
  exact propext Iff.rfl

@[simp, grind =] lemma goddardHenningCompIndepConjecture_iff :
    GoddardHenningCompIndepConjecture ↔ ∀ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree → 2 ≤ n → (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (n : ℝ) := by rfl

/-- Universe-polymorphic `[Fintype V]` characterization of `GoddardHenningCompIndepConjecture`. -/
theorem goddardHenningCompIndepConjecture_iff_forall_fintype :
    GoddardHenningCompIndepConjecture ↔
      ∀ {W : Type u} [Fintype W] (T : SimpleGraph W),
        T.IsTree → 2 ≤ Fintype.card W →
          (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Fintype.card W : ℝ) := by
  refine ⟨fun h W _ T hT h2 ↦ ?_, fun h n T hT hn ↦ ?_⟩
  · let e := Fintype.equivFin W
    let iso : T ≃g T.comap e.symm := ⟨e, by simp⟩
    rw [iso.compIndepDiminisher_eq]
    exact h (Fintype.card W) (T.comap e.symm) (iso.isTree_iff.mp hT) h2
  · let e : Fin n ≃ ULift.{u, 0} (Fin n) := Equiv.ulift.symm
    let iso : T ≃g T.comap e.symm := ⟨e, by simp⟩
    rw [iso.compIndepDiminisher_eq]
    simpa using h (T.comap e.symm) (iso.isTree_iff.mp hT) (by simpa using hn)

/-- Universe-polymorphic `[Finite V]` characterization of `GoddardHenningCompIndepConjecture`. -/
theorem goddardHenningCompIndepConjecture_iff_forall_finite :
    GoddardHenningCompIndepConjecture ↔
      ∀ {W : Type u} [Finite W] (T : SimpleGraph W),
        T.IsTree → 2 ≤ Nat.card W →
          (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card W : ℝ) := by
  rw [goddardHenningCompIndepConjecture_iff_forall_fintype.{u}]
  refine ⟨fun h W _ T hT h2 ↦ ?_, fun h W _ T hT h2 ↦ ?_⟩
  · let _ := Fintype.ofFinite W
    simpa [Nat.card_eq_fintype_card] using h T hT (by simpa [Nat.card_eq_fintype_card] using h2)
  · simpa [Nat.card_eq_fintype_card] using h T hT (by simpa [Nat.card_eq_fintype_card] using h2)

/-- Elimination of `SimpleGraph.GoddardHenningCompIndepConjecture` on any finite tree of order at
least $2$. -/
theorem GoddardHenningCompIndepConjecture.compIndepDiminisher_le [Finite V]
    (h : GoddardHenningCompIndepConjecture) {T : SimpleGraph V} (hT : T.IsTree)
    (h2 : 2 ≤ Nat.card V) :
    (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card V : ℝ) := by
  exact goddardHenningCompIndepConjecture_iff_forall_finite.mp h T hT h2

private lemma compIndepDiminisher_le_three_quarters_iff_mul_le [Finite V] (G : SimpleGraph V) :
    ((G.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card V : ℝ)) ↔
      4 * G.compIndepDiminisher ≤ 3 * Nat.card V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact_mod_cast (by linarith : (4 : ℝ) * G.compIndepDiminisher ≤ 3 * Nat.card V)
  · have hR : (4 : ℝ) * G.compIndepDiminisher ≤ 3 * Nat.card V := by exact_mod_cast h
    linarith

/-- Every finite star graph of order at least $2$ unconditionally satisfies the Goddard–Henning
upper bound $I_d(S_{V, r}) \le \frac{3}{4}|V|$. -/
theorem compIndepDiminisher_starGraph_le_three_quarters [Finite V] (r : V)
    (h2 : 2 ≤ Nat.card V) :
    ((starGraph r).compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card V : ℝ) := by
  rw [compIndepDiminisher_le_three_quarters_iff_mul_le, compIndepDiminisher_starGraph]; omega

private lemma Connected.indepNum_add_one_le_nat_card [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) : G.indepNum + 1 ≤ Nat.card V := by
  have hle : G.indepNum ≤ Nat.card V := by rw [← cliqueNum_compl]; exact Gᶜ.cliqueNum_le_natCard
  rcases eq_or_lt_of_le hle with heq | hlt
  · exfalso; rw [← cliqueNum_compl, cliqueNum_eq_natCard, compl_eq_top] at heq; subst heq
    obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn u v
    cases p with | nil => exact huv rfl | cons hadj _ => exact hadj
  · omega

private lemma IsTree.exists_eq_starGraph_of_indepNum_add_one_eq_nat_card [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (hind : T.indepNum + 1 = Nat.card V) :
    ∃ r : V, T = starGraph r := by
  let _ := Fintype.ofFinite V; classical
  obtain ⟨S, hS, hcardS⟩ := T.exists_isNIndepSet_indepNum
  have hsdiff : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcardS,
      ← Nat.card_eq_fintype_card]; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hsdiff
  have huniv : T.IsUniversal r := fun v hrv ↦ by
    have hvS : v ∈ S := by
      by_contra hvS; have : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
      rw [hr, Finset.mem_singleton] at this; exact hrv.symm this
    obtain ⟨p⟩ := hT.connected v r
    have hadj : T.Adj v p.snd := p.adj_snd (Walk.not_nil_of_ne hrv.symm)
    have hsnd_notMem : p.snd ∉ S := fun hsndS ↦
      hS (Finset.mem_coe.mpr hvS) (Finset.mem_coe.mpr hsndS) (T.ne_of_adj hadj) hadj
    have hsnd_eq : p.snd = r := by
      have : p.snd ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnd_notMem⟩
      rwa [hr, Finset.mem_singleton] at this
    exact (hsnd_eq ▸ hadj).symm
  exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩

/-- Every finite tree on $2 \le |V| \le 5$ vertices unconditionally satisfies the Goddard–Henning
upper bound $I_d(T) \le \frac{3}{4}|V|$. -/
theorem IsTree.compIndepDiminisher_le_three_quarters_of_nat_card_le_five [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (h2 : 2 ≤ Nat.card V) (h5 : Nat.card V ≤ 5) :
    (T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Nat.card V : ℝ) := by
  rw [compIndepDiminisher_le_three_quarters_iff_mul_le]
  have : Nontrivial V := by
    let _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card] at h2
    exact Fintype.one_lt_card_iff_nontrivial.mp h2
  have hind_le := hT.connected.indepNum_add_one_le_nat_card
  have hId_le := T.compIndepDiminisher_le_indepNum
  by_cases hstar : T.indepNum + 1 = Nat.card V ∧ Nat.card V = 5
  · obtain ⟨r, rfl⟩ := hT.exists_eq_starGraph_of_indepNum_add_one_eq_nat_card hstar.1
    rw [compIndepDiminisher_starGraph]; omega
  · omega

/-- Sharpness of $2 \le n$ in `GoddardHenningCompIndepConjecture`: $I_d(P_1) = 1 > \frac{3}{4}$. -/
theorem not_compIndepDiminisher_le_three_quarters_pathGraph_one :
    ¬ (((pathGraph 1).compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Fintype.card (Fin 1) : ℝ)) := by
  rw [compIndepDiminisher_pathGraph_one, Fintype.card_fin]; norm_num

/-- Explicit $1$-vertex tree witness refuting $I_d(T) \le \frac{3}{4} |V(T)|$ without $2 \le n$. -/
theorem exists_isTree_not_compIndepDiminisher_le_three_quarters :
    ∃ T : SimpleGraph (Fin 1),
      T.IsTree ∧ ¬ ((T.compIndepDiminisher : ℝ) ≤ (3 : ℝ) / 4 * (Fintype.card (Fin 1) : ℝ)) := by
  exact ⟨pathGraph 1, isTree_pathGraph_add_one 0,
    not_compIndepDiminisher_le_three_quarters_pathGraph_one⟩
end GoddardHenning
end SimpleGraph
