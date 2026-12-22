module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Subset Torsos, Tutte 2-Separations, Quasi-4-Connectivity, and Tangles

Under standard Lean axioms, infrastructure for subset torsos, faithful minors, Tutte
$2$-separation decompositions,
quasi-$4$-connectivity, graph tangles, tangle-distinguishing separations, and canonical trees of
tangles on canonical `SimpleGraph` carriers.

## Main declarations

* `SimpleGraph.subsetTorso`, `SimpleGraph.induce_le_subsetTorso`, `SimpleGraph.subsetTorsoUnivIso`,
  `SimpleGraph.IsFaithfulMinor`, `SimpleGraph.IsFaithfulMinor.isMinor`,
  `SimpleGraph.isFaithfulMinor_subsetTorso_univ`,
  `SimpleGraph.not_isFaithfulMinor_completeGraph_bot_fin2`
* `SimpleGraph.IsTutte2SepTorso`, `SimpleGraph.Iso.isTutte2SepTorso`,
  `SimpleGraph.Iso.isTutte2SepTorso_iff`, `SimpleGraph.isTutte2SepTorso_completeGraph_of_le_three`,
  `SimpleGraph.isTutte2SepTorso_cycleGraph_four`, `SimpleGraph.not_isTutte2SepTorso_bot_fin2`,
  `SimpleGraph.IsTutte2SepDecomposition`,
  `SimpleGraph.isTutte2SepDecomposition_trivial_of_isTutte2SepTorso`
* `SimpleGraph.IsQuasiFourConnected`, `SimpleGraph.IsQuasiFourConnected.isVertexConnected`,
  `SimpleGraph.IsQuasiFourConnected.connected`,
  `SimpleGraph.isQuasiFourConnected_completeGraph_fin4`,
  `SimpleGraph.not_isQuasiFourConnected_completeGraph_fin3`
* `SimpleGraph.IsTangle`, `SimpleGraph.IsTangle.encard_lt`, `SimpleGraph.IsTangle.not_swap_mem`,
  `SimpleGraph.IsTangle.right_nonempty`, `SimpleGraph.IsTangle.mem_of_sdiff_eq_empty`,
  `SimpleGraph.DistinguishesTangles`, `SimpleGraph.EfficientlyDistinguishesTangles`,
  `SimpleGraph.IsNiceForOrder`, `SimpleGraph.IsCanonicalTreeOfTangles`,
  `SimpleGraph.IsNiceForOrder.hasAdhesionLe`, `SimpleGraph.IsCanonicalTreeOfTangles.hasAdhesionLe`,
  `SimpleGraph.eq_of_isTangle_zero`, `SimpleGraph.eq_of_isTangle_one_of_connected`,
  `SimpleGraph.eq_of_isTangle_completeGraph`, `SimpleGraph.not_isTangle_of_natCard_lt`,
  `SimpleGraph.isCanonicalTreeOfTangles_trivial_of_subsingleton`,
  `SimpleGraph.not_isCanonicalTreeOfTangles_intHasse_one`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 4. Subset Torsos, Faithful Minors, Tutte 2-Sep, Quasi-4-Connectivity, and Tangles -/

section TorsosTutteQuasiFourAndTangles

variable {V W I : Type*}

/-- The *subset torso* `G.subsetTorso S` joins distinct $u, v \in S$ iff they are adjacent in $G$
or linked by a path whose internal vertices lie in $S^c$. -/
def subsetTorso (G : SimpleGraph V) (S : Set V) : SimpleGraph S where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨
    ∃ x y : (Sᶜ : Set V), G.Adj u.val x.val ∧ G.Adj v.val y.val ∧ (G.induce Sᶜ).Reachable x y)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm,
    h.imp SimpleGraph.Adj.symm fun ⟨x, y, hux, hvy, hr⟩ ↦ ⟨y, x, hvy, hux, hr.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.subsetTorso`. -/
lemma subsetTorso_def (G : SimpleGraph V) (S : Set V) :
    G.subsetTorso S =
      { Adj := fun u v ↦ u ≠ v ∧ (G.Adj u.val v.val ∨
          ∃ x y : (Sᶜ : Set V), G.Adj u.val x.val ∧ G.Adj v.val y.val ∧ (G.induce Sᶜ).Reachable x y)
        symm := (G.subsetTorso S).symm, loopless := (G.subsetTorso S).loopless } := rfl

/-- Adjacency characterization of `SimpleGraph.subsetTorso`. -/
@[simp, grind =] lemma subsetTorso_adj_iff {G : SimpleGraph V} {S : Set V} {u v : S} :
    (G.subsetTorso S).Adj u v ↔ u ≠ v ∧ (G.Adj u.val v.val ∨
      ∃ x y : (Sᶜ : Set V), G.Adj u.val x.val ∧ G.Adj v.val y.val ∧
          (G.induce Sᶜ).Reachable x y) := Iff.rfl

/-- The induced subgraph `G.induce S` is a spanning subgraph of `G.subsetTorso S`. -/
theorem induce_le_subsetTorso (G : SimpleGraph V) (S : Set V) : G.induce S ≤ G.subsetTorso S :=
  fun _ _ hadj ↦ ⟨hadj.ne, .inl hadj⟩

/-- Canonical graph isomorphism `G.subsetTorso Set.univ ≃g G`. -/
def subsetTorsoUnivIso (G : SimpleGraph V) : G.subsetTorso Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' {u w} := by
    change G.Adj u.val w.val ↔ (G.subsetTorso Set.univ).Adj u w; rw [subsetTorso_adj_iff]
    exact ⟨fun hadj ↦ ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), .inl hadj⟩,
      fun ⟨_, h⟩ ↦ h.elim id fun ⟨x, _⟩ ↦ (x.property (Set.mem_univ x.val)).elim⟩

/-- Forward evaluation of `SimpleGraph.subsetTorsoUnivIso`. -/
@[simp, grind =] lemma subsetTorsoUnivIso_apply (G : SimpleGraph V) (u : (Set.univ : Set V)) :
    G.subsetTorsoUnivIso u = u.val := rfl

/-- Inverse evaluation of `SimpleGraph.subsetTorsoUnivIso`. -/
@[simp, grind =] lemma subsetTorsoUnivIso_symm_apply (G : SimpleGraph V) (v : V) :
    G.subsetTorsoUnivIso.symm v = ⟨v, Set.mem_univ v⟩ := rfl

/-- $H$ on $S \subseteq V$ is a *faithful minor* of $G$ if it has a minor model $B$ in $G$ with
$u \in B(u)$ for every $u \in S$. -/
def IsFaithfulMinor {S : Set V} (H : SimpleGraph S) (G : SimpleGraph V) : Prop :=
  ∃ B : S → Set V, IsMinorModel H G B ∧ ∀ u : S, u.val ∈ B u

/-- Unfolding characterization of `SimpleGraph.IsFaithfulMinor`. -/
@[simp, grind =] lemma isFaithfulMinor_iff {S : Set V} {H : SimpleGraph S} {G : SimpleGraph V} :
    IsFaithfulMinor H G ↔ ∃ B : S → Set V, IsMinorModel H G B ∧ ∀ u : S, u.val ∈ B u := Iff.rfl

/-- Every faithful minor is a graph minor. -/
theorem IsFaithfulMinor.isMinor {S : Set V} {H : SimpleGraph S} {G : SimpleGraph V}
    (h : IsFaithfulMinor H G) : IsMinor H G := let ⟨B, hB, _⟩ := h; ⟨B, hB⟩

/-- The full subset torso `G.subsetTorso Set.univ` is a faithful minor of $G$. -/
theorem isFaithfulMinor_subsetTorso_univ (G : SimpleGraph V) :
    IsFaithfulMinor (G.subsetTorso Set.univ) G :=
  ⟨fun u ↦ {u.val}, ⟨fun u ↦ Set.singleton_nonempty u.val,
    fun u ↦ (connected_iff _).mpr ⟨Preconnected.of_subsingleton, ⟨⟨u.val, rfl⟩⟩⟩,
    fun _ _ hne ↦ Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr hne),
    fun u w hadj ↦ ⟨u.val, rfl, w.val, rfl, G.subsetTorsoUnivIso.map_rel_iff.mpr hadj⟩⟩, fun _ ↦
        rfl⟩

/-- Negative faithful-minor witness on `Fin 2`: the complete graph on `Set.univ : Set (Fin 2)` is
not a faithful minor of the edgeless graph on `Fin 2`. -/
theorem not_isFaithfulMinor_completeGraph_bot_fin2 :
    ¬ IsFaithfulMinor (completeGraph (Set.univ : Set (Fin 2))) (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨B, hB, -⟩
  obtain ⟨_, -, _, -, hadj⟩ := hB.exists_adj
    (show (completeGraph (Set.univ : Set (Fin 2))).Adj ⟨0, trivial⟩ ⟨1, trivial⟩ by decide)
  exact hadj

/-- Allowed torso types in Tutte's $2$-separation decomposition: $3$-vertex-connected graphs,
cycles $C_n$ ($n \ge 3$), or complete graphs $K_n$ ($n \le 2$). -/
def IsTutte2SepTorso (H : SimpleGraph W) : Prop :=
  H.IsVertexConnected 3 ∨
    (∃ n : ℕ, 3 ≤ n ∧ Nonempty (H ≃g cycleGraph n)) ∨
    (∃ n : ℕ, n ≤ 2 ∧ Nonempty (H ≃g completeGraph (Fin n)))

/-- Unfolding characterization of `SimpleGraph.IsTutte2SepTorso`. -/
@[simp, grind =] lemma isTutte2SepTorso_iff {H : SimpleGraph W} :
    H.IsTutte2SepTorso ↔ H.IsVertexConnected 3 ∨
      (∃ n : ℕ, 3 ≤ n ∧ Nonempty (H ≃g cycleGraph n)) ∨
      (∃ n : ℕ, n ≤ 2 ∧ Nonempty (H ≃g completeGraph (Fin n))) := Iff.rfl

/-- Forward transport of `SimpleGraph.IsTutte2SepTorso` along a graph isomorphism. -/
theorem Iso.isTutte2SepTorso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsTutte2SepTorso → H₂.IsTutte2SepTorso
  | .inl h3 => .inl (e.isVertexConnected_iff.mpr h3)
  | .inr (.inl ⟨n, hn, ⟨eC⟩⟩) => .inr (.inl ⟨n, hn, ⟨e.symm.trans eC⟩⟩)
  | .inr (.inr ⟨n, hn, ⟨eK⟩⟩) => .inr (.inr ⟨n, hn, ⟨e.symm.trans eK⟩⟩)

/-- Graph isomorphism invariance of `SimpleGraph.IsTutte2SepTorso`. -/
theorem Iso.isTutte2SepTorso_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsTutte2SepTorso ↔ H₂.IsTutte2SepTorso :=
  ⟨e.isTutte2SepTorso, e.symm.isTutte2SepTorso⟩

/-- Every complete graph $K_n$ with $n \le 3$ satisfies `SimpleGraph.IsTutte2SepTorso`. -/
theorem isTutte2SepTorso_completeGraph_of_le_three {n : ℕ} (hn : n ≤ 3) :
    (completeGraph (Fin n)).IsTutte2SepTorso := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · refine .inr (.inl ⟨3, le_rfl, ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩)
    change (cycleGraph 3).Adj a b ↔ a ≠ b
    rw [cycleGraph_adj]; fin_cases a <;> fin_cases b <;> decide
  · exact .inr (.inr ⟨n, Nat.lt_succ_iff.mp hlt, ⟨RelIso.refl _⟩⟩)

/-- Positive witness: `cycleGraph 4` satisfies `SimpleGraph.IsTutte2SepTorso`. -/
theorem isTutte2SepTorso_cycleGraph_four : (cycleGraph 4).IsTutte2SepTorso :=
  .inr (.inl ⟨4, by omega, ⟨RelIso.refl _⟩⟩)

/-- Negative witness: the edgeless graph on `Fin 2` fails `SimpleGraph.IsTutte2SepTorso`. -/
theorem not_isTutte2SepTorso_bot_fin2 : ¬ (⊥ : SimpleGraph (Fin 2)).IsTutte2SepTorso := by
  rintro (h3 | ⟨n, hn, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩)
  · have hc := h3.add_one_le_natCard
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc; omega
  · have hc := Fintype.card_congr e.toEquiv; simp only [Fintype.card_fin] at hc; omega
  · have hc := Fintype.card_congr e.toEquiv; simp only [Fintype.card_fin] at hc; subst hc
    exact e.map_rel_iff.mp (e.injective.ne (by decide) : (completeGraph (Fin 2)).Adj (e 0) (e 1))

/-- `(T, X)` is a *Tutte $2$-separation decomposition* of $G$ if it is canonical, has adhesion at
most $2$, tight distinct edge-separations, and every bag torso is a faithful minor in
`IsTutte2SepTorso`. -/
def IsTutte2SepDecomposition (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) : Prop :=
  G.IsCanonicalTreeDecomposition T X ∧ HasAdhesionLe T X 2 ∧
    G.HasTightEdgeSeparations T X ∧ HasDistinctEdgeSeparations T X ∧
    ∀ t : I, IsFaithfulMinor (G.subsetTorso (X t)) G ∧ (G.subsetTorso (X t)).IsTutte2SepTorso

/-- Unfolding characterization of `SimpleGraph.IsTutte2SepDecomposition`. -/
@[simp, grind =] lemma isTutte2SepDecomposition_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} : G.IsTutte2SepDecomposition T X ↔
      G.IsCanonicalTreeDecomposition T X ∧ HasAdhesionLe T X 2 ∧
        G.HasTightEdgeSeparations T X ∧ HasDistinctEdgeSeparations T X ∧
        ∀ t : I, IsFaithfulMinor (G.subsetTorso (X t)) G ∧
          (G.subsetTorso (X t)).IsTutte2SepTorso := Iff.rfl

/-- Base case: any graph in `IsTutte2SepTorso` admits the trivial 1-bag Tutte decomposition. -/
theorem isTutte2SepDecomposition_trivial_of_isTutte2SepTorso {V : Type u} {G : SimpleGraph V}
    (hG : G.IsTutte2SepTorso) :
    G.IsTutte2SepDecomposition (⊥ : SimpleGraph (ULift.{u} (Fin 1))) (fun _ ↦ Set.univ) :=
  ⟨isCanonicalTreeDecomposition_trivial G, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
    fun _ _ _ _ h ↦ h.elim, fun _ ↦ ⟨isFaithfulMinor_subsetTorso_univ G,
      (G.subsetTorsoUnivIso.isTutte2SepTorso_iff).mpr hG⟩⟩

/-- $G$ is *quasi-$4$-connected* if it is $3$-vertex-connected and every separation of order
$\le 3$ has a strict side of size $\le 1$. -/
def IsQuasiFourConnected (G : SimpleGraph V) : Prop :=
  G.IsVertexConnected 3 ∧
    ∀ ⦃A B : Set V⦄, G.IsSeparation A B → (A ∩ B).encard ≤ 3 →
      (A \ B).Subsingleton ∨ (B \ A).Subsingleton

/-- Unfolding characterization of `SimpleGraph.IsQuasiFourConnected`. -/
@[simp, grind =] lemma isQuasiFourConnected_iff {G : SimpleGraph V} :
    G.IsQuasiFourConnected ↔ G.IsVertexConnected 3 ∧
      ∀ ⦃A B : Set V⦄, G.IsSeparation A B → (A ∩ B).encard ≤ 3 →
        (A \ B).Subsingleton ∨ (B \ A).Subsingleton := Iff.rfl

/-- Every quasi-$4$-connected graph is $3$-vertex-connected. -/
theorem IsQuasiFourConnected.isVertexConnected {G : SimpleGraph V} (h : G.IsQuasiFourConnected) :
    G.IsVertexConnected 3 := h.1

/-- Every quasi-$4$-connected graph is connected. -/
theorem IsQuasiFourConnected.connected {G : SimpleGraph V} (h : G.IsQuasiFourConnected) :
    G.Connected := h.1.connected (by decide)

/-- Positive witness: `completeGraph (Fin 4)` is quasi-$4$-connected. -/
theorem isQuasiFourConnected_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsQuasiFourConnected := by
  refine ⟨isVertexConnected_top_iff.mpr (by rw [ENat.card_eq_coe_fintype_card]; norm_num),
    fun A B hsep _ ↦ ?_⟩
  by_contra! h; obtain ⟨u, hu⟩ := h.1.nonempty; obtain ⟨v, hv⟩ := h.2.nonempty
  exact hsep.2 hu hv (fun heq ↦ hu.2 (heq ▸ hv.1))

/-- Negative witness: `completeGraph (Fin 3)` is not quasi-$4$-connected. -/
theorem not_isQuasiFourConnected_completeGraph_fin3 :
    ¬ (completeGraph (Fin 3)).IsQuasiFourConnected := fun h ↦ by
  have hc := h.1.add_one_le_natCard
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc; omega

/-- A family $\mathcal{T}$ of oriented separations is a *tangle of order $k$* in $G$ if it orients
all separations of order $< k$ and no three members cover all vertices and edges of $G$. -/
def IsTangle (G : SimpleGraph V) (k : ℕ) (𝒯 : Set (Set V × Set V)) : Prop :=
  (∀ p ∈ 𝒯, G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k) ∧
  (∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k → (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯) ∧
  ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯,
    ¬ (p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
      (u ∈ p₁.1 ∧ v ∈ p₁.1) ∨ (u ∈ p₂.1 ∧ v ∈ p₂.1) ∨ (u ∈ p₃.1 ∧ v ∈ p₃.1))

/-- Unfolding characterization of `SimpleGraph.IsTangle`. -/
@[simp, grind =] lemma isTangle_iff {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V × Set V)} :
    G.IsTangle k 𝒯 ↔
      (∀ p ∈ 𝒯, G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k) ∧
      (∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k → (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯) ∧
      ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯,
        ¬ (p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
          (u ∈ p₁.1 ∧ v ∈ p₁.1) ∨ (u ∈ p₂.1 ∧ v ∈ p₂.1) ∨ (u ∈ p₃.1 ∧ v ∈ p₃.1)) := Iff.rfl

/-- Every member of a $k$-tangle has separator size strictly less than $k$. -/
theorem IsTangle.encard_lt {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) {A B : Set V} (hAB : (A, B) ∈ 𝒯) : (A ∩ B).encard < k :=
  (hT.1 (A, B) hAB).2

/-- A tangle never contains both orientations of a separation. -/
theorem IsTangle.not_swap_mem {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) {A B : Set V} (hAB : (A, B) ∈ 𝒯) (hBA : (B, A) ∈ 𝒯) : False := by
  have hsep := (hT.1 (A, B) hAB).1
  have hor (x : V) : x ∈ A ∨ x ∈ B := show x ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ x
  refine hT.2.2 (A, B) hAB (B, A) hBA (A, B) hAB ⟨by rw [hsep.1, Set.univ_union], fun u v hadj ↦ ?_⟩
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
  · exact .inl ⟨huA, hvA⟩
  · by_cases huB : u ∈ B
    · exact .inr (.inl ⟨huB, (hor v).resolve_left hvA⟩)
    · exact (hsep.2 ⟨huA, huB⟩ ⟨(hor v).resolve_left hvA, hvA⟩ hadj).elim
  · by_cases hvB : v ∈ B
    · exact .inr (.inl ⟨(hor u).resolve_left huA, hvB⟩)
    · exact (hsep.2 ⟨hvA, hvB⟩ ⟨(hor u).resolve_left huA, huA⟩ hadj.symm).elim
  · exact .inr (.inl ⟨(hor u).resolve_left huA, (hor v).resolve_left hvA⟩)

/-- Every separation `(A, B)` in a tangle has nonempty strict right side $B \setminus A$. -/
theorem IsTangle.right_nonempty {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) {A B : Set V} (hAB : (A, B) ∈ 𝒯) : (B \ A).Nonempty := by
  by_contra hemp
  have hA : A = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
    (show x ∈ A ∪ B from (hT.1 _ hAB).1.1.symm ▸ Set.mem_univ x).elim id fun hxB ↦ by
      by_contra hxA; exact hemp ⟨x, hxB, hxA⟩⟩
  exact hT.2.2 (A, B) hAB (A, B) hAB (A, B) hAB
    ⟨by simp [hA], fun _ _ _ ↦ .inl ⟨by simp [hA], by simp [hA]⟩⟩

/-- Any separation of order $< k$ with empty strict left side lies in every $k$-tangle. -/
theorem IsTangle.mem_of_sdiff_eq_empty {G : SimpleGraph V} {k : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle k 𝒯) {A B : Set V} (hsep : G.IsSeparation A B) (hord : (A ∩ B).encard < k)
    (hL : A \ B = ∅) : (A, B) ∈ 𝒯 :=
  (hT.2.1 A B hsep hord).resolve_right fun hBA ↦ (hT.right_nonempty hBA).ne_empty hL

/-- A separation `(A, B)` *distinguishes* $\mathcal{T}_1, \mathcal{T}_2$ if they orient it
oppositely. -/
def DistinguishesTangles (A B : Set V) (𝒯₁ 𝒯₂ : Set (Set V × Set V)) : Prop :=
  ((A, B) ∈ 𝒯₁ ∧ (B, A) ∈ 𝒯₂) ∨ ((B, A) ∈ 𝒯₁ ∧ (A, B) ∈ 𝒯₂)

/-- Unfolding characterization of `SimpleGraph.DistinguishesTangles`. -/
@[simp, grind =] lemma distinguishesTangles_iff {A B : Set V} {𝒯₁ 𝒯₂ : Set (Set V × Set V)} :
    DistinguishesTangles A B 𝒯₁ 𝒯₂ ↔
      ((A, B) ∈ 𝒯₁ ∧ (B, A) ∈ 𝒯₂) ∨ ((B, A) ∈ 𝒯₁ ∧ (A, B) ∈ 𝒯₂) := Iff.rfl

/-- `(T, X)` *efficiently distinguishes all $m$-tangles* of $G$ if every pair of distinct
$m$-tangles is distinguished by an edge-separation of minimum distinguishing order. -/
def EfficientlyDistinguishesTangles (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (m : ℕ) : Prop :=
  ∀ ⦃𝒯₁ 𝒯₂ : Set (Set V × Set V)⦄, G.IsTangle m 𝒯₁ → G.IsTangle m 𝒯₂ → 𝒯₁ ≠ 𝒯₂ →
    ∃ a c : I, T.Adj a c ∧
      DistinguishesTangles (edgeSep T X a c).1 (edgeSep T X a c).2 𝒯₁ 𝒯₂ ∧
      ∀ ⦃A' B' : Set V⦄, G.IsSeparation A' B' → DistinguishesTangles A' B' 𝒯₁ 𝒯₂ →
        ((edgeSep T X a c).1 ∩ (edgeSep T X a c).2).encard ≤ (A' ∩ B').encard

/-- Unfolding characterization of `SimpleGraph.EfficientlyDistinguishesTangles`. -/
@[grind =] lemma efficientlyDistinguishesTangles_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {m : ℕ} :
    G.EfficientlyDistinguishesTangles T X m ↔
      ∀ ⦃𝒯₁ 𝒯₂ : Set (Set V × Set V)⦄, G.IsTangle m 𝒯₁ → G.IsTangle m 𝒯₂ → 𝒯₁ ≠ 𝒯₂ →
        ∃ a c : I, T.Adj a c ∧
          DistinguishesTangles (edgeSep T X a c).1 (edgeSep T X a c).2 𝒯₁ 𝒯₂ ∧
          ∀ ⦃A' B' : Set V⦄, G.IsSeparation A' B' → DistinguishesTangles A' B' 𝒯₁ 𝒯₂ →
            ((edgeSep T X a c).1 ∩ (edgeSep T X a c).2).encard ≤ (A' ∩ B').encard := Iff.rfl

/-- `(T, X)` is *nice for order $k$* if every tree edge distinguishes some pair of tangles of
order $m \le k$. -/
def IsNiceForOrder (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V) (k : ℕ) : Prop :=
  ∀ ⦃a c : I⦄, T.Adj a c →
    ∃ (m : ℕ) (𝒯₁ 𝒯₂ : Set (Set V × Set V)), m ≤ k ∧ G.IsTangle m 𝒯₁ ∧ G.IsTangle m 𝒯₂ ∧
      DistinguishesTangles (edgeSep T X a c).1 (edgeSep T X a c).2 𝒯₁ 𝒯₂

/-- Unfolding characterization of `SimpleGraph.IsNiceForOrder`. -/
@[simp, grind =] lemma isNiceForOrder_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} : G.IsNiceForOrder T X k ↔ ∀ ⦃a c : I⦄, T.Adj a c →
      ∃ (m : ℕ) (𝒯₁ 𝒯₂ : Set (Set V × Set V)), m ≤ k ∧ G.IsTangle m 𝒯₁ ∧ G.IsTangle m 𝒯₂ ∧
        DistinguishesTangles (edgeSep T X a c).1 (edgeSep T X a c).2 𝒯₁ 𝒯₂ := Iff.rfl

/-- `(T, X)` is a *canonical tree of tangles of order $k$* if it is canonical, has tight distinct
edge-separations, efficiently distinguishes all tangles of order $\le k$, and is nice for $k$. -/
def IsCanonicalTreeOfTangles (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : Prop :=
  G.IsCanonicalTreeDecomposition T X ∧ G.HasTightEdgeSeparations T X ∧
    HasDistinctEdgeSeparations T X ∧ (∀ m ≤ k, G.EfficientlyDistinguishesTangles T X m) ∧
    G.IsNiceForOrder T X k

/-- Unfolding characterization of `SimpleGraph.IsCanonicalTreeOfTangles`. -/
@[grind =] lemma isCanonicalTreeOfTangles_iff {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} : G.IsCanonicalTreeOfTangles T X k ↔
      G.IsCanonicalTreeDecomposition T X ∧ G.HasTightEdgeSeparations T X ∧
        HasDistinctEdgeSeparations T X ∧ (∀ m ≤ k, G.EfficientlyDistinguishesTangles T X m) ∧
        G.IsNiceForOrder T X k := Iff.rfl

/-- Any tree decomposition nice for order $k \ge 1$ has adhesion at most $k - 1$. -/
theorem IsNiceForOrder.hasAdhesionLe {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k : ℕ} (hTD : G.IsTreeDecomposition T X) (hk : 1 ≤ k) (hnice : G.IsNiceForOrder T X k) :
    HasAdhesionLe T X (k - 1) := by
  intro a c hadj; obtain ⟨m, 𝒯₁, _, hm, hT₁, -, hdist⟩ := hnice hadj
  have hlt : ((edgeSep T X a c).1 ∩ (edgeSep T X a c).2).encard < (m : ℕ∞) :=
    hdist.elim (fun h ↦ hT₁.encard_lt h.1)
      (fun h ↦ by simpa [Set.inter_comm] using hT₁.encard_lt h.1)
  rw [hTD.edgeSep_inter_eq hadj] at hlt
  have hltk : (X a ∩ X c).encard < (k : ℕ∞) := hlt.trans_le (Nat.cast_le.mpr hm)
  have hfin : (X a ∩ X c).Finite := Set.encard_lt_top_iff.mp (hltk.trans_le le_top)
  refine ⟨hfin, ?_⟩
  have hlt_nat : (X a ∩ X c).ncard < k := Nat.cast_lt.mp (by rwa [hfin.cast_ncard_eq])
  omega

/-- Every canonical tree of tangles of order $k \ge 1$ has adhesion at most $k - 1$. -/
theorem IsCanonicalTreeOfTangles.hasAdhesionLe {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} {k : ℕ} (hk : 1 ≤ k) (hD : G.IsCanonicalTreeOfTangles T X k) :
    HasAdhesionLe T X (k - 1) := hD.2.2.2.2.hasAdhesionLe hD.1.1 hk

private lemma eq_of_isTangle_of_sdiff_empty {G : SimpleGraph V} {m : ℕ}
    (hshore : ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < m → A \ B = ∅ ∨ B \ A = ∅)
    {𝒯₁ 𝒯₂ : Set (Set V × Set V)} (hT₁ : G.IsTangle m 𝒯₁) (hT₂ : G.IsTangle m 𝒯₂) :
    𝒯₁ = 𝒯₂ := by
  suffices hsub : ∀ {P Q : Set (Set V × Set V)}, G.IsTangle m P → G.IsTangle m Q → P ⊆ Q from
    Set.Subset.antisymm (hsub hT₁ hT₂) (hsub hT₂ hT₁)
  intro P Q hP hQ ⟨A, B⟩ hAB; obtain ⟨hsep, hord⟩ := hP.1 (A, B) hAB
  exact (hshore A B hsep hord).elim (hQ.mem_of_sdiff_eq_empty hsep hord)
    fun hR ↦ ((hP.right_nonempty hAB).ne_empty hR).elim

/-- Every simple graph admits at most one tangle of order $0$. -/
theorem eq_of_isTangle_zero {G : SimpleGraph V} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (hT₁ : G.IsTangle 0 𝒯₁) (hT₂ : G.IsTangle 0 𝒯₂) : 𝒯₁ = 𝒯₂ :=
  eq_of_isTangle_of_sdiff_empty (fun _ _ _ h ↦ (not_lt_zero h).elim) hT₁ hT₂

/-- Every connected graph admits at most one tangle of order $1$. -/
theorem eq_of_isTangle_one_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    {𝒯₁ 𝒯₂ : Set (Set V × Set V)} (hT₁ : G.IsTangle 1 𝒯₁) (hT₂ : G.IsTangle 1 𝒯₂) : 𝒯₁ = 𝒯₂ := by
  refine eq_of_isTangle_of_sdiff_empty (fun A B hsep hord ↦ ?_) hT₁ hT₂
  have hsep0 : A ∩ B = ∅ := Set.encard_eq_zero.mp (by
    cases h : (A ∩ B).encard with
    | top => simp [h] at hord
    | coe n => rw [h] at hord; have := Nat.cast_lt.mp hord; simp [show n = 0 by omega])
  by_contra! hboth; obtain ⟨u, hu⟩ := hboth.1; obtain ⟨v, hv⟩ := hboth.2
  obtain ⟨p⟩ := hconn.preconnected u v
  obtain ⟨z, -, hz⟩ := hsep.exists_mem_inter_of_walk hu.1 hv.1 p
  exact Set.notMem_empty z (hsep0 ▸ hz)

/-- Any complete graph admits at most one tangle of every order $m$. -/
theorem eq_of_isTangle_completeGraph {m : ℕ} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (hT₁ : (completeGraph V).IsTangle m 𝒯₁) (hT₂ : (completeGraph V).IsTangle m 𝒯₂) : 𝒯₁ = 𝒯₂ := by
  refine eq_of_isTangle_of_sdiff_empty (fun A B hsep _ ↦ ?_) hT₁ hT₂
  by_contra! hboth; obtain ⟨u, hu⟩ := hboth.1; obtain ⟨v, hv⟩ := hboth.2
  exact hsep.2 hu hv (fun heq ↦ hu.2 (heq ▸ hv.1))

/-- On a finite graph with $|V| < k$, no tangle of order $k$ exists. -/
theorem not_isTangle_of_natCard_lt [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hlt : Nat.card V < k) (𝒯 : Set (Set V × Set V)) : ¬ G.IsTangle k 𝒯 := by
  intro hT
  have hsep : G.IsSeparation Set.univ Set.univ := ⟨Set.union_self _, fun _ h ↦ (h.2 trivial).elim⟩
  have hord : ((Set.univ : Set V) ∩ Set.univ).encard < (k : ℕ∞) := by
    rw [Set.inter_self, Set.encard_univ, ENat.card_eq_coe_natCard]; exact Nat.cast_lt.mpr hlt
  rcases hT.2.1 Set.univ Set.univ hsep hord with h | h <;>
    exact (hT.right_nonempty h).ne_empty Set.sdiff_self

/-- Base case: if $G$ has at most one tangle of each order $\le k$, the trivial 1-bag decomposition
is a canonical tree of tangles of order $k$. -/
theorem isCanonicalTreeOfTangles_trivial_of_subsingleton {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (hsub : ∀ m ≤ k, ∀ 𝒯₁ 𝒯₂ : Set (Set V × Set V),
      G.IsTangle m 𝒯₁ → G.IsTangle m 𝒯₂ → 𝒯₁ = 𝒯₂) :
    G.IsCanonicalTreeOfTangles (⊥ : SimpleGraph (ULift.{u} (Fin 1))) (fun _ ↦ Set.univ) k :=
  ⟨isCanonicalTreeDecomposition_trivial G, fun _ _ h ↦ h.elim, fun _ _ _ _ h ↦ h.elim,
    fun m hm 𝒯₁ 𝒯₂ hT₁ hT₂ hne ↦ (hne (hsub m hm 𝒯₁ 𝒯₂ hT₁ hT₂)).elim, fun _ _ h ↦ h.elim⟩

/-- Negative witness: the unit-interval decomposition of `SimpleGraph.hasse ℤ` is not a canonical
tree of tangles of order $1$. -/
theorem not_isCanonicalTreeOfTangles_intHasse_one :
    ¬ (hasse ℤ).IsCanonicalTreeOfTangles (hasse ℤ) (fun n : ℤ ↦ {n, n + 1}) 1 := by
  intro h
  obtain ⟨m, 𝒯₁, 𝒯₂, hm, hT₁, hT₂, hdist⟩ :=
    h.2.2.2.2 (adj_hasse_int_iff.mpr (.inl rfl) : (hasse ℤ).Adj 0 1)
  have heq : 𝒯₁ = 𝒯₂ := (Nat.le_one_iff_eq_zero_or_eq_one.mp hm).elim
    (fun hm0 ↦ eq_of_isTangle_zero (hm0 ▸ hT₁) (hm0 ▸ hT₂))
    (fun hm1 ↦ eq_of_isTangle_one_of_connected isTree_hasse_int.connected (hm1 ▸ hT₁) (hm1 ▸ hT₂))
  subst heq; rcases hdist with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hT₁.not_swap_mem h1 h2

end TorsosTutteQuasiFourAndTangles

end SimpleGraph
