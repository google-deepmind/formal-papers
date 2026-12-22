module

public import PaperLib.Combinatorics.StructuralDecomposition.LabeledGraphFin
public import PaperLib.Combinatorics.StructuralDecomposition.ModularDecomposition

/-!
# Gallai Modular Decomposition and Uniqueness for Finite Labeled Graphs

This module extends the structural decomposition library (`ModularDecomposition`) and finite
vertex-labeled simple graphs (`FinVertexLabeledGraph`) with:

1. **Two-vertex, substitution-connectivity, and `P₄` prime rigidity helpers**:
   - `SimpleGraph.two_vertex_eq_bot_or_top`: every simple graph on `2` vertices equals `⊥` or `⊤`.
   - `SimpleGraph.compl_subst`, `SimpleGraph.connected_subst_iff`,
     `SimpleGraph.connected_compl_subst_iff`: complementation and connectivity of modular
     substitutions `Q.subst H`.
   - `SimpleGraph.IsPrimeGraph.nonempty_pathGraph_four_embedding`,
     `SimpleGraph.IsPrimeGraph.nonempty_iso_pathGraph_four`: every prime graph on `≥ 3` vertices
     embeds `pathGraph 4`, and `pathGraph 4` is the unique prime graph on `4` vertices up to
     isomorphism.
2. **Low-arity compositions and context plugging as composition**:
   - `SimpleGraph.FinVertexLabeledGraph.composeZeroIso`,
     `SimpleGraph.FinVertexLabeledGraph.composeOneIso`,
     `SimpleGraph.FinVertexLabeledGraph.composeBotTwoIso`,
     `SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso`,
     `SimpleGraph.FinVertexLabeledGraph.composeTwo_is_par_or_tens`: canonical isomorphisms between
     `0`-, `1`-, and `2`-ary compositions and `.empty`, `H 0`, `par`, and `tens`.
   - `SimpleGraph.FinVertexLabeledGraph.plugFiber`,
     `SimpleGraph.FinVertexLabeledGraph.plugAsComposeIso`: viewing context plugging
     `C.plug R G` as modular composition into `(C.plug R (.single l)).graph`.
3. **Gallai 4-way decomposition, disjointness, and uniqueness**:
   - `SimpleGraph.FinVertexLabeledGraph.connected_compose_iff`,
     `SimpleGraph.FinVertexLabeledGraph.connected_compl_compose_iff`,
     `SimpleGraph.FinVertexLabeledGraph.par_not_connected`,
     `SimpleGraph.FinVertexLabeledGraph.tens_not_compl_connected`.
   - `SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp`,
     `SimpleGraph.FinVertexLabeledGraph.exists_gallai_decomp`,
     `SimpleGraph.FinVertexLabeledGraph.iso_single_of_card_eq_one`,
     `SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens`,
     `SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose`,
     `SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose`,
     `SimpleGraph.FinVertexLabeledGraph.unique_prime_compose_iso`.

## Main declarations

* `SimpleGraph.two_vertex_eq_bot_or_top`, `SimpleGraph.compl_subst`,
  `SimpleGraph.connected_subst_iff`, `SimpleGraph.connected_compl_subst_iff`,
  `SimpleGraph.IsPrimeGraph.nonempty_pathGraph_four_embedding`,
  `SimpleGraph.IsPrimeGraph.nonempty_iso_pathGraph_four`
* `SimpleGraph.FinVertexLabeledGraph.composeZeroIso`,
  `SimpleGraph.FinVertexLabeledGraph.composeOneIso`,
  `SimpleGraph.FinVertexLabeledGraph.composeBotTwoIso`,
  `SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso`,
  `SimpleGraph.FinVertexLabeledGraph.composeTwo_is_par_or_tens`,
  `SimpleGraph.FinVertexLabeledGraph.plugFiber`,
  `SimpleGraph.FinVertexLabeledGraph.plugAsComposeIso`
* `SimpleGraph.FinVertexLabeledGraph.connected_compose_iff`,
  `SimpleGraph.FinVertexLabeledGraph.connected_compl_compose_iff`,
  `SimpleGraph.FinVertexLabeledGraph.par_not_connected`,
  `SimpleGraph.FinVertexLabeledGraph.tens_not_compl_connected`,
  `SimpleGraph.FinVertexLabeledGraph.exists_firstStage_nary_decomp`,
  `SimpleGraph.FinVertexLabeledGraph.exists_gallai_decomp`,
  `SimpleGraph.FinVertexLabeledGraph.iso_single_of_card_eq_one`,
  `SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens`,
  `SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose`,
  `SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose`,
  `SimpleGraph.FinVertexLabeledGraph.unique_prime_compose_iso`

## References

* Matteo Acclavio, Ross Horne, Lutz Straßburger, *An Analytic Propositional Proof System on
  Graphs*, arXiv:2012.01102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

/-! ### Two-vertex graphs, substitution connectivity, and `P₄` rigidity -/

section GraphHelpers

/-- Every simple graph on a type of cardinality `2` is either `⊥` or `⊤`. -/
theorem two_vertex_eq_bot_or_top {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    (Q : SimpleGraph V) : Q = ⊥ ∨ Q = ⊤ := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hall : ∀ w : V, w = u ∨ w = v := by
    intro w
    by_contra! hne
    have h3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne.2.symm]
      simp [huv, hne.1.symm]
    have hle := Finset.card_le_univ ({u, v, w} : Finset V)
    rw [hcard, h3] at hle
    omega
  by_cases hadj : Q.Adj u v
  · refine Or.inr ?_
    ext x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · simp
    · simpa [huv] using hadj
    · simpa [huv.symm] using hadj.symm
    · simp
  · refine Or.inl ?_
    ext x y
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · simp
    · simpa using hadj
    · exact iff_of_false (fun h ↦ hadj h.symm) id
    · simp

/-- Complementation commutes with modular graph substitution `Q.subst H`. -/
theorem compl_subst {I : Type*} {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, SimpleGraph (W i)) :
    (Q.subst H)ᶜ = Qᶜ.subst (fun i ↦ (H i)ᶜ) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [compl_adj]
  · simp [compl_adj, subst_adj_mk_of_ne hij, hij]

private noncomputable def substWalkProj {I : Type*} {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, SimpleGraph (W i)} :
    ∀ {x y : Σ i : I, W i}, (Q.subst H).Walk x y → Q.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, @Walk.cons _ _ _ z _ hadj q => by
      classical
      by_cases hik : x.1 = z.1
      · exact hik ▸ substWalkProj q
      · exact .cons ((subst_adj_mk_of_ne hik).mp hadj) (substWalkProj q)

/-- For `2 ≤ Fintype.card I` and nonempty fibers, a modular substitution `Q.subst H` is
connected if and only if its quotient `Q` is connected. -/
theorem connected_subst_iff {I : Type*} [Fintype I] {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, SimpleGraph (W i)} (hcard : 2 ≤ Fintype.card I)
    (hW : ∀ i : I, Nonempty (W i)) :
    (Q.subst H).Connected ↔ Q.Connected := by
  have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  constructor
  · intro hc
    obtain ⟨i₀⟩ := hnt.to_nonempty
    refine { nonempty := ⟨i₀⟩, preconnected := fun i j ↦ ?_ }
    obtain ⟨p⟩ := hc ⟨i, (hW i).some⟩ ⟨j, (hW j).some⟩
    exact ⟨substWalkProj p⟩
  · intro hc
    obtain ⟨i₀⟩ := hnt.to_nonempty
    refine { nonempty := ⟨⟨i₀, (hW i₀).some⟩⟩, preconnected := fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_ }
    have hadj_of_fiber : ∀ k : I, ∃ k' : I, Q.Adj k k' := by
      intro k
      obtain ⟨k', hk'⟩ := exists_ne k
      obtain ⟨p⟩ := hc k k'
      cases p with
      | nil => exact (hk' rfl).elim
      | @cons _ m _ hkm _ => exact ⟨m, hkm⟩
    have hstep : ∀ k k' : I, Q.Adj k k' → ∀ a : W k, ∀ b : W k',
        (Q.subst H).Reachable ⟨k, a⟩ ⟨k', b⟩ :=
      fun _ _ hkk' _ _ ↦ Adj.reachable ((subst_adj_mk_of_ne hkk'.ne).mpr hkk')
    have hwalk : ∀ {a b : I}, Q.Walk a b → ∀ x : W a, ∀ y : W b,
        (Q.subst H).Reachable ⟨a, x⟩ ⟨b, y⟩ := by
      intro a b p
      induction p with
      | nil =>
          intro x y
          obtain ⟨k', hk'⟩ := hadj_of_fiber _
          exact (hstep _ k' hk' x (hW k').some).trans (hstep k' _ hk'.symm (hW k').some y)
      | @cons _ m _ hadj q ih =>
          intro x y
          exact (hstep _ m hadj x (hW m).some).trans (ih (hW m).some y)
    obtain ⟨p⟩ := hc i j
    exact hwalk p u v

/-- For `2 ≤ Fintype.card I` and nonempty fibers, `(Q.subst H)ᶜ` is connected if and only if
`Qᶜ` is connected. -/
theorem connected_compl_subst_iff {I : Type*} [Fintype I] {W : I → Type*} {Q : SimpleGraph I}
    {H : ∀ i : I, SimpleGraph (W i)} (hcard : 2 ≤ Fintype.card I)
    (hW : ∀ i : I, Nonempty (W i)) :
    (Q.subst H)ᶜ.Connected ↔ Qᶜ.Connected := by
  rw [compl_subst, connected_subst_iff hcard hW]

/-- Every finite prime graph on at least `3` vertices contains an induced copy of `pathGraph 4`. -/
theorem IsPrimeGraph.nonempty_pathGraph_four_embedding {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : 3 ≤ Nat.card V) (hG : G.IsPrimeGraph) :
    Nonempty (pathGraph 4 ↪g G) := by
  refine not_isCograph_iff.mp fun hcog ↦ ?_
  exact hcog.not_isPrimeGraph_of_three_le hcard hG

/-- `pathGraph 4` is the unique prime graph on `4` vertices up to graph isomorphism. -/
theorem IsPrimeGraph.nonempty_iso_pathGraph_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hcard : Nat.card V = 4) (hG : G.IsPrimeGraph) :
    Nonempty (G ≃g pathGraph 4) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨f⟩ := hG.nonempty_pathGraph_four_embedding (by omega)
  have hfc : Fintype.card (Fin 4) = Fintype.card V := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hfc⟩
  let e : pathGraph 4 ≃g G :=
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := f.map_rel_iff }
  exact ⟨e.symm⟩

end GraphHelpers

/-! ### Finite vertex-labeled graph compositions, Gallai decomposition, and uniqueness -/

namespace FinVertexLabeledGraph

section LowArityAndPlug

variable {L : Type u}

/-- Canonical isomorphism between a `0`-ary composition and `.empty`. -/
def composeZeroIso (Q : SimpleGraph (Fin 0)) (H : Fin 0 → FinVertexLabeledGraph L) :
    (compose Q H).Iso .empty :=
  let h0 : (compose Q H).card = (empty : FinVertexLabeledGraph L).card := by
    rw [compose_card, Fin.sum_univ_zero, empty_card]
  LabeledGraph.Iso.ofEquiv (finCongr h0)
    (fun {u _} ↦ Fin.elim0 (finCongr h0 u)) (fun u ↦ Fin.elim0 (finCongr h0 u))

theorem composeZeroIso_def (Q : SimpleGraph (Fin 0)) (H : Fin 0 → FinVertexLabeledGraph L) :
    composeZeroIso Q H = LabeledGraph.Iso.ofEquiv
      (finCongr (by rw [compose_card, Fin.sum_univ_zero, empty_card]))
      (fun {u _} ↦ Fin.elim0 (finCongr (by rw [compose_card, Fin.sum_univ_zero]) u))
      (fun u ↦ Fin.elim0 (finCongr (by rw [compose_card, Fin.sum_univ_zero]) u)) :=
  rfl

/-- Canonical isomorphism between a `1`-ary composition and its unique fiber `H 0`. -/
def composeOneIso (Q : SimpleGraph (Fin 1)) (H : Fin 1 → FinVertexLabeledGraph L) :
    (compose Q H).Iso (H 0) :=
  (composeIso Q H).trans <|
    LabeledGraph.Iso.ofEquiv
      { toFun := fun x ↦ (Fin.eq_zero x.1) ▸ x.2
        invFun := fun v ↦ ⟨0, v⟩
        left_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl
        right_inv := fun _ ↦ rfl }
      (fun {x y} ↦ by
        rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
        obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        simp)
      (fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl)

theorem composeOneIso_def (Q : SimpleGraph (Fin 1)) (H : Fin 1 → FinVertexLabeledGraph L) :
    composeOneIso Q H =
      (composeIso Q H).trans
        (LabeledGraph.Iso.ofEquiv
          { toFun := fun x ↦ (Fin.eq_zero x.1) ▸ x.2
            invFun := fun v ↦ ⟨0, v⟩
            left_inv := fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl
            right_inv := fun _ ↦ rfl }
          (fun {x y} ↦ by
            rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
            obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
            simp)
          (fun ⟨i, _⟩ ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rfl)) := rfl

theorem composeOneIso_symm_apply (Q : SimpleGraph (Fin 1))
    (H : Fin 1 → FinVertexLabeledGraph L) (v : Fin (H 0).card) :
    (composeOneIso Q H).symm v = finSigmaFinEquiv ⟨0, v⟩ := rfl

/-- Canonical isomorphism between `compose ⊥ H` on `Fin 2` and `(H 0).par (H 1)`. -/
def composeBotTwoIso (H : Fin 2 → FinVertexLabeledGraph L) :
    (compose (⊥ : SimpleGraph (Fin 2)) H).Iso ((H 0).par (H 1)) :=
  let e : ((i : Fin 2) × Fin (H i).card) ≃ (Fin (H 0).card ⊕ Fin (H 1).card) :=
    { toFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      invFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  (composeIso (⊥ : SimpleGraph (Fin 2)) H).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
          try omega
        all_goals simp [LabeledGraph.par_graph, e])
      (fun x ↦ by rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
      (parIso (H 0) (H 1)).symm

theorem composeBotTwoIso_def (H : Fin 2 → FinVertexLabeledGraph L) :
    composeBotTwoIso H =
      (composeIso (⊥ : SimpleGraph (Fin 2)) H).trans
        ((LabeledGraph.Iso.ofEquiv
          { toFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
            invFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
            left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
            right_inv := fun | .inl _ => rfl | .inr _ => rfl }
          (fun {x y} ↦ by
            rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
              try omega
            all_goals simp [LabeledGraph.par_graph])
          (fun x ↦ by
            rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
          (parIso (H 0) (H 1)).symm) := rfl

theorem composeBotTwoIso_symm_apply_inl (H : Fin 2 → FinVertexLabeledGraph L)
    (u : Fin (H 0).card) :
    (composeBotTwoIso H).symm (Fin.castAdd (H 1).card u) = finSigmaFinEquiv ⟨0, u⟩ := by
  rw [← finSumFinEquiv_apply_left]
  apply (composeBotTwoIso H).injective
  erw [(composeBotTwoIso H).apply_symm_apply]
  dsimp only [composeBotTwoIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    composeIso_apply, Equiv.symm_apply_apply, parIso_symm_apply]
  rfl

theorem composeBotTwoIso_symm_apply_inr (H : Fin 2 → FinVertexLabeledGraph L)
    (v : Fin (H 1).card) :
    (composeBotTwoIso H).symm (Fin.natAdd (H 0).card v) = finSigmaFinEquiv ⟨1, v⟩ := by
  rw [← finSumFinEquiv_apply_right]
  apply (composeBotTwoIso H).injective
  erw [(composeBotTwoIso H).apply_symm_apply]
  dsimp only [composeBotTwoIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    composeIso_apply, Equiv.symm_apply_apply, parIso_symm_apply]
  rfl

/-- Canonical isomorphism between `compose ⊤ H` on `Fin 2` and `(H 0).tens (H 1)`. -/
def composeTopTwoIso (H : Fin 2 → FinVertexLabeledGraph L) :
    (compose (⊤ : SimpleGraph (Fin 2)) H).Iso ((H 0).tens (H 1)) :=
  let e : ((i : Fin 2) × Fin (H i).card) ≃ (Fin (H 0).card ⊕ Fin (H 1).card) :=
    { toFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
      invFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
      left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  (composeIso (⊤ : SimpleGraph (Fin 2)) H).trans <|
    (LabeledGraph.Iso.ofEquiv e
      (fun {x y} ↦ by
        rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
          try omega
        all_goals simp [LabeledGraph.tens_graph, e])
      (fun x ↦ by rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
      (tensIso (H 0) (H 1)).symm

theorem composeTopTwoIso_def (H : Fin 2 → FinVertexLabeledGraph L) :
    composeTopTwoIso H =
      (composeIso (⊤ : SimpleGraph (Fin 2)) H).trans
        ((LabeledGraph.Iso.ofEquiv
          { toFun := fun | ⟨⟨0, _⟩, u⟩ => .inl u | ⟨⟨1, _⟩, v⟩ => .inr v
            invFun := fun | .inl u => ⟨0, u⟩ | .inr v => ⟨1, v⟩
            left_inv := fun | ⟨⟨0, _⟩, _⟩ => rfl | ⟨⟨1, _⟩, _⟩ => rfl
            right_inv := fun | .inl _ => rfl | .inr _ => rfl }
          (fun {x y} ↦ by
            rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩ <;> rcases y with ⟨⟨_ | _ | _, hj⟩, v⟩ <;>
              try omega
            all_goals simp [LabeledGraph.tens_graph])
          (fun x ↦ by
            rcases x with ⟨⟨_ | _ | _, hi⟩, u⟩; exacts [rfl, rfl, by omega])).trans
          (tensIso (H 0) (H 1)).symm) := rfl

theorem composeTopTwoIso_symm_apply_inl (H : Fin 2 → FinVertexLabeledGraph L)
    (u : Fin (H 0).card) :
    (composeTopTwoIso H).symm (Fin.castAdd (H 1).card u) = finSigmaFinEquiv ⟨0, u⟩ := by
  rw [← finSumFinEquiv_apply_left]
  apply (composeTopTwoIso H).injective
  erw [(composeTopTwoIso H).apply_symm_apply]
  dsimp only [composeTopTwoIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    composeIso_apply, Equiv.symm_apply_apply, tensIso_symm_apply]
  rfl

theorem composeTopTwoIso_symm_apply_inr (H : Fin 2 → FinVertexLabeledGraph L)
    (v : Fin (H 1).card) :
    (composeTopTwoIso H).symm (Fin.natAdd (H 0).card v) = finSigmaFinEquiv ⟨1, v⟩ := by
  rw [← finSumFinEquiv_apply_right]
  apply (composeTopTwoIso H).injective
  erw [(composeTopTwoIso H).apply_symm_apply]
  dsimp only [composeTopTwoIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    composeIso_apply, Equiv.symm_apply_apply, tensIso_symm_apply]
  rfl

/-- Any binary composition `compose Q H` is isomorphic to either `(H 0).par (H 1)` or
`(H 0).tens (H 1)`. -/
theorem composeTwo_is_par_or_tens (Q : SimpleGraph (Fin 2))
    (H : Fin 2 → FinVertexLabeledGraph L) :
    Nonempty ((compose Q H).Iso ((H 0).par (H 1))) ∨
      Nonempty ((compose Q H).Iso ((H 0).tens (H 1))) := by
  rcases two_vertex_eq_bot_or_top (Fintype.card_fin 2) Q with rfl | rfl
  · exact Or.inl ⟨composeBotTwoIso H⟩
  · exact Or.inr ⟨composeTopTwoIso H⟩

/-- Fiber family realizing `C.plug R G` as a composition into `(C.plug R (.single l)).graph`. -/
def plugFiber (C G : FinVertexLabeledGraph L) :
    Fin (C.card + 1) → FinVertexLabeledGraph L :=
  fun k ↦ match finSumFinEquiv.symm k with
    | .inl i => .single (C.label i)
    | .inr _ => G

theorem plugFiber_def (C G : FinVertexLabeledGraph L) (k : Fin (C.card + 1)) :
    plugFiber C G k = match finSumFinEquiv.symm k with
      | .inl i => .single (C.label i)
      | .inr _ => G := rfl

theorem plugFiber_inl (C G : FinVertexLabeledGraph L) (i : Fin C.card) :
    plugFiber C G (finSumFinEquiv (.inl i)) = .single (C.label i) := by
  simp [plugFiber_def]

theorem plugFiber_inr (C G : FinVertexLabeledGraph L) (j : Fin 1) :
    plugFiber C G (finSumFinEquiv (.inr j)) = G := by
  simp [plugFiber_def]

@[simp] theorem plugFiber_castAdd (C G : FinVertexLabeledGraph L) (i : Fin C.card) :
    plugFiber C G (Fin.castAdd 1 i) = .single (C.label i) := by
  rw [← finSumFinEquiv_apply_left, plugFiber_inl]

@[simp] theorem plugFiber_natAdd (C G : FinVertexLabeledGraph L) (j : Fin 1) :
    plugFiber C G (Fin.natAdd C.card j) = G := by
  rw [← finSumFinEquiv_apply_right, plugFiber_inr]

/-- Quotient simple graph on `Fin (C.card + 1)` obtained from `C.plug R (.single l)` by
reindexing along `C.card + 1 = (C.plug R (.single l)).card`. -/
def plugQuotientGraph (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) (l : L) :
    SimpleGraph (Fin (C.card + 1)) :=
  (C.plug R (.single l)).graph.comap (finCongr (by rw [plug_card, single_card]))

theorem plugQuotientGraph_def (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) (l : L) :
    plugQuotientGraph C R l =
      (C.plug R (.single l)).graph.comap (finCongr (by rw [plug_card, single_card])) := rfl

/-- Canonical dependent-sum equivalence between the fiber vertices of `plugFiber C G` and
`Fin C.card ⊕ Fin G.card`. -/
def plugAsComposeEquiv (C G : FinVertexLabeledGraph L) :
    ((k : Fin (C.card + 1)) × Fin (plugFiber C G k).card) ≃ (Fin C.card ⊕ Fin G.card) where
  toFun
    | ⟨k, u⟩ => if h : (k : ℕ) < C.card then .inl ⟨k.val, h⟩
        else .inr ⟨u.val, Nat.lt_of_lt_of_eq u.isLt (by
          have hk : k = Fin.natAdd C.card (0 : Fin 1) := Fin.ext (by simp; have := k.isLt; omega)
          rw [hk, plugFiber_natAdd])⟩
  invFun
    | .inl i => ⟨Fin.castAdd 1 i,
        Fin.cast (by rw [plugFiber_castAdd, single_card]) (0 : Fin 1)⟩
    | .inr u => ⟨Fin.natAdd C.card (0 : Fin 1),
        Fin.cast (by rw [plugFiber_natAdd]) u⟩
  left_inv
    | ⟨k, u⟩ => by
        dsimp only
        split_ifs with h
        · have hk : Fin.castAdd 1 ⟨k.val, h⟩ = k := Fin.ext rfl
          refine Sigma.ext hk ?_
          apply (Fin.heq_ext_iff (congrArg (fun x ↦ (plugFiber C G x).card) hk)).mpr
          have h1 : (plugFiber C G k).card = 1 := by
            rw [← hk, plugFiber_castAdd, single_card]
          have hu1 : (u : ℕ) < 1 := Nat.lt_of_lt_of_eq u.isLt h1
          dsimp
          omega
        · have hk : Fin.natAdd C.card (0 : Fin 1) = k := Fin.ext (by simp; have := k.isLt; omega)
          exact Sigma.ext hk
            ((Fin.heq_ext_iff (congrArg (fun x ↦ (plugFiber C G x).card) hk)).mpr rfl)
  right_inv
    | .inl i => by
        dsimp only
        split_ifs with h
        · exact congrArg Sum.inl (Fin.ext rfl)
        · exact False.elim (h i.isLt)
    | .inr u => by
        dsimp only
        split_ifs with h
        · simp at h
        · exact congrArg Sum.inr (Fin.ext rfl)

@[simp] theorem plugAsComposeEquiv_symm_apply_inl (C G : FinVertexLabeledGraph L)
    (i : Fin C.card) :
    (plugAsComposeEquiv C G).symm (.inl i) =
      ⟨Fin.castAdd 1 i, Fin.cast (by rw [plugFiber_castAdd, single_card]) (0 : Fin 1)⟩ := rfl

@[simp] theorem plugAsComposeEquiv_symm_apply_inr (C G : FinVertexLabeledGraph L)
    (u : Fin G.card) :
    (plugAsComposeEquiv C G).symm (.inr u) =
      ⟨Fin.natAdd C.card (0 : Fin 1), Fin.cast (by rw [plugFiber_natAdd]) u⟩ := rfl

theorem plugAsComposeEquiv_apply_castAdd (C G : FinVertexLabeledGraph L)
    (i : Fin C.card) (u : Fin (plugFiber C G (Fin.castAdd 1 i)).card) :
    plugAsComposeEquiv C G ⟨Fin.castAdd 1 i, u⟩ = .inl i := by
  dsimp [plugAsComposeEquiv]
  split_ifs with h
  · exact congrArg Sum.inl (Fin.ext rfl)
  · exact False.elim (h i.isLt)

theorem plugAsComposeEquiv_apply_natAdd (C G : FinVertexLabeledGraph L)
    (u : Fin G.card) :
    plugAsComposeEquiv C G
      ⟨Fin.natAdd C.card (0 : Fin 1), Fin.cast (by rw [plugFiber_natAdd]) u⟩ = .inr u :=
  (plugAsComposeEquiv C G).apply_symm_apply (.inr u)

theorem plugAsComposeEquiv_symm_adj (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (G : FinVertexLabeledGraph L) (l : L) {x y : Fin C.card ⊕ Fin G.card} :
    (LabeledGraph.compose (plugQuotientGraph C R l)
        (fun i ↦ (plugFiber C G i).toLabeledGraph)).graph.Adj
        ((plugAsComposeEquiv C G).symm x) ((plugAsComposeEquiv C G).symm y) ↔
      (C.toLabeledGraph.plug R G.toLabeledGraph).graph.Adj x y := by
  rw [LabeledGraph.compose_graph]
  let hcard : C.card + 1 = (C.plug R (.single l)).card := by rw [plug_card, single_card]
  rcases x with i | u <;> rcases y with j | v
  · dsimp [plugAsComposeEquiv]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have hne : (Fin.castAdd 1 i : Fin (C.card + 1)) ≠ Fin.castAdd 1 j := by
        intro h; exact hij (Fin.ext (by simpa using congrArg Fin.val h))
      rw [subst_adj_mk_of_ne hne]
      change (C.plug R (.single l)).graph.Adj
        (finCongr hcard (Fin.castAdd 1 i))
        (finCongr hcard (Fin.castAdd 1 j)) ↔
        (C.toLabeledGraph.plug R G.toLabeledGraph).graph.Adj (.inl i) (.inl j)
      have hi : finCongr hcard (Fin.castAdd 1 i) =
          (finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card) :
            Fin (C.plug R (.single l)).card) := Fin.ext rfl
      have hj : finCongr hcard (Fin.castAdd 1 j) =
          (finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card) :
            Fin (C.plug R (.single l)).card) := Fin.ext rfl
      rw [hi, hj]
      have hadj := (plugIso C R (.single l)).map_adj_iff
        (u := finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card))
        (v := finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card))
      have h1 : (plugIso C R (.single l))
          (finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card)) = .inl i := by
        rw [plugIso_apply, Equiv.symm_apply_apply]
      have h2 : (plugIso C R (.single l))
          (finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card)) = .inl j := by
        rw [plugIso_apply, Equiv.symm_apply_apply]
      rw [h1, h2, LabeledGraph.plug_adj_inl_inl] at hadj
      exact hadj.symm
  · dsimp [plugAsComposeEquiv]
    have hne : (Fin.castAdd 1 i : Fin (C.card + 1)) ≠ Fin.natAdd C.card (0 : Fin 1) := by
      intro h
      have hlt : (Fin.castAdd 1 i : ℕ) < C.card := i.isLt
      have heq := congrArg Fin.val h
      simp at heq
      omega
    rw [subst_adj_mk_of_ne hne]
    let z : Fin (single l).card := ⟨0, by simp⟩
    change (C.plug R (.single l)).graph.Adj
      (finCongr hcard (Fin.castAdd 1 i))
      (finCongr hcard (Fin.natAdd C.card (0 : Fin 1))) ↔
      (C.toLabeledGraph.plug R G.toLabeledGraph).graph.Adj (.inl i) (.inr v)
    have hi : finCongr hcard (Fin.castAdd 1 i) =
        (finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card) :
          Fin (C.plug R (.single l)).card) := Fin.ext rfl
    have hz : finCongr hcard (Fin.natAdd C.card (0 : Fin 1)) =
        (finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card) :
          Fin (C.plug R (.single l)).card) := Fin.ext rfl
    rw [hi, hz]
    have hadj := (plugIso C R (.single l)).map_adj_iff
      (u := finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card))
      (v := finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card))
    have h1 : (plugIso C R (.single l))
        (finSumFinEquiv (.inl i : Fin C.card ⊕ Fin (single l).card)) = .inl i := by
      rw [plugIso_apply, Equiv.symm_apply_apply]
    have h2 : (plugIso C R (.single l))
        (finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card)) = .inr z := by
      rw [plugIso_apply, Equiv.symm_apply_apply]
    rw [h1, h2, LabeledGraph.plug_adj_inl_inr] at hadj
    exact hadj.symm
  · dsimp [plugAsComposeEquiv]
    have hne : (Fin.natAdd C.card (0 : Fin 1) : Fin (C.card + 1)) ≠ Fin.castAdd 1 j := by
      intro h
      have hlt : (Fin.castAdd 1 j : ℕ) < C.card := j.isLt
      have heq := congrArg Fin.val h
      simp at heq
      omega
    rw [subst_adj_mk_of_ne hne]
    let z : Fin (single l).card := ⟨0, by simp⟩
    change (C.plug R (.single l)).graph.Adj
      (finCongr hcard (Fin.natAdd C.card (0 : Fin 1)))
      (finCongr hcard (Fin.castAdd 1 j)) ↔
      (C.toLabeledGraph.plug R G.toLabeledGraph).graph.Adj (.inr u) (.inl j)
    have hz : finCongr hcard (Fin.natAdd C.card (0 : Fin 1)) =
        (finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card) :
          Fin (C.plug R (.single l)).card) := Fin.ext rfl
    have hj : finCongr hcard (Fin.castAdd 1 j) =
        (finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card) :
          Fin (C.plug R (.single l)).card) := Fin.ext rfl
    rw [hz, hj]
    have hadj := (plugIso C R (.single l)).map_adj_iff
      (u := finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card))
      (v := finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card))
    have h1 : (plugIso C R (.single l))
        (finSumFinEquiv (.inr z : Fin C.card ⊕ Fin (single l).card)) = .inr z := by
      rw [plugIso_apply, Equiv.symm_apply_apply]
    have h2 : (plugIso C R (.single l))
        (finSumFinEquiv (.inl j : Fin C.card ⊕ Fin (single l).card)) = .inl j := by
      rw [plugIso_apply, Equiv.symm_apply_apply]
    rw [h1, h2, LabeledGraph.plug_adj_inr_inl] at hadj
    exact hadj.symm
  · dsimp [plugAsComposeEquiv]
    rw [subst_adj_mk_same, LabeledGraph.plug_adj_inr_inr]
    have h1 : ∀ {A B : FinVertexLabeledGraph L} (h : A = B) (x y : Fin A.card),
        B.graph.Adj (Fin.cast (congrArg card h) x) (Fin.cast (congrArg card h) y) ↔
          A.graph.Adj x y := by
      rintro A _ rfl x y; rfl
    exact h1 (plugFiber_natAdd C G 0).symm u v

theorem plugAsComposeEquiv_symm_label (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (G : FinVertexLabeledGraph L) (l : L) (x : Fin C.card ⊕ Fin G.card) :
    (LabeledGraph.compose (plugQuotientGraph C R l)
        (fun i ↦ (plugFiber C G i).toLabeledGraph)).label
        ((plugAsComposeEquiv C G).symm x) =
      (C.toLabeledGraph.plug R G.toLabeledGraph).label x := by
  rw [LabeledGraph.compose_label_mk, LabeledGraph.plug_label]
  rcases x with i | u
  · dsimp [plugAsComposeEquiv]
    have h1 : ∀ {A B : FinVertexLabeledGraph L} (h : A = B) (y : Fin A.card),
        B.label (Fin.cast (congrArg card h) y) = A.label y := by
      rintro A _ rfl y; rfl
    exact (h1 (plugFiber_castAdd C G i).symm (0 : Fin 1)).trans rfl
  · dsimp [plugAsComposeEquiv]
    have h1 : ∀ {A B : FinVertexLabeledGraph L} (h : A = B) (y : Fin A.card),
        B.label (Fin.cast (congrArg card h) y) = A.label y := by
      rintro A _ rfl y; rfl
    exact h1 (plugFiber_natAdd C G 0).symm u

/-- Canonical isomorphism presenting `C.plug R G` as modular composition into the underlying
simple graph of `C.plug R (.single l)` (reindexed to `Fin (C.card + 1)`). -/
def plugAsComposeIso (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (G : FinVertexLabeledGraph L) (l : L) :
    (C.plug R G).Iso (compose (plugQuotientGraph C R l) (plugFiber C G)) :=
  (plugIso C R G).trans
    ((LabeledGraph.Iso.ofEquiv (plugAsComposeEquiv C G).symm
        (plugAsComposeEquiv_symm_adj C R G l)
        (plugAsComposeEquiv_symm_label C R G l)).trans
      (composeIso (plugQuotientGraph C R l) (plugFiber C G)).symm)

theorem plugAsComposeIso_def (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (G : FinVertexLabeledGraph L) (l : L) :
    plugAsComposeIso C R G l =
      (plugIso C R G).trans
        ((LabeledGraph.Iso.ofEquiv (plugAsComposeEquiv C G).symm
            (plugAsComposeEquiv_symm_adj C R G l)
            (plugAsComposeEquiv_symm_label C R G l)).trans
          (composeIso (plugQuotientGraph C R l) (plugFiber C G)).symm) := rfl

theorem plugAsComposeIso_symm_apply_inl (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) (G : FinVertexLabeledGraph L) (l : L) (i : Fin C.card) :
    (plugAsComposeIso C R G l).symm
      (finSigmaFinEquiv ⟨Fin.castAdd 1 i,
        Fin.cast (by rw [plugFiber_castAdd, single_card]) (0 : Fin 1)⟩) =
      Fin.castAdd G.card i := by
  conv_rhs => rw [← finSumFinEquiv_apply_left]
  apply (plugAsComposeIso C R G l).injective
  erw [(plugAsComposeIso C R G l).apply_symm_apply]
  dsimp only [plugAsComposeIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    plugIso_apply, Equiv.symm_apply_apply]
  exact (composeIso_symm_apply _ (plugFiber C G)
    ⟨Fin.castAdd 1 i, Fin.cast (by rw [plugFiber_castAdd, single_card]) (0 : Fin 1)⟩).symm

theorem plugAsComposeIso_symm_apply_inr (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) (G : FinVertexLabeledGraph L) (l : L) (u : Fin G.card) :
    (plugAsComposeIso C R G l).symm
      (finSigmaFinEquiv ⟨Fin.natAdd C.card (0 : Fin 1),
        Fin.cast (by rw [plugFiber_natAdd]) u⟩) =
      Fin.natAdd C.card u := by
  conv_rhs => rw [← finSumFinEquiv_apply_right]
  apply (plugAsComposeIso C R G l).injective
  erw [(plugAsComposeIso C R G l).apply_symm_apply]
  dsimp only [plugAsComposeIso]
  erw [LabeledGraph.Iso.trans_apply, LabeledGraph.Iso.trans_apply,
    plugIso_apply, Equiv.symm_apply_apply]
  exact (composeIso_symm_apply _ (plugFiber C G)
    ⟨Fin.natAdd C.card (0 : Fin 1), Fin.cast (by rw [plugFiber_natAdd]) u⟩).symm

end LowArityAndPlug

/-! ### Connectivity, Gallai 4-way decomposition, and uniqueness -/

section GallaiAndUniqueness

variable {L : Type u}

theorem connected_compose_iff {n : ℕ} (hn : 2 ≤ n) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (hH : ∀ i : Fin n, 0 < (H i).card) :
    (compose Q H).graph.Connected ↔ Q.Connected := by
  have hne : ∀ i : Fin n, Nonempty (Fin (H i).card) := fun i ↦ Fin.pos_iff_nonempty.mp (hH i)
  have e := (composeIso Q H).toSimpleGraphIso
  rw [e.connected_iff, LabeledGraph.compose_graph]
  exact SimpleGraph.connected_subst_iff (by simpa using hn) hne

theorem connected_compl_compose_iff {n : ℕ} (hn : 2 ≤ n) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (hH : ∀ i : Fin n, 0 < (H i).card) :
    (compose Q H).graphᶜ.Connected ↔ Qᶜ.Connected := by
  have hne : ∀ i : Fin n, Nonempty (Fin (H i).card) := fun i ↦ Fin.pos_iff_nonempty.mp (hH i)
  have e := (composeIso Q H).toSimpleGraphIso.compl
  rw [e.connected_iff, LabeledGraph.compose_graph]
  exact SimpleGraph.connected_compl_subst_iff (by simpa using hn) hne

theorem par_not_connected {G H : FinVertexLabeledGraph L} (hG : 0 < G.card) (hH : 0 < H.card) :
    ¬ (G.par H).graph.Connected := by
  rw [(parIso G H).toSimpleGraphIso.connected_iff]
  intro hc
  let u : Fin G.card ⊕ Fin H.card := .inl ⟨0, hG⟩
  let v : Fin G.card ⊕ Fin H.card := .inr ⟨0, hH⟩
  obtain ⟨p⟩ := hc u v
  obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (Set.range Sum.inl) ⟨⟨0, hG⟩, rfl⟩
    (fun ⟨w, hw⟩ ↦ Sum.inl_ne_inr hw)
  have hadj : (G.toLabeledGraph.graph ⊕g H.toLabeledGraph.graph).Adj d.fst d.snd := d.adj
  rcases hfst : d.fst with a | b
  · rcases hsnd : d.snd with c | e
    · exact hd2 (hsnd ▸ ⟨c, rfl⟩)
    · rw [hfst, hsnd] at hadj
      exact not_adj_sum_inl_inr a e hadj
  · simp [hfst] at hd1

theorem tens_not_compl_connected {G H : FinVertexLabeledGraph L} (hG : 0 < G.card)
    (hH : 0 < H.card) : ¬ (G.tens H).graphᶜ.Connected := by
  rw [(tensIso G H).toSimpleGraphIso.compl.connected_iff, LabeledGraph.tens_graph]
  have hcompl : (G.graph.join H.graph)ᶜ = G.graphᶜ ⊕g H.graphᶜ := by
    ext (x | x) (y | y) <;> simp [compl_adj]
  rw [hcompl]
  intro hc
  let u : Fin G.card ⊕ Fin H.card := .inl ⟨0, hG⟩
  let v : Fin G.card ⊕ Fin H.card := .inr ⟨0, hH⟩
  obtain ⟨p⟩ := hc u v
  obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (Set.range Sum.inl) ⟨⟨0, hG⟩, rfl⟩
    (fun ⟨w, hw⟩ ↦ Sum.inl_ne_inr hw)
  have hadj := d.adj
  rcases hfst : d.fst with a | b
  · rcases hsnd : d.snd with c | e
    · exact hd2 (hsnd ▸ ⟨c, rfl⟩)
    · rw [hfst, hsnd] at hadj
      exact not_adj_sum_inl_inr a e hadj
  · simp [hfst] at hd1

/-- Any graph with `card = 1` is isomorphic to `single (G.label 0)`. -/
theorem iso_single_of_card_eq_one {G : FinVertexLabeledGraph L} (hcard : G.card = 1) :
    ∃ l : L, Nonempty (G.Iso (.single l)) := by
  let i0 : Fin G.card := ⟨0, by omega⟩
  refine ⟨G.label i0, ⟨LabeledGraph.Iso.ofEquiv
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ ↦ i0
      left_inv := fun v ↦ Fin.ext (by have hv := v.isLt; omega)
      right_inv := fun v ↦ Fin.ext (by
        have hv : (v : ℕ) < 1 := by simpa using v.isLt
        dsimp
        omega) }
    (fun {u v} ↦ by
      have hu : u = v := Fin.ext (by have := u.isLt; have := v.isLt; omega)
      subst hu
      simp)
    (fun v ↦ by
      have hv : v = i0 := Fin.ext (by have := v.isLt; omega)
      subst hv
      rfl)⟩⟩

theorem not_par_iso_tens {A₁ B₁ A₂ B₂ : FinVertexLabeledGraph L}
    (hA₁ : 0 < A₁.card) (hB₁ : 0 < B₁.card) (hA₂ : 0 < A₂.card) (hB₂ : 0 < B₂.card) :
    IsEmpty ((A₁.par B₁).Iso (A₂.tens B₂)) := by
  refine ⟨fun e ↦ ?_⟩
  have hnc : ¬ (A₁.par B₁).graph.Connected := par_not_connected hA₁ hB₁
  have hnt : ¬ (A₂.tens B₂).graphᶜ.Connected := tens_not_compl_connected hA₂ hB₂
  have hc : (A₂.tens B₂).graph.Connected := by
    have h2 : 2 ≤ (A₂.tens B₂).card := by simp; omega
    have hne : Nonempty (Fin (A₂.tens B₂).card) := Fin.pos_iff_nonempty.mp (by omega)
    exact (preconnected_or_preconnected_compl (A₂.tens B₂).graph).resolve_right
      (fun hpc ↦ hnt ⟨hpc⟩) |> fun hp ↦ ⟨hp⟩
  exact hnc (e.toSimpleGraphIso.connected_iff.mpr hc)

theorem not_par_iso_prime_compose {n : ℕ} {A B : FinVertexLabeledGraph L}
    {P : SimpleGraph (Fin n)} {M : Fin n → FinVertexLabeledGraph L}
    (hA : 0 < A.card) (hB : 0 < B.card) (hn : 4 ≤ n) (hP : P.IsPrimeGraph)
    (hM : ∀ i, 0 < (M i).card) : IsEmpty ((A.par B).Iso (compose P M)) := by
  refine ⟨fun e ↦ ?_⟩
  have hc : (compose P M).graph.Connected :=
    (connected_compose_iff (by omega) P M hM).mpr (hP.connected_of_three_le (by simp; omega))
  exact par_not_connected hA hB (e.toSimpleGraphIso.connected_iff.mpr hc)

theorem not_tens_iso_prime_compose {n : ℕ} {A B : FinVertexLabeledGraph L}
    {P : SimpleGraph (Fin n)} {M : Fin n → FinVertexLabeledGraph L}
    (hA : 0 < A.card) (hB : 0 < B.card) (hn : 4 ≤ n) (hP : P.IsPrimeGraph)
    (hM : ∀ i, 0 < (M i).card) : IsEmpty ((A.tens B).Iso (compose P M)) := by
  refine ⟨fun e ↦ ?_⟩
  have hcc : (compose P M).graphᶜ.Connected :=
    (connected_compl_compose_iff (by omega) P M hM).mpr
      (hP.connected_compl_of_three_le (by simp; omega))
  exact tens_not_compl_connected hA hB (e.toSimpleGraphIso.compl.connected_iff.mpr hcc)

/-- First-stage `n`-ary modular decomposition for finite vertex-labeled graphs on at least `2`
vertices, decomposing `G` into strictly smaller nonempty fibers over `⊥`, `⊤`, or a prime
skeleton `Q` on `n ≥ 4` vertices. -/
theorem exists_firstStage_nary_decomp {G : FinVertexLabeledGraph L} (hcard : 2 ≤ G.card) :
    ∃ (n : ℕ) (Q : SimpleGraph (Fin n)) (H : Fin n → FinVertexLabeledGraph L),
      2 ≤ n ∧ (∀ i : Fin n, 0 < (H i).card ∧ (H i).card < G.card) ∧
      Nonempty (G.Iso (compose Q H)) ∧
      ((Q = ⊥ ∧ ∀ i : Fin n, (H i).graph.Connected) ∨
       (Q = ⊤ ∧ ∀ i : Fin n, (H i).graphᶜ.Connected) ∨
       (Q.IsPrimeGraph ∧ 4 ≤ n)) := by
  classical
  have h2V : 2 ≤ Nat.card (Fin G.card) := by simpa using hcard
  obtain ⟨I, instI, part, h2I, hpart, hcase, hlt⟩ :=
    exists_firstStage_modularDecomp (G := G.graph) h2V
  let n := Fintype.card I
  let eI : Fin n ≃ I := (Fintype.equivFin I).symm
  let part' : Fin n → Set (Fin G.card) := fun i ↦ part (eI i)
  have hpart' : G.graph.IsModularPartition part' :=
    ⟨fun i ↦ hpart.nonempty (eI i), fun i j hij ↦ hpart.disjoint (eI.injective.ne hij), by
      ext v
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, part']
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hpart.iUnion_eq_univ.symm ▸ Set.mem_univ v)
      exact ⟨eI.symm k, by simpa using hk⟩, fun i ↦ hpart.isModule (eI i)⟩
  let Q : SimpleGraph (Fin n) := G.graph.modularQuotient part'
  let H : Fin n → FinVertexLabeledGraph L := fun i ↦ G.induce (part' i)
  have hHpos : ∀ i : Fin n, 0 < (H i).card := fun i ↦ by
    obtain ⟨v, hv⟩ := hpart'.nonempty i
    exact Fin.pos_iff_nonempty.mpr ⟨(induceIso G (part' i)).symm ⟨v, hv⟩⟩
  have hHlt : ∀ i : Fin n, (H i).card < G.card := fun i ↦ by
    have hc1 : (H i).card = Nat.card ↥(part' i) := by
      have hcard_ind : Fintype.card (Fin (H i).card) = Nat.card ↥(part' i) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr (induceIso G (part' i)).toEquiv
      simpa using hcard_ind
    rw [hc1]
    have hlt' := hlt (eI i)
    simpa using hlt'
  let eFib : ∀ i : Fin n, Fin (H i).card ≃ ↥(part' i) := fun i ↦ (induceIso G (part' i)).toEquiv
  let eSigma : ((i : Fin n) × Fin (H i).card) ≃ Fin G.card :=
    (Equiv.sigmaCongrRight eFib).trans hpart'.substIso.toEquiv
  have eIso : (compose Q H).Iso G := by
    refine (composeIso Q H).trans (LabeledGraph.Iso.ofEquiv eSigma ?_ ?_)
    · intro x y
      rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
      have hsub_u : (eSigma ⟨i, u⟩) = ((induceIso G (part' i)) u).val := rfl
      have hsub_v : (eSigma ⟨j, v⟩) = ((induceIso G (part' j)) v).val := rfl
      rcases eq_or_ne i j with rfl | hij
      · simp only [LabeledGraph.compose_graph, subst_adj_mk_same]
        rw [hsub_u, hsub_v]
        exact ((induceIso G (part' i)).map_adj_iff).symm
      · simp only [LabeledGraph.compose_graph, subst_adj_mk_of_ne hij]
        have huMem : (eSigma ⟨i, u⟩) ∈ part' i := ((induceIso G (part' i)) u).property
        have hvMem : (eSigma ⟨j, v⟩) ∈ part' j := ((induceIso G (part' j)) v).property
        rw [hpart'.modularQuotient_adj_iff_forall hij]
        exact ⟨fun h _ ha _ hb ↦
          (hpart'.modularQuotient_adj_iff_forall hij).mp ⟨hij, _, huMem, _, hvMem, h⟩ _ ha _ hb,
          fun h ↦ h _ huMem _ hvMem⟩
    · intro ⟨i, u⟩
      have hsub_u : (eSigma ⟨i, u⟩) = ((induceIso G (part' i)) u).val := rfl
      have hlab := (induceIso G (part' i)).map_label u
      simpa [LabeledGraph.compose_label_mk, hsub_u] using hlab
  have eQ : Q ≃g G.graph.modularQuotient part :=
    { toEquiv := eI
      map_rel_iff' := fun {i j} ↦ by
        simp only [Q, modularQuotient_adj, part', eI.injective.ne_iff] }
  have hQiff : ∀ i j : Fin n, Q.Adj i j ↔ (G.graph.modularQuotient part).Adj (eI i) (eI j) :=
    fun i j ↦ by simp only [Q, modularQuotient_adj, part', eI.injective.ne_iff]
  refine ⟨n, Q, H, h2I, fun i ↦ ⟨hHpos i, hHlt i⟩, ⟨eIso.symm⟩, ?_⟩
  rcases hcase with ⟨hbot, hfib⟩ | ⟨htop, hfib⟩ | ⟨hQ, h4⟩
  · refine Or.inl ⟨?_, fun i ↦ ?_⟩
    · ext i j
      rw [hQiff, hbot]
      simp
    · exact (induceIso G (part' i)).toSimpleGraphIso.connected_iff.mpr (hfib (eI i))
  · refine Or.inr (Or.inl ⟨?_, fun i ↦ ?_⟩)
    · ext i j
      rw [hQiff, htop]
      simp [eI.injective.ne_iff]
    · exact (induceIso G (part' i)).toSimpleGraphIso.compl.connected_iff.mpr (hfib (eI i))
  · exact Or.inr (Or.inr ⟨eQ.symm.isPrimeGraph_iff.mp hQ, h4⟩)

private def compose_bot_succ_iso_par {n : ℕ} (H : Fin (n + 2) → FinVertexLabeledGraph L) :
    (compose (⊥ : SimpleGraph (Fin (n + 2))) H).Iso
      ((H 0).par (compose (⊥ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ))) := by
  let iso := (composeIso (⊥ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ)).symm
  let B := compose (⊥ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ)
  let eRest : ((j : Fin (n + 1)) × Fin (H j.succ).card) ≃ Fin B.card := iso.toEquiv
  let e : ((i : Fin (n + 2)) × Fin (H i).card) ≃ (Fin (H 0).card ⊕ Fin B.card) :=
    { toFun := fun ⟨k, u⟩ ↦ Fin.cases (fun x ↦ .inl x)
        (fun j x ↦ .inr (eRest ⟨j, x⟩)) k u
      invFun := fun
        | .inl u => ⟨0, u⟩
        | .inr w => ⟨(eRest.symm w).1.succ, (eRest.symm w).2⟩
      left_inv := fun ⟨k, u⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun j x ↦ by
        dsimp
        rw [eRest.symm_apply_apply]) k u
      right_inv := fun
        | .inl u => rfl
        | .inr w => by
            dsimp
            rw [eRest.apply_symm_apply] }
  refine (composeIso (⊥ : SimpleGraph (Fin (n + 2))) H).trans
    ((LabeledGraph.Iso.ofEquiv e ?_ ?_).trans (parIso (H 0) B).symm)
  · intro ⟨i, u⟩ ⟨j, v⟩
    refine Fin.cases (fun x ↦ Fin.cases (fun y ↦ ?_) (fun j' y ↦ ?_) j)
      (fun i' x ↦ Fin.cases (fun y ↦ ?_) (fun j' y ↦ ?_) j) i u v
    · simp [e, LabeledGraph.compose_graph, subst_adj_mk_same]
    · have hne : (0 : Fin (n + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp [e, LabeledGraph.compose_graph, subst_adj_mk_of_ne hne]
    · have hne : i'.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero i'
      simp [e, LabeledGraph.compose_graph, subst_adj_mk_of_ne hne]
    · dsimp [e]
      have hadj := iso.map_adj_iff (u := ⟨i', x⟩) (v := ⟨j', y⟩)
      change B.graph.Adj (eRest ⟨i', x⟩) (eRest ⟨j', y⟩) ↔
        (LabeledGraph.compose (⊥ : SimpleGraph (Fin (n + 1)))
          (fun k ↦ (H k.succ).toLabeledGraph)).graph.Adj ⟨i', x⟩ ⟨j', y⟩ at hadj
      rw [LabeledGraph.compose_graph] at hadj
      have hsum : ((H 0).toLabeledGraph.graph ⊕g B.toLabeledGraph.graph).Adj
          (.inr (eRest ⟨i', x⟩)) (.inr (eRest ⟨j', y⟩)) ↔
          B.graph.Adj (eRest ⟨i', x⟩) (eRest ⟨j', y⟩) := Iff.rfl
      rw [hsum, hadj]
      rcases eq_or_ne i' j' with rfl | hij
      · simp [subst_adj_mk_same]
      · have hij' : i'.succ ≠ j'.succ := Fin.succ_injective _ |>.ne hij
        simp [subst_adj_mk_of_ne hij, subst_adj_mk_of_ne hij']
  · intro ⟨k, u⟩
    refine Fin.cases (fun _ ↦ rfl) (fun j x ↦ ?_) k u
    dsimp [e]
    exact iso.map_label ⟨j, x⟩

private def compose_top_succ_iso_tens {n : ℕ} (H : Fin (n + 2) → FinVertexLabeledGraph L) :
    (compose (⊤ : SimpleGraph (Fin (n + 2))) H).Iso
      ((H 0).tens (compose (⊤ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ))) := by
  let iso := (composeIso (⊤ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ)).symm
  let B := compose (⊤ : SimpleGraph (Fin (n + 1))) (fun j ↦ H j.succ)
  let eRest : ((j : Fin (n + 1)) × Fin (H j.succ).card) ≃ Fin B.card := iso.toEquiv
  let e : ((i : Fin (n + 2)) × Fin (H i).card) ≃ (Fin (H 0).card ⊕ Fin B.card) :=
    { toFun := fun ⟨k, u⟩ ↦ Fin.cases (fun x ↦ .inl x)
        (fun j x ↦ .inr (eRest ⟨j, x⟩)) k u
      invFun := fun
        | .inl u => ⟨0, u⟩
        | .inr w => ⟨(eRest.symm w).1.succ, (eRest.symm w).2⟩
      left_inv := fun ⟨k, u⟩ ↦ Fin.cases (fun _ ↦ rfl) (fun j x ↦ by
        dsimp
        rw [eRest.symm_apply_apply]) k u
      right_inv := fun
        | .inl u => rfl
        | .inr w => by
            dsimp
            rw [eRest.apply_symm_apply] }
  refine (composeIso (⊤ : SimpleGraph (Fin (n + 2))) H).trans
    ((LabeledGraph.Iso.ofEquiv e ?_ ?_).trans (tensIso (H 0) B).symm)
  · intro ⟨i, u⟩ ⟨j, v⟩
    refine Fin.cases (fun x ↦ Fin.cases (fun y ↦ ?_) (fun j' y ↦ ?_) j)
      (fun i' x ↦ Fin.cases (fun y ↦ ?_) (fun j' y ↦ ?_) j) i u v
    · simp [e, LabeledGraph.compose_graph, subst_adj_mk_same]
    · have hne : (0 : Fin (n + 2)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp [e, LabeledGraph.compose_graph, subst_adj_mk_of_ne hne, hne]
    · have hne : i'.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero i'
      simp [e, LabeledGraph.compose_graph, subst_adj_mk_of_ne hne, hne]
    · dsimp [e]
      have hadj := iso.map_adj_iff (u := ⟨i', x⟩) (v := ⟨j', y⟩)
      change B.graph.Adj (eRest ⟨i', x⟩) (eRest ⟨j', y⟩) ↔
        (LabeledGraph.compose (⊤ : SimpleGraph (Fin (n + 1)))
          (fun k ↦ (H k.succ).toLabeledGraph)).graph.Adj ⟨i', x⟩ ⟨j', y⟩ at hadj
      rw [LabeledGraph.compose_graph] at hadj
      have hjoin : ((H 0).toLabeledGraph.graph.join B.toLabeledGraph.graph).Adj
          (.inr (eRest ⟨i', x⟩)) (.inr (eRest ⟨j', y⟩)) ↔
          B.graph.Adj (eRest ⟨i', x⟩) (eRest ⟨j', y⟩) := by simp
      rw [hjoin, hadj]
      rcases eq_or_ne i' j' with rfl | hij
      · simp [subst_adj_mk_same]
      · have hij' : i'.succ ≠ j'.succ := Fin.succ_injective _ |>.ne hij
        simp [subst_adj_mk_of_ne hij, subst_adj_mk_of_ne hij']
  · intro ⟨k, u⟩
    refine Fin.cases (fun _ ↦ rfl) (fun j x ↦ ?_) k u
    dsimp [e]
    exact iso.map_label ⟨j, x⟩

/-- Gallai's 4-way structural decomposition for every nonempty finite vertex-labeled graph:
either `G` is a singleton (`card = 1`), or a nontrivial `par`, or a nontrivial `tens`, or a
composition over a prime graph on `n ≥ 4` vertices with strictly smaller nonempty fibers. -/
theorem exists_gallai_decomp {G : FinVertexLabeledGraph L} (hcard : 0 < G.card) :
    (G.card = 1) ∨
    (∃ A B : FinVertexLabeledGraph L,
      0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧ B.card < G.card ∧ Nonempty (G.Iso (A.par B))) ∨
    (∃ A B : FinVertexLabeledGraph L,
      0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧ B.card < G.card ∧ Nonempty (G.Iso (A.tens B))) ∨
    (∃ (n : ℕ) (P : SimpleGraph (Fin n)) (A : Fin n → FinVertexLabeledGraph L),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i : Fin n, 0 < (A i).card ∧ (A i).card < G.card) ∧
        Nonempty (G.Iso (compose P A))) := by
  by_cases h1 : G.card = 1
  · exact Or.inl h1
  · obtain ⟨n, Q, H, hn2, hH, ⟨iso⟩, hcase⟩ := exists_firstStage_nary_decomp (G := G) (by omega)
    rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hQ, hn4⟩
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      let A := H 0
      let B := compose (⊥ : SimpleGraph (Fin (m + 1))) (fun j ↦ H j.succ)
      have hApos : 0 < A.card := (hH 0).1
      have hBpos : 0 < B.card := by
        have h0 := (hH (0 : Fin (m + 1)).succ).1
        have hle : (H (0 : Fin (m + 1)).succ).card ≤ ∑ j : Fin (m + 1), (H j.succ).card :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ (H j.succ).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
        simpa [B, compose_card] using lt_of_lt_of_le h0 hle
      have iso' : G.Iso (A.par B) := iso.trans (compose_bot_succ_iso_par H)
      have hceq : G.card = A.card + B.card := by simpa using iso'.card_eq
      exact Or.inr (Or.inl ⟨A, B, hApos, hBpos, by omega, by omega, ⟨iso'⟩⟩)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
      let A := H 0
      let B := compose (⊤ : SimpleGraph (Fin (m + 1))) (fun j ↦ H j.succ)
      have hApos : 0 < A.card := (hH 0).1
      have hBpos : 0 < B.card := by
        have h0 := (hH (0 : Fin (m + 1)).succ).1
        have hle : (H (0 : Fin (m + 1)).succ).card ≤ ∑ j : Fin (m + 1), (H j.succ).card :=
          Finset.single_le_sum (f := fun j : Fin (m + 1) ↦ (H j.succ).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
        simpa [B, compose_card] using lt_of_lt_of_le h0 hle
      have iso' : G.Iso (A.tens B) := iso.trans (compose_top_succ_iso_tens H)
      have hceq : G.card = A.card + B.card := by simpa using iso'.card_eq
      exact Or.inr (Or.inr (Or.inl ⟨A, B, hApos, hBpos, by omega, by omega, ⟨iso'⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, Q, H, hn4, hQ, hH, ⟨iso⟩⟩))

/-- Gallai prime uniqueness for `FinVertexLabeledGraph`: if `G` decomposes over two prime
skeletons `P₁` and `P₂` (`2 ≤ n₁, n₂`) with nonempty fibers, then `P₁ ≃g P₂`, and when
`4 ≤ n₁`, there is a skeleton isomorphism `e : P₁ ≃g P₂` preserving each fiber up to labeled
graph isomorphism. -/
theorem unique_prime_compose_iso {n₁ n₂ : ℕ} {G : FinVertexLabeledGraph L}
    {P₁ : SimpleGraph (Fin n₁)} {P₂ : SimpleGraph (Fin n₂)}
    {H₁ : Fin n₁ → FinVertexLabeledGraph L} {H₂ : Fin n₂ → FinVertexLabeledGraph L}
    (hn₁ : 2 ≤ n₁) (hP₁ : P₁.IsPrimeGraph) (hH₁ : ∀ i : Fin n₁, 0 < (H₁ i).card)
    (iso₁ : G.Iso (compose P₁ H₁))
    (hn₂ : 2 ≤ n₂) (hP₂ : P₂.IsPrimeGraph) (hH₂ : ∀ j : Fin n₂, 0 < (H₂ j).card)
    (iso₂ : G.Iso (compose P₂ H₂)) :
    Nonempty (P₁ ≃g P₂) ∧
      (4 ≤ n₁ → ∃ e : P₁ ≃g P₂, ∀ i : Fin n₁, Nonempty ((H₁ i).Iso (H₂ (e i)))) := by
  classical
  have hne₁ : ∀ i : Fin n₁, Nonempty (Fin (H₁ i).card) := fun i ↦ Fin.pos_iff_nonempty.mp (hH₁ i)
  have hne₂ : ∀ j : Fin n₂, Nonempty (Fin (H₂ j).card) := fun j ↦ Fin.pos_iff_nonempty.mp (hH₂ j)
  let eFull₁ : (LabeledGraph.compose P₁ (fun k ↦ (H₁ k).toLabeledGraph)).Iso G.toLabeledGraph :=
    (composeIso P₁ H₁).symm.trans iso₁.symm
  let eFull₂ : (LabeledGraph.compose P₂ (fun k ↦ (H₂ k).toLabeledGraph)).Iso G.toLabeledGraph :=
    (composeIso P₂ H₂).symm.trans iso₂.symm
  let e₁ : P₁.subst (fun i ↦ (H₁ i).graph) ≃g G.graph := eFull₁.toSimpleGraphIso
  let e₂ : P₂.subst (fun j ↦ (H₂ j).graph) ≃g G.graph := eFull₂.toSimpleGraphIso
  obtain ⟨hPiso, _⟩ := unique_prime_subst_iso (by simpa using hn₁) hP₁ hne₁ e₁
    (by simpa using hn₂) hP₂ hne₂ e₂
  refine ⟨hPiso, fun h4₁ ↦ ?_⟩
  let part₁ : Fin n₁ → Set (Fin G.card) := fun i ↦ e₁ '' Set.range (Sigma.mk i)
  let part₂ : Fin n₂ → Set (Fin G.card) := fun j ↦ e₂ '' Set.range (Sigma.mk j)
  have mkPart : ∀ {n : ℕ} {P : SimpleGraph (Fin n)} {H : Fin n → FinVertexLabeledGraph L}
      (hne : ∀ i, Nonempty (Fin (H i).card))
      (e : P.subst (fun i ↦ (H i).graph) ≃g G.graph),
      G.graph.IsModularPartition (fun i ↦ e '' Set.range (Sigma.mk i)) ∧
        (∀ i j, P.Adj i j ↔
          (G.graph.modularQuotient (fun k ↦ e '' Set.range (Sigma.mk k))).Adj i j) := by
    intro n P H hne e
    let part := fun i ↦ e '' Set.range (Sigma.mk i)
    have hpart : G.graph.IsModularPartition part := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
      · obtain ⟨w⟩ := hne i
        exact ⟨e ⟨i, w⟩, ⟨⟨i, w⟩, ⟨w, rfl⟩, rfl⟩⟩
      · dsimp only
        rw [Set.disjoint_left]
        rintro v ⟨_, ⟨w₁, rfl⟩, rfl⟩ ⟨_, ⟨w₂, rfl⟩, heq⟩
        exact hij (Sigma.mk.inj_iff.mp (e.injective heq)).1.symm
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true, part]
        obtain ⟨⟨i, w⟩, rfl⟩ := e.surjective v
        exact ⟨i, ⟨i, w⟩, ⟨w, rfl⟩, rfl⟩
      · exact e.isModule_image_iff.mpr (isModule_subst_fiber P _ i)
    refine ⟨hpart, fun i j ↦ ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [hpart.modularQuotient_adj_iff_forall hij]
      constructor
      · rintro hijP _ ⟨_, ⟨wi, rfl⟩, rfl⟩ _ ⟨_, ⟨wj, rfl⟩, rfl⟩
        rw [e.map_adj_iff, subst_adj_mk_of_ne hij]
        exact hijP
      · intro hall
        obtain ⟨wi⟩ := hne i
        obtain ⟨wj⟩ := hne j
        have hadj := hall (e ⟨i, wi⟩) ⟨⟨i, wi⟩, ⟨wi, rfl⟩, rfl⟩
          (e ⟨j, wj⟩) ⟨⟨j, wj⟩, ⟨wj, rfl⟩, rfl⟩
        rw [e.map_adj_iff, subst_adj_mk_of_ne hij] at hadj
        exact hadj
  obtain ⟨hpart₁, hQ₁⟩ := mkPart hne₁ e₁
  obtain ⟨hpart₂, hQ₂⟩ := mkPart hne₂ e₂
  let q₁ : G.graph.modularQuotient part₁ ≃g P₁ := ⟨Equiv.refl _, fun {i j} ↦ hQ₁ i j⟩
  let q₂ : G.graph.modularQuotient part₂ ≃g P₂ := ⟨Equiv.refl _, fun {i j} ↦ hQ₂ i j⟩
  have hQp₁ : (G.graph.modularQuotient part₁).IsPrimeGraph := q₁.symm.isPrimeGraph_iff.mp hP₁
  have hQp₂ : (G.graph.modularQuotient part₂).IsPrimeGraph := q₂.symm.isPrimeGraph_iff.mp hP₂
  obtain ⟨q12, he⟩ := unique_prime_isModularPartition_of_four_le hpart₁ hQp₁ (by simpa using h4₁)
    hpart₂ hQp₂ (by simpa using hn₂)
  let e : P₁ ≃g P₂ := (q₁.symm.trans q12).trans q₂
  have he' : ∀ i : Fin n₁, part₂ (e i) = part₁ i := fun i ↦ by
    change part₂ (q₂ (q12 (q₁.symm i))) = part₁ i
    have hq1 : q₁.symm i = i := rfl
    have hq2 : ∀ x, q₂ x = x := fun _ ↦ rfl
    rw [hq1, hq2]
    exact he i
  refine ⟨e, fun i ↦ ?_⟩
  have hFibIso : ∀ {n : ℕ} {P : SimpleGraph (Fin n)} {H : Fin n → FinVertexLabeledGraph L}
      (eFull : (LabeledGraph.compose P (fun k ↦ (H k).toLabeledGraph)).Iso G.toLabeledGraph)
      (k : Fin n),
      (H k).toLabeledGraph.Iso
        (G.toLabeledGraph.induce (eFull '' Set.range (Sigma.mk k))) := by
    intro n P H eFull k
    have hfst : ∀ v : ↥(eFull '' Set.range (Sigma.mk k)), (eFull.symm v.val).1 = k := by
      rintro ⟨v, _, ⟨w, rfl⟩, rfl⟩
      rw [eFull.symm_apply_apply]
    let toF : ↥(eFull '' Set.range (Sigma.mk k)) → Fin (H k).card :=
      fun v ↦ (hfst v) ▸ (eFull.symm v.val).2
    have hspec : ∀ v : ↥(eFull '' Set.range (Sigma.mk k)), eFull ⟨k, toF v⟩ = v.val := by
      rintro ⟨v, hmem⟩
      have hfst' : (eFull.symm v).1 = k := hfst ⟨v, hmem⟩
      have hmk : (⟨k, hfst' ▸ (eFull.symm v).2⟩ :
          (j : Fin n) × Fin (H j).card) = eFull.symm v := by
        cases hfst'
        rfl
      change eFull ⟨k, hfst' ▸ (eFull.symm v).2⟩ = v
      rw [hmk, eFull.apply_symm_apply]
    refine (LabeledGraph.Iso.ofEquiv
      { toFun := toF
        invFun := fun w ↦ ⟨eFull ⟨k, w⟩, ⟨⟨k, w⟩, ⟨w, rfl⟩, rfl⟩⟩
        left_inv := fun v ↦ Subtype.ext (hspec v)
        right_inv := fun w ↦ by
          have h1 := hspec ⟨eFull ⟨k, w⟩, ⟨⟨k, w⟩, ⟨w, rfl⟩, rfl⟩⟩
          exact eq_of_heq (Sigma.mk.inj_iff.mp (eFull.injective h1)).2 }
      ?_ ?_).symm
    · intro u v
      change (H k).graph.Adj (toF u) (toF v) ↔ G.graph.Adj u.val v.val
      rw [← hspec u, ← hspec v, eFull.map_adj_iff, LabeledGraph.compose_graph, subst_adj_mk_same]
    · intro v
      change (H k).label (toF v) = G.label v.val
      have hml := eFull.map_label ⟨k, toF v⟩
      change G.label (eFull ⟨k, toF v⟩) = (H k).label (toF v) at hml
      rw [← hspec v]
      exact hml.symm
  have hf₁ : (H₁ i).toLabeledGraph.Iso (G.toLabeledGraph.induce (part₁ i)) :=
    hFibIso eFull₁ i
  have hf₂ : (H₂ (e i)).toLabeledGraph.Iso (G.toLabeledGraph.induce (part₂ (e i))) :=
    hFibIso eFull₂ (e i)
  have hid : (G.toLabeledGraph.induce (part₁ i)).Iso (G.toLabeledGraph.induce (part₂ (e i))) :=
    LabeledGraph.Iso.induceCongr (LabeledGraph.Iso.refl G.toLabeledGraph)
      (fun v ↦ by simp [he' i])
  exact ⟨(hf₁.trans hid).trans hf₂.symm⟩

end GallaiAndUniqueness

end FinVertexLabeledGraph

end SimpleGraph
