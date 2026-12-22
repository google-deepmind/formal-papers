module

public import PaperLib.Combinatorics.DigitalTopology.Homotopy
public import PaperLib.Combinatorics.DigitalTopology.Hyperspace

/-!
# Digital Function Graphs: Pointwise and Strong Function Spaces, Homotopy, and Retractions

Reusable Layer-3 theory of digital function graphs `(Y^X, \Phi)` and `(Y^X, \Psi)` on bundled
digitally continuous maps `SimpleGraph.DigitalMap G H` over arbitrary simple graphs:
1. Pointwise ($\Phi$-)adjacency `SimpleGraph.phiAdj` / `SimpleGraph.phiGraph` and strong
   ($\Psi$-)adjacency `SimpleGraph.psiAdj` / `SimpleGraph.psiGraph`, their `AdjOrEq`
   characterizations, graph inclusion `SimpleGraph.psiGraph_le_phiGraph`, and induced graph
   isomorphism `SimpleGraph.Iso.phiGraph`.
2. One-step and multi-step homotopy characterizations in function graphs
   (`SimpleGraph.oneStep_iff_phiGraph_adjOrEq`,
   `SimpleGraph.digitalHomotopic_iff_reachable_phiGraph`,
   `SimpleGraph.oneStep_strong_iff_psiGraph_adjOrEq`,
   `SimpleGraph.strongDigitalHomotopic_iff_reachable_psiGraph`), induced-subgraph identification
   `SimpleGraph.phiGraphInduceIso`, induced retractions (`SimpleGraph.IsDigitalRetraction.phiGraph`,
   `SimpleGraph.IsDigitalRetract.phiGraph`), and hyperspace compatibility
   `SimpleGraph.phiGraph_adjOrEq_hyperspace`.
3. Postcomposition and precomposition maps (`DigitalMap.postcompPhi`, `DigitalMap.precompPhi`),
   homotopy pushforwards, fixed-exponent and endomorphism homotopy-equivalence transfers
   (`IsDigitalHomotopyEquiv.endoPhi`, `IsPointedDigitalHomotopyEquiv.endoPhi`,
   `IsStrongDigitalHomotopyEquiv.postcompPhi`, `IsPointedStrongDigitalHomotopyEquiv.postcompPhi`,
   `IsStrongDigitalHomotopyEquiv.endoPsi`, `IsPointedStrongDigitalHomotopyEquiv.endoPsi`), and
   endomorphism contractibility preservation (`IsDigitalContractible.endoPhi`,
   `IsStrongDigitalContractible.endoPhi`, `IsPointedDigitalContractible.endoPhi`,
   `IsPointedStrongDigitalContractible.endoPhi`).
4. Concrete witnesses: `SimpleGraph.phiGraph_vs_psiGraph_pathGraph_three_witness` separating
   `psiGraph` from `phiGraph` on `pathGraph 3`, and
   `SimpleGraph.not_isStrongDigitalHomotopyEquiv_endoPhi_witness` showing on finite connected
   $c_1$-digital images in $\mathbb{Z}^2$ that pointed strong digital homotopy equivalence of $G$
   and $H$ does not imply strong digital homotopy equivalence of `phiGraph G G` and `phiGraph H H`.

## Main declarations

- Function graphs: `phiAdj`, `phiGraph`, `phiGraph_def`, `phiGraph_adj`, `phiGraph_adjOrEq_iff`,
  `psiAdj`, `psiGraph`, `psiGraph_def`, `psiGraph_adj`, `psiGraph_adjOrEq_iff`,
  `psiGraph_le_phiGraph`, `Iso.phiGraph`.
- Homotopy, induced subgraphs, retractions & hyperspaces: `oneStep_iff_phiGraph_adjOrEq`,
  `digitalHomotopic_iff_reachable_phiGraph`,
  `digitalHomotopic_iff_connectedComponentMk_phiGraph_eq`, `oneStep_strong_iff_psiGraph_adjOrEq`,
  `strongDigitalHomotopic_iff_reachable_psiGraph`,
  `strongDigitalHomotopic_iff_connectedComponentMk_psiGraph_eq`, `phiGraphInduceIso`,
  `DigitalMap.phiGraphRetraction`, `IsDigitalRetraction.postcompPhi_fix`,
  `IsDigitalRetraction.phiGraph`, `IsDigitalRetract.phiGraph`, `phiGraph_adjOrEq_hyperspace`.
- Composition & homotopy preservation: `DigitalMap.postcompPhi`, `DigitalMap.precompPhi`,
  `DigitalHomotopy.postcompPhi`, `DigitalHomotopy.IsPointed.postcompPhi`,
  `DigitalHomotopy.precompPhi`, `StrongDigitalHomotopy.postcompPhi`,
  `StrongDigitalHomotopy.IsPointed.postcompPhi`, `DigitalHomotopic.postcompPhi`,
  `StrongDigitalHomotopic.postcompPhi`, `PointedDigitalHomotopic.postcompPhi`,
  `PointedStrongDigitalHomotopic.postcompPhi`, `IsDigitalHomotopyEquiv.postcompPhi`,
  `IsStrongDigitalHomotopyEquiv.postcompPhi`, `IsPointedDigitalHomotopyEquiv.postcompPhi`,
  `IsPointedStrongDigitalHomotopyEquiv.postcompPhi`, `IsDigitalHomotopyEquiv.endoPhi`,
  `IsPointedDigitalHomotopyEquiv.endoPhi`, `IsStrongDigitalHomotopyEquiv.endoPsi`,
  `IsPointedStrongDigitalHomotopyEquiv.endoPsi`,
  `IsStrongDigitalHomotopyEquiv.endoPhi_of_contractible`,
  `IsPointedStrongDigitalHomotopyEquiv.endoPhi_of_contractible`,
  `IsDigitalContractible.endoPhi`, `IsStrongDigitalContractible.endoPhi`,
  `IsPointedDigitalContractible.endoPhi`, `IsPointedStrongDigitalContractible.endoPhi`.
- Witnesses: `pathGraphThreeClampSucc`, `phiGraph_vs_psiGraph_pathGraph_three_witness`,
  `not_isStrongDigitalHomotopyEquiv_endoPhi_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Digital Function Graphs `(Y^X, \Phi)` and `(Y^X, \Psi)` -/

section FunctionGraphs

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- Finiteness of `SimpleGraph.DigitalMap G H` whenever both vertex types are finite. -/
instance DigitalMap.instFinite [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} :
    Finite (DigitalMap G H) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Pointwise ($\Phi$-)adjacency on `SimpleGraph.DigitalMap G H`: two distinct digitally continuous
maps `f` and `g` are $\Phi$-adjacent if `f x` and `g x` satisfy `H.AdjOrEq` for every `x : V`. -/
def phiAdj (G : SimpleGraph V) (H : SimpleGraph W) (f g : DigitalMap G H) : Prop :=
  f ≠ g ∧ ∀ x : V, H.AdjOrEq (f x) (g x)

theorem phiAdj_def (G : SimpleGraph V) (H : SimpleGraph W) (f g : DigitalMap G H) :
    phiAdj G H f g = (f ≠ g ∧ ∀ x : V, H.AdjOrEq (f x) (g x)) := rfl

@[simp, grind =] theorem phiAdj_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : DigitalMap G H} :
    phiAdj G H f g ↔ f ≠ g ∧ ∀ x : V, H.AdjOrEq (f x) (g x) := Iff.rfl

/-- Symmetry of `SimpleGraph.phiAdj`. -/
theorem phiAdj_symm {G : SimpleGraph V} {H : SimpleGraph W} {f g : DigitalMap G H}
    (h : phiAdj G H f g) : phiAdj G H g f :=
  ⟨h.1.symm, fun x ↦ adjOrEq_symm (h.2 x)⟩

/-- Irreflexivity of `SimpleGraph.phiAdj`. -/
theorem phiAdj_irrefl (G : SimpleGraph V) (H : SimpleGraph W) (f : DigitalMap G H) :
    ¬ phiAdj G H f f := fun h ↦ h.1 rfl

/-- The pointwise ($\Phi$-)function graph `(Y^X, \Phi)` on `SimpleGraph.DigitalMap G H`. -/
def phiGraph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (DigitalMap G H) where
  Adj := phiAdj G H; symm.symm _ _ h := phiAdj_symm h; loopless.irrefl f h := phiAdj_irrefl G H f h

theorem phiGraph_def (G : SimpleGraph V) (H : SimpleGraph W) :
    phiGraph G H =
      { Adj := phiAdj G H
        symm.symm := fun _ _ h ↦ phiAdj_symm h
        loopless.irrefl := fun f h ↦ phiAdj_irrefl G H f h } := rfl

@[simp, grind =] theorem phiGraph_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : DigitalMap G H} : (phiGraph G H).Adj f g ↔ phiAdj G H f g := Iff.rfl

/-- Reflexive adjacency `AdjOrEq` in `phiGraph G H` holds if and only if `f x` and `g x` are
adjacent or equal in `H` at every vertex `x : V`. -/
theorem phiGraph_adjOrEq_iff {G : SimpleGraph V} {H : SimpleGraph W} {f g : DigitalMap G H} :
    (phiGraph G H).AdjOrEq f g ↔ ∀ x : V, H.AdjOrEq (f x) (g x) := by
  rw [adjOrEq_iff, phiGraph_adj, phiAdj_iff]
  constructor
  · rintro (⟨_, h⟩ | rfl)
    · exact h
    · exact fun x ↦ adjOrEq_refl H (f x)
  · intro h; by_cases hfg : f = g
    · exact Or.inr hfg
    · exact Or.inl ⟨hfg, h⟩

/-- Strong ($\Psi$-)adjacency on `SimpleGraph.DigitalMap G H`: two distinct digitally continuous
maps `f` and `g` are $\Psi$-adjacent if `G.AdjOrEq x₀ x₁` implies `H.AdjOrEq (f x₀) (g x₁)` for
all `x₀, x₁ : V`. -/
def psiAdj (G : SimpleGraph V) (H : SimpleGraph W) (f g : DigitalMap G H) : Prop :=
  f ≠ g ∧ ∀ x₀ x₁ : V, G.AdjOrEq x₀ x₁ → H.AdjOrEq (f x₀) (g x₁)

theorem psiAdj_def (G : SimpleGraph V) (H : SimpleGraph W) (f g : DigitalMap G H) :
    psiAdj G H f g = (f ≠ g ∧ ∀ x₀ x₁ : V, G.AdjOrEq x₀ x₁ → H.AdjOrEq (f x₀) (g x₁)) := rfl

@[simp, grind =] theorem psiAdj_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : DigitalMap G H} :
    psiAdj G H f g ↔ f ≠ g ∧ ∀ x₀ x₁ : V, G.AdjOrEq x₀ x₁ → H.AdjOrEq (f x₀) (g x₁) := Iff.rfl

/-- Symmetry of `SimpleGraph.psiAdj`. -/
theorem psiAdj_symm {G : SimpleGraph V} {H : SimpleGraph W} {f g : DigitalMap G H}
    (h : psiAdj G H f g) : psiAdj G H g f :=
  ⟨h.1.symm, fun x₀ x₁ hx ↦ adjOrEq_symm (h.2 x₁ x₀ (adjOrEq_symm hx))⟩

/-- Irreflexivity of `SimpleGraph.psiAdj`. -/
theorem psiAdj_irrefl (G : SimpleGraph V) (H : SimpleGraph W) (f : DigitalMap G H) :
    ¬ psiAdj G H f f := fun h ↦ h.1 rfl

/-- The strong ($\Psi$-)function graph `(Y^X, \Psi)` on `SimpleGraph.DigitalMap G H`. -/
def psiGraph (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (DigitalMap G H) where
  Adj := psiAdj G H; symm.symm _ _ h := psiAdj_symm h; loopless.irrefl f h := psiAdj_irrefl G H f h

theorem psiGraph_def (G : SimpleGraph V) (H : SimpleGraph W) :
    psiGraph G H =
      { Adj := psiAdj G H
        symm.symm := fun _ _ h ↦ psiAdj_symm h
        loopless.irrefl := fun f h ↦ psiAdj_irrefl G H f h } := rfl

@[simp, grind =] theorem psiGraph_adj {G : SimpleGraph V} {H : SimpleGraph W}
    {f g : DigitalMap G H} : (psiGraph G H).Adj f g ↔ psiAdj G H f g := Iff.rfl

/-- Reflexive adjacency `AdjOrEq` in `psiGraph G H` holds if and only if `G.AdjOrEq x₀ x₁`
implies `H.AdjOrEq (f x₀) (g x₁)` for all `x₀, x₁ : V`. -/
theorem psiGraph_adjOrEq_iff {G : SimpleGraph V} {H : SimpleGraph W} {f g : DigitalMap G H} :
    (psiGraph G H).AdjOrEq f g ↔
      ∀ x₀ x₁ : V, G.AdjOrEq x₀ x₁ → H.AdjOrEq (f x₀) (g x₁) := by
  rw [adjOrEq_iff, psiGraph_adj, psiAdj_iff]
  constructor
  · rintro (⟨_, h⟩ | rfl)
    · exact h
    · exact fun _ _ hx ↦ f.map_adjOrEq_of_adjOrEq hx
  · intro h; by_cases hfg : f = g
    · exact Or.inr hfg
    · exact Or.inl ⟨hfg, h⟩

/-- Every $\Psi$-adjacency is a $\Phi$-adjacency (`psiGraph G H ≤ phiGraph G H`). -/
theorem psiGraph_le_phiGraph (G : SimpleGraph V) (H : SimpleGraph W) :
    psiGraph G H ≤ phiGraph G H :=
  fun _ _ h ↦ ⟨h.1, fun x ↦ h.2 x x (adjOrEq_refl G x)⟩

private lemma iso_adjOrEq_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {a b : V₁} : G₂.AdjOrEq (e a) (e b) ↔ G₁.AdjOrEq a b := by
  rw [adjOrEq_iff, adjOrEq_iff, e.map_rel_iff, e.injective.eq_iff]

/-- Graph isomorphism on $\Phi$-function graphs induced by graph isomorphisms on the domain and
codomain. -/
def Iso.phiGraph {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) :
    SimpleGraph.phiGraph G₁ H₁ ≃g SimpleGraph.phiGraph G₂ H₂ where
  toFun f := eH.toDigitalMap.comp (f.comp eG.symm.toDigitalMap)
  invFun g := eH.symm.toDigitalMap.comp (g.comp eG.toDigitalMap)
  left_inv f := DigitalMap.ext fun x ↦ by simp
  right_inv g := DigitalMap.ext fun y ↦ by simp
  map_rel_iff' {f₁ f₂} := by
    simp only [Equiv.coe_fn_mk, phiGraph_adj, phiAdj_iff, DigitalMap.comp_apply,
      Iso.toDigitalMap_apply]
    refine and_congr ?_ ⟨fun h x ↦ ?_, fun h y ↦ (iso_adjOrEq_iff eH).mpr (h (eG.symm y))⟩
    · refine not_congr ⟨fun h ↦ DigitalMap.ext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
      have hx := DFunLike.congr_fun h (eG x)
      simp only [DigitalMap.comp_apply, Iso.toDigitalMap_apply, RelIso.symm_apply_apply] at hx
      exact eH.injective hx
    · have hx := (iso_adjOrEq_iff eH).mp (h (eG x))
      rwa [eG.symm_apply_apply x] at hx

@[simp] theorem Iso.phiGraph_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂)
    (f : DigitalMap G₁ H₁) (y : V₂) : eG.phiGraph eH f y = eH (f (eG.symm y)) := rfl

@[simp] theorem Iso.phiGraph_symm_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂)
    (g : DigitalMap G₂ H₂) (x : V₁) : (eG.phiGraph eH).symm g x = eH.symm (g (eG x)) := rfl

end FunctionGraphs

/-! ### 2. Homotopy Characterizations, Induced Subgraphs, and Hyperspace Compatibility -/

section HomotopyAndSubgraphs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two digital maps `f, g : DigitalMap G H` are homotopic in `1` step if and only if they satisfy
`AdjOrEq` in `phiGraph G H`. -/
theorem oneStep_iff_phiGraph_adjOrEq {f g : DigitalMap G H} :
    Nonempty (DigitalHomotopy G H f g 1) ↔ (phiGraph G H).AdjOrEq f g :=
  oneStep_iff_adjOrEq.trans phiGraph_adjOrEq_iff.symm

/-- Two digital maps `f, g : DigitalMap G H` are digitally homotopic if and only if `g` is
reachable from `f` in `phiGraph G H`. -/
theorem digitalHomotopic_iff_reachable_phiGraph {f g : DigitalMap G H} :
    DigitalHomotopic f g ↔ (phiGraph G H).Reachable f g := by
  constructor
  · intro hfg
    obtain ⟨m, ⟨F⟩⟩ := digitalHomotopic_iff.mp hfg
    refine reachable_iff_exists_digitalPath.mpr ⟨m, ⟨⟨F.atTime, ?_, F.atTime_zero, F.atTime_last⟩⟩⟩
    exact fun {_ _} ht ↦ phiGraph_adjOrEq_iff.mpr fun x ↦ F.adj_time x ht
  · rintro ⟨w⟩
    induction w with
    | nil => exact DigitalHomotopic.refl _
    | @cons a b _ hadj _ ih =>
      exact (DigitalHomotopic.of_adjOrEq
        (phiGraph_adjOrEq_iff.mp (adjOrEq_iff.mpr (Or.inl hadj)))).trans ih

/-- Two digital maps `f, g : DigitalMap G H` are digitally homotopic if and only if they belong to
the same connected component of `phiGraph G H`. -/
theorem digitalHomotopic_iff_connectedComponentMk_phiGraph_eq {f g : DigitalMap G H} :
    DigitalHomotopic f g ↔
      (phiGraph G H).connectedComponentMk f = (phiGraph G H).connectedComponentMk g :=
  digitalHomotopic_iff_reachable_phiGraph.trans ConnectedComponent.eq.symm

/-- Two digital maps `f, g : DigitalMap G H` admit a `1`-step strong digital homotopy if and only
if they satisfy `AdjOrEq` in `psiGraph G H`. -/
theorem oneStep_strong_iff_psiGraph_adjOrEq {f g : DigitalMap G H} :
    Nonempty (StrongDigitalHomotopy G H f g 1) ↔ (psiGraph G H).AdjOrEq f g := by
  constructor
  · rintro ⟨F⟩
    refine psiGraph_adjOrEq_iff.mpr fun x₀ x₁ hx ↦ ?_
    have h01 : (pathGraph 2).AdjOrEq 0 (Fin.last 1) := adjOrEq_iff.mpr (Or.inl (by decide))
    simpa only [StrongDigitalHomotopy.apply_zero, StrongDigitalHomotopy.apply_last] using
      F.adj_strong hx h01
  · intro hfg
    have hstep := psiGraph_adjOrEq_iff.mp hfg
    refine ⟨{
      pos := Nat.one_pos
      toFun := fun x t ↦ if t = 0 then f x else g x
      map_zero' := fun _ ↦ by simp
      map_last' := fun _ ↦ by simp
      adj_strong' := fun {x₀ x₁ t₀ t₁} hx _ ↦ by
        fin_cases t₀ <;> fin_cases t₁
        · exact f.map_adjOrEq_of_adjOrEq hx
        · change H.AdjOrEq (if (0 : Fin 2) = 0 then f x₀ else g x₀)
            (if (1 : Fin 2) = 0 then f x₁ else g x₁)
          simp only [ite_true, Fin.reduceEq, ite_false]; exact hstep x₀ x₁ hx
        · change H.AdjOrEq (if (1 : Fin 2) = 0 then f x₀ else g x₀)
            (if (0 : Fin 2) = 0 then f x₁ else g x₁)
          simp only [Fin.reduceEq, ite_false, ite_true]
          exact adjOrEq_symm (hstep x₁ x₀ (adjOrEq_symm hx))
        · exact g.map_adjOrEq_of_adjOrEq hx }⟩

/-- Two digital maps `f, g : DigitalMap G H` are strongly digitally homotopic if and only if `g`
is reachable from `f` in `psiGraph G H`. -/
theorem strongDigitalHomotopic_iff_reachable_psiGraph {f g : DigitalMap G H} :
    StrongDigitalHomotopic f g ↔ (psiGraph G H).Reachable f g := by
  constructor
  · intro hfg
    obtain ⟨m, ⟨F⟩⟩ := strongDigitalHomotopic_iff.mp hfg
    refine reachable_iff_exists_digitalPath.mpr ⟨m, ⟨⟨F.atTime, ?_, F.atTime_zero, F.atTime_last⟩⟩⟩
    exact fun {_ _} ht ↦
      psiGraph_adjOrEq_iff.mpr fun _ _ hx ↦ F.adj_strong hx (adjOrEq_iff.mpr (Or.inl ht))
  · rintro ⟨w⟩
    induction w with
    | nil => exact StrongDigitalHomotopic.refl _
    | @cons a b _ hadj _ ih =>
      exact (strongDigitalHomotopic_iff.mpr ⟨1,
        oneStep_strong_iff_psiGraph_adjOrEq.mpr (adjOrEq_iff.mpr (Or.inl hadj))⟩).trans ih

/-- Two digital maps `f, g : DigitalMap G H` are strongly digitally homotopic if and only if they
belong to the same connected component of `psiGraph G H`. -/
theorem strongDigitalHomotopic_iff_connectedComponentMk_psiGraph_eq {f g : DigitalMap G H} :
    StrongDigitalHomotopic f g ↔
      (psiGraph G H).connectedComponentMk f = (psiGraph G H).connectedComponentMk g :=
  strongDigitalHomotopic_iff_reachable_psiGraph.trans ConnectedComponent.eq.symm

/-- Canonical graph isomorphism identifying `phiGraph G (H.induce Y)` with the induced subgraph of
`phiGraph G H` on digital maps whose range is contained in `Y`. -/
def phiGraphInduceIso (G : SimpleGraph V) (H : SimpleGraph W) (Y : Set W) :
    phiGraph G (H.induce Y) ≃g
      (phiGraph G H).induce { f : DigitalMap G H | Set.range f ⊆ Y } where
  toFun f := ⟨(DigitalMap.subtypeVal H Y).comp f, by rintro _ ⟨x, rfl⟩; exact (f x).property⟩
  invFun g := ⟨fun x ↦ ⟨g.val x, g.property ⟨x, rfl⟩⟩, fun hab ↦ by
    rcases adjOrEq_iff.mp (g.val.map_adjOrEq hab) with hadj | hEq
    · exact adjOrEq_iff.mpr (Or.inl hadj)
    · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))⟩
  left_inv _ := DigitalMap.ext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext (DigitalMap.ext fun _ ↦ rfl)
  map_rel_iff' {f₁ f₂} := by
    simp only [Equiv.coe_fn_mk, induce_adj, phiGraph_adj, phiAdj_iff, DigitalMap.comp_apply,
      DigitalMap.subtypeVal_apply]
    refine and_congr ?_ (forall_congr' fun x ↦ ?_)
    · refine not_congr ⟨fun h ↦ DigitalMap.ext fun x ↦ Subtype.ext (DFunLike.congr_fun h x),
        fun h ↦ h ▸ rfl⟩
    · rw [adjOrEq_iff, adjOrEq_iff, induce_adj, Subtype.ext_iff]

@[simp] theorem phiGraphInduceIso_apply_coe (G : SimpleGraph V) (H : SimpleGraph W) (Y : Set W)
    (f : DigitalMap G (H.induce Y)) :
    (phiGraphInduceIso G H Y f).val = (DigitalMap.subtypeVal H Y).comp f := rfl

@[simp] theorem phiGraphInduceIso_symm_apply_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (Y : Set W) (g : { f : DigitalMap G H | Set.range f ⊆ Y }) (x : V) :
    (phiGraphInduceIso G H Y).symm g x = ⟨g.val x, g.property ⟨x, rfl⟩⟩ := rfl

/-- If `f` and `g` satisfy `AdjOrEq` in `phiGraph G H`, then for every nonempty finite subset
`A : NonemptyFinset V`, their images `A.image f` and `A.image g` satisfy `AdjOrEq` in
`H.hyperspaceGraph`. -/
theorem phiGraph_adjOrEq_hyperspace {f g : DigitalMap G H} (hfg : (phiGraph G H).AdjOrEq f g)
    (A : NonemptyFinset V) : H.hyperspaceGraph.AdjOrEq (A.image f) (A.image g) := by
  have hpt := phiGraph_adjOrEq_iff.mp hfg
  rw [hyperspaceGraph_adjOrEq_iff]
  refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := NonemptyFinset.mem_image.mp hy
    exact ⟨g x, NonemptyFinset.mem_image.mpr ⟨x, hx, rfl⟩, hpt x⟩
  · obtain ⟨x, hx, rfl⟩ := NonemptyFinset.mem_image.mp hz
    exact ⟨f x, NonemptyFinset.mem_image.mpr ⟨x, hx, rfl⟩, adjOrEq_symm (hpt x)⟩

end HomotopyAndSubgraphs

/-! ### 3. Postcomposition, Precomposition, Retractions, and Homotopy Preservation -/

section CompositionMaps

variable {U V W Z : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}
  {L : SimpleGraph Z}

namespace DigitalMap

/-- Postcomposition map `F ↦ f.comp F` on $\Phi$-function graphs induced by `f : DigitalMap H K`. -/
def postcompPhi (G : SimpleGraph U) (f : DigitalMap H K) :
    DigitalMap (phiGraph G H) (phiGraph G K) where
  toFun F := f.comp F
  map_adjOrEq' hadj :=
    phiGraph_adjOrEq_iff.mpr fun x ↦ f.map_adjOrEq_of_adjOrEq ((phiGraph_adj.mp hadj).2 x)

@[simp] theorem postcompPhi_apply (G : SimpleGraph U) (f : DigitalMap H K) (F : DigitalMap G H) :
    f.postcompPhi G F = f.comp F := rfl

@[simp] theorem postcompPhi_id (G : SimpleGraph U) (H : SimpleGraph V) :
    (DigitalMap.id H).postcompPhi G = DigitalMap.id (phiGraph G H) := by ext F x; rfl

@[simp] theorem postcompPhi_comp (G : SimpleGraph U) (g : DigitalMap K L) (f : DigitalMap H K) :
    (g.comp f).postcompPhi G = (g.postcompPhi G).comp (f.postcompPhi G) := by ext F x; rfl

@[simp] theorem postcompPhi_const (G : SimpleGraph U) (H : SimpleGraph V) (K : SimpleGraph W)
    (w : W) : (DigitalMap.const H K w).postcompPhi G =
      DigitalMap.const (phiGraph G H) (phiGraph G K) (DigitalMap.const G K w) := by ext F x; rfl

/-- Precomposition map `F ↦ F.comp f` on $\Phi$-function graphs induced by `f : DigitalMap G H`. -/
def precompPhi (K : SimpleGraph W) (f : DigitalMap G H) :
    DigitalMap (phiGraph H K) (phiGraph G K) where
  toFun F := F.comp f
  map_adjOrEq' hadj := phiGraph_adjOrEq_iff.mpr fun u ↦ (phiGraph_adj.mp hadj).2 (f u)

@[simp] theorem precompPhi_apply (K : SimpleGraph W) (f : DigitalMap G H) (F : DigitalMap H K) :
    f.precompPhi K F = F.comp f := rfl

@[simp] theorem precompPhi_id (G : SimpleGraph U) (K : SimpleGraph W) :
    (DigitalMap.id G).precompPhi K = DigitalMap.id (phiGraph G K) := by ext F x; rfl

@[simp] theorem precompPhi_comp (L : SimpleGraph Z) (g : DigitalMap H K) (f : DigitalMap G H) :
    (g.comp f).precompPhi L = (f.precompPhi L).comp (g.precompPhi L) := by ext F x; rfl

@[simp] theorem const_comp (K : SimpleGraph W) (f : DigitalMap G H) (w : W) :
    (DigitalMap.const H K w).comp f = DigitalMap.const G K w := by ext x; rfl

/-- Evaluating `precompPhi` on a constant digital map yields a constant digital map. -/
theorem precompPhi_const (K : SimpleGraph W) (f : DigitalMap G H) (w : W) :
    f.precompPhi K (DigitalMap.const H K w) = DigitalMap.const G K w := const_comp K f w

/-- Induced `DigitalMap` from `phiGraph G H` onto its induced subgraph on maps with range contained
in `Y`, obtained from `r : DigitalMap H (H.induce Y)`. -/
def phiGraphRetraction (G : SimpleGraph U) {Y : Set V} (r : DigitalMap H (H.induce Y)) :
    DigitalMap (phiGraph G H)
      ((phiGraph G H).induce { f : DigitalMap G H | Set.range f ⊆ Y }) :=
  (phiGraphInduceIso G H Y).toDigitalMap.comp (r.postcompPhi G)

@[simp] theorem phiGraphRetraction_apply (G : SimpleGraph U) {Y : Set V}
    (r : DigitalMap H (H.induce Y)) (f : DigitalMap G H) :
    (r.phiGraphRetraction G f).val = ((DigitalMap.subtypeVal H Y).comp r).comp f := rfl

end DigitalMap

/-- For a digital retraction `r : DigitalMap H (H.induce Y)`, the direct postcomposition map
`r.postcompPhi G : DigitalMap (phiGraph G H) (phiGraph G (H.induce Y))` fixes every map embedded
from `H.induce Y`. -/
theorem IsDigitalRetraction.postcompPhi_fix (G : SimpleGraph U) {Y : Set V}
    {r : DigitalMap H (H.induce Y)} (hr : H.IsDigitalRetraction Y r)
    (f : DigitalMap G (H.induce Y)) :
    r.postcompPhi G ((DigitalMap.subtypeVal H Y).comp f) = f :=
  DigitalMap.ext fun x ↦ hr (f x)

/-- A digital retraction `r : DigitalMap H (H.induce Y)` induces a digital retraction
`r.phiGraphRetraction G` of `phiGraph G H` onto `{ f : DigitalMap G H | Set.range f ⊆ Y }`. -/
theorem IsDigitalRetraction.phiGraph (G : SimpleGraph U) {Y : Set V}
    {r : DigitalMap H (H.induce Y)} (hr : H.IsDigitalRetraction Y r) :
    (phiGraph G H).IsDigitalRetraction { f : DigitalMap G H | Set.range f ⊆ Y }
      (r.phiGraphRetraction G) :=
  isDigitalRetraction_iff.mpr fun f ↦ Subtype.ext (DigitalMap.ext fun x ↦
    congrArg Subtype.val (hr ⟨f.val x, f.property ⟨x, rfl⟩⟩))

/-- If `Y` is a digital retract of `H`, then `{ f : DigitalMap G H | Set.range f ⊆ Y }` is a
digital retract of `phiGraph G H`. -/
theorem IsDigitalRetract.phiGraph (G : SimpleGraph U) {Y : Set V} (hY : H.IsDigitalRetract Y) :
    (phiGraph G H).IsDigitalRetract { f : DigitalMap G H | Set.range f ⊆ Y } :=
  let ⟨_, hr⟩ := isDigitalRetract_iff.mp hY; (hr.phiGraph G).isDigitalRetract

end CompositionMaps

section HomotopyPushforwards

variable {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph W}

namespace DigitalHomotopy
section
variable {f g : DigitalMap H K} {m : ℕ} {x₀ : V} {y₀ : W}

/-- Push a `DigitalHomotopy H K f g m` forward by postcomposition onto
`phiGraph G H → phiGraph G K`. -/
def postcompPhi (G : SimpleGraph U) (F : DigitalHomotopy H K f g m) :
    DigitalHomotopy (phiGraph G H) (phiGraph G K) (f.postcompPhi G) (g.postcompPhi G) m where
  pos := F.pos; toFun α t := (F.atTime t).comp α
  map_zero' α := DigitalMap.ext fun u ↦ F.apply_zero (α u)
  map_last' α := DigitalMap.ext fun u ↦ F.apply_last (α u)
  adj_time' := fun α {_ _} ht ↦ phiGraph_adjOrEq_iff.mpr fun u ↦ F.adj_time (α u) ht
  adj_space' := fun t {_ _} hα ↦
    phiGraph_adjOrEq_iff.mpr fun u ↦ F.adj_space_of_adjOrEq t ((phiGraph_adj.mp hα).2 u)

@[simp] theorem postcompPhi_apply (G : SimpleGraph U) (F : DigitalHomotopy H K f g m)
    (α : DigitalMap G H) (t : Fin (m + 1)) : F.postcompPhi G α t = (F.atTime t).comp α := rfl

/-- If `F` holds `x₀` fixed at `y₀`, then `F.postcompPhi G` holds `DigitalMap.const G H x₀` fixed
at `DigitalMap.const G K y₀`. -/
theorem IsPointed.postcompPhi (G : SimpleGraph U) {F : DigitalHomotopy H K f g m}
    (hp : F.IsPointed x₀ y₀) :
    (F.postcompPhi G).IsPointed (DigitalMap.const G H x₀) (DigitalMap.const G K y₀) :=
  fun t ↦ DigitalMap.ext fun _ ↦ hp t

/-- Pull a `DigitalHomotopy G H f' g' m` back by precomposition onto
`phiGraph H K → phiGraph G K`. -/
def precompPhi (K : SimpleGraph W) {f' g' : DigitalMap G H} (F : DigitalHomotopy G H f' g' m) :
    DigitalHomotopy (phiGraph H K) (phiGraph G K) (f'.precompPhi K) (g'.precompPhi K) m where
  pos := F.pos; toFun α t := α.comp (F.atTime t)
  map_zero' α := DigitalMap.ext fun u ↦ congrArg α (F.apply_zero u)
  map_last' α := DigitalMap.ext fun u ↦ congrArg α (F.apply_last u)
  adj_time' := fun α {_ _} ht ↦
    phiGraph_adjOrEq_iff.mpr fun u ↦ α.map_adjOrEq_of_adjOrEq (F.adj_time u ht)
  adj_space' := fun t {_ _} hα ↦ phiGraph_adjOrEq_iff.mpr fun u ↦ (phiGraph_adj.mp hα).2 (F u t)

@[simp] theorem precompPhi_apply (K : SimpleGraph W) {f' g' : DigitalMap G H}
    (F : DigitalHomotopy G H f' g' m) (α : DigitalMap H K) (t : Fin (m + 1)) :
    F.precompPhi K α t = α.comp (F.atTime t) := rfl

/-- `F.precompPhi K` holds every constant map `DigitalMap.const H K y₀` fixed at
`DigitalMap.const G K y₀`. -/
theorem precompPhi_isPointed_const (K : SimpleGraph W) {f' g' : DigitalMap G H}
    (F : DigitalHomotopy G H f' g' m) (y₀ : W) :
    (F.precompPhi K).IsPointed (DigitalMap.const H K y₀) (DigitalMap.const G K y₀) :=
  fun _ ↦ DigitalMap.ext fun _ ↦ rfl

end
end DigitalHomotopy

namespace StrongDigitalHomotopy
section
variable {f g : DigitalMap H K} {m : ℕ} {x₀ : V} {y₀ : W}

/-- Push a `StrongDigitalHomotopy H K f g m` forward by postcomposition onto
`phiGraph G H → phiGraph G K`. -/
def postcompPhi (G : SimpleGraph U) (F : StrongDigitalHomotopy H K f g m) :
    StrongDigitalHomotopy (phiGraph G H) (phiGraph G K)
      (f.postcompPhi G) (g.postcompPhi G) m where
  pos := F.pos; toFun α t := (F.atTime t).comp α
  map_zero' α := DigitalMap.ext fun u ↦ F.apply_zero (α u)
  map_last' α := DigitalMap.ext fun u ↦ F.apply_last (α u)
  adj_strong' hα ht :=
    phiGraph_adjOrEq_iff.mpr fun u ↦ F.adj_strong (phiGraph_adjOrEq_iff.mp hα u) ht

@[simp] theorem postcompPhi_apply (G : SimpleGraph U) (F : StrongDigitalHomotopy H K f g m)
    (α : DigitalMap G H) (t : Fin (m + 1)) : F.postcompPhi G α t = (F.atTime t).comp α := rfl

/-- If `F` holds `x₀` fixed at `y₀`, then `F.postcompPhi G` holds `DigitalMap.const G H x₀` fixed
at `DigitalMap.const G K y₀`. -/
theorem IsPointed.postcompPhi (G : SimpleGraph U) {F : StrongDigitalHomotopy H K f g m}
    (hp : F.IsPointed x₀ y₀) :
    (F.postcompPhi G).IsPointed (DigitalMap.const G H x₀) (DigitalMap.const G K y₀) :=
  fun t ↦ DigitalMap.ext fun _ ↦ hp t

end
end StrongDigitalHomotopy

/-- Postcomposition preserves `DigitalHomotopic` on $\Phi$-function graphs. -/
theorem DigitalHomotopic.postcompPhi (G : SimpleGraph U) {f g : DigitalMap H K}
    (hp : DigitalHomotopic f g) : DigitalHomotopic (f.postcompPhi G) (g.postcompPhi G) :=
  let ⟨m, ⟨F⟩⟩ := digitalHomotopic_iff.mp hp; digitalHomotopic_iff.mpr ⟨m, ⟨F.postcompPhi G⟩⟩

/-- Postcomposition preserves `StrongDigitalHomotopic` on $\Phi$-function graphs. -/
theorem StrongDigitalHomotopic.postcompPhi (G : SimpleGraph U) {f g : DigitalMap H K}
    (hp : StrongDigitalHomotopic f g) :
    StrongDigitalHomotopic (f.postcompPhi G) (g.postcompPhi G) :=
  let ⟨m, ⟨F⟩⟩ := strongDigitalHomotopic_iff.mp hp
  strongDigitalHomotopic_iff.mpr ⟨m, ⟨F.postcompPhi G⟩⟩

/-- Postcomposition preserves `PointedDigitalHomotopic` on $\Phi$-function graphs with constant
basepoints. -/
theorem PointedDigitalHomotopic.postcompPhi (G : SimpleGraph U) {x₀ : V} {y₀ : W}
    {f g : DigitalMap H K} (hp : PointedDigitalHomotopic x₀ y₀ f g) :
    PointedDigitalHomotopic (DigitalMap.const G H x₀) (DigitalMap.const G K y₀)
      (f.postcompPhi G) (g.postcompPhi G) :=
  let ⟨m, F, hF⟩ := pointedDigitalHomotopic_iff.mp hp
  pointedDigitalHomotopic_iff.mpr ⟨m, F.postcompPhi G, hF.postcompPhi G⟩

/-- Postcomposition preserves `PointedStrongDigitalHomotopic` on $\Phi$-function graphs with
constant basepoints. -/
theorem PointedStrongDigitalHomotopic.postcompPhi (G : SimpleGraph U) {x₀ : V} {y₀ : W}
    {f g : DigitalMap H K} (hp : PointedStrongDigitalHomotopic x₀ y₀ f g) :
    PointedStrongDigitalHomotopic (DigitalMap.const G H x₀) (DigitalMap.const G K y₀)
      (f.postcompPhi G) (g.postcompPhi G) :=
  let ⟨m, F, hF⟩ := pointedStrongDigitalHomotopic_iff.mp hp
  pointedStrongDigitalHomotopic_iff.mpr ⟨m, F.postcompPhi G, hF.postcompPhi G⟩

/-- Precomposition preserves `DigitalHomotopic` on $\Phi$-function graphs. -/
theorem DigitalHomotopic.precompPhi (K : SimpleGraph W) {f g : DigitalMap G H}
    (hp : DigitalHomotopic f g) : DigitalHomotopic (f.precompPhi K) (g.precompPhi K) :=
  let ⟨m, ⟨F⟩⟩ := digitalHomotopic_iff.mp hp; digitalHomotopic_iff.mpr ⟨m, ⟨F.precompPhi K⟩⟩

/-- Precomposition along any `DigitalHomotopic` pair yields a pointed homotopy fixing constant
maps on $\Phi$-function graphs. -/
theorem DigitalHomotopic.precompPhi_pointed_const (K : SimpleGraph W) {f g : DigitalMap G H}
    (hp : DigitalHomotopic f g) (y₀ : W) :
    PointedDigitalHomotopic (DigitalMap.const H K y₀) (DigitalMap.const G K y₀)
      (f.precompPhi K) (g.precompPhi K) :=
  let ⟨m, ⟨F⟩⟩ := digitalHomotopic_iff.mp hp
  pointedDigitalHomotopic_iff.mpr ⟨m, F.precompPhi K, F.precompPhi_isPointed_const K y₀⟩

end HomotopyPushforwards

section HomotopyEquivAndContractibility

variable {U V W : Type*} {K : SimpleGraph U} {G : SimpleGraph V} {H : SimpleGraph W}
  {x₀ : V} {y₀ : W}

/-- Digital homotopy equivalence in the codomain induces digital homotopy equivalence of
$\Phi$-function graphs with fixed domain `K`. -/
theorem IsDigitalHomotopyEquiv.postcompPhi (K : SimpleGraph U) (h : G.IsDigitalHomotopyEquiv H) :
    (phiGraph K G).IsDigitalHomotopyEquiv (phiGraph K H) := by
  obtain ⟨f, g, hL, hR⟩ := isDigitalHomotopyEquiv_iff.mp h
  refine isDigitalHomotopyEquiv_iff.mpr ⟨f.postcompPhi K, g.postcompPhi K, ?_, ?_⟩
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hL.postcompPhi K
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hR.postcompPhi K

/-- Strong digital homotopy equivalence in the codomain induces strong digital homotopy equivalence
of $\Phi$-function graphs with fixed domain `K`. -/
theorem IsStrongDigitalHomotopyEquiv.postcompPhi (K : SimpleGraph U)
    (h : G.IsStrongDigitalHomotopyEquiv H) :
    (phiGraph K G).IsStrongDigitalHomotopyEquiv (phiGraph K H) := by
  obtain ⟨f, g, hL, hR⟩ := isStrongDigitalHomotopyEquiv_iff.mp h
  refine isStrongDigitalHomotopyEquiv_iff.mpr ⟨f.postcompPhi K, g.postcompPhi K, ?_, ?_⟩
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hL.postcompPhi K
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hR.postcompPhi K

/-- Pointed digital homotopy equivalence in the codomain induces pointed digital homotopy
equivalence of $\Phi$-function graphs with fixed domain `K` at constant basepoints. -/
theorem IsPointedDigitalHomotopyEquiv.postcompPhi (K : SimpleGraph U)
    (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    (phiGraph K G).IsPointedDigitalHomotopyEquiv (phiGraph K H)
      (DigitalMap.const K G x₀) (DigitalMap.const K H y₀) := by
  obtain ⟨f, g, hf, hg, hL, hR⟩ := isPointedDigitalHomotopyEquiv_iff.mp h
  refine isPointedDigitalHomotopyEquiv_iff.mpr
    ⟨f.postcompPhi K, g.postcompPhi K, DigitalMap.ext fun _ ↦ hf, DigitalMap.ext fun _ ↦ hg,
      ?_, ?_⟩
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hL.postcompPhi K
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hR.postcompPhi K

/-- Pointed strong digital homotopy equivalence in the codomain induces pointed strong digital
homotopy equivalence of $\Phi$-function graphs with fixed domain `K` at constant basepoints. -/
theorem IsPointedStrongDigitalHomotopyEquiv.postcompPhi (K : SimpleGraph U)
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    (phiGraph K G).IsPointedStrongDigitalHomotopyEquiv (phiGraph K H)
      (DigitalMap.const K G x₀) (DigitalMap.const K H y₀) := by
  obtain ⟨f, g, hf, hg, hL, hR⟩ := isPointedStrongDigitalHomotopyEquiv_iff.mp h
  refine isPointedStrongDigitalHomotopyEquiv_iff.mpr
    ⟨f.postcompPhi K, g.postcompPhi K, DigitalMap.ext fun _ ↦ hf, DigitalMap.ext fun _ ↦ hg,
      ?_, ?_⟩
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hL.postcompPhi K
  · simpa only [DigitalMap.postcompPhi_comp, DigitalMap.postcompPhi_id] using hR.postcompPhi K

private lemma endoPhi_conj_homotopic {f : DigitalMap G H} {g : DigitalMap H G}
    (hL : DigitalHomotopic (g.comp f) (DigitalMap.id G)) :
    DigitalHomotopic (((g.postcompPhi G).comp (f.precompPhi H)).comp
      ((f.postcompPhi H).comp (g.precompPhi G))) (DigitalMap.id (phiGraph G G)) := by
  have hcomp : ((g.postcompPhi G).comp (f.precompPhi H)).comp
      ((f.postcompPhi H).comp (g.precompPhi G)) =
      ((g.comp f).postcompPhi G).comp ((g.comp f).precompPhi G) := by ext α x; rfl
  have h1 : DigitalHomotopic (((g.comp f).postcompPhi G).comp ((g.comp f).precompPhi G))
      ((DigitalMap.id (phiGraph G G)).comp ((g.comp f).precompPhi G)) := by
    rw [← DigitalMap.postcompPhi_id G G]
    exact (hL.postcompPhi G).compRight ((g.comp f).precompPhi G)
  have h2 : DigitalHomotopic ((g.comp f).precompPhi G) (DigitalMap.id (phiGraph G G)) := by
    simpa only [DigitalMap.precompPhi_id] using hL.precompPhi G
  rw [hcomp]; exact h1.trans (by simpa only [DigitalMap.id_comp] using h2)

/-- If `G` and `H` are digitally homotopy equivalent, then their endomorphism $\Phi$-function
graphs `phiGraph G G` and `phiGraph H H` are digitally homotopy equivalent. -/
theorem IsDigitalHomotopyEquiv.endoPhi (h : G.IsDigitalHomotopyEquiv H) :
    (phiGraph G G).IsDigitalHomotopyEquiv (phiGraph H H) :=
  let ⟨f, g, hL, hR⟩ := isDigitalHomotopyEquiv_iff.mp h
  isDigitalHomotopyEquiv_iff.mpr ⟨(f.postcompPhi H).comp (g.precompPhi G),
    (g.postcompPhi G).comp (f.precompPhi H), endoPhi_conj_homotopic hL, endoPhi_conj_homotopic hR⟩

private lemma endoPhi_conj_pointedHomotopic {f : DigitalMap G H} {g : DigitalMap H G}
    (hL : PointedDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G)) :
    PointedDigitalHomotopic (DigitalMap.const G G x₀) (DigitalMap.const G G x₀)
      (((g.postcompPhi G).comp (f.precompPhi H)).comp ((f.postcompPhi H).comp (g.precompPhi G)))
      (DigitalMap.id (phiGraph G G)) := by
  have hcomp : ((g.postcompPhi G).comp (f.precompPhi H)).comp
      ((f.postcompPhi H).comp (g.precompPhi G)) =
      ((g.comp f).postcompPhi G).comp ((g.comp f).precompPhi G) := by ext α x; rfl
  have hbase : (g.comp f).precompPhi G (DigitalMap.const G G x₀) = DigitalMap.const G G x₀ :=
    DigitalMap.ext fun _ ↦ rfl
  have h1 : PointedDigitalHomotopic (DigitalMap.const G G x₀) (DigitalMap.const G G x₀)
      (((g.comp f).postcompPhi G).comp ((g.comp f).precompPhi G))
      ((DigitalMap.id (phiGraph G G)).comp ((g.comp f).precompPhi G)) := by
    rw [← DigitalMap.postcompPhi_id G G]; exact (hL.postcompPhi G).compRight hbase
  have h2 : PointedDigitalHomotopic (DigitalMap.const G G x₀) (DigitalMap.const G G x₀)
      ((g.comp f).precompPhi G) (DigitalMap.id (phiGraph G G)) := by
    simpa only [DigitalMap.precompPhi_id] using hL.digitalHomotopic.precompPhi_pointed_const G x₀
  rw [hcomp]; exact h1.trans (by simpa only [DigitalMap.id_comp] using h2)

/-- If `(G, x₀)` and `(H, y₀)` are pointed digitally homotopy equivalent, then `(phiGraph G G,
DigitalMap.const G G x₀)` and `(phiGraph H H, DigitalMap.const H H y₀)` are pointed digitally
homotopy equivalent. -/
theorem IsPointedDigitalHomotopyEquiv.endoPhi (h : G.IsPointedDigitalHomotopyEquiv H x₀ y₀) :
    (phiGraph G G).IsPointedDigitalHomotopyEquiv (phiGraph H H)
      (DigitalMap.const G G x₀) (DigitalMap.const H H y₀) :=
  let ⟨f, g, hf, hg, hL, hR⟩ := isPointedDigitalHomotopyEquiv_iff.mp h
  isPointedDigitalHomotopyEquiv_iff.mpr ⟨(f.postcompPhi H).comp (g.precompPhi G),
    (g.postcompPhi G).comp (f.precompPhi H), DigitalMap.ext fun _ ↦ hf, DigitalMap.ext fun _ ↦ hg,
    endoPhi_conj_pointedHomotopic hL, endoPhi_conj_pointedHomotopic hR⟩

private def conjPsi (f : DigitalMap G H) (g : DigitalMap H G) :
    DigitalMap (psiGraph G G) (psiGraph H H) where
  toFun α := f.comp (α.comp g)
  map_adjOrEq' hadj := psiGraph_adjOrEq_iff.mpr fun _ _ hw ↦
    f.map_adjOrEq_of_adjOrEq ((psiGraph_adj.mp hadj).2 _ _ (g.map_adjOrEq_of_adjOrEq hw))

private def conjPsiMid (f : DigitalMap G H) (g : DigitalMap H G) :
    DigitalMap (psiGraph G G) (psiGraph G G) where
  toFun α := α.comp (g.comp f)
  map_adjOrEq' hadj := psiGraph_adjOrEq_iff.mpr fun _ _ hv ↦
    (psiGraph_adj.mp hadj).2 _ _ ((g.comp f).map_adjOrEq_of_adjOrEq hv)

private def conjPsiHomotopyL {f : DigitalMap G H} {g : DigitalMap H G} {m : ℕ}
    (F : StrongDigitalHomotopy G G (g.comp f) (DigitalMap.id G) m) :
    StrongDigitalHomotopy (psiGraph G G) (psiGraph G G)
      ((conjPsi g f).comp (conjPsi f g)) (conjPsiMid f g) m where
  pos := F.pos; toFun α t := (F.atTime t).comp (α.comp (g.comp f))
  map_zero' α := DigitalMap.ext fun u ↦ F.apply_zero (α ((g.comp f) u))
  map_last' α := DigitalMap.ext fun u ↦ F.apply_last (α ((g.comp f) u))
  adj_strong' hα ht := psiGraph_adjOrEq_iff.mpr fun _ _ hv ↦
    F.adj_strong (psiGraph_adjOrEq_iff.mp hα _ _ ((g.comp f).map_adjOrEq_of_adjOrEq hv)) ht

private def conjPsiHomotopyR {f : DigitalMap G H} {g : DigitalMap H G} {m : ℕ}
    (F : StrongDigitalHomotopy G G (g.comp f) (DigitalMap.id G) m) :
    StrongDigitalHomotopy (psiGraph G G) (psiGraph G G)
      (conjPsiMid f g) (DigitalMap.id (psiGraph G G)) m where
  pos := F.pos; toFun α t := α.comp (F.atTime t)
  map_zero' α := DigitalMap.ext fun u ↦ congrArg α (F.apply_zero u)
  map_last' α := DigitalMap.ext fun u ↦ congrArg α (F.apply_last u)
  adj_strong' hα ht := psiGraph_adjOrEq_iff.mpr fun _ _ hv ↦
    psiGraph_adjOrEq_iff.mp hα _ _ (F.adj_strong hv ht)

private lemma conjPsi_strongHomotopic {f : DigitalMap G H} {g : DigitalMap H G}
    (hL : StrongDigitalHomotopic (g.comp f) (DigitalMap.id G)) :
    StrongDigitalHomotopic ((conjPsi g f).comp (conjPsi f g)) (DigitalMap.id (psiGraph G G)) := by
  obtain ⟨m, ⟨F⟩⟩ := strongDigitalHomotopic_iff.mp hL
  exact strongDigitalHomotopic_iff.mpr ⟨m + m, ⟨(conjPsiHomotopyL F).trans (conjPsiHomotopyR F)⟩⟩

private lemma conjPsi_pointedStrongHomotopic {f : DigitalMap G H} {g : DigitalMap H G}
    (hL : PointedStrongDigitalHomotopic x₀ x₀ (g.comp f) (DigitalMap.id G)) :
    PointedStrongDigitalHomotopic (DigitalMap.const G G x₀) (DigitalMap.const G G x₀)
      ((conjPsi g f).comp (conjPsi f g)) (DigitalMap.id (psiGraph G G)) := by
  obtain ⟨m, F, hp⟩ := pointedStrongDigitalHomotopic_iff.mp hL
  have hp₁ : (conjPsiHomotopyL F).IsPointed (DigitalMap.const G G x₀) (DigitalMap.const G G x₀) :=
    fun t ↦ DigitalMap.ext fun _ ↦ hp t
  have hp₂ : (conjPsiHomotopyR F).IsPointed (DigitalMap.const G G x₀) (DigitalMap.const G G x₀) :=
    fun _ ↦ DigitalMap.ext fun _ ↦ rfl
  exact pointedStrongDigitalHomotopic_iff.mpr
    ⟨m + m, (conjPsiHomotopyL F).trans (conjPsiHomotopyR F), hp₁.trans hp₂⟩

/-- If `G` and `H` are strongly digitally homotopy equivalent, then their endomorphism
$\Psi$-function graphs `psiGraph G G` and `psiGraph H H` are strongly digitally homotopy
equivalent. -/
theorem IsStrongDigitalHomotopyEquiv.endoPsi (h : G.IsStrongDigitalHomotopyEquiv H) :
    (psiGraph G G).IsStrongDigitalHomotopyEquiv (psiGraph H H) :=
  let ⟨f, g, hL, hR⟩ := isStrongDigitalHomotopyEquiv_iff.mp h
  isStrongDigitalHomotopyEquiv_iff.mpr ⟨conjPsi f g, conjPsi g f,
    conjPsi_strongHomotopic hL, conjPsi_strongHomotopic hR⟩

/-- If `(G, x₀)` and `(H, y₀)` are pointed strongly digitally homotopy equivalent, then
`(psiGraph G G, DigitalMap.const G G x₀)` and `(psiGraph H H, DigitalMap.const H H y₀)` are
pointed strongly digitally homotopy equivalent. -/
theorem IsPointedStrongDigitalHomotopyEquiv.endoPsi
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀) :
    (psiGraph G G).IsPointedStrongDigitalHomotopyEquiv (psiGraph H H)
      (DigitalMap.const G G x₀) (DigitalMap.const H H y₀) :=
  let ⟨f, g, hf, hg, hL, hR⟩ := isPointedStrongDigitalHomotopyEquiv_iff.mp h
  isPointedStrongDigitalHomotopyEquiv_iff.mpr ⟨conjPsi f g, conjPsi g f,
    DigitalMap.ext fun _ ↦ hf, DigitalMap.ext fun _ ↦ hg,
    conjPsi_pointedStrongHomotopic hL, conjPsi_pointedStrongHomotopic hR⟩

/-- If `G` is digitally contractible, then `phiGraph G G` is digitally contractible. -/
theorem IsDigitalContractible.endoPhi (h : G.IsDigitalContractible) :
    (phiGraph G G).IsDigitalContractible := by
  obtain ⟨c, hc⟩ := isDigitalContractible_iff.mp h
  refine isDigitalContractible_iff.mpr ⟨DigitalMap.const G G c, ?_⟩
  simpa only [DigitalMap.postcompPhi_id, DigitalMap.postcompPhi_const] using hc.postcompPhi G

/-- If `G` is strongly digitally contractible, then `phiGraph G G` is strongly digitally
contractible. -/
theorem IsStrongDigitalContractible.endoPhi (h : G.IsStrongDigitalContractible) :
    (phiGraph G G).IsStrongDigitalContractible := by
  obtain ⟨c, hc⟩ := isStrongDigitalContractible_iff.mp h
  refine isStrongDigitalContractible_iff.mpr ⟨DigitalMap.const G G c, ?_⟩
  simpa only [DigitalMap.postcompPhi_id, DigitalMap.postcompPhi_const] using hc.postcompPhi G

/-- If `G` is pointed digitally contractible at `x₀`, then `phiGraph G G` is pointed digitally
contractible at `DigitalMap.const G G x₀`. -/
theorem IsPointedDigitalContractible.endoPhi (h : G.IsPointedDigitalContractible x₀) :
    (phiGraph G G).IsPointedDigitalContractible (DigitalMap.const G G x₀) := by
  rw [isPointedDigitalContractible_iff] at h ⊢
  simpa only [DigitalMap.postcompPhi_id, DigitalMap.postcompPhi_const] using h.postcompPhi G

/-- If `G` is pointed strongly digitally contractible at `x₀`, then `phiGraph G G` is pointed
strongly digitally contractible at `DigitalMap.const G G x₀`. -/
theorem IsPointedStrongDigitalContractible.endoPhi
    (h : G.IsPointedStrongDigitalContractible x₀) :
    (phiGraph G G).IsPointedStrongDigitalContractible (DigitalMap.const G G x₀) := by
  rw [isPointedStrongDigitalContractible_iff] at h ⊢
  simpa only [DigitalMap.postcompPhi_id, DigitalMap.postcompPhi_const] using h.postcompPhi G

/-- If `G` and `H` are strongly digitally homotopy equivalent and `G` is strongly digitally
contractible, then `phiGraph G G` and `phiGraph H H` are strongly digitally homotopy equivalent. -/
theorem IsStrongDigitalHomotopyEquiv.endoPhi_of_contractible
    (h : G.IsStrongDigitalHomotopyEquiv H) (hG : G.IsStrongDigitalContractible) :
    (phiGraph G G).IsStrongDigitalHomotopyEquiv (phiGraph H H) :=
  let hH := h.isStrongDigitalContractible_iff.mp hG
  (isStrongDigitalContractible_iff_strongHomotopyEquiv_unit.mp hG.endoPhi).trans
    (isStrongDigitalContractible_iff_strongHomotopyEquiv_unit.mp hH.endoPhi).symm

/-- If `(G, x₀)` and `(H, y₀)` are pointed strongly digitally homotopy equivalent and `(G, x₀)` is
pointed strongly digitally contractible, then `(phiGraph G G, DigitalMap.const G G x₀)` and
`(phiGraph H H, DigitalMap.const H H y₀)` are pointed strongly digitally homotopy equivalent. -/
theorem IsPointedStrongDigitalHomotopyEquiv.endoPhi_of_contractible
    (h : G.IsPointedStrongDigitalHomotopyEquiv H x₀ y₀)
    (hG : G.IsPointedStrongDigitalContractible x₀) :
    (phiGraph G G).IsPointedStrongDigitalHomotopyEquiv (phiGraph H H)
      (DigitalMap.const G G x₀) (DigitalMap.const H H y₀) :=
  let hH := h.isPointedStrongDigitalContractible_iff.mp hG
  (isPointedStrongDigitalContractible_iff_pointedStrongHomotopyEquiv_unit.mp hG.endoPhi).trans
    (isPointedStrongDigitalContractible_iff_pointedStrongHomotopyEquiv_unit.mp hH.endoPhi).symm

end HomotopyEquivAndContractibility

/-! ### 4. Concrete Separation and Counterexample Witnesses -/

section Witnesses

/-- Digitally continuous clamped right-shift `x ↦ min 2 (x + 1)` on `pathGraph 3`. -/
def pathGraphThreeClampSucc : DigitalMap (pathGraph 3) (pathGraph 3) where
  toFun x := ⟨min 2 (x.val + 1), by omega⟩
  map_adjOrEq' {a b} hab := by
    rw [adjOrEq_iff]; fin_cases a <;> fin_cases b <;> revert hab <;> decide

@[simp] theorem pathGraphThreeClampSucc_apply (x : Fin 3) :
    pathGraphThreeClampSucc x = ⟨min 2 (x.val + 1), by omega⟩ := rfl

/-- Concrete separation witness on `pathGraph 3`: `f(x) = x` (`DigitalMap.id (pathGraph 3)`) and
`g(x) = min 2 (x + 1)` (`pathGraphThreeClampSucc`) are adjacent in
`phiGraph (pathGraph 3) (pathGraph 3)` but not adjacent in
`psiGraph (pathGraph 3) (pathGraph 3)`, so `psiGraph < phiGraph` on `pathGraph 3`. -/
theorem phiGraph_vs_psiGraph_pathGraph_three_witness :
    (phiGraph (pathGraph 3) (pathGraph 3)).Adj
        (DigitalMap.id (pathGraph 3)) pathGraphThreeClampSucc ∧
      ¬ (psiGraph (pathGraph 3) (pathGraph 3)).Adj
        (DigitalMap.id (pathGraph 3)) pathGraphThreeClampSucc ∧
      psiGraph (pathGraph 3) (pathGraph 3) < phiGraph (pathGraph 3) (pathGraph 3) := by
  have hphi : (phiGraph (pathGraph 3) (pathGraph 3)).Adj
      (DigitalMap.id (pathGraph 3)) pathGraphThreeClampSucc := by
    rw [phiGraph_adj, phiAdj_iff]
    refine ⟨fun h ↦ absurd (congrArg Fin.val (DFunLike.congr_fun h 0)) (by decide), fun x ↦ ?_⟩
    rw [adjOrEq_iff]; fin_cases x <;> decide
  have hpsi : ¬ (psiGraph (pathGraph 3) (pathGraph 3)).Adj
      (DigitalMap.id (pathGraph 3)) pathGraphThreeClampSucc := by
    rw [psiGraph_adj, psiAdj_iff]; rintro ⟨_, h⟩
    have bad := h 0 1 (adjOrEq_iff.mpr (Or.inl (by decide)))
    rw [adjOrEq_iff] at bad; exact absurd bad (by decide)
  exact ⟨hphi, hpsi, lt_of_le_of_ne (psiGraph_le_phiGraph _ _) fun hEq ↦ hpsi (hEq ▸ hphi)⟩

private def c4Adj (i j : Fin 4) : Prop := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val

private instance : DecidableRel c4Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def c4Graph : SimpleGraph (Fin 4) where
  Adj := c4Adj; symm.symm _ _ h := h.symm
  loopless.irrefl i h := by fin_cases i <;> exact absurd h (by decide)

private instance : DecidableRel c4Graph.Adj := inferInstanceAs (DecidableRel c4Adj)

private def c4LeafAdj (i j : Fin 5) : Prop :=
  (i.val < 4 ∧ j.val < 4 ∧ ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val)) ∨
    (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0)

private instance : DecidableRel c4LeafAdj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def c4LeafGraph : SimpleGraph (Fin 5) where
  Adj := c4LeafAdj
  symm.symm _ _ h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  loopless.irrefl i h := by fin_cases i <;> exact absurd h (by decide)

private instance : DecidableRel c4LeafGraph.Adj := inferInstanceAs (DecidableRel c4LeafAdj)

private def c4Retract : DigitalMap c4LeafGraph c4Graph where
  toFun x := if hx : x.val < 4 then ⟨x.val, hx⟩ else 0
  map_adjOrEq' {a b} hab := by
    rw [adjOrEq_iff]; fin_cases a <;> fin_cases b <;> revert hab <;> decide

private def c4Incl : DigitalMap c4Graph c4LeafGraph where
  toFun y := ⟨y.val, by omega⟩
  map_adjOrEq' {a b} hab := by
    rw [adjOrEq_iff]; fin_cases a <;> fin_cases b <;> revert hab <;> decide

private lemma c4Incl_injective : Function.Injective c4Incl :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := 5)) h)

private def c4Rot1 : DigitalMap c4Graph c4Graph where
  toFun y := ⟨(y.val + 1) % 4, by omega⟩
  map_adjOrEq' {a b} hab := by
    rw [adjOrEq_iff]; fin_cases a <;> fin_cases b <;> revert hab <;> decide

private def c4Rot3 : DigitalMap c4Graph c4Graph where
  toFun y := ⟨(y.val + 3) % 4, by omega⟩
  map_adjOrEq' {a b} hab := by
    rw [adjOrEq_iff]; fin_cases a <;> fin_cases b <;> revert hab <;> decide

private lemma c4Leaf_adjOrEq_rot1 (y : Fin 4) :
    c4LeafGraph.AdjOrEq (c4Incl (c4Rot1 y)) (c4Incl y) := by
  rw [adjOrEq_iff]; fin_cases y <;> decide

private lemma c4Leaf_adjOrEq_rot3 (y : Fin 4) :
    c4LeafGraph.AdjOrEq (c4Incl (c4Rot3 y)) (c4Incl y) := by
  rw [adjOrEq_iff]; fin_cases y <;> decide

private lemma c4Leaf_unique_of_adjOrEq_rot (y : Fin 4) (z : Fin 5)
    (h0 : c4LeafGraph.AdjOrEq (c4Incl y) z) (h1 : c4LeafGraph.AdjOrEq (c4Incl (c4Rot1 y)) z)
    (h3 : c4LeafGraph.AdjOrEq (c4Incl (c4Rot3 y)) z) : z = c4Incl y := by
  rw [adjOrEq_iff] at h0 h1 h3; fin_cases y <;> fin_cases z <;> revert h0 h1 h3 <;> decide

private lemma c4Leaf_pointedStrongEquiv :
    c4LeafGraph.IsPointedStrongDigitalHomotopyEquiv c4Graph 0 0 := by
  let F : StrongDigitalHomotopy c4LeafGraph c4LeafGraph
      (c4Incl.comp c4Retract) (DigitalMap.id c4LeafGraph) 1 :=
    { pos := Nat.one_pos, toFun := fun x t ↦ if t = 0 then c4Incl (c4Retract x) else x,
      map_zero' := fun _ ↦ rfl, map_last' := fun _ ↦ rfl,
      adj_strong' := fun {x₀ x₁ t₀ t₁} hx _ ↦ by
        rw [adjOrEq_iff] at hx ⊢
        fin_cases x₀ <;> fin_cases x₁ <;> fin_cases t₀ <;> fin_cases t₁ <;> revert hx <;> decide }
  refine isPointedStrongDigitalHomotopyEquiv_iff.mpr ⟨c4Retract, c4Incl, rfl, rfl,
    pointedStrongDigitalHomotopic_iff.mpr ⟨1, F, fun t ↦ by fin_cases t <;> rfl⟩, ?_⟩
  rw [show c4Retract.comp c4Incl = DigitalMap.id c4Graph from
    DigitalMap.ext fun y ↦ by fin_cases y <;> rfl]
  exact PointedStrongDigitalHomotopic.refl rfl

private lemma c4Leaf_endo_strongHomotopy_fix {m : ℕ}
    {M : DigitalMap (phiGraph c4LeafGraph c4LeafGraph) (phiGraph c4LeafGraph c4LeafGraph)}
    (F : StrongDigitalHomotopy (phiGraph c4LeafGraph c4LeafGraph)
      (phiGraph c4LeafGraph c4LeafGraph) (DigitalMap.id (phiGraph c4LeafGraph c4LeafGraph)) M m) :
    ∀ β : DigitalMap c4LeafGraph c4Graph, M (c4Incl.comp β) = c4Incl.comp β := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ m) (β : DigitalMap c4LeafGraph c4Graph),
      F (c4Incl.comp β) ⟨k, Nat.lt_succ_of_le hk⟩ = c4Incl.comp β := by
    intro k; induction k with
    | zero => exact fun _ β ↦ F.apply_zero (c4Incl.comp β)
    | succ k ih =>
      intro hk β; have hk0 : k ≤ m := Nat.le_of_succ_le hk
      let t₀ : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk0⟩
      let t₁ : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have ht : (pathGraph (m + 1)).AdjOrEq t₀ t₁ :=
        adjOrEq_iff.mpr (Or.inl (pathGraph_adj.mpr (Or.inl rfl)))
      have hadj1 : (phiGraph c4LeafGraph c4LeafGraph).AdjOrEq
          (c4Incl.comp (c4Rot1.comp β)) (c4Incl.comp β) :=
        phiGraph_adjOrEq_iff.mpr fun x ↦ c4Leaf_adjOrEq_rot1 (β x)
      have hadj3 : (phiGraph c4LeafGraph c4LeafGraph).AdjOrEq
          (c4Incl.comp (c4Rot3.comp β)) (c4Incl.comp β) :=
        phiGraph_adjOrEq_iff.mpr fun x ↦ c4Leaf_adjOrEq_rot3 (β x)
      have hp0 := phiGraph_adjOrEq_iff.mp (F.adj_strong (adjOrEq_refl _ (c4Incl.comp β)) ht)
      have hp1 := phiGraph_adjOrEq_iff.mp (F.adj_strong hadj1 ht)
      have hp3 := phiGraph_adjOrEq_iff.mp (F.adj_strong hadj3 ht)
      rw [ih hk0 β] at hp0; rw [ih hk0 (c4Rot1.comp β)] at hp1; rw [ih hk0 (c4Rot3.comp β)] at hp3
      exact DigitalMap.ext fun x ↦
        c4Leaf_unique_of_adjOrEq_rot (β x) (F (c4Incl.comp β) t₁ x) (hp0 x) (hp1 x) (hp3 x)
  exact fun β ↦ (F.apply_last (c4Incl.comp β)).symm.trans (hstep m le_rfl β)

private lemma c4Graph_adjOrEq_rot1 (u : Fin 4) : c4Graph.AdjOrEq u (c4Rot1 u) := by
  rw [adjOrEq_iff]; fin_cases u <;> decide

private def c4ExtendRot1 (γ : DigitalMap c4Graph c4Graph) : DigitalMap c4LeafGraph c4Graph where
  toFun x := if hx : x.val < 4 then γ ⟨x.val, hx⟩ else c4Rot1 (γ 0)
  map_adjOrEq' {a b} hab := by
    rcases hab with ⟨ha, hb, hab'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ha, hb, ↓reduceDIte]; exact γ.map_adjOrEq hab'
    · have h0 : (0 : Fin 5).val < 4 := by decide
      have h4 : ¬ (4 : Fin 5).val < 4 := by decide
      simp only [h0, h4, ↓reduceDIte]; exact c4Graph_adjOrEq_rot1 (γ 0)
    · have h0 : (0 : Fin 5).val < 4 := by decide
      have h4 : ¬ (4 : Fin 5).val < 4 := by decide
      simp only [h0, h4, ↓reduceDIte]; exact adjOrEq_symm (c4Graph_adjOrEq_rot1 (γ 0))

private lemma not_c4Leaf_endoPhi_strongEquiv :
    ¬ (phiGraph c4LeafGraph c4LeafGraph).IsStrongDigitalHomotopyEquiv
      (phiGraph c4Graph c4Graph) := by
  intro heqv
  obtain ⟨Φ, Ψ, hL, _⟩ := isStrongDigitalHomotopyEquiv_iff.mp heqv
  obtain ⟨m, ⟨F⟩⟩ := strongDigitalHomotopic_iff.mp hL
  have hfix := c4Leaf_endo_strongHomotopy_fix F.symm
  let e₁ : DigitalMap c4LeafGraph c4Graph → DigitalMap c4Graph c4Graph := fun β ↦ Φ (c4Incl.comp β)
  have he₁ : Function.Injective e₁ := fun β₁ β₂ hEq ↦ DigitalMap.ext fun x ↦ c4Incl_injective
    (DFunLike.congr_fun ((hfix β₁).symm.trans ((congrArg Ψ hEq).trans (hfix β₂))) x)
  let e₂ : DigitalMap c4Graph c4Graph × Bool → DigitalMap c4LeafGraph c4Graph :=
    fun p ↦ if p.2 then c4ExtendRot1 p.1 else p.1.comp c4Retract
  have he₂ : Function.Injective e₂ := by
    rintro ⟨γ₁, b₁⟩ ⟨γ₂, b₂⟩ hEq
    have hγ : γ₁ = γ₂ := DigitalMap.ext fun y ↦ by
      have hy := DFunLike.congr_fun hEq (c4Incl y)
      cases b₁ <;> cases b₂ <;>
        simpa only [e₂, c4ExtendRot1, c4Retract, c4Incl, Bool.false_eq_true, ↓reduceIte,
          DigitalMap.coe_mk, DigitalMap.comp_apply, y.isLt, ↓reduceDIte, Fin.eta] using hy
    subst hγ
    have h4 := DFunLike.congr_fun hEq 4
    have h4lt : ¬ (4 : Fin 5).val < 4 := by decide
    have hne : ∀ u : Fin 4, u ≠ c4Rot1 u := fun u ↦ by fin_cases u <;> decide
    cases b₁ <;> cases b₂
    · rfl
    · simp only [e₂, c4ExtendRot1, c4Retract, Bool.false_eq_true, ↓reduceIte, DigitalMap.comp_apply,
        DigitalMap.coe_mk, h4lt, ↓reduceDIte] at h4
      exact absurd h4 (hne (γ₁ 0))
    · simp only [e₂, c4ExtendRot1, c4Retract, Bool.false_eq_true, ↓reduceIte, DigitalMap.comp_apply,
        DigitalMap.coe_mk, h4lt, ↓reduceDIte] at h4
      exact absurd h4.symm (hne (γ₁ 0))
    · rfl
  let ι : DigitalMap c4Graph c4Graph × Bool → DigitalMap c4Graph c4Graph := e₁ ∘ e₂
  have hι : Function.Injective ι := he₁.comp he₂
  obtain ⟨γ₀, hγ₀⟩ := (Finite.surjective_of_injective
    (f := fun γ : DigitalMap c4Graph c4Graph ↦ ι (γ, false))
    fun _ _ h ↦ congrArg Prod.fst (hι h)) (ι (DigitalMap.id c4Graph, true))
  exact Bool.false_ne_true (congrArg Prod.snd (hι hγ₀))

private def z2Pt (a b : ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then a else b

private def c4GridPt : Fin 4 → (Fin 2 → ℤ)
  | 0 => z2Pt 0 0 | 1 => z2Pt 1 0 | 2 => z2Pt 1 1 | 3 => z2Pt 0 1

private def c4LeafGridPt : Fin 5 → (Fin 2 → ℤ)
  | 0 => z2Pt 0 0 | 1 => z2Pt 1 0 | 2 => z2Pt 1 1 | 3 => z2Pt 0 1 | 4 => z2Pt (-1) 0

private lemma c4GridPt_injective : Function.Injective c4GridPt := by
  intro i j h; have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp_all [c4GridPt, z2Pt]

private lemma c4LeafGridPt_injective : Function.Injective c4LeafGridPt := by
  intro i j h; have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases i <;> fin_cases j <;> simp_all [c4LeafGridPt, z2Pt]

private noncomputable def c4GridIso :
    c4Graph ≃g (Combinatorics.Grid.cuAdjGraph 2 1).induce (Set.range c4GridPt) where
  toEquiv := Equiv.ofInjective c4GridPt c4GridPt_injective
  map_rel_iff' {i j} := by
    change (Combinatorics.Grid.cuAdjGraph 2 1).Adj (c4GridPt i) (c4GridPt j) ↔ c4Graph.Adj i j
    fin_cases i <;> fin_cases j <;> decide

private noncomputable def c4LeafGridIso :
    c4LeafGraph ≃g (Combinatorics.Grid.cuAdjGraph 2 1).induce (Set.range c4LeafGridPt) where
  toEquiv := Equiv.ofInjective c4LeafGridPt c4LeafGridPt_injective
  map_rel_iff' {i j} := by
    change (Combinatorics.Grid.cuAdjGraph 2 1).Adj (c4LeafGridPt i) (c4LeafGridPt j) ↔
      c4LeafGraph.Adj i j
    fin_cases i <;> fin_cases j <;> decide

private lemma c4Graph_connected : c4Graph.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : c4Graph.Adj 0 1 := by decide
  have h12 : c4Graph.Adj 1 2 := by decide
  have h23 : c4Graph.Adj 2 3 := by decide
  have hr : ∀ k : Fin 4, c4Graph.Reachable 0 k := fun k ↦ by
    fin_cases k
    exacts [Reachable.refl 0, h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable]
  exact (hr i).symm.trans (hr j)

private lemma c4LeafGraph_connected : c4LeafGraph.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have h01 : c4LeafGraph.Adj 0 1 := by decide
  have h12 : c4LeafGraph.Adj 1 2 := by decide
  have h23 : c4LeafGraph.Adj 2 3 := by decide
  have h04 : c4LeafGraph.Adj 0 4 := by decide
  have hr : ∀ k : Fin 5, c4LeafGraph.Reachable 0 k := fun k ↦ by
    fin_cases k
    exacts [Reachable.refl 0, h01.reachable, h01.reachable.trans h12.reachable,
      (h01.reachable.trans h12.reachable).trans h23.reachable, h04.reachable]
  exact (hr i).symm.trans (hr j)

private lemma iso_pointedStrongEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (v : V₁) : G₁.IsPointedStrongDigitalHomotopyEquiv G₂ v (e v) := by
  refine ⟨e.toDigitalMap, e.symm.toDigitalMap, rfl, e.symm_apply_apply v, ?_, ?_⟩
  · rw [show e.symm.toDigitalMap.comp e.toDigitalMap = DigitalMap.id G₁ from
      DigitalMap.ext fun u ↦ e.symm_apply_apply u]
    exact PointedStrongDigitalHomotopic.refl rfl
  · rw [show e.toDigitalMap.comp e.symm.toDigitalMap = DigitalMap.id G₂ from
      DigitalMap.ext fun u ↦ e.apply_symm_apply u]
    exact PointedStrongDigitalHomotopic.refl rfl

/-- Concrete counterexample witness on finite connected $c_1$-digital images in $\mathbb{Z}^2$:
there exist finite connected $c_1$-digital images `X, Y : DigitalImage 2` with basepoints
`x₀ : X.carrier` and `y₀ : Y.carrier` such that `(X.adj, x₀)` and `(Y.adj, y₀)` are pointed
strongly digitally homotopy equivalent (and `(phiGraph X.adj X.adj)` and `(phiGraph Y.adj Y.adj)`
are pointed digitally homotopy equivalent, while `(psiGraph X.adj X.adj)` and
`(psiGraph Y.adj Y.adj)` are pointed strongly digitally homotopy equivalent), yet
`phiGraph X.adj X.adj` and `phiGraph Y.adj Y.adj` are neither strongly digitally homotopy
equivalent nor pointed strongly digitally homotopy equivalent. -/
theorem not_isStrongDigitalHomotopyEquiv_endoPhi_witness :
    ∃ (X Y : DigitalImage 2) (x₀ : X.carrier) (y₀ : Y.carrier),
      X.adj = (Combinatorics.Grid.cuAdjGraph 2 1).induce X.carrier ∧
      Y.adj = (Combinatorics.Grid.cuAdjGraph 2 1).induce Y.carrier ∧
      X.carrier.Finite ∧ Y.carrier.Finite ∧
      X.adj.Connected ∧ Y.adj.Connected ∧
      X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj x₀ y₀ ∧
      (phiGraph X.adj X.adj).IsPointedDigitalHomotopyEquiv (phiGraph Y.adj Y.adj)
        (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) ∧
      (psiGraph X.adj X.adj).IsPointedStrongDigitalHomotopyEquiv (psiGraph Y.adj Y.adj)
        (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) ∧
      ¬ (phiGraph X.adj X.adj).IsStrongDigitalHomotopyEquiv (phiGraph Y.adj Y.adj) ∧
      ¬ (phiGraph X.adj X.adj).IsPointedStrongDigitalHomotopyEquiv (phiGraph Y.adj Y.adj)
        (DigitalMap.const X.adj X.adj x₀) (DigitalMap.const Y.adj Y.adj y₀) := by
  let X : DigitalImage 2 :=
    cuDigitalImage 2 1 (by decide) (Set.range c4LeafGridPt) (Set.range_nonempty c4LeafGridPt)
  let Y : DigitalImage 2 :=
    cuDigitalImage 2 1 (by decide) (Set.range c4GridPt) (Set.range_nonempty c4GridPt)
  have hXY : X.adj.IsPointedStrongDigitalHomotopyEquiv Y.adj (c4LeafGridIso 0) (c4GridIso 0) :=
    ((iso_pointedStrongEquiv c4LeafGridIso 0).symm.trans c4Leaf_pointedStrongEquiv).trans
      (iso_pointedStrongEquiv c4GridIso 0)
  have hnotStrong : ¬ (phiGraph X.adj X.adj).IsStrongDigitalHomotopyEquiv (phiGraph Y.adj Y.adj) :=
    fun h ↦ not_c4Leaf_endoPhi_strongEquiv
      (((c4LeafGridIso.phiGraph c4LeafGridIso).isStrongDigitalHomotopyEquiv.trans h).trans
        (c4GridIso.phiGraph c4GridIso).symm.isStrongDigitalHomotopyEquiv)
  exact ⟨X, Y, c4LeafGridIso 0, c4GridIso 0, rfl, rfl,
    Set.finite_range c4LeafGridPt, Set.finite_range c4GridPt,
    c4LeafGridIso.connected_iff.mp c4LeafGraph_connected,
    c4GridIso.connected_iff.mp c4Graph_connected,
    hXY, hXY.isPointedDigitalHomotopyEquiv.endoPhi, hXY.endoPsi, hnotStrong,
    fun hp ↦ hnotStrong hp.isStrongDigitalHomotopyEquiv⟩

end Witnesses

end SimpleGraph
