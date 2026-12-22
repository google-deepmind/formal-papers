module

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import TauCeti.Combinatorics.Graph.Serre.Cycle.Basis

/-!
# Integral First Homology, Spanning-Forest Cycle Bases, and 1-Cocycle Holonomy

Orientation-free cellular `1`-chains, first integral homology `H₁(G; ℤ)`, walk/cycle classes,
spanning-forest fundamental cycle bases, and multiplicative `1`-cocycle holonomy characters on
`G : SimpleGraph V` (adding finiteness only for finite-rank / Betti-number formulas).

## Main declarations

* `SimpleGraph.revRelSubmodule`, `SimpleGraph.ChainOne`, `SimpleGraph.ChainOne.mk`,
  `SimpleGraph.orientedEdge`, `SimpleGraph.orientedEdgeOfAdj`, `SimpleGraph.orientedEdge_symm`,
  `SimpleGraph.orientedEdgeOfAdj_symm`, `SimpleGraph.ChainOne.lift`,
  `SimpleGraph.ChainOne.liftLinear`, `SimpleGraph.ChainOne.ext`, `SimpleGraph.ChainOne.liftMul`,
  `SimpleGraph.chainBoundary`, `SimpleGraph.chainBoundary_orientedEdge`,
  `SimpleGraph.chainOneEquivFinsupp`, `SimpleGraph.instModuleFreeChainOne`.
* `SimpleGraph.FirstHomology`, `SimpleGraph.firstHomology_def`,
  `SimpleGraph.mem_firstHomology_iff`, `SimpleGraph.firstHomologyEquivCycleLattice`,
  `SimpleGraph.instModuleFreeFirstHomology`, `SimpleGraph.instModuleFiniteFirstHomology`,
  `SimpleGraph.finrank_firstHomology_add_card_verts`, `SimpleGraph.finrank_firstHomology`,
  `SimpleGraph.firstHomology_eq_bot_iff_isAcyclic`.
* `SimpleGraph.Walk.toChainOne`, `SimpleGraph.chainBoundary_toChainOne`,
  `SimpleGraph.Walk.toFirstHomology`, `SimpleGraph.Walk.toFirstHomology_rotate`,
  `SimpleGraph.Walk.toFirstHomology_reverse`, `SimpleGraph.Walk.IsCycle.toFirstHomology_ne_zero`,
  `SimpleGraph.IsAcyclic.existsUnique_isPath`, `SimpleGraph.IsAcyclic.uniquePath`,
  `SimpleGraph.fundamentalCircuit`, `SimpleGraph.fundamentalCircuit_isCycle`,
  `SimpleGraph.fundamentalCircuitClass`, `SimpleGraph.spanningForestBasis`,
  `SimpleGraph.spanningForestBasis_repr`, `SimpleGraph.span_isCycle_toFirstHomology`.
* `SimpleGraph.OneCocycle`, `SimpleGraph.OneCocycle.walkProd`,
  `SimpleGraph.OneCocycle.toHomologyChar`, `SimpleGraph.OneCocycle.toHomologyCharHom`,
  `SimpleGraph.homologyChar_eq_iff_forall_isCycle`, `SimpleGraph.OneCocycle.ofHomologyChar`,
  `SimpleGraph.OneCocycle.toHomologyChar_surjective`, `SimpleGraph.OneCocycle.coboundary`,
  `SimpleGraph.OneCocycle.potential_eq_of_coboundary`,
  `SimpleGraph.OneCocycle.toHomologyChar_eq_one_iff`,
  `SimpleGraph.OneCocycle.existsUnique_potential_of_connected`,
  `SimpleGraph.OneCocycle.toHomologyChar_eq_iff`,
  `SimpleGraph.OneCocycle.toHomologyChar_eq_iff_gauge`,
  `SimpleGraph.OneCocycle.forall_toHomologyChar_pow_eq_one_iff`,
  `SimpleGraph.OneCocycle.forall_toHomologyChar_sq_eq_one_iff`.
* `SimpleGraph.k3TriangleWalk`, `SimpleGraph.k3SignCocycle`,
  `SimpleGraph.finrank_firstHomology_completeGraph_fin_three`,
  `SimpleGraph.k3TriangleWalk_isCycle`, `SimpleGraph.k3SignCocycle_holonomy_witness`,
  `SimpleGraph.firstHomology_pathGraph_three`, `SimpleGraph.finrank_firstHomology_pathGraph_three`,
  `SimpleGraph.forall_oneCocycle_eq_coboundary_pathGraph_three`.

## References

* Hongsheng Hu, *Reflection Representations of Coxeter Groups and Homology of Coxeter Graphs*,
  arXiv:2306.12846 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Orientation-Free 1-Chains and Cellular Boundary -/

section ChainOneDefs

variable {V : Type*}

section ExplicitGraph

variable (G : SimpleGraph V)

/-- Reversal-symmetry submodule of `G.Dart →₀ ℤ` spanned by
`{Finsupp.single d 1 + Finsupp.single d.symm 1 | d : G.Dart}`. -/
noncomputable def revRelSubmodule : Submodule ℤ (G.Dart →₀ ℤ) :=
  Submodule.span ℤ {x | ∃ d : G.Dart, Finsupp.single d 1 + Finsupp.single d.symm 1 = x}

theorem revRelSubmodule_def :
    G.revRelSubmodule =
      Submodule.span ℤ {x | ∃ d : G.Dart, Finsupp.single d 1 + Finsupp.single d.symm 1 = x} :=
  rfl

/-- Every generator `Finsupp.single d 1 + Finsupp.single d.symm 1` lies in `G.revRelSubmodule`. -/
theorem single_add_single_symm_mem_revRelSubmodule (d : G.Dart) :
    Finsupp.single d (1 : ℤ) + Finsupp.single d.symm 1 ∈ G.revRelSubmodule :=
  Submodule.subset_span ⟨d, rfl⟩

/-- Orientation-free cellular `1`-chain `ℤ`-module `(G.Dart →₀ ℤ) ⧸ G.revRelSubmodule`. -/
def ChainOne : Type _ := (G.Dart →₀ ℤ) ⧸ G.revRelSubmodule

/-- Additive commutative group structure on `G.ChainOne` (supplying `Module ℤ G.ChainOne`). -/
noncomputable instance instAddCommGroupChainOne : AddCommGroup G.ChainOne :=
  inferInstanceAs (AddCommGroup ((G.Dart →₀ ℤ) ⧸ G.revRelSubmodule))

/-- Canonical quotient `ℤ`-linear map `(G.Dart →₀ ℤ) →ₗ[ℤ] G.ChainOne`. -/
noncomputable def ChainOne.mk : (G.Dart →₀ ℤ) →ₗ[ℤ] G.ChainOne :=
  G.revRelSubmodule.mkQ.toAddMonoidHom.toIntLinearMap

theorem ChainOne.mk_surjective : Function.Surjective (ChainOne.mk G) :=
  Submodule.Quotient.mk_surjective G.revRelSubmodule

/-- Elementary oriented `1`-chain `[d] ∈ G.ChainOne` of a dart `d : G.Dart`. -/
noncomputable def orientedEdge (d : G.Dart) : G.ChainOne :=
  ChainOne.mk G (Finsupp.single d 1)

theorem orientedEdge_def (d : G.Dart) :
    G.orientedEdge d = ChainOne.mk G (Finsupp.single d 1) := rfl

/-- Elementary oriented `1`-chain of an adjacency `h : G.Adj u v`. -/
noncomputable def orientedEdgeOfAdj {u v : V} (h : G.Adj u v) : G.ChainOne :=
  G.orientedEdge ⟨(u, v), h⟩

theorem orientedEdgeOfAdj_def {u v : V} (h : G.Adj u v) :
    G.orientedEdgeOfAdj h = G.orientedEdge ⟨(u, v), h⟩ := rfl

end ExplicitGraph

/-- Induction principle for `G.ChainOne` via `ChainOne.mk`. -/
@[elab_as_elim]
theorem ChainOne.induction_on {G : SimpleGraph V} {P : G.ChainOne → Prop}
    (h : ∀ x : G.Dart →₀ ℤ, P (ChainOne.mk G x)) (c : G.ChainOne) : P c := by
  obtain ⟨x, rfl⟩ := ChainOne.mk_surjective G c; exact h x

@[simp, grind =]
theorem orientedEdge_symm {G : SimpleGraph V} (d : G.Dart) :
    G.orientedEdge d.symm = -G.orientedEdge d := by
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm, orientedEdge_def, orientedEdge_def, ← map_add]
  change Submodule.Quotient.mk (Finsupp.single d 1 + Finsupp.single d.symm 1) = 0
  exact (Submodule.Quotient.mk_eq_zero G.revRelSubmodule).mpr
    (G.single_add_single_symm_mem_revRelSubmodule d)

@[simp, grind =]
theorem orientedEdgeOfAdj_symm {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.orientedEdgeOfAdj h.symm = -G.orientedEdgeOfAdj h := by
  rw [orientedEdgeOfAdj_def, orientedEdgeOfAdj_def]
  exact G.orientedEdge_symm ⟨(u, v), h⟩

end ChainOneDefs

section ChainOneUniversal

variable {V : Type*} {G : SimpleGraph V}

/-- Additive group universal property of `G.ChainOne`: any reversal-antisymmetric map
`f : G.Dart → M` into an `AddCommGroup M` descends to `G.ChainOne →+ M`. -/
noncomputable def ChainOne.lift {M : Type*} [AddCommGroup M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) : G.ChainOne →+ M :=
  have hker : G.revRelSubmodule ≤ LinearMap.ker (Finsupp.linearCombination ℤ f) := by
    rw [revRelSubmodule_def, Submodule.span_le]
    rintro x ⟨d, rfl⟩
    simp [hf d]
  QuotientAddGroup.lift G.revRelSubmodule.toAddSubgroup
    (Finsupp.linearCombination ℤ f).toAddMonoidHom fun _ hx ↦ hker hx

@[simp, grind =]
theorem ChainOne.lift_orientedEdge {M : Type*} [AddCommGroup M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) (d : G.Dart) :
    ChainOne.lift f hf (G.orientedEdge d) = f d := by
  change (Finsupp.linearCombination ℤ f) (Finsupp.single d 1) = f d; simp

/-- Two additive homomorphisms out of `G.ChainOne` agree iff they agree on all
`G.orientedEdge d`. -/
@[ext]
theorem ChainOne.ext {M : Type*} [AddCommGroup M] {φ ψ : G.ChainOne →+ M}
    (h : ∀ d : G.Dart, φ (G.orientedEdge d) = ψ (G.orientedEdge d)) : φ = ψ := by
  ext c
  induction c using ChainOne.induction_on with
  | h x =>
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single d n =>
      have hs : ChainOne.mk G (Finsupp.single d n) = n • G.orientedEdge d := by
        rw [orientedEdge_def, ← map_zsmul]
        congr 1
        rw [← Int.cast_smul_eq_zsmul ℤ n, Finsupp.smul_single, smul_eq_mul, mul_one, Int.cast_id]
      rw [hs, map_zsmul, map_zsmul, h d]

/-- Uniqueness part of `SimpleGraph.ChainOne.lift`. -/
theorem ChainOne.lift_unique {M : Type*} [AddCommGroup M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) (φ : G.ChainOne →+ M)
    (hφ : ∀ d : G.Dart, φ (G.orientedEdge d) = f d) : φ = ChainOne.lift f hf :=
  ChainOne.ext fun d ↦ (hφ d).trans (ChainOne.lift_orientedEdge f hf d).symm

/-- `ℤ`-linear universal property of `G.ChainOne`. -/
noncomputable def ChainOne.liftLinear {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) : G.ChainOne →ₗ[ℤ] M where
  toFun := ChainOne.lift f hf
  map_add' := (ChainOne.lift f hf).map_add
  map_smul' n x :=
    (map_zsmul (ChainOne.lift f hf) n x).trans (Int.cast_smul_eq_zsmul ℤ n _).symm

@[simp, grind =]
theorem ChainOne.liftLinear_orientedEdge {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) (d : G.Dart) :
    ChainOne.liftLinear f hf (G.orientedEdge d) = f d :=
  ChainOne.lift_orientedEdge f hf d

/-- Two `ℤ`-linear maps out of `G.ChainOne` agree iff they agree on all `G.orientedEdge d`. -/
theorem ChainOne.linearMap_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    {φ ψ : G.ChainOne →ₗ[ℤ] M} (h : ∀ d : G.Dart, φ (G.orientedEdge d) = ψ (G.orientedEdge d)) :
    φ = ψ :=
  LinearMap.ext fun c ↦ DFunLike.congr_fun
    (ChainOne.ext (φ := φ.toAddMonoidHom) (ψ := ψ.toAddMonoidHom) h) c

/-- Uniqueness part of `SimpleGraph.ChainOne.liftLinear`. -/
theorem ChainOne.liftLinear_unique {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : G.Dart → M) (hf : ∀ d : G.Dart, f d.symm = -f d) (φ : G.ChainOne →ₗ[ℤ] M)
    (hφ : ∀ d : G.Dart, φ (G.orientedEdge d) = f d) : φ = ChainOne.liftLinear f hf :=
  ChainOne.linearMap_ext fun d ↦ (hφ d).trans (ChainOne.liftLinear_orientedEdge f hf d).symm

/-- Multiplicative character universal property of `G.ChainOne`. -/
noncomputable def ChainOne.liftMul {Γ : Type*} [CommGroup Γ]
    (w : G.Dart → Γ) (hw : ∀ d : G.Dart, w d.symm = (w d)⁻¹) :
    Multiplicative G.ChainOne →* Γ :=
  (ChainOne.lift (fun d ↦ Additive.ofMul (w d)) (fun d ↦ by simp [hw d])).toMultiplicativeLeft

@[simp, grind =]
theorem ChainOne.liftMul_ofAdd_orientedEdge {Γ : Type*} [CommGroup Γ]
    (w : G.Dart → Γ) (hw : ∀ d : G.Dart, w d.symm = (w d)⁻¹) (d : G.Dart) :
    ChainOne.liftMul w hw (Multiplicative.ofAdd (G.orientedEdge d)) = w d := by
  change Additive.toMul (ChainOne.lift (fun d ↦ Additive.ofMul (w d)) _ (G.orientedEdge d)) = w d
  simp

/-- Two homomorphisms `Multiplicative G.ChainOne →* Γ` agree iff they agree on
`Multiplicative.ofAdd (G.orientedEdge d)`. -/
theorem ChainOne.monoidHom_ext {Γ : Type*} [CommGroup Γ] {φ ψ : Multiplicative G.ChainOne →* Γ}
    (h : ∀ d : G.Dart, φ (Multiplicative.ofAdd (G.orientedEdge d)) =
      ψ (Multiplicative.ofAdd (G.orientedEdge d))) : φ = ψ :=
  Multiplicative.monoidHom_ext φ ψ (ChainOne.ext h)

/-- Uniqueness part of `SimpleGraph.ChainOne.liftMul`. -/
theorem ChainOne.liftMul_unique {Γ : Type*} [CommGroup Γ]
    (w : G.Dart → Γ) (hw : ∀ d : G.Dart, w d.symm = (w d)⁻¹)
    (φ : Multiplicative G.ChainOne →* Γ)
    (hφ : ∀ d : G.Dart, φ (Multiplicative.ofAdd (G.orientedEdge d)) = w d) :
    φ = ChainOne.liftMul w hw :=
  ChainOne.monoidHom_ext fun d ↦
    (hφ d).trans (ChainOne.liftMul_ofAdd_orientedEdge w hw d).symm

end ChainOneUniversal

section BoundaryAndOrientation

variable {V : Type*}

private lemma dart_mem_rev_iff {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (d : G.Dart) : d.symm ∈ O ↔ d ∉ O :=
  TauCeti.SerreGraph.IsOrientation.mem_rev_iff (Γ := G.toSerreGraph) hO d

private lemma dart_rev_notMem {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) {d : G.Dart} (hd : d ∈ O) : d.symm ∉ O :=
  TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem (Γ := G.toSerreGraph) hO d hd

/-- Cellular `1`-boundary map `∂₁ : G.ChainOne →ₗ[ℤ] (V →₀ ℤ)` descending
`d ↦ Finsupp.single d.snd 1 - Finsupp.single d.fst 1`. -/
noncomputable def chainBoundary (G : SimpleGraph V) : G.ChainOne →ₗ[ℤ] (V →₀ ℤ) :=
  ChainOne.liftLinear (fun d : G.Dart ↦ Finsupp.single d.snd (1 : ℤ) - Finsupp.single d.fst 1)
    fun d ↦ by simp [neg_sub]

theorem chainBoundary_def (G : SimpleGraph V) :
    G.chainBoundary =
      ChainOne.liftLinear (fun d : G.Dart ↦ Finsupp.single d.snd (1 : ℤ) - Finsupp.single d.fst 1)
        (fun d ↦ by simp [neg_sub]) := rfl

@[simp, grind =]
theorem chainBoundary_orientedEdge {G : SimpleGraph V} (d : G.Dart) :
    G.chainBoundary (G.orientedEdge d) = Finsupp.single d.snd 1 - Finsupp.single d.fst 1 :=
  ChainOne.liftLinear_orientedEdge _ _ d

@[simp, grind =]
theorem chainBoundary_orientedEdgeOfAdj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.chainBoundary (G.orientedEdgeOfAdj h) = Finsupp.single v 1 - Finsupp.single u 1 :=
  G.chainBoundary_orientedEdge ⟨(u, v), h⟩

/-- Given an orientation `O`, the canonical `ℤ`-linear equivalence `G.ChainOne ≃ₗ[ℤ] (O →₀ ℤ)`. -/
noncomputable def chainOneEquivFinsupp (G : SimpleGraph V) {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) : G.ChainOne ≃ₗ[ℤ] (O →₀ ℤ) :=
  let toFun : G.ChainOne →ₗ[ℤ] (O →₀ ℤ) :=
    ChainOne.liftLinear
      (fun d : G.Dart ↦ by
        classical
        exact if hd : d ∈ O then Finsupp.single ⟨d, hd⟩ (1 : ℤ)
        else -Finsupp.single ⟨d.symm, (show d.symm ∈ O from
          (TauCeti.SerreGraph.IsOrientation.mem_rev_iff
            (Γ := G.toSerreGraph) hO d).mpr hd)⟩ 1)
      (fun d ↦ by
        classical
        by_cases hd : d ∈ O
        · have hds : d.symm ∉ O :=
            TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem (Γ := G.toSerreGraph) hO d hd
          simp [hd, hds]
        · have hds : d.symm ∈ O :=
            (TauCeti.SerreGraph.IsOrientation.mem_rev_iff (Γ := G.toSerreGraph) hO d).mpr hd
          simp [hd, hds])
  let invFun : (O →₀ ℤ) →ₗ[ℤ] G.ChainOne :=
    Finsupp.linearCombination ℤ fun d : O ↦ G.orientedEdge d.val
  { toLinearMap := toFun
    invFun := invFun
    left_inv := fun c ↦ LinearMap.congr_fun (by
      apply ChainOne.linearMap_ext
      intro d
      simp only [LinearMap.comp_apply, LinearMap.id_apply, toFun, ChainOne.liftLinear_orientedEdge]
      classical
      by_cases hd : d ∈ O <;> simp [invFun, hd] : invFun.comp toFun = LinearMap.id (R := ℤ)) c
    right_inv := fun x ↦ LinearMap.congr_fun (by
      apply Finsupp.lhom_ext
      intro d r
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun,
        Finsupp.linearCombination_single, map_smul, toFun, ChainOne.liftLinear_orientedEdge]
      classical
      simp [d.property, Finsupp.smul_single] : toFun.comp invFun = LinearMap.id (R := ℤ)) x }

@[simp]
theorem chainOneEquivFinsupp_orientedEdge_of_mem {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) {d : G.Dart} (hd : d ∈ O) :
    G.chainOneEquivFinsupp hO (G.orientedEdge d) = Finsupp.single ⟨d, hd⟩ 1 := by
  classical
  dsimp only [chainOneEquivFinsupp, LinearEquiv.coe_mk]
  rw [ChainOne.liftLinear_orientedEdge]
  simp [hd]

@[simp]
theorem chainOneEquivFinsupp_orientedEdge_of_notMem {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) {d : G.Dart} (hd : d ∉ O) :
    G.chainOneEquivFinsupp hO (G.orientedEdge d) =
      -Finsupp.single ⟨d.symm, (TauCeti.SerreGraph.IsOrientation.mem_rev_iff
        (Γ := G.toSerreGraph) hO d).mpr hd⟩ 1 := by
  classical
  dsimp only [chainOneEquivFinsupp, LinearEquiv.coe_mk]
  rw [ChainOne.liftLinear_orientedEdge]
  simp [hd]

@[simp]
theorem chainOneEquivFinsupp_symm_single {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (d : O) (n : ℤ) :
    (G.chainOneEquivFinsupp hO).symm (Finsupp.single d n) = n • G.orientedEdge d.val := by
  dsimp only [chainOneEquivFinsupp]
  simp

/-- `G.chainOneEquivFinsupp hO` intertwines `G.chainBoundary` with
`G.toSerreGraph.incidenceBoundary O ℤ`. -/
theorem incidenceBoundary_comp_chainOneEquivFinsupp {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) :
    (G.toSerreGraph.incidenceBoundary O ℤ).comp (G.chainOneEquivFinsupp hO).toLinearMap =
      G.chainBoundary := by
  apply ChainOne.linearMap_ext
  intro d
  let O' : Set G.toSerreGraph.E := O
  change G.toSerreGraph.incidenceBoundary O' ℤ ((G.chainOneEquivFinsupp hO) (G.orientedEdge d)) =
    G.chainBoundary (G.orientedEdge d)
  rw [chainBoundary_orientedEdge]
  by_cases hd : d ∈ O
  · let dO : O' := ⟨d, hd⟩
    have h1 : G.toSerreGraph.incidenceBoundary O' ℤ (Finsupp.single dO 1) =
        Finsupp.single d.snd 1 - Finsupp.single d.fst 1 := by
      rw [TauCeti.SerreGraph.incidenceBoundary_single ℤ dO 1, one_smul]; rfl
    exact (congrArg _ (chainOneEquivFinsupp_orientedEdge_of_mem hO hd)).trans h1
  · let dO : O' := ⟨d.symm,
      (TauCeti.SerreGraph.IsOrientation.mem_rev_iff (Γ := G.toSerreGraph) hO d).mpr hd⟩
    have h1 : G.toSerreGraph.incidenceBoundary O' ℤ (-Finsupp.single dO 1) =
        Finsupp.single d.snd 1 - Finsupp.single d.fst 1 := by
      rw [map_neg, TauCeti.SerreGraph.incidenceBoundary_single ℤ dO 1, one_smul]
      exact neg_sub (Finsupp.single d.fst (1 : ℤ)) (Finsupp.single d.snd 1)
    exact (congrArg _ (chainOneEquivFinsupp_orientedEdge_of_notMem hO hd)).trans h1

@[simp]
theorem incidenceBoundary_chainOneEquivFinsupp {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (c : G.ChainOne) :
    G.toSerreGraph.incidenceBoundary O ℤ (G.chainOneEquivFinsupp hO c) = G.chainBoundary c :=
  LinearMap.congr_fun (incidenceBoundary_comp_chainOneEquivFinsupp hO) c

/-- The orientation-free `1`-chain module `G.ChainOne` is free over `ℤ`. -/
noncomputable instance instModuleFreeChainOne (G : SimpleGraph V) : Module.Free ℤ G.ChainOne := by
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  exact Module.Free.of_equiv (G.chainOneEquivFinsupp hO).symm

end BoundaryAndOrientation

/-! ### 2. First Integral Homology `H₁(G; ℤ)` -/

section FirstHomologySection

variable {V : Type*}

private lemma cycleLattice_eq_ker {G : SimpleGraph V} (O : Set G.Dart) :
    G.toSerreGraph.cycleLattice O = (G.toSerreGraph.incidenceBoundary O ℤ).ker :=
  TauCeti.SerreGraph.cycleLattice_def

/-- First integral homology group `H₁(G; ℤ) := ker ∂₁ ≤ G.ChainOne`. -/
noncomputable def FirstHomology (G : SimpleGraph V) : Submodule ℤ G.ChainOne :=
  LinearMap.ker G.chainBoundary

theorem firstHomology_def (G : SimpleGraph V) :
    G.FirstHomology = LinearMap.ker G.chainBoundary := rfl

@[simp, grind =]
theorem mem_firstHomology_iff {G : SimpleGraph V} (z : G.ChainOne) :
    z ∈ G.FirstHomology ↔ G.chainBoundary z = 0 := Iff.rfl

/-- Any orientation `O` identifies `G.FirstHomology` `ℤ`-linearly with the Serre cycle lattice
`G.toSerreGraph.cycleLattice O`. -/
noncomputable def firstHomologyEquivCycleLattice (G : SimpleGraph V) {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) :
    G.FirstHomology ≃ₗ[ℤ] G.toSerreGraph.cycleLattice O :=
  (G.chainOneEquivFinsupp hO).ofSubmodules G.FirstHomology (G.toSerreGraph.cycleLattice O) <| by
    rw [Submodule.map_equiv_eq_comap_symm]
    apply Submodule.ext
    intro c
    have hmem : c ∈ G.toSerreGraph.cycleLattice O ↔
        G.toSerreGraph.incidenceBoundary O ℤ c = 0 :=
      TauCeti.SerreGraph.mem_cycleLattice_iff (Γ := G.toSerreGraph) (O := O) c
    have hbd : G.chainBoundary ((G.chainOneEquivFinsupp hO).symm c) =
        G.toSerreGraph.incidenceBoundary O ℤ c := by
      rw [← incidenceBoundary_chainOneEquivFinsupp hO, LinearEquiv.apply_symm_apply]
    change (G.chainBoundary ((G.chainOneEquivFinsupp hO).symm c) = 0) ↔
      c ∈ G.toSerreGraph.cycleLattice O
    rw [hbd]
    exact hmem.symm

@[simp]
theorem firstHomologyEquivCycleLattice_apply {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (z : G.FirstHomology) :
    (G.firstHomologyEquivCycleLattice hO z).val = G.chainOneEquivFinsupp hO z.val := rfl

@[simp]
theorem firstHomologyEquivCycleLattice_symm_apply {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (c : G.toSerreGraph.cycleLattice O) :
    ((G.firstHomologyEquivCycleLattice hO).symm c).val =
        (G.chainOneEquivFinsupp hO).symm c.val := rfl

private lemma supportGraph_orientation_eq {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) : G.toSerreGraph.supportGraph O = G := by
  let O' : Set G.toSerreGraph.E := O
  ext x y
  have hs := TauCeti.SerreGraph.supportGraph_adj G.toSerreGraph O' x y
  change (G.toSerreGraph.supportGraph O').Adj x y ↔ G.Adj x y
  rw [hs]
  constructor
  · rintro ⟨-, ⟨d, _, rfl, rfl⟩ | ⟨d, _, rfl, rfl⟩⟩ <;> [exact d.adj; exact d.adj.symm]
  · intro hadj
    refine ⟨hadj.ne, ?_⟩
    let d : G.Dart := ⟨(x, y), hadj⟩
    by_cases hd : d ∈ O
    · exact Or.inl ⟨d, hd, rfl, rfl⟩
    · exact Or.inr ⟨d.symm, (dart_mem_rev_iff hO d).mpr hd, rfl, rfl⟩

private noncomputable def orientationEquivEdgeSet {G : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) : O ≃ G.edgeSet := by
  classical
  refine Equiv.ofBijective (fun d : O ↦ ⟨d.val.edge, d.val.edge_mem⟩) ⟨?_, ?_⟩
  · intro d₁ d₂ h
    rcases dart_edge_eq_iff d₁.val d₂.val |>.mp (congrArg Subtype.val h) with h1 | h1
    · exact Subtype.ext h1
    · exact absurd (h1 ▸ d₁.property) (dart_rev_notMem hO d₂.property)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      let d : G.Dart := ⟨(u, v), he⟩
      by_cases hd : d ∈ O
      · exact ⟨⟨d, hd⟩, rfl⟩
      · exact ⟨⟨d.symm, (dart_mem_rev_iff hO d).mpr hd⟩, Subtype.ext Sym2.eq_swap⟩

/-- Without finiteness assumptions, `G.FirstHomology` is a free `ℤ`-module. -/
noncomputable instance instModuleFreeFirstHomology (G : SimpleGraph V) :
    Module.Free ℤ G.FirstHomology := by
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  obtain ⟨_, hF⟩ := G.toSerreGraph.exists_spanningForest O
  exact Module.Free.of_basis ((hF.cycleBasis ℤ).map
    ((LinearEquiv.ofEq _ _ (cycleLattice_eq_ker O).symm).trans
      (G.firstHomologyEquivCycleLattice hO).symm))

/-- When `G.edgeSet` is finite, `G.FirstHomology` is finitely generated over `ℤ`. -/
instance instModuleFiniteFirstHomology (G : SimpleGraph V) [Finite G.edgeSet] :
    Module.Finite ℤ G.FirstHomology := by
  classical
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  let O' : Set G.toSerreGraph.E := O
  have hfinO : Finite O' := Finite.of_equiv G.edgeSet (orientationEquivEdgeSet hO).symm
  obtain ⟨F, hF⟩ := G.toSerreGraph.exists_spanningForest O'
  have : Finite ↥(O' \ F) := Set.Finite.to_subtype ((Set.toFinite O').subset Set.sdiff_subset)
  exact Module.Finite.of_basis ((hF.cycleBasis ℤ).map
    ((LinearEquiv.ofEq _ _ (cycleLattice_eq_ker O').symm).trans
      (G.firstHomologyEquivCycleLattice hO).symm))

/-- Additive rank identity `finrank ℤ G.FirstHomology + |V| = |E(G)| + ω(G)`. -/
theorem finrank_firstHomology_add_card_verts (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    Module.finrank ℤ G.FirstHomology + Fintype.card V =
      G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  let O' : Set G.toSerreGraph.E := O
  have : Finite G.toSerreGraph.V := ‹Fintype V›.finite
  have : Finite O' := Finite.of_equiv G.edgeSet (orientationEquivEdgeSet hO).symm
  have hrank : Module.finrank ℤ G.FirstHomology =
      Module.finrank ℤ (G.toSerreGraph.incidenceBoundary O' ℤ).ker :=
    ((G.firstHomologyEquivCycleLattice hO).trans
      (LinearEquiv.ofEq _ _ (cycleLattice_eq_ker O'))).finrank_eq
  have hserre : Module.finrank ℤ (G.toSerreGraph.incidenceBoundary O' ℤ).ker + Nat.card V =
      Nat.card O + Nat.card (G.toSerreGraph.supportGraph O').ConnectedComponent :=
    TauCeti.SerreGraph.finrank_ker_incidenceBoundary_add_card
      (Γ := G.toSerreGraph) (O := O') (R := ℤ)
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hcardO : Nat.card O = G.edgeFinset.card := by
    rw [Nat.card_congr (orientationEquivEdgeSet hO), Nat.card_coe_set_eq,
      ← G.coe_edgeFinset, Set.ncard_coe_finset]
  have hsupp : G.toSerreGraph.supportGraph O' = G := supportGraph_orientation_eq hO
  rw [← hrank, hcardV, hcardO, hsupp] at hserre
  exact hserre

/-- First Betti number formula: `Module.finrank ℤ G.FirstHomology = G.cyclomaticNumber`. -/
theorem finrank_firstHomology (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] :
    Module.finrank ℤ G.FirstHomology = G.cyclomaticNumber := by
  have h1 := G.finrank_firstHomology_add_card_verts
  have h2 := G.cyclomaticNumber_add_card_verts
  omega

/-- Without finiteness assumptions, `G.FirstHomology = ⊥` if and only if `G` is acyclic. -/
theorem firstHomology_eq_bot_iff_isAcyclic (G : SimpleGraph V) :
    G.FirstHomology = ⊥ ↔ G.IsAcyclic := by
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  let O' : Set G.toSerreGraph.E := O
  have hsupp : G.toSerreGraph.supportGraph O' = G := supportGraph_orientation_eq hO
  have hbot_iff : G.FirstHomology = ⊥ ↔ G.toSerreGraph.cycleLattice O' = ⊥ :=
    ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun c hc ↦ by
      have hz : ((G.firstHomologyEquivCycleLattice hO).symm ⟨c, hc⟩) = 0 := by
        apply Subtype.ext; exact (Submodule.eq_bot_iff _).mp h _ (SetLike.coe_mem _)
      simpa using congrArg (fun x ↦ ((G.firstHomologyEquivCycleLattice hO) x).val) hz,
     fun h ↦ (Submodule.eq_bot_iff _).mpr fun z hz ↦ by
      have hc : (G.firstHomologyEquivCycleLattice hO ⟨z, hz⟩) = 0 := by
        apply Subtype.ext; exact (Submodule.eq_bot_iff _).mp h _ (SetLike.coe_mem _)
      simpa using congrArg (fun x ↦ ((G.firstHomologyEquivCycleLattice hO).symm x).val) hc⟩
  rw [hbot_iff]
  constructor
  · intro hlat
    obtain ⟨F, hF⟩ := G.toSerreGraph.exists_spanningForest O'
    have hFO : O' ⊆ F := by
      intro d hdO
      by_contra hdF
      let e : ↥(O' \ F) := ⟨d, hdO, hdF⟩
      have hmem : ((hF.cycleBasis ℤ e).val) ∈ G.toSerreGraph.cycleLattice O' := by
        rw [cycleLattice_eq_ker]; exact (hF.cycleBasis ℤ e).property
      rw [hlat, Submodule.mem_bot] at hmem
      have hcoord : (hF.cycleBasis ℤ e).val ⟨e.val, e.property.1⟩ = 1 := by
        rw [hF.cycleBasis_apply_chord (R := ℤ) e e, Finsupp.single_eq_same]
      rw [hmem, zero_apply] at hcoord
      exact one_ne_zero hcoord.symm
    have heq : F = O' := Set.Subset.antisymm hF.subset hFO
    have hacycF : (G.toSerreGraph.supportGraph F).IsAcyclic := hF.isAcyclic
    rwa [← hsupp, ← heq]
  · intro hAcyc
    have hinj : Function.Injective (G.toSerreGraph.incidenceBoundary O' ℤ) := by
      refine TauCeti.SerreGraph.incidenceBoundary_injective_of_isAcyclic
        (fun d _ ↦ d.fst_ne_snd) ?_ (by rwa [hsupp])
      intro d₁ hd₁ d₂ hd₂ hedge
      rcases dart_edge_eq_iff d₁ d₂ |>.mp hedge with h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hd₁) (dart_rev_notMem hO hd₂)
    rw [cycleLattice_eq_ker, LinearMap.ker_eq_bot.mpr hinj]

end FirstHomologySection

/-! ### 3. Walk 1-Chains, Closed Walks, and Spanning-Forest Cycle Bases -/

section WalkChains

variable {V : Type*} {G : SimpleGraph V}

/-- Cellular `1`-chain `Walk.toChainOne p ∈ G.ChainOne` along a walk `p : G.Walk u v`. -/
noncomputable def Walk.toChainOne : ∀ {u v : V}, G.Walk u v → G.ChainOne
  | _, _, .nil => 0
  | _, _, .cons h p => G.orientedEdgeOfAdj h + p.toChainOne

@[simp, grind =]
theorem Walk.toChainOne_nil (u : V) : (Walk.nil : G.Walk u u).toChainOne = 0 := rfl

@[simp, grind =]
theorem Walk.toChainOne_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (Walk.cons h p).toChainOne = G.orientedEdgeOfAdj h + p.toChainOne := rfl

@[simp, grind =]
theorem Walk.toChainOne_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toChainOne = p.toChainOne + q.toChainOne := by
  induction p with | nil => simp | cons h p' ih => simp [ih, add_assoc]

@[simp, grind =]
theorem Walk.toChainOne_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.toChainOne = -p.toChainOne := by
  induction p with
  | nil => simp
  | cons h p' ih =>
    rw [Walk.reverse_cons, Walk.toChainOne_append, ih]
    simp only [Walk.toChainOne_cons, Walk.toChainOne_nil, add_zero]
    rw [G.orientedEdgeOfAdj_symm h]
    abel

@[simp]
theorem Walk.toChainOne_copy {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).toChainOne = p.toChainOne := by subst hu hv; rfl

/-- Expression of `p.toChainOne` as the list sum of `G.orientedEdge` along `p.darts`. -/
theorem Walk.toChainOne_eq_sum_darts {u v : V} (p : G.Walk u v) :
    p.toChainOne = (p.darts.map G.orientedEdge).sum := by
  induction p <;> simp [Walk.darts_cons, orientedEdgeOfAdj_def, *]

@[simp, grind =]
theorem chainBoundary_toChainOne {u v : V} (p : G.Walk u v) :
    G.chainBoundary p.toChainOne = Finsupp.single v 1 - Finsupp.single u 1 := by
  induction p with
  | nil => simp
  | cons h q ih => rw [Walk.toChainOne_cons, map_add, chainBoundary_orientedEdgeOfAdj, ih]; abel

/-- Every closed walk has zero cellular boundary and lies in `G.FirstHomology`. -/
theorem Walk.toChainOne_mem_firstHomology {u : V} (p : G.Walk u u) :
    p.toChainOne ∈ G.FirstHomology := by
  rw [mem_firstHomology_iff, chainBoundary_toChainOne, sub_self]

/-- Homology class `[p] ∈ G.FirstHomology` of a closed walk `p : G.Walk u u`. -/
noncomputable def Walk.toFirstHomology {u : V} (p : G.Walk u u) : G.FirstHomology :=
  ⟨p.toChainOne, p.toChainOne_mem_firstHomology⟩

@[simp, grind =]
theorem Walk.coe_toFirstHomology {u : V} (p : G.Walk u u) :
    (p.toFirstHomology : G.ChainOne) = p.toChainOne := rfl

@[simp]
theorem Walk.toFirstHomology_nil (u : V) :
    (Walk.nil : G.Walk u u).toFirstHomology = 0 := by ext; simp

@[simp]
theorem Walk.toFirstHomology_append {u : V} (p q : G.Walk u u) :
    (p.append q).toFirstHomology = p.toFirstHomology + q.toFirstHomology := by ext; simp

@[simp]
theorem Walk.toFirstHomology_reverse {u : V} (p : G.Walk u u) :
    p.reverse.toFirstHomology = -p.toFirstHomology := by ext; simp

/-- Cyclic rotation of a closed walk preserves its homology class in `G.FirstHomology`. -/
@[simp]
theorem Walk.toFirstHomology_rotate [DecidableEq V] {u v : V}
    (c : G.Walk v v) (hu : u ∈ c.support) :
    (c.rotate u hu).toFirstHomology = c.toFirstHomology := by
  apply Subtype.ext
  rw [Walk.coe_toFirstHomology, Walk.coe_toFirstHomology, Walk.rotate, Walk.toChainOne_append,
    add_comm, ← Walk.toChainOne_append, c.take_spec hu]

/-- Concatenating `p₁` with `p₂.reverse` yields `p₁.toChainOne - p₂.toChainOne`. -/
theorem Walk.coe_toFirstHomology_append_reverse {u v : V} (p₁ p₂ : G.Walk u v) :
    ((p₁.append p₂.reverse).toFirstHomology : G.ChainOne) = p₁.toChainOne - p₂.toChainOne := by
  simp [sub_eq_add_neg]

private lemma chainOneEquivFinsupp_toChainOne_of_not_mem_darts {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) {u v : V} (p : G.Walk u v) {d : O}
    (hd1 : d.val ∉ p.darts) (hd2 : d.val.symm ∉ p.darts) :
    G.chainOneEquivFinsupp hO p.toChainOne d = 0 := by
  classical
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    have hne1 : (⟨(x, y), hxy⟩ : G.Dart) ≠ d.val := fun h ↦ hd1 (by simp [Walk.darts_cons, h])
    have hne2 : (⟨(x, y), hxy⟩ : G.Dart) ≠ d.val.symm := fun h ↦
      hd2 (by simp [Walk.darts_cons, h])
    have hq1 : d.val ∉ q.darts := fun h ↦ hd1 (by simp [Walk.darts_cons, h])
    have hq2 : d.val.symm ∉ q.darts := fun h ↦ hd2 (by simp [Walk.darts_cons, h])
    rw [Walk.toChainOne_cons, map_add, add_apply, ih hq1 hq2, add_zero,
      orientedEdgeOfAdj_def]
    by_cases hmem : (⟨(x, y), hxy⟩ : G.Dart) ∈ O
    · rw [chainOneEquivFinsupp_orientedEdge_of_mem hO hmem, Finsupp.single_apply]
      split_ifs with heq
      · exact absurd (congrArg Subtype.val heq).symm hne1
      · rfl
    · rw [chainOneEquivFinsupp_orientedEdge_of_notMem hO hmem, neg_apply,
        Finsupp.single_apply]
      split_ifs with heq
      · exact absurd (by have := congrArg Subtype.val heq; rw [this, Dart.symm_symm]) hne2
      · simp

/-- Every simple cycle walk has nonzero homology class in `G.FirstHomology`. -/
theorem Walk.IsCycle.toFirstHomology_ne_zero {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) : p.toFirstHomology ≠ 0 := by
  classical
  cases hpeq : p with
  | nil => exact absurd hpeq hp.ne_nil
  | @cons _ v _ huv q =>
    have htrail := (hpeq ▸ hp).isTrail
    rw [Walk.isTrail_cons] at htrail
    have hnot_mem : ∀ d' ∈ q.darts, d'.edge ≠ s(u, v) := fun d' hd' heq ↦
      htrail.2 (heq ▸ Walk.edge_mem_edges_of_mem_darts hd')
    obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
    let d₀ : G.Dart := ⟨(u, v), huv⟩
    have hd1 : d₀ ∉ q.darts := fun h ↦ hnot_mem d₀ h rfl
    have hd2 : d₀.symm ∉ q.darts := fun h ↦ hnot_mem d₀.symm h (Dart.edge_symm d₀)
    intro hzero
    have hval := congrArg (fun z : G.FirstHomology ↦ G.chainOneEquivFinsupp hO z.val) hzero
    simp only [ZeroMemClass.coe_zero, map_zero, Walk.coe_toFirstHomology,
      Walk.toChainOne_cons, map_add] at hval
    by_cases hmem : d₀ ∈ O
    · have hpt := congrArg (fun f : O →₀ ℤ ↦ f ⟨d₀, hmem⟩) hval
      rw [add_apply, zero_apply,
        chainOneEquivFinsupp_toChainOne_of_not_mem_darts hO q hd1 hd2, add_zero,
        orientedEdgeOfAdj_def, chainOneEquivFinsupp_orientedEdge_of_mem hO hmem,
        Finsupp.single_eq_same] at hpt
      exact one_ne_zero hpt
    · have hmem' : d₀.symm ∈ O := (dart_mem_rev_iff hO d₀).mpr hmem
      have hpt := congrArg (fun f : O →₀ ℤ ↦ f ⟨d₀.symm, hmem'⟩) hval
      rw [add_apply, zero_apply,
        chainOneEquivFinsupp_toChainOne_of_not_mem_darts hO q (by simpa using hd2)
          (by simpa using hd1),
        add_zero, orientedEdgeOfAdj_def, chainOneEquivFinsupp_orientedEdge_of_notMem hO hmem,
        neg_apply, Finsupp.single_eq_same] at hpt
      exact neg_ne_zero.mpr one_ne_zero hpt

end WalkChains

section SpanningForestBasis

variable {V : Type*}

/-- In an acyclic simple graph `T`, any two `T`-reachable vertices are joined by a unique simple
path. -/
theorem IsAcyclic.existsUnique_isPath {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (hreach : T.Reachable u v) : ∃! q : T.Walk u v, q.IsPath := by
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  exact ⟨q, hq, fun q' hq' ↦
    congrArg Subtype.val ((hT.subsingleton_path u v).elim ⟨q', hq'⟩ ⟨q, hq⟩)⟩

/-- Canonical unique path in an acyclic graph `T` between two `T`-reachable vertices. -/
noncomputable def IsAcyclic.uniquePath {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (hreach : T.Reachable u v) : T.Walk u v :=
  (hT.existsUnique_isPath hreach).choose

theorem IsAcyclic.uniquePath_isPath {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    (hreach : T.Reachable u v) : (hT.uniquePath hreach).IsPath :=
  (hT.existsUnique_isPath hreach).choose_spec.1

theorem IsAcyclic.uniquePath_eq_of_isPath {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V}
    {q : T.Walk u v} (hq : q.IsPath) : hT.uniquePath q.reachable = q :=
  ((hT.existsUnique_isPath q.reachable).choose_spec.2 q hq).symm

/-- Fundamental circuit walk in `G` associated to a dart `d : G.Dart` and spanning forest `T ≤ G`.
-/
noncomputable def fundamentalCircuit {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (d : G.Dart) : G.Walk d.fst d.fst :=
  Walk.cons d.adj ((hT.uniquePath (hreach ▸ d.adj.symm.reachable)).map (Hom.ofLE hTG))

theorem fundamentalCircuit_def {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (d : G.Dart) :
    fundamentalCircuit hTG hT hreach d =
      Walk.cons d.adj ((hT.uniquePath (hreach ▸ d.adj.symm.reachable)).map (Hom.ofLE hTG)) := rfl

/-- For any non-forest dart `d` (`¬ T.Adj d.fst d.snd`), `fundamentalCircuit hTG hT hreach d` is a
simple cycle in `G`. -/
theorem fundamentalCircuit_isCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) {d : G.Dart} (hd : ¬ T.Adj d.fst d.snd) :
    (fundamentalCircuit hTG hT hreach d).IsCycle := by
  let q := hT.uniquePath (hreach ▸ d.adj.symm.reachable)
  have hq : (q.map (Hom.ofLE hTG)).IsPath := (hT.uniquePath_isPath _).map Function.injective_id
  rw [fundamentalCircuit_def, Walk.cons_isCycle_iff]
  refine ⟨hq, fun hmem ↦ hd ?_⟩
  rw [Walk.edges_map, Hom.coe_ofLE, Sym2.map_id, List.map_id] at hmem
  exact T.mem_edgeSet.mp (q.edges_subset_edgeSet hmem)

/-- Homology class `[fundamentalCircuit hTG hT hreach d] ∈ G.FirstHomology`. -/
noncomputable def fundamentalCircuitClass {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (d : G.Dart) : G.FirstHomology :=
  (fundamentalCircuit hTG hT hreach d).toFirstHomology

theorem fundamentalCircuitClass_def {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (d : G.Dart) :
    fundamentalCircuitClass hTG hT hreach d =
      (fundamentalCircuit hTG hT hreach d).toFirstHomology := rfl

/-- For any forest dart `d` (`T.Adj d.fst d.snd`), `fundamentalCircuitClass hTG hT hreach d = 0`. -/
theorem fundamentalCircuitClass_eq_zero_of_adj {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsAcyclic) (hreach : T.Reachable = G.Reachable) {d : G.Dart}
    (hd : T.Adj d.fst d.snd) :
    fundamentalCircuitClass hTG hT hreach d = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, fundamentalCircuitClass_def, Walk.coe_toFirstHomology,
    fundamentalCircuit_def, Walk.toChainOne_cons]
  rw [hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hd.symm)]
  simp [orientedEdgeOfAdj_def]

private lemma chainOneEquivFinsupp_map_walk_tree_chord {G T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) {u v : V} (q : T.Walk u v)
    {f : O} (hf : ¬ T.Adj f.val.fst f.val.snd) :
    G.chainOneEquivFinsupp hO (q.map (Hom.ofLE hTG)).toChainOne f = 0 := by
  classical
  induction q with
  | nil => simp
  | @cons a b c hab _ ih =>
    simp only [Walk.map_cons, Hom.coe_ofLE, id_eq, Walk.toChainOne_cons, map_add,
      add_apply, ih, add_zero, orientedEdgeOfAdj_def]
    by_cases hmem : (⟨(a, b), hTG hab⟩ : G.Dart) ∈ O
    · rw [chainOneEquivFinsupp_orientedEdge_of_mem hO hmem, Finsupp.single_apply]
      split_ifs with heq
      · rcases heq with rfl; exact absurd hab hf
      · rfl
    · rw [chainOneEquivFinsupp_orientedEdge_of_notMem hO hmem, neg_apply,
        Finsupp.single_apply]
      split_ifs with heq
      · exfalso; apply hf
        have hfst : f.val.fst = b := by rw [heq]; rfl
        have hsnd : f.val.snd = a := by rw [heq]; rfl
        rw [hfst, hsnd]; exact hab.symm
      · simp

/-- **Spanning-forest fundamental cycle basis**: the fundamental circuit classes indexed by
oriented chords `{d : O // ¬ T.Adj d.1.fst d.1.snd}` form a `ℤ`-module basis of
`G.FirstHomology`. -/
noncomputable def spanningForestBasis {G T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) :
    Module.Basis {d : O // ¬ T.Adj d.val.fst d.val.snd} ℤ G.FirstHomology :=
  let F : Set G.toSerreGraph.E := {d : G.Dart | d ∈ O ∧ T.Adj d.fst d.snd}
  have hrev : ∀ d : G.Dart, d ∉ O → d.symm ∈ O := fun d hd ↦
    (TauCeti.SerreGraph.IsOrientation.mem_rev_iff (Γ := G.toSerreGraph) hO d).mpr hd
  have hnot : ∀ d : G.Dart, d ∈ O → d.symm ∉ O := fun d hd ↦
    TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem (Γ := G.toSerreGraph) hO d hd
  have hsuppF : G.toSerreGraph.supportGraph F = T := by
    ext x y
    rw [TauCeti.SerreGraph.supportGraph_adj G.toSerreGraph F x y]
    constructor
    · rintro ⟨-, ⟨d, hd, rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩⟩ <;> [exact hd.2; exact hd.2.symm]
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      let d : G.Dart := ⟨(x, y), hTG hadj⟩
      by_cases hd : d ∈ O
      · exact Or.inl ⟨d, ⟨hd, hadj⟩, rfl, rfl⟩
      · exact Or.inr ⟨d.symm, ⟨hrev d hd, hadj.symm⟩, rfl, rfl⟩
  have hsuppO : G.toSerreGraph.supportGraph O = G := by
    ext x y
    rw [TauCeti.SerreGraph.supportGraph_adj G.toSerreGraph O x y]
    constructor
    · rintro ⟨-, ⟨d, _, rfl, rfl⟩ | ⟨d, _, rfl, rfl⟩⟩ <;> [exact d.adj; exact d.adj.symm]
    · intro hadj
      refine ⟨hadj.ne, ?_⟩
      let d : G.Dart := ⟨(x, y), hadj⟩
      by_cases hd : d ∈ O
      · exact Or.inl ⟨d, hd, rfl, rfl⟩
      · exact Or.inr ⟨d.symm, hrev d hd, rfl, rfl⟩
  have hF : G.toSerreGraph.IsSpanningForest O F :=
    { subset := fun _ h ↦ h.1
      src_ne_tgt := fun d _ ↦ d.fst_ne_snd
      endpoints_injOn := fun d₁ hd₁ d₂ hd₂ hedge ↦ by
        rcases dart_edge_eq_iff d₁ d₂ |>.mp hedge with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hd₁.1) (hnot d₂ hd₂.1)
      isAcyclic := by rwa [hsuppF]
      reachable_eq := by rw [hsuppF, hsuppO]; exact hreach }
  let eChord : ↥((O : Set G.toSerreGraph.E) \ F) ≃ {d : O // ¬ T.Adj d.val.fst d.val.snd} :=
    { toFun := fun c ↦ ⟨⟨c.val, c.property.1⟩, fun h ↦ c.property.2 ⟨c.property.1, h⟩⟩
      invFun := fun c ↦ ⟨c.val.val, c.val.property, fun h ↦ c.property h.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  Module.Basis.ofRepr
    (((G.firstHomologyEquivCycleLattice hO).trans
      (LinearEquiv.ofEq _ _ TauCeti.SerreGraph.cycleLattice_def)).trans
        ((hF.cycleEquiv ℤ).trans (Finsupp.domLCongr eChord)))

/-- Explicit coordinate formula for `spanningForestBasis`: the `c`-coordinate of `z` is
`G.chainOneEquivFinsupp hO z.1 c.1`. -/
@[simp]
theorem spanningForestBasis_repr {G T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (z : G.FirstHomology)
    (c : {d : O // ¬ T.Adj d.val.fst d.val.snd}) :
    (spanningForestBasis hO hTG hT hreach).repr z c = G.chainOneEquivFinsupp hO z.val c.val := by
  dsimp only [spanningForestBasis]
  exact TauCeti.SerreGraph.IsSpanningForest.cycleEquiv_apply _ _ _

/-- Subtype-constructor form of `SimpleGraph.spanningForestBasis_repr`. -/
theorem spanningForestBasis_repr_mk {G T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (z : G.FirstHomology) (d : O)
    (hd : ¬ T.Adj d.val.fst d.val.snd) :
    (spanningForestBasis hO hTG hT hreach).repr z ⟨d, hd⟩ = G.chainOneEquivFinsupp hO z.val d :=
  spanningForestBasis_repr hO hTG hT hreach z ⟨d, hd⟩

/-- Evaluating `spanningForestBasis` on an oriented chord `c` yields `fundamentalCircuitClass`. -/
@[simp]
theorem spanningForestBasis_apply {G T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (c : {d : O // ¬ T.Adj d.val.fst d.val.snd}) :
    spanningForestBasis hO hTG hT hreach c = fundamentalCircuitClass hTG hT hreach c.val := by
  classical
  apply (spanningForestBasis hO hTG hT hreach).repr.injective
  ext c'
  rw [Module.Basis.repr_self, spanningForestBasis_repr, fundamentalCircuitClass_def,
    Walk.coe_toFirstHomology, fundamentalCircuit_def, Walk.toChainOne_cons, map_add,
    add_apply, chainOneEquivFinsupp_map_walk_tree_chord hO hTG _ c'.property, add_zero,
    orientedEdgeOfAdj_def]
  have hd_eq : (⟨(c.val.val.fst, c.val.val.snd), c.val.val.adj⟩ : G.Dart) = c.val.val := rfl
  rw [hd_eq, chainOneEquivFinsupp_orientedEdge_of_mem hO c.val.property, Finsupp.single_apply,
    Finsupp.single_apply]
  congr 1
  simp [Subtype.ext_iff]

/-- `G.FirstHomology` is spanned over `ℤ` by the homology classes of simple cycles. -/
theorem span_isCycle_toFirstHomology (G : SimpleGraph V) :
    Submodule.span ℤ
      {z : G.FirstHomology | ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.toFirstHomology = z} =
      ⊤ := by
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  let b := spanningForestBasis hO hTG hT hreach
  refine le_antisymm le_top ?_
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  rw [spanningForestBasis_apply]
  exact Submodule.subset_span
    ⟨c.val.val.fst, fundamentalCircuit hTG hT hreach c.val.val,
      fundamentalCircuit_isCycle hTG hT hreach c.property, rfl⟩

end SpanningForestBasis

/-! ### 4. Multiplicative 1-Cocycles, Holonomy Characters, and Coboundaries -/

section OneCocycleDefs

variable {V : Type*}

/-- Multiplicative `1`-cocycle on `G` with values in a commutative group `Γ`. -/
@[ext]
structure OneCocycle (G : SimpleGraph V) (Γ : Type*) [CommGroup Γ] where
  /-- The underlying map on darts. -/
  toFun : G.Dart → Γ
  /-- Reversing a dart inverts the cocycle value. -/
  map_symm' : ∀ d : G.Dart, toFun d.symm = (toFun d)⁻¹

instance instCoeFunOneCocycle (G : SimpleGraph V) (Γ : Type*) [CommGroup Γ] :
    CoeFun (G.OneCocycle Γ) (fun _ ↦ G.Dart → Γ) := ⟨OneCocycle.toFun⟩

/-- Pointwise commutative group structure on `G.OneCocycle Γ`. -/
instance instCommGroupOneCocycle (G : SimpleGraph V) (Γ : Type*) [CommGroup Γ] :
    CommGroup (G.OneCocycle Γ) where
  mul w₁ w₂ := ⟨fun d ↦ w₁ d * w₂ d, fun d ↦ by simp [w₁.map_symm', w₂.map_symm', mul_comm]⟩
  mul_assoc w₁ w₂ w₃ := by ext d; exact mul_assoc _ _ _
  one := ⟨fun _ ↦ 1, fun _ ↦ inv_one.symm⟩
  one_mul w := by ext d; exact one_mul _
  mul_one w := by ext d; exact mul_one _
  inv w := ⟨fun d ↦ (w d)⁻¹, fun d ↦ by simp [w.map_symm']⟩
  inv_mul_cancel w := by ext d; exact inv_mul_cancel _
  mul_comm w₁ w₂ := by ext d; exact mul_comm _ _

section OneCocycleAPI

variable {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]

@[simp, grind =]
theorem OneCocycle.map_symm (w : G.OneCocycle Γ) (d : G.Dart) : w d.symm = (w d)⁻¹ :=
  w.map_symm' d

@[simp, grind =]
theorem OneCocycle.one_apply (d : G.Dart) : (1 : G.OneCocycle Γ) d = 1 := rfl

@[simp, grind =]
theorem OneCocycle.mul_apply (w₁ w₂ : G.OneCocycle Γ) (d : G.Dart) :
    (w₁ * w₂) d = w₁ d * w₂ d := rfl

@[simp, grind =]
theorem OneCocycle.inv_apply (w : G.OneCocycle Γ) (d : G.Dart) : (w⁻¹) d = (w d)⁻¹ := rfl

@[simp, grind =]
theorem OneCocycle.div_apply (w₁ w₂ : G.OneCocycle Γ) (d : G.Dart) :
    (w₁ / w₂) d = w₁ d / w₂ d := by rw [div_eq_mul_inv, div_eq_mul_inv]; rfl

@[simp, grind =]
theorem OneCocycle.pow_apply (w : G.OneCocycle Γ) (n : ℕ) (d : G.Dart) :
    (w ^ n) d = w d ^ n := by induction n <;> simp [pow_succ, *]

@[simp, grind =]
theorem OneCocycle.zpow_apply (w : G.OneCocycle Γ) (n : ℤ) (d : G.Dart) :
    (w ^ n) d = w d ^ n := by cases n <;> simp [zpow_negSucc]

/-- Walk holonomy product `w.walkProd p ∈ Γ` of `w : G.OneCocycle Γ` along `p : G.Walk u v`. -/
def OneCocycle.walkProd (w : G.OneCocycle Γ) : ∀ {u v : V}, G.Walk u v → Γ
  | _, _, .nil => 1
  | _, _, .cons h p => w ⟨(_, _), h⟩ * w.walkProd p

@[simp, grind =]
theorem OneCocycle.walkProd_nil (w : G.OneCocycle Γ) (u : V) :
    w.walkProd (Walk.nil : G.Walk u u) = 1 := rfl

@[simp, grind =]
theorem OneCocycle.walkProd_cons (w : G.OneCocycle Γ) {u v x : V} (h : G.Adj u v)
    (p : G.Walk v x) : w.walkProd (Walk.cons h p) = w ⟨(u, v), h⟩ * w.walkProd p := rfl

@[simp, grind =]
theorem OneCocycle.walkProd_append (w : G.OneCocycle Γ) {u v x : V} (p : G.Walk u v)
    (q : G.Walk v x) : w.walkProd (p.append q) = w.walkProd p * w.walkProd q := by
  induction p <;> simp [mul_assoc, *]

@[simp, grind =]
theorem OneCocycle.walkProd_reverse (w : G.OneCocycle Γ) {u v : V} (p : G.Walk u v) :
    w.walkProd p.reverse = (w.walkProd p)⁻¹ := by
  induction p with
  | nil => simp
  | cons h p' ih =>
    rw [Walk.reverse_cons, walkProd_append, ih, walkProd_cons, walkProd_nil, walkProd_cons,
      mul_one, show (⟨(_, _), h.symm⟩ : G.Dart) = (⟨(_, _), h⟩ : G.Dart).symm from rfl,
      map_symm, mul_inv_rev, mul_comm]

@[simp]
theorem OneCocycle.walkProd_copy (w : G.OneCocycle Γ) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : w.walkProd (p.copy hu hv) = w.walkProd p := by
  subst hu hv; rfl

@[simp]
theorem OneCocycle.walkProd_one {u v : V} (p : G.Walk u v) :
    (1 : G.OneCocycle Γ).walkProd p = 1 := by induction p <;> simp [*]

@[simp]
theorem OneCocycle.walkProd_mul (w₁ w₂ : G.OneCocycle Γ) {u v : V} (p : G.Walk u v) :
    (w₁ * w₂).walkProd p = w₁.walkProd p * w₂.walkProd p := by
  induction p with | nil => simp | cons h q ih => simp [ih, mul_mul_mul_comm]

@[simp]
theorem OneCocycle.walkProd_inv (w : G.OneCocycle Γ) {u v : V} (p : G.Walk u v) :
    (w⁻¹).walkProd p = (w.walkProd p)⁻¹ := by induction p <;> simp [mul_comm, *]

@[simp]
theorem OneCocycle.walkProd_pow (w : G.OneCocycle Γ) (n : ℕ) {u v : V} (p : G.Walk u v) :
    (w ^ n).walkProd p = w.walkProd p ^ n := by induction p <;> simp [mul_pow, *]

@[simp]
theorem OneCocycle.walkProd_zpow (w : G.OneCocycle Γ) (n : ℤ) {u v : V} (p : G.Walk u v) :
    (w ^ n).walkProd p = w.walkProd p ^ n := by induction p <;> simp [mul_zpow, *]

/-- Expression of `w.walkProd p` as the list product of `w` over `p.darts`. -/
theorem OneCocycle.walkProd_eq_prod_darts (w : G.OneCocycle Γ) {u v : V} (p : G.Walk u v) :
    w.walkProd p = (p.darts.map w).prod := by induction p <;> simp [Walk.darts_cons, *]

end OneCocycleAPI

end OneCocycleDefs

section HolonomyAndExactness

variable {V : Type*}

/-- Homology character `Multiplicative G.FirstHomology →* Γ` induced by `w : G.OneCocycle Γ`. -/
noncomputable def OneCocycle.toHomologyChar {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]
    (w : G.OneCocycle Γ) : Multiplicative G.FirstHomology →* Γ :=
  (ChainOne.liftMul w w.map_symm).comp G.FirstHomology.subtype.toAddMonoidHom.toMultiplicative

theorem OneCocycle.toHomologyChar_def {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]
    (w : G.OneCocycle Γ) :
    w.toHomologyChar =
      (ChainOne.liftMul w w.map_symm).comp
        G.FirstHomology.subtype.toAddMonoidHom.toMultiplicative := rfl

/-- Group homomorphism sending `w : G.OneCocycle Γ` to `w.toHomologyChar`. -/
noncomputable def OneCocycle.toHomologyCharHom (G : SimpleGraph V) (Γ : Type*) [CommGroup Γ] :
    G.OneCocycle Γ →* (Multiplicative G.FirstHomology →* Γ) where
  toFun := OneCocycle.toHomologyChar
  map_one' := by
    apply MonoidHom.ext; intro z
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z
    have h1 : ChainOne.liftMul (1 : G.OneCocycle Γ) (1 : G.OneCocycle Γ).map_symm = 1 :=
      ChainOne.monoidHom_ext fun d ↦ by simp
    change ChainOne.liftMul (1 : G.OneCocycle Γ) (1 : G.OneCocycle Γ).map_symm
      (Multiplicative.ofAdd z.val) = 1
    simp [h1]
  map_mul' w₁ w₂ := by
    apply MonoidHom.ext; intro z
    obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z
    have hmul :
        ChainOne.liftMul (w₁ * w₂) (w₁ * w₂).map_symm =
          ChainOne.liftMul w₁ w₁.map_symm * ChainOne.liftMul w₂ w₂.map_symm :=
      ChainOne.monoidHom_ext fun d ↦ by simp
    change ChainOne.liftMul (w₁ * w₂) (w₁ * w₂).map_symm (Multiplicative.ofAdd z.val) =
      ChainOne.liftMul w₁ w₁.map_symm (Multiplicative.ofAdd z.val) *
        ChainOne.liftMul w₂ w₂.map_symm (Multiplicative.ofAdd z.val)
    rw [hmul, MonoidHom.mul_apply]

/-- `1`-coboundary of a vertex function `f : V → Γ`, given by `d ↦ f d.snd * (f d.fst)⁻¹`. -/
def OneCocycle.coboundary (G : SimpleGraph V) {Γ : Type*} [CommGroup Γ] (f : V → Γ) :
    G.OneCocycle Γ where
  toFun d := f d.snd * (f d.fst)⁻¹
  map_symm' d := by simp

section HolonomyAPI

variable {G : SimpleGraph V} {Γ : Type*} [CommGroup Γ]

private lemma liftMul_ofAdd_toChainOne (w : G.OneCocycle Γ) {u v : V} (p : G.Walk u v) :
    ChainOne.liftMul w w.map_symm (Multiplicative.ofAdd p.toChainOne) = w.walkProd p := by
  induction p with
  | nil => simp [ofAdd_zero]
  | cons h q ih =>
    rw [Walk.toChainOne_cons, ofAdd_add, map_mul, ih, orientedEdgeOfAdj_def,
      ChainOne.liftMul_ofAdd_orientedEdge, OneCocycle.walkProd_cons]

@[simp, grind =]
theorem OneCocycle.toHomologyChar_ofAdd_toFirstHomology (w : G.OneCocycle Γ) {u : V}
    (p : G.Walk u u) :
    w.toHomologyChar (Multiplicative.ofAdd p.toFirstHomology) = w.walkProd p :=
  liftMul_ofAdd_toChainOne w p

@[simp]
theorem OneCocycle.toHomologyChar_one : (1 : G.OneCocycle Γ).toHomologyChar = 1 :=
  (OneCocycle.toHomologyCharHom G Γ).map_one

@[simp]
theorem OneCocycle.toHomologyChar_mul (w₁ w₂ : G.OneCocycle Γ) :
    (w₁ * w₂).toHomologyChar = w₁.toHomologyChar * w₂.toHomologyChar :=
  (OneCocycle.toHomologyCharHom G Γ).map_mul w₁ w₂

@[simp]
theorem OneCocycle.toHomologyChar_inv (w : G.OneCocycle Γ) :
    (w⁻¹).toHomologyChar = (w.toHomologyChar)⁻¹ :=
  (OneCocycle.toHomologyCharHom G Γ).map_inv w

@[simp]
theorem OneCocycle.toHomologyChar_pow (w : G.OneCocycle Γ) (n : ℕ) :
    (w ^ n).toHomologyChar = w.toHomologyChar ^ n :=
  (OneCocycle.toHomologyCharHom G Γ).map_pow w n

@[simp]
theorem OneCocycle.toHomologyChar_zpow (w : G.OneCocycle Γ) (n : ℤ) :
    (w ^ n).toHomologyChar = w.toHomologyChar ^ n :=
  (OneCocycle.toHomologyCharHom G Γ).map_zpow w n

private lemma homologyChar_eq_of_eqOn_span {S : Set G.FirstHomology}
    (hS : Submodule.span ℤ S = ⊤) {χ₁ χ₂ : Multiplicative G.FirstHomology →* Γ}
    (h : ∀ z ∈ S, χ₁ (Multiplicative.ofAdd z) = χ₂ (Multiplicative.ofAdd z)) : χ₁ = χ₂ := by
  apply MonoidHom.ext; intro z
  obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective z
  have hz : z ∈ Submodule.span ℤ S := by rw [hS]; trivial
  refine Submodule.span_induction
    (p := fun z _ ↦ χ₁ (Multiplicative.ofAdd z) = χ₂ (Multiplicative.ofAdd z))
    (fun y hy ↦ h y hy) (by simp [ofAdd_zero])
    (fun x y _ _ hx hy ↦ by rw [ofAdd_add, map_mul, map_mul, hx, hy])
    (fun a x _ hx ↦ by
      change χ₁ (Multiplicative.ofAdd (a • x)) = χ₂ (Multiplicative.ofAdd (a • x))
      rw [ofAdd_zsmul, map_zpow, map_zpow, hx]) hz

/-- **Circuit determination of homology characters**: two characters agree iff they agree on every
simple cycle class `Multiplicative.ofAdd p.toFirstHomology`. -/
theorem homologyChar_eq_iff_forall_isCycle {χ₁ χ₂ : Multiplicative G.FirstHomology →* Γ} :
    χ₁ = χ₂ ↔
      ∀ (u : V) (p : G.Walk u u), p.IsCycle →
        χ₁ (Multiplicative.ofAdd p.toFirstHomology) =
        χ₂ (Multiplicative.ofAdd p.toFirstHomology) :=
  ⟨fun h _ _ _ ↦ h ▸ rfl, fun h ↦ homologyChar_eq_of_eqOn_span G.span_isCycle_toFirstHomology
    (by rintro _ ⟨u, p, hp, rfl⟩; exact h u p hp)⟩

/-- Explicit `1`-cocycle realizing `χ : Multiplicative G.FirstHomology →* Γ` relative to an
orientation `O` and a spanning forest `T ≤ G`. -/
noncomputable def OneCocycle.ofHomologyChar {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ) :
    G.OneCocycle Γ where
  toFun d := by
    classical
    exact if T.Adj d.fst d.snd then 1
      else if d ∈ O then χ (Multiplicative.ofAdd (fundamentalCircuitClass hTG hT hreach d))
      else (χ (Multiplicative.ofAdd (fundamentalCircuitClass hTG hT hreach d.symm)))⁻¹
  map_symm' d := by
    classical
    by_cases hTadj : T.Adj d.fst d.snd
    · simp [hTadj, hTadj.symm]
    · have hTadj' : ¬ T.Adj d.snd d.fst := fun h ↦ hTadj h.symm
      by_cases hdO : d ∈ O
      · have hdO' : d.symm ∉ O :=
          TauCeti.SerreGraph.IsOrientation.rev_notMem_of_mem (Γ := G.toSerreGraph) hO d hdO
        simp [hTadj, hTadj', hdO, hdO']
      · have hdO' : d.symm ∈ O :=
          (TauCeti.SerreGraph.IsOrientation.mem_rev_iff (Γ := G.toSerreGraph) hO d).mpr hdO
        simp [hTadj, hTadj', hdO, hdO']

@[simp]
theorem OneCocycle.ofHomologyChar_apply_of_adj {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ)
    {d : G.Dart} (hd : T.Adj d.fst d.snd) :
    OneCocycle.ofHomologyChar hO hTG hT hreach χ d = 1 := by
  classical dsimp only [OneCocycle.ofHomologyChar]; simp [hd]

@[simp]
theorem OneCocycle.ofHomologyChar_apply_of_mem {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ)
    {d : G.Dart} (hdT : ¬ T.Adj d.fst d.snd) (hdO : d ∈ O) :
    OneCocycle.ofHomologyChar hO hTG hT hreach χ d =
      χ (Multiplicative.ofAdd (fundamentalCircuitClass hTG hT hreach d)) := by
  classical dsimp only [OneCocycle.ofHomologyChar]; simp [hdT, hdO]

@[simp]
theorem OneCocycle.ofHomologyChar_apply_of_notMem {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ)
    {d : G.Dart} (hdT : ¬ T.Adj d.fst d.snd) (hdO : d ∉ O) :
    OneCocycle.ofHomologyChar hO hTG hT hreach χ d =
      (χ (Multiplicative.ofAdd (fundamentalCircuitClass hTG hT hreach d.symm)))⁻¹ := by
  classical dsimp only [OneCocycle.ofHomologyChar]; simp [hdT, hdO]

private lemma walkProd_ofHomologyChar_map_tree {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ)
    {u v : V} (q : T.Walk u v) :
    (OneCocycle.ofHomologyChar hO hTG hT hreach χ).walkProd (q.map (Hom.ofLE hTG)) = 1 := by
  induction q with
  | nil => simp
  | cons hab _ ih =>
    rw [Walk.map_cons, OneCocycle.walkProd_cons, ih, mul_one,
      OneCocycle.ofHomologyChar_apply_of_adj hO hTG hT hreach χ hab]

/-- Every homology character `χ : Multiplicative G.FirstHomology →* Γ` is realized by
`OneCocycle.ofHomologyChar hO hTG hT hreach χ`. -/
@[simp]
theorem OneCocycle.toHomologyChar_ofHomologyChar {T : SimpleGraph V} {O : Set G.Dart}
    (hO : G.toSerreGraph.IsOrientation O) (hTG : T ≤ G) (hT : T.IsAcyclic)
    (hreach : T.Reachable = G.Reachable) (χ : Multiplicative G.FirstHomology →* Γ) :
    (OneCocycle.ofHomologyChar hO hTG hT hreach χ).toHomologyChar = χ := by
  let b := spanningForestBasis hO hTG hT hreach
  refine homologyChar_eq_of_eqOn_span b.span_eq ?_
  rintro _ ⟨c, rfl⟩
  rw [spanningForestBasis_apply, fundamentalCircuitClass_def,
    OneCocycle.toHomologyChar_ofAdd_toFirstHomology, fundamentalCircuit_def,
    OneCocycle.walkProd_cons, walkProd_ofHomologyChar_map_tree hO hTG hT hreach χ, mul_one,
    OneCocycle.ofHomologyChar_apply_of_mem hO hTG hT hreach χ c.property c.val.property]
  rfl

/-- Surjectivity of `OneCocycle.toHomologyChar`. -/
theorem OneCocycle.toHomologyChar_surjective :
    Function.Surjective (OneCocycle.toHomologyChar (G := G) (Γ := Γ)) := fun χ ↦ by
  obtain ⟨(O : Set G.Dart), hO⟩ := G.toSerreGraph.exists_isOrientation
  obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  exact ⟨OneCocycle.ofHomologyChar hO hTG hT hreach χ,
    OneCocycle.toHomologyChar_ofHomologyChar hO hTG hT hreach χ⟩

@[simp, grind =]
theorem OneCocycle.coboundary_apply (f : V → Γ) (d : G.Dart) :
    OneCocycle.coboundary G f d = f d.snd * (f d.fst)⁻¹ := rfl

@[simp]
theorem OneCocycle.walkProd_coboundary (f : V → Γ) {u v : V} (p : G.Walk u v) :
    (OneCocycle.coboundary G f).walkProd p = f v * (f u)⁻¹ := by
  induction p with
  | nil => simp
  | cons h q ih => rw [walkProd_cons, coboundary_apply, ih]; simp [mul_assoc, mul_left_comm]

@[simp]
theorem OneCocycle.toHomologyChar_coboundary (f : V → Γ) :
    (OneCocycle.coboundary G f).toHomologyChar = 1 :=
  homologyChar_eq_of_eqOn_span G.span_isCycle_toFirstHomology <| by
    rintro _ ⟨u, p, _, rfl⟩
    rw [OneCocycle.toHomologyChar_ofAdd_toFirstHomology, OneCocycle.walkProd_coboundary,
      mul_inv_cancel, MonoidHom.one_apply]

/-- Recovery of a potential `f` along `p : G.Walk v₀ v` from `w = OneCocycle.coboundary G f`. -/
theorem OneCocycle.potential_eq_of_coboundary {w : G.OneCocycle Γ} {f : V → Γ}
    (hf : w = OneCocycle.coboundary G f) {v₀ v : V} (p : G.Walk v₀ v) :
    f v = f v₀ * w.walkProd p := by
  rw [hf, OneCocycle.walkProd_coboundary, mul_comm (f v₀), mul_assoc, inv_mul_cancel, mul_one]

/-- **Exactness characterization**: `w.toHomologyChar = 1` iff
`∃ f : V → Γ, w = OneCocycle.coboundary G f`. -/
theorem OneCocycle.toHomologyChar_eq_one_iff (w : G.OneCocycle Γ) :
    w.toHomologyChar = 1 ↔ ∃ f : V → Γ, w = OneCocycle.coboundary G f := by
  refine ⟨fun hw ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ OneCocycle.toHomologyChar_coboundary f⟩
  have hindep : ∀ {u v : V} (p₁ p₂ : G.Walk u v), w.walkProd p₁ = w.walkProd p₂ := by
    intro u v p₁ p₂
    have hclosed : w.walkProd (p₁.append p₂.reverse) = 1 := by
      rw [← OneCocycle.toHomologyChar_ofAdd_toFirstHomology, hw, MonoidHom.one_apply]
    rw [OneCocycle.walkProd_append, OneCocycle.walkProd_reverse, mul_inv_eq_one] at hclosed
    exact hclosed
  let root (v : V) : V := Quot.out (G.connectedComponentMk v)
  let path (v : V) : G.Walk (root v) v :=
    (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some
  refine ⟨fun v ↦ w.walkProd (path v), ?_⟩
  ext d
  have hroot : root d.snd = root d.fst :=
    congrArg Quot.out (ConnectedComponent.sound d.adj.reachable.symm)
  have heq := hindep ((path d.fst).concat d.adj) ((path d.snd).copy hroot rfl)
  rw [Walk.concat_eq_append, OneCocycle.walkProd_append, OneCocycle.walkProd_cons,
    OneCocycle.walkProd_nil, mul_one, OneCocycle.walkProd_copy] at heq
  rw [OneCocycle.coboundary_apply, ← heq, mul_comm (w.walkProd (path d.fst)),
    mul_assoc, mul_inv_cancel, mul_one]

/-- On a connected graph, a `1`-cocycle with trivial holonomy has a unique potential `f : V → Γ`
taking prescribed value `c₀` at a basepoint `v₀`. -/
theorem OneCocycle.existsUnique_potential_of_connected (hG : G.Connected) (w : G.OneCocycle Γ)
    (hw : w.toHomologyChar = 1) (v₀ : V) (c₀ : Γ) :
    ∃! f : V → Γ, f v₀ = c₀ ∧ w = OneCocycle.coboundary G f := by
  obtain ⟨g, rfl⟩ := (OneCocycle.toHomologyChar_eq_one_iff w).mp hw
  refine ⟨fun v ↦ c₀ * (g v₀)⁻¹ * g v, ⟨by simp [mul_assoc], ?_⟩, ?_⟩
  · ext d
    simp only [OneCocycle.coboundary_apply, mul_inv, inv_inv]
    calc g d.snd * (g d.fst)⁻¹
        = (g d.snd * (g d.fst)⁻¹) * ((c₀ * (g v₀)⁻¹) * (c₀⁻¹ * g v₀)) := by
            rw [mul_assoc c₀ (g v₀)⁻¹, ← mul_assoc (g v₀)⁻¹ c₀⁻¹, mul_comm (g v₀)⁻¹ c₀⁻¹,
              mul_assoc c₀⁻¹, inv_mul_cancel, mul_one, mul_inv_cancel, mul_one]
      _ = (c₀ * (g v₀)⁻¹ * g d.snd) * (c₀⁻¹ * g v₀ * (g d.fst)⁻¹) := by
            simp only [mul_assoc, mul_left_comm, mul_comm]
  · rintro f' ⟨hf'₀, hf'⟩
    ext v
    obtain ⟨p⟩ := hG v₀ v
    have h1 := OneCocycle.potential_eq_of_coboundary (w := OneCocycle.coboundary G g) rfl p
    have h2 := OneCocycle.potential_eq_of_coboundary hf' p
    rw [hf'₀] at h2
    rw [h1, h2, ← mul_assoc (c₀ * (g v₀)⁻¹), mul_assoc c₀, inv_mul_cancel, mul_one]

/-- **Coboundary / gauge equivalence**: `w₁.toHomologyChar = w₂.toHomologyChar` iff
`∃ f : V → Γ, ∀ d : G.Dart, w₂ d = w₁ d * (f d.snd * (f d.fst)⁻¹)`. -/
theorem OneCocycle.toHomologyChar_eq_iff (w₁ w₂ : G.OneCocycle Γ) :
    w₁.toHomologyChar = w₂.toHomologyChar ↔
      ∃ f : V → Γ, ∀ d : G.Dart, w₂ d = w₁ d * (f d.snd * (f d.fst)⁻¹) := by
  have heq : w₁.toHomologyChar = w₂.toHomologyChar ↔ (w₂ * w₁⁻¹).toHomologyChar = 1 := by
    rw [OneCocycle.toHomologyChar_mul, OneCocycle.toHomologyChar_inv, mul_inv_eq_one, eq_comm]
  rw [heq, OneCocycle.toHomologyChar_eq_one_iff]
  refine exists_congr fun f ↦ ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · have hd := congrFun (congrArg OneCocycle.toFun h) d
    change w₂ d * (w₁ d)⁻¹ = f d.snd * (f d.fst)⁻¹ at hd
    rw [← mul_one (w₂ d), ← inv_mul_cancel (w₁ d), ← mul_assoc, hd, mul_comm _ (w₁ d)]
  · ext d
    change w₂ d * (w₁ d)⁻¹ = f d.snd * (f d.fst)⁻¹
    rw [h d, mul_comm (w₁ d), mul_assoc, mul_inv_cancel, mul_one]

/-- Multiplicative-gauge form: `w₁.toHomologyChar = w₂.toHomologyChar` iff
`∃ f : V → Γ, ∀ d : G.Dart, f d.fst * w₂ d = f d.snd * w₁ d`. -/
theorem OneCocycle.toHomologyChar_eq_iff_gauge (w₁ w₂ : G.OneCocycle Γ) :
    w₁.toHomologyChar = w₂.toHomologyChar ↔
      ∃ f : V → Γ, ∀ d : G.Dart, f d.fst * w₂ d = f d.snd * w₁ d := by
  rw [OneCocycle.toHomologyChar_eq_iff]
  refine exists_congr fun f ↦ forall_congr' fun d ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, mul_left_comm (f d.fst) (w₁ d), mul_comm (f d.fst), mul_assoc (f d.snd),
      inv_mul_cancel, mul_one, mul_comm]
  · rw [← inv_mul_cancel_left (f d.fst) (w₂ d), h]
    simp [mul_assoc, mul_left_comm, mul_comm]

/-- Order-`n` holonomy criterion: `(∀ z, w.toHomologyChar z ^ n = 1) ↔ ∃ q, ∀ d, w d ^ n =
q d.snd * (q d.fst)⁻¹`. -/
theorem OneCocycle.forall_toHomologyChar_pow_eq_one_iff (w : G.OneCocycle Γ) (n : ℕ) :
    (∀ z : Multiplicative G.FirstHomology, w.toHomologyChar z ^ n = 1) ↔
      ∃ q : V → Γ, ∀ d : G.Dart, w d ^ n = q d.snd * (q d.fst)⁻¹ := by
  have hchar : (∀ z : Multiplicative G.FirstHomology, w.toHomologyChar z ^ n = 1) ↔
      (w ^ n).toHomologyChar = 1 := by
    rw [OneCocycle.toHomologyChar_pow, MonoidHom.ext_iff]; rfl
  rw [hchar, OneCocycle.toHomologyChar_eq_one_iff]
  refine exists_congr fun q ↦ ⟨fun h d ↦ ?_, fun h ↦ ?_⟩
  · exact (w.pow_apply n d).symm.trans (congrFun (congrArg OneCocycle.toFun h) d)
  · ext d; exact (w.pow_apply n d).trans (h d)

/-- Order-`2` (squaring) holonomy criterion: `(∀ z, w.toHomologyChar z ^ 2 = 1) ↔
∃ q, ∀ d, w d ^ 2 = q d.snd * (q d.fst)⁻¹`. -/
theorem OneCocycle.forall_toHomologyChar_sq_eq_one_iff (w : G.OneCocycle Γ) :
    (∀ z : Multiplicative G.FirstHomology, w.toHomologyChar z ^ 2 = 1) ↔
      ∃ q : V → Γ, ∀ d : G.Dart, w d ^ 2 = q d.snd * (q d.fst)⁻¹ :=
  OneCocycle.forall_toHomologyChar_pow_eq_one_iff w 2

end HolonomyAPI

end HolonomyAndExactness

/-! ### 5. Concrete Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- The oriented triangle walk `0 → 1 → 2 → 0` in `completeGraph (Fin 3)`. -/
def k3TriangleWalk : (completeGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 3)) (by decide)
    (Walk.cons (v := (2 : Fin 3)) (by decide)
      (Walk.cons (v := (0 : Fin 3)) (by decide) Walk.nil))

/-- The constant sign `1`-cocycle `w ≡ -1` in `ℂˣ` on `completeGraph (Fin 3)`. -/
def k3SignCocycle : (completeGraph (Fin 3)).OneCocycle ℂˣ where
  toFun _ := -1
  map_symm' _ := by simp

/-- The first integral homology of the triangle `K₃` has rank `1`. -/
theorem finrank_firstHomology_completeGraph_fin_three :
    Module.finrank ℤ (completeGraph (Fin 3)).FirstHomology = 1 := by
  rw [finrank_firstHomology, cyclomaticNumber_completeGraph_fin_three]

/-- `k3TriangleWalk` is a simple cycle in `completeGraph (Fin 3)`. -/
theorem k3TriangleWalk_isCycle : k3TriangleWalk.IsCycle := by
  rw [k3TriangleWalk, Walk.cons_isCycle_iff]
  refine ⟨?_, by simp⟩
  rw [Walk.isPath_def]; simp

/-- Concrete positive nontrivial-holonomy and negative non-coboundary witness on `K₃`. -/
theorem k3SignCocycle_holonomy_witness :
    k3SignCocycle.toHomologyChar (Multiplicative.ofAdd k3TriangleWalk.toFirstHomology) =
        (-1 : ℂˣ) ∧
      k3SignCocycle.toHomologyChar ≠ 1 ∧
      ¬ ∃ f : Fin 3 → ℂˣ, k3SignCocycle = OneCocycle.coboundary (completeGraph (Fin 3)) f := by
  have hval :
      k3SignCocycle.toHomologyChar (Multiplicative.ofAdd k3TriangleWalk.toFirstHomology) =
        (-1 : ℂˣ) := by
    rw [OneCocycle.toHomologyChar_ofAdd_toFirstHomology]
    simp [k3TriangleWalk, k3SignCocycle]
  have hne : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
    have hc : (-1 : ℂ) = 1 := congrArg Units.val h
    norm_num at hc
  have hchar : k3SignCocycle.toHomologyChar ≠ 1 := fun h ↦ by
    rw [h, MonoidHom.one_apply] at hval; exact hne hval.symm
  exact ⟨hval, hchar, fun hcob ↦
    hchar ((OneCocycle.toHomologyChar_eq_one_iff k3SignCocycle).mpr hcob)⟩

/-- `pathGraph 3` (a nontrivial tree) has trivial first homology `FirstHomology = ⊥`. -/
theorem firstHomology_pathGraph_three : (pathGraph 3).FirstHomology = ⊥ :=
  (firstHomology_eq_bot_iff_isAcyclic (pathGraph 3)).mpr (isAcyclic_pathGraph 3)

/-- `pathGraph 3` has `Module.finrank ℤ (pathGraph 3).FirstHomology = 0`. -/
theorem finrank_firstHomology_pathGraph_three :
    Module.finrank ℤ (pathGraph 3).FirstHomology = 0 := by
  rw [finrank_firstHomology, cyclomaticNumber_pathGraph_three]

/-- Every multiplicative `1`-cocycle on `pathGraph 3` is a coboundary. -/
theorem forall_oneCocycle_eq_coboundary_pathGraph_three {Γ : Type*} [CommGroup Γ]
    (w : (pathGraph 3).OneCocycle Γ) :
    ∃ f : Fin 3 → Γ, w = OneCocycle.coboundary (pathGraph 3) f := by
  rw [← OneCocycle.toHomologyChar_eq_one_iff]
  apply MonoidHom.ext; intro z
  obtain ⟨⟨c, hc⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
  have hc0 : c = 0 := by rw [firstHomology_pathGraph_three] at hc; exact (Submodule.mem_bot ℤ).mp hc
  have hsub : (⟨c, hc⟩ : (pathGraph 3).FirstHomology) = 0 := Subtype.ext hc0
  rw [hsub, ofAdd_zero, map_one, MonoidHom.one_apply]

end Witnesses

end SimpleGraph
