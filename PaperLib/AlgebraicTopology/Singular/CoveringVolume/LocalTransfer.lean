module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.Transfer.Basic

/-!
# Local Excision Identification of the Singular Covering Transfer

This file establishes the local excision identity for the singular homology transfer of a
finite-fiber covering map $p \colon M \to N$ between $T_1$ topological spaces: at every point
$x \in M$, there exists an evenly covered open sheet $U \ni x$ mapped by $p$ as an open embedding
into $N$ such that restricting $\tau_{p, n}(\gamma)$ to the local homology group
$H_n(M, M \setminus \{x\}; \mathbb{Z})$ equals the excision pushforward of
$(p|_U)_*^{-1}(\gamma|_{p(x)})$.

The proof passes to small singular chains subordinate to the two-set open cover
$\{V, N \setminus \{p(x)\}\}$ around an evenly covered neighborhood $V \ni p(x)$: on simplices
supported in $V$, unique lifting isolates the single sheet through $x$ and kills all other sheets
modulo $M \setminus \{x\}$, while simplices avoiding $p(x)$ lift into $M \setminus \{x\}$ and
vanish in both relative chain complexes.

## Main declarations

* `TauCeti.HomologicalOrientation.exists_open_transfer_singularHomologyπ_eq`: local excision
  identification of the singular homology transfer at a point along a finite-fiber covering map.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology AlgebraicTopology
open scoped Simplicial

namespace TauCeti.HomologicalOrientation

section LocalTransfer

variable {M N : Type} [TopologicalSpace M] [T1Space M] [TopologicalSpace N] [T1Space N] {n : ℕ}

private theorem ιChainComplex_eqToHom_f {X : SSet.{0}} {S₁ S₂ : X.Subcomplex} (hsub : S₁ = S₂)
    (R : ModuleCat.{0} ℤ) {m : ℕ} (σ : X _⦋m⦌)
    (h₁ : σ ∈ S₁.obj (Opposite.op ⦋m⦌)) (h₂ : σ ∈ S₂.obj (Opposite.op ⦋m⦌)) :
    (S₁ : SSet).ιChainComplex (R := R) ⟨σ, h₁⟩ ≫
      (eqToHom (congrArg (fun S : X.Subcomplex ↦ (S : SSet).chainComplex R) hsub)).f m =
    (S₂ : SSet).ιChainComplex (R := R) ⟨σ, h₂⟩ := by
  subst hsub
  simp

/-- Any singular `m`-simplex of `X` whose image lies in `A` vanishes in the relative singular chain
complex of `TopPair.ofSubset A`. -/
private theorem ιChainComplex_singularChainComplexπ_eq_zero {X : TopCat.{0}} {A : Set X} {m : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋m⦌)
    (h : range (X.toSSetObjEquiv (Opposite.op ⦋m⦌) σ) ⊆ A) :
    (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ ≫
      ((TopPair.ofSubset A).singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f m = 0 := by
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let P := TopPair.ofSubset A
  have hrange : range (P.fst.toSSetObjEquiv (Opposite.op ⦋m⦌) σ) ⊆ range P.map :=
    h.trans (TopPair.range_ofSubset_map (B := A)).symm.subset
  obtain ⟨σC, rfl⟩ :=
    (P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff (Opposite.op ⦋m⦌) σ).2 hrange
  exact (SSet.ι_chainComplexMap_f_assoc
    (TopPair.toSSetPair.obj P).left (TopPair.toSSetPair.obj P).right
    (TopPair.toSSetPair.obj P).hom R σC
    (((TopPair.toSSetPair.obj P).chainComplexπ R).f m)).symm.trans
    ((congrArg (_ ≫ ·) ((TopPair.toSSetPair.obj P).chainComplex_condition_f R m)).trans comp_zero)

/-- Local excision identification of the homology transfer `τ_{p, n}(γ)` at a point `x : M` along a
finite-fiber covering map `p : C(M, N)` between `T1` spaces: there is an open sheet `U ∋ x` mapped
by `p` as an open embedding into `N` such that the restriction of `τ_{p, n}(γ)` to
`Hₙ(M, M \ {x}; ℤ)` equals the excision pushforward of `(p|_U)_*⁻¹ (γ|_{p x})`. -/
theorem exists_open_transfer_singularHomologyπ_eq {p : C(M, N)}
    (hp : IsCoveringMap (TopCat.ofHom p)) (hfin : ∀ y : N, Finite ↥((TopCat.ofHom p) ⁻¹' {y}))
    (x : M) :
    ∃ (U : Set M) (hUo : IsOpen U) (hxU : x ∈ U)
      (hpU : IsOpenEmbedding (p ∘ (Subtype.val : U → M))),
      ∀ γ : ((TopCat.toSSet.obj (TopCat.of N)).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n :
          ModuleCat.{0} ℤ),
        localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) (subset_univ {x}) n
          (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
            ((HomologicalComplex.homologyMap
              (hp.singularTransfer hfin (ModuleCat.of ℤ (ULift.{0} ℤ))) n).hom γ)) =
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) hUo.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ n).hom
          ((localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hpU ⟨x, hxU⟩ n).inv
            (((TopPair.ofSubset ({p x}ᶜ : Set (TopCat.of N))).singularHomologyπ
              (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom γ)) := by
  classical
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hpM : IsCoveringMap (p : M → N) := hp
  obtain ⟨hdisc, V, hVx, hVo, hpV_open, e, he⟩ := hpM (p x)
  let xV : p ⁻¹' V := ⟨x, hVx⟩
  let i₀ : p ⁻¹' {p x} := (e xV).2
  have htriv_x : e xV = (⟨p x, hVx⟩, i₀) := Prod.ext (Subtype.ext (he xV)) rfl
  let U : Set M := Subtype.val '' (e ⁻¹' (univ ×ˢ {i₀}))
  have hpre_open : IsOpen (e ⁻¹' (univ ×ˢ {i₀})) := by
    have : DiscreteTopology ↥(p ⁻¹' {p x}) := hdisc
    exact (isOpen_univ.prod (isOpen_discrete {i₀})).preimage e.continuous_toFun
  have hUo : IsOpen U := hpV_open.isOpenEmbedding_subtypeVal.isOpenMap _ hpre_open
  have hxU : x ∈ U := ⟨xV, by simp [htriv_x], rfl⟩
  let sV : C(V, U) :=
    { toFun := fun v ↦ ⟨(e.symm (v, i₀)).val, e.symm (v, i₀), by simp, rfl⟩
      continuous_toFun :=
        (continuous_subtypeVal.comp
          (e.continuous_invFun.comp (continuous_id.prodMk continuous_const))).subtype_mk _ }
  have huV : ∀ u : U, p u.val ∈ V := fun u ↦ by
    obtain ⟨w, _, hwu⟩ := u.property
    exact hwu ▸ w.property
  have hsV_left : ∀ u : U, sV ⟨p u.val, huV u⟩ = u := by
    rintro ⟨z, ⟨w, hw, rfl⟩⟩
    apply Subtype.ext
    have hw_snd : (e w).2 = i₀ := by simpa using hw
    have hw_eq : (⟨p w.val, w.property⟩, i₀) = e w := Prod.ext (Subtype.ext (he w).symm) hw_snd.symm
    change (e.symm (⟨p w.val, w.property⟩, i₀)).val = w.val
    rw [hw_eq, Homeomorph.symm_apply_apply]
  have hsV_right : ∀ v : V, p (sV v).val = v.val := fun v ↦ by
    have hv := he (e.symm (v, i₀))
    rwa [Homeomorph.apply_symm_apply, eq_comm] at hv
  let homeoUV : U ≃ₜ V :=
    { toFun := fun u ↦ ⟨p u.val, huV u⟩
      invFun := sV
      left_inv := hsV_left
      right_inv := fun v ↦ Subtype.ext (hsV_right v)
      continuous_toFun := (p.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := sV.continuous }
  have hpU : IsOpenEmbedding (p ∘ (Subtype.val : U → M)) :=
    hVo.isOpenEmbedding_subtypeVal.comp homeoUV.isOpenEmbedding
  refine ⟨U, hUo, hxU, hpU, fun γ ↦ ?_⟩
  have hrestrict_π :
      ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{0} ℤ) R n) ≫
        localHomologyRestriction R (subset_univ {x}) n =
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (C := ModuleCat.{0} ℤ) R n := by
    rw [localHomologyRestriction_def]
    exact TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id R
      (compl_subset_compl.2 (subset_univ {x})) n
  have hgoal_hom :
      HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n ≫
        (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
          (C := ModuleCat.{0} ℤ) R n =
      (TopPair.ofSubset ({p x}ᶜ : Set (TopCat.of N))).singularHomologyπ
          (C := ModuleCat.{0} ℤ) R n ≫
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hpU ⟨x, hxU⟩ n).inv ≫
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hUo.isOpenEmbedding_subtypeVal
          ⟨x, hxU⟩ n).hom := by
    let cov : Fin 2 → Set (TopCat.of N) := ![V, {p x}ᶜ]
    have hcov_open : ∀ j, IsOpen (cov j) :=
      Fin.forall_fin_two.2 ⟨hVo, isOpen_compl_singleton (X := N)⟩
    have hcov_univ : ⋃ j, cov j = univ := by
      ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      exact if hy : y = p x then ⟨0, hy ▸ hVx⟩ else ⟨1, hy⟩
    let ιSmall := HomologicalComplex.homologyMap
      (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R) n
    have : IsIso ιSmall :=
      isIso_homologyMap_smallSingularChainι R (X := TopCat.of N) cov hcov_open hcov_univ n
    apply (cancel_epi ιSmall).1
    let sMap : TopCat.of V ⟶ TopCat.of U := TopCat.ofHom sV
    let jU : TopCat.of U ⟶ TopCat.of M := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let jV : TopCat.of V ⟶ TopCat.of N := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    have hsV_maps : Set.MapsTo sMap
        (Subtype.val ⁻¹' ({p x}ᶜ : Set N) : Set (TopCat.of V))
        ({⟨x, hxU⟩}ᶜ : Set (TopCat.of U)) := by
      intro v hv hx'
      have hx_eq : sV v = ⟨x, hxU⟩ := hx'
      exact hv ((hsV_right v).symm.trans (congrArg (p ∘ Subtype.val) hx_eq))
    have hjV_maps : Set.MapsTo jV
        (Subtype.val ⁻¹' ({p x}ᶜ : Set N) : Set (TopCat.of V))
        ({p x}ᶜ : Set (TopCat.of N)) := fun _ hv ↦ hv
    have hjU_maps : Set.MapsTo jU
        ({⟨x, hxU⟩}ᶜ : Set (TopCat.of U)) ({x}ᶜ : Set (TopCat.of M)) :=
      fun u hu hux ↦ hu (Subtype.ext hux)
    have hpU_maps : Set.MapsTo (TopCat.ofHom ⟨p ∘ Subtype.val, hpU.continuous⟩ :
        TopCat.of U ⟶ TopCat.of N)
        ({⟨x, hxU⟩}ᶜ : Set (TopCat.of U)) ({p x}ᶜ : Set (TopCat.of N)) :=
      fun u hu hpu ↦ hu (hpU.injective (a₁ := u) (a₂ := ⟨x, hxU⟩) hpu)
    let PN := TopPair.ofSubset ({p x}ᶜ : Set (TopCat.of N))
    let PM := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))
    let PU := TopPair.ofSubset ({⟨x, hxU⟩}ᶜ : Set (TopCat.of U))
    let PV := TopPair.ofSubset (Subtype.val ⁻¹' ({p x}ᶜ : Set N) : Set (TopCat.of V))
    let sPair : PV ⟶ PU := TopPair.ofSubsetMap sMap hsV_maps
    let jVPair : PV ⟶ PN := TopPair.ofSubsetMap jV hjV_maps
    let jUPair : PU ⟶ PM := TopPair.ofSubsetMap jU hjU_maps
    let pUPair : PU ⟶ PN :=
      TopPair.ofSubsetMap (TopCat.ofHom ⟨p ∘ Subtype.val, hpU.continuous⟩) hpU_maps
    have hpU_eq_hom :
        TopPair.singularHomologyMap pUPair R n =
          (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hpU ⟨x, hxU⟩ n).hom :=
      (congrArg (TopPair.singularHomologyMap · R n) (TopPair.hom_ext_of_fst _ rfl)).trans
        ((localHomologyMap_def R _ _ n).symm.trans
          (localHomologyIsoOfIsOpenEmbedding_hom R hpU ⟨x, hxU⟩ n).symm)
    have hjU_eq_hom :
        TopPair.singularHomologyMap jUPair R n =
          (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R
            hUo.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ n).hom :=
      (congrArg (TopPair.singularHomologyMap · R n) (TopPair.hom_ext_of_fst _ rfl)).trans
        ((localHomologyMap_def R _ _ n).symm.trans
          (localHomologyIsoOfIsOpenEmbedding_hom R
            hUo.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ n).symm)
    have hsPair_comp_pU : sPair ≫ pUPair = jVPair :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hsV_maps hpU_maps hjV_maps
        (TopCat.ext fun v ↦ hsV_right v)
    let covN : Fin 2 → Set PN.fst := cov
    let resExc := SSetPair.restrictMap (TopPair.toSSetPair.map jVPair)
      (TopPair.smallSingularSubcomplex_le_preimage jVPair covN)
    have hjV_emb : IsEmbedding (TopPair.Hom.fst jVPair) := by
      rw [TopPair.ofSubsetMap_fst jV hjV_maps]
      exact IsEmbedding.subtypeVal
    have hjV_snd : ∀ v : PV.fst, TopPair.Hom.fst jVPair v ∈ range PN.map → v ∈ range PV.map := by
      intro v hv
      rw [TopPair.range_ofSubset_map, TopPair.ofSubsetMap_fst_apply jV hjV_maps] at hv
      rw [TopPair.range_ofSubset_map]
      exact hv
    have hjV_cov : ∀ j, covN j ⊆ range PN.map ∨ covN j ⊆ range (TopPair.Hom.fst jVPair) := by
      intro j
      fin_cases j
      · rw [TopPair.ofSubsetMap_fst jV hjV_maps]
        exact Or.inr (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩)
      · rw [TopPair.range_ofSubset_map]
        exact Or.inl subset_rfl
    have hbij_exc (m : ℕ) :=
      TopPair.relativeSimplex_restrictMap_bijective jVPair hjV_emb hjV_snd covN hjV_cov m
    have hiso_resExc : IsIso (SSetPair.chainComplexMap resExc R) :=
      SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv resExc R
        (fun m ↦ Equiv.ofBijective _ (hbij_exc m)) (fun _ _ ↦ rfl)
    let qSmall :
        ((TopCat.of N).smallSingularSubcomplex cov : SSet).chainComplex R ⟶
          ((TopPair.toSSetPair.obj PN).restrict
            (PN.smallSingularSubcomplex covN)).chainComplex R :=
      eqToHom (congrArg (fun S : (TopPair.toSSetPair.obj PN).right.Subcomplex ↦
        (S : SSet).chainComplex R)
        (TopPair.smallSingularSubcomplex_eq PN covN).symm) ≫
        ((TopPair.toSSetPair.obj PN).restrict (PN.smallSingularSubcomplex covN)).chainComplexπ R
    let covV := fun i ↦ TopPair.Hom.fst jVPair ⁻¹' covN i
    let incV :=
      SSetPair.chainComplexMap
        ((TopPair.toSSetPair.obj PV).restrictι (PV.smallSingularSubcomplex covV)) R
    let ψ :
        ((TopCat.of N).smallSingularSubcomplex cov : SSet).chainComplex R ⟶
          PU.singularChainComplex R :=
      qSmall ≫ inv (SSetPair.chainComplexMap resExc R) ≫ incV ≫
        TopPair.singularChainComplexMap sPair R
    have hqSmall_app : ∀ (m : ℕ)
        (σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋m⦌)
        (hσ : σ ∈ ((TopCat.of N).smallSingularSubcomplex cov).obj (Opposite.op ⦋m⦌)),
        ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex (R := R) ⟨σ, hσ⟩ ≫
          qSmall.f m =
        ((TopPair.toSSetPair.obj PN).restrict
            (PN.smallSingularSubcomplex covN)).right.ιChainComplex (R := R)
          ⟨(σ : (TopPair.toSSetPair.obj PN).right _⦋m⦌),
            (TopPair.mem_smallSingularSubcomplex_iff PN covN
              (σ : (TopPair.toSSetPair.obj PN).right _⦋m⦌)).2
              ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of N) cov σ).1 hσ)⟩ ≫
          (((TopPair.toSSetPair.obj PN).restrict
            (PN.smallSingularSubcomplex covN)).chainComplexπ R).f m := by
      intro m σ hσ
      have hsub :
          ((TopCat.of N).smallSingularSubcomplex cov :
            (TopPair.toSSetPair.obj PN).right.Subcomplex) =
          PN.smallSingularSubcomplex covN :=
        (TopPair.smallSingularSubcomplex_eq PN covN).symm
      have heq_ι := ιChainComplex_eqToHom_f hsub R (σ : (TopPair.toSSetPair.obj PN).right _⦋m⦌) hσ
        ((TopPair.mem_smallSingularSubcomplex_iff PN covN
          (σ : (TopPair.toSSetPair.obj PN).right _⦋m⦌)).2
          ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of N) cov σ).1 hσ))
      have hcomp_q :
          qSmall.f m =
            (eqToHom (congrArg (fun S : (TopPair.toSSetPair.obj PN).right.Subcomplex ↦
              (S : SSet).chainComplex R) hsub)).f m ≫
            (((TopPair.toSSetPair.obj PN).restrict
              (PN.smallSingularSubcomplex covN)).chainComplexπ R).f m :=
        HomologicalComplex.comp_f _ _ m
      exact (congrArg (_ ≫ ·) hcomp_q).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) heq_ι))
    have hqSmall_ι :
        qSmall ≫ SSetPair.chainComplexMap
          ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)) R =
        SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
          PN.singularChainComplexπ R := by
      ext m : 1
      apply SSet.chainComplex_hom_ext
      rintro ⟨σ, hσ⟩
      let σN_pair : (TopPair.toSSetPair.obj PN).right _⦋m⦌ := σ
      have hn := congrArg (fun φ ↦ φ.f m)
        (SSetPair.chainComplexπ_naturality R
          ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)))
      simp only [HomologicalComplex.comp_f] at hn
      let σN_res :
          ((TopPair.toSSetPair.obj PN).restrict (PN.smallSingularSubcomplex covN)).right _⦋m⦌ :=
        ⟨σN_pair, (TopPair.mem_smallSingularSubcomplex_iff PN covN σN_pair).2
          ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of N) cov σ).1 hσ)⟩
      have happ_N :
          ((TopPair.toSSetPair.obj PN).restrictι
            (PN.smallSingularSubcomplex covN)).right.app (Opposite.op ⦋m⦌) σN_res = σN_pair := by
        rw [SSetPair.restrictι_right]
        rfl
      have hι_res := SSet.ι_chainComplexMap_f
        ((TopPair.toSSetPair.obj PN).restrict (PN.smallSingularSubcomplex covN)).right
        (TopPair.toSSetPair.obj PN).right
        ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)).right R σN_res
      rw [happ_N] at hι_res
      calc
        ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
            (qSmall ≫ SSetPair.chainComplexMap
              ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)) R).f m
          = (((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              qSmall.f m) ≫
            (SSetPair.chainComplexMap
              ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)) R).f m := by
          rw [HomologicalComplex.comp_f, Category.assoc]
        _ = (TopPair.toSSetPair.obj PN).right.ιChainComplex σN_pair ≫
            ((TopPair.toSSetPair.obj PN).chainComplexπ R).f m := by
          rw [hqSmall_app m σ hσ, Category.assoc, ← hn, ← Category.assoc]
          exact congrArg (· ≫ _) hι_res
        _ = _ := by
          let πNf : ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R).X m ⟶
              (PN.singularChainComplex R).X m :=
            (PN.singularChainComplexπ R).f m
          have hrhs_f :
              ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
                  PN.singularChainComplexπ R).f m =
              (TopCat.toSSet.obj (TopCat.of N)).ιChainComplex σ ≫ πNf := by
            have hc := HomologicalComplex.comp_f
              (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R)
              (PN.singularChainComplexπ R) m
            rw [hc, ← Category.assoc, SSet.ι_chainComplexMap_f]
            rfl
          rw [hrhs_f]
          rfl
    have hψ_proj :
        ψ ≫ TopPair.singularChainComplexMap pUPair R =
          SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
            PN.singularChainComplexπ R := by
      have hsp :
          TopPair.singularChainComplexMap sPair R ≫ TopPair.singularChainComplexMap pUPair R =
            TopPair.singularChainComplexMap jVPair R := by
        change ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _ ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _ =
          ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _
        rw [← Functor.map_comp, ← TopPair.toSSetPair.map_comp, hsPair_comp_pU]
      have hsq :
          incV ≫ TopPair.singularChainComplexMap jVPair R =
            SSetPair.chainComplexMap resExc R ≫
              SSetPair.chainComplexMap
                ((TopPair.toSSetPair.obj PN).restrictι (PN.smallSingularSubcomplex covN)) R := by
        dsimp only [incV]
        change ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _ ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _ =
          ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _ ≫
            ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map _
        rw [← Functor.map_comp, ← Functor.map_comp, SSetPair.restrictMap_comp_restrictι]
      calc
        ψ ≫ TopPair.singularChainComplexMap pUPair R
          = qSmall ≫ inv (SSetPair.chainComplexMap resExc R) ≫
              (incV ≫ (TopPair.singularChainComplexMap sPair R ≫
                TopPair.singularChainComplexMap pUPair R)) := by
            dsimp only [ψ]
            simp only [Category.assoc]
        _ = _ := by
            rw [hsp, hsq, IsIso.inv_hom_id_assoc]
            exact hqSmall_ι
    have hψ_tr :
        SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
          hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R =
        ψ ≫ TopPair.singularChainComplexMap jUPair R := by
      ext m : 1
      apply SSet.chainComplex_hom_ext
      rintro ⟨σ, hσ⟩
      let σN_pair : (TopPair.toSSetPair.obj PN).right _⦋m⦌ := σ
      let hσN_mem : σN_pair ∈ (PN.smallSingularSubcomplex covN).obj (Opposite.op ⦋m⦌) :=
        (TopPair.mem_smallSingularSubcomplex_iff PN covN σN_pair).2
          ((TopCat.mem_smallSingularSubcomplex_iff (TopCat.of N) cov σ).1 hσ)
      rcases (TopCat.mem_smallSingularSubcomplex_iff (TopCat.of N) cov σ).1 hσ with ⟨j, hj⟩
      fin_cases j
      · have hVσ : range ((TopCat.of N).toSSetObjEquiv (Opposite.op ⦋m⦌) σ) ⊆ range jV := by
          simpa [cov, jV] using hj
        obtain ⟨σV, hσV⟩ :=
          (hVo.isOpenEmbedding_subtypeVal.isInducing.mem_range_toSSet_map_app_iff
            (Opposite.op ⦋m⦌) σ).2 hVσ
        let σV_pair : (TopPair.toSSetPair.obj PV).right _⦋m⦌ := σV
        have hσV_mem : σV_pair ∈ (PV.smallSingularSubcomplex covV).obj (Opposite.op ⦋m⦌) := by
          rw [TopPair.mem_smallSingularSubcomplex_iff]
          refine ⟨0, ?_⟩
          rintro v ⟨t, rfl⟩
          rw [mem_preimage, TopPair.ofSubsetMap_fst_apply jV hjV_maps]
          exact ((TopCat.of V).toSSetObjEquiv (Opposite.op ⦋m⦌) σV t).property
        let σV_res :
            ((TopPair.toSSetPair.obj PV).restrict (PV.smallSingularSubcomplex covV)).right _⦋m⦌ :=
          ⟨σV_pair, hσV_mem⟩
        let σN_res :
            ((TopPair.toSSetPair.obj PN).restrict (PN.smallSingularSubcomplex covN)).right _⦋m⦌ :=
          ⟨σN_pair, hσN_mem⟩
        have hres_app : resExc.right.app (Opposite.op ⦋m⦌) σV_res = σN_res :=
          Subtype.ext ((SSetPair.restrictMap_right_app_coe (TopPair.toSSetPair.map jVPair)
            (TopPair.smallSingularSubcomplex_le_preimage jVPair covN) σV_res).trans
            ((congrArg (fun f ↦ f.app (Opposite.op ⦋m⦌) σV)
              (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst jV hjV_maps))).trans hσV))
        have hψ_val :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫ ψ.f m =
              (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
                (PV.singularChainComplexπ R).f m ≫
                (TopPair.singularChainComplexMap sPair R).f m := by
          have hq_nat :
              ((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).right.ιChainComplex σV_res ≫
                (((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).chainComplexπ R).f m ≫
                (SSetPair.chainComplexMap resExc R).f m =
              ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                qSmall.f m := by
            have hn := congrArg (fun φ ↦ φ.f m) (SSetPair.chainComplexπ_naturality R resExc)
            simp only [HomologicalComplex.comp_f] at hn
            rw [hqSmall_app m σ hσ, ← hn, ← Category.assoc, SSet.ι_chainComplexMap_f,
              hres_app]
          have hq_inv :
              ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                qSmall.f m ≫ (inv (SSetPair.chainComplexMap resExc R)).f m =
              ((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).right.ιChainComplex σV_res ≫
                (((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).chainComplexπ R).f m := by
            have hinv_f :
                (SSetPair.chainComplexMap resExc R).f m ≫
                  (inv (SSetPair.chainComplexMap resExc R)).f m = 𝟙 _ := by
              rw [← HomologicalComplex.comp_f, IsIso.hom_inv_id, HomologicalComplex.id_f]
            calc
              ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                  qSmall.f m ≫ (inv (SSetPair.chainComplexMap resExc R)).f m
                = (((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                    qSmall.f m) ≫ (inv (SSetPair.chainComplexMap resExc R)).f m :=
                  (Category.assoc _ _ _).symm
              _ = _ := by rw [← hq_nat, Category.assoc, Category.assoc, hinv_f, Category.comp_id]
          have hinc_nat :
              ((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).right.ιChainComplex σV_res ≫
                (((TopPair.toSSetPair.obj PV).restrict
                  (PV.smallSingularSubcomplex covV)).chainComplexπ R).f m ≫
                incV.f m =
              (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
                (PV.singularChainComplexπ R).f m := by
            have hn := congrArg (fun φ ↦ φ.f m)
              (SSetPair.chainComplexπ_naturality R
                ((TopPair.toSSetPair.obj PV).restrictι (PV.smallSingularSubcomplex covV)))
            simp only [HomologicalComplex.comp_f] at hn
            dsimp only [incV]
            rw [← hn, ← Category.assoc, SSet.ι_chainComplexMap_f]
            have happ_inc :
                ((TopPair.toSSetPair.obj PV).restrictι
                  (PV.smallSingularSubcomplex covV)).right.app (Opposite.op ⦋m⦌) σV_res =
                σV_pair := by
              rw [SSetPair.restrictι_right]
              rfl
            rw [happ_inc]
          calc
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫ ψ.f m
              = (((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                  qSmall.f m ≫ (inv (SSetPair.chainComplexMap resExc R)).f m) ≫
                  incV.f m ≫ (TopPair.singularChainComplexMap sPair R).f m := by
                simp only [ψ, HomologicalComplex.comp_f, Category.assoc]
            _ = _ := by rw [hq_inv, Category.assoc, reassoc_of% hinc_nat]
        have hrhs :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              (ψ ≫ TopPair.singularChainComplexMap jUPair R).f m =
            (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
              (PV.singularChainComplexπ R).f m ≫
              (TopPair.singularChainComplexMap sPair R).f m ≫
              (TopPair.singularChainComplexMap jUPair R).f m := by
          rw [HomologicalComplex.comp_f, ← Category.assoc, hψ_val, Category.assoc, Category.assoc]
        rw [hrhs]
        let τ₀ : (TopCat.toSSet.obj (TopCat.of M)) _⦋m⦌ :=
          (TopCat.toSSet.map (sMap ≫ jU)).app (Opposite.op ⦋m⦌) σV
        have hτ₀_mem :
            τ₀ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset := by
          rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
          have hp_comp : (sMap ≫ jU) ≫ TopCat.ofHom p = jV :=
            TopCat.ext hsV_right
          rw [← hσV, ← hp_comp, TopCat.toSSet.map_comp, NatTrans.comp_app_apply]
        have hother_kill :
            ∀ τ ∈ (hp.finite_preimage_singleton_toSSet_map_app hfin σ).toFinset, τ ≠ τ₀ →
              (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex τ ≫
                (PM.singularChainComplexπ R).f m = 0 := by
          intro τ hτ hne
          have hpτ : (TopCat.toSSet.map (TopCat.ofHom p)).app (Opposite.op ⦋m⦌) τ = σ :=
            (Set.Finite.mem_toFinset _).1 hτ
          refine ιChainComplex_singularChainComplexπ_eq_zero τ ?_
          rintro z ⟨s, rfl⟩
          have hp_in_V : ∀ t, p ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ t) ∈ V := by
            intro t
            have hpt := congrArg (fun u ↦ (TopCat.of N).toSSetObjEquiv (Opposite.op ⦋m⦌) u t) hpτ
            rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hpt
            change p ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ t) = _ at hpt
            rw [hpt, ← hσV, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
            exact ((TopCat.of V).toSSetObjEquiv (Opposite.op ⦋m⦌) σV t).property
          let τV : C(Convexity.StdSimplex ℝ (Fin (m + 1)), p ⁻¹' V) :=
            ⟨fun t ↦ ⟨(TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ t, hp_in_V t⟩,
              ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ).continuous.subtype_mk _⟩
          let sheetMap : Convexity.StdSimplex ℝ (Fin (m + 1)) → p ⁻¹' {p x} := fun t ↦ (e (τV t)).2
          have hsheet_cont : Continuous sheetMap :=
            continuous_snd.comp (e.continuous_toFun.comp τV.continuous)
          have : DiscreteTopology ↥(p ⁻¹' {p x}) := hdisc
          have hconst : ∀ t, sheetMap t = sheetMap s := fun t ↦
            (isPreconnected_univ.image sheetMap hsheet_cont.continuousOn).subsingleton
              ⟨t, mem_univ t, rfl⟩ ⟨s, mem_univ s, rfl⟩
          intro hzx_eq
          have hzx' : (TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ s = x := hzx_eq
          have hsheet_s : sheetMap s = i₀ := by
            change (e ⟨(TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ s, hp_in_V s⟩).2 = i₀
            rw [(Subtype.ext hzx' : (⟨_, hp_in_V s⟩ : p ⁻¹' V) = xV), htriv_x]
          apply hne
          apply ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌)).injective
          ext t
          have ht_eq : τV t = e.symm (⟨p (τV t).val, hp_in_V t⟩, i₀) := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact Prod.ext (Subtype.ext (he (τV t))) ((hconst t).trans hsheet_s)
          have hp_eq_σV :
              (⟨p (τV t).val, hp_in_V t⟩ : V) =
                (TopCat.of V).toSSetObjEquiv (Opposite.op ⦋m⦌) σV t := by
            apply Subtype.ext
            have hpt := congrArg (fun u ↦ (TopCat.of N).toSSetObjEquiv (Opposite.op ⦋m⦌) u t) hpτ
            rwa [← hσV, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
              TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hpt
          have hval := congrArg Subtype.val ht_eq
          rw [hp_eq_σV] at hval
          have hτ₀_app :
              (TopCat.of M).toSSetObjEquiv (Opposite.op ⦋m⦌) τ₀ t =
                (e.symm ((TopCat.of V).toSSetObjEquiv (Opposite.op ⦋m⦌) σV t, i₀)).val := by
            simp only [τ₀, sMap, jU, TopCat.toSSet.map_comp, NatTrans.comp_app_apply]
            rfl
          exact hval.trans hτ₀_app.symm
        let πMf : ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R).X m ⟶
            (PM.singularChainComplex R).X m :=
          (PM.singularChainComplexπ R).f m
        have hlhs_step :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
                hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R).f m =
            ((TopCat.toSSet.obj (TopCat.of N)).ιChainComplex σ ≫
              (hp.singularTransfer hfin R).f m) ≫ πMf := by
          have hc₁ := HomologicalComplex.comp_f
            (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R)
            (hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R) m
          have hc₂ : (hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R).f m =
              (hp.singularTransfer hfin R).f m ≫ πMf :=
            HomologicalComplex.comp_f (hp.singularTransfer hfin R) (PM.singularChainComplexπ R) m
          rw [hc₁, hc₂, ← Category.assoc, ← Category.assoc, SSet.ι_chainComplexMap_f]
          rfl
        rw [hlhs_step, hp.ιChainComplex_singularTransfer_f, Preadditive.sum_comp,
          Finset.sum_eq_single τ₀ (fun τ hτ hne ↦ hother_kill τ hτ hne)
            (fun hnot ↦ (hnot hτ₀_mem).elim)]
        have h₁ := congrArg (fun φ ↦ φ.f m)
          (SSetPair.chainComplexπ_naturality R (TopPair.toSSetPair.map sPair))
        have h₂ := congrArg (fun φ ↦ φ.f m)
          (SSetPair.chainComplexπ_naturality R (TopPair.toSSetPair.map jUPair))
        simp only [HomologicalComplex.comp_f] at h₁ h₂
        let σU_pair : (TopPair.toSSetPair.obj PU).right _⦋m⦌ :=
          (TopPair.toSSetPair.map sPair).right.app (Opposite.op ⦋m⦌) σV_pair
        let τ₀_pair : (TopPair.toSSetPair.obj PM).right _⦋m⦌ := τ₀
        have happ_τ₀ :
            (TopPair.toSSetPair.map jUPair).right.app (Opposite.op ⦋m⦌) σU_pair = τ₀_pair := by
          have hr_s : (TopPair.toSSetPair.map sPair).right = TopCat.toSSet.map sMap :=
            (TopPair.toSSetPair_map_right sPair).trans
              (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst sMap hsV_maps))
          have hr_j : (TopPair.toSSetPair.map jUPair).right = TopCat.toSSet.map jU :=
            (TopPair.toSSetPair_map_right jUPair).trans
              (congrArg TopCat.toSSet.map (TopPair.ofSubsetMap_fst jU hjU_maps))
          dsimp only [σU_pair, τ₀_pair, τ₀]
          rw [hr_j, hr_s, TopCat.toSSet.map_comp, NatTrans.comp_app_apply]
          rfl
        have hι₂ :
            (TopPair.toSSetPair.obj PU).right.ιChainComplex σU_pair ≫
              (SSet.chainComplexMap (TopPair.toSSetPair.map jUPair).right R).f m =
            (TopPair.toSSetPair.obj PM).right.ιChainComplex τ₀_pair := by
          rw [SSet.ι_chainComplexMap_f, happ_τ₀]
        have hι₁ :
            (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
              (SSet.chainComplexMap (TopPair.toSSetPair.map sPair).right R).f m =
            (TopPair.toSSetPair.obj PU).right.ιChainComplex σU_pair :=
          SSet.ι_chainComplexMap_f _ _ _ R σV_pair
        change (TopPair.toSSetPair.obj PM).right.ιChainComplex τ₀_pair ≫
          ((TopPair.toSSetPair.obj PM).chainComplexπ R).f m =
          (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
          ((TopPair.toSSetPair.obj PV).chainComplexπ R).f m ≫
          (SSetPair.chainComplexMap (TopPair.toSSetPair.map sPair) R).f m ≫
          (SSetPair.chainComplexMap (TopPair.toSSetPair.map jUPair) R).f m
        calc
          (TopPair.toSSetPair.obj PM).right.ιChainComplex τ₀_pair ≫
              ((TopPair.toSSetPair.obj PM).chainComplexπ R).f m
            = (TopPair.toSSetPair.obj PU).right.ιChainComplex σU_pair ≫
              ((SSet.chainComplexMap (TopPair.toSSetPair.map jUPair).right R).f m ≫
                ((TopPair.toSSetPair.obj PM).chainComplexπ R).f m) := by
              rw [← hι₂, Category.assoc]
          _ = ((TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
              (SSet.chainComplexMap (TopPair.toSSetPair.map sPair).right R).f m) ≫
              ((TopPair.toSSetPair.obj PU).chainComplexπ R).f m ≫
              (SSetPair.chainComplexMap (TopPair.toSSetPair.map jUPair) R).f m := by
              rw [h₂, hι₁]
          _ = (TopPair.toSSetPair.obj PV).right.ιChainComplex σV_pair ≫
              ((SSet.chainComplexMap (TopPair.toSSetPair.map sPair).right R).f m ≫
                ((TopPair.toSSetPair.obj PU).chainComplexπ R).f m) ≫
              (SSetPair.chainComplexMap (TopPair.toSSetPair.map jUPair) R).f m := by
              simp only [Category.assoc]
          _ = _ := by
              rw [h₁]
              simp only [Category.assoc]
      · have hCσ :
            ∀ s, (TopCat.of N).toSSetObjEquiv (Opposite.op ⦋m⦌) σ s ∈ ({p x}ᶜ : Set N) :=
          fun s ↦ hj ⟨s, rfl⟩
        have hq_zero :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              qSmall.f m = 0 := by
          rw [hqSmall_app m σ hσ]
          have hmem :=
            (TopPair.mem_range_restrict_hom_app_iff PN (PN.smallSingularSubcomplex covN)
              (n := Opposite.op ⦋m⦌) ⟨σN_pair, hσN_mem⟩).2
              (by
                rw [TopPair.range_ofSubset_map]
                rintro z ⟨s, rfl⟩
                exact hCσ s)
          obtain ⟨a, ha⟩ := hmem
          have hzero :=
            ((TopPair.toSSetPair.obj PN).restrict
              (PN.smallSingularSubcomplex covN)).chainComplex_condition_f R m
          have hcomp := congrArg
            (((TopPair.toSSetPair.obj PN).restrict
              (PN.smallSingularSubcomplex covN)).left.ιChainComplex (R := R) a ≫ ·) hzero
          rw [comp_zero, ← Category.assoc, SSet.ι_chainComplexMap_f, ha] at hcomp
          exact hcomp
        have hrhs_zero :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              (ψ ≫ TopPair.singularChainComplexMap jUPair R).f m = 0 := by
          calc
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                (ψ ≫ TopPair.singularChainComplexMap jUPair R).f m
              = (((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
                  qSmall.f m) ≫
                (inv (SSetPair.chainComplexMap resExc R)).f m ≫ incV.f m ≫
                (TopPair.singularChainComplexMap sPair R).f m ≫
                (TopPair.singularChainComplexMap jUPair R).f m := by
              simp only [ψ, HomologicalComplex.comp_f, Category.assoc]
            _ = 0 := by rw [hq_zero, zero_comp]
        let πMf : ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R).X m ⟶
            (PM.singularChainComplex R).X m :=
          (PM.singularChainComplexπ R).f m
        have hlhs_step :
            ((TopCat.of N).smallSingularSubcomplex cov : SSet).ιChainComplex ⟨σ, hσ⟩ ≫
              (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R ≫
                hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R).f m =
            ((TopCat.toSSet.obj (TopCat.of N)).ιChainComplex σ ≫
              (hp.singularTransfer hfin R).f m) ≫ πMf := by
          have hc₁ := HomologicalComplex.comp_f
            (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R)
            (hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R) m
          have hc₂ : (hp.singularTransfer hfin R ≫ PM.singularChainComplexπ R).f m =
              (hp.singularTransfer hfin R).f m ≫ πMf :=
            HomologicalComplex.comp_f (hp.singularTransfer hfin R) (PM.singularChainComplexπ R) m
          rw [hc₁, hc₂, ← Category.assoc, ← Category.assoc, SSet.ι_chainComplexMap_f]
          rfl
        rw [hrhs_zero, hlhs_step, hp.ιChainComplex_singularTransfer_f, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun τ hτ ↦ ?_
        have hpτ : (TopCat.toSSet.map (TopCat.ofHom p)).app (Opposite.op ⦋m⦌) τ = σ :=
          (Set.Finite.mem_toFinset _).1 hτ
        refine ιChainComplex_singularChainComplexπ_eq_zero τ ?_
        rintro z ⟨s, rfl⟩
        intro hzx
        have hpt := congrArg (fun u ↦ (TopCat.of N).toSSetObjEquiv (Opposite.op ⦋m⦌) u s) hpτ
        rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at hpt
        change p _ = _ at hpt
        exact hCσ s (hpt.symm.trans (congrArg p hzx))
    let πM :
        HomologicalComplex.homology ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) n ⟶
        localHomology (A := ModuleCat.{0} ℤ) R ({x} : Set M) n :=
      PM.singularHomologyπ (C := ModuleCat.{0} ℤ) R n
    let πN :
        HomologicalComplex.homology ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R) n ⟶
        localHomology (A := ModuleCat.{0} ℤ) R ({p x} : Set N) n :=
      PN.singularHomologyπ (C := ModuleCat.{0} ℤ) R n
    have hhom_tr :
        ιSmall ≫ HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n ≫ πM =
          HomologicalComplex.homologyMap ψ n ≫ TopPair.singularHomologyMap jUPair R n := by
      have h₀ := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n) hψ_tr
      rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h₀
      exact (congrArg (ιSmall ≫ ·) (HomologicalComplex.homologyMap_comp
        (hp.singularTransfer hfin R) (PM.singularChainComplexπ R) n)).symm.trans h₀
    have hhom_proj :
        HomologicalComplex.homologyMap ψ n ≫ TopPair.singularHomologyMap pUPair R n =
          ιSmall ≫ πN := by
      have h₀ := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n) hψ_proj
      rw [HomologicalComplex.homologyMap_comp] at h₀
      exact h₀.trans (HomologicalComplex.homologyMap_comp
        (SSet.chainComplexMap ((TopCat.of N).smallSingularSubcomplex cov).ι R)
        (PN.singularChainComplexπ R) n)
    have hψ_inv :
        HomologicalComplex.homologyMap ψ n =
          (ιSmall ≫ πN) ≫
            (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hpU ⟨x, hxU⟩ n).inv := by
      rw [Iso.eq_comp_inv, ← hpU_eq_hom]
      exact hhom_proj
    change ιSmall ≫ HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n ≫ πM =
      ιSmall ≫ πN ≫
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hpU ⟨x, hxU⟩ n).inv ≫
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R
          hUo.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ n).hom
    rw [hhom_tr, hψ_inv, hjU_eq_hom, Category.assoc, Category.assoc]
  have hγ :
      (((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (C := ModuleCat.{0} ℤ) R n).hom
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n).hom γ)) =
      (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R
        hUo.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ n).hom
        ((localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ) R hpU ⟨x, hxU⟩ n).inv
          (((TopPair.ofSubset ({p x}ᶜ : Set (TopCat.of N))).singularHomologyπ
            (C := ModuleCat.{0} ℤ) R n).hom γ)) :=
    congrArg (fun g :
        HomologicalComplex.homology ((TopCat.toSSet.obj (TopCat.of N)).chainComplex R) n ⟶
          localHomology (A := ModuleCat.{0} ℤ) R ({x} : Set M) n ↦ g.hom γ) hgoal_hom
  have hrestrict_γ :
      localHomologyRestriction R (subset_univ {x}) n
        (((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
          (C := ModuleCat.{0} ℤ) R n).hom
          ((HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n).hom γ)) =
      (((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
        (C := ModuleCat.{0} ℤ) R n).hom
        ((HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n).hom γ)) :=
    congrArg (fun g :
        HomologicalComplex.homology ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) n ⟶
          localHomology (A := ModuleCat.{0} ℤ) R ({x} : Set M) n ↦
        g.hom ((HomologicalComplex.homologyMap (hp.singularTransfer hfin R) n).hom γ)) hrestrict_π
  exact hrestrict_γ.trans hγ

end LocalTransfer

end TauCeti.HomologicalOrientation

end
