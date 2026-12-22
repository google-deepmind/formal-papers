module

public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieAlgebra
import Mathlib.Algebra.Module.Injective
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Classification

/-!
# Pontryagin–van Kampen Vector Splitting for Locally Compact Abelian Groups

This file develops the global structure of connected commutative finite-dimensional real Lie
groups, Montgomery–Zippin properness and continuous homomorphic splitting of compact-kernel vector
quotients, and the full Pontryagin–van Kampen vector splitting theorem
$G \simeq \mathbb{R}^n \times H$ (where $H \le G$ is a closed subgroup possessing a compact open
subgroup $K \le H$, and in particular having compact identity component) for locally compact
Hausdorff abelian topological groups.

## Main declarations

* `TopologicalAddGroup.exists_continuousAddEquiv_quotient_discrete`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.exists_continuousMulEquiv_euclidean_prod_torus`,
  `TopologicalGroup.IsFiniteDimRealLieGroup.exists_continuousMulEquiv_torus`: classification of
  discrete quotients of finite-dimensional real vector spaces and connected commutative real Lie
  groups as $\mathbb{R}^a \times \mathbb{T}^b$.
* `TopologicalGroup.isProperMap_of_isOpenMap_compact_ker`,
  `TopologicalGroup.exists_continuousMonoidHom_section_of_compact_ker`,
  `TopologicalGroup.exists_continuousMulEquiv_prod_of_compact_ker`: properness and continuous
  homomorphic section of open surjective projections $G \to \mathbb{R}^n$ with compact kernel.
* `TopologicalGroup.exists_vectorSplitting`, `TopologicalAddGroup.exists_vectorSplitting`,
  `TopologicalGroup.exists_vectorSplitting_compact_connectedComponent`,
  `TopologicalAddGroup.exists_vectorSplitting_compact_connectedComponent`: the Pontryagin–van
  Kampen vector splitting theorem in multiplicative and additive forms.
* `TopologicalGroup.exists_vectorSplitting_of_connectedSpace`,
  `TopologicalAddGroup.exists_vectorSplitting_of_connectedSpace`,
  `TopologicalGroup.exists_continuousMulEquiv_euclidean_of_connectedSpace`,
  `TopologicalAddGroup.exists_continuousAddEquiv_euclidean_of_connectedSpace`: connected locally
  compact abelian structure $G \simeq \mathbb{R}^n \times C$ ($C$ compact connected) and
  compact-free Euclidean characterization.
* `TopologicalAddGroup.exists_vectorSplitting_real_prod_torus_prod_int`,
  `TopologicalAddGroup.not_exists_continuousAddEquiv_euclidean_unitAddCircle`,
  `TopologicalAddGroup.not_locallyCompactSpace_nat_arrow_real`,
  `TopologicalAddGroup.not_exists_vectorSplitting_nat_arrow_real`: nontrivial mixed-type splitting
  witness and sharpness of the compact-free and local-compactness hypotheses.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold Pointwise Topology

universe u

/-! ### Section 1: Discrete Subgroups of Vector Spaces and Connected Abelian Lie Groups -/

namespace TopologicalAddGroup

private def prodContinuousAddEquiv {A₁ B₁ A₂ B₂ : Type*}
    [AddCommGroup A₁] [TopologicalSpace A₁] [AddCommGroup B₁] [TopologicalSpace B₁]
    [AddCommGroup A₂] [TopologicalSpace A₂] [AddCommGroup B₂] [TopologicalSpace B₂]
    (e₁ : A₁ ≃ₜ+ B₁) (e₂ : A₂ ≃ₜ+ B₂) : (A₁ × A₂) ≃ₜ+ (B₁ × B₂) where
  toAddEquiv := AddEquiv.prodCongr e₁.toAddEquiv e₂.toAddEquiv
  continuous_toFun := (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

private def quotientProdOfIsCompl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : AddSubgroup E) (V W : Submodule ℝ E) (hVW : IsCompl V W)
    (hΛV : (Λ : Set E) ⊆ V) :
    (E ⧸ Λ) ≃ₜ+ (W × (V ⧸ Λ.comap V.subtype.toAddMonoidHom)) :=
  let ΛV : AddSubgroup V := Λ.comap V.subtype.toAddMonoidHom
  let eWV : (W × V) ≃L[ℝ] E := (W.prodEquivOfIsCompl V hVW.symm).toContinuousLinearEquiv
  let f : E →+ W × (V ⧸ ΛV) :=
    { toFun := fun x ↦ ((eWV.symm x).1, QuotientAddGroup.mk (eWV.symm x).2)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [QuotientAddGroup.mk_add] }
  have hf_cont : Continuous f :=
    (continuous_fst.comp eWV.symm.continuous).prodMk
      (QuotientAddGroup.continuous_mk.comp (continuous_snd.comp eWV.symm.continuous))
  have hf_open : IsOpenMap f :=
    (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe).comp eWV.symm.toHomeomorph.isOpenMap
  have hf_surj : Surjective f := fun ⟨w, q⟩ ↦
    let ⟨v, hv⟩ := QuotientAddGroup.mk_surjective q
    ⟨eWV (w, v), by simp [f, hv]⟩
  have hf_ker : f.ker = Λ := by
    ext x
    constructor
    · intro hx
      have hw0 : (eWV.symm x).1 = 0 := congrArg Prod.fst hx
      have hvΛ : (eWV.symm x).2 ∈ ΛV :=
        (QuotientAddGroup.eq_zero_iff (eWV.symm x).2).mp (congrArg Prod.snd hx)
      have hpair : eWV.symm x = (0, (eWV.symm x).2) := Prod.ext hw0 rfl
      have hx_eq : x = ((eWV.symm x).2 : E) := by
        calc x = eWV (eWV.symm x) := (eWV.apply_symm_apply x).symm
          _ = eWV (0, (eWV.symm x).2) := by rw [hpair]
          _ = ((eWV.symm x).2 : E) := by simp [eWV]
      exact hx_eq ▸ hvΛ
    · intro hx
      have hxV : x ∈ V := hΛV hx
      have heWV0 : eWV (0, ⟨x, hxV⟩) = x := by
        change (0 : E) + x = x; exact zero_add x
      have hsymm : eWV.symm x = (0, ⟨x, hxV⟩) :=
        eWV.injective ((eWV.apply_symm_apply x).trans heWV0.symm)
      change ((eWV.symm x).1, (QuotientAddGroup.mk (eWV.symm x).2 : V ⧸ ΛV)) = (0, 0)
      rw [hsymm]
      exact Prod.ext rfl ((QuotientAddGroup.eq_zero_iff (⟨x, hxV⟩ : V)).mpr hx)
  let eAlg : (E ⧸ Λ) ≃+ (W × (V ⧸ ΛV)) :=
    (QuotientAddGroup.quotientAddEquivOfEq hf_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj)
  have he_inv_cont : Continuous eAlg.symm :=
    (hf_open.isQuotientMap hf_cont hf_surj).continuous_iff.mpr <| by
      have hcomp : eAlg.symm ∘ f = (QuotientAddGroup.mk : E → E ⧸ Λ) :=
        funext fun x ↦ eAlg.injective <| by rw [Function.comp_apply, eAlg.apply_symm_apply]; rfl
      exact show Continuous (eAlg.symm ∘ f) from hcomp ▸ QuotientAddGroup.continuous_mk
  { eAlg with
    continuous_toFun := (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.mpr hf_cont
    continuous_invFun := he_inv_cont }

/-- **Structure of quotients of finite-dimensional real vector spaces by discrete subgroups**:
every quotient `E ⧸ Λ` of a finite-dimensional real normed vector space `E` by a discrete additive
subgroup `Λ` is topologically isomorphic to `(Fin a → ℝ) × (Fin b → UnitAddCircle)` with
`a + b = Module.finrank ℝ E`. -/
theorem exists_continuousAddEquiv_quotient_discrete {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Λ : AddSubgroup E) [DiscreteTopology Λ] :
    ∃ a b : ℕ, a + b = Module.finrank ℝ E ∧
      Nonempty ((E ⧸ Λ) ≃ₜ+ (Fin a → ℝ) × (Fin b → UnitAddCircle)) := by
  let V : Submodule ℝ E := Submodule.span ℝ (Λ : Set E)
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let eQuot := quotientProdOfIsCompl Λ V W hVW Submodule.subset_span
  let ΛV : AddSubgroup V := Λ.comap V.subtype.toAddMonoidHom
  have _ : DiscreteTopology ΛV :=
    DiscreteTopology.preimage_of_continuous_injective (Λ : Set E) continuous_subtypeVal
      V.injective_subtype
  have hspan_mem : ∀ x : E, x ∈ Submodule.span ℝ (Λ : Set E) →
      ∀ hxV : x ∈ V, (⟨x, hxV⟩ : V) ∈ Submodule.span ℝ (ΛV : Set V) := fun x hx ↦
    Submodule.span_induction
      (fun y hy _ ↦ Submodule.subset_span (show (⟨y, Submodule.subset_span hy⟩ : V) ∈ ΛV from hy))
      (fun _ ↦ Submodule.zero_mem _)
      (fun y₁ y₂ _ _ ih₁ ih₂ _ ↦ by
        have hy₁ : y₁ ∈ V := ‹_›
        have hy₂ : y₂ ∈ V := ‹_›
        have hsum : (⟨y₁ + y₂, V.add_mem hy₁ hy₂⟩ : V) = ⟨y₁, hy₁⟩ + ⟨y₂, hy₂⟩ := rfl
        exact hsum ▸ Submodule.add_mem _ (ih₁ hy₁) (ih₂ hy₂))
      (fun r y _ ih _ ↦ by
        have hy : y ∈ V := ‹_›
        have hsm : (⟨r • y, V.smul_mem r hy⟩ : V) = r • ⟨y, hy⟩ := rfl
        exact hsm ▸ Submodule.smul_mem _ r (ih hy))
      hx
  have hspan_V : Submodule.span ℝ (ΛV : Set V) = ⊤ :=
    eq_top_iff.mpr fun v _ ↦ hspan_mem v.val v.property v.property
  have _ : IsZLattice ℝ ΛV.toIntSubmodule :=
    { span_top := by simpa [AddSubgroup.coe_toIntSubmodule] using hspan_V }
  have _ : Module.Free ℤ ΛV.toIntSubmodule := ZLattice.module_free ℝ ΛV.toIntSubmodule
  have _ : Module.Finite ℤ ΛV.toIntSubmodule := ZLattice.module_finite ℝ ΛV.toIntSubmodule
  let eW : W ≃ₜ+ (Fin (Module.finrank ℝ W) → ℝ) :=
    (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv.toContinuousAddEquiv
  let bLat : Module.Basis (Fin (Module.finrank ℝ V)) ℤ ΛV.toIntSubmodule :=
    Module.finBasisOfFinrankEq ℤ ΛV.toIntSubmodule (ZLattice.rank ℝ ΛV.toIntSubmodule)
  exact ⟨Module.finrank ℝ W, Module.finrank ℝ V, Submodule.finrank_add_eq_of_isCompl hVW.symm,
    ⟨eQuot.trans (prodContinuousAddEquiv eW bLat.quotientLatticeEquiv)⟩⟩

end TopologicalAddGroup

namespace TopologicalGroup

/-- **Classification of connected commutative finite-dimensional real Lie groups**: every
preconnected Hausdorff finite-dimensional smooth real commutative Lie group `G` is topologically
isomorphic to `Multiplicative (Fin a → ℝ) × (Fin b → Circle)` for some `a b : ℕ`. -/
theorem IsFiniteDimRealLieGroup.exists_continuousMulEquiv_euclidean_prod_torus
    {G : Type*} [CommGroup G] [TopologicalSpace G] [PreconnectedSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    ∃ a b : ℕ, Nonempty (G ≃ₜ* Multiplicative (Fin a → ℝ) × (Fin b → Circle)) := by
  rw [isFiniteDimRealLieGroup_iff] at hG
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  rw [hasSmoothRealLieStructure_iff] at hLie
  let _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hLie
  have _ : IsTopologicalGroup G :=
    { continuous_mul := (contMDiff_mul (𝓡 d) ∞).continuous
      continuous_inv := (contMDiff_inv (𝓡 d) ∞).continuous }
  have _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
  let eLie := TauCeti.lieExpQuotientKerContinuousAddEquiv (I := 𝓡 d) (G := G)
  obtain ⟨a, b, _, ⟨eSplit⟩⟩ :=
    TopologicalAddGroup.exists_continuousAddEquiv_quotient_discrete
      (TauCeti.lieExpAddMonoidHom (I := 𝓡 d) (G := G)).ker
  let eTorus : (Fin a → ℝ) × (Fin b → UnitAddCircle) ≃ₜ+
      (Fin a → ℝ) × Additive (Fin b → Circle) :=
    { toAddEquiv := AddEquiv.prodCongr (AddEquiv.refl (Fin a → ℝ))
        TauCeti.unitAddTorusEquivPiCircle.toAddEquiv
      continuous_toFun := continuous_fst.prodMk
        (TauCeti.unitAddTorusEquivPiCircle.continuous.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp continuous_snd) }
  let eAdd : Additive G ≃ₜ+ (Fin a → ℝ) × Additive (Fin b → Circle) :=
    (eLie.symm.trans eSplit).trans eTorus
  exact ⟨a, b, ⟨{
    toFun := fun g ↦
      (Multiplicative.ofAdd (eAdd (Additive.ofMul g)).1,
        Additive.toMul (eAdd (Additive.ofMul g)).2)
    invFun := fun p ↦
      Additive.toMul (eAdd.symm (Multiplicative.toAdd p.1, Additive.ofMul p.2))
    left_inv := fun g ↦ by simp
    right_inv := fun ⟨x, z⟩ ↦ by simp
    map_mul' := fun g₁ g₂ ↦ by
      rw [ofMul_mul, map_add]; exact Prod.ext (by simp [ofAdd_add]) (by simp [toMul_add])
    continuous_toFun :=
      (continuous_ofAdd.comp (continuous_fst.comp (eAdd.continuous.comp continuous_ofMul))).prodMk
        (continuous_toMul.comp (continuous_snd.comp (eAdd.continuous.comp continuous_ofMul)))
    continuous_invFun :=
      continuous_toMul.comp (eAdd.symm.continuous.comp
        ((continuous_toAdd.comp continuous_fst).prodMk (continuous_ofMul.comp continuous_snd))) }⟩⟩

/-- **Classification of compact connected commutative finite-dimensional real Lie groups**: every
compact preconnected Hausdorff finite-dimensional smooth real commutative Lie group `G` is
topologically isomorphic to a finite torus `Fin b → Circle`. -/
theorem IsFiniteDimRealLieGroup.exists_continuousMulEquiv_torus
    {G : Type*} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [PreconnectedSpace G]
    (hG : IsFiniteDimRealLieGroup G) :
    ∃ b : ℕ, Nonempty (G ≃ₜ* (Fin b → Circle)) := by
  rw [isFiniteDimRealLieGroup_iff] at hG
  obtain ⟨hT2, d, cs, hLie⟩ := hG
  rw [hasSmoothRealLieStructure_iff] at hLie
  let _ := hT2; let _ := cs
  have _ : LieGroup (𝓡 d) ∞ G := hLie
  exact ⟨Module.finrank ℝ (EuclideanSpace ℝ (Fin d)),
    TauCeti.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d) (G := G)⟩

end TopologicalGroup

/-! ### Section 2: Continuous Splitting of Compact-Kernel Vector Quotients -/

namespace TopologicalGroup

private def splitContinuousMulEquivOfRightInverse {G Q : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup Q] [TopologicalSpace Q]
    (π : G →ₜ* Q) (s : Q →ₜ* G) (hπs : ∀ x : Q, π (s x) = x) :
    G ≃ₜ* Q × π.toMonoidHom.ker :=
  have hmem : ∀ g : G, g * (s (π g))⁻¹ ∈ π.toMonoidHom.ker := fun g ↦ by
    change π (g * (s (π g))⁻¹) = 1; rw [map_mul, map_inv, hπs, mul_inv_cancel]
  { toFun := fun g ↦ (π g, ⟨g * (s (π g))⁻¹, hmem g⟩)
    invFun := fun p ↦ s p.1 * p.2.val
    left_inv := fun g ↦ by simp [mul_comm (s (π g))]
    right_inv := fun ⟨x, k, hk⟩ ↦ by
      have hπk : π k = 1 := hk
      have hπ_prod : π (s x * k) = x := by rw [map_mul, hπs, hπk, mul_one]
      refine Prod.ext hπ_prod (Subtype.ext ?_)
      change s x * k * (s (π (s x * k)))⁻¹ = k
      rw [hπ_prod, mul_comm (s x) k, mul_inv_cancel_right]
    map_mul' := fun g₁ g₂ ↦ by
      refine Prod.ext (map_mul π g₁ g₂) (Subtype.ext ?_)
      change g₁ * g₂ * (s (π (g₁ * g₂)))⁻¹ = (g₁ * (s (π g₁))⁻¹) * (g₂ * (s (π g₂))⁻¹)
      rw [map_mul, map_mul, mul_inv_rev]; ac_rfl
    continuous_toFun :=
      π.continuous.prodMk
        ((continuous_id.mul (continuous_inv.comp (s.continuous.comp π.continuous))).subtype_mk _)
    continuous_invFun :=
      (s.continuous.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd) }

/-- Every continuous, open, surjective homomorphism `π : G →* Q` between topological groups with
compact kernel `CompactSpace π.ker` is a proper map (`IsProperMap π`). -/
theorem isProperMap_of_isOpenMap_compact_ker {G Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q]
    (π : G →* Q) (hπ_cont : Continuous π) (hπ_open : IsOpenMap π) (hπ_surj : Surjective π)
    (hK : CompactSpace π.ker) : IsProperMap π := by
  have hK_comp : IsCompact (π.ker : Set G) := isCompact_iff_compactSpace.mpr hK
  have hquot : IsQuotientMap π := hπ_open.isQuotientMap hπ_cont hπ_surj
  have hclosed : IsClosedMap π := by
    intro F hF
    rw [← hquot.isClosed_preimage]
    have hpre : π ⁻¹' (π '' F) = F * (π.ker : Set G) := by
      ext g
      constructor
      · rintro ⟨f, hfF, hfg⟩
        refine ⟨f, hfF, f⁻¹ * g, ?_, mul_inv_cancel_left f g⟩
        change π (f⁻¹ * g) = 1; rw [map_mul, map_inv, hfg, inv_mul_cancel]
      · rintro ⟨f, hfF, k, hk, rfl⟩
        exact ⟨f, hfF, by rw [map_mul, show π k = 1 from hk, mul_one]⟩
    rw [hpre]
    exact hF.mul_right_of_isCompact hK_comp
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hπ_cont, hclosed, fun y ↦ ?_⟩
  obtain ⟨g₀, rfl⟩ := hπ_surj y
  have hfib : π ⁻¹' {π g₀} = (g₀ * ·) '' (π.ker : Set G) := by
    ext g
    constructor
    · intro hg
      refine ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩
      change π (g₀⁻¹ * g) = 1; rw [map_mul, map_inv, show π g = π g₀ from hg, inv_mul_cancel]
    · rintro ⟨k, hk, rfl⟩
      change π (g₀ * k) = π g₀; rw [map_mul, show π k = 1 from hk, mul_one]
  rw [hfib]
  exact hK_comp.image (continuous_const_mul g₀)

private lemma isFiniteDimRealLieGroup_multiplicative_pi_real (n : ℕ) :
    IsFiniteDimRealLieGroup (Multiplicative (Fin n → ℝ)) := by
  have hnss : HasNoSmallSubgroups (Multiplicative (Fin n → ℝ)) := by
    let U : Set (Multiplicative (Fin n → ℝ)) :=
      ⋂ i : Fin n, {x : Multiplicative (Fin n → ℝ) | |(Multiplicative.toAdd x) i| < 1}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_abs.comp ((continuous_apply i).comp continuous_toAdd))
          continuous_const
    refine ⟨U, hU_open.mem_nhds (mem_iInter.mpr fun _ ↦ by simp),
      fun H hHU ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
    suffices h0 : Multiplicative.toAdd x = 0 from Multiplicative.toAdd.injective h0
    ext i
    by_contra hne
    have hpos : 0 < |(Multiplicative.toAdd x) i| := abs_pos.mpr hne
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |(Multiplicative.toAdd x) i|)
    have hlt : |(Multiplicative.toAdd (x ^ k)) i| < 1 := mem_iInter.mp (hHU (H.pow_mem hx k)) i
    rw [toAdd_pow, Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hlt
    linarith [(div_lt_iff₀ hpos).mp hk]
  exact isFiniteDimRealLieGroup_of_hasNoSmallSubgroups hnss

private lemma isAlmostConnected_of_compact_ker_quotient {E Q : Type*}
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [LocallyCompactSpace E]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [PreconnectedSpace Q]
    (f : E →* Q) (hf_quot : IsQuotientMap f) (hK : CompactSpace f.ker) :
    IsAlmostConnected E := by
  rw [isAlmostConnected_iff]
  let N₀ := Subgroup.connectedComponentOfOne E
  obtain ⟨U, hU_comp, _⟩ :=
    exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace (G := E ⧸ N₀) Filter.univ_mem
  let H : OpenSubgroup E := U.comap (QuotientGroup.mk' N₀) QuotientGroup.continuous_mk
  let S : Set E := (H : Set E) * (f.ker : Set E)
  have hS_sat : f ⁻¹' (f '' S) = S := by
    refine Subset.antisymm ?_ (subset_preimage_image f S)
    rintro e ⟨_, ⟨h, hh, k, hk, rfl⟩, hse⟩
    refine ⟨h, hh, h⁻¹ * e, ?_, mul_inv_cancel_left h e⟩
    change f (h⁻¹ * e) = 1
    rw [map_mul, map_inv, ← hse, map_mul, show f k = 1 from hk, mul_one, inv_mul_cancel]
  let VQ : OpenSubgroup Q :=
    { carrier := f '' S
      one_mem' := ⟨1, ⟨1, H.one_mem, 1, f.ker.one_mem, mul_one 1⟩, map_one f⟩
      mul_mem' := by
        rintro _ _ ⟨_, ⟨h₁, hh₁, k₁, hk₁, rfl⟩, rfl⟩ ⟨_, ⟨h₂, hh₂, k₂, hk₂, rfl⟩, rfl⟩
        exact ⟨h₁ * h₂, ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, 1, f.ker.one_mem, mul_one _⟩,
          by simp [show f k₁ = 1 from hk₁, show f k₂ = 1 from hk₂]⟩
      inv_mem' := by
        rintro _ ⟨_, ⟨h, hh, k, hk, rfl⟩, rfl⟩
        exact ⟨h⁻¹, ⟨h⁻¹, H.inv_mem hh, 1, f.ker.one_mem, mul_one _⟩,
          by simp [show f k = 1 from hk]⟩
      isOpen' := hf_quot.isOpen_preimage.mp (by rw [hS_sat]; exact H.isOpen.mul_right) }
  have hVQ_set : f '' S = Set.univ :=
    (isClopen_iff.mp ⟨VQ.isClosed, VQ.isOpen⟩).resolve_left
      (fun h ↦ Set.notMem_empty (1 : Q) (h ▸ VQ.one_mem))
  have hS_univ : S = Set.univ := hS_sat.symm.trans (by rw [hVQ_set, preimage_univ])
  rw [← isCompact_univ_iff]
  have huniv_eq : (Set.univ : Set (E ⧸ N₀)) =
      (U : Set (E ⧸ N₀)) * ((QuotientGroup.mk : E → E ⧸ N₀) '' (f.ker : Set E)) := by
    ext q
    simp only [mem_univ, true_iff]
    obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h, hh, k, hk, rfl⟩ : e ∈ S := hS_univ ▸ mem_univ e
    exact ⟨QuotientGroup.mk h, hh, QuotientGroup.mk k, ⟨k, hk, rfl⟩, rfl⟩
  rw [huniv_eq]
  exact (isCompact_iff_compactSpace.mpr hU_comp).mul
    ((isCompact_iff_compactSpace.mpr hK).image QuotientGroup.continuous_mk)

private lemma exists_section_of_lie_surjective {L : Type u} [CommGroup L] [TopologicalSpace L]
    [IsTopologicalGroup L] {n : ℕ} (hL_lie : IsFiniteDimRealLieGroup L)
    (q : L →ₜ* Multiplicative (Fin n → ℝ)) (hq_surj : Surjective q)
    (L₀ : OpenSubgroup L) (hL₀_eq : L₀.toSubgroup = Subgroup.connectedComponentOfOne L)
    [CompactSpace (L ⧸ L₀.toSubgroup)] :
    ∃ sL : Multiplicative (Fin n → ℝ) →ₜ* L, ∀ x, q (sL x) = x := by
  have _ : DiscreteTopology (L ⧸ L₀.toSubgroup) := QuotientGroup.discreteTopology L₀.isOpen
  have _ : Finite (L ⧸ L₀.toSubgroup) := finite_of_compact_of_discrete
  have _ : Fintype (L ⧸ L₀.toSubgroup) := Fintype.ofFinite (L ⧸ L₀.toSubgroup)
  let mL : ℕ := Fintype.card (L ⧸ L₀.toSubgroup)
  have hmL_pos : 0 < (mL : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have _ : PreconnectedSpace L₀ :=
    Subtype.preconnectedSpace (s := (L₀ : Set L))
      (show IsPreconnected (L₀ : Set L) from
        congrArg SetLike.coe hL₀_eq ▸ isPreconnected_connectedComponent)
  obtain ⟨a, b, ⟨eL₀⟩⟩ := (hL_lie.openSubgroup L₀).exists_continuousMulEquiv_euclidean_prod_torus
  have hq_torus : ∀ z : Fin b → Circle, q (eL₀.symm (1, z)).val = 1 := fun z ↦ by
    suffices h0 : Multiplicative.toAdd (q (eL₀.symm (1, z)).val) = 0 from
      Multiplicative.toAdd.injective h0
    ext i; by_contra hne
    have hpos : 0 < |(Multiplicative.toAdd (q (eL₀.symm (1, z)).val)) i| := abs_pos.mpr hne
    let φT : (Fin b → Circle) → ℝ := fun w ↦ (Multiplicative.toAdd (q (eL₀.symm (1, w)).val)) i
    have hφT_cont : Continuous φT := (continuous_apply i).comp (continuous_toAdd.comp
      (q.continuous.comp (continuous_subtypeVal.comp
        (eL₀.symm.continuous.comp (continuous_const.prodMk continuous_id)))))
    obtain ⟨R, hR⟩ := (isCompact_range hφT_cont).isBounded.subset_closedBall 0
    obtain ⟨k, hk⟩ := exists_nat_gt ((|R| + 1) / |φT z|)
    have hzk : φT (z ^ k) = (k : ℝ) * φT z := by
      have hpair : ((1 : Multiplicative (Fin a → ℝ)), z ^ k) = (1, z) ^ k := by simp
      change (Multiplicative.toAdd (q ((eL₀.symm (1, z ^ k)).val))) i = _
      rw [hpair, map_pow, Subgroup.coe_pow, map_pow, toAdd_pow, Pi.smul_apply, nsmul_eq_mul]
    have hmem : φT (z ^ k) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨z ^ k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, hzk, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg k)] at hmem
    linarith [(div_lt_iff₀ hpos).mp hk, le_abs_self R]
  let ψ : (Fin a → ℝ) →+ (Fin n → ℝ) :=
    { toFun := fun w ↦ Multiplicative.toAdd (q (eL₀.symm (Multiplicative.ofAdd w, 1)).val)
      map_zero' := by simp [hq_torus 1]
      map_add' := fun w₁ w₂ ↦ by
        have hp : (Multiplicative.ofAdd (w₁ + w₂), (1 : Fin b → Circle)) =
            (Multiplicative.ofAdd w₁, 1) * (Multiplicative.ofAdd w₂, 1) := by simp [ofAdd_add]
        change Multiplicative.toAdd (q (eL₀.symm (Multiplicative.ofAdd (w₁ + w₂), 1)).val) = _
        rw [hp, map_mul, Subgroup.coe_mul, map_mul, toAdd_mul] }
  have hψ_cont : Continuous ψ := continuous_toAdd.comp (q.continuous.comp
    (continuous_subtypeVal.comp
      (eL₀.symm.continuous.comp (continuous_ofAdd.prodMk continuous_const))))
  have hψ_surj : Surjective ψ := fun v ↦ by
    obtain ⟨l, hl⟩ := hq_surj (Multiplicative.ofAdd ((1 / (mL : ℝ)) • v))
    have hl_L₀ : l ^ mL ∈ L₀ := by
      change l ^ mL ∈ L₀.toSubgroup
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_card_eq_one
    let p₀ := eL₀ ⟨l ^ mL, hl_L₀⟩
    refine ⟨Multiplicative.toAdd p₀.1, ?_⟩
    have hsymm : (eL₀.symm (p₀.1, 1)).val * (eL₀.symm (1, p₀.2)).val = l ^ mL := by
      have h1 : eL₀.symm (p₀.1, 1) * eL₀.symm (1, p₀.2) = ⟨l ^ mL, hl_L₀⟩ := by
        rw [← map_mul, show (p₀.1, (1 : Fin b → Circle)) * (1, p₀.2) = p₀ by simp]
        exact eL₀.symm_apply_apply _
      exact congrArg Subtype.val h1
    have hq_eq : q (eL₀.symm (p₀.1, 1)).val = q (l ^ mL) := by
      calc q (eL₀.symm (p₀.1, 1)).val
          = q (eL₀.symm (p₀.1, 1)).val * q (eL₀.symm (1, p₀.2)).val := by
              rw [hq_torus p₀.2, mul_one]
        _ = q ((eL₀.symm (p₀.1, 1)).val * (eL₀.symm (1, p₀.2)).val) := (map_mul q _ _).symm
        _ = q (l ^ mL) := by rw [hsymm]
    change Multiplicative.toAdd (q (eL₀.symm (p₀.1, 1)).val) = v
    rw [hq_eq, map_pow, hl, toAdd_pow, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_one_div_cancel hmL_pos.ne', one_smul]
  obtain ⟨σ, hσ⟩ := (ψ.toRealLinearMap hψ_cont).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hψ_surj)
  refine ⟨{
    toFun := fun x ↦ (eL₀.symm (Multiplicative.ofAdd (σ (Multiplicative.toAdd x)), 1)).val
    map_one' := by simp
    map_mul' := fun x y ↦ by
      rw [toAdd_mul, map_add, ofAdd_add]
      have hp : (Multiplicative.ofAdd (σ (Multiplicative.toAdd x)) *
          Multiplicative.ofAdd (σ (Multiplicative.toAdd y)), (1 : Fin b → Circle)) =
          (Multiplicative.ofAdd (σ (Multiplicative.toAdd x)), 1) *
          (Multiplicative.ofAdd (σ (Multiplicative.toAdd y)), 1) := by simp
      rw [hp, map_mul, Subgroup.coe_mul]
    continuous_toFun := continuous_subtypeVal.comp (eL₀.symm.continuous.comp
      ((continuous_ofAdd.comp (σ.continuous.comp continuous_toAdd)).prodMk continuous_const)) },
    fun x ↦ Multiplicative.toAdd.injective (DFunLike.congr_fun hσ (Multiplicative.toAdd x))⟩

/-- **Continuous splitting of compact-kernel vector quotients (Montgomery–Zippin)**: if `G` is a
locally compact Hausdorff abelian topological group and `π : G →ₜ* Multiplicative (Fin n → ℝ)` is
an open surjective continuous homomorphism with compact kernel `CompactSpace π.toMonoidHom.ker`,
then `π` admits a continuous homomorphic right inverse `s : Multiplicative (Fin n → ℝ) →ₜ* G`
satisfying `π.comp s = ContinuousMonoidHom.id _`. -/
theorem exists_continuousMonoidHom_section_of_compact_ker {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {n : ℕ}
    (π : G →ₜ* Multiplicative (Fin n → ℝ)) (hπ_open : IsOpenMap π) (hπ_surj : Surjective π)
    (hK : CompactSpace π.toMonoidHom.ker) :
    ∃ s : Multiplicative (Fin n → ℝ) →ₜ* G,
      π.comp s = ContinuousMonoidHom.id (Multiplicative (Fin n → ℝ)) := by
  have hπ_proper : IsProperMap π :=
    isProperMap_of_isOpenMap_compact_ker π.toMonoidHom π.continuous hπ_open hπ_surj hK
  have hK_comp : IsCompact (π.toMonoidHom.ker : Set G) := isCompact_iff_compactSpace.mpr hK
  let 𝒮 : Set (Subgroup G) :=
    {E : Subgroup G | IsClosed (E : Set G) ∧ ∀ x : Multiplicative (Fin n → ℝ), ∃ e ∈ E, π e = x}
  let 𝒮od : Set (Subgroup G)ᵒᵈ := {E : (Subgroup G)ᵒᵈ | OrderDual.ofDual E ∈ 𝒮}
  have htop_mem : OrderDual.toDual (⊤ : Subgroup G) ∈ 𝒮od :=
    ⟨isClosed_univ, fun x ↦ let ⟨g, hg⟩ := hπ_surj x; ⟨g, trivial, hg⟩⟩
  have hzorn : ∀ 𝒞 ⊆ 𝒮od, IsChain (· ≤ ·) 𝒞 → ∀ E₀ ∈ 𝒞, ∃ B ∈ 𝒮od, ∀ E ∈ 𝒞, E ≤ B := by
    intro 𝒞 h𝒞 hchain E₀ hE₀
    let 𝒞₀ : Set (Subgroup G) := OrderDual.ofDual '' 𝒞
    refine ⟨OrderDual.toDual (sInf 𝒞₀), ⟨?_, fun x ↦ ?_⟩, fun E hE ↦
      sInf_le (Set.mem_image_of_mem OrderDual.ofDual hE)⟩
    · change IsClosed ((sInf 𝒞₀ : Subgroup G) : Set G)
      rw [Subgroup.coe_sInf]
      exact isClosed_biInter fun B hB ↦ by rcases hB with ⟨E, hE, rfl⟩; exact (h𝒞 hE).1
    · obtain ⟨g₀, rfl⟩ := hπ_surj x
      let Kcoset : Set G := (g₀ * ·) '' (π.toMonoidHom.ker : Set G)
      have hKcoset_comp : IsCompact Kcoset := hK_comp.image (continuous_const_mul g₀)
      let cType := {E : (Subgroup G)ᵒᵈ // E ∈ 𝒞}
      have _ : Nonempty cType := ⟨⟨E₀, hE₀⟩⟩
      let F : cType → Set G := fun i ↦ ((OrderDual.ofDual i.val : Subgroup G) : Set G) ∩ Kcoset
      have hF_nonempty : ∀ i : cType, (F i).Nonempty := fun i ↦ by
        obtain ⟨e, heE, heπ⟩ := (h𝒞 i.property).2 (π g₀)
        refine ⟨e, heE, g₀⁻¹ * e, ?_, mul_inv_cancel_left g₀ e⟩
        change π (g₀⁻¹ * e) = 1; rw [map_mul, map_inv, heπ, inv_mul_cancel]
      have hF_comp : ∀ i : cType, IsCompact (F i) :=
          fun i ↦ hKcoset_comp.inter_left (h𝒞 i.property).1
      have hF_dir : Directed (· ⊇ ·) F := fun i j ↦ by
        rcases hchain.total i.property j.property with hij | hji
        · exact ⟨j, inter_subset_inter_left Kcoset (SetLike.coe_subset_coe.mpr hij), fun _ h ↦ h⟩
        · exact ⟨i, fun _ h ↦ h, inter_subset_inter_left Kcoset (SetLike.coe_subset_coe.mpr hji)⟩
      obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        F hF_dir hF_nonempty hF_comp (fun i ↦ (hF_comp i).isClosed)
      have he_inf : e ∈ sInf 𝒞₀ := Subgroup.mem_sInf.mpr fun B hB ↦ by
        rcases hB with ⟨E, hE, rfl⟩; exact (mem_iInter.mp he ⟨E, hE⟩).1
      obtain ⟨k, hk, rfl⟩ := (mem_iInter.mp he ⟨E₀, hE₀⟩).2
      exact ⟨g₀ * k, he_inf, by rw [map_mul, show π k = 1 from hk, mul_one]⟩
  obtain ⟨Eod, _, hE_max⟩ := zorn_le_nonempty₀ 𝒮od hzorn (OrderDual.toDual ⊤) htop_mem
  let E : Subgroup G := OrderDual.ofDual Eod
  have hE_mem : E ∈ 𝒮 := hE_max.prop
  have hE_closed : IsClosed (E : Set G) := hE_mem.1
  have _ : LocallyCompactSpace E := hE_closed.locallyCompactSpace
  let πE : E →ₜ* Multiplicative (Fin n → ℝ) := π.comp ⟨E.subtype, continuous_subtypeVal⟩
  have hπE_surj : Surjective πE := fun x ↦ let ⟨e, heE, heπ⟩ := hE_mem.2 x; ⟨⟨e, heE⟩, heπ⟩
  have hπE_closed : IsClosedMap πE :=
    hπ_proper.isClosedMap.comp hE_closed.isClosedEmbedding_subtypeVal.isClosedMap
  have hπE_quot : IsQuotientMap πE := hπE_closed.isQuotientMap πE.continuous hπE_surj
  have hKE_comp : CompactSpace πE.toMonoidHom.ker := isCompact_iff_compactSpace.mp
    (hE_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK_comp)
  have _ : PreconnectedSpace (Multiplicative (Fin n → ℝ)) := preconnectedSpace_iff_univ.mpr <| by
    rw [← Multiplicative.ofAdd.surjective.range_eq, ← image_univ]
    exact isPreconnected_univ.image _ continuous_ofAdd.continuousOn
  have hKE_triv : πE.toMonoidHom.ker = ⊥ := by
    by_contra hne
    obtain ⟨e₀, he₀_ker, he₀_ne⟩ : ∃ e₀ : E, e₀ ∈ πE.toMonoidHom.ker ∧ e₀ ≠ 1 := by
      by_contra hall; push Not at hall; exact hne (eq_bot_iff.mpr fun e he ↦ hall e he)
    have hE_ac : IsAlmostConnected E :=
      isAlmostConnected_of_compact_ker_quotient πE.toMonoidHom hπE_quot hKE_comp
    obtain ⟨J, _, _, _, N, hN_lie, _, _, hN_small⟩ := gleason_yamabe_admitsLieApproximation hE_ac
    obtain ⟨j₀, hj₀⟩ := hN_small ({e₀}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds he₀_ne.symm)
    let M : Subgroup E := N j₀
    have he₀_notM : e₀ ∉ M := fun hm ↦ hj₀ hm rfl
    let eQ_alg := QuotientGroup.quotientKerEquivOfSurjective πE.toMonoidHom hπE_surj
    have heQ_inv_cont : Continuous eQ_alg.symm := hπE_quot.continuous_iff.mpr <| by
      have hcomp : eQ_alg.symm ∘ πE = (QuotientGroup.mk : E → E ⧸ πE.toMonoidHom.ker) :=
        funext fun x ↦ eQ_alg.injective (by simp [eQ_alg]; rfl)
      exact show Continuous (eQ_alg.symm ∘ πE) from hcomp ▸ QuotientGroup.continuous_mk
    let eQ_KE : (E ⧸ πE.toMonoidHom.ker) ≃ₜ* Multiplicative (Fin n → ℝ) :=
      { eQ_alg with
        continuous_toFun :=
          (QuotientGroup.isQuotientMap_mk πE.toMonoidHom.ker).continuous_iff.mpr πE.continuous
        continuous_invFun := heQ_inv_cont }
    have hKE_lie : Subgroup.IsLieQuotientKernel πE.toMonoidHom.ker :=
      (Subgroup.isLieQuotientKernel_iff πE.toMonoidHom.ker).mpr ⟨hKE_comp, inferInstance,
        (isFiniteDimRealLieGroup_multiplicative_pi_real n).of_continuousMulEquiv eQ_KE⟩
    let M' : Subgroup E := πE.toMonoidHom.ker ⊓ M
    let L := E ⧸ M'
    have hL_lie : IsFiniteDimRealLieGroup L :=
      (Subgroup.IsLieQuotientKernel.inf hKE_lie (hN_lie j₀)).isFiniteDimRealLieGroup
    have _ : T2Space L := hL_lie.t2Space
    let q : L →ₜ* Multiplicative (Fin n → ℝ) :=
      ⟨QuotientGroup.lift M' πE.toMonoidHom fun _ hx ↦ hx.1,
        (QuotientGroup.isQuotientMap_mk M').continuous_iff.mpr πE.continuous⟩
    have hq_surj : Surjective q := fun x ↦ let ⟨e, he⟩ := hπE_surj x; ⟨QuotientGroup.mk e, he⟩
    let L₀ : OpenSubgroup L :=
      { Subgroup.connectedComponentOfOne L with isOpen' := hL_lie.isOpen_connectedComponent 1 }
    have _ : CompactSpace (L ⧸ L₀.toSubgroup) := by
      let pL : E →* L ⧸ L₀.toSubgroup :=
        (QuotientGroup.mk' L₀.toSubgroup).comp (QuotientGroup.mk' M')
      have hpL_cont : Continuous pL := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk
      have _ : DiscreteTopology (L ⧸ L₀.toSubgroup) := QuotientGroup.discreteTopology L₀.isOpen
      have hN₀_le : Subgroup.connectedComponentOfOne E ≤ pL.ker := fun e he ↦ by
        have hconn : IsPreconnected (pL '' (Subgroup.connectedComponentOfOne E : Set E)) :=
          isPreconnected_connectedComponent.image pL hpL_cont.continuousOn
        have h1 : connectedComponent (1 : L ⧸ L₀.toSubgroup) = {1} :=
          totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance 1
        exact (h1 ▸ hconn.subset_connectedComponent ⟨1, Subgroup.one_mem _, map_one pL⟩)
          ⟨e, he, rfl⟩
      let desc : (E ⧸ Subgroup.connectedComponentOfOne E) → L ⧸ L₀.toSubgroup :=
        QuotientGroup.lift (Subgroup.connectedComponentOfOne E) pL hN₀_le
      have hdesc_surj : Surjective desc := fun z ↦ by
        obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective z
        obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective l
        exact ⟨QuotientGroup.mk e, rfl⟩
      have _ : CompactSpace (E ⧸ Subgroup.connectedComponentOfOne E) := hE_ac
      have hdesc_cont : Continuous desc :=
        (QuotientGroup.isQuotientMap_mk (Subgroup.connectedComponentOfOne E)).continuous_iff.mpr
          (show Continuous (desc ∘ QuotientGroup.mk) from hpL_cont)
      exact hdesc_surj.compactSpace hdesc_cont
    obtain ⟨sL, hq_sL⟩ := exists_section_of_lie_surjective hL_lie q hq_surj L₀ rfl
    have hsL_closed : IsClosed (sL.toMonoidHom.range : Set L) := by
      have heq : (sL.toMonoidHom.range : Set L) = {y : L | y = sL (q y)} := by
        ext y; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (congrArg sL (hq_sL x)).symm, fun hy ↦ ⟨q y, hy.symm⟩⟩
      exact heq ▸ isClosed_eq continuous_id (sL.continuous.comp q.continuous)
    let E₁_sub : Subgroup E := sL.toMonoidHom.range.comap (QuotientGroup.mk' M')
    let E₁ : Subgroup G := E₁_sub.map E.subtype
    have hE₁_closed : IsClosed (E₁ : Set G) :=
      hE_closed.isClosedEmbedding_subtypeVal.isClosedMap _
        (hsL_closed.preimage QuotientGroup.continuous_mk)
    have hE₁_mem : OrderDual.toDual E₁ ∈ 𝒮od := ⟨hE₁_closed, fun x ↦ by
      obtain ⟨e, he_mk⟩ := QuotientGroup.mk_surjective (sL x)
      refine ⟨e.val, ⟨e, ?_, rfl⟩, by change q (QuotientGroup.mk e) = x; rw [he_mk, hq_sL]⟩
      change (QuotientGroup.mk e : L) ∈ sL.toMonoidHom.range; rw [he_mk]; exact ⟨x, rfl⟩⟩
    have hE_le_E₁ : E ≤ E₁ :=
      hE_max.le_of_ge hE₁_mem (show Eod ≤ OrderDual.toDual E₁ from fun _ ⟨e, _, h⟩ ↦ h ▸ e.property)
    obtain ⟨e', he'_mem, he'_eq⟩ := hE_le_E₁ e₀.property
    rw [show e' = e₀ from Subtype.ext he'_eq] at he'_mem
    obtain ⟨x₀, hx₀⟩ : (QuotientGroup.mk e₀ : L) ∈ sL.toMonoidHom.range := he'_mem
    have hx₀_one : x₀ = 1 := (hq_sL x₀).symm.trans ((congrArg q hx₀).trans he₀_ker)
    rw [hx₀_one, map_one] at hx₀
    exact he₀_notM (((QuotientGroup.eq_one_iff e₀).mp hx₀.symm).2)
  have hπE_inj : Injective πE := (injective_iff_map_eq_one πE).mpr fun _ he ↦
    Subgroup.mem_bot.mp (hKE_triv ▸ he)
  let eBij := MulEquiv.ofBijective πE ⟨hπE_inj, hπE_surj⟩
  let eHomeo : E ≃ₜ* Multiplicative (Fin n → ℝ) :=
    { eBij with
      continuous_toFun := πE.continuous
      continuous_invFun := eBij.toEquiv.continuous_symm_iff.mpr fun U hU ↦ by
        rw [← isClosed_compl_iff]
        have hcompl : (eBij.toEquiv '' U)ᶜ = πE '' Uᶜ :=
          (Set.image_compl_eq eBij.bijective).symm
        exact hcompl ▸ hπE_closed _ hU.isClosed_compl }
  let eSymmHom : Multiplicative (Fin n → ℝ) →ₜ* E := eHomeo.symm.toContinuousMonoidHom
  refine ⟨(⟨E.subtype, continuous_subtypeVal⟩ : E →ₜ* G).comp eSymmHom,
    ContinuousMonoidHom.ext fun x ↦ ?_⟩
  change πE (eHomeo.symm x) = x
  exact eHomeo.apply_symm_apply x

/-- **Product decomposition for compact-kernel vector quotients**: under the hypotheses of
`exists_continuousMonoidHom_section_of_compact_ker`, `G` splits as a topological direct product
`G ≃ₜ* Multiplicative (Fin n → ℝ) × π.toMonoidHom.ker`. -/
theorem exists_continuousMulEquiv_prod_of_compact_ker {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {n : ℕ}
    (π : G →ₜ* Multiplicative (Fin n → ℝ)) (hπ_open : IsOpenMap π) (hπ_surj : Surjective π)
    (hK : CompactSpace π.toMonoidHom.ker) :
    Nonempty (G ≃ₜ* Multiplicative (Fin n → ℝ) × π.toMonoidHom.ker) := by
  obtain ⟨s, hs⟩ := exists_continuousMonoidHom_section_of_compact_ker π hπ_open hπ_surj hK
  exact ⟨splitContinuousMulEquivOfRightInverse π s (fun x ↦ DFunLike.congr_fun hs x)⟩

end TopologicalGroup

/-! ### Section 3: Pontryagin–van Kampen Vector Splitting and Connected LCA Structure -/

namespace TopologicalGroup

private lemma baer_pi_real (n : ℕ) : Module.Baer ℤ (Fin n → ℝ) := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | hm := eq_or_ne m 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hx; subst hx; exact (map_zero g).symm
  let gm : Fin n → ℝ := g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨LinearMap.toSpanSingleton ℤ (Fin n → ℝ) ((1 / (m : ℝ)) • gm), fun x hx ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hx with ⟨k, rfl⟩
  rw [map_zsmul, LinearMap.toSpanSingleton_apply, ← Int.cast_smul_eq_zsmul ℝ m, smul_smul,
    mul_one_div_cancel hm_ne, one_smul, ← map_zsmul g, SetLike.mk_smul_mk]

/-- **Pontryagin–van Kampen vector splitting theorem** (multiplicative form): every locally compact
Hausdorff abelian topological group `G` decomposes as a topological direct product
`G ≃ₜ* Multiplicative (Fin n → ℝ) × H`, where `H ≤ G` is a closed subgroup possessing a compact
open subgroup `K : OpenSubgroup H`. -/
theorem exists_vectorSplitting (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ (n : ℕ) (H : Subgroup G) (K : OpenSubgroup H),
      IsClosed (H : Set G) ∧ CompactSpace K ∧
        Nonempty (G ≃ₜ* Multiplicative (Fin n → ℝ) × H) := by
  obtain ⟨U, hU_ac, _⟩ := exists_isAlmostConnected_openSubgroup G
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨J, _, _, _, N, hN_lie, _, _, hN_small⟩ := gleason_yamabe_admitsLieApproximation hU_ac
  obtain ⟨j₀, _⟩ := hN_small Set.univ Filter.univ_mem
  let M : Subgroup U := N j₀
  have _ : CompactSpace M := (hN_lie j₀).compactSpace
  let L := U ⧸ M
  have hL_lie : IsFiniteDimRealLieGroup L := (hN_lie j₀).isFiniteDimRealLieGroup
  let L₀ : OpenSubgroup L :=
    { Subgroup.connectedComponentOfOne L with isOpen' := hL_lie.isOpen_connectedComponent 1 }
  have _ : PreconnectedSpace L₀ :=
    Subtype.preconnectedSpace (s := (Subgroup.connectedComponentOfOne L : Set L))
      isPreconnected_connectedComponent
  obtain ⟨n, b, ⟨eL₀⟩⟩ := (hL_lie.openSubgroup L₀).exists_continuousMulEquiv_euclidean_prod_torus
  let U₁_in_U : OpenSubgroup U := L₀.comap (QuotientGroup.mk' M) QuotientGroup.continuous_mk
  let U₁ : OpenSubgroup G :=
    { carrier := (Subtype.val : U → G) '' (U₁_in_U : Set U)
      one_mem' := ⟨1, U₁_in_U.one_mem, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
        exact ⟨u₁ * u₂, U₁_in_U.mul_mem hu₁ hu₂, rfl⟩
      inv_mem' := by rintro _ ⟨u, hu, rfl⟩; exact ⟨u⁻¹, U₁_in_U.inv_mem hu, rfl⟩
      isOpen' := U.isOpen.isOpenMap_subtypeVal _ U₁_in_U.isOpen }
  have _ : LocallyCompactSpace U₁ := U₁.isOpen.locallyCompactSpace
  have hmem_U : ∀ x : U₁, x.val ∈ U := fun x ↦ by
    obtain ⟨u, _, hux⟩ := x.property
    exact hux ▸ u.property
  have hmem_U₁ : ∀ x : U₁, (⟨x.val, hmem_U x⟩ : U) ∈ U₁_in_U := fun x ↦ by
    obtain ⟨u, hu, hux⟩ := x.property
    have heq : u = ⟨x.val, hmem_U x⟩ := Subtype.ext hux
    exact heq ▸ hu
  let eU₁ : U₁ ≃ₜ* U₁_in_U :=
    { toFun := fun x ↦ ⟨⟨x.val, hmem_U x⟩, hmem_U₁ x⟩
      invFun := fun u ↦ ⟨u.val.val, ⟨u.val, u.property, rfl⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ }
  let qL₀ : U₁_in_U →ₜ* L₀ :=
    { toFun := fun u ↦ ⟨QuotientGroup.mk u.val, u.property⟩, map_one' := rfl, map_mul' :=
        fun _ _ ↦ rfl,
      continuous_toFun := (QuotientGroup.continuous_mk.comp continuous_subtypeVal).subtype_mk _ }
  have hqL₀_surj : Surjective qL₀ := fun ⟨l, hl⟩ ↦ by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective l
    have hu_mem : u ∈ U₁_in_U := by change (QuotientGroup.mk u : L) ∈ L₀; rw [hu]; exact hl
    exact ⟨⟨u, hu_mem⟩, Subtype.ext hu⟩
  have hqL₀_open : IsOpenMap qL₀ := by
    intro V hV
    have hV_L : IsOpen ((QuotientGroup.mk : U → L) '' ((Subtype.val : U₁_in_U → U) '' V)) :=
      QuotientGroup.isOpenMap_coe _ (U₁_in_U.isOpen.isOpenMap_subtypeVal V hV)
    have hpre : qL₀ '' V = (Subtype.val : L₀ → L) ⁻¹'
        ((QuotientGroup.mk : U → L) '' ((Subtype.val : U₁_in_U → U) '' V)) := by
      ext ⟨l, _⟩
      exact ⟨fun ⟨u, huV, hu_eq⟩ ↦ ⟨u.val, ⟨u, huV, rfl⟩, congrArg Subtype.val hu_eq⟩,
        fun ⟨_, ⟨u', hu'V, rfl⟩, hmk⟩ ↦ ⟨u', hu'V, Subtype.ext hmk⟩⟩
    exact hpre ▸ hV_L.preimage continuous_subtypeVal
  have hqL₀_ker_comp : CompactSpace qL₀.toMonoidHom.ker := by
    have hM_sub : ∀ m : M, m.val ∈ U₁_in_U := fun m ↦ by
      change (QuotientGroup.mk m.val : L) ∈ L₀
      rw [(QuotientGroup.eq_one_iff m.val).mpr m.property]; exact L₀.one_mem
    let fM : M → qL₀.toMonoidHom.ker := fun m ↦
      ⟨⟨m.val, hM_sub m⟩, Subtype.ext ((QuotientGroup.eq_one_iff m.val).mpr m.property)⟩
    have hfM_surj : Surjective fM := fun ⟨⟨u, _⟩, hker⟩ ↦
      ⟨⟨u, (QuotientGroup.eq_one_iff u).mp (congrArg Subtype.val hker)⟩, rfl⟩
    exact hfM_surj.compactSpace ((continuous_subtypeVal.subtype_mk _).subtype_mk _)
  have hqL₀_proper : IsProperMap qL₀ :=
    isProperMap_of_isOpenMap_compact_ker qL₀.toMonoidHom qL₀.continuous hqL₀_open hqL₀_surj
      hqL₀_ker_comp
  let fstHom : (Multiplicative (Fin n → ℝ) × (Fin b → Circle)) →ₜ* Multiplicative (Fin n → ℝ) :=
    { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_fst }
  let π₁ : U₁ →ₜ* Multiplicative (Fin n → ℝ) :=
    fstHom.comp (eL₀.toContinuousMonoidHom.comp (qL₀.comp eU₁.toContinuousMonoidHom))
  have hπ₁_open : IsOpenMap π₁ :=
    isOpenMap_fst.comp (eL₀.toHomeomorph.isOpenMap.comp
      (hqL₀_open.comp eU₁.toHomeomorph.isOpenMap))
  have hπ₁_surj : Surjective π₁ :=
    Prod.fst_surjective.comp (eL₀.surjective.comp (hqL₀_surj.comp eU₁.surjective))
  have hK₁_comp : CompactSpace π₁.toMonoidHom.ker := by
    let Tset : Set (Multiplicative (Fin n → ℝ) × (Fin b → Circle)) := {1} ×ˢ Set.univ
    have hU₁_comp : IsCompact (eU₁ ⁻¹' (qL₀ ⁻¹' (eL₀.symm '' Tset))) :=
      eU₁.toHomeomorph.isClosedEmbedding.isCompact_preimage (hqL₀_proper.isCompact_preimage
        ((isCompact_singleton.prod isCompact_univ).image eL₀.symm.continuous))
    have hker_eq : (π₁.toMonoidHom.ker : Set U₁) = eU₁ ⁻¹' (qL₀ ⁻¹' (eL₀.symm '' Tset)) := by
      ext x
      refine ⟨fun hx ↦ ⟨eL₀ (qL₀ (eU₁ x)), ⟨hx, trivial⟩, eL₀.symm_apply_apply _⟩, ?_⟩
      rintro ⟨⟨v, _⟩, ⟨hv, _⟩, hsymm⟩
      have heq := (congrArg eL₀ hsymm.symm).trans (eL₀.apply_symm_apply _)
      exact (congrArg Prod.fst heq).trans hv
    exact isCompact_iff_compactSpace.mp (hker_eq ▸ hU₁_comp)
  obtain ⟨s₁, hs₁⟩ :=
    exists_continuousMonoidHom_section_of_compact_ker π₁ hπ₁_open hπ₁_surj hK₁_comp
  let π₁Add : Additive U₁ →+ (Fin n → ℝ) :=
    { toFun := fun u ↦ Multiplicative.toAdd (π₁ (Additive.toMul u)), map_zero' := by simp,
      map_add' := fun u₁ u₂ ↦ by rw [toMul_add, map_mul, toAdd_mul] }
  let ιAdd : Additive U₁ →+ Additive G :=
    { toFun := fun u ↦ Additive.ofMul (Additive.toMul u).val,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hι_inj : Injective ιAdd := fun _ _ hab ↦
    Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective hab))
  obtain ⟨ρAdd, hρAdd_comp⟩ := (baer_pi_real n).extension_property_addMonoidHom ιAdd hι_inj π₁Add
  let ρMon : G →* Multiplicative (Fin n → ℝ) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (ρAdd (Additive.ofMul g)), map_one' := by simp,
      map_mul' := fun g₁ g₂ ↦ by rw [ofMul_mul, map_add, ofAdd_add] }
  have hρ_U₁ : ∀ u : U₁, ρMon u.val = π₁ u := fun u ↦ by
    simpa [ρMon, π₁Add, ιAdd] using
      congrArg Multiplicative.ofAdd (DFunLike.congr_fun hρAdd_comp (Additive.ofMul u))
  have hρ_cont_one : ContinuousAt ρMon 1 := by
    rw [ContinuousAt, map_one]
    intro W hW
    obtain ⟨V, hV_sub, hV_open, h1V⟩ :=
      mem_nhds_iff.mp (π₁.continuous.continuousAt (by rwa [map_one] : W ∈ 𝓝 (π₁ 1)))
    refine mem_map.mpr (Filter.mem_of_superset
      ((U₁.isOpen.isOpenMap_subtypeVal V hV_open).mem_nhds ⟨1, h1V, rfl⟩) ?_)
    rintro _ ⟨u, huV, rfl⟩; change ρMon u.val ∈ W; rw [hρ_U₁ u]; exact hV_sub huV
  let ρ : G →ₜ* Multiplicative (Fin n → ℝ) :=
    ⟨ρMon, continuous_of_continuousAt_one ρMon hρ_cont_one⟩
  let s : Multiplicative (Fin n → ℝ) →ₜ* G :=
    (⟨U₁.toSubgroup.subtype, continuous_subtypeVal⟩ : U₁ →ₜ* G).comp s₁
  have hρs : ∀ x : Multiplicative (Fin n → ℝ), ρ (s x) = x := fun x ↦
    (hρ_U₁ (s₁ x)).trans (DFunLike.congr_fun hs₁ x)
  let H : Subgroup G := ρ.toMonoidHom.ker
  let K : OpenSubgroup H := U₁.comap H.subtype continuous_subtypeVal
  have hK_comp : CompactSpace K := by
    let fK : π₁.toMonoidHom.ker → K := fun u ↦
      ⟨⟨u.val.val, by
        change ρMon u.val.val = 1
        rw [hρ_U₁ u.val]
        exact u.property⟩, u.val.property⟩
    have hfK_surj : Surjective fK := fun ⟨⟨g, hgH⟩, hgK⟩ ↦
      ⟨⟨⟨g, hgK⟩, (hρ_U₁ ⟨g, hgK⟩).symm.trans hgH⟩, rfl⟩
    exact hfK_surj.compactSpace
      (((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _)
  exact ⟨n, H, K, isClosed_singleton.preimage ρ.continuous, hK_comp,
    ⟨splitContinuousMulEquivOfRightInverse ρ s hρs⟩⟩

/-- **Pontryagin–van Kampen vector splitting with compact identity component** (multiplicative
form): every locally compact Hausdorff abelian topological group `G` decomposes as
`G ≃ₜ* Multiplicative (Fin n → ℝ) × H`, where `H ≤ G` is a closed subgroup whose identity
connected component `connectedComponent (1 : H)` is compact. -/
theorem exists_vectorSplitting_compact_connectedComponent (G : Type u) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ (n : ℕ) (H : Subgroup G),
      IsClosed (H : Set G) ∧ IsCompact (connectedComponent (1 : H)) ∧
        Nonempty (G ≃ₜ* Multiplicative (Fin n → ℝ) × H) := by
  obtain ⟨n, H, K, hH_closed, hK_comp, ⟨e⟩⟩ := exists_vectorSplitting G
  have hK_set : IsCompact (K : Set H) := Subtype.range_coe (s := (K : Set H)) ▸
    (@isCompact_range _ _ _ _ hK_comp _ continuous_subtypeVal)
  exact ⟨n, H, hH_closed, hK_set.of_isClosed_subset isClosed_connectedComponent
    (IsClopen.connectedComponent_subset ⟨K.isClosed, K.isOpen⟩ K.one_mem), ⟨e⟩⟩

/-- **Connected locally compact abelian vector splitting** (multiplicative form): every connected
locally compact Hausdorff abelian topological group `G` splits as
`G ≃ₜ* Multiplicative (Fin n → ℝ) × C` where `C ≤ G` is a closed compact connected subgroup. -/
theorem exists_vectorSplitting_of_connectedSpace (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [ConnectedSpace G] :
    ∃ (n : ℕ) (C : Subgroup G),
      IsClosed (C : Set G) ∧ CompactSpace C ∧ ConnectedSpace C ∧
        Nonempty (G ≃ₜ* Multiplicative (Fin n → ℝ) × C) := by
  obtain ⟨n, C, K, hC_closed, hK_comp, ⟨e⟩⟩ := exists_vectorSplitting G
  have hC_conn : ConnectedSpace C :=
    (Prod.snd_surjective.comp e.surjective).connectedSpace (continuous_snd.comp e.continuous)
  have _ : ConnectedSpace C := hC_conn
  have hK_univ : (K : Set C) = Set.univ := (isClopen_iff.mp ⟨K.isClosed, K.isOpen⟩).resolve_left
    (fun h ↦ Set.notMem_empty (1 : C) (h ▸ K.one_mem))
  have hrng : Set.range (Subtype.val : K → C) = (K : Set C) := Subtype.range_coe
  exact ⟨n, C, hC_closed,
    isCompact_univ_iff.mp (hK_univ ▸ hrng ▸ isCompact_range continuous_subtypeVal), hC_conn, ⟨e⟩⟩

/-- **Compact-free connected locally compact abelian groups are Euclidean**: every connected
locally compact Hausdorff abelian group `G` with no nontrivial compact subgroups is topologically
isomorphic to `Multiplicative (Fin n → ℝ)`. -/
theorem exists_continuousMulEquiv_euclidean_of_connectedSpace {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [ConnectedSpace G] (hK : ∀ C : Subgroup G, CompactSpace C → C = ⊥) :
    ∃ n : ℕ, Nonempty (G ≃ₜ* Multiplicative (Fin n → ℝ)) := by
  obtain ⟨n, C, _, hC_comp, _, ⟨e⟩⟩ := exists_vectorSplitting_of_connectedSpace G
  have hC_bot : C = ⊥ := hK C hC_comp
  have _ : Subsingleton C := ⟨fun a b ↦ Subtype.ext <|
    (show (a : G) = 1 from hC_bot ▸ a.property).trans (show (b : G) =
        1 from hC_bot ▸ b.property).symm⟩
  exact ⟨n, ⟨e.trans
    { toFun := Prod.fst, invFun := fun x ↦ (x, 1),
      left_inv := fun ⟨_, c⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 c), right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, continuous_toFun := continuous_fst,
      continuous_invFun := continuous_id.prodMk continuous_const }⟩⟩

end TopologicalGroup

namespace TopologicalAddGroup

private lemma compactSpace_of_connectedSpace_openAddSubgroup {C : Type*} [AddGroup C]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [ConnectedSpace C]
    (K : OpenAddSubgroup C) [CompactSpace K] : CompactSpace C := by
  have hK_univ : (K : Set C) = Set.univ :=
    (isClopen_iff.mp ⟨K.isClosed, K.isOpen⟩).resolve_left
      (fun h ↦ Set.notMem_empty (0 : C) (h ▸ K.zero_mem))
  have hrng : Set.range (Subtype.val : K → C) = (K : Set C) := Subtype.range_coe
  exact isCompact_univ_iff.mp (hK_univ ▸ hrng ▸ isCompact_range continuous_subtypeVal)

/-- **Pontryagin–van Kampen vector splitting theorem** (additive form): every locally compact
Hausdorff topological abelian group `A` decomposes as a topological direct product
`A ≃ₜ+ (Fin n → ℝ) × H`, where `H ≤ A` is a closed additive subgroup possessing a compact open
additive subgroup `K : OpenAddSubgroup H`. -/
theorem exists_vectorSplitting (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] :
    ∃ (n : ℕ) (H : AddSubgroup A) (K : OpenAddSubgroup H),
      IsClosed (H : Set A) ∧ CompactSpace K ∧
        Nonempty (A ≃ₜ+ (Fin n → ℝ) × H) := by
  have _ : LocallyCompactSpace (Multiplicative A) := inferInstanceAs (LocallyCompactSpace A)
  have _ : T2Space (Multiplicative A) := inferInstanceAs (T2Space A)
  obtain ⟨n, Hmul, Kmul, hH_closed, hK_comp, ⟨e⟩⟩ :=
    TopologicalGroup.exists_vectorSplitting (Multiplicative A)
  let H : AddSubgroup A :=
    { carrier := Multiplicative.ofAdd ⁻¹' (Hmul : Set (Multiplicative A))
      zero_mem' := Hmul.one_mem, add_mem' := fun ha hb ↦ Hmul.mul_mem ha hb,
      neg_mem' := fun ha ↦ Hmul.inv_mem ha }
  let eH : H ≃ₜ Additive Hmul :=
    { toFun := fun h ↦ Additive.ofMul ⟨Multiplicative.ofAdd h.val, h.property⟩
      invFun := fun x ↦ ⟨Multiplicative.toAdd (Additive.toMul x).val, (Additive.toMul x).property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_ofMul.comp ((continuous_ofAdd.comp continuous_subtypeVal).subtype_mk _)
      continuous_invFun :=
        (continuous_toAdd.comp (continuous_subtypeVal.comp continuous_toMul)).subtype_mk _ }
  let K : OpenAddSubgroup H :=
    { carrier := eH ⁻¹' (Additive.ofMul ⁻¹' (Kmul : Set Hmul))
      zero_mem' := Kmul.one_mem, add_mem' := fun ha hb ↦ Kmul.mul_mem ha hb,
      neg_mem' := fun ha ↦ Kmul.inv_mem ha,
      isOpen' := (Kmul.isOpen.preimage continuous_toMul).preimage eH.continuous }
  have hK_add_comp : CompactSpace K := by
    let fK : Kmul → K := fun k ↦ ⟨eH.symm (Additive.ofMul k.val), k.property⟩
    have hfK_surj : Surjective fK := fun ⟨h, hh⟩ ↦
      ⟨⟨Additive.toMul (eH h), hh⟩, Subtype.ext (eH.symm_apply_apply h)⟩
    exact hfK_surj.compactSpace
      ((eH.symm.continuous.comp (continuous_ofMul.comp continuous_subtypeVal)).subtype_mk _)
  exact ⟨n, H, K, hH_closed.preimage continuous_ofAdd, hK_add_comp, ⟨{
    toFun := fun a ↦
      let p := e (Multiplicative.ofAdd a)
      (Multiplicative.toAdd p.1, eH.symm (Additive.ofMul p.2))
    invFun := fun q ↦
      Multiplicative.toAdd (e.symm (Multiplicative.ofAdd q.1, Additive.toMul (eH q.2)))
    left_inv := fun a ↦ by simp
    right_inv := fun ⟨x, h⟩ ↦ by simp
    map_add' := fun a₁ a₂ ↦ by simp only [ofAdd_add, map_mul]; exact Prod.ext rfl (Subtype.ext rfl)
    continuous_toFun :=
      (continuous_toAdd.comp (continuous_fst.comp (e.continuous.comp continuous_ofAdd))).prodMk
        (eH.symm.continuous.comp
          (continuous_ofMul.comp (continuous_snd.comp (e.continuous.comp continuous_ofAdd))))
    continuous_invFun :=
      continuous_toAdd.comp (e.symm.continuous.comp
        ((continuous_ofAdd.comp continuous_fst).prodMk
          (continuous_toMul.comp (eH.continuous.comp continuous_snd)))) }⟩⟩

/-- **Pontryagin–van Kampen vector splitting with compact zero component** (additive form): every
locally compact Hausdorff topological abelian group `A` decomposes as `A ≃ₜ+ (Fin n → ℝ) × H`,
where `H ≤ A` is a closed additive subgroup whose connected component `connectedComponent (0 : H)`
is compact. -/
theorem exists_vectorSplitting_compact_connectedComponent (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] :
    ∃ (n : ℕ) (H : AddSubgroup A),
      IsClosed (H : Set A) ∧ IsCompact (connectedComponent (0 : H)) ∧
        Nonempty (A ≃ₜ+ (Fin n → ℝ) × H) := by
  obtain ⟨n, H, K, hH_closed, hK_comp, ⟨e⟩⟩ := exists_vectorSplitting A
  have hK_set : IsCompact (K : Set H) := Subtype.range_coe (s := (K : Set H)) ▸
    (@isCompact_range _ _ _ _ hK_comp _ continuous_subtypeVal)
  exact ⟨n, H, hH_closed, hK_set.of_isClosed_subset isClosed_connectedComponent
    (IsClopen.connectedComponent_subset ⟨K.isClosed, K.isOpen⟩ K.zero_mem), ⟨e⟩⟩

/-- **Connected locally compact abelian vector splitting** (additive form): every connected
locally compact Hausdorff topological abelian group `A` splits as `A ≃ₜ+ (Fin n → ℝ) × C` where
`C ≤ A` is a closed compact connected additive subgroup. -/
theorem exists_vectorSplitting_of_connectedSpace (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A] [ConnectedSpace A] :
    ∃ (n : ℕ) (C : AddSubgroup A),
      IsClosed (C : Set A) ∧ CompactSpace C ∧ ConnectedSpace C ∧
        Nonempty (A ≃ₜ+ (Fin n → ℝ) × C) := by
  obtain ⟨n, C, K, hC_closed, hK_comp, ⟨e⟩⟩ := exists_vectorSplitting A
  have _ : ConnectedSpace C :=
    (Prod.snd_surjective.comp e.surjective).connectedSpace (continuous_snd.comp e.continuous)
  exact ⟨n, C, hC_closed, compactSpace_of_connectedSpace_openAddSubgroup K, ‹_›, ⟨e⟩⟩

/-- **Compact-free connected locally compact additive abelian groups are Euclidean**: every
connected locally compact Hausdorff topological abelian group `A` with no nontrivial compact
additive subgroups is topologically isomorphic to `Fin n → ℝ`. -/
theorem exists_continuousAddEquiv_euclidean_of_connectedSpace {A : Type u} [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [T2Space A]
    [ConnectedSpace A] (hK : ∀ C : AddSubgroup A, CompactSpace C → C = ⊥) :
    ∃ n : ℕ, Nonempty (A ≃ₜ+ (Fin n → ℝ)) := by
  obtain ⟨n, C, _, hC_comp, _, ⟨e⟩⟩ := exists_vectorSplitting_of_connectedSpace A
  have _ : Subsingleton C := ⟨fun a b ↦ Subtype.ext <|
    (show (a : A) = 0 from hK C hC_comp ▸ a.property).trans
      (show (b : A) = 0 from hK C hC_comp ▸ b.property).symm⟩
  exact ⟨n, ⟨e.trans
    { toFun := Prod.fst, invFun := fun x ↦ (x, 0),
      left_inv := fun ⟨_, c⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 c), right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, continuous_toFun := continuous_fst,
      continuous_invFun := continuous_id.prodMk continuous_const }⟩⟩

/-! ### Section 4: Nontrivial Witnesses and Sharpness -/

/-- Positive witness on a mixed-type locally compact abelian group `(Fin 1 → ℝ) × UnitAddCircle × ℤ`
that is simultaneously non-compact, non-discrete, and disconnected. -/
theorem exists_vectorSplitting_real_prod_torus_prod_int :
    ∃ (n : ℕ) (H : AddSubgroup ((Fin 1 → ℝ) × UnitAddCircle × ℤ)) (K : OpenAddSubgroup H),
      IsClosed (H : Set ((Fin 1 → ℝ) × UnitAddCircle × ℤ)) ∧ CompactSpace K ∧
        Nonempty (((Fin 1 → ℝ) × UnitAddCircle × ℤ) ≃ₜ+ (Fin n → ℝ) × H) :=
  exists_vectorSplitting ((Fin 1 → ℝ) × UnitAddCircle × ℤ)

/-- Sharpness witness for the compact-free hypothesis in
`exists_continuousAddEquiv_euclidean_of_connectedSpace`: the connected compact group `UnitAddCircle`
is not topologically isomorphic to `Fin n → ℝ` for any `n : ℕ`. -/
theorem not_exists_continuousAddEquiv_euclidean_unitAddCircle :
    ¬ ∃ n : ℕ, Nonempty (UnitAddCircle ≃ₜ+ (Fin n → ℝ)) := by
  rintro ⟨n, ⟨e⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact AddCircle.coe_half_period_ne_zero one_ne_zero (e.injective (Subsingleton.elim _ _))
  · have _ : CompactSpace (Fin n → ℝ) := e.toHomeomorph.compactSpace
    let i₀ : Fin n := ⟨0, hn⟩
    have hcomp_R : IsCompact (Set.univ : Set ℝ) :=
      (show Surjective fun x : Fin n → ℝ ↦ x i₀ from fun r ↦ ⟨fun _ ↦ r, rfl⟩).range_eq ▸
        isCompact_range (continuous_apply i₀)
    obtain ⟨R, hR⟩ := hcomp_R.isBounded.subset_closedBall 0
    have hmem : R + 1 ∈ Metric.closedBall (0 : ℝ) R := hR (mem_univ (R + 1))
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_abs_self (R + 1)]

/-- The countable product `ℕ → ℝ` with the product topology is not locally compact. -/
theorem not_locallyCompactSpace_nat_arrow_real : ¬ LocallyCompactSpace (ℕ → ℝ) := by
  intro hlc
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (0 : ℕ → ℝ)
  rw [nhds_pi, Filter.mem_pi'] at hK_nhds
  obtain ⟨I, t, ht, hI_sub⟩ := hK_nhds
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k ∉ I := Infinite.exists_notMem_finset I
  obtain ⟨R, hR⟩ := (hK_comp.image (continuous_apply k)).isBounded.subset_closedBall 0
  classical
  let x : ℕ → ℝ := fun j ↦ if j = k then R + 1 else 0
  have hxK : x ∈ K := hI_sub fun i hi ↦ by
    simp only [x, show i ≠ k from fun h ↦ hk (h ▸ hi), ↓reduceIte]; exact mem_of_mem_nhds (ht i)
  have hmem : R + 1 ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hxK, by simp [x]⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  linarith [le_abs_self (R + 1)]

/-- **Sharpness of local compactness in `exists_vectorSplitting`**: the connected Polish Fréchet
topological abelian group `ℕ → ℝ` admits no decomposition `(ℕ → ℝ) ≃ₜ+ (Fin n → ℝ) × H` where
`H` possesses a compact open additive subgroup. -/
theorem not_exists_vectorSplitting_nat_arrow_real :
    ¬ ∃ (n : ℕ) (H : AddSubgroup (ℕ → ℝ)) (K : OpenAddSubgroup H),
        CompactSpace K ∧ Nonempty ((ℕ → ℝ) ≃ₜ+ (Fin n → ℝ) × H) := by
  rintro ⟨n, H, K, hK_comp, ⟨e⟩⟩
  have _ : ConnectedSpace H :=
    (Prod.snd_surjective.comp e.surjective).connectedSpace (continuous_snd.comp e.continuous)
  have _ : CompactSpace H := compactSpace_of_connectedSpace_openAddSubgroup K
  let emb : H →+ (ℕ → ℝ) :=
    { toFun := fun h ↦ e.symm (0, h), map_zero' := by simp,
      map_add' := fun h₁ h₂ ↦ by
        rw [show ((0 : Fin n → ℝ), h₁ + h₂) = (0, h₁) + (0, h₂) by simp, map_add] }
  have hemb_cont : Continuous emb := e.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hemb_zero : ∀ h : H, emb h = 0 := fun h ↦ by
    ext k; by_contra hne
    have hpos : 0 < |emb h k| := abs_pos.mpr hne
    obtain ⟨R, hR⟩ := ((isCompact_range hemb_cont).image
      (continuous_apply k)).isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := exists_nat_gt ((|R| + 1) / |emb h k|)
    have hm_mem : ((m • emb h) k) ∈ Metric.closedBall (0 : ℝ) R :=
      hR ⟨m • emb h, ⟨m • h, map_nsmul emb m h⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, Pi.smul_apply, nsmul_eq_mul,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hm_mem
    linarith [(div_lt_iff₀ hpos).mp hm, le_abs_self R]
  have _ : Subsingleton H := ⟨fun h₁ h₂ ↦ ((Prod.mk.injEq _ _ _ _).mp
    (e.symm.injective ((hemb_zero h₁).trans (hemb_zero h₂).symm))).2⟩
  let eFst : ((Fin n → ℝ) × H) ≃ₜ (Fin n → ℝ) :=
    { toFun := Prod.fst, invFun := fun x ↦ (x, 0),
      left_inv := fun ⟨_, h⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 h), right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_fst,
      continuous_invFun := continuous_id.prodMk continuous_const }
  exact not_locallyCompactSpace_nat_arrow_real
    (e.toHomeomorph.trans eFst).isClosedEmbedding.locallyCompactSpace

end TopologicalAddGroup

end
