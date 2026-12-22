module

public import PaperLib.GroupTheory.GroupHomology.DimensionShift
public import PaperLib.GroupTheory.GroupHomology.InnerConjugation

import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence

/-!
# Induced Coinvariants, Coinflation, and the Coinvariant Connecting Sequence

Coinflation, quotient coinvariants of induced modules, transitivity of coinvariants, and the
four-term `(G ⧸ N)`-equivariant coinvariant connecting sequence (split into two functorial short
exact sequences in `Rep k (G ⧸ N)`) underlying the homological five-term exact sequence.

## Main declarations

* `Rep.quotientToCoinvariantsMap`, `Rep.quotientCoinvariantsEquiv`,
  `Rep.indBotCoinvariantsToQuotientEquiv`.
* `groupHomology.coinf`, `groupHomology.coinf_naturality`, `groupHomology.isIso_coinf_zero`,
  `groupHomology.epi_coinf_one`, `groupHomology.coinf_one_surjective`,
  `groupHomology.shiftSES`, `groupHomology.range_eq_ker_of_linearEquiv`,
  `groupHomology.map_zero_comp_H0Iso_hom`.
* `groupHomology.coinvariantConnectingHom`, `groupHomology.mono_coinvariantConnectingHom`,
  `groupHomology.coinvariantFourTermLeftShortComplex_exact`,
  `groupHomology.coinvariantFourTermRightShortComplex_exact`,
  `groupHomology.coinvariantIndBotKer`, `groupHomology.coinvariantIndBotShortComplex_shortExact`,
  `groupHomology.coinvariantShiftShortComplex_shortExact`,
  `groupHomology.coinvariantIndBotShortComplexMap`,
  `groupHomology.coinvariantShiftShortComplexMap`.
-/

public noncomputable section
open CategoryTheory Limits Rep Representation
universe u

namespace Rep
section InducedCoinvariants
variable {k G : Type u} [CommRing k] [Group G]

/-- `(G ⧸ N)`-equivariant morphism `M_N ⟶ P_N` induced by `ψ : M ⟶ P` in `Rep k G`. -/
def quotientToCoinvariantsMap {M P : Rep.{u} k G} (ψ : M ⟶ P) (N : Subgroup G) [N.Normal] :
    M.quotientToCoinvariants N ⟶ P.quotientToCoinvariants N :=
  (Rep.quotientToCoinvariantsFunctor k N).map ψ

/-- Defining expression for `Rep.quotientToCoinvariantsMap`. -/
theorem quotientToCoinvariantsMap_def {M P : Rep.{u} k G} (ψ : M ⟶ P) (N : Subgroup G) [N.Normal] :
    quotientToCoinvariantsMap ψ N = (Rep.quotientToCoinvariantsFunctor k N).map ψ := (rfl)

@[simp, grind =] theorem quotientToCoinvariantsMap_mk {M P : Rep.{u} k G} (ψ : M ⟶ P)
    (N : Subgroup G) [N.Normal] (m : M) :
    (quotientToCoinvariantsMap ψ N).hom (Coinvariants.mk (M.ρ.comp N.subtype) m) =
      Coinvariants.mk (P.ρ.comp N.subtype) (ψ.hom m) := (rfl)

@[simp] theorem quotientToCoinvariantsMap_id (M : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    quotientToCoinvariantsMap (𝟙 M) N = 𝟙 (M.quotientToCoinvariants N) :=
  (Rep.quotientToCoinvariantsFunctor k N).map_id M

@[simp, reassoc] theorem quotientToCoinvariantsMap_comp {M P Q : Rep.{u} k G}
    (φ : M ⟶ P) (ψ : P ⟶ Q) (N : Subgroup G) [N.Normal] : quotientToCoinvariantsMap (φ ≫ ψ) N =
      quotientToCoinvariantsMap φ N ≫ quotientToCoinvariantsMap ψ N :=
  (Rep.quotientToCoinvariantsFunctor k N).map_comp φ ψ

/-- Transitivity of coinvariants: `((M_N)_{G ⧸ N}) ≃ₗ[k] M_G` for `M : Rep k G` and normal `N`. -/
def quotientCoinvariantsEquiv (M : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (M.quotientToCoinvariants N).ρ.Coinvariants ≃ₗ[k] M.ρ.Coinvariants :=
  LinearEquiv.ofLinearMap
    (Coinvariants.lift (M.quotientToCoinvariants N).ρ
      (Coinvariants.lift (M.ρ.comp N.subtype) (Coinvariants.mk M.ρ) fun x ↦
        LinearMap.ext (Coinvariants.mk_self_apply M.ρ (x : G)))
      fun q ↦ QuotientGroup.induction_on q fun g ↦
        Coinvariants.hom_ext <| LinearMap.ext (Coinvariants.mk_self_apply M.ρ g))
    (Coinvariants.lift M.ρ
      (Coinvariants.mk (M.quotientToCoinvariants N).ρ ∘ₗ Coinvariants.mk (M.ρ.comp N.subtype))
      fun g ↦ LinearMap.ext fun m ↦ Coinvariants.mk_self_apply (M.quotientToCoinvariants N).ρ
        (g : G ⧸ N) (Coinvariants.mk (M.ρ.comp N.subtype) m))
    (Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)
    (Coinvariants.hom_ext <| Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)

@[simp, grind =] theorem quotientCoinvariantsEquiv_mk_mk (M : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (m : M) : quotientCoinvariantsEquiv M N
      (Coinvariants.mk (M.quotientToCoinvariants N).ρ (Coinvariants.mk (M.ρ.comp N.subtype) m)) =
      Coinvariants.mk M.ρ m := (rfl)

@[simp, grind =] theorem quotientCoinvariantsEquiv_symm_mk (M : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (m : M) : (quotientCoinvariantsEquiv M N).symm (Coinvariants.mk M.ρ m) =
      Coinvariants.mk (M.quotientToCoinvariants N).ρ (Coinvariants.mk (M.ρ.comp N.subtype) m) :=
  (rfl)

/-- Naturality of `Rep.quotientCoinvariantsEquiv` with respect to `ψ : M ⟶ P` in `Rep k G`. -/
theorem quotientCoinvariantsEquiv_naturality {M P : Rep.{u} k G} (ψ : M ⟶ P) (N : Subgroup G)
    [N.Normal] (x : (M.quotientToCoinvariants N).ρ.Coinvariants) :
    quotientCoinvariantsEquiv P N
      (((Rep.coinvariantsFunctor k (G ⧸ N)).map (quotientToCoinvariantsMap ψ N)).hom x) =
      ((Rep.coinvariantsFunctor k G).map ψ).hom (quotientCoinvariantsEquiv M N x) := by
  obtain ⟨u, rfl⟩ := Coinvariants.mk_surjective _ x
  obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective _ u; rfl

variable (k) in
/-- Specialization `(Ind_⊥^G X)_G ≃ₗ[k] ((Ind_⊥^G X)_N)_{G ⧸ N}` of `quotientCoinvariantsEquiv`. -/
def indBotCoinvariantsToQuotientEquiv (X : Type u) [AddCommGroup X] [Module k X] (N : Subgroup G)
    [N.Normal] : (Rep.indBot k G X).ρ.Coinvariants ≃ₗ[k]
      ((Rep.indBot k G X).quotientToCoinvariants N).ρ.Coinvariants :=
  (quotientCoinvariantsEquiv (Rep.indBot k G X) N).symm

variable (k) in
@[simp, grind =] theorem indBotCoinvariantsToQuotientEquiv_mk (X : Type u) [AddCommGroup X]
    [Module k X] (N : Subgroup G) [N.Normal] (v : Rep.indBot k G X) :
    indBotCoinvariantsToQuotientEquiv k X N (Coinvariants.mk (Rep.indBot k G X).ρ v) =
      Coinvariants.mk ((Rep.indBot k G X).quotientToCoinvariants N).ρ
        (Coinvariants.mk ((Rep.indBot k G X).ρ.comp N.subtype) v) := (rfl)
end InducedCoinvariants
end Rep

namespace groupHomology
section CoinflationAndConnectingSequence
variable {k G : Type u} [CommRing k] [Group G]

/-- Degree-`n` coinflation homomorphism `Hₙ(G, A) ⟶ Hₙ(G ⧸ N, A_N)` along `(mk' N, mkQ)`. -/
def coinf (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    groupHomology A n ⟶ groupHomology (A.quotientToCoinvariants N) n :=
  map (QuotientGroup.mk' N) (Rep.toCoinvariantsMkQ A N) n

/-- Defining expression for `coinf`. -/
theorem coinf_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    coinf A N n = map (QuotientGroup.mk' N) (Rep.toCoinvariantsMkQ A N) n := (rfl)

/-- Bridge identifying `(coinfNatTrans k N n).app A` with `coinf A N n`. -/
theorem coinfNatTrans_app_eq_coinf (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    (coinfNatTrans k N n).app A = coinf A N n := (rfl)

/-- Naturality of `coinf` with respect to `G`-equivariant morphisms `ψ : A ⟶ B`. -/
@[reassoc (attr := simp)]
theorem coinf_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal] (n : ℕ) :
    map (MonoidHom.id G) ψ n ≫ coinf B N n =
      coinf A N n ≫ map (MonoidHom.id (G ⧸ N)) (Rep.quotientToCoinvariantsMap ψ N) n :=
  (coinfNatTrans k N n).naturality ψ

/-- Compatibility of `coinf M N 0` with `H0Iso` and `Rep.quotientCoinvariantsEquiv`. -/
@[reassoc] theorem coinf_zero_comp_H0Iso_hom (M : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    coinf M N 0 ≫ (H0Iso (M.quotientToCoinvariants N)).hom =
      (H0Iso M).hom ≫ ModuleCat.ofHom (Rep.quotientCoinvariantsEquiv M N).symm.toLinearMap := by
  let mkM : M ⟶ Rep.res (QuotientGroup.mk' N) (M.quotientToCoinvariants N) :=
    Rep.toCoinvariantsMkQ M N
  rw [← cancel_epi (H0π M), show coinf M N 0 = map (QuotientGroup.mk' N) mkM 0 from rfl,
    H0π_comp_map_assoc, H0π_comp_H0Iso_hom, H0π_comp_H0Iso_hom_assoc]; rfl

/-- Degree-`0` coinflation `coinf M N 0 : H₀(G, M) ⟶ H₀(G ⧸ N, M_N)` is an isomorphism. -/
instance isIso_coinf_zero (M : Rep.{u} k G) (N : Subgroup G) [N.Normal] : IsIso (coinf M N 0) := by
  rw [show coinf M N 0 = ((H0Iso M).hom ≫
      (Rep.quotientCoinvariantsEquiv M N).symm.toModuleIso.hom) ≫
      (H0Iso (M.quotientToCoinvariants N)).inv from
    (Iso.eq_comp_inv _).2 (coinf_zero_comp_H0Iso_hom M N)]; infer_instance

/-- Degree-`1` coinflation `coinf A N 1 : H₁(G, A) ⟶ H₁(G ⧸ N, A_N)` is an epimorphism. -/
instance epi_coinf_one (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] : Epi (coinf A N 1) :=
  inferInstanceAs <| Epi (H1CoresCoinf A N).g

/-- Surjectivity of degree-`1` coinflation `coinf A N 1` on elements. -/
theorem coinf_one_surjective (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Function.Surjective (coinf A N 1).hom :=
  (ModuleCat.epi_iff_surjective (coinf A N 1)).1 inferInstance

/-- Unbundled downward dimension-shift short complex `Ω₁ A ⟶ Ind_⊥^G A ⟶ A`. -/
abbrev shiftSES (A : Rep.{u} k G) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (Rep.dimensionShiftDownι A) (Rep.indBotCounit A)
    (Rep.dimensionShiftDownι_comp_indBotCounit A)

/-- `shiftSES A` is short exact in `Rep k G`. -/
theorem shiftSES_shortExact (A : Rep.{u} k G) : (shiftSES A).ShortExact := by
  simpa only [Rep.dimensionShiftDownSES_def] using Rep.dimensionShiftDownSES_shortExact A

/-- Restriction `(shiftSES A).map (Rep.resFunctor f)` along `f : H →* G` is short exact. -/
theorem shiftSES_res_shortExact {H : Type u} [Group H] (A : Rep.{u} k G) (f : H →* G) :
    ((shiftSES A).map (Rep.resFunctor f)).ShortExact := by
  simpa only [Rep.dimensionShiftDownSES_def] using Rep.dimensionShiftDownSES_res_shortExact A f

/-- Exactness `range f = ker g` transports across a commutative ladder of `k`-linear
equivalences. -/
theorem range_eq_ker_of_linearEquiv {M₁ M₂ M₃ N₁ N₂ N₃ : Type u}
    [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂] [AddCommGroup M₃] [Module k M₃]
    [AddCommGroup N₁] [Module k N₁] [AddCommGroup N₂] [Module k N₂] [AddCommGroup N₃] [Module k N₃]
    {f : M₁ →ₗ[k] M₂} {g : M₂ →ₗ[k] M₃} {f' : N₁ →ₗ[k] N₂} {g' : N₂ →ₗ[k] N₃}
    (e₁ : M₁ ≃ₗ[k] N₁) (e₂ : M₂ ≃ₗ[k] N₂) (e₃ : M₃ ≃ₗ[k] N₃)
    (hf : ∀ x, f' (e₁ x) = e₂ (f x)) (hg : ∀ y, g' (e₂ y) = e₃ (g y))
    (hex : LinearMap.range f = LinearMap.ker g) : LinearMap.range f' = LinearMap.ker g' := by
  ext y'; obtain ⟨y, rfl⟩ := e₂.surjective y'
  have hm : e₂ y ∈ LinearMap.range f' ↔ y ∈ LinearMap.range f :=
    ⟨fun ⟨x', hx'⟩ ↦ ⟨e₁.symm x', e₂.injective
      ((hf _).symm.trans ((congrArg f' (e₁.apply_symm_apply x')).trans hx'))⟩,
     fun ⟨x, hx⟩ ↦ ⟨e₁ x, (hf x).trans (congrArg e₂ hx)⟩⟩
  have hk : e₂ y ∈ LinearMap.ker g' ↔ y ∈ LinearMap.ker g := by
    change g' (e₂ y) = 0 ↔ g y = 0; rw [hg y]; exact LinearEquiv.map_eq_zero_iff e₃
  exact hm.trans ((SetLike.ext_iff.1 hex y).trans hk.symm)

/-- Compatibility of degree-`0` group-homology change-of-groups `map f ψ 0` with `H0Iso` and a
coinvariant morphism `q`. -/
theorem map_zero_comp_H0Iso_hom {H₁ H₂ : Type u} [Group H₁] [Group H₂] (f : H₁ →* H₂)
    {X₁ : Rep.{u} k H₁} {X₂ : Rep.{u} k H₂} (ψ : X₁ ⟶ Rep.res f X₂)
    (q : (Rep.coinvariantsFunctor k H₁).obj X₁ ⟶ (Rep.coinvariantsFunctor k H₂).obj X₂)
    (hq : ∀ x : X₁, q.hom (Coinvariants.mk X₁.ρ x) = Coinvariants.mk X₂.ρ (ψ.hom x)) :
    map f ψ 0 ≫ (H0Iso X₂).hom = (H0Iso X₁).hom ≫ q := by
  rw [← cancel_epi (H0π X₁), H0π_comp_map_assoc, H0π_comp_H0Iso_hom, H0π_comp_H0Iso_hom_assoc]
  exact ModuleCat.hom_ext <| LinearMap.ext fun x ↦ (hq x).symm

/-- `(G ⧸ N)`-equivariant connecting morphism `H₁(N, Res_N A) ⟶ (Ω₁ A)_N`. -/
def coinvariantConnectingHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    quotientHomologyRep A N 1 ⟶ (Rep.dimensionShiftDown A).quotientToCoinvariants N :=
  Rep.ofHom
    { toLinearMap := (δ (shiftSES_res_shortExact A N.subtype) 1 0 rfl ≫
        (H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).hom).hom
      isIntertwining' q := QuotientGroup.induction_on q fun g ↦ by
        ext z; let hSN := shiftSES_res_shortExact A N.subtype
        let Φ : (shiftSES A).map (Rep.resFunctor N.subtype) ⟶
            ((shiftSES A).map (Rep.resFunctor N.subtype)).map
              (Rep.resFunctor (normalConjHom N g)) :=
          ⟨normalConjResHom (Rep.dimensionShiftDown A) N g,
           normalConjResHom (Rep.indBot k G A.V) N g, normalConjResHom A N g,
           (normalConjResHom_naturality (Rep.dimensionShiftDownι A) N g).symm,
           (normalConjResHom_naturality (Rep.indBotCounit A) N g).symm⟩
        have hδ := TauCeti.groupHomology.δ_naturality (normalConjHom N g) hSN hSN Φ 1 0 rfl
        let ρQ := ((Rep.dimensionShiftDown A).quotientToCoinvariants N).ρ (g : G ⧸ N)
        have hH0 := map_zero_comp_H0Iso_hom (normalConjHom N g)
          (normalConjResHom (Rep.dimensionShiftDown A) N g) (ModuleCat.ofHom ρQ) fun w ↦ by
            change ρQ (Coinvariants.mk ((Rep.dimensionShiftDown A).ρ.comp N.subtype) w) =
              Coinvariants.mk ((Rep.dimensionShiftDown A).ρ.comp N.subtype)
                ((normalConjResHom (Rep.dimensionShiftDown A) N g).hom w)
            rw [normalConjResHom_hom_apply]; rfl
        have htot := (Category.assoc _ _ _).trans <| (congrArg (δ hSN 1 0 rfl ≫ ·) hH0.symm).trans
          ((Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ (H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).hom) hδ).trans
              (Category.assoc _ _ _))
        simpa [conjActMap_def, Φ, ρQ] using congr(($htot).hom z).symm }

/-- Underlying linear map of `groupHomology.coinvariantConnectingHom`. -/
theorem coinvariantConnectingHom_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (coinvariantConnectingHom A N).hom.toLinearMap =
      (δ (shiftSES_res_shortExact A N.subtype) 1 0 rfl ≫
        (H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).hom).hom := (rfl)

/-- `coinvariantConnectingHom A N` is a monomorphism in `Rep k (G ⧸ N)`. -/
instance mono_coinvariantConnectingHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Mono (coinvariantConnectingHom A N) := by
  have : Mono (δ (shiftSES_res_shortExact A N.subtype) 1 0 rfl) :=
    mono_δ_res_dimensionShiftDown_zero A N
  exact (Rep.mono_iff_injective _).2 <|
    (ModuleCat.mono_iff_injective (_ ≫ (H0Iso _).hom)).1 inferInstance

/-- Exactness at `(Ω₁ A)_N`: `range (coinvariantConnectingHom A N) = ker ((ι_A)_N)`. -/
theorem range_coinvariantConnectingHom_eq_ker (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    LinearMap.range (coinvariantConnectingHom A N).hom.toLinearMap =
      LinearMap.ker (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom.toLinearMap :=
  have hc := map_id_comp_H0Iso_hom ((shiftSES A).map (Rep.resFunctor N.subtype)).f
  range_eq_ker_of_linearEquiv (LinearEquiv.refl k _)
    (H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).toLinearEquiv
    (H0Iso (Rep.res N.subtype (Rep.indBot k G A.V))).toLinearEquiv (fun _ ↦ rfl)
    (fun u ↦ (congr(($hc).hom u)).symm)
    (mapShortComplex₁_exact (shiftSES_res_shortExact A N.subtype) (i := 1) (j := 0)
      rfl).moduleCat_range_eq_ker

/-- Exactness at `(Ind_⊥^G A)_N`: `range ((ι_A)_N) = ker ((ε_A)_N)`. -/
theorem range_quotientToCoinvariants_dimensionShiftDownι_eq_ker (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] :
    LinearMap.range (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom.toLinearMap =
      LinearMap.ker (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom.toLinearMap :=
  let S_N := (shiftSES A).map (Rep.resFunctor N.subtype)
  have hc₁ := map_id_comp_H0Iso_hom S_N.f; have hc₂ := map_id_comp_H0Iso_hom S_N.g
  range_eq_ker_of_linearEquiv (H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown A))).toLinearEquiv
    (H0Iso (Rep.res N.subtype (Rep.indBot k G A.V))).toLinearEquiv
    (H0Iso (Rep.res N.subtype A)).toLinearEquiv (fun w ↦ (congr(($hc₁).hom w)).symm)
    (fun u ↦ (congr(($hc₂).hom u)).symm)
    (mapShortComplex₂_exact (shiftSES_res_shortExact A N.subtype) 0).moduleCat_range_eq_ker

/-- Naturality of `coinvariantConnectingHom` with respect to `G`-equivariant `ψ : A ⟶ B`. -/
@[reassoc] theorem coinvariantConnectingHom_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] : quotientHomologyRepMap ψ N 1 ≫ coinvariantConnectingHom B N =
      coinvariantConnectingHom A N ≫
        Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownMap ψ) N := by
  let hSNA := shiftSES_res_shortExact A N.subtype; let hSNB := shiftSES_res_shortExact B N.subtype
  let Φ : (shiftSES A).map (Rep.resFunctor N.subtype) ⟶
      ((shiftSES B).map (Rep.resFunctor N.subtype)).map (Rep.resFunctor (MonoidHom.id N)) :=
    ⟨(Rep.resFunctor N.subtype).map (Rep.dimensionShiftDownMap ψ),
     (Rep.resFunctor N.subtype).map (Rep.indBotMap ψ), (Rep.resFunctor N.subtype).map ψ,
     congrArg (Rep.resFunctor N.subtype).map (Rep.dimensionShiftDownι_naturality ψ),
     congrArg (Rep.resFunctor N.subtype).map (Rep.indBotCounit_naturality ψ)⟩
  have hδ := (TauCeti.groupHomology.δ_naturality (MonoidHom.id N) hSNA hSNB Φ 1 0 rfl).symm
  have hH0 := map_id_comp_H0Iso_hom ((Rep.resFunctor N.subtype).map (Rep.dimensionShiftDownMap ψ))
  ext z
  have hLHS : (coinvariantConnectingHom B N).hom ((quotientHomologyRepMap ψ N 1).hom z) =
      ((H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown B))).hom).hom
        ((map (MonoidHom.id N) Φ.τ₃ 1 ≫ δ hSNB 1 0 rfl).hom z) := by
    rw [quotientHomologyRepMap_hom_apply]; rfl
  exact hLHS.trans ((congrArg ((H0Iso (Rep.res N.subtype (Rep.dimensionShiftDown B))).hom).hom
    (congr(($hδ).hom z))).trans (congr(($hH0).hom ((δ hSNA 1 0 rfl).hom z))))

/-- Left half `H₁(N, Res_N A) ⟶ (Ω₁ A)_N ⟶ (Ind_⊥^G A)_N` of the four-term coinvariant sequence. -/
def coinvariantFourTermLeftShortComplex (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (coinvariantConnectingHom A N)
    (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N) (by
      ext z; have hz : (coinvariantConnectingHom A N).hom z ∈
        LinearMap.range (coinvariantConnectingHom A N).hom.toLinearMap := ⟨z, rfl⟩
      rwa [range_coinvariantConnectingHom_eq_ker] at hz)

/-- Exactness of `coinvariantFourTermLeftShortComplex A N` at `(Ω₁ A)_N`. -/
theorem coinvariantFourTermLeftShortComplex_exact (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (coinvariantFourTermLeftShortComplex A N).Exact :=
  (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ by
      have hy' : y ∈ LinearMap.ker
        (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom.toLinearMap := hy
      rwa [← range_coinvariantConnectingHom_eq_ker] at hy'

/-- Right half `(Ω₁ A)_N ⟶ (Ind_⊥^G A)_N ⟶ A_N` of the four-term coinvariant sequence. -/
def coinvariantFourTermRightShortComplex (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N)
    (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N) (by
      rw [← Rep.quotientToCoinvariantsMap_comp, Rep.dimensionShiftDownι_comp_indBotCounit]
      ext; rfl)

/-- Exactness of `coinvariantFourTermRightShortComplex A N` at `(Ind_⊥^G A)_N`. -/
theorem coinvariantFourTermRightShortComplex_exact (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (coinvariantFourTermRightShortComplex A N).Exact :=
  (forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ by
      have hy' : y ∈ LinearMap.ker
        (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom.toLinearMap := hy
      rwa [← range_quotientToCoinvariants_dimensionShiftDownι_eq_ker] at hy'

/-- Underlying `k`-submodule `ker ((Ind_⊥^G A)_N ⟶ A_N)` of `(Ind_⊥^G A)_N`. -/
@[expose] def coinvariantIndBotKerSubmodule (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Submodule k ((Rep.indBot k G A.V).quotientToCoinvariants N).V :=
  LinearMap.ker (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom.toLinearMap

/-- `(G ⧸ N)`-stability of `coinvariantIndBotKerSubmodule A N`. -/
theorem coinvariantIndBotKer_subrep_inv (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (q : G ⧸ N) : coinvariantIndBotKerSubmodule A N ≤
      (coinvariantIndBotKerSubmodule A N).comap
        (((Rep.indBot k G A.V).quotientToCoinvariants N).ρ q) := fun v hv ↦ by
  change (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom
    ((((Rep.indBot k G A.V).quotientToCoinvariants N).ρ q) v) = 0
  rw [Rep.hom_comm_apply, show (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom v = 0
    from hv, map_zero]

/-- Kernel `(G ⧸ N)`-representation `K_A = ker((Ind_⊥^G A)_N ⟶ A_N)` splitting the four-term
coinvariant exact sequence. -/
@[expose] def coinvariantIndBotKer (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    Rep.{u} k (G ⧸ N) :=
  Rep.of <| Representation.subrepresentation ((Rep.indBot k G A.V).quotientToCoinvariants N).ρ
    (coinvariantIndBotKerSubmodule A N) (coinvariantIndBotKer_subrep_inv A N)

/-- Canonical monomorphism `j_A : K_A ⟶ (Ind_⊥^G A)_N`. -/
def coinvariantIndBotKerι (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    coinvariantIndBotKer A N ⟶ (Rep.indBot k G A.V).quotientToCoinvariants N :=
  Rep.ofHom ⟨(coinvariantIndBotKerSubmodule A N).subtype, fun _ ↦ by ext; rfl⟩

@[simp, grind =] theorem coinvariantIndBotKerι_hom_apply (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (x : coinvariantIndBotKer A N) : (coinvariantIndBotKerι A N).hom x = x.val := (rfl)

/-- Canonical epimorphism `p_A : (Ω₁ A)_N ⟶ K_A` factoring `(ι_A)_N`. -/
def coinvariantShiftProj (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (Rep.dimensionShiftDown A).quotientToCoinvariants N ⟶ coinvariantIndBotKer A N :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (coinvariantIndBotKerSubmodule A N)
        (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom.toLinearMap fun y ↦ by
          rw [coinvariantIndBotKerSubmodule,
            ← range_quotientToCoinvariants_dimensionShiftDownι_eq_ker A N]; exact ⟨y, rfl⟩
      isIntertwining' q := LinearMap.ext fun y ↦ Subtype.ext <|
        Rep.hom_comm_apply (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N) q y }

@[simp, grind =] theorem coe_coinvariantShiftProj_apply (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (y : (Rep.dimensionShiftDown A).quotientToCoinvariants N) :
    ((coinvariantShiftProj A N).hom y).val =
      (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom y := (rfl)

/-- `p_A ≫ j_A = (ι_A)_N`. -/
@[reassoc (attr := simp)] theorem coinvariantShiftProj_comp_ι (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] : coinvariantShiftProj A N ≫ coinvariantIndBotKerι A N =
      Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N := by ext; rfl

/-- `j_A : K_A ⟶ (Ind_⊥^G A)_N` followed by `(ε_A)_N` is zero. -/
theorem coinvariantIndBotKerι_comp_counit (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    coinvariantIndBotKerι A N ≫ Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N = 0 := by
  ext x; exact x.property

/-- Right short exact sequence `0 ⟶ K_A ⟶ (Ind_⊥^G A)_N ⟶ A_N ⟶ 0` in `Rep k (G ⧸ N)`. -/
@[expose] def coinvariantIndBotShortComplex (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (coinvariantIndBotKerι A N)
    (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N) (coinvariantIndBotKerι_comp_counit A N)

/-- `coinvariantIndBotShortComplex A N` is short exact in `Rep k (G ⧸ N)`. -/
theorem coinvariantIndBotShortComplex_shortExact (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (coinvariantIndBotShortComplex A N).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).reflects_exact_of_faithful _ <|
      (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩)
    ((Rep.mono_iff_injective _).2 Subtype.val_injective)
    ((Rep.epi_iff_surjective _).2 fun y ↦ by
      obtain ⟨a, rfl⟩ := Coinvariants.mk_surjective _ y
      obtain ⟨v, rfl⟩ := (Rep.epi_iff_surjective (Rep.indBotCounit A)).1 inferInstance a
      exact ⟨Coinvariants.mk _ v, rfl⟩)

/-- `coinvariantConnectingHom A N` followed by `coinvariantShiftProj A N` is zero. -/
theorem coinvariantConnectingHom_comp_proj (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    coinvariantConnectingHom A N ≫ coinvariantShiftProj A N = 0 :=
  Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun z ↦ Subtype.ext <| by
    change ((coinvariantShiftProj A N).hom ((coinvariantConnectingHom A N).hom z)).val = 0
    rw [coe_coinvariantShiftProj_apply]
    have hz : (coinvariantConnectingHom A N).hom z ∈
      LinearMap.range (coinvariantConnectingHom A N).hom.toLinearMap := ⟨z, rfl⟩
    rwa [range_coinvariantConnectingHom_eq_ker] at hz

/-- Left short exact sequence `0 ⟶ H₁(N, Res_N A) ⟶ (Ω₁ A)_N ⟶ K_A ⟶ 0` in `Rep k (G ⧸ N)`. -/
@[expose] def coinvariantShiftShortComplex (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ShortComplex (Rep.{u} k (G ⧸ N)) :=
  ShortComplex.mk (coinvariantConnectingHom A N) (coinvariantShiftProj A N)
    (coinvariantConnectingHom_comp_proj A N)

/-- `coinvariantShiftShortComplex A N` is short exact in `Rep k (G ⧸ N)`. -/
theorem coinvariantShiftShortComplex_shortExact (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    (coinvariantShiftShortComplex A N).ShortExact :=
  ShortComplex.ShortExact.mk'
    ((forget₂ (Rep.{u} k (G ⧸ N)) (ModuleCat k)).reflects_exact_of_faithful _ <|
      (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ by
        have hy' : y ∈ LinearMap.ker
            (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A) N).hom.toLinearMap :=
          congrArg Subtype.val hy
        rwa [← range_coinvariantConnectingHom_eq_ker] at hy')
    (mono_coinvariantConnectingHom A N)
    ((Rep.epi_iff_surjective _).2 fun x ↦ by
      have hx : x.val ∈ LinearMap.ker
          (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom.toLinearMap := x.property
      rw [← range_quotientToCoinvariants_dimensionShiftDownι_eq_ker] at hx
      rcases hx with ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩)

/-- Functorial morphism `K_A ⟶ K_B` in `Rep k (G ⧸ N)` induced by `ψ : A ⟶ B`. -/
def coinvariantIndBotKerMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal] :
    coinvariantIndBotKer A N ⟶ coinvariantIndBotKer B N :=
  Rep.ofHom
    { toLinearMap := LinearMap.codRestrict (coinvariantIndBotKerSubmodule B N)
        ((Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N).hom.toLinearMap ∘ₗ
          (coinvariantIndBotKerSubmodule A N).subtype) fun x ↦ by
          have hc : Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N ≫
              Rep.quotientToCoinvariantsMap (Rep.indBotCounit B) N =
            Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N ≫
              Rep.quotientToCoinvariantsMap ψ N := by
            rw [← Rep.quotientToCoinvariantsMap_comp, ← Rep.quotientToCoinvariantsMap_comp,
              Rep.indBotCounit_naturality]
          exact (congr(($hc).hom x.val)).trans (by
            change (Rep.quotientToCoinvariantsMap ψ N).hom
              ((Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom x.val) = 0
            rw [show (Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N).hom x.val =
                0 from x.property,
              map_zero])
      isIntertwining' q := LinearMap.ext fun x ↦ Subtype.ext <|
        Rep.hom_comm_apply (Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N) q x.val }

@[simp, grind =] theorem coe_coinvariantIndBotKerMap_apply {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] (x : coinvariantIndBotKer A N) :
    ((coinvariantIndBotKerMap ψ N).hom x).val =
      (Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N).hom x.val := (rfl)

/-- Morphism of right short exact sequences `coinvariantIndBotShortComplex` induced by `ψ`. -/
def coinvariantIndBotShortComplexMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal] :
    coinvariantIndBotShortComplex A N ⟶ coinvariantIndBotShortComplex B N where
  τ₁ := coinvariantIndBotKerMap ψ N
  τ₂ := Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N
  τ₃ := Rep.quotientToCoinvariantsMap ψ N
  comm₁₂ := by ext; rfl
  comm₂₃ := by
    change Rep.quotientToCoinvariantsMap (Rep.indBotMap ψ) N ≫
        Rep.quotientToCoinvariantsMap (Rep.indBotCounit B) N =
      Rep.quotientToCoinvariantsMap (Rep.indBotCounit A) N ≫ Rep.quotientToCoinvariantsMap ψ N
    rw [← Rep.quotientToCoinvariantsMap_comp, ← Rep.quotientToCoinvariantsMap_comp,
      Rep.indBotCounit_naturality]

@[simp] theorem coinvariantIndBotShortComplexMap_τ₁ {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] :
    (coinvariantIndBotShortComplexMap ψ N).τ₁ = coinvariantIndBotKerMap ψ N := (rfl)

@[simp] theorem coinvariantIndBotShortComplexMap_τ₃ {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] :
    (coinvariantIndBotShortComplexMap ψ N).τ₃ = Rep.quotientToCoinvariantsMap ψ N := (rfl)

/-- Morphism of left short exact sequences `coinvariantShiftShortComplex` induced by `ψ`. -/
def coinvariantShiftShortComplexMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal] :
    coinvariantShiftShortComplex A N ⟶ coinvariantShiftShortComplex B N where
  τ₁ := quotientHomologyRepMap ψ N 1
  τ₂ := Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownMap ψ) N
  τ₃ := coinvariantIndBotKerMap ψ N
  comm₁₂ := coinvariantConnectingHom_naturality ψ N
  comm₂₃ := Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun
      (y : (Rep.dimensionShiftDown A).quotientToCoinvariants N) ↦ Subtype.ext <| by
    have hL : ((coinvariantShiftProj B N).hom
        ((Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownMap ψ) N).hom y)).val =
      (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownMap ψ ≫
        Rep.dimensionShiftDownι B) N).hom y := by
      rw [coe_coinvariantShiftProj_apply, Rep.quotientToCoinvariantsMap_comp]; rfl
    have hR : ((coinvariantIndBotKerMap ψ N).hom ((coinvariantShiftProj A N).hom y)).val =
      (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownι A ≫ Rep.indBotMap ψ) N).hom y := by
      rw [coe_coinvariantIndBotKerMap_apply, coe_coinvariantShiftProj_apply,
        Rep.quotientToCoinvariantsMap_comp]; rfl
    exact hL.trans ((by rw [Rep.dimensionShiftDownι_naturality] :
      (Rep.quotientToCoinvariantsMap (Rep.dimensionShiftDownMap ψ ≫
        Rep.dimensionShiftDownι B) N).hom y = _).trans hR.symm)

@[simp] theorem coinvariantShiftShortComplexMap_τ₁ {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] :
    (coinvariantShiftShortComplexMap ψ N).τ₁ = quotientHomologyRepMap ψ N 1 := (rfl)

@[simp] theorem coinvariantShiftShortComplexMap_τ₃ {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] :
    (coinvariantShiftShortComplexMap ψ N).τ₃ = coinvariantIndBotKerMap ψ N := (rfl)
end CoinflationAndConnectingSequence
end groupHomology
end
