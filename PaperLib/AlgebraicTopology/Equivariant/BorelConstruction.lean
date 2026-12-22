module

public import PaperLib.Topology.Homotopy.EquivariantDescent
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Trivialization
import TauCeti.Topology.Covering.AssociatedBundle
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Borel Homotopy Quotients, Cartan--Borel Collapse, and Borel Equivariant Cohomology

Functoriality, homotopy descent, trivial-action product decompositions, and quotient-covering Serre
fibrations for balanced products $E \times_G X$, specialized to Milnor's universal $G$-space $EG$
over $BG$ to build the Borel homotopy quotient $X_G = EG \times_G X$, Borel equivariant homology
$H_*^G(X; M)$ and cohomology $H^*_G(X; R, M)$ with its $H^*(BG; k)$ cup action, fixed-point section
splittings, discrete regular collapse, the Cartan--Borel theorem, and `[Nontrivial]` witnesses.

## Main declarations

- `TauCeti.BalancedProduct`: `mapEquivariant`, `homeomorphOfEquivariantHomeomorph`,
  `homotopyOfEquivariantHomotopy`, `homotopyEquivOfEquivariantHomotopyEquiv`,
  `trivialHomeomorphProd`, `quotientProj`, `quotientTrivialization`, `quotientFiberHomeomorph`,
  `mem_serreFibrations_quotientProj`.
- `AlgebraicTopology`: `borelSpace`, `borelMk`, `borelBaseProj`, `borelFiberIncl`, `borelMap`,
  `borelHomeomorph`, `borelChangeOfGroup`, `borelFixedSection`, `borelFixedLocusMap`,
  `borelHomology`, `borelHomologyMap`, `borelCohomology`, `borelCohomologyMap`,
  `borelBaseCohomologyPullback`, `borelCupAction`, `borelHomologyIsoOfEquivariantHomotopyEquiv`,
  `borelCohomologyIsoOfEquivariantHomotopyEquiv`, `borelCohomologyUniqueIsoGroupCohomology`,
  `borelHomologyUniqueIsoGroupHomology`, `borelSelfHomeomorph`, `instContractibleSpaceBorelSelf`,
  `borelQuotientProj`, `isWeakHomotopyEquivalence_borelQuotientProj`,
  `borelHomologyIsoOfQuotientCovering`, `borelCohomologyFieldEquivOfQuotientCovering`,
  `not_exists_borelSection_self`. -/
@[expose] public section
noncomputable section
open CategoryTheory Limits MonoidalCategory Topology
open scoped unitInterval ContinuousMap
/-! ### 1. Balanced-Product Functoriality, Homotopy Descent, and Quotient-Covering Bundles -/
namespace TauCeti.BalancedProduct
section EquivariantFunctoriality
variable {G E X Y Z : Type*} [Group G]
  [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G E] [MulAction G X] [MulAction G Y] [MulAction G Z]
variable (E) in
/-- Continuous map $E \times_G X \to E \times_G Y$ induced by a $G$-equivariant continuous map. -/
def mapEquivariant (f : EquivariantMap G X Y) : C(BalancedProduct G E X, BalancedProduct G E Y) :=
  ⟨mapRight f f.map_smul, continuous_mapRight f f.map_smul f.continuous⟩

/-- Definitional unfolding of `mapEquivariant E f` in terms of `mapRight`. -/
lemma mapEquivariant_def (f : EquivariantMap G X Y) :
    mapEquivariant E f = ⟨mapRight f f.map_smul, continuous_mapRight f f.map_smul f.continuous⟩ :=
  rfl

/-- Evaluation of `mapEquivariant E f` on a balanced-product equivalence class. -/
@[simp, grind =] theorem mapEquivariant_mk (f : EquivariantMap G X Y) (e : E) (x : X) :
    mapEquivariant E f (mk G e x) = mk G e (f x) := mapRight_mk f f.map_smul e x

/-- `mapEquivariant E` sends the identity equivariant map to the identity continuous map. -/
@[simp, grind =] theorem mapEquivariant_id :
    mapEquivariant E (EquivariantMap.id G X) = ContinuousMap.id (BalancedProduct G E X) := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z; exact mapEquivariant_mk _ e x

/-- `mapEquivariant E` preserves composition of $G$-equivariant continuous maps. -/
@[simp, grind =] theorem mapEquivariant_comp (k : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    mapEquivariant E (k.comp f) = (mapEquivariant E k).comp (mapEquivariant E f) := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z
  change mapEquivariant E (k.comp f) (mk G e x) = mapEquivariant E k (mapEquivariant E f (mk G e x))
  rw [mapEquivariant_mk, mapEquivariant_mk, mapEquivariant_mk, EquivariantMap.comp_apply]

variable (E) in
/-- Homeomorphism $E \times_G X \simeq_t E \times_G Y$ induced by $h : X \simeq_{t, G} Y$. -/
def homeomorphOfEquivariantHomeomorph (h : EquivariantHomeomorph G X Y) :
    BalancedProduct G E X ≃ₜ BalancedProduct G E Y where
  toFun := mapEquivariant E h.toEquivariantMap; invFun := mapEquivariant E h.symm.toEquivariantMap
  left_inv z := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z
    change mapEquivariant E h.symm.toEquivariantMap
      (mapEquivariant E h.toEquivariantMap (mk G e x)) = mk G e x
    rw [mapEquivariant_mk, mapEquivariant_mk]; simp
  right_inv z := by
    obtain ⟨⟨e, y⟩, rfl⟩ := Quotient.mk''_surjective z
    change mapEquivariant E h.toEquivariantMap
      (mapEquivariant E h.symm.toEquivariantMap (mk G e y)) = mk G e y
    rw [mapEquivariant_mk, mapEquivariant_mk]; simp
  continuous_toFun := (mapEquivariant E h.toEquivariantMap).continuous
  continuous_invFun := (mapEquivariant E h.symm.toEquivariantMap).continuous

/-- Evaluation of `homeomorphOfEquivariantHomeomorph E h` on a balanced-product class. -/
@[simp, grind =] theorem homeomorphOfEquivariantHomeomorph_mk (h : EquivariantHomeomorph G X Y)
    (e : E) (x : X) : homeomorphOfEquivariantHomeomorph E h (mk G e x) = mk G e (h x) :=
  mapEquivariant_mk h.toEquivariantMap e x

/-- Evaluation of `(homeomorphOfEquivariantHomeomorph E h).symm` on a balanced-product class. -/
@[simp, grind =] theorem homeomorphOfEquivariantHomeomorph_symm_mk
    (h : EquivariantHomeomorph G X Y) (e : E) (y : Y) :
    (homeomorphOfEquivariantHomeomorph E h).symm (mk G e y) = mk G e (h.symm y) :=
  mapEquivariant_mk h.symm.toEquivariantMap e y

/-- `homeomorphOfEquivariantHomeomorph E` preserves identity homeomorphisms. -/
@[simp, grind =] theorem homeomorphOfEquivariantHomeomorph_refl :
    homeomorphOfEquivariantHomeomorph E (EquivariantHomeomorph.refl G X) =
      Homeomorph.refl (BalancedProduct G E X) := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z
  exact homeomorphOfEquivariantHomeomorph_mk (EquivariantHomeomorph.refl G X) e x

/-- `homeomorphOfEquivariantHomeomorph E` commutes with `.symm`. -/
@[simp, grind =] theorem homeomorphOfEquivariantHomeomorph_symm (h : EquivariantHomeomorph G X Y) :
    homeomorphOfEquivariantHomeomorph E h.symm = (homeomorphOfEquivariantHomeomorph E h).symm := rfl

/-- `homeomorphOfEquivariantHomeomorph E` preserves composition of equivariant homeomorphisms. -/
@[simp, grind =] theorem homeomorphOfEquivariantHomeomorph_trans
    (h₁ : EquivariantHomeomorph G X Y) (h₂ : EquivariantHomeomorph G Y Z) :
    homeomorphOfEquivariantHomeomorph E (h₁.trans h₂) =
      (homeomorphOfEquivariantHomeomorph E h₁).trans (homeomorphOfEquivariantHomeomorph E h₂) := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z
  change homeomorphOfEquivariantHomeomorph E (h₁.trans h₂) (mk G e x) =
    homeomorphOfEquivariantHomeomorph E h₂ (homeomorphOfEquivariantHomeomorph E h₁ (mk G e x))
  rw [homeomorphOfEquivariantHomeomorph_mk, homeomorphOfEquivariantHomeomorph_mk,
    homeomorphOfEquivariantHomeomorph_mk, EquivariantHomeomorph.trans_apply]

variable (E) in
/-- Continuous homotopy on $E \times_G X \to E \times_G Y$ descended from $F : f_0 \sim_G f_1$. -/
def homotopyOfEquivariantHomotopy {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    (mapEquivariant E f₀).Homotopy (mapEquivariant E f₁) :=
  let qY : C(E × Y, BalancedProduct G E Y) :=
    ⟨Quotient.mk (MulAction.orbitRel G (E × Y)), continuous_quotient_mk'⟩
  isQuotientMap_quotient_mk'.liftHomotopy
    (f₀ := qY.comp ((ContinuousMap.id E).prodMap f₀.toContinuousMap))
    (f₁ := qY.comp ((ContinuousMap.id E).prodMap f₁.toContinuousMap))
    ⟨⟨fun p ↦ mk G p.2.1 (F (p.1, p.2.2)),
      continuous_quotient_mk'.comp ((continuous_fst.comp continuous_snd).prodMk
        (F.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩,
      fun p ↦ congrArg (mk G p.1) (F.apply_zero p.2), fun p ↦ congrArg (mk G p.1) (F.apply_one p.2)⟩
    (fun t p₁ p₂ hp ↦ by
      obtain ⟨g, hg⟩ := mk_eq_mk_iff.mp hp; change mk G p₁.1 (F (t, p₁.2)) = mk G p₂.1 (F (t, p₂.2))
      rw [← hg.1, ← hg.2, F.map_smul, mk_smul_left, inv_smul_smul])
    (fun p ↦ mapEquivariant_mk f₀ p.1 p.2) (fun p ↦ mapEquivariant_mk f₁ p.1 p.2)

/-- Evaluation of `homotopyOfEquivariantHomotopy E F` on $(t, \llbracket e, x \rrbracket)$. -/
@[simp, grind =] theorem homotopyOfEquivariantHomotopy_apply_mk {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (t : I) (e : E) (x : X) :
    homotopyOfEquivariantHomotopy E F (t, mk G e x) = mk G e (F (t, x)) :=
  Topology.IsQuotientMap.liftHomotopy_apply isQuotientMap_quotient_mk' _ _ _ _ t (e, x)

/-- Two $G$-equivariantly homotopic maps induce homotopic maps on balanced products. -/
theorem mapEquivariant_homotopic {f₀ f₁ : EquivariantMap G X Y} (h : EquivariantHomotopic f₀ f₁) :
    (mapEquivariant E f₀).Homotopic (mapEquivariant E f₁) := h.map (homotopyOfEquivariantHomotopy E)

variable (E) in
/-- Homotopy equivalence $E \times_G X \simeq_h E \times_G Y$ induced by $h : X \simeq_{h, G} Y$. -/
def homotopyEquivOfEquivariantHomotopyEquiv (h : EquivariantHomotopyEquiv G X Y) :
    BalancedProduct G E X ≃ₕ BalancedProduct G E Y where
  toFun := mapEquivariant E h.toFun; invFun := mapEquivariant E h.invFun
  left_inv := by
    rw [← mapEquivariant_comp, ← mapEquivariant_id (G := G) (E := E) (X := X)]
    exact mapEquivariant_homotopic h.left_inv
  right_inv := by
    rw [← mapEquivariant_comp, ← mapEquivariant_id (G := G) (E := E) (X := Y)]
    exact mapEquivariant_homotopic h.right_inv

/-- Forward continuous map of `homotopyEquivOfEquivariantHomotopyEquiv E h`. -/
@[simp, grind =] theorem homotopyEquivOfEquivariantHomotopyEquiv_toFun
    (h : EquivariantHomotopyEquiv G X Y) :
    (homotopyEquivOfEquivariantHomotopyEquiv E h).toFun = mapEquivariant E h.toFun := rfl

/-- Inverse continuous map of `homotopyEquivOfEquivariantHomotopyEquiv E h`. -/
@[simp, grind =] theorem homotopyEquivOfEquivariantHomotopyEquiv_invFun
    (h : EquivariantHomotopyEquiv G X Y) :
    (homotopyEquivOfEquivariantHomotopyEquiv E h).invFun = mapEquivariant E h.invFun := rfl

/-- Evaluation of `homotopyEquivOfEquivariantHomotopyEquiv E h` on a balanced-product class. -/
@[grind =] theorem homotopyEquivOfEquivariantHomotopyEquiv_mk
    (h : EquivariantHomotopyEquiv G X Y) (e : E) (x : X) :
    homotopyEquivOfEquivariantHomotopyEquiv E h (mk G e x) = mk G e (h x) :=
  mapEquivariant_mk h.toFun e x
end EquivariantFunctoriality
section TrivialAction
variable {G E X : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [ContinuousConstSMul G E] [MulAction G X]
/-- Product decomposition $E \times_G X \simeq_t (E / G) \times X$ for trivial $G$-action on $X$. -/
def trivialHomeomorphProd (hX : ∀ (g : G) (x : X), g • x = x) :
    BalancedProduct G E X ≃ₜ MulAction.orbitRel.Quotient G E × X :=
  ⟨⟨Quotient.lift (fun p : E × X ↦ (Quotient.mk (MulAction.orbitRel G E) p.1, p.2))
      fun _ _ ⟨g, hg⟩ ↦ by rw [← hg]; exact Prod.ext (Quotient.sound ⟨g, rfl⟩) (hX g _),
    fun p ↦ Quotient.liftOn p.1 (fun e ↦ mk G e p.2) fun _ _ ⟨g, hg⟩ ↦ by
      dsimp only at hg ⊢; rw [← hg, mk_smul_left, hX],
    fun z ↦ Quotient.inductionOn z fun _ ↦ rfl, fun ⟨q, _⟩ ↦ Quotient.inductionOn q fun _ ↦ rfl⟩,
    ((continuous_quotient_mk'.comp continuous_fst).prodMk continuous_snd).quotient_lift _,
    (MulAction.isOpenQuotientMap_quotientMk.prodMap (IsOpenQuotientMap.id (X := X))).isQuotientMap
      |>.continuous_iff.mpr continuous_quotient_mk'⟩

/-- Evaluation of `trivialHomeomorphProd hX` on a balanced-product equivalence class. -/
@[simp, grind =] theorem trivialHomeomorphProd_mk (hX : ∀ (g : G) (x : X), g • x = x) (e : E)
    (x : X) : trivialHomeomorphProd hX (mk G e x) = (Quotient.mk (MulAction.orbitRel G E) e, x) :=
  rfl

/-- Evaluation of `(trivialHomeomorphProd hX).symm` on an orbit-product pair. -/
@[simp, grind =] theorem trivialHomeomorphProd_symm_apply (hX : ∀ (g : G) (x : X), g • x = x)
    (e : E) (x : X) :
    (trivialHomeomorphProd hX).symm (Quotient.mk (MulAction.orbitRel G E) e, x) = mk G e x := rfl
end TrivialAction
section QuotientCoveringBundle
universe u v w
variable {G : Type v} [Group G] {E : Type w} {X B : Type u}
  [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G E] [MulAction G X] {q : X → B}
variable (E) in
/-- Projection $p_q : E \times_G X \to B$ ($\llbracket e, x \rrbracket \mapsto q(x)$) over $q$. -/
def quotientProj (hq : IsQuotientCoveringMap q G) : C(BalancedProduct G E X, B) :=
  ⟨Quotient.lift (fun p : E × X ↦ q p.2) fun _ _ ⟨g, hg⟩ ↦ by rw [← hg]; exact hq.map_smul g,
    (hq.continuous.comp continuous_snd).quotient_lift _⟩

/-- Definitional unfolding of `quotientProj E hq` as a quotient-lifted continuous map. -/
lemma quotientProj_def (hq : IsQuotientCoveringMap q G) : quotientProj E hq =
      ⟨Quotient.lift (fun p : E × X ↦ q p.2) fun _ _ ⟨g, hg⟩ ↦ by rw [← hg]; exact hq.map_smul g,
        (hq.continuous.comp continuous_snd).quotient_lift _⟩ := rfl

/-- Evaluation of `quotientProj E hq` on a balanced-product equivalence class. -/
@[simp, grind =] theorem quotientProj_mk (hq : IsQuotientCoveringMap q G) (e : E) (x : X) :
    quotientProj E hq (mk G e x) = q x := rfl

private lemma deckChange_smul_right (hq : IsQuotientCoveringMap q G) (x₀ x : X)
    (hx : q x ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source) (g : G) :
    hq.deckChange x₀ (g • x) (q x) = g * hq.deckChange x₀ x (q x) := by
  have hgx0 : q x ∈ (hq.isLocalHomeomorph.localInverseAt (g • x)).source := by
    simpa [hq.map_smul] using hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • x)
  have hmul := hq.deckChange_mul_deckChange
    ⟨⟨hx, hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩, hgx0⟩
  rw [hq.deckChange_self_smul x g] at hmul; exact hmul.symm

private lemma deckChange_smul_self_localInverseAt (hq : IsQuotientCoveringMap q G) (x₀ x : X)
    (hx : q x ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source) :
    hq.deckChange x₀ x (q x) • hq.isLocalHomeomorph.localInverseAt x₀ (q x) = x := by
  simpa [hq.isLocalHomeomorph.localInverseAt_apply_self] using
    hq.deckChange_smul_localInverseAt
      ⟨hx, hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩

omit [TopologicalSpace E] in
private def quotientFiberCoord (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    BalancedProduct G E X → E :=
  Quotient.lift (fun p : E × X ↦ by
      classical
      exact if q p.2 ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source then
        (hq.deckChange x₀ p.2 (q p.2))⁻¹ • p.1 else Classical.choice ⟨p.1⟩)
    fun ⟨e, x⟩ ⟨e', x'⟩ ⟨g, hg⟩ ↦ by
      classical
      obtain ⟨rfl, rfl⟩ : g • e' = e ∧ g • x' = x := Prod.mk.inj hg
      by_cases hqx : q x' ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source
      · simp only [hq.map_smul, hqx, ↓reduceIte, deckChange_smul_right hq x₀ x' hqx g,
          mul_inv_rev, mul_smul, inv_smul_smul]
      · simp only [hq.map_smul, hqx, ↓reduceIte]

omit [TopologicalSpace E] in
private lemma quotientFiberCoord_mk_of_mem (hq : IsQuotientCoveringMap q G) (x₀ : X) (e : E)
    {x : X} (hx : q x ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source) :
    quotientFiberCoord hq x₀ (mk G e x) = (hq.deckChange x₀ x (q x))⁻¹ • e := by
  classical
  change (if q x ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source then
      (hq.deckChange x₀ x (q x))⁻¹ • e else Classical.choice ⟨e⟩) = _
  simp only [hx, ↓reduceIte]
section ContinuousTranslations
variable [ContinuousConstSMul G E]
private lemma continuous_deckChange_inv_smul_subtype (hq : IsQuotientCoveringMap q G) (x₀ : X)
    {U : Set (BalancedProduct G E X)}
    (hU : ∀ z : ↥(Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹' U),
      q z.val.2 ∈ (hq.isLocalHomeomorph.localInverseAt x₀).source) :
    Continuous (fun z : ↥(Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹' U) ↦
      (hq.deckChange x₀ z.val.2 (q z.val.2))⁻¹ • z.val.1) := by
  have := hq.toContinuousConstSMul; rw [continuous_iff_continuousAt]; intro z
  set L := hq.isLocalHomeomorph.localInverseAt x₀
  have hsymm : ⇑L.symm = q := hq.isLocalHomeomorph.localInverseAt_symm x₀
  have hx : q z.val.2 ∈ L.source := hU z; set γ := hq.deckChange x₀ z.val.2 (q z.val.2)
  have hxV : z.val.2 ∈ (γ⁻¹ • · : X → X) ⁻¹' L.target := by
    change γ⁻¹ • z.val.2 ∈ L.target
    rw [← deckChange_smul_self_localInverseAt hq x₀ z.val.2 hx, inv_smul_smul]; exact L.map_source
        hx
  have hSubOpen : IsOpen {w : ↥(Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹' U) |
      w.val.2 ∈ (γ⁻¹ • · : X → X) ⁻¹' L.target} :=
    (L.open_target.preimage (continuous_const_smul γ⁻¹)).preimage
      (continuous_snd.comp continuous_subtypeVal)
  refine ((continuous_const_smul γ⁻¹).comp
    (continuous_fst.comp continuous_subtypeVal)).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hSubOpen.mem_nhds hxV] with w hw
  have hLu : L (q w.val.2) = γ⁻¹ • w.val.2 := by
      rw [← hq.map_smul γ⁻¹, ← hsymm]; exact L.right_inv hw
  have hγ : hq.deckChange x₀ w.val.2 (q w.val.2) = γ := by
    rw [hq.deckChange_eq_iff ⟨hU w, hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source⟩,
      hq.isLocalHomeomorph.localInverseAt_apply_self, hLu, smul_inv_smul]
  exact congrArg (fun g : G ↦ g⁻¹ • w.val.1) hγ

private lemma continuousOn_quotientFiberCoord (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    ContinuousOn (quotientFiberCoord (E := E) hq x₀)
      (quotientProj E hq ⁻¹' (hq.isLocalHomeomorph.localInverseAt x₀).source) := by
  set S := (hq.isLocalHomeomorph.localInverseAt x₀).source
  set U : Set (BalancedProduct G E X) := quotientProj E hq ⁻¹' S
  have hOpenU : IsOpen U :=
    (hq.isLocalHomeomorph.localInverseAt x₀).open_source.preimage (quotientProj E hq).continuous
  have hqMap : IsQuotientMap (U.restrictPreimage (Quotient.mk (MulAction.orbitRel G (E × X)))) :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen hOpenU
  have hmem : ∀ z : ↥(Quotient.mk (MulAction.orbitRel G (E × X)) ⁻¹' U), q z.val.2 ∈ S :=
      fun z ↦ z.property
  rw [continuousOn_iff_continuous_domRestrict, hqMap.continuous_iff]
  refine (continuous_deckChange_inv_smul_subtype (E := E) (U := U) hq x₀ hmem).congr fun z ↦ ?_
  exact (quotientFiberCoord_mk_of_mem hq x₀ z.val.1 (hmem z)).symm

variable (E) in
/-- Bundle trivialization of $p_q : E \times_G X \to B$ over the local inverse domain at $x_0$. -/
@[no_expose] def quotientTrivialization (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    Bundle.Trivialization E (quotientProj E hq) where
  toFun z := (quotientProj E hq z, quotientFiberCoord hq x₀ z)
  invFun p := mk G p.2 (hq.isLocalHomeomorph.localInverseAt x₀ p.1)
  source := quotientProj E hq ⁻¹' (hq.isLocalHomeomorph.localInverseAt x₀).source
  target := (hq.isLocalHomeomorph.localInverseAt x₀).source ×ˢ Set.univ
  map_source' _ hz := ⟨hz, trivial⟩
  map_target' p hp := by
    change q (hq.isLocalHomeomorph.localInverseAt x₀ p.1) ∈
      (hq.isLocalHomeomorph.localInverseAt x₀).source
    rw [hq.isLocalHomeomorph.apply_localInverseAt_of_mem hp.1]; exact hp.1
  left_inv' z hz := by
    obtain ⟨⟨e, x⟩, rfl⟩ := Quotient.mk''_surjective z
    change mk G (quotientFiberCoord hq x₀ (mk G e x))
      (hq.isLocalHomeomorph.localInverseAt x₀ (q x)) = mk G e x
    rw [quotientFiberCoord_mk_of_mem hq x₀ e hz, mk_smul_left, inv_inv,
      deckChange_smul_self_localInverseAt hq x₀ x hz]
  right_inv' := fun ⟨b, e⟩ hp ↦ by
    have hb := hp.1; have hLb := hq.isLocalHomeomorph.apply_localInverseAt_of_mem (x := x₀) hb
    refine Prod.ext hLb ?_
    dsimp only; rw [quotientFiberCoord_mk_of_mem hq x₀ e (hLb.symm ▸ hb), hLb,
      hq.deckChange_localInverseAt hb, inv_one, one_smul]
  open_source :=
    (hq.isLocalHomeomorph.localInverseAt x₀).open_source.preimage (quotientProj E hq).continuous
  open_target := (hq.isLocalHomeomorph.localInverseAt x₀).open_source.prod isOpen_univ
  continuousOn_toFun :=
    (quotientProj E hq).continuous.continuousOn.prodMk (continuousOn_quotientFiberCoord hq x₀)
  continuousOn_invFun := continuous_quotient_mk'.comp_continuousOn <|
    continuous_snd.continuousOn.prodMk
      ((hq.isLocalHomeomorph.localInverseAt x₀).continuousOn.comp continuous_fst.continuousOn
        fun _ hp ↦ hp.1)
  baseSet := (hq.isLocalHomeomorph.localInverseAt x₀).source
  open_baseSet := (hq.isLocalHomeomorph.localInverseAt x₀).open_source
  source_eq := rfl; target_eq := rfl; proj_toFun _ _ := rfl

/-- Base open set of `quotientTrivialization E hq x₀`. -/
@[simp, grind =] theorem quotientTrivialization_baseSet (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    (quotientTrivialization E hq x₀).baseSet = (hq.isLocalHomeomorph.localInverseAt x₀).source := by
  delta quotientTrivialization; rfl

/-- Every point $q(x_0) \in B$ belongs to the open base set of `quotientTrivialization E hq x₀`. -/
theorem mem_quotientTrivialization_baseSet_self (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    q x₀ ∈ (quotientTrivialization E hq x₀).baseSet := by
  rw [quotientTrivialization_baseSet]
  exact hq.isLocalHomeomorph.apply_self_mem_localInverseAt_source

/-- Inverse evaluation of `quotientTrivialization E hq x₀` on $(b, e)$. -/
@[simp, grind =] theorem quotientTrivialization_symm_apply (hq : IsQuotientCoveringMap q G)
    (x₀ : X) (b : B) (e : E) :
    (quotientTrivialization E hq x₀).toOpenPartialHomeomorph.symm (b, e) =
      mk G e (hq.isLocalHomeomorph.localInverseAt x₀ b) := by
  delta quotientTrivialization; rfl

variable (E) in
/-- Homeomorphism $E \simeq_t p_q^{-1}(\{q(x_0)\})$ sending $e$ to the class of $(e, x_0)$. -/
def quotientFiberHomeomorph (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    E ≃ₜ quotientProj E hq ⁻¹' {q x₀} :=
  ((quotientTrivialization E hq x₀).preimageSingletonHomeomorph
    (mem_quotientTrivialization_baseSet_self hq x₀)).symm

/-- Underlying balanced-product class of `quotientFiberHomeomorph E hq x₀ e`. -/
@[simp, grind =] theorem coe_quotientFiberHomeomorph_apply (hq : IsQuotientCoveringMap q G)
    (x₀ : X) (e : E) : (quotientFiberHomeomorph E hq x₀ e : BalancedProduct G E X) = mk G e x₀ := by
  change (quotientTrivialization E hq x₀).toOpenPartialHomeomorph.symm (q x₀, e) = mk G e x₀
  rw [quotientTrivialization_symm_apply, hq.isLocalHomeomorph.localInverseAt_apply_self]
end ContinuousTranslations
/-- Over any quotient covering $q : X \to B$, $p_q : E \times_G X \to B$ is a Serre fibration. -/
theorem mem_serreFibrations_quotientProj {E' : Type u} [TopologicalSpace E'] [MulAction G E']
    [ContinuousConstSMul G E'] (hq : IsQuotientCoveringMap q G) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (quotientProj E' hq) : TopCat.of (BalancedProduct G E' X) ⟶ TopCat.of B) := by
  refine TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (F := E') fun b ↦ ?_
  obtain ⟨x₀, rfl⟩ := hq.surjective b
  exact ⟨quotientTrivialization E' hq x₀, mem_quotientTrivialization_baseSet_self (E := E') hq x₀⟩
end QuotientCoveringBundle
end TauCeti.BalancedProduct
/-! ### 2. The Borel Homotopy Quotient, Change of Group, and Fixed-Point Sections -/
namespace AlgebraicTopology
open TauCeti
section BorelQuotientCarrier
variable {G X : Type*} [Group G] [MulAction G X]
variable (G X) in
/-- The **Borel construction** $X_G = EG \times_G X$ over Milnor's countable join $EG$. -/
def borelSpace : Type _ := BalancedProduct G (universalGSpace G) X

variable (G) in
/-- Equivalence class $\llbracket e, x \rrbracket \in X_G$ of $(e, x) \in EG \times X$. -/
def borelMk (e : universalGSpace G) (x : X) : borelSpace G X := BalancedProduct.mk G e x

/-- Definitional unfolding of `borelMk G e x` in terms of `BalancedProduct.mk`. -/
lemma borelMk_def (e : universalGSpace G) (x : X) : borelMk G e x = BalancedProduct.mk G e x := rfl

/-- Surjectivity of `(e, x) ↦ borelMk G e x` onto `borelSpace G X`. -/
theorem borelMk_surjective :
    Function.Surjective (fun p : universalGSpace G × X ↦ borelMk G p.1 p.2) :=
  Quotient.mk''_surjective

/-- Shifting a left $G$-action from the $EG$-factor to the $X$-factor in `borelMk`. -/
@[simp, grind =] theorem borelMk_smul_left (g : G) (e : universalGSpace G) (x : X) :
    borelMk G (g • e) x = borelMk G e (g⁻¹ • x) := BalancedProduct.mk_smul_left g e x

/-- Diagonal $G$-invariance of `borelMk`:
$\llbracket g \cdot e, g \cdot x \rrbracket = \llbracket e, x \rrbracket$. -/
@[grind =] theorem borelMk_smul_diag (g : G) (e : universalGSpace G) (x : X) :
    borelMk G (g • e) (g • x) = borelMk G e x := by rw [borelMk_smul_left, inv_smul_smul]

/-- Diagonal $G$-orbit equality characterization in `borelSpace G X`. -/
theorem borelMk_eq_borelMk_iff {e e' : universalGSpace G} {x x' : X} :
    borelMk G e x = borelMk G e' x' ↔ ∃ g : G, g • e' = e ∧ g • x' = x :=
  BalancedProduct.mk_eq_mk_iff
end BorelQuotientCarrier
section BorelSpaces
variable {G H X X' Y Z : Type*} [Group G] [Group H]
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction H X'] [MulAction G Y] [MulAction G Z]
/-- Quotient topology on `borelSpace G X`. -/
instance instTopologicalSpaceBorelSpace : TopologicalSpace (borelSpace G X) :=
  inferInstanceAs (TopologicalSpace (BalancedProduct G (universalGSpace G) X))

variable (G X) in
/-- Continuous **Borel base projection** $\pi_G : X_G \to BG$. -/
def borelBaseProj : C(borelSpace G X, classifyingSpace G) :=
  ⟨BalancedProduct.proj X classifyingSpaceProj_smul,
    BalancedProduct.continuous_proj X _ (continuous_classifyingSpaceProj G)⟩

/-- Definitional unfolding of `borelBaseProj G X` in terms of `BalancedProduct.proj`. -/
lemma borelBaseProj_def : borelBaseProj G X = ⟨BalancedProduct.proj X classifyingSpaceProj_smul,
    BalancedProduct.continuous_proj X _ (continuous_classifyingSpaceProj G)⟩ := rfl

/-- Evaluation of `borelBaseProj G X` on a Borel equivalence class. -/
@[simp, grind =] theorem borelBaseProj_mk (e : universalGSpace G) (x : X) :
    borelBaseProj G X (borelMk G e x) = classifyingSpaceProj G e :=
  BalancedProduct.proj_mk X (classifyingSpaceProj_smul (G := G)) e x

variable (G X) in
/-- Basepoint fiber inclusion $\iota_X : X \to X_G$ ($x \mapsto \llbracket e_0, x \rrbracket$). -/
def borelFiberIncl : C(X, borelSpace G X) :=
  ⟨fun x ↦ borelMk G (universalGSpaceBasepoint G) x,
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩

/-- Definitional unfolding of `borelFiberIncl G X` as a continuous map. -/
lemma borelFiberIncl_def : borelFiberIncl G X = ⟨fun x ↦ borelMk G (universalGSpaceBasepoint G) x,
      continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩ := rfl

/-- Evaluation of `borelFiberIncl G X` at a point $x \in X$. -/
@[simp, grind =] theorem borelFiberIncl_apply (x : X) :
    borelFiberIncl G X x = borelMk G (universalGSpaceBasepoint G) x := rfl

/-- The Borel fiber inclusion $\iota_X : X \to X_G$ lands over the basepoint of $BG$. -/
@[grind =] theorem borelBaseProj_borelFiberIncl (x : X) :
    borelBaseProj G X (borelFiberIncl G X x) = classifyingSpaceBasepoint G := by
  rw [borelFiberIncl_apply, borelBaseProj_mk, classifyingSpaceProj_universalGSpaceBasepoint]

/-- Continuous **induced Borel map** $f_G : X_G \to Y_G$ of a $G$-equivariant continuous map. -/
def borelMap (f : EquivariantMap G X Y) : C(borelSpace G X, borelSpace G Y) :=
  BalancedProduct.mapEquivariant (universalGSpace G) f

/-- Definitional unfolding of `borelMap f` in terms of `BalancedProduct.mapEquivariant`. -/
lemma borelMap_def (f : EquivariantMap G X Y) :
    borelMap f = BalancedProduct.mapEquivariant (universalGSpace G) f := rfl

/-- Evaluation of `borelMap f` on a Borel equivalence class. -/
@[simp, grind =] theorem borelMap_mk (f : EquivariantMap G X Y) (e : universalGSpace G) (x : X) :
    borelMap f (borelMk G e x) = borelMk G e (f x) := BalancedProduct.mapEquivariant_mk f e x

/-- Every induced Borel map $f_G$ commutes with the Borel base projection $\pi_G$. -/
@[simp, grind =] theorem borelBaseProj_comp_borelMap (f : EquivariantMap G X Y) :
    (borelBaseProj G Y).comp (borelMap f) = borelBaseProj G X := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z; simp

/-- Pointwise compatibility of `borelBaseProj` with `borelMap f`. -/
@[simp, grind =] theorem borelBaseProj_borelMap (f : EquivariantMap G X Y) (z : borelSpace G X) :
    borelBaseProj G Y (borelMap f z) = borelBaseProj G X z :=
  DFunLike.congr_fun (borelBaseProj_comp_borelMap f) z

/-- Every induced Borel map $f_G$ intertwines basepoint fiber inclusions $\iota_X$ and $\iota_Y$. -/
@[simp, grind =] theorem borelMap_comp_borelFiberIncl (f : EquivariantMap G X Y) :
    (borelMap f).comp (borelFiberIncl G X) = (borelFiberIncl G Y).comp f.toContinuousMap := by
  ext x; simp

/-- `borelMap` sends the identity equivariant map to the identity continuous map on $X_G$. -/
@[simp, grind =] theorem borelMap_id :
    borelMap (EquivariantMap.id G X) = ContinuousMap.id (borelSpace G X) :=
  BalancedProduct.mapEquivariant_id

/-- `borelMap` preserves composition of $G$-equivariant continuous maps. -/
@[simp, grind =] theorem borelMap_comp (k : EquivariantMap G Y Z) (f : EquivariantMap G X Y) :
    borelMap (k.comp f) = (borelMap k).comp (borelMap f) := BalancedProduct.mapEquivariant_comp k f

/-- Homeomorphism $X_G \simeq_t Y_G$ induced by $h : \mathrm{EquivariantHomeomorph}\ G\ X\ Y$. -/
def borelHomeomorph (h : EquivariantHomeomorph G X Y) : borelSpace G X ≃ₜ borelSpace G Y :=
  BalancedProduct.homeomorphOfEquivariantHomeomorph (universalGSpace G) h

/-- Definitional unfolding of `borelHomeomorph h` via `BalancedProduct`. -/
lemma borelHomeomorph_def (h : EquivariantHomeomorph G X Y) :
    borelHomeomorph h = BalancedProduct.homeomorphOfEquivariantHomeomorph (universalGSpace G) h :=
  rfl

/-- Evaluation of `borelHomeomorph h` on a Borel equivalence class. -/
@[simp, grind =] theorem borelHomeomorph_mk (h : EquivariantHomeomorph G X Y)
    (e : universalGSpace G) (x : X) : borelHomeomorph h (borelMk G e x) = borelMk G e (h x) :=
  BalancedProduct.homeomorphOfEquivariantHomeomorph_mk h e x

/-- Evaluation of `(borelHomeomorph h).symm` on a Borel equivalence class. -/
@[simp, grind =] theorem borelHomeomorph_symm_mk (h : EquivariantHomeomorph G X Y)
    (e : universalGSpace G) (y : Y) :
    (borelHomeomorph h).symm (borelMk G e y) = borelMk G e (h.symm y) :=
  BalancedProduct.homeomorphOfEquivariantHomeomorph_symm_mk h e y

/-- Change-of-group Borel map $(\varphi, f)_* : X'_H \to X_G$ along $\varphi : H \to G$. -/
def borelChangeOfGroup (φ : H →* G) (f : C(X', X))
    (hf : ∀ (h : H) (x' : X'), f (h • x') = φ h • f x') : C(borelSpace H X', borelSpace G X) :=
  ⟨Quotient.lift (fun p : universalGSpace H × X' ↦ borelMk G (φ.universalGSpaceMap p.1) (f p.2))
    fun ⟨e₁, x₁⟩ ⟨e₂, x₂⟩ ⟨h, hh⟩ ↦ by
      have he : h • e₂ = e₁ := congrArg Prod.fst hh; have hx : h • x₂ = x₁ := congrArg Prod.snd hh
      subst he hx; dsimp only; rw [φ.universalGSpaceMap_smul, hf, borelMk_smul_diag],
    (continuous_quotient_mk'.comp ((φ.universalGSpaceMap.continuous.comp continuous_fst).prodMk
      (f.continuous.comp continuous_snd))).quotient_lift _⟩

/-- Evaluation of `borelChangeOfGroup φ f hf` on a Borel equivalence class. -/
@[simp, grind =] theorem borelChangeOfGroup_mk (φ : H →* G) (f : C(X', X))
    (hf : ∀ (h : H) (x' : X'), f (h • x') = φ h • f x') (e : universalGSpace H) (x' : X') :
    borelChangeOfGroup φ f hf (borelMk H e x') = borelMk G (φ.universalGSpaceMap e) (f x') := rfl

/-- $(\varphi, f)_*$ intertwines $\pi_H$ and $\pi_G$ with $B\varphi$. -/
@[simp, grind =] theorem borelBaseProj_comp_borelChangeOfGroup (φ : H →* G) (f : C(X', X))
    (hf : ∀ (h : H) (x' : X'), f (h • x') = φ h • f x') :
    (borelBaseProj G X).comp (borelChangeOfGroup φ f hf) =
      φ.classifyingSpaceMap.comp (borelBaseProj H X') := by
  ext z; obtain ⟨⟨e, x'⟩, rfl⟩ := borelMk_surjective z; simp

/-- $(\varphi, f)_*$ intertwines $\iota_{X'}$ and $\iota_X$ with $f$. -/
@[simp, grind =] theorem borelChangeOfGroup_comp_borelFiberIncl (φ : H →* G) (f : C(X', X))
    (hf : ∀ (h : H) (x' : X'), f (h • x') = φ h • f x') :
    (borelChangeOfGroup φ f hf).comp (borelFiberIncl H X') = (borelFiberIncl G X).comp f := by
  ext x'; simp

/-- Continuous **fixed-point Borel section** $\sigma_{x_0} : BG \to X_G$ for $x_0 \in X^G$. -/
def borelFixedSection {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    C(classifyingSpace G, borelSpace G X) :=
  classifyingSpaceLift
    ⟨fun e ↦ borelMk G e x₀, continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩
    fun g e ↦ by change borelMk G (g • e) x₀ = borelMk G e x₀; rw [borelMk_smul_left, hx₀ g⁻¹]

/-- Evaluation of `borelFixedSection hx₀` on a classifying-space projection image. -/
@[simp, grind =] theorem borelFixedSection_proj {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (e : universalGSpace G) : borelFixedSection hx₀ (classifyingSpaceProj G e) = borelMk G e x₀ :=
  classifyingSpaceLift_apply _ _ e

/-- `borelFixedSection hx₀` maps the classifying-space basepoint to `borelFiberIncl G X x₀`. -/
@[simp, grind =] theorem borelFixedSection_basepoint
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    borelFixedSection hx₀ (classifyingSpaceBasepoint G) = borelFiberIncl G X x₀ := by
  rw [← classifyingSpaceProj_universalGSpaceBasepoint, borelFixedSection_proj, borelFiberIncl_apply]

/-- Every fixed-point Borel section $\sigma_{x_0}$ satisfies $\pi_G \circ \sigma_{x_0} = 1$. -/
@[simp, grind =] theorem borelBaseProj_comp_borelFixedSection
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) :
    (borelBaseProj G X).comp (borelFixedSection hx₀) = ContinuousMap.id (classifyingSpace G) :=
  classifyingSpace_continuousMap_ext fun e ↦ by simp

/-- Pointwise section identity $\pi_G(\sigma_{x_0}(b)) = b$ for every $b \in BG$. -/
@[simp, grind =] theorem borelBaseProj_borelFixedSection
    {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X) (b : classifyingSpace G) :
    borelBaseProj G X (borelFixedSection hx₀ b) = b :=
  DFunLike.congr_fun (borelBaseProj_comp_borelFixedSection hx₀) b

variable (G X) in
/-- Continuous **fixed-locus comparison map** $\eta_X : BG \times X^G \to X_G$. -/
def borelFixedLocusMap : C(classifyingSpace G × MulAction.fixedPoints G X, borelSpace G X) :=
  ⟨fun p ↦ borelFixedSection p.2.property p.1, by
    have hq : IsQuotientMap (Prod.map (classifyingSpaceProj G)
        (id : MulAction.fixedPoints G X → MulAction.fixedPoints G X)) :=
      ((isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.prodMap
        IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    exact (continuous_quotient_mk'.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).congr
      fun p ↦ (borelFixedSection_proj p.2.property p.1).symm⟩

/-- Evaluation of `borelFixedLocusMap G X` on `(classifyingSpaceProj G e, x)`. -/
@[simp, grind =] theorem borelFixedLocusMap_proj (e : universalGSpace G)
    (x : MulAction.fixedPoints G X) :
    borelFixedLocusMap G X (classifyingSpaceProj G e, x) = borelMk G e x.val :=
  borelFixedSection_proj x.property e

/-- Projecting $\eta_X : BG \times X^G \to X_G$ to $BG$ recovers first-coordinate projection. -/
@[simp, grind =] theorem borelBaseProj_borelFixedLocusMap
    (p : classifyingSpace G × MulAction.fixedPoints G X) :
    borelBaseProj G X (borelFixedLocusMap G X p) = p.1 :=
        borelBaseProj_borelFixedSection p.2.property p.1

/-- The fixed-locus comparison map $\eta_X : BG \times X^G \to X_G$ is injective. -/
theorem borelFixedLocusMap_injective : Function.Injective (borelFixedLocusMap G X) := by
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ h
  obtain ⟨e₁, rfl⟩ := classifyingSpaceProj_surjective G b₁
  obtain ⟨e₂, rfl⟩ := classifyingSpaceProj_surjective G b₂
  rw [borelFixedLocusMap_proj, borelFixedLocusMap_proj] at h
  obtain ⟨g, rfl, hgx⟩ := borelMk_eq_borelMk_iff.mp h; rw [x₂.property g] at hgx
  exact Prod.ext (classifyingSpaceProj_smul g e₂) (Subtype.ext hgx.symm)

/-- Continuous homotopy between `borelMap f₀` and `borelMap f₁` descended from $F$. -/
def borelHomotopy {f₀ f₁ : EquivariantMap G X Y} (F : EquivariantHomotopy f₀ f₁) :
    (borelMap f₀).Homotopy (borelMap f₁) :=
  BalancedProduct.homotopyOfEquivariantHomotopy (universalGSpace G) F

/-- Evaluation of `borelHomotopy F` on $(t, \llbracket e, x \rrbracket)$. -/
@[simp, grind =] theorem borelHomotopy_apply_mk {f₀ f₁ : EquivariantMap G X Y}
    (F : EquivariantHomotopy f₀ f₁) (t : I) (e : universalGSpace G) (x : X) :
    borelHomotopy F (t, borelMk G e x) = borelMk G e (F (t, x)) :=
  BalancedProduct.homotopyOfEquivariantHomotopy_apply_mk F t e x

/-- Homotopy equivalence $X_G \simeq_h Y_G$ induced by $h : X \simeq_{h, G} Y$. -/
def borelHomotopyEquiv (h : EquivariantHomotopyEquiv G X Y) : borelSpace G X ≃ₕ borelSpace G Y :=
  BalancedProduct.homotopyEquivOfEquivariantHomotopyEquiv (universalGSpace G) h

/-- Forward continuous map of `borelHomotopyEquiv h`. -/
@[simp, grind =] theorem borelHomotopyEquiv_toFun (h : EquivariantHomotopyEquiv G X Y) :
    (borelHomotopyEquiv h).toFun = borelMap h.toFun := rfl

/-- Inverse continuous map of `borelHomotopyEquiv h`. -/
@[simp, grind =] theorem borelHomotopyEquiv_invFun (h : EquivariantHomotopyEquiv G X Y) :
    (borelHomotopyEquiv h).invFun = borelMap h.invFun := rfl

/-- Trivial-action product homeomorphism $X_G \simeq_t BG \times X$ for trivial $G$-action. -/
def borelTrivialHomeomorph (hX : ∀ (g : G) (x : X), g • x = x) :
    borelSpace G X ≃ₜ classifyingSpace G × X :=
  ⟨⟨Quotient.lift (fun p : universalGSpace G × X ↦ (classifyingSpaceProj G p.1, p.2))
      fun _ _ ⟨g, hg⟩ ↦ by rw [← hg]; exact Prod.ext (classifyingSpaceProj_smul g _) (hX g _),
    fun p ↦ borelFixedSection (MulAction.mem_fixedPoints.mpr fun g ↦ hX g p.2) p.1,
    fun z ↦ by
      obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
      exact borelFixedSection_proj (MulAction.mem_fixedPoints.mpr fun g ↦ hX g x) e,
    fun ⟨b, x⟩ ↦ by
      obtain ⟨e, rfl⟩ := classifyingSpaceProj_surjective G b
      have hx : x ∈ MulAction.fixedPoints G X := MulAction.mem_fixedPoints.mpr fun g ↦ hX g x
      change Quotient.lift _ _ (borelFixedSection hx (classifyingSpaceProj G e)) = _
      rw [borelFixedSection_proj]; rfl⟩,
    (((continuous_classifyingSpaceProj G).comp continuous_fst).prodMk
      continuous_snd).quotient_lift _,
    ((isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.prodMap
      (IsOpenQuotientMap.id (X := X))).isQuotientMap.continuous_iff.mpr
      (continuous_quotient_mk'.congr fun p ↦
        (borelFixedSection_proj (MulAction.mem_fixedPoints.mpr fun g ↦ hX g p.2) p.1).symm)⟩

/-- Evaluation of `borelTrivialHomeomorph hX` on a Borel equivalence class. -/
@[simp, grind =] theorem borelTrivialHomeomorph_mk (hX : ∀ (g : G) (x : X), g • x = x)
    (e : universalGSpace G) (x : X) :
    borelTrivialHomeomorph hX (borelMk G e x) = (classifyingSpaceProj G e, x) := rfl

/-- Evaluation of `(borelTrivialHomeomorph hX).symm` on `(classifyingSpaceProj G e, x)`. -/
@[simp, grind =] theorem borelTrivialHomeomorph_symm_apply (hX : ∀ (g : G) (x : X), g • x = x)
    (e : universalGSpace G) (x : X) :
    (borelTrivialHomeomorph hX).symm (classifyingSpaceProj G e, x) = borelMk G e x :=
  borelFixedSection_proj (MulAction.mem_fixedPoints.mpr fun g ↦ hX g x) e

variable (G X) in
/-- Point collapse homeomorphism $X_G \simeq_t BG$ when $X$ has a unique element. -/
def borelUniqueHomeomorph [Unique X] : borelSpace G X ≃ₜ classifyingSpace G :=
  (borelTrivialHomeomorph fun _ _ ↦ Subsingleton.elim _ _).trans (Homeomorph.prodUnique _ X)

/-- Evaluation of `borelUniqueHomeomorph G X` on a Borel equivalence class. -/
@[simp, grind =] theorem borelUniqueHomeomorph_mk [Unique X] (e : universalGSpace G) (x : X) :
    borelUniqueHomeomorph G X (borelMk G e x) = classifyingSpaceProj G e := rfl

/-- As a continuous map, `borelUniqueHomeomorph G X` coincides with `borelBaseProj G X`. -/
@[simp, grind =] theorem borelUniqueHomeomorph_toContinuousMap [Unique X] :
    (borelUniqueHomeomorph G X).toContinuousMap = borelBaseProj G X := by
  ext z; obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z; simp

/-- Evaluation of `(borelUniqueHomeomorph G X).symm` on a classifying-space projection image. -/
@[simp, grind =] theorem borelUniqueHomeomorph_symm_proj [Unique X] (e : universalGSpace G) :
    (borelUniqueHomeomorph G X).symm (classifyingSpaceProj G e) = borelMk G e default :=
  borelTrivialHomeomorph_symm_apply (fun _ _ ↦ Subsingleton.elim _ _) e default
end BorelSpaces
/-! ### 3. Borel Equivariant Homology, Cohomology, Cup Action, and Fixed-Point Splitting -/
section BorelHomologyAndCohomology
universe w v u
section Homology
variable {G : Type w} [Group G] {X Y Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] [CategoryWithHomology C]
variable (G X) in
/-- **Borel equivariant singular homology** $H_n^G(X; M) = H_n(X_G; M)$ in degree $n$. -/
def borelHomology (M : C) (n : ℕ) : C :=
  ((singularHomologyFunctor C n).obj M).obj (TopCat.of (borelSpace G X))

/-- Definitional unfolding of `borelHomology G X M n` as singular homology of `borelSpace G X`. -/
lemma borelHomology_def (M : C) (n : ℕ) : borelHomology G X M n =
      ((singularHomologyFunctor C n).obj M).obj (TopCat.of (borelSpace G X)) := rfl

/-- Covariant pushforward $f_{G, *} : H_n^G(X; M) \to H_n^G(Y; M)$ on Borel homology. -/
def borelHomologyMap (f : EquivariantMap G X Y) (M : C) (n : ℕ) :
    borelHomology G X M n ⟶ borelHomology G Y M n :=
  ((singularHomologyFunctor C n).obj M).map (TopCat.ofHom (borelMap f))

/-- Definitional unfolding of `borelHomologyMap f M n` via `singularHomologyFunctor`. -/
lemma borelHomologyMap_def (f : EquivariantMap G X Y) (M : C) (n : ℕ) : borelHomologyMap f M n =
      ((singularHomologyFunctor C n).obj M).map (TopCat.ofHom (borelMap f)) := rfl

/-- `borelHomologyMap` sends the identity equivariant map to the identity morphism. -/
@[simp, grind =] theorem borelHomologyMap_id (M : C) (n : ℕ) :
    borelHomologyMap (EquivariantMap.id G X) M n = 𝟙 (borelHomology G X M n) := by
  rw [borelHomologyMap_def, borelMap_id]
  exact ((singularHomologyFunctor C n).obj M).map_id (TopCat.of (borelSpace G X))

/-- Covariant functoriality of `borelHomologyMap` on compositions of equivariant maps. -/
@[simp, reassoc, grind =] theorem borelHomologyMap_comp (k : EquivariantMap G Y Z)
    (f : EquivariantMap G X Y) (M : C) (n : ℕ) :
    borelHomologyMap (k.comp f) M n = borelHomologyMap f M n ≫ borelHomologyMap k M n := by
  rw [borelHomologyMap_def, borelHomologyMap_def, borelHomologyMap_def, borelMap_comp,
    TopCat.ofHom_comp]
  exact ((singularHomologyFunctor C n).obj M).map_comp
    (TopCat.ofHom (borelMap f)) (TopCat.ofHom (borelMap k))

/-- $G$-equivariantly homotopic maps induce equal morphisms on Borel homology. -/
theorem EquivariantHomotopic.borelHomologyMap_eq {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) (M : C) (n : ℕ) :
    borelHomologyMap f₀ M n = borelHomologyMap f₁ M n :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (borelHomotopy h.some) M n

/-- Isomorphism $H_n^G(X; M) \cong H_n^G(Y; M)$ induced by $h : X \simeq_{h, G} Y$. -/
def borelHomologyIsoOfEquivariantHomotopyEquiv (h : EquivariantHomotopyEquiv G X Y)
    (M : C) (n : ℕ) : borelHomology G X M n ≅ borelHomology G Y M n :=
  (borelHomotopyEquiv h).singularHomologyIso M n

/-- Forward morphism of `borelHomologyIsoOfEquivariantHomotopyEquiv h M n`. -/
@[simp, grind =] theorem borelHomologyIsoOfEquivariantHomotopyEquiv_hom
    (h : EquivariantHomotopyEquiv G X Y) (M : C) (n : ℕ) :
    (borelHomologyIsoOfEquivariantHomotopyEquiv h M n).hom = borelHomologyMap h.toFun M n :=
  ContinuousMap.HomotopyEquiv.singularHomologyIso_hom (borelHomotopyEquiv h) M n

/-- Inverse morphism of `borelHomologyIsoOfEquivariantHomotopyEquiv h M n`. -/
@[simp, grind =] theorem borelHomologyIsoOfEquivariantHomotopyEquiv_inv
    (h : EquivariantHomotopyEquiv G X Y) (M : C) (n : ℕ) :
    (borelHomologyIsoOfEquivariantHomotopyEquiv h M n).inv = borelHomologyMap h.invFun M n :=
  ContinuousMap.HomotopyEquiv.singularHomologyIso_inv (borelHomotopyEquiv h) M n

/-- Fixed-point homology splitting: $(\sigma_{x_0})_*$ is a split monomorphism for $x_0 \in X^G$. -/
def borelFixedSectionHomologySplitMono {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (M : C) (n : ℕ) :
    SplitMono (((singularHomologyFunctor C n).obj M).map (TopCat.ofHom (borelFixedSection hx₀))) :=
  ⟨((singularHomologyFunctor C n).obj M).map (TopCat.ofHom (borelBaseProj G X)), by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, borelBaseProj_comp_borelFixedSection]
    exact ((singularHomologyFunctor C n).obj M).map_id (TopCat.of (classifyingSpace G))⟩
end Homology
section Cohomology
variable {G : Type w} [Group G] {X Y Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction G X] [MulAction G Y] [MulAction G Z]
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
variable (G X) in
/-- **Borel equivariant singular cohomology** $H^n_G(X; R, M) = H^n(X_G; R, M)$ in degree $n$. -/
def borelCohomology (n : ℕ) : ModuleCat.{v} k :=
  (TopCat.of (borelSpace G X)).singularCohomology R k M n

/-- Definitional unfolding of `borelCohomology G X R k M n` as singular cohomology of $X_G$. -/
lemma borelCohomology_def (n : ℕ) :
    borelCohomology G X R k M n = (TopCat.of (borelSpace G X)).singularCohomology R k M n := rfl

variable (G X) in
/-- Base-projection pullback $\pi_G^* : H^n(BG; R, M) \to H^n_G(X; R, M)$. -/
def borelBaseCohomologyPullback (n : ℕ) :
    (TopCat.of (classifyingSpace G)).singularCohomology R k M n ⟶ borelCohomology G X R k M n :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n

/-- Definitional unfolding of `borelBaseCohomologyPullback G X R k M n`. -/
lemma borelBaseCohomologyPullback_def (n : ℕ) : borelBaseCohomologyPullback G X R k M n =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n := rfl
variable {R k M}
/-- Contravariant pullback $f_G^* : H^n_G(Y; R, M) \to H^n_G(X; R, M)$ on Borel cohomology. -/
def borelCohomologyMap (f : EquivariantMap G X Y) (n : ℕ) :
    borelCohomology G Y R k M n ⟶ borelCohomology G X R k M n :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) n

/-- Definitional unfolding of `borelCohomologyMap f n` via `TopCat.singularCohomologyMap`. -/
lemma borelCohomologyMap_def (f : EquivariantMap G X Y) (n : ℕ) :
    borelCohomologyMap (R := R) (k := k) (M := M) f n =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) n := rfl

/-- `borelCohomologyMap` sends the identity equivariant map to the identity morphism. -/
@[simp, grind =] theorem borelCohomologyMap_id (n : ℕ) :
    borelCohomologyMap (R := R) (k := k) (M := M) (EquivariantMap.id G X) n =
      𝟙 (borelCohomology G X R k M n) := by
  rw [borelCohomologyMap_def, borelMap_id]
  exact TopCat.singularCohomologyMap_id (TopCat.of (borelSpace G X)) n

/-- Contravariant functoriality of `borelCohomologyMap` on compositions of equivariant maps. -/
@[simp, reassoc, grind =] theorem borelCohomologyMap_comp (g : EquivariantMap G Y Z)
    (f : EquivariantMap G X Y) (n : ℕ) :
    borelCohomologyMap (R := R) (k := k) (M := M) (g.comp f) n =
      borelCohomologyMap g n ≫ borelCohomologyMap f n := by
  rw [borelCohomologyMap_def, borelCohomologyMap_def, borelCohomologyMap_def, borelMap_comp,
    TopCat.ofHom_comp]
  exact TopCat.singularCohomologyMap_comp (TopCat.ofHom (borelMap f)) (TopCat.ofHom (borelMap g)) n

/-- Naturality of $\pi_G^*$ along $G$-equivariant maps: $f_G^* \circ \pi_G^* = \pi_G^*$. -/
@[reassoc (attr := simp), grind =] theorem borelBaseCohomologyPullback_comp_borelCohomologyMap
    (f : EquivariantMap G X Y) (n : ℕ) :
    borelBaseCohomologyPullback G Y R k M n ≫ borelCohomologyMap f n =
      borelBaseCohomologyPullback G X R k M n := by
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G Y)) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) n =
    TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp, borelBaseProj_comp_borelMap]

/-- $G$-equivariantly homotopic maps induce equal morphisms on Borel cohomology. -/
theorem EquivariantHomotopic.borelCohomologyMap_eq {f₀ f₁ : EquivariantMap G X Y}
    (h : EquivariantHomotopic f₀ f₁) (n : ℕ) :
    borelCohomologyMap (R := R) (k := k) (M := M) f₀ n = borelCohomologyMap f₁ n :=
  TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom (borelMap f₀))
    (g := TopCat.ofHom (borelMap f₁)) (borelHomotopy h.some) R k M n

/-- Isomorphism $H^n_G(Y; R, M) \cong H^n_G(X; R, M)$ induced by $h : X \simeq_{h, G} Y$. -/
def borelCohomologyIsoOfEquivariantHomotopyEquiv (h : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    borelCohomology G Y R k M n ≅ borelCohomology G X R k M n :=
  ⟨borelCohomologyMap h.toFun n, borelCohomologyMap h.invFun n, by
    rw [← borelCohomologyMap_comp, EquivariantHomotopic.borelCohomologyMap_eq h.right_inv,
      borelCohomologyMap_id], by
    rw [← borelCohomologyMap_comp, EquivariantHomotopic.borelCohomologyMap_eq h.left_inv,
      borelCohomologyMap_id]⟩

/-- Forward morphism of `borelCohomologyIsoOfEquivariantHomotopyEquiv h n`. -/
@[simp, grind =] theorem borelCohomologyIsoOfEquivariantHomotopyEquiv_hom
    (h : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    (borelCohomologyIsoOfEquivariantHomotopyEquiv (R := R) (k := k) (M := M) h n).hom =
      borelCohomologyMap h.toFun n := rfl

/-- Inverse morphism of `borelCohomologyIsoOfEquivariantHomotopyEquiv h n`. -/
@[simp, grind =] theorem borelCohomologyIsoOfEquivariantHomotopyEquiv_inv
    (h : EquivariantHomotopyEquiv G X Y) (n : ℕ) :
    (borelCohomologyIsoOfEquivariantHomotopyEquiv (R := R) (k := k) (M := M) h n).inv =
      borelCohomologyMap h.invFun n := rfl

/-- Fixed-point cohomology splitting: $\sigma_{x_0}^*$ is a split epimorphism for $x_0 \in X^G$. -/
def borelFixedSectionCohomologySplitEpi {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (n : ℕ) : SplitEpi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (borelFixedSection hx₀)) n) :=
  ⟨borelBaseCohomologyPullback G X R k M n, by
    change TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G X)) n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (borelFixedSection hx₀)) n = 𝟙 _
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      borelBaseProj_comp_borelFixedSection, TopCat.ofHom_id, TopCat.singularCohomologyMap_id]⟩

/-- Whenever $x_0 \in X^G$, $\pi_G^* : H^n(BG; R, M) \to H^n_G(X; R, M)$ is a split monomorphism. -/
def borelBaseCohomologyPullbackSplitMono {x₀ : X} (hx₀ : x₀ ∈ MulAction.fixedPoints G X)
    (n : ℕ) : SplitMono (borelBaseCohomologyPullback G X R k M n) :=
  ⟨TopCat.singularCohomologyMap (TopCat.ofHom (borelFixedSection hx₀)) n,
    (borelFixedSectionCohomologySplitEpi hx₀ n).id⟩

/-- Whenever $X^G$ is nonempty, $\pi_G^*$ is injective on underlying $k$-modules in every degree. -/
theorem borelBaseCohomologyPullback_injective (hX : (MulAction.fixedPoints G X).Nonempty)
    (n : ℕ) : Function.Injective (borelBaseCohomologyPullback G X R k M n) := by
  obtain ⟨x₀, hx₀⟩ := hX
  have : Mono (borelBaseCohomologyPullback G X R k M n) :=
    (borelBaseCohomologyPullbackSplitMono hx₀ n).mono
  exact (ModuleCat.mono_iff_injective _).mp inferInstance
end Cohomology
section CupAndPointCollapse
variable {G : Type w} [Group G] {X Y : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
  (k : Type w) [CommRing k]
/-- Classifying-space cup action $H^p(BG; k) \times H^q_G(X; M) \to H^n_G(X; M)$ ($p + q = n$). -/
def borelCupAction (M : ModuleCat.{w} k) (p q n : ℕ) (h : p + q = n) :
    (TopCat.of (classifyingSpace G)).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) p →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k M q →ₗ[k]
        borelCohomology G X (ModuleCat.of k k) k M n :=
  ((TopCat.of (borelSpace G X)).singularCup k
    (R := ModuleCat.of k k) (S := ModuleCat.of k k) (T := ModuleCat.of k k)
    (M := ModuleCat.of k k) (N := M) (P := M) (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h).comp
    (borelBaseCohomologyPullback G X (ModuleCat.of k k) k (ModuleCat.of k k) p).hom

/-- Evaluation of `borelCupAction` as the singular cup product with $\pi_G^*(c)$. -/
@[simp, grind =] theorem borelCupAction_apply (M : ModuleCat.{w} k) (p q n : ℕ) (h : p + q = n)
    (c : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (α : borelCohomology G X (ModuleCat.of k k) k M q) :
    borelCupAction k M p q n h c α = (TopCat.of (borelSpace G X)).singularCup k
      (R := ModuleCat.of k k) (S := ModuleCat.of k k) (T := ModuleCat.of k k)
      (M := ModuleCat.of k k) (N := M) (P := M) (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h
      (borelBaseCohomologyPullback G X (ModuleCat.of k k) k (ModuleCat.of k k) p c) α := rfl

/-- Naturality of `borelCupAction` with respect to $G$-equivariant continuous maps $f : X \to Y$. -/
theorem borelCupAction_borelCohomologyMap (M : ModuleCat.{w} k) (f : EquivariantMap G X Y)
    (p q n : ℕ) (h : p + q = n) (c : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (α : borelCohomology G Y (ModuleCat.of k k) k M q) :
    borelCupAction k M p q n h c (borelCohomologyMap f q α) =
      borelCohomologyMap f n (borelCupAction k M p q n h c α) := by
  have hc := (ConcreteCategory.congr_hom (borelBaseCohomologyPullback_comp_borelCohomologyMap
    (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f p) c).symm
  rw [borelCupAction_apply, borelCupAction_apply, hc]
  exact TopCat.singularCup_naturality (TopCat.ofHom (borelMap f)) k
    (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h
    (borelBaseCohomologyPullback G Y (ModuleCat.of k k) k (ModuleCat.of k k) p c) α

variable (G X) in
/-- Canonical isomorphism $H^n_G(X; M) \cong H^n(G, M)$ for a one-point space $X$. -/
def borelCohomologyUniqueIsoGroupCohomology [Unique X] (M : Type w) [AddCommGroup M] [Module k M]
    (n : ℕ) : borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k M) n ≅
      groupCohomology (Rep.trivial k G M) n :=
  (@asIso _ _ _ _ (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k M) (TopCat.ofHom (borelUniqueHomeomorph G X).toHomotopyEquiv.toFun) n)
    ((borelUniqueHomeomorph G X).toHomotopyEquiv.isIso_singularCohomologyMap
      (ModuleCat.of k k) k (ModuleCat.of k M) n)).symm ≪≫
    classifyingSpaceSingularCohomologyIsoGroupCohomology k G M n

private lemma associatedLocalSystemFiberIso_trivial_indep {E B : TopCat.{w}} {p : E ⟶ B}
    [MulAction G E] (hG : IsQuotientCoveringMap p G) (M : Type w) [AddCommGroup M] [Module k M]
    {x : FundamentalGroupoid B} (e e' : p ⁻¹' {x.as}) :
    hG.associatedLocalSystemFiberIso k (Rep.trivial k G M) e =
      hG.associatedLocalSystemFiberIso k (Rep.trivial k G M) e' := by
  ext : 1; apply (cancel_epi (hG.associatedLocalSystemFiberIso k (Rep.trivial k G M) e').inv).1
  rw [hG.associatedLocalSystemFiberIso_inv_comp_hom k (Rep.trivial k G M) e e', Iso.inv_hom_id]
  ext m; simp

private def associatedLocalSystemTrivialIso {E B : TopCat.{w}} {p : E ⟶ B} [MulAction G E]
    (hG : IsQuotientCoveringMap p G) (M : Type w) [AddCommGroup M] [Module k M] :
    hG.associatedLocalSystem k (Rep.trivial k G M) ≅
      (LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of k M) :=
  NatIso.ofComponents
    (fun x ↦ hG.associatedLocalSystemFiberIso k (Rep.trivial k G M)
      ⟨(hG.surjective x.as).choose, (hG.surjective x.as).choose_spec⟩)
    fun {x y} γ ↦ by
      simp only [LocalCoefficientSystem.constantFunctor_obj_map]
      let e : p ⁻¹' {x.as} := ⟨(hG.surjective x.as).choose, (hG.surjective x.as).choose_spec⟩
      let ey : p ⁻¹' {y.as} := ⟨(hG.surjective y.as).choose, (hG.surjective y.as).choose_spec⟩
      have h1 := hG.associatedLocalSystemFiberIso_map_hom k (Rep.trivial k G M) γ e
      have h2 := congrArg Iso.hom (associatedLocalSystemFiberIso_trivial_indep k hG M
        (hG.isCoveringMap.monodromy γ e) ey)
      exact ((congrArg ((hG.associatedLocalSystem k (Rep.trivial k G M)).map γ ≫ ·)
        h2.symm).trans h1).trans (Category.comp_id _).symm

variable (G X) in
/-- Canonical isomorphism $H_n^G(X; M) \cong H_n(G, M)$ for a one-point space $X$. -/
@[no_expose] def borelHomologyUniqueIsoGroupHomology [Unique X] (M : Type w) [AddCommGroup M]
    [Module k M] (n : ℕ) :
    borelHomology G X (ModuleCat.of k M) n ≅ groupHomology (Rep.trivial k G M) n :=
  (borelUniqueHomeomorph G X).toHomotopyEquiv.singularHomologyIso (ModuleCat.of k M) n ≪≫
    (LocalCoefficientSystem.twistedHomologyConstantIso
      (TopCat.of (classifyingSpace G)) (ModuleCat.of k M) n).symm ≪≫
    ((LocalCoefficientSystem.twistedChainComplexFunctor k (TopCat.of (classifyingSpace G)) ⋙
      HomologicalComplex.homologyFunctor _ _ n).mapIso
      (associatedLocalSystemTrivialIso k (E := TopCat.of (universalGSpace G))
        (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
        (isQuotientCoveringMap_classifyingSpaceProj G) M)).symm ≪≫
    classifyingSpaceTwistedHomologyIsoGroupHomology k (Rep.trivial k G M) n
end CupAndPointCollapse
end BorelHomologyAndCohomology
/-! ### 4. Discrete Regular Collapse and the Cartan--Borel Quotient-Covering Theorem -/
section CartanBorel
universe w v u
section DiscreteRegularCollapse
variable (G : Type w) [Group G] [TopologicalSpace G] [DiscreteTopology G]
/-- Discrete left-regular collapse $G_G = EG \times_G G \simeq_t EG$. -/
def borelSelfHomeomorph : borelSpace G G ≃ₜ universalGSpace G :=
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (universalGSpace G) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  BalancedProduct.homeomorphSelf

/-- Evaluation of `borelSelfHomeomorph G` on a Borel equivalence class. -/
@[simp, grind =] theorem borelSelfHomeomorph_mk (e : universalGSpace G) (g : G) :
    borelSelfHomeomorph G (borelMk G e g) = g⁻¹ • e :=
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (universalGSpace G) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  BalancedProduct.homeomorphSelf_mk e g

/-- Evaluation of `(borelSelfHomeomorph G).symm` on a point $e \in EG$. -/
@[simp, grind =] theorem borelSelfHomeomorph_symm_apply (e : universalGSpace G) :
    (borelSelfHomeomorph G).symm e = borelMk G e 1 :=
  have : ContinuousInv G := ⟨continuous_of_discreteTopology⟩
  have : ContinuousSMul G (universalGSpace G) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  BalancedProduct.homeomorphSelf_symm_apply e

/-- Contractibility of $G_G$ for a discrete group $G$ acting on itself by left multiplication. -/
instance instContractibleSpaceBorelSelf : ContractibleSpace (borelSpace G G) :=
  (borelSelfHomeomorph G).contractibleSpace

/-- Vanishing of $H_{n+1}^G(G; M) = 0$ in all positive degrees for discrete left-regular $G$. -/
theorem isZero_borelHomology_self_succ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Preadditive C] [CategoryWithHomology C] (M : C) (n : ℕ) :
    IsZero (borelHomology G G M (n + 1)) :=
  isZero_singularHomologyFunctor_of_contractibleSpace M (TopCat.of (borelSpace G G))
    (Nat.succ_ne_zero n)

/-- Vanishing of $H^{n+1}_G(G; R, M) = 0$ in all positive degrees for discrete left-regular $G$. -/
theorem isZero_borelCohomology_self_succ {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (k : Type*) [Ring k] [Linear k C] (M : C) (n : ℕ) :
    IsZero (borelCohomology G G R k M (n + 1)) :=
  isZero_singularCohomology_of_contractibleSpace R k M (TopCat.of (borelSpace G G))
    (Nat.succ_ne_zero n)
end DiscreteRegularCollapse
section QuotientCoveringCollapse
variable {G X B : Type w} [Group G] [TopologicalSpace X] [TopologicalSpace B]
  [MulAction G X] {q : X → B}
/-- Cartan--Borel projection $p_q : X_G \to B$ over a quotient covering map $q : X \to B$. -/
def borelQuotientProj (hq : IsQuotientCoveringMap q G) : C(borelSpace G X, B) :=
  BalancedProduct.quotientProj (universalGSpace G) hq

/-- Definitional unfolding of `borelQuotientProj hq` via `BalancedProduct.quotientProj`. -/
lemma borelQuotientProj_def (hq : IsQuotientCoveringMap q G) :
    borelQuotientProj hq = BalancedProduct.quotientProj (universalGSpace G) hq := rfl

/-- Evaluation of `borelQuotientProj hq` on a Borel equivalence class. -/
@[simp, grind =] theorem borelQuotientProj_mk (hq : IsQuotientCoveringMap q G)
    (e : universalGSpace G) (x : X) : borelQuotientProj hq (borelMk G e x) = q x := rfl

/-- Homeomorphism $EG \simeq_t p_q^{-1}(\{q(x_0)\})$ onto the fiber of $p_q : X_G \to B$. -/
def borelQuotientFiberHomeomorph (hq : IsQuotientCoveringMap q G) (x₀ : X) :
    universalGSpace G ≃ₜ borelQuotientProj hq ⁻¹' {q x₀} :=
  BalancedProduct.quotientFiberHomeomorph (universalGSpace G) hq x₀

/-- Underlying Borel equivalence class of `borelQuotientFiberHomeomorph hq x₀ e`. -/
@[simp, grind =] theorem coe_borelQuotientFiberHomeomorph_apply (hq : IsQuotientCoveringMap q G)
    (x₀ : X) (e : universalGSpace G) :
    (borelQuotientFiberHomeomorph hq x₀ e : borelSpace G X) = borelMk G e x₀ :=
  BalancedProduct.coe_quotientFiberHomeomorph_apply hq x₀ e

/-- The Cartan--Borel projection $p_q : X_G \to B$ over $q : X \to B$ is a Serre fibration. -/
theorem mem_serreFibrations_borelQuotientProj (hq : IsQuotientCoveringMap q G) :
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom (borelQuotientProj hq) : TopCat.of (borelSpace G X) ⟶ TopCat.of B) :=
  BalancedProduct.mem_serreFibrations_quotientProj hq

private lemma contractibleSpace_borelQuotientProj_fiber (hq : IsQuotientCoveringMap q G)
    (b : B) : ContractibleSpace (borelQuotientProj hq ⁻¹' {b}) := by
  obtain ⟨x₀, rfl⟩ := hq.surjective b
  exact (borelQuotientFiberHomeomorph hq x₀).symm.contractibleSpace

/-- **Cartan--Borel theorem**: $p_q : X_G \to B$ is a weak homotopy equivalence over $q$. -/
theorem isWeakHomotopyEquivalence_borelQuotientProj (hq : IsQuotientCoveringMap q G) :
    (borelQuotientProj hq).IsWeakHomotopyEquivalence := by
  set pMor : TopCat.of (borelSpace G X) ⟶ TopCat.of B := TopCat.ofHom (borelQuotientProj hq)
  have sq : CommSq pMor pMor (𝟙 (TopCat.of B)) (𝟙 (TopCat.of B)) := ⟨by simp⟩
  refine TauCeti.TopCat.isWeakHomotopyEquivalence_of_commSq
    (mem_serreFibrations_borelQuotientProj hq)
    (MorphismProperty.id_mem TauCeti.TopCat.serreFibrations (.of B)) sq .id fun b ↦ ?_
  set F := TopCat.Hom.fiber pMor b
  set F' := TopCat.Hom.fiber (𝟙 (.of B)) ((𝟙 (TopCat.of B) : TopCat.of B ⟶ TopCat.of B) b)
  have := contractibleSpace_borelQuotientProj_fiber hq b; obtain ⟨z₀, hz₀⟩ := id_nullhomotopic F
  have : Subsingleton F' := ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ Subtype.ext (hy₁.trans hy₂.symm)⟩
  exact (⟨(sq.fiberMap b).hom, .const F' z₀,
    (ContinuousMap.ext fun _ ↦ rfl : (ContinuousMap.const F' z₀).comp (sq.fiberMap b).hom =
      .const F z₀) ▸ hz₀.symm,
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _ :
      ((sq.fiberMap b).hom).comp (.const F' z₀) = .id F') ▸ .refl _⟩ : F ≃ₕ F')
    |>.isWeakHomotopyEquivalence

/-- **Cartan--Borel homology isomorphism** $(p_q)_* : H_n^G(X; M) \cong H_n(B; M)$. -/
@[no_expose] def borelHomologyIsoOfQuotientCovering (hq : IsQuotientCoveringMap q G)
    {R : Type u} [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    borelHomology G X M n ≅
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).obj (TopCat.of B) :=
  @asIso _ _ _ _ (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map
      (TopCat.ofHom (borelQuotientProj hq)))
    ((isWeakHomotopyEquivalence_borelQuotientProj hq).isIso_singularHomologyMap M n)

/-- Forward morphism of `borelHomologyIsoOfQuotientCovering hq M n`. -/
@[simp, grind =] theorem borelHomologyIsoOfQuotientCovering_hom (hq : IsQuotientCoveringMap q G)
    {R : Type u} [Ring R] (M : ModuleCat.{w} R) (n : ℕ) :
    (borelHomologyIsoOfQuotientCovering hq M n).hom =
      ((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map
        (TopCat.ofHom (borelQuotientProj hq)) := by
  delta borelHomologyIsoOfQuotientCovering; rfl

/-- **Cartan--Borel field cohomology isomorphism** $p_q^* : H^n(B; k) \simeq_k H^n_G(X; k)$. -/
@[no_expose] def borelCohomologyFieldEquivOfQuotientCovering (hq : IsQuotientCoveringMap q G)
    (k : Type w) [Field k] (n : ℕ) :
    (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n := by
  let eH := (borelHomologyIsoOfQuotientCovering hq (ModuleCat.of k k) n).toLinearEquiv
  let eDual : Module.Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
      (ModuleCat.of k k)).obj (TopCat.of B)) ≃ₗ[k]
      Module.Dual k (borelHomology (C := ModuleCat.{w} k) G X (ModuleCat.of k k) n) :=
    LinearEquiv.ofLinearMap (Module.Dual.transpose eH.toLinearMap)
      (Module.Dual.transpose eH.symm.toLinearMap)
      (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp [Module.Dual.transpose_apply])
      (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by simp [Module.Dual.transpose_apply])
  exact ((TopCat.of B).singularCohomologyDualEquiv n).trans
    (eDual.trans ((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv n).symm)

/-- Evaluation of `borelCohomologyFieldEquivOfQuotientCovering hq k n` as pullback along $p_q$. -/
@[simp, grind =] theorem borelCohomologyFieldEquivOfQuotientCovering_apply
    (hq : IsQuotientCoveringMap q G) (k : Type w) [Field k] (n : ℕ)
    (α : (TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    borelCohomologyFieldEquivOfQuotientCovering hq k n α =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelQuotientProj hq)) n α := by
  delta borelCohomologyFieldEquivOfQuotientCovering
  apply ((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv n).injective
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap]
  refine (((TopCat.of (borelSpace G X)).singularCohomologyDualEquiv n).apply_symm_apply _).trans ?_
  ext x; simp [Module.Dual.transpose_apply]; rfl
end QuotientCoveringCollapse
end CartanBorel
/-! ### 5. Obstruction to Borel Sections and Separating `[Nontrivial]` Witnesses -/
section Witnesses
/-- For nontrivial discrete $G$, $\pi_G : G_G \to BG$ admits no continuous section. -/
theorem not_exists_borelSection_self (G : Type*) [Group G] [Nontrivial G]
    [TopologicalSpace G] [DiscreteTopology G] :
    ¬ ∃ s : C(classifyingSpace G, borelSpace G G),
      (borelBaseProj G G).comp s = ContinuousMap.id (classifyingSpace G) := by
  rintro ⟨s, hs⟩; let b₀ := classifyingSpaceBasepoint G
  have hsb₀ : borelBaseProj G G (s b₀) = b₀ := DFunLike.congr_fun hs b₀
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let γ := (classifyingSpaceFundamentalGroupMulEquiv G).symm g
  have hret := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id (borelBaseProj G G) s rfl hsb₀ hs γ
  rw [Subsingleton.elim (FundamentalGroup.mapOfEq s rfl γ) 1, map_one] at hret
  exact hg (by simpa [γ] using congrArg (classifyingSpaceFundamentalGroupMulEquiv G) hret.symm)

/-- Positive `[Nontrivial]` witness: $\pi_G : X_G \to BG$ admits a section on nontrivial $G, X$. -/
theorem exists_nontrivial_borelSection :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ ∃ s : C(classifyingSpace G, borelSpace G X),
        (borelBaseProj G X).comp s = ContinuousMap.id (classifyingSpace G) :=
  let act : MulAction (Multiplicative (ZMod 2)) Bool :=
    { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  ⟨Multiplicative (ZMod 2), Bool, inferInstance, ⊥, act, inferInstance, inferInstance,
    @borelFixedSection _ Bool _ ⊥ act true (fun _ ↦ rfl),
    @borelBaseProj_comp_borelFixedSection _ Bool _ ⊥ act true (fun _ ↦ rfl)⟩

/-- Negative `[Nontrivial]` witness: $\pi_G : X_G \to BG$ has no section on nontrivial $G, X$. -/
theorem exists_nontrivial_not_exists_borelSection :
    ∃ (G X : Type) (_ : Group G) (_ : TopologicalSpace X) (_ : MulAction G X),
      Nontrivial G ∧ Nontrivial X ∧ ¬ ∃ s : C(classifyingSpace G, borelSpace G X),
        (borelBaseProj G X).comp s = ContinuousMap.id (classifyingSpace G) :=
  ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 2), inferInstance, ⊥, inferInstance,
    inferInstance, inferInstance,
    @not_exists_borelSection_self (Multiplicative (ZMod 2)) _ inferInstance ⊥
      (@DiscreteTopology.mk _ ⊥ rfl)⟩
end Witnesses
end AlgebraicTopology
end
