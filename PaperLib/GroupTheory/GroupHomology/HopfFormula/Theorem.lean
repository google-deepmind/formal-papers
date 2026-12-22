module

public import PaperLib.GroupTheory.GroupHomology.FiveTerm.Transgression
public import PaperLib.GroupTheory.GroupHomology.HopfFormula.FreeGroup
public import PaperLib.GroupTheory.GroupHomology.HopfFormula.MutualCommutator

import PaperLib.GroupTheory.GroupHomology.FiveTerm.ExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# Presentation Five-Term Sequence, Hopf's Formula, and Lift Naturality

The integral presentation five-term exact sequence
`H₂(F, ℤ) ⟶ H₂(G, ℤ) ⟶ R ⧸ [F, R] ⟶ Fᵃᵇ ⟶ Gᵃᵇ ⟶ 0` for any surjective group homomorphism
`p : F →* G` with `R = p.ker`, Hopf's second integral homology isomorphism
`H₂(G, ℤ) ≃+ Additive ((R ⊓ [F, F]) ⧸ [F, R])` whenever `H₂(F, ℤ) = 0` (and unconditionally for
free presentations `p : FreeGroup α →* G`), and naturality and lift-independence across
presentation lifts.

## Main declarations

* `groupHomology.presentationH2Iso`,
  `groupHomology.map_trivial_two_eq_coinf_comp_presentationH2Iso`,
  `groupHomology.presentationTransgression`.
* `groupHomology.range_map_H2_eq_ker_presentationTransgression`,
  `groupHomology.range_presentationTransgression_eq_ker_relatorQuotToAbelianization`,
  `groupHomology.range_relatorQuotToAbelianization_eq_ker_abelianizationMap`,
  `groupHomology.abelianizationMap_toAdditive_surjective`.
* `groupHomology.hopfAddEquiv`, `groupHomology.hopfSubgroupAddEquivKer_hopfAddEquiv`,
  `groupHomology.hopfFreeAddEquiv`.
* `groupHomology.relatorQuotMap`, `groupHomology.presentationTransgression_naturality`,
  `groupHomology.hopfAddEquiv_naturality`, `groupHomology.hopfFreeAddEquiv_naturality`,
  `groupHomology.exists_presentation_lift`,
  `groupHomology.hopfQuotientMap_eq_comp_hopfAddEquiv_symm`,
  `groupHomology.hopfQuotientMap_eq_of_id`.
-/

public noncomputable section
open CategoryTheory Limits
open scoped commutatorElement
namespace groupHomology
section HopfFormula
section PresentationSequence
variable {F G : Type} [Group F] [Group G]
private def quotTrivEquiv {k : Type} [CommRing k] (S : Subgroup F) [S.Normal] :
    ((Rep.trivial k F k).quotientToCoinvariants S).V ≃ₗ[k] (Rep.trivial k G k).V :=
  LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift ((Rep.trivial k F k).ρ.comp S.subtype) LinearMap.id
      fun _ ↦ LinearMap.ext fun _ ↦ rfl)
    (Representation.Coinvariants.mk ((Rep.trivial k F k).ρ.comp S.subtype))
    (LinearMap.ext fun _ ↦ rfl) (Representation.Coinvariants.hom_ext <| LinearMap.ext fun _ ↦ rfl)

private def quotTrivHom {k : Type} [CommRing k] (p : F →* G) (hp : Function.Surjective p) :
    ((Rep.trivial k F k).quotientToCoinvariants p.ker) ⟶
      Rep.res (QuotientGroup.quotientKerEquivOfSurjective p hp) (Rep.trivial k G k) :=
  Rep.ofHom ⟨(quotTrivEquiv (k := k) (G := G) p.ker).toLinearMap, fun q ↦
    QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun v ↦ by
      obtain ⟨_, rfl⟩ := Representation.Coinvariants.mk_surjective _ v; rfl⟩

@[simp] private lemma quotTrivHom_mk {k : Type} [CommRing k]
    (p : F →* G) (hp : Function.Surjective p) (v : k) : (quotTrivHom (k := k) p hp).hom
      (Representation.Coinvariants.mk ((Rep.trivial k F k).ρ.comp p.ker.subtype) v) = v := rfl

private def presentationH2IsoPoly {k : Type} [CommRing k]
    (p : F →* G) (hp : Function.Surjective p) :
    groupHomology ((Rep.trivial k F k).quotientToCoinvariants p.ker) 2 ≅
      groupHomology (Rep.trivial k G k) 2 :=
  mapIso (QuotientGroup.quotientKerEquivOfSurjective p hp)
    (quotTrivEquiv (k := k) (G := G) p.ker)
    (fun q ↦ QuotientGroup.induction_on q fun _ ↦ LinearMap.ext fun v ↦ by
      obtain ⟨_, rfl⟩ := Representation.Coinvariants.mk_surjective _ v; rfl) 2

private lemma presentationH2IsoPoly_hom {k : Type} [CommRing k]
    (p : F →* G) (hp : Function.Surjective p) : (presentationH2IsoPoly (k := k) p hp).hom =
      map (QuotientGroup.quotientKerEquivOfSurjective p hp) (quotTrivHom (k := k) p hp) 2 := by
  rw [presentationH2IsoPoly, mapIso_hom]; exact groupHomology.map_congr rfl rfl 2

private lemma map_trivial_two_eq_coinf_comp_poly {k : Type} [CommRing k]
    (p : F →* G) (hp : Function.Surjective p) :
    map p (Rep.isIntertwiningMap_trivial (R := k) k p).toRes 2 =
      coinf (Rep.trivial k F k) p.ker 2 ≫ (presentationH2IsoPoly (k := k) p hp).hom := by
  rw [coinf_def, presentationH2IsoPoly_hom]
  let mkQ : Rep.trivial k F k ⟶
      Rep.res (QuotientGroup.mk' p.ker) ((Rep.trivial k F k).quotientToCoinvariants p.ker) :=
    Rep.toCoinvariantsMkQ (Rep.trivial k F k) p.ker
  change map p (Rep.isIntertwiningMap_trivial (R := k) k p).toRes 2 =
    map (QuotientGroup.mk' p.ker) mkQ 2 ≫ _
  rw [← map_comp]
  refine groupHomology.map_congr (MonoidHom.ext fun _ ↦ rfl) ?_ 2
  have hR : (mkQ ≫ (Rep.resFunctor (QuotientGroup.mk' p.ker)).map
      (quotTrivHom (k := k) p hp)).hom.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ quotTrivHom_mk p hp v
  exact (Rep.isIntertwiningMap_trivial (R := k) k p).toRes_hom_toLinearMap.trans hR.symm

/-- Canonical isomorphism `H₂(F ⧸ ker p, ℤ_{ker p}) ≅ H₂(G, ℤ)` for surjective `p : F →* G`. -/
def presentationH2Iso (p : F →* G) (hp : Function.Surjective p) :
    groupHomology ((Rep.trivial ℤ F ℤ).quotientToCoinvariants p.ker) 2 ≅
      groupHomology (Rep.trivial ℤ G ℤ) 2 := presentationH2IsoPoly (k := ℤ) p hp

/-- Degree-`2` integral homology functoriality along surjective `p` factors through `coinf`. -/
theorem map_trivial_two_eq_coinf_comp_presentationH2Iso (p : F →* G) (hp : Function.Surjective p) :
    map p (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ p).toRes 2 =
      coinf (Rep.trivial ℤ F ℤ) p.ker 2 ≫ (presentationH2Iso p hp).hom :=
  map_trivial_two_eq_coinf_comp_poly (k := ℤ) p hp

/-- **Presentation Transgression** `τ_p : H₂(G, ℤ) →+ Additive (p.ker ⧸ [F, p.ker])`. -/
def presentationTransgression (p : F →* G) (hp : Function.Surjective p) :
    groupHomology (Rep.trivial ℤ G ℤ) 2 →+
      Additive (p.ker ⧸ ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf p.ker) :=
  (conjCoinvariantsTrivialIntAddEquiv F p.ker).toAddMonoidHom.comp
    (((presentationH2Iso p hp).inv ≫ transgression (Rep.trivial ℤ F ℤ) p.ker).hom.toAddMonoidHom)

/-- Defining expression for `groupHomology.presentationTransgression`. -/
theorem presentationTransgression_def (p : F →* G) (hp : Function.Surjective p) :
    presentationTransgression p hp =
      (conjCoinvariantsTrivialIntAddEquiv F p.ker).toAddMonoidHom.comp
        (((presentationH2Iso p hp).inv ≫
          transgression (Rep.trivial ℤ F ℤ) p.ker).hom.toAddMonoidHom) := (rfl)

@[simp, grind =] theorem presentationTransgression_apply (p : F →* G) (hp : Function.Surjective p)
    (x : groupHomology (Rep.trivial ℤ G ℤ) 2) : presentationTransgression p hp x =
      conjCoinvariantsTrivialIntAddEquiv F p.ker
        ((transgression (Rep.trivial ℤ F ℤ) p.ker).hom ((presentationH2Iso p hp).inv.hom x)) :=
  (rfl)

/-- Exactness of the presentation five-term sequence at `H₂(G, ℤ)`. -/
theorem range_map_H2_eq_ker_presentationTransgression (p : F →* G) (hp : Function.Surjective p) :
    ((map p (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ p).toRes 2).hom.toAddMonoidHom).range =
      (presentationTransgression p hp).ker := by
  ext x; rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, presentationTransgression_apply,
    AddEquiv.map_eq_zero_iff]
  have hmem : (∃ z, (coinf (Rep.trivial ℤ F ℤ) p.ker 2).hom z =
      (presentationH2Iso p hp).inv.hom x) ↔
      (transgression (Rep.trivial ℤ F ℤ) p.ker).hom ((presentationH2Iso p hp).inv.hom x) = 0 :=
    SetLike.ext_iff.1 (range_coinf_two_eq_ker_transgression (Rep.trivial ℤ F ℤ) p.ker) _
  rw [← hmem]
  change (∃ y, (map p (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ p).toRes 2).hom y = x) ↔ _
  rw [map_trivial_two_eq_coinf_comp_presentationH2Iso p hp]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy ▸ (congr(($((presentationH2Iso p hp).hom_inv_id)).hom _)).symm⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, (congrArg (presentationH2Iso p hp).hom.hom hy).trans
      congr(($((presentationH2Iso p hp).inv_hom_id)).hom x)⟩⟩

/-- Exactness of the presentation five-term sequence at `Additive (p.ker ⧸ [F, p.ker])`. -/
theorem range_presentationTransgression_eq_ker_relatorQuotToAbelianization
    (p : F →* G) (hp : Function.Surjective p) :
    (presentationTransgression p hp).range = (relatorQuotToAbelianization F p.ker).ker := by
  ext y; rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  obtain ⟨q, rfl⟩ := (conjCoinvariantsTrivialIntAddEquiv F p.ker).surjective y
  rw [relatorQuotToAbelianization_conjCoinvariantsTrivialIntAddEquiv, LinearEquiv.map_eq_zero_iff,
    AddEquiv.map_eq_zero_iff]
  have hmem : (∃ z, (transgression (Rep.trivial ℤ F ℤ) p.ker).hom z = q) ↔
      (coresFromConjCoinvariants (Rep.trivial ℤ F ℤ) p.ker 1).hom q = 0 := SetLike.ext_iff.1
    (range_transgression_eq_ker_coresFromConjCoinvariants (Rep.trivial ℤ F ℤ) p.ker) q
  rw [← hmem]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨(presentationH2Iso p hp).inv.hom x,
      (conjCoinvariantsTrivialIntAddEquiv F p.ker).injective hx⟩,
    fun ⟨z, hz⟩ ↦ ⟨(presentationH2Iso p hp).hom.hom z, by
      rw [presentationTransgression_apply,
        show (presentationH2Iso p hp).inv.hom ((presentationH2Iso p hp).hom.hom z) = z from
          congr(($((presentationH2Iso p hp).hom_inv_id)).hom z), hz]⟩⟩

/-- Exactness of the presentation five-term sequence at `Additive (Abelianization F)`. -/
theorem range_relatorQuotToAbelianization_eq_ker_abelianizationMap
    (p : F →* G) (hp : Function.Surjective p) :
    (relatorQuotToAbelianization F p.ker).range = (Group.Abelianization.map p).toAdditive.ker := by
  ext g; rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  obtain ⟨x, rfl⟩ : ∃ x : F, Additive.ofMul (Group.Abelianization.of x) = g :=
    ⟨(QuotientGroup.mk'_surjective (commutator F) g.toMul).choose,
      Additive.toMul.injective (QuotientGroup.mk'_surjective (commutator F) g.toMul).choose_spec⟩
  change (∃ y, relatorQuotToAbelianization F p.ker y = Additive.ofMul (Group.Abelianization.of x)) ↔
    Additive.ofMul (Group.Abelianization.map p (Group.Abelianization.of x)) = 0
  rw [Group.Abelianization.map_of, ofMul_eq_zero, ← MonoidHom.mem_ker, Group.Abelianization.ker_of]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hpx ↦ ?_⟩
  · obtain ⟨r, rfl⟩ : ∃ r : p.ker, Additive.ofMul (QuotientGroup.mk r) = y :=
      ⟨Quotient.out y.toMul, by simp [QuotientGroup.mk]⟩
    rw [relatorQuotToAbelianization_mk] at hy
    have hx : x⁻¹ * (r : F) ∈ (⊤ : Subgroup F) ⊓ commutator F :=
      ⟨Subgroup.mem_top _, (Group.Abelianization.ker_of F).symm ▸ MonoidHom.mem_ker.2 <| by
        rw [map_mul, map_inv, Additive.ofMul.injective hy, inv_mul_cancel]⟩
    have hmem := (map_inf_commutator_le_of_le_comap (R₂ := ⊤) p (fun _ _ ↦ Subgroup.mem_top _)
      _ hx).2
    rw [map_mul, map_inv, MonoidHom.mem_ker.1 r.property, mul_one] at hmem
    simpa using (commutator G).inv_mem hmem
  · have hmap : commutator G ≤ (commutator F).map p := by
      rw [commutator_def, Subgroup.commutator_le]; intro u _ v _
      obtain ⟨a, rfl⟩ := hp u; obtain ⟨b, rfl⟩ := hp v
      exact ⟨⁅a, b⁆, by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
        map_commutatorElement p a b⟩
    rcases hmap hpx with ⟨c, hc, hpc⟩
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨x * c⁻¹, ?_⟩), ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hpc, mul_inv_cancel]
    · have hc1 : Group.Abelianization.of c = 1 := by
        rwa [← MonoidHom.mem_ker, Group.Abelianization.ker_of]
      rw [relatorQuotToAbelianization_mk, Subgroup.coe_mk, map_mul, map_inv, hc1, inv_one, mul_one]

/-- Surjectivity of `(Abelianization.map p).toAdditive` for surjective `p : F →* G`. -/
theorem abelianizationMap_toAdditive_surjective (p : F →* G) (hp : Function.Surjective p) :
    Function.Surjective (Group.Abelianization.map p).toAdditive := fun y ↦ by
  obtain ⟨g, hg0⟩ := QuotientGroup.mk'_surjective (commutator G) y.toMul
  obtain ⟨x, rfl⟩ := hp g
  exact ⟨Additive.ofMul (Group.Abelianization.of x),
    Additive.toMul.injective ((Group.Abelianization.map_of p x).trans hg0)⟩

/-- **Hopf's Isomorphism**: `H₂(G, ℤ) ≃+ Additive ((R ⊓ [F, F]) ⧸ [F, R])` when `H₂(F, ℤ) = 0`. -/
def hopfAddEquiv (p : F →* G) (hp : Function.Surjective p)
    (hF : IsZero (groupHomology (Rep.trivial ℤ F ℤ) 2)) : groupHomology (Rep.trivial ℤ G ℤ) 2 ≃+
      Additive (↥(p.ker ⊓ commutator F) ⧸ ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf
        (p.ker ⊓ commutator F)) :=
  (AddEquiv.ofBijective
    ((presentationTransgression p hp).codRestrict (relatorQuotToAbelianization F p.ker).ker
      fun x ↦ by
        rw [← range_presentationTransgression_eq_ker_relatorQuotToAbelianization p hp]
        exact ⟨x, rfl⟩)
    ⟨(AddMonoidHom.ker_eq_bot_iff _).1 <| eq_bot_iff.2 fun x hx ↦ by
      have hx' : x ∈ (presentationTransgression p hp).ker :=
        AddMonoidHom.mem_ker.2 (congrArg Subtype.val (AddMonoidHom.mem_ker.1 hx))
      rw [← range_map_H2_eq_ker_presentationTransgression p hp] at hx'
      rcases hx' with ⟨w, rfl⟩
      have hw0 : w = 0 := (ModuleCat.isZero_iff_subsingleton.1 hF).elim w 0
      rw [hw0, map_zero, AddSubgroup.mem_bot],
     fun ⟨y, hy⟩ ↦ by
      rw [← range_presentationTransgression_eq_ker_relatorQuotToAbelianization p hp] at hy
      rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩).trans (hopfSubgroupAddEquivKer F p.ker).symm

@[simp, grind =] theorem hopfSubgroupAddEquivKer_hopfAddEquiv
    (p : F →* G) (hp : Function.Surjective p)
    (hF : IsZero (groupHomology (Rep.trivial ℤ F ℤ) 2))
    (x : groupHomology (Rep.trivial ℤ G ℤ) 2) :
    (hopfSubgroupAddEquivKer F p.ker (hopfAddEquiv p hp hF x) :
        Additive (p.ker ⧸ ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf p.ker)) =
      presentationTransgression p hp x := by
  change (hopfSubgroupAddEquivKer F p.ker ((hopfSubgroupAddEquivKer F p.ker).symm _) :
    Additive (p.ker ⧸ ⁅(⊤ : Subgroup F), p.ker⁆.subgroupOf p.ker)) = _
  rw [AddEquiv.apply_symm_apply]; rfl
end PresentationSequence
/-- **Hopf's Formula for Free Presentations**: `H₂(G, ℤ) ≃+ Additive ((R ⊓ [F, F]) ⧸ [F, R])`. -/
def hopfFreeAddEquiv {α G : Type} [Group G] (p : FreeGroup α →* G) (hp : Function.Surjective p) :
    groupHomology (Rep.trivial ℤ G ℤ) 2 ≃+
      Additive (↥(p.ker ⊓ commutator (FreeGroup α)) ⧸
        ⁅(⊤ : Subgroup (FreeGroup α)), p.ker⁆.subgroupOf (p.ker ⊓ commutator (FreeGroup α))) :=
  hopfAddEquiv p hp (isZero_freeGroup_add_two (Rep.trivial ℤ (FreeGroup α) ℤ) 0)

/-- Defining expression for `groupHomology.hopfFreeAddEquiv`. -/
theorem hopfFreeAddEquiv_def {α G : Type} [Group G] (p : FreeGroup α →* G)
    (hp : Function.Surjective p) : hopfFreeAddEquiv p hp =
      hopfAddEquiv p hp (isZero_freeGroup_add_two (Rep.trivial ℤ (FreeGroup α) ℤ) 0) := (rfl)
section NaturalityAndHopf
private lemma ker_le_comap_of_comp_eq {F₁ F₂ G₁ G₂ : Type*}
    [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    {ψt : F₁ →* F₂} (hcomm : p₂.comp ψt = ψ.comp p₁) : p₁.ker ≤ p₂.ker.comap ψt := fun x hx ↦
  Subgroup.mem_comap.2 <| MonoidHom.mem_ker.2 <|
    (DFunLike.congr_fun hcomm x).trans ((congrArg ψ hx).trans (map_one ψ))

/-- Induced additive map between mutual commutator quotients along `p₂.comp ψt = ψ.comp p₁`. -/
def relatorQuotMap {F₁ F₂ G₁ G₂ : Type*} [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁) :
    Additive (p₁.ker ⧸ ⁅(⊤ : Subgroup F₁), p₁.ker⁆.subgroupOf p₁.ker) →+
      Additive (p₂.ker ⧸ ⁅(⊤ : Subgroup F₂), p₂.ker⁆.subgroupOf p₂.ker) :=
  (QuotientGroup.lift (⁅(⊤ : Subgroup F₁), p₁.ker⁆.subgroupOf p₁.ker)
    ((QuotientGroup.mk' (⁅(⊤ : Subgroup F₂), p₂.ker⁆.subgroupOf p₂.ker)).comp
      ((ψt.domRestrict p₁.ker).codRestrict p₂.ker
        fun r ↦ ker_le_comap_of_comp_eq hcomm r.property))
    fun r hr ↦ (QuotientGroup.eq_one_iff _).2
      (map_mutualCommutator_le_of_le_comap ψt (ker_le_comap_of_comp_eq hcomm)
        r.val hr)).toAdditive

@[simp, grind =] theorem relatorQuotMap_mk {F₁ F₂ G₁ G₂ : Type*}
    [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} {p₂ : F₂ →* G₂} {ψ : G₁ →* G₂}
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁) (r : p₁.ker) :
    relatorQuotMap ψt hcomm (Additive.ofMul (QuotientGroup.mk r)) =
      Additive.ofMul (QuotientGroup.mk ⟨ψt r.val,
        (DFunLike.congr_fun hcomm r.val).trans
          ((congrArg ψ r.property).trans (map_one ψ))⟩) := (rfl)

private lemma presentationH2IsoPoly_inv_naturality {k F₁ F₂ G₁ G₂ : Type} [CommRing k]
    [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} (hp₁ : Function.Surjective p₁) {p₂ : F₂ →* G₂} (hp₂ : Function.Surjective p₂)
    {ψ : G₁ →* G₂} (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁)
    (hf : p₁.ker ≤ p₂.ker.comap ψt) : (presentationH2IsoPoly (k := k) p₁ hp₁).inv ≫
      map (QuotientGroup.map p₁.ker p₂.ker ψt hf)
        (quotientToCoinvariantsResHom ψt hf (Rep.isIntertwiningMap_trivial (R := k) k ψt).toRes) 2 =
      map ψ (Rep.isIntertwiningMap_trivial (R := k) k ψ).toRes 2 ≫
        (presentationH2IsoPoly (k := k) p₂ hp₂).inv := by
  rw [← cancel_mono (presentationH2IsoPoly (k := k) p₂ hp₂).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← cancel_epi (presentationH2IsoPoly (k := k) p₁ hp₁).hom,
    Iso.hom_inv_id_assoc, presentationH2IsoPoly_hom, presentationH2IsoPoly_hom,
    ← map_comp, ← map_comp]
  refine groupHomology.map_congr (MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun g ↦
    DFunLike.congr_fun hcomm g) ?_ 2
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ v
  have hL : (quotTrivHom (k := k) p₂ hp₂).hom ((quotientToCoinvariantsResHom ψt hf
        (Rep.isIntertwiningMap_trivial (R := k) k ψt).toRes).hom
        (Representation.Coinvariants.mk ((Rep.trivial k F₁ k).ρ.comp p₁.ker.subtype) w)) =
      (Rep.isIntertwiningMap_trivial (R := k) k ψt).toRes.hom w := by
    rw [quotientToCoinvariantsResHom_mk, quotTrivHom_mk]
  have hR : (Rep.isIntertwiningMap_trivial (R := k) k ψ).toRes.hom
      ((quotTrivHom (k := k) p₁ hp₁).hom
        (Representation.Coinvariants.mk ((Rep.trivial k F₁ k).ρ.comp p₁.ker.subtype) w)) =
      (Rep.isIntertwiningMap_trivial (R := k) k ψ).toRes.hom w := by rw [quotTrivHom_mk]
  have ht := LinearMap.congr_fun
    (Rep.isIntertwiningMap_trivial (R := k) k ψt).toRes_hom_toLinearMap w
  have hs := LinearMap.congr_fun
    (Rep.isIntertwiningMap_trivial (R := k) k ψ).toRes_hom_toLinearMap w
  exact hL.trans (ht.trans (hs.symm.trans hR.symm))

/-- **Naturality of `presentationTransgression`** across lifts `p₂.comp ψt = ψ.comp p₁`. -/
theorem presentationTransgression_naturality {F₁ F₂ G₁ G₂ : Type}
    [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} (hp₁ : Function.Surjective p₁) {p₂ : F₂ →* G₂} (hp₂ : Function.Surjective p₂)
    {ψ : G₁ →* G₂} (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁)
    (x : groupHomology (Rep.trivial ℤ G₁ ℤ) 2) : presentationTransgression p₂ hp₂
        ((map ψ (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψ).toRes 2).hom x) =
      relatorQuotMap ψt hcomm (presentationTransgression p₁ hp₁ x) := by
  let hf := ker_le_comap_of_comp_eq hcomm
  let φF := (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψt).toRes
  have h1 := congr(($(presentationH2IsoPoly_inv_naturality (k := ℤ) hp₁ hp₂ ψt hcomm hf) ≫
    transgression (Rep.trivial ℤ F₂ ℤ) p₂.ker).hom x)
  rw [Category.assoc, transgression_changeOfGroups ψt hf φF] at h1
  have hmid : (transgression (Rep.trivial ℤ F₂ ℤ) p₂.ker).hom ((presentationH2Iso p₂ hp₂).inv.hom
      ((map ψ (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψ).toRes 2).hom x)) =
      (conjCoinvariantsChangeOfGroups ψt hf φF 1).hom
        ((transgression (Rep.trivial ℤ F₁ ℤ) p₁.ker).hom ((presentationH2Iso p₁ hp₁).inv.hom x)) :=
    h1.symm
  rw [presentationTransgression_apply, hmid, presentationTransgression_apply]
  generalize (transgression (Rep.trivial ℤ F₁ ℤ) p₁.ker).hom
    ((presentationH2Iso p₁ hp₁).inv.hom x) = q
  obtain ⟨r, hr⟩ := (conjCoinvariantsTrivialIntAddEquiv F₁ p₁.ker).symm.surjective q
  rw [← hr, AddEquiv.apply_symm_apply]
  obtain ⟨y, rfl⟩ : ∃ y : p₁.ker, Additive.ofMul (QuotientGroup.mk y) = r :=
    ⟨Quotient.out r.toMul, by simp [QuotientGroup.mk]⟩
  rw [conjCoinvariantsTrivialIntAddEquiv_symm_mk, conjCoinvariantsChangeOfGroups_mk,
    TauCeti.groupHomology.map_mkH1OfIsTrivial, MonoidHom.toAdditive_apply_apply, toMul_ofMul,
    Group.Abelianization.map_of, normalSubgroupResHom_hom_apply,
    show φF.hom (1 : ℤ) = 1 from
      LinearMap.congr_fun (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψt).toRes_hom_toLinearMap 1,
    conjCoinvariantsTrivialIntAddEquiv_mk, relatorQuotMap_mk]
  congr 1; congr 1; ext; simp

/-- **Functoriality of Hopf's Isomorphism** along any lift `p₂.comp ψt = ψ.comp p₁`. -/
theorem hopfAddEquiv_naturality {F₁ F₂ G₁ G₂ : Type}
    [Group F₁] [Group F₂] [Group G₁] [Group G₂]
    {p₁ : F₁ →* G₁} (hp₁ : Function.Surjective p₁) {p₂ : F₂ →* G₂} (hp₂ : Function.Surjective p₂)
    (hF₁ : IsZero (groupHomology (Rep.trivial ℤ F₁ ℤ) 2))
    (hF₂ : IsZero (groupHomology (Rep.trivial ℤ F₂ ℤ) 2))
    {ψ : G₁ →* G₂} (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = ψ.comp p₁)
    (x : groupHomology (Rep.trivial ℤ G₁ ℤ) 2) : hopfAddEquiv p₂ hp₂ hF₂
        ((map ψ (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψ).toRes 2).hom x) =
      hopfQuotientMap ψt hcomm (hopfAddEquiv p₁ hp₁ hF₁ x) := by
  apply (hopfSubgroupAddEquivKer F₂ p₂.ker).injective; apply Subtype.ext
  rw [hopfSubgroupAddEquivKer_hopfAddEquiv, presentationTransgression_naturality hp₁ hp₂ ψt hcomm]
  have hsub : ∀ z, (hopfSubgroupAddEquivKer F₂ p₂.ker (hopfQuotientMap ψt hcomm z) :
      Additive (p₂.ker ⧸ ⁅(⊤ : Subgroup F₂), p₂.ker⁆.subgroupOf p₂.ker)) =
      relatorQuotMap ψt hcomm (hopfSubgroupAddEquivKer F₁ p₁.ker z) := fun z ↦ by
    obtain ⟨u, rfl⟩ : ∃ u, Additive.ofMul (QuotientGroup.mk u) = z :=
      ⟨Quotient.out z.toMul, by simp [QuotientGroup.mk]⟩
    rw [hopfQuotientMap_mk, coe_hopfSubgroupAddEquivKer_mk, coe_hopfSubgroupAddEquivKer_mk,
      relatorQuotMap_mk]
  rw [hsub, hopfSubgroupAddEquivKer_hopfAddEquiv]

/-- Specialization of `hopfAddEquiv_naturality` to free presentations `hopfFreeAddEquiv`. -/
theorem hopfFreeAddEquiv_naturality {α₁ α₂ G₁ G₂ : Type} [Group G₁] [Group G₂]
    {p₁ : FreeGroup α₁ →* G₁} (hp₁ : Function.Surjective p₁)
    {p₂ : FreeGroup α₂ →* G₂} (hp₂ : Function.Surjective p₂)
    {ψ : G₁ →* G₂} (ψt : FreeGroup α₁ →* FreeGroup α₂) (hcomm : p₂.comp ψt = ψ.comp p₁)
    (x : groupHomology (Rep.trivial ℤ G₁ ℤ) 2) : hopfFreeAddEquiv p₂ hp₂
        ((map ψ (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ ψ).toRes 2).hom x) =
      hopfQuotientMap ψt hcomm (hopfFreeAddEquiv p₁ hp₁ x) :=
  hopfAddEquiv_naturality hp₁ hp₂ _ _ ψt hcomm x

/-- Existence of a presentation lift `ψt : FreeGroup α₁ →* F₂` when `p₂` is surjective. -/
theorem exists_presentation_lift {α₁ F₂ G₁ G₂ : Type*} [Group F₂] [Group G₁] [Group G₂]
    (p₁ : FreeGroup α₁ →* G₁) {p₂ : F₂ →* G₂} (hp₂ : Function.Surjective p₂) (ψ : G₁ →* G₂) :
    ∃ ψt : FreeGroup α₁ →* F₂, p₂.comp ψt = ψ.comp p₁ :=
  ⟨FreeGroup.lift fun i ↦ Classical.choose (hp₂ (ψ (p₁ (FreeGroup.of i)))),
    FreeGroup.ext_hom _ _ fun i ↦ by
      simpa using Classical.choose_spec (hp₂ (ψ (p₁ (FreeGroup.of i))))⟩

/-- **Lift-Independence**: for `ψ = id_G`, `hopfQuotientMap = hopfAddEquiv ∘ hopfAddEquiv⁻¹`. -/
theorem hopfQuotientMap_eq_comp_hopfAddEquiv_symm {F₁ F₂ G : Type} [Group F₁] [Group F₂] [Group G]
    {p₁ : F₁ →* G} (hp₁ : Function.Surjective p₁) {p₂ : F₂ →* G} (hp₂ : Function.Surjective p₂)
    (hF₁ : IsZero (groupHomology (Rep.trivial ℤ F₁ ℤ) 2))
    (hF₂ : IsZero (groupHomology (Rep.trivial ℤ F₂ ℤ) 2))
    (ψt : F₁ →* F₂) (hcomm : p₂.comp ψt = (MonoidHom.id G).comp p₁) :
    hopfQuotientMap ψt hcomm = (hopfAddEquiv p₂ hp₂ hF₂).toAddMonoidHom.comp
      (hopfAddEquiv p₁ hp₁ hF₁).symm.toAddMonoidHom := by
  refine AddMonoidHom.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := (hopfAddEquiv p₁ hp₁ hF₁).surjective z
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  have hid : map (MonoidHom.id G)
      (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ (MonoidHom.id G)).toRes 2 = 𝟙 _ :=
    (groupHomology.map_congr rfl ((Rep.isIntertwiningMap_trivial (R := ℤ) ℤ
      (MonoidHom.id G)).toRes_hom_toLinearMap) 2).trans (map_id 2)
  have hnat := (hopfAddEquiv_naturality hp₁ hp₂ hF₁ hF₂ ψt hcomm x).symm
  rw [hid] at hnat; exact hnat

/-- Any two lifts `ψt, ψt'` of `id_G` induce equal maps on Hopf commutator quotients. -/
theorem hopfQuotientMap_eq_of_id {F₁ F₂ G : Type} [Group F₁] [Group F₂] [Group G]
    {p₁ : F₁ →* G} (hp₁ : Function.Surjective p₁) {p₂ : F₂ →* G} (hp₂ : Function.Surjective p₂)
    (hF₁ : IsZero (groupHomology (Rep.trivial ℤ F₁ ℤ) 2))
    (hF₂ : IsZero (groupHomology (Rep.trivial ℤ F₂ ℤ) 2)) (ψt ψt' : F₁ →* F₂)
    (hcomm : p₂.comp ψt = (MonoidHom.id G).comp p₁)
    (hcomm' : p₂.comp ψt' = (MonoidHom.id G).comp p₁) :
    hopfQuotientMap ψt hcomm = hopfQuotientMap ψt' hcomm' :=
  (hopfQuotientMap_eq_comp_hopfAddEquiv_symm hp₁ hp₂ hF₁ hF₂ ψt hcomm).trans
    (hopfQuotientMap_eq_comp_hopfAddEquiv_symm hp₁ hp₂ hF₁ hF₂ ψt' hcomm').symm
end NaturalityAndHopf
end HopfFormula
end groupHomology
