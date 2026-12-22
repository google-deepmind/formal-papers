module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.GenericExtension

/-!
# Internal Cohen Forcing Posets and the Cohen Model

This module formalizes the internal Cohen forcing poset $\mathrm{Fn}^M(I, 2)$ inside a class
`M : ZFClass.{u}` together with the canonical set-theoretic predicates for Cohen generic extensions
and the Cohen model obtained by adding $\omega_2$ Cohen reals to a model of $\mathrm{ZFC} +
\mathsf{CH}$ (Cohen 1963; Kunen 1980, Ch. VII, §5; Jech 2003, Ch. 15), proved under standard Lean
axioms:

1. **Internal Cohen forcing preorder (`ZFClass.cohenForcingPoset`, `ZFClass.cohenForcingLe`)**:
   the set $\mathrm{Fn}^M(I, 2)$ of $M$-finite partial functions $I \rightharpoonup_{\mathrm{fin}}
   \{0, 1\}$ inside $M$, ordered by reverse inclusion $q \le p \iff p \subseteq q$ with top
   element $\emptyset$, together with `M`-membership and forcing-preorder verification.
2. **Cohen-extension and Cohen-model hypotheses (`ZFClass.IsCohenExtensionAt`,
   `ZFClass.IsCohenModel`)**: canonical independent set-theoretic predicates characterizing
   $\kappa$-Cohen extensions over $\mathrm{ZFC} + \mathsf{CH}$ and asserting that the ambient
   universe `Set.univ : ZFClass.{u}` is an $\omega_2^M$-Cohen generic extension $M[G]$.
3. **Countable-model consistency and boundary witnesses (`ZFClass.exists_countable_cohenExtension`,
   `ZFClass.isCohenExtensionAt_zero_of_continuumHypothesis`,
   `ZFClass.not_isCohenExtensionAt_empty_filter`)**: countable-model existence via
   Rasiowa--Sikorski, the trivial $\kappa = 0$ witness on `Set.univ` under $\mathsf{CH}$, and
   refutation of empty filters.

## Main declarations

- `ZFClass.cohenForcingPoset`, `ZFClass.cohenForcingLe`, `ZFClass.IsZFModel.cohenForcingPoset_mem`,
  `ZFClass.IsZFModel.cohenForcingLe_mem`, `ZFClass.empty_mem_cohenForcingPoset`,
  `ZFClass.cohenForcingPoset_empty`, `ZFClass.cohenForcingLe_empty`,
  `ZFClass.isZFForcingPoset_cohenForcing`.
- `ZFClass.IsCohenExtensionAt`, `ZFClass.isCohenExtensionAt_def`, `ZFClass.isCohenExtensionAt_iff`,
  `ZFClass.IsCohenModel`, `ZFClass.isCohenModel_def`, `ZFClass.isCohenModel_iff`.
- `ZFClass.exists_countable_cohenExtension`,
  `ZFClass.isCohenExtensionAt_zero_of_continuumHypothesis`,
  `ZFClass.not_isCohenExtensionAt_empty_filter`.

## References

* Damian Głodkowski, Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin
  algebra*, arXiv:2412.11191 (2025) (source licensed under CC BY 4.0).
-/

public section

open Cardinal FirstOrder FirstOrder.Language Ordinal Set

universe u

namespace ZFClass

/-! ### 1. Internal Cohen Forcing Preorder -/

section CohenForcingPreorder

/-- The internal Cohen forcing poset $\mathrm{Fn}^M(I, 2)$ inside a class `M : ZFClass.{u}`,
consisting of $M$-finite partial functions from `I` into $2 = \{\emptyset, \{\emptyset\}\}$. -/
noncomputable def cohenForcingPoset (M : ZFClass.{u}) (I : ZFSet.{u}) : ZFSet.{u} :=
  M.finPartialFuncsIn I ({∅, {∅}} : ZFSet.{u})

/-- Definitional unfolding of `ZFClass.cohenForcingPoset`. -/
theorem cohenForcingPoset_def (M : ZFClass.{u}) (I : ZFSet.{u}) :
    M.cohenForcingPoset I = M.finPartialFuncsIn I ({∅, {∅}} : ZFSet.{u}) := by rfl

@[simp, grind =]
theorem mem_cohenForcingPoset_iff {M : ZFClass.{u}} {I p : ZFSet.{u}} :
    p ∈ M.cohenForcingPoset I ↔
      p ⊆ I.prod ({∅, {∅}} : ZFSet.{u}) ∧ p ∈ M ∧ ZFSet.IsPartialFunc p ∧
        M.IsModelFinite p.dom := by
  rw [cohenForcingPoset_def, mem_finPartialFuncsIn_iff]

/-- The reverse-inclusion order $\le_{\mathrm{Fn}^M(I, 2)}$ on `M.cohenForcingPoset I`:
`(q, p) ∈ M.cohenForcingLe I` iff `q, p ∈ M.cohenForcingPoset I` and `p ⊆ q`. -/
noncomputable def cohenForcingLe (M : ZFClass.{u}) (I : ZFSet.{u}) : ZFSet.{u} :=
  ((M.cohenForcingPoset I).prod (M.cohenForcingPoset I)).sep fun z ↦
    ∃ q p : ZFSet.{u}, z = ZFSet.pair q p ∧ p ⊆ q

/-- Definitional unfolding of `ZFClass.cohenForcingLe`. -/
theorem cohenForcingLe_def (M : ZFClass.{u}) (I : ZFSet.{u}) :
    M.cohenForcingLe I =
      ((M.cohenForcingPoset I).prod (M.cohenForcingPoset I)).sep fun z ↦
        ∃ q p : ZFSet.{u}, z = ZFSet.pair q p ∧ p ⊆ q := by rfl

@[simp, grind =]
theorem pair_mem_cohenForcingLe_iff {M : ZFClass.{u}} {I q p : ZFSet.{u}} :
    ZFSet.pair q p ∈ M.cohenForcingLe I ↔
      q ∈ M.cohenForcingPoset I ∧ p ∈ M.cohenForcingPoset I ∧ p ⊆ q := by
  rw [cohenForcingLe_def, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  refine ⟨fun ⟨⟨hq, hp⟩, q', p', heq, hsub⟩ ↦ ?_,
    fun ⟨hq, hp, hsub⟩ ↦ ⟨⟨hq, hp⟩, q, p, rfl, hsub⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective heq
  exact ⟨hq, hp, hsub⟩

/-- For any transitive `ZF`-model class `M` and `I ∈ M`, `M.cohenForcingPoset I` belongs to `M`. -/
theorem IsZFModel.cohenForcingPoset_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I : ZFSet.{u}}
    (hIM : I ∈ M) : M.cohenForcingPoset I ∈ M := by
  let hrud := hZF.isRudimentaryClosed
  exact hZF.finPartialFuncsIn_mem hIM (hrud.upair_mem hrud.empty_mem
    (hrud.singleton_mem hrud.empty_mem))

/-- For any transitive `ZF`-model class `M` and `I ∈ M`, `M.cohenForcingLe I` belongs to `M`. -/
theorem IsZFModel.cohenForcingLe_mem {M : ZFClass.{u}} (hZF : M.IsZFModel) {I : ZFSet.{u}}
    (hIM : I ∈ M) : M.cohenForcingLe I ∈ M := by
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  have hpM := hZF.cohenForcingPoset_mem hIM
  refine (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨q, p, hEq, hsub⟩ ↦ ?_,
        fun ⟨q, p, hEq, hall⟩ ↦ ⟨q.val, p.val, hEq, fun w hw ↦ hall ⟨w, htr.mem_of_mem p.property
            hw⟩ hw⟩⟩
      have hpz : ZFSet.pair q p ∈ M := hEq ▸ (xs 0).property
      have hqM : q ∈ M := htr.mem_of_mem (htr.mem_of_mem hpz (ZFSet.mem_pair.mpr (.inl rfl)))
        (ZFSet.mem_singleton.mpr rfl)
      have hpM' : p ∈ M := htr.mem_of_mem (htr.mem_of_mem hpz (ZFSet.mem_pair.mpr (.inr rfl)))
        (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
      exact ⟨⟨q, hqM⟩, ⟨p, hpM'⟩, hEq, fun w hw ↦ hsub hw⟩) <|
    StDef.ex <| StDef.ex <|
      ((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).and <|
      StDef.all ((StDef.of_mem 0 1).imp (StDef.of_mem 0 2))).sep_mem
    htr hZF.satisfiesComprehension (hrud.prod_mem hpM hpM)

/-- The empty condition `∅` belongs to `M.cohenForcingPoset I` in any transitive `ZF`-model class
`M`. -/
theorem empty_mem_cohenForcingPoset {M : ZFClass.{u}} (hZF : M.IsZFModel) (I : ZFSet.{u}) :
    (∅ : ZFSet.{u}) ∈ M.cohenForcingPoset I := by
  rw [mem_cohenForcingPoset_iff]
  refine ⟨fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim, hZF.isRudimentaryClosed.empty_mem,
    ⟨fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim,
      fun _ _ _ hz _ ↦ (ZFSet.notMem_empty _ hz).elim⟩, ?_⟩
  have hdom : (∅ : ZFSet.{u}).dom = ∅ := by
    ext u
    simp [ZFSet.mem_dom_iff]
  rw [hdom]
  exact hZF.isModelFinite_empty

/-- The triple `(M.cohenForcingPoset I, M.cohenForcingLe I, ∅)` forms a forcing preorder in any
transitive `ZF`-model class `M`. -/
theorem isZFForcingPoset_cohenForcing {M : ZFClass.{u}} (hZF : M.IsZFModel) (I : ZFSet.{u}) :
    ZFSet.IsZFForcingPoset (M.cohenForcingPoset I) (M.cohenForcingLe I) ∅ :=
  ⟨empty_mem_cohenForcingPoset hZF I, ZFSet.sep_subset,
    fun _ hp ↦ pair_mem_cohenForcingLe_iff.mpr ⟨hp, hp, Subset.rfl⟩,
    fun _ hr _ _ _ hp hrq hqp ↦ pair_mem_cohenForcingLe_iff.mpr
      ⟨hr, hp, (pair_mem_cohenForcingLe_iff.mp hqp).2.2.trans
        (pair_mem_cohenForcingLe_iff.mp hrq).2.2⟩,
    fun _ hp ↦ pair_mem_cohenForcingLe_iff.mpr
      ⟨hp, empty_mem_cohenForcingPoset hZF I, fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim⟩⟩

/-- At `I = ∅`, the internal Cohen poset `M.cohenForcingPoset ∅` reduces to `{∅}`. -/
theorem cohenForcingPoset_empty {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.cohenForcingPoset ∅ = ({∅} : ZFSet.{u}) := by
  ext p
  rw [ZFSet.mem_singleton]
  refine ⟨fun hp ↦ ?_, fun hEq ↦ hEq ▸ empty_mem_cohenForcingPoset hZF ∅⟩
  have hsub := (mem_cohenForcingPoset_iff.mp hp).1
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  obtain ⟨a, ha, _, _, _⟩ := ZFSet.mem_prod.mp (hsub hz)
  exact (ZFSet.notMem_empty a ha).elim

/-- At `I = ∅`, the internal Cohen order `M.cohenForcingLe ∅` reduces to `{⟨∅, ∅⟩}`. -/
theorem cohenForcingLe_empty {M : ZFClass.{u}} (hZF : M.IsZFModel) :
    M.cohenForcingLe ∅ = {ZFSet.pair ∅ ∅} := by
  ext z
  rw [ZFSet.mem_singleton]
  constructor
  · intro hz
    obtain ⟨hp, q, p, rfl, _⟩ := ZFSet.mem_sep.mp (cohenForcingLe_def M ∅ ▸ hz)
    obtain ⟨hq, hp'⟩ := ZFSet.pair_mem_prod.mp hp
    rw [cohenForcingPoset_empty hZF, ZFSet.mem_singleton] at hq hp'
    rw [hq, hp']
  · rintro rfl
    have h0 := empty_mem_cohenForcingPoset hZF ∅
    exact pair_mem_cohenForcingLe_iff.mpr ⟨h0, h0, Subset.rfl⟩

end CohenForcingPreorder

/-! ### 2. The Cohen Extension and Cohen Model Hypotheses -/

section CohenModelHypothesis

/-- `M.IsCohenExtensionAt κ G` asserts that `M` is a transitive model of $\mathrm{ZFC}$ satisfying
$\mathsf{CH}$ ($(2^{\aleph_0})^M = \omega_1^M$), `κ.toZFSet ∈ M`, and `G` is an `M`-generic filter
for the internal Cohen poset `M.cohenForcingPoset κ.toZFSet` adding `κ` Cohen reals. -/
def IsCohenExtensionAt (M : ZFClass.{u}) (κ : Ordinal.{u}) (G : Set ZFSet.{u}) : Prop :=
  M.IsZFCModel ∧ M.HasModelContinuumEq M.modelOmegaOne ∧ κ.toZFSet ∈ M ∧
    M.IsGenericFilter (M.cohenForcingPoset κ.toZFSet) (M.cohenForcingLe κ.toZFSet) ∅ G

/-- Definitional unfolding of `ZFClass.IsCohenExtensionAt`. -/
theorem isCohenExtensionAt_def (M : ZFClass.{u}) (κ : Ordinal.{u}) (G : Set ZFSet.{u}) :
    M.IsCohenExtensionAt κ G =
      (M.IsZFCModel ∧ M.HasModelContinuumEq M.modelOmegaOne ∧ κ.toZFSet ∈ M ∧
        M.IsGenericFilter (M.cohenForcingPoset κ.toZFSet) (M.cohenForcingLe κ.toZFSet) ∅ G) := by
  rfl

@[simp, grind =]
theorem isCohenExtensionAt_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} {G : Set ZFSet.{u}} :
    M.IsCohenExtensionAt κ G ↔
      M.IsZFCModel ∧ M.HasModelContinuumEq M.modelOmegaOne ∧ κ.toZFSet ∈ M ∧
        M.IsGenericFilter (M.cohenForcingPoset κ.toZFSet) (M.cohenForcingLe κ.toZFSet) ∅ G := by
  rfl

/-- **The Cohen Model Hypothesis** (Cohen 1963; Kunen 1980, *Set Theory*, Ch. VII, §5; Jech 2003,
*Set Theory*, Ch. 15): the ambient set-theoretic universe `Set.univ : ZFClass.{u}` is a generic
extension $M[G]$ obtained from a transitive inner model $M \models \mathrm{ZFC} + \mathsf{CH}$ by
forcing with $\mathrm{Fn}^M((\omega_2)^M, 2)$ to add $(\omega_2)^M$ Cohen reals. -/
def IsCohenModel : Prop :=
  ∃ (M : ZFClass.{u}) (G : Set ZFSet.{u}),
    M.IsCohenExtensionAt M.modelOmegaTwo G ∧ M.genericExtension G = Set.univ

/-- Definitional unfolding of `ZFClass.IsCohenModel`. -/
theorem isCohenModel_def :
    IsCohenModel.{u} =
      (∃ (M : ZFClass.{u}) (G : Set ZFSet.{u}),
        M.IsCohenExtensionAt M.modelOmegaTwo G ∧ M.genericExtension G = Set.univ) := by rfl

@[simp, grind =]
theorem isCohenModel_iff :
    IsCohenModel.{u} ↔
      ∃ (M : ZFClass.{u}) (G : Set ZFSet.{u}),
        M.IsCohenExtensionAt M.modelOmegaTwo G ∧ M.genericExtension G = Set.univ := by rfl

/-- **Countable-model consistency of Cohen extensions**: over any countable transitive model `M`
of $\mathrm{ZFC} + \mathsf{CH}$ and any ordinal `κ` with `κ.toZFSet ∈ M`, Rasiowa--Sikorski yields
an `M`-generic filter `G` such that `M.IsCohenExtensionAt κ G`, `M ⊆ M.genericExtension G`, and
`M.genericExtension G` is a countable transitive model of $\mathrm{ZFC}$. -/
theorem exists_countable_cohenExtension {M : ZFClass.{u}} (hMcnt : M.Countable)
    (hM : M.IsZFCModel) (hCH : M.HasModelContinuumEq M.modelOmegaOne) {κ : Ordinal.{u}}
    (hκM : κ.toZFSet ∈ M) :
    ∃ G : Set ZFSet.{u},
      M.IsCohenExtensionAt κ G ∧ M ⊆ M.genericExtension G ∧
        (M.genericExtension G).Countable ∧ (M.genericExtension G).IsZFCModel := by
  let hZF := hM.isZFModel
  have hP := isZFForcingPoset_cohenForcing hZF κ.toZFSet
  obtain ⟨G, _, hG⟩ :=
    exists_isGenericFilter_of_countable hMcnt hP (empty_mem_cohenForcingPoset hZF κ.toZFSet)
  refine ⟨G, ⟨hM, hCH, hκM, hG⟩,
    stSubs_genericExtension hZF hZF.isRudimentaryClosed.empty_mem hG.2.1,
    countable_genericExtension_of_countable hMcnt G,
    isZFCModel_genericExtension_of_generic hM hP (hZF.cohenForcingPoset_mem hκM)
      (hZF.cohenForcingLe_mem hκM) hZF.isRudimentaryClosed.empty_mem hG⟩

/-- **Trivial $\kappa = 0$ base case under $\mathsf{CH}$**: assuming `Cardinal.ContinuumHypothesis`,
`Set.univ : ZFClass.{u}` forms a `0`-Cohen extension over itself via `{∅}` with
`genericExtension (Set.univ : ZFClass.{u}) {∅} = Set.univ`. -/
theorem isCohenExtensionAt_zero_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    IsCohenExtensionAt (Set.univ : ZFClass.{u}) 0 {∅} ∧
      genericExtension (Set.univ : ZFClass.{u}) {∅} = Set.univ := by
  let U : ZFClass.{u} := Set.univ
  have hUniv : U.IsZFCModel := isZFCModel_univ
  have hZF := hUniv.isZFModel
  have h0Eq : (0 : Ordinal.{u}).toZFSet = ∅ := Ordinal.toZFSet_zero
  have hGen : U.IsGenericFilter
      (U.cohenForcingPoset (0 : Ordinal.{u}).toZFSet)
      (U.cohenForcingLe (0 : Ordinal.{u}).toZFSet) ∅ {∅} := by
    rw [h0Eq, cohenForcingPoset_empty hZF, cohenForcingLe_empty hZF]
    exact isGenericFilter_trivial U
  have hCH_u : Cardinal.continuum.{u} = Cardinal.aleph 1 :=
    Cardinal.continuumHypothesis_iff_continuum_eq_aleph_one.mp hCH
  have hCardEq : Ordinal.omega0.toZFSet.powerset.card =
      ((Cardinal.aleph 1 : Cardinal.{u}).ord).toZFSet.card := by
    rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0, Ordinal.card_toZFSet,
      Cardinal.card_ord, ← Cardinal.continuum]
    exact hCH_u
  have hMkEq : Cardinal.mk ↥Ordinal.omega0.toZFSet.powerset =
      Cardinal.mk ↥((Cardinal.aleph 1 : Cardinal.{u}).ord).toZFSet := by
    rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, hCardEq]
  obtain ⟨e⟩ := Cardinal.eq.mp hMkEq
  let fBij : ZFSet.{u} :=
    (Ordinal.omega0.toZFSet.powerset.prod
      ((Cardinal.aleph 1 : Cardinal.{u}).ord).toZFSet).sep fun z ↦
      ∃ a : ↥Ordinal.omega0.toZFSet.powerset, z = ZFSet.pair a.val (e a).val
  have hfBij : ZFSet.IsZFBijection Ordinal.omega0.toZFSet.powerset
      ((Cardinal.aleph 1 : Cardinal.{u}).ord).toZFSet fBij := by
    refine ⟨⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · refine ⟨(e ⟨a, ha⟩).val, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨ha, (e ⟨a, ha⟩).property⟩, ⟨a, ha⟩, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, a', hp⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨hEq, hyEq⟩ := ZFSet.pair_injective hp
      have haEq : (⟨a, ha⟩ : ↥Ordinal.omega0.toZFSet.powerset) = a' := Subtype.ext hEq
      exact hyEq.trans (congrArg (fun x ↦ (e x).val) haEq.symm)
    · obtain ⟨_, a₁', hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, a₂', hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, hb1⟩ := ZFSet.pair_injective hp1
      obtain ⟨rfl, hb2⟩ := ZFSet.pair_injective hp2
      exact congrArg Subtype.val (e.injective (Subtype.ext (hb1.symm.trans hb2)))
    · let a := e.symm ⟨b, hb⟩
      refine ⟨a.val, a.property, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨a.property, hb⟩, a,
          ?_⟩⟩
      simp [a]
  have hModCH : U.HasModelContinuumEq U.modelOmegaOne := by
    rw [show U.modelOmegaOne = ((Cardinal.aleph 1 : Cardinal.{u}).ord) from modelOmegaOne_univ,
      hasModelContinuumEq_iff]
    exact ⟨hZF.modelOmegaOne_spec.2.1 |> fun h ↦ by
        simpa [show U.modelOmegaOne = ((Cardinal.aleph 1 : Cardinal.{u}).ord) from
          modelOmegaOne_univ] using h,
      Ordinal.omega0.toZFSet.powerset, trivial,
      fun z ↦ ⟨fun hz ↦ ⟨trivial, ZFSet.mem_powerset.mp hz⟩,
        fun ⟨_, hz⟩ ↦ ZFSet.mem_powerset.mpr hz⟩,
      trivial, trivial, fBij, trivial, hfBij⟩
  exact ⟨⟨hUniv, hModCH, trivial, hGen⟩, genericExtension_univ_eq (Set.mem_singleton ∅)⟩

/-- **Sharpness witness**: the empty set `G = ∅` never forms a Cohen extension filter over any
class `M` and ordinal `κ`. -/
theorem not_isCohenExtensionAt_empty_filter (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    ¬ M.IsCohenExtensionAt κ ∅ :=
  fun h ↦ not_isGenericFilter_empty M _ _ ∅ h.2.2.2

end CohenModelHypothesis

end ZFClass

end
