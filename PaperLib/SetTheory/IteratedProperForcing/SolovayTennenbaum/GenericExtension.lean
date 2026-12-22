module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingTruth
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelDeltaSystem

/-!
# Generic Extensions as Transitive $\mathrm{ZFC}$-Model Classes and Nice Names

Proof (under standard Lean axioms) of the Fundamental Theorem of Forcing for any transitive
$\mathrm{ZF}$- or $\mathrm{ZFC}$-model class `M : ZFClass.{u}` and any `M`-generic filter `G` for a
forcing preorder `(pSet, leSet, one)` in `M`:

1. **Ground embedding, transitivity, and generic filter membership**:
   `ZFClass.stSubs_genericExtension`, `ZFClass.stTransitiveClass_genericExtension`,
   `ZFClass.gSet_mem_genericExtension`.
2. **$\mathrm{ZF}$ axioms in `M.genericExtension G`**:
   `ZFClass.stSatsComprehension_genericExtensionMod`,
   `ZFClass.stSatsPowerset_genericExtensionMod`,
   `ZFClass.stRudimentaryClosed_genericExtension`,
   `ZFClass.stSatsReplacement_genericExtensionMod`,
   `ZFClass.stZFModel_genericExtension`.
3. **Axiom of Choice in `M.genericExtension G`**:
   `ZFClass.stSatsChoice_genericExtensionMod`, `ZFClass.isZFCModel_genericExtension_of_generic`.
4. **Uniform Nice Name Lemma**:
   `ZFClass.exists_niceName_subset` constructs, purely inside `M`, a nice name `σ ∈ M` on a
   ground set `X ∈ M` whose fibers are antichains in `(pSet, leSet)` and which evaluates to
   `nameVal G ρ` for every `M`-generic `G` with `nameVal G ρ ⊆ X`.

## Main declarations

- `ZFClass.stSubs_genericExtension`, `ZFClass.stTransitiveClass_genericExtension`,
  `ZFClass.gSet_mem_genericExtension`.
- `ZFClass.stZFModel_genericExtension`, `ZFClass.isZFCModel_genericExtension_of_generic`.
- `ZFClass.exists_niceName_subset`.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 1. Ground Embedding, Transitivity, Pair Names, and Generic Filter Set -/

/-- Every ground-model set `x ∈ M` belongs to `M.genericExtension G` via `checkName one x`. -/
theorem stSubs_genericExtension (hZF : M.IsZFModel) {one : ZFSet.{u}} (honeM : one ∈ M)
    {G : Set ZFSet.{u}} (honeG : one ∈ G) : M ⊆ M.genericExtension G := fun x hx ↦
  ⟨ZFSet.checkName one x, hZF.stChckNam_mem honeM hx, ZFSet.nameVal_checkName honeG x⟩

/-- Any generic extension of a transitive class is transitive. -/
theorem stTransitiveClass_genericExtension (hM : M.IsTransitiveClass) (G : Set ZFSet.{u}) :
    (M.genericExtension G).IsTransitiveClass := by
  rintro x ⟨τ, hτM, rfl⟩ y hy
  obtain ⟨σ, _, _, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hy
  exact ⟨σ, pair_left_mem hM (hM.mem_of_mem hτM hσs), rfl⟩

/-- `upairName one σ τ ∈ M` whenever `one, σ, τ ∈ M`. -/
theorem IsRudimentaryClosed.upairName_mem (hrud : M.IsRudimentaryClosed)
    {one σ τ : ZFSet.{u}} (honeM : one ∈ M) (hσM : σ ∈ M) (hτM : τ ∈ M) :
    ZFSet.upairName one σ τ ∈ M :=
  hrud.upair_mem (hrud.pair_mem hσM honeM) (hrud.pair_mem hτM honeM)

/-- `stPairNm one σ τ ∈ M` whenever `one, σ, τ ∈ M`. -/
theorem IsRudimentaryClosed.stPairNm_mem (hrud : M.IsRudimentaryClosed)
    {one σ τ : ZFSet.{u}} (honeM : one ∈ M) (hσM : σ ∈ M) (hτM : τ ∈ M) :
    ZFSet.stPairNm one σ τ ∈ M :=
  hrud.upairName_mem honeM (hrud.upairName_mem honeM hσM hσM) (hrud.upairName_mem honeM hσM hτM)

/-- The canonical unordered-pair name graph `y = upairName one σ τ` is definable over `M`. -/
theorem isDef_isUpairName (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed) :
    M.StDef 4 (fun xs ↦ (xs 3).val = ZFSet.upairName (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨ZFSet.pair (xs 1).val (xs 0).val, hrud.pair_mem (xs 1).property
        (xs 0).property⟩,
      ⟨ZFSet.pair (xs 2).val (xs 0).val, hrud.pair_mem (xs 2).property
          (xs 0).property⟩, ⟨rfl, rfl⟩, h⟩,
      fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ by rw [h, ha, hb, ZFSet.upairName_def]⟩)
    (StDef.ex (StDef.ex ((((isDef_isPair hM).relabel ![3, 2, 1]).and
      ((isDef_isPair hM).relabel ![4, 2, 0])).and ((isDef_isUpair hM).relabel ![1, 0, 5]))))

/-- The canonical ordered-pair name graph `y = stPairNm one σ τ` is definable over `M`. -/
theorem isDef_isPairName (hM : M.IsTransitiveClass) (hrud : M.IsRudimentaryClosed) :
    M.StDef 4 (fun xs ↦ (xs 3).val = ZFSet.stPairNm (xs 0).val (xs 1).val (xs 2).val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun h ↦ ⟨⟨ZFSet.upairName (xs 0).val (xs 1).val (xs 1).val,
        hrud.upairName_mem (xs 0).property (xs 1).property (xs 1).property⟩,
      ⟨ZFSet.upairName (xs 0).val (xs 1).val (xs 2).val,
        hrud.upairName_mem (xs 0).property (xs 1).property (xs 2).property⟩, ⟨rfl, rfl⟩, h⟩,
      fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ by rw [h, ha, hb, ZFSet.pairName_def]⟩)
    (StDef.ex (StDef.ex ((((isDef_isUpairName hM hrud).relabel ![2, 3, 3, 1]).and
      ((isDef_isUpairName hM hrud).relabel ![2, 3, 4, 0])).and
      ((isDef_isUpairName hM hrud).relabel ![2, 1, 0, 5]))))

/-- The generic filter `G` is represented as a set `g ∈ M.genericExtension G`. -/
theorem gSet_mem_genericExtension (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hpM : pSet ∈ M) (honeM : one ∈ M) {G : Set ZFSet.{u}}
    (hG : M.IsGenericFilter pSet leSet one G) :
    ∃ g ∈ M.genericExtension G, ∀ x : ZFSet.{u}, x ∈ g ↔ x ∈ G := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let R : M → M → Prop := fun p z ↦ z.val = ZFSet.pair (ZFSet.checkName one p.val) p.val
  have hRDef : M.StDef 2 (fun xs ↦ R (xs 0) (xs 1)) := by
    have h0 : M.StDef 2 (fun xs ↦
        ∃ c : M, c.val = ZFSet.checkName one (xs 0).val ∧
            (xs 1).val = ZFSet.pair c.val (xs 0).val) :=
      StDef.ex ((((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel ![1, 0]).and
        ((isDef_isPair htr).relabel ![0, 1, 2]))
    exact h0.congr fun xs ↦
      ⟨fun h ↦ ⟨⟨ZFSet.checkName one (xs 0).val, hZF.stChckNam_mem honeM (xs 0).property⟩, rfl, h⟩,
       fun ⟨c, hc, hz⟩ ↦ hz.trans (by rw [hc])⟩
  have huniq : ∀ p : M, p.val ∈ pSet → ∃! z : M, R p z := fun p _ ↦
    ⟨⟨ZFSet.pair (ZFSet.checkName one p.val) p.val,
      hrud.pair_mem (hZF.stChckNam_mem honeM p.property) p.property⟩, rfl, fun _ hz ↦ Subtype.ext
          hz⟩
  obtain ⟨gName, hgNameM, hgName⟩ := hRDef.replacement hZF.satisfiesReplacement hpM huniq
  refine ⟨ZFSet.nameVal G gName, ⟨gName, hgNameM, rfl⟩, fun x ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨_, q, _, hEq⟩ := (hgName _).mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rwa [ZFSet.nameVal_checkName hG.2.1]
  · intro hxG
    have hxP := hG.1 x hxG
    have hxM := htr.mem_of_mem hpM hxP
    have hpairM := hrud.pair_mem (hZF.stChckNam_mem honeM hxM) hxM
    exact ⟨ZFSet.checkName one x, x, hxG,
      (hgName _).mpr ⟨hpairM, ⟨x, hxM⟩, hxP, rfl⟩, ZFSet.nameVal_checkName hG.2.1 x⟩

/-! ### 2. `ZF` Axioms in `M.genericExtension G` -/

/-- Relativized Comprehension holds in `M.genericExtension G`. -/
theorem stSatsComprehension_genericExtensionMod (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesComprehension := by
  classical
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  rw [satisfiesComprehension_iff_boundedFormula]
  intro x hxM φ
  obtain ⟨τ, hτM, rfl⟩ := hxM
  let v : M.genericExtension G → M :=
      fun a ↦ ⟨Classical.choose a.property, (Classical.choose_spec a.property).1⟩
  have hv : ∀ a : M.genericExtension G, ZFSet.nameVal G (v a).val = a.val :=
    fun a ↦ (Classical.choose_spec a.property).2
  have hdomM : τ.dom ∈ M := hZF.stDmMem hτM
  let Q : ZFSet.{u} → Prop := fun z ↦
    ∃ π r : M, z = ZFSet.pair π.val r.val ∧ π.val ∈ τ.dom ∧ r.val ∈ pSet ∧
      ZFSet.StFrcsMem pSet leSet r.val π.val τ ∧ M.StFrcs pSet leSet v φ r.val ![π]
  have hFDef : M.StDef 2 (fun ys ↦ M.StFrcs pSet leSet v φ (ys 0).val ![ys 1]) :=
    (((isDef_forces hZF φ v).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun ys ↦ by
      have hvec : (fun i : Fin 1 ↦
          Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ ys) ⟨i.val + 3, by omega⟩) =
          ![ys 1] := by
        funext i; fin_cases i; rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hvec]
  have hFmDef : M.StDef 2 (fun ys ↦ ZFSet.StFrcsMem pSet leSet (ys 0).val (ys 1).val τ) :=
    ((((isDef_forcesMem hZF).relabel (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)).fix ⟨pSet, hpM⟩).fix
      ⟨leSet, hleM⟩).fix ⟨τ, hτM⟩
  have hQDef : M.StDef 1 (fun xs ↦ Q (xs 0).val) :=
    StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and
      ((StDef.of_mem_const 1 ⟨τ.dom, hdomM⟩).and ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and
        ((hFmDef.relabel ![0, 1]).and (hFDef.relabel ![0, 1]))))))
  let σ : ZFSet.{u} := (τ.dom.prod pSet).sep Q
  have hσM : σ ∈ M := hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem hdomM hpM)
  refine ⟨σ, hσM, ZFSet.ext fun z ↦ ?_⟩
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sep]
  constructor
  · rintro ⟨π, r, hrG, hmem, rfl⟩
    obtain ⟨_, π', r', hEq, _, _, hfm, hF⟩ := ZFSet.mem_sep.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hzx : ZFSet.nameVal G π'.val ∈ ZFSet.nameVal G τ :=
      (forcesMem_truth_iff hZF hP hpM hleM hG π'.property hτM).mpr ⟨r'.val, hrG, hfm⟩
    have hzM : ZFSet.nameVal G π'.val ∈ M.genericExtension G := ⟨π'.val, π'.property, rfl⟩
    refine ⟨hzx, hzM, (forces_truth_iff_of_val hZF hP hpM hleM hG φ hv
      (xs := ![π']) (xsG := ![⟨ZFSet.nameVal G π'.val, hzM⟩])
      (fun i ↦ by fin_cases i; rfl)).mpr ⟨r'.val, hrG, hF⟩⟩
  · rintro ⟨hzx, hzM, hφ⟩
    obtain ⟨π, s, hsG, hπs, hπz⟩ := ZFSet.mem_nameVal_iff.mp hzx
    have hπdom : π ∈ τ.dom := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
    have hπM : π ∈ M := htr.mem_of_mem hdomM hπdom
    obtain ⟨p₁, hp₁G, hfm⟩ :=
      (forcesMem_truth_iff hZF hP hpM hleM hG hπM hτM).mp (hπz.symm ▸ hzx)
    obtain ⟨p₂, hp₂G, hF⟩ :=
      (forces_truth_iff_of_val hZF hP hpM hleM hG φ hv
        (xs := ![⟨π, hπM⟩]) (xsG := ![⟨z, hzM⟩])
        (fun i ↦ by fin_cases i; exact hπz)).mp hφ
    obtain ⟨r, hrG, hrp₁, hrp₂⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    have hrP := hG.1 r hrG
    have hrM := htr.mem_of_mem hpM hrP
    refine ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπdom, hrP⟩,
      ⟨π, hπM⟩, ⟨r, hrM⟩, rfl, hπdom, hrP,
      hfm.mono hP hrP hrp₁, hF.mono hP hrP hrp₂⟩, hπz⟩

/-- Relativized Power Set holds in `M.genericExtension G`. -/
theorem stSatsPowerset_genericExtensionMod (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesPowerset := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hcompG := stSatsComprehension_genericExtensionMod hZF hP hpM hleM hG
  have htrG := stTransitiveClass_genericExtension htr G
  intro x hxM
  obtain ⟨τ, hτM, rfl⟩ := hxM
  let A : ZFSet.{u} := τ.dom
  have hAM : A ∈ M := hZF.stDmMem hτM
  let PName : ZFSet.{u} := (M.powersetIn (A.prod pSet)).prod {one}
  have hPNameM : PName ∈ M :=
    hrud.prod_mem (hZF.powersetIn_mem (hrud.prod_mem hAM hpM)) (hrud.singleton_mem honeM)
  let supP : ZFSet.{u} := ZFSet.nameVal G PName
  have hsupPM : supP ∈ M.genericExtension G := ⟨PName, hPNameM, rfl⟩
  let φsub : Language.set.BoundedFormula (M.genericExtension G) 1 :=
    BoundedFormula.all
      ((Term.var (.inr 1)).bdMem (Term.var (.inr 0)) ⟹
        (Term.var (.inr 1)).bdMem (Term.var (.inl ⟨ZFSet.nameVal G τ, ⟨τ, hτM, rfl⟩⟩)))
  have hsepM := hcompG.sep_boundedFormula_mem hsupPM φsub
  have hEq : (ZFSet.nameVal G τ).powerset.sep (· ∈ M.genericExtension G) =
      supP.sep (fun z ↦ ∃ hz : z ∈ M.genericExtension G, φsub.Realize id ![⟨z, hz⟩]) := by
    ext y
    simp only [ZFSet.mem_sep, ZFSet.mem_powerset]
    constructor
    · rintro ⟨hyx, ⟨ρ, hρM, rfl⟩⟩
      let Q : ZFSet.{u} → Prop := fun z ↦
        ∃ π r : M, z = ZFSet.pair π.val r.val ∧ π.val ∈ A ∧ r.val ∈ pSet ∧
          ZFSet.StFrcsMem pSet leSet r.val π.val ρ
      have hFmDef : M.StDef 2 (fun ys ↦ ZFSet.StFrcsMem pSet leSet (ys 0).val (ys 1).val ρ) :=
        ((((isDef_forcesMem hZF).relabel (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)).fix ⟨pSet, hpM⟩).fix
          ⟨leSet, hleM⟩).fix ⟨ρ, hρM⟩
      have hQDef : M.StDef 1 (fun xs ↦ Q (xs 0).val) :=
        StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and
          ((StDef.of_mem_const 1 ⟨A, hAM⟩).and ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and
            (hFmDef.relabel ![0, 1])))))
      let σ : ZFSet.{u} := (A.prod pSet).sep Q
      have hσM : σ ∈ M := hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem hAM hpM)
      have hvalσ : ZFSet.nameVal G σ = ZFSet.nameVal G ρ := by
        ext z
        rw [ZFSet.mem_nameVal_iff]
        constructor
        · rintro ⟨π, r, hrG, hmem, rfl⟩
          obtain ⟨_, π', r', hEq, _, _, hfm⟩ := ZFSet.mem_sep.mp hmem
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact (forcesMem_truth_iff hZF hP hpM hleM hG π'.property hρM).mpr ⟨r'.val, hrG, hfm⟩
        · intro hzρ
          obtain ⟨π, s, _, hπs, hπz⟩ := ZFSet.mem_nameVal_iff.mp (hyx hzρ)
          have hπA : π ∈ A := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
          have hπM : π ∈ M := htr.mem_of_mem hAM hπA
          obtain ⟨r, hrG, hfm⟩ :=
            (forcesMem_truth_iff hZF hP hpM hleM hG hπM hρM).mp (hπz.symm ▸ hzρ)
          have hrP := hG.1 r hrG
          refine ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπA, hrP⟩,
            ⟨π, hπM⟩, ⟨r, htr.mem_of_mem hpM hrP⟩, rfl, hπA, hrP, hfm⟩, hπz⟩
      have hySup : ZFSet.nameVal G ρ ∈ supP :=
        ZFSet.mem_nameVal_iff.mpr ⟨σ, one, hG.2.1,
          ZFSet.pair_mem_prod.mpr ⟨mem_powersetIn_iff.mpr ⟨ZFSet.sep_subset, hσM⟩,
            ZFSet.mem_singleton.mpr rfl⟩, hvalσ⟩
      refine ⟨hySup, ⟨ρ, hρM, rfl⟩, ?_⟩
      simp only [φsub, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero]
      exact fun w hw ↦ hyx hw
    · rintro ⟨_, hyG, hφ⟩
      simp only [φsub, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        Term.realize_bdMem, relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero] at hφ
      exact ⟨fun w hw ↦ hφ ⟨w, htrG.mem_of_mem hyG hw⟩ hw, hyG⟩
  exact hEq ▸ hsepM

/-- `M.genericExtension G` is rudimentarily closed. -/
theorem stRudimentaryClosed_genericExtension (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsRudimentaryClosed := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hsub := stSubs_genericExtension hZF honeM hG.2.1
  have htrG := stTransitiveClass_genericExtension htr G
  have hcompG := stSatsComprehension_genericExtensionMod hZF hP hpM hleM hG
  have hpowG := stSatsPowerset_genericExtensionMod hZF hP hpM hleM honeM hG
  have hupairG : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      ({x, y} : ZFSet.{u}) ∈ M.genericExtension G := by
    rintro x y ⟨σ, hσM, rfl⟩ ⟨τ, hτM, rfl⟩
    exact ⟨ZFSet.upairName one σ τ, hrud.upairName_mem honeM hσM hτM,
      ZFSet.nameVal_upairName hG.2.1⟩
  have hsUnionG : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M.genericExtension G →
      x.sUnion ∈ M.genericExtension G := by
    rintro x ⟨τ, hτM, rfl⟩
    let tc : ZFSet.{u} := τ.transitiveClosure
    have htcM : tc ∈ M := hZF.stTransitiveClsre_mem hτM
    have htcTr : tc.IsTransitive := ZFSet.isTransitive_transitiveClosure τ
    let Q : ZFSet.{u} → Prop := fun z ↦
      ∃ π r σ s u : M, z = ZFSet.pair π.val r.val ∧ ZFSet.pair σ.val s.val ∈ τ ∧
        ZFSet.pair π.val u.val ∈ σ.val ∧ r.val ∈ pSet ∧ s.val ∈ pSet ∧ u.val ∈ pSet ∧
        ZFSet.pair r.val s.val ∈ leSet ∧ ZFSet.pair r.val u.val ∈ leSet
    have hQDef : M.StDef 1 (fun xs ↦ Q (xs 0).val) :=
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (
        ((isDef_isPair htr).relabel ![4, 3, 5]).and <|
        (stDef_pairMem_const htr ⟨τ, hτM⟩ 2 1).and <|
        ((isDef_pairMem htr).relabel ![4, 0, 2]).and <|
        (StDef.of_mem_const 3 ⟨pSet, hpM⟩).and <|
        (StDef.of_mem_const 1 ⟨pSet, hpM⟩).and <|
        (StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        (stDef_pairMem_const htr ⟨leSet, hleM⟩ 3 1).and
        (stDef_pairMem_const htr ⟨leSet, hleM⟩ 3 0))))))
    let suName : ZFSet.{u} := (tc.prod pSet).sep Q
    have hsuNameM : suName ∈ M :=
      hQDef.sep_mem htr hZF.satisfiesComprehension (hrud.prod_mem htcM hpM)
    refine ⟨suName, hsuNameM, ZFSet.ext fun z ↦ ?_⟩
    rw [ZFSet.mem_nameVal_iff, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨π, r, hrG, hmem, rfl⟩
      obtain ⟨_, π', r', σ, s, u, hEq, hσs, hπu, _, hsP, huP, hrs, hru⟩ := ZFSet.mem_sep.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hsG : s.val ∈ G := hG.2.2.1 r'.val hrG s.val hsP hrs
      have huG : u.val ∈ G := hG.2.2.1 r'.val hrG u.val huP hru
      exact ⟨ZFSet.nameVal G σ.val, ZFSet.mem_nameVal_iff.mpr ⟨σ.val, s.val, hsG, hσs, rfl⟩,
        ZFSet.mem_nameVal_iff.mpr ⟨π'.val, u.val, huG, hπu, rfl⟩⟩
    · rintro ⟨y, hyx, hzy⟩
      obtain ⟨σ, s, hsG, hσs, rfl⟩ := ZFSet.mem_nameVal_iff.mp hyx
      obtain ⟨π, u, huG, hπu, rfl⟩ := ZFSet.mem_nameVal_iff.mp hzy
      obtain ⟨r, hrG, hrs, hru⟩ := hG.2.2.2.1 s hsG u huG
      have hσtc : σ ∈ tc :=
        htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
          htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
            (ZFSet.mem_transitiveClosure_of_mem hσs)
      have hπtc : π ∈ tc :=
        htcTr.mem_trans (ZFSet.mem_singleton.mpr rfl) <|
          htcTr.mem_trans (by rw [ZFSet.pair]; exact ZFSet.mem_insert _ _)
            (htcTr.mem_trans hπu hσtc)
      have hrP := hG.1 r hrG
      have hsP := hG.1 s hsG
      have huP := hG.1 u huG
      refine ⟨π, r, hrG, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπtc, hrP⟩,
        ⟨π, htr.mem_of_mem htcM hπtc⟩, ⟨r, htr.mem_of_mem hpM hrP⟩,
        ⟨σ, htr.mem_of_mem htcM hσtc⟩, ⟨s, htr.mem_of_mem hpM hsP⟩,
        ⟨u, htr.mem_of_mem hpM huP⟩, rfl, hσs, hπu, hrP, hsP, huP, hrs, hru⟩, rfl⟩
  have hsdiffG : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      x \ y ∈ M.genericExtension G := fun x y hxM hyM ↦ by
    let φ : Language.set.BoundedFormula (M.genericExtension G) 1 :=
      ∼((Term.var (.inr 0)).bdMem (Term.var (.inl ⟨y, hyM⟩)))
    have hsep := hcompG.sep_boundedFormula_mem hxM φ
    have hEq : x \ y =
        x.sep (fun z ↦ ∃ hz : z ∈ M.genericExtension G, φ.Realize id ![⟨z, hz⟩]) := by
      ext z
      simp only [ZFSet.mem_sdiff, ZFSet.mem_sep, φ, BoundedFormula.realize_not,
        Term.realize_bdMem, relMap_memSymb, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero]
      exact ⟨fun ⟨hzx, hzy⟩ ↦ ⟨hzx, htrG.mem_of_mem hxM hzx, hzy⟩,
        fun ⟨hzx, _, hzy⟩ ↦ ⟨hzx, hzy⟩⟩
    exact hEq ▸ hsep
  have hprodG : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M.genericExtension G → y ∈ M.genericExtension G →
      x.prod y ∈ M.genericExtension G := fun x y hxM hyM ↦ by
    have hunionM : x ∪ y ∈ M.genericExtension G := by
      rw [← ZFSet.sUnion_pair]; exact hsUnionG (hupairG hxM hyM)
    let P1 : ZFSet.{u} := (x ∪ y).powerset.sep (· ∈ M.genericExtension G)
    have hP1M : P1 ∈ M.genericExtension G := hpowG (x ∪ y) hunionM
    let P2 : ZFSet.{u} := P1.powerset.sep (· ∈ M.genericExtension G)
    have hP2M : P2 ∈ M.genericExtension G := hpowG P1 hP1M
    have hDefProd : (M.genericExtension G).StDef 1 (fun xs ↦
        ∃ a b : M.genericExtension G, a.val ∈ x ∧ b.val ∈ y ∧
            (xs 0).val = ZFSet.pair a.val b.val) :=
      StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨x, hxM⟩).and
        ((StDef.of_mem_const 0 ⟨y, hyM⟩).and ((isDef_isPair htrG).relabel ![1, 0, 2]))))
    have hsep := hDefProd.sep_mem
      (P := fun z ↦ ∃ a b : M.genericExtension G, a.val ∈ x ∧ b.val ∈ y ∧
          z = ZFSet.pair a.val b.val)
      htrG hcompG hP2M
    have hEq : x.prod y = P2.sep (fun z ↦
        ∃ a b : M.genericExtension G, a.val ∈ x ∧ b.val ∈ y ∧ z = ZFSet.pair a.val b.val) := by
      ext z
      rw [ZFSet.mem_prod, ZFSet.mem_sep]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        have haG := htrG.mem_of_mem hxM ha
        have hbG := htrG.mem_of_mem hyM hb
        have hsaG : ({a} : ZFSet.{u}) ∈ M.genericExtension G := by
          have hEq1 : ({a, a} : ZFSet.{u}) = {a} := by ext w; simp
          exact hEq1 ▸ hupairG haG haG
        have habG : ({a, b} : ZFSet.{u}) ∈ M.genericExtension G := hupairG haG hbG
        have hpairG : ZFSet.pair a b ∈ M.genericExtension G := by
          rw [ZFSet.pair]; exact hupairG hsaG habG
        have hsaP1 : ({a} : ZFSet.{u}) ∈ P1 :=
          ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦
            ZFSet.mem_union.mpr (.inl ((ZFSet.mem_singleton.mp hw) ▸ ha)), hsaG⟩
        have habP1 : ({a, b} : ZFSet.{u}) ∈ P1 :=
          ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ by
            rcases ZFSet.mem_insert_iff.mp hw with rfl | hw
            · exact ZFSet.mem_union.mpr (.inl ha)
            · exact ZFSet.mem_union.mpr (.inr ((ZFSet.mem_singleton.mp hw) ▸ hb)), habG⟩
        have hpP2 : ZFSet.pair a b ∈ P2 :=
          ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ by
            rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
            exact hw.elim (· ▸ hsaP1) (· ▸ habP1), hpairG⟩
        exact ⟨hpP2, ⟨a, haG⟩, ⟨b, hbG⟩, ha, hb, rfl⟩
      · rintro ⟨_, a, b, ha, hb, rfl⟩
        exact ⟨a.val, ha, b.val, hb, rfl⟩
    exact hEq ▸ hsep
  exact ⟨hsub hrud.empty_mem, hsub hrud.omega_mem, hupairG, hsUnionG, hsdiffG, hprodG⟩

/-- Relativized Replacement holds in `M.genericExtension G`. -/
theorem stSatsReplacement_genericExtensionMod (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesReplacement := by
  classical
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have htrG := stTransitiveClass_genericExtension htr G
  have hcompG := stSatsComprehension_genericExtensionMod hZF hP hpM hleM hG
  rw [satisfiesReplacement_iff_boundedFormula]
  intro x hxM ψ huniq
  obtain ⟨τ, hτM, rfl⟩ := hxM
  let v : M.genericExtension G → M :=
      fun a ↦ ⟨Classical.choose a.property, (Classical.choose_spec a.property).1⟩
  have hv : ∀ a : M.genericExtension G, ZFSet.nameVal G (v a).val = a.val :=
    fun a ↦ (Classical.choose_spec a.property).2
  have hdomM : τ.dom ∈ M := hZF.stDmMem hτM
  have hFDef : M.StDef 3 (fun ys ↦ M.StFrcs pSet leSet v ψ (ys 0).val ![ys 1, ys 2]) :=
    (((isDef_forces hZF ψ v).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).congr fun ys ↦ by
      have hvec : (fun i : Fin 2 ↦
          Matrix.vecCons ⟨pSet, hpM⟩ (Matrix.vecCons ⟨leSet, hleM⟩ ys) ⟨i.val + 3, by omega⟩) =
          ![ys 1, ys 2] := by
        funext i; fin_cases i <;> rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hvec]
  let Rel : M → M → Prop := fun z η ↦
    ∃ π p : M, z.val = ZFSet.pair π.val p.val ∧ M.StFrcs pSet leSet v ψ p.val ![π, η]
  have hRelDef : M.StDef 2 (fun xs ↦ Rel (xs 0) (xs 1)) :=
    StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and (hFDef.relabel ![0, 1, 3])))
  let A : ZFSet.{u} := (τ.dom.prod pSet).sep (fun z ↦ ∃ hz : z ∈ M, ∃ η : M, Rel ⟨z, hz⟩ η)
  have hADef : M.StDef 1 (fun xs ↦ ∃ η : M, Rel (xs 0) η) :=
    StDef.ex (hRelDef.relabel ![1, 0])
  have hAM : A ∈ M := by
    have hEq : A = (τ.dom.prod pSet).sep (fun z ↦
        ∃ π p η : M, z = ZFSet.pair π.val p.val ∧ M.StFrcs pSet leSet v ψ p.val ![π, η]) := by
      ext z; simp only [A, ZFSet.mem_sep]
      exact and_congr_right fun hz ↦
        ⟨fun ⟨_, η, π, p, h1, h2⟩ ↦ ⟨π, p, η, h1, h2⟩,
         fun ⟨π, p, η, h1, h2⟩ ↦ ⟨htr.mem_of_mem (hrud.prod_mem hdomM hpM) hz, η, π, p, h1, h2⟩⟩
    rw [hEq]
    exact (hADef.congr fun xs ↦
      ⟨fun ⟨π, p, η, h1, h2⟩ ↦ ⟨η, π, p, h1, h2⟩,
       fun ⟨η, π, p, h1, h2⟩ ↦ ⟨π, p, η, h1, h2⟩⟩).sep_mem htr hZF.satisfiesComprehension
      (hrud.prod_mem hdomM hpM)
  have htot : ∀ z : M, z.val ∈ A → ∃ η : M, Rel z η := fun z hz ↦
    let ⟨_, _, η, h⟩ := ZFSet.mem_sep.mp hz; ⟨η, h⟩
  obtain ⟨B, hBM, hB⟩ := hZF.collection hAM hRelDef htot
  let YName : ZFSet.{u} := B.prod {one}
  have hYNameM : YName ∈ M := hrud.prod_mem hBM (hrud.singleton_mem honeM)
  let supY : ZFSet.{u} := ZFSet.nameVal G YName
  have hsupYM : supY ∈ M.genericExtension G := ⟨YName, hYNameM, rfl⟩
  have hψDef : (M.genericExtension G).StDef 2 (fun xs ↦ ψ.Realize id xs) :=
    ⟨ψ.toFormula, fun xs ↦ by
      rw [BoundedFormula.realize_toFormula]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]⟩
  have hImgDef : (M.genericExtension G).StDef 1 (fun xs ↦
      ∃ hz : (xs 0).val ∈ M.genericExtension G,
        ∃ a : M.genericExtension G, a.val ∈ ZFSet.nameVal G τ ∧
            ψ.Realize id ![a, ⟨(xs 0).val, hz⟩]) :=
    (StDef.ex ((StDef.of_mem_const (M := M.genericExtension G) 0
      ⟨ZFSet.nameVal G τ, ⟨τ, hτM, rfl⟩⟩).and (hψDef.relabel ![0, 1]))).congr fun xs ↦
      ⟨fun ⟨_, a, ha, hψ⟩ ↦ ⟨a, ha, by convert hψ using 2; funext i; fin_cases i <;> rfl⟩,
       fun ⟨a, ha, hψ⟩ ↦ ⟨(xs 0).property, a, ha, by convert hψ using 2; funext i; fin_cases i <;>
           rfl⟩⟩
  have hImgM := hImgDef.sep_mem
    (P := fun z ↦ ∃ hz : z ∈ M.genericExtension G,
      ∃ a : M.genericExtension G, a.val ∈ ZFSet.nameVal G τ ∧ ψ.Realize id ![a, ⟨z, hz⟩])
    htrG hcompG hsupYM
  refine ⟨_, hImgM, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]
  constructor
  · exact And.right
  · rintro ⟨hzG, a, ha, hψ⟩
    obtain ⟨π, s, _, hπs, hπa⟩ := ZFSet.mem_nameVal_iff.mp ha
    have hπdom : π ∈ τ.dom := ZFSet.mem_dom_iff.mpr ⟨s, hπs⟩
    have hπM : π ∈ M := htr.mem_of_mem hdomM hπdom
    have hηEx : z ∈ M.genericExtension G := hzG
    obtain ⟨η₀, hη₀M, hη₀z⟩ := hηEx
    obtain ⟨p, hpG, hF⟩ :=
      (forces_truth_iff_of_val hZF hP hpM hleM hG ψ hv
        (xs := ![⟨π, hπM⟩, ⟨η₀, hη₀M⟩]) (xsG := ![a, ⟨z, hzG⟩])
        (Fin.cases hπa fun j ↦ by fin_cases j; exact hη₀z)).mp hψ
    have hpP := hG.1 p hpG
    have hpMem := htr.mem_of_mem hpM hpP
    have hpairM := hrud.pair_mem hπM hpMem
    have hpairA : ZFSet.pair π p ∈ A :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hπdom, hpP⟩,
        hpairM, ⟨η₀, hη₀M⟩, ⟨π, hπM⟩, ⟨p, hpMem⟩, rfl, hF⟩
    obtain ⟨η, hηB, π', p', hEq, hF'⟩ := hB ⟨ZFSet.pair π p, hpairM⟩ hpairA
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hηG : ZFSet.nameVal G η.val ∈ M.genericExtension G := ⟨η.val, η.property, rfl⟩
    have hψ' : ψ.Realize id ![a, ⟨ZFSet.nameVal G η.val, hηG⟩] :=
      (forces_truth_iff_of_val hZF hP hpM hleM hG ψ hv
        (xs := ![π', η]) (xsG := ![a, ⟨ZFSet.nameVal G η.val, hηG⟩])
        (Fin.cases hπa fun j ↦ by fin_cases j; rfl)).mpr ⟨p'.val, hpG, hF'⟩
    have hzEq : ZFSet.nameVal G η.val = z :=
      congrArg Subtype.val ((huniq a ha).unique hψ' hψ)
    have hzSup : z ∈ supY := ZFSet.mem_nameVal_iff.mpr ⟨η.val, one, hG.2.1,
      ZFSet.pair_mem_prod.mpr ⟨hηB, ZFSet.mem_singleton.mpr rfl⟩, hzEq⟩
    exact ⟨hzSup, hzG, a, ha, hψ⟩

/-- Any generic extension `M.genericExtension G` of a transitive `ZF`-model class `M` is a
transitive `ZF`-model class. -/
theorem stZFModel_genericExtension (hZF : M.IsZFModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFModel :=
  ⟨stTransitiveClass_genericExtension hZF.isTransitiveClass G,
   stRudimentaryClosed_genericExtension hZF hP hpM hleM honeM hG,
   stSatsPowerset_genericExtensionMod hZF hP hpM hleM honeM hG,
   stSatsComprehension_genericExtensionMod hZF hP hpM hleM hG,
   stSatsReplacement_genericExtensionMod hZF hP hpM hleM honeM hG⟩

/-! ### 3. Axiom of Choice in `M.genericExtension G` -/

/-- The Axiom of Choice holds in `M.genericExtension G` whenever `M` is a transitive `ZFC`-model
class. -/
theorem stSatsChoice_genericExtensionMod (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).SatisfiesChoice := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  have hZFG := stZFModel_genericExtension hZF hP hpM hleM honeM hG
  have htrG := hZFG.isTransitiveClass
  have hrudG := hZFG.isRudimentaryClosed
  have hsub := stSubs_genericExtension hZF honeM hG.2.1
  intro x hxM hne
  have hSM : x.sUnion ∈ M.genericExtension G := hrudG.sUnion_mem hxM
  obtain ⟨σ, hσM, hσS⟩ := hSM
  let D : ZFSet.{u} := σ.dom
  have hDM : D ∈ M := hZF.stDmMem hσM
  obtain ⟨α, hαM, e, heM, he⟩ := hM.exists_wellOrder hDM
  let R : M → M → Prop := fun β z ↦
    ∃ d : M, ZFSet.pair β.val d.val ∈ e ∧
      z.val = ZFSet.pair (ZFSet.stPairNm one (ZFSet.checkName one β.val) d.val) one
  have hRDef : M.StDef 2 (fun xs ↦ R (xs 0) (xs 1)) := by
    have h0 : M.StDef 2 (fun xs ↦
        ∃ d c p : M, ZFSet.pair (xs 0).val d.val ∈ e ∧ c.val = ZFSet.checkName one (xs 0).val ∧
          p.val = ZFSet.stPairNm one c.val d.val ∧ (xs 1).val = ZFSet.pair p.val one) :=
      StDef.ex (StDef.ex (StDef.ex (
        (stDef_pairMem_const htr ⟨e, heM⟩ 3 2).and <|
        (((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel ![3, 1]).and <|
        (((isDef_isPairName htr hrud).fix ⟨one, honeM⟩).relabel ![1, 2, 0]).and
        ((((isDef_isPair htr).relabel (![1, 0, 2] : Fin 3 → Fin 3)).fix ⟨one, honeM⟩).relabel
          ![0, 4]))))
    exact h0.congr fun xs ↦
      ⟨fun ⟨d, hd, hz⟩ ↦ ⟨d, ⟨ZFSet.checkName one (xs 0).val, hZF.stChckNam_mem honeM
          (xs 0).property⟩,
        ⟨ZFSet.stPairNm one (ZFSet.checkName one (xs 0).val) d.val,
          hrud.stPairNm_mem honeM (hZF.stChckNam_mem honeM
              (xs 0).property) d.property⟩, hd, rfl, rfl, hz⟩,
       fun ⟨d, c, p, hd, hc, hp, hz⟩ ↦ ⟨d, hd, hz.trans (by rw [hp, hc])⟩⟩
  have huniq : ∀ β : M, β.val ∈ α.toZFSet → ∃! z : M, R β z := fun β hβ ↦ by
    obtain ⟨d, hd, hdU⟩ := he.1.2 β.val hβ
    have hdM : d ∈ M := pair_right_mem htr (htr.mem_of_mem heM hd)
    refine ⟨⟨ZFSet.pair (ZFSet.stPairNm one (ZFSet.checkName one β.val) d) one,
      hrud.pair_mem (hrud.stPairNm_mem honeM (hZF.stChckNam_mem honeM β.property) hdM) honeM⟩,
      ⟨⟨d, hdM⟩, hd, rfl⟩, fun z ⟨d', hd', hz⟩ ↦ Subtype.ext ?_⟩
    rw [hz, hdU d'.val hd']
  obtain ⟨gName, hgNameM, hgName⟩ := hRDef.replacement hZF.satisfiesReplacement hαM huniq
  let g : ZFSet.{u} := ZFSet.nameVal G gName
  have hgM : g ∈ M.genericExtension G := ⟨gName, hgNameM, rfl⟩
  have hg_iff : ∀ u v : ZFSet.{u}, ZFSet.pair u v ∈ g ↔
      u ∈ α.toZFSet ∧ ∃ d, ZFSet.pair u d ∈ e ∧ ZFSet.nameVal G d = v := by
    intro u v
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨π, p, _, hmem, hval⟩
      obtain ⟨_, β, hβ, d, hd, hEq⟩ := (hgName _).mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rw [ZFSet.stNmVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1] at hval
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hval
      exact ⟨hβ, d.val, hd, rfl⟩
    · rintro ⟨hu, d, hd, rfl⟩
      have huM := htr.mem_of_mem hαM hu
      have hdM := pair_right_mem htr (htr.mem_of_mem heM hd)
      have hzM := hrud.pair_mem (hrud.stPairNm_mem honeM (hZF.stChckNam_mem honeM huM) hdM) honeM
      refine ⟨ZFSet.stPairNm one (ZFSet.checkName one u) d, one, hG.2.1,
        (hgName _).mpr ⟨hzM, ⟨u, huM⟩, hu, ⟨d, hdM⟩, hd, rfl⟩, ?_⟩
      rw [ZFSet.stNmVal_pairName hG.2.1, ZFSet.nameVal_checkName hG.2.1]
  let Q : ZFSet.{u} → Prop := fun p ↦
    ∃ a y β : M.genericExtension G, p = ZFSet.pair a.val y.val ∧ a.val ∈ x ∧ y.val ∈ a.val ∧
      β.val ∈ α.toZFSet ∧ ZFSet.pair β.val y.val ∈ g ∧
      ∀ γ z : M.genericExtension G, γ.val ∈ β.val → ZFSet.pair γ.val z.val ∈ g → z.val ∉ a.val
  have hQDef : (M.genericExtension G).StDef 1 (fun xs ↦ Q (xs 0).val) :=
    StDef.ex (StDef.ex (StDef.ex (
      ((isDef_isPair htrG).relabel ![2, 1, 3]).and <|
      (StDef.of_mem_const 2 ⟨x, hxM⟩).and <|
      (StDef.of_mem 1 2).and <|
      (StDef.of_mem_const 0 ⟨α.toZFSet, hsub hαM⟩).and <|
      (stDef_pairMem_const htrG ⟨g, hgM⟩ 0 1).and <|
      StDef.all (StDef.all ((StDef.of_mem 1 2).imp
        ((stDef_pairMem_const htrG ⟨g, hgM⟩ 1 0).imp (StDef.of_mem 0 4).not))))))
  let c : ZFSet.{u} := (x.prod x.sUnion).sep Q
  have hcM : c ∈ M.genericExtension G :=
    hQDef.sep_mem htrG hZFG.satisfiesComprehension (hrudG.prod_mem hxM (hrudG.sUnion_mem hxM))
  refine ⟨c, hcM, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a _ y hy ↦ ?_⟩
  · have hane : a ≠ ∅ := fun h ↦ hne (h ▸ ha)
    have hex : ∃ y₀, y₀ ∈ a := by
      by_contra h
      exact hane (ZFSet.ext fun z ↦
        ⟨fun hz ↦ (h ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
    obtain ⟨y₀, hy₀a⟩ := hex
    let S_a : Set Ordinal.{u} :=
      {β : Ordinal.{u} | β < α ∧ ∃ y ∈ a, ZFSet.pair β.toZFSet y ∈ g}
    have hSne : S_a.Nonempty := by
      have hy₀S : y₀ ∈ ZFSet.nameVal G σ := hσS ▸ ZFSet.mem_sUnion.mpr ⟨a, ha, hy₀a⟩
      obtain ⟨d, s, _, hds, hdy₀⟩ := ZFSet.mem_nameVal_iff.mp hy₀S
      obtain ⟨u, hu, hude⟩ := he.2.2 d (ZFSet.mem_dom_iff.mpr ⟨s, hds⟩)
      obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact ⟨β, hβα, y₀, hy₀a, (hg_iff _ _).mpr ⟨hu, d, hude, hdy₀⟩⟩
    let β₀ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S_a hSne
    obtain ⟨hβ₀α, y, hya, hβ₀y⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S_a hSne
    have haG := htrG.mem_of_mem hxM ha
    have hyG := htrG.mem_of_mem haG hya
    have hβ₀M : β₀.toZFSet ∈ M.genericExtension G :=
      hsub (htr.mem_of_mem hαM (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀α))
    refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_sUnion.mpr ⟨a, ha, hya⟩⟩,
      ⟨a, haG⟩, ⟨y, hyG⟩, ⟨β₀.toZFSet, hβ₀M⟩, rfl, ha, hya,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀α, hβ₀y, fun γ z hγβ₀ hγz hza ↦ ?_⟩, fun y' hy' ↦ ?_⟩
    · obtain ⟨δ, hδβ₀, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγβ₀
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S_a
        ⟨hδβ₀.trans hβ₀α, z.val, hza, hγEq ▸ hγz⟩ hδβ₀
    · obtain ⟨_, a', y'', β', hEq, _, hy''a, hβ'α, hβ'y'', hmin'⟩ := ZFSet.mem_sep.mp hy'
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨γ, hγα, hβ'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hβ'α
      have hγEq : γ = β₀ := le_antisymm
        (not_lt.mp fun hlt ↦ hmin' ⟨β₀.toZFSet, hβ₀M⟩ ⟨y, hyG⟩
          (hβ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hβ₀y hya)
        (not_lt.mp fun hlt ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S_a
          ⟨hγα, y''.val, hy''a, hβ'Eq ▸ hβ'y''⟩ hlt)
      have h1 := (hg_iff β₀.toZFSet y).mp hβ₀y
      have h2 := (hg_iff β₀.toZFSet y''.val).mp ((hγEq ▸ hβ'Eq) ▸ hβ'y'')
      obtain ⟨_, d₁, hd₁, rfl⟩ := h1
      obtain ⟨_, d₂, hd₂, hd₂y⟩ := h2
      have hdEq : d₂ = d₁ :=
        (he.1.2 β₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ₀α)).unique hd₂ hd₁
      rw [← hd₂y, hdEq]
  · obtain ⟨_, a', y', _, hEq, _, hy'a, _⟩ := ZFSet.mem_sep.mp hy
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    exact hy'a

/-- Any generic extension `M.genericExtension G` of a transitive `ZFC`-model class `M` is a
transitive `ZFC`-model class. -/
theorem isZFCModel_genericExtension_of_generic (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsZFCModel :=
  ⟨stZFModel_genericExtension hM.isZFModel hP hpM hleM honeM hG,
   stSatsChoice_genericExtensionMod hM hP hpM hleM honeM hG⟩

/-! ### 4. Uniform Nice Name Lemma -/

/-- **Uniform Nice Name Lemma**: given a forcing preorder `(pSet, leSet, one)` in a transitive
`ZFC`-model class `M`, a ground set `X ∈ M`, and any name `ρ ∈ M`, there exists a nice name
`σ ∈ M` on `X` whose fibers `{p | ⟨check x, p⟩ ∈ σ}` are antichains in `(pSet, leSet)` and such
that `nameVal G σ = nameVal G ρ` for every `M`-generic filter `G` with `nameVal G ρ ⊆ X`. -/
theorem exists_niceName_subset (hM : M.IsZFCModel) {pSet leSet one X ρ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (honeM : one ∈ M)
    (hXM : X ∈ M) (hρM : ρ ∈ M) :
    ∃ σ ∈ M,
      (∀ z ∈ σ, ∃ x ∈ X, ∃ p ∈ pSet, z = ZFSet.pair (ZFSet.checkName one x) p) ∧
      (∀ x ∈ X, ∀ p q : ZFSet.{u},
        ZFSet.pair (ZFSet.checkName one x) p ∈ σ →
        ZFSet.pair (ZFSet.checkName one x) q ∈ σ → p ≠ q →
        ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
      (∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        ZFSet.nameVal G ρ ⊆ X → ZFSet.nameVal G σ = ZFSet.nameVal G ρ) := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let PSub : ZFSet.{u} := M.powersetIn pSet
  have hPSubM : PSub ∈ M := hZF.powersetIn_mem hpM
  let IsMaxAC : M → M → Prop := fun x A ↦
    A.val ⊆ pSet ∧
    (∀ p : M, p.val ∈ A.val → ZFSet.StFrcsMem pSet leSet p.val (ZFSet.checkName one x.val) ρ) ∧
    (∀ p q : M, p.val ∈ A.val → q.val ∈ A.val → p ≠ q →
      ¬ ∃ r : M, r.val ∈ pSet ∧ ZFSet.pair r.val p.val ∈ leSet ∧ ZFSet.pair r.val q.val ∈ leSet) ∧
    (∀ s : M, s.val ∈ pSet → ZFSet.StFrcsMem pSet leSet s.val (ZFSet.checkName one x.val) ρ →
      ∃ a r : M, a.val ∈ A.val ∧ r.val ∈ pSet ∧ ZFSet.pair r.val s.val ∈ leSet ∧
        ZFSet.pair r.val a.val ∈ leSet)
  have hFmDef : M.StDef 2 (fun ys ↦
      ZFSet.StFrcsMem pSet leSet (ys 0).val (ZFSet.checkName one (ys 1).val) ρ) := by
    have h0 : M.StDef 2 (fun ys ↦
        ∃ c : M, c.val = ZFSet.checkName one (ys 1).val ∧
          ZFSet.StFrcsMem pSet leSet (ys 0).val c.val ρ) :=
      StDef.ex ((((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel ![2, 0]).and <|
        (((((isDef_forcesMem hZF).relabel (![0, 1, 3, 4, 2] : Fin 5 → Fin 5)).fix ⟨pSet, hpM⟩).fix
          ⟨leSet, hleM⟩).fix ⟨ρ, hρM⟩).relabel ![1, 0])
    exact h0.congr fun ys ↦
      ⟨fun h ↦ ⟨⟨ZFSet.checkName one (ys 1).val, hZF.stChckNam_mem honeM (ys 1).property⟩, rfl, h⟩,
       fun ⟨c, hc, hf⟩ ↦ hc ▸ hf⟩
  have hMaxDef : M.StDef 2 (fun xs ↦ IsMaxAC (xs 0) (xs 1)) :=
    ((isDef_sub htr).relabel ![1, 0] |>.fix ⟨pSet, hpM⟩ |>.relabel ![1]).congr (fun _ ↦ Iff.rfl)
      |>.and <|
    (StDef.all ((StDef.of_mem 0 2).imp (hFmDef.relabel ![0, 1]))).and <|
    (StDef.all (StDef.all ((StDef.of_mem 1 3).imp ((StDef.of_mem 0 3).imp
      ((StDef.of_eq 1 0).not.imp
        (StDef.ex ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
          (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 2).and
          (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1))).not))))).and <|
    StDef.all ((StDef.of_mem_const 0 ⟨pSet, hpM⟩).imp ((hFmDef.relabel ![0, 1]).imp
      (StDef.ex (StDef.ex ((StDef.of_mem 1 4).and <|
        (StDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 2).and
        (stDef_pairMem_const htr ⟨leSet, hleM⟩ 0 1))))))
  let Rel : ZFSet.{u} := (X.prod PSub).sep (fun z ↦
    ∃ x A : M, z = ZFSet.pair x.val A.val ∧ IsMaxAC x A)
  have hRelM : Rel ∈ M :=
    (StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![1, 0, 2]).and
      (hMaxDef.relabel ![1, 0])))).sep_mem htr hcomp (hrud.prod_mem hXM hPSubM)
  have htot : ∀ x ∈ X, ∃ A ∈ PSub, ZFSet.pair x A ∈ Rel := fun x hx ↦ by
    have hxM := htr.mem_of_mem hXM hx
    let Sx : ZFSet.{u} := pSet.sep (fun p ↦ ZFSet.StFrcsMem pSet leSet p (ZFSet.checkName one x) ρ)
    have hSxM : Sx ∈ M :=
      ((hFmDef.relabel ![1, 0]).fix ⟨x, hxM⟩).sep_mem htr hcomp hpM
    obtain ⟨A, hAM, hASx, hAC, hMax⟩ :=
      hM.exists_maximal_antichain hP hpM hleM hSxM ZFSet.sep_subset
    have hAp : A ⊆ pSet := fun p hp ↦ (ZFSet.mem_sep.mp (hASx hp)).1
    have hAPSub : A ∈ PSub := mem_powersetIn_iff.mpr ⟨hAp, hAM⟩
    refine ⟨A, hAPSub, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hAPSub⟩,
      ⟨x, hxM⟩, ⟨A, hAM⟩, rfl, hAp,
      fun p hp ↦ (ZFSet.mem_sep.mp (hASx hp)).2,
      fun p q hp hq hne ⟨r, hr, hrp, hrq⟩ ↦ hAC p.val hp q.val hq (fun h ↦ hne (Subtype.ext h))
        ⟨r.val, hr, hrp, hrq⟩,
      fun s hs hfm ↦ let ⟨a, ha, r, hr, hrs, hra⟩ := hMax s.val (ZFSet.mem_sep.mpr ⟨hs, hfm⟩)
        ⟨⟨a, htr.mem_of_mem hAM ha⟩, ⟨r, htr.mem_of_mem hpM hr⟩, ha, hr, hrs, hra⟩⟩⟩
  obtain ⟨F, hFM, hFFunc, hFSub⟩ := hM.exists_choice_func hXM hPSubM hRelM htot
  have hchkRep : ∃ C ∈ M, ∀ z : ZFSet.{u}, z ∈ C ↔ ∃ x ∈ X, z = ZFSet.checkName one x := by
    have hdef : M.StDef 2 (fun xs ↦ (xs 1).val = ZFSet.checkName one (xs 0).val) :=
      (isDef_isCheckName hZF).fix ⟨one, honeM⟩
    obtain ⟨C, hCM, hC⟩ := hdef.replacement (P := fun x y ↦ y.val = ZFSet.checkName one x.val)
      hZF.satisfiesReplacement hXM fun x _ ↦
      ⟨⟨ZFSet.checkName one x.val, hZF.stChckNam_mem honeM x.property⟩, rfl, fun _ h ↦ Subtype.ext
          h⟩
    exact ⟨C, hCM, fun z ↦ (hC z).trans
      ⟨fun ⟨_, x, hx, hEq⟩ ↦ ⟨x.val, hx, hEq⟩,
       fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ hZF.stChckNam_mem honeM (htr.mem_of_mem hXM hx),
         ⟨x, htr.mem_of_mem hXM hx⟩, hx, hEq⟩⟩⟩
  obtain ⟨C, hCM, hC⟩ := hchkRep
  let σ : ZFSet.{u} := (C.prod pSet).sep (fun z ↦
    ∃ x A p : M, z = ZFSet.pair (ZFSet.checkName one x.val) p.val ∧
      x.val ∈ X ∧ ZFSet.pair x.val A.val ∈ F ∧ p.val ∈ A.val)
  have hσM : σ ∈ M := by
    have h0 : M.StDef 1 (fun xs ↦
        ∃ x A p c : M, c.val = ZFSet.checkName one x.val ∧ (xs 0).val = ZFSet.pair c.val p.val ∧
          x.val ∈ X ∧ ZFSet.pair x.val A.val ∈ F ∧ p.val ∈ A.val) :=
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (
        (((isDef_isCheckName hZF).fix ⟨one, honeM⟩).relabel ![3, 0]).and <|
        ((isDef_isPair htr).relabel ![0, 1, 4]).and <|
        (StDef.of_mem_const 3 ⟨X, hXM⟩).and <|
        (stDef_pairMem_const htr ⟨F, hFM⟩ 3 2).and
        (StDef.of_mem 1 2)))))
    exact (h0.congr fun xs ↦
      ⟨fun ⟨x, A, p, hz, hx, hFA, hpA⟩ ↦
        ⟨x, A, p, ⟨ZFSet.checkName one x.val, hZF.stChckNam_mem honeM x.property⟩,
          rfl, hz, hx, hFA, hpA⟩,
       fun ⟨x, A, p, c, hc, hz, hx, hFA, hpA⟩ ↦
         ⟨x, A, p, hz.trans (by rw [hc]), hx, hFA, hpA⟩⟩).sep_mem
      htr hcomp (hrud.prod_mem hCM hpM)
  have hcheck_inj : ∀ a b : ZFSet.{u}, ZFSet.checkName one a = ZFSet.checkName one b → a = b :=
    fun a b h ↦ by
      have := congrArg (ZFSet.nameVal {one}) h
      rwa [ZFSet.nameVal_checkName (Set.mem_singleton one),
        ZFSet.nameVal_checkName (Set.mem_singleton one)] at this
  refine ⟨σ, hσM, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hp, x, _, p, hEq, hx, _, _⟩ := ZFSet.mem_sep.mp hz
    exact ⟨x.val, hx, p.val, (ZFSet.pair_mem_prod.mp (hEq ▸ hp)).2, hEq⟩
  · intro x hx p q hpσ hqσ hne ⟨r, hr, hrp, hrq⟩
    obtain ⟨_, x₁, A₁, p₁, hEq₁, _, hFA₁, hpA₁⟩ := ZFSet.mem_sep.mp hpσ
    obtain ⟨_, x₂, A₂, q₂, hEq₂, _, hFA₂, hqA₂⟩ := ZFSet.mem_sep.mp hqσ
    obtain ⟨hc₁, rfl⟩ := ZFSet.pair_injective hEq₁
    obtain ⟨hc₂, rfl⟩ := ZFSet.pair_injective hEq₂
    have hx₁ : x = x₁.val := hcheck_inj x x₁.val hc₁
    have hx₂ : x = x₂.val := hcheck_inj x x₂.val hc₂
    have hAeq : A₁.val = A₂.val :=
      (hFFunc.2 x hx).unique (hx₁ ▸ hFA₁) (hx₂ ▸ hFA₂)
    obtain ⟨_, x', A', hEqR, hMax⟩ := ZFSet.mem_sep.mp (hFSub x₁.val A₁.val hFA₁)
    obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEqR
    have hpA' : p₁.val ∈ A'.val := h2 ▸ hpA₁
    have hqA' : q₂.val ∈ A'.val := h2 ▸ hAeq ▸ hqA₂
    exact hMax.2.2.1 p₁ q₂ hpA' hqA' (fun h ↦ hne (congrArg Subtype.val h))
      ⟨⟨r, htr.mem_of_mem hpM hr⟩, hr, hrp, hrq⟩
  · intro G hG hsubX
    ext y
    rw [ZFSet.mem_nameVal_iff]
    constructor
    · rintro ⟨π, p, hpG, hmem, rfl⟩
      obtain ⟨_, x, A, p', hEq, _, hFA, hpA⟩ := ZFSet.mem_sep.mp hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      obtain ⟨_, x', A', hEqR, hMax⟩ := ZFSet.mem_sep.mp (hFSub x.val A.val hFA)
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEqR
      have hfm : ZFSet.StFrcsMem pSet leSet p'.val (ZFSet.checkName one x.val) ρ :=
        h1 ▸ hMax.2.1 p' (h2 ▸ hpA)
      have hchkM := hZF.stChckNam_mem honeM x.property
      exact (forcesMem_truth_iff hZF hP hpM hleM hG hchkM hρM).mpr ⟨p'.val, hpG, hfm⟩
    · intro hyρ
      have hyX : y ∈ X := hsubX hyρ
      have hyM : y ∈ M := htr.mem_of_mem hXM hyX
      have hchkM := hZF.stChckNam_mem honeM hyM
      obtain ⟨p₀, hp₀G, hfm₀⟩ := (forcesMem_truth_iff hZF hP hpM hleM hG hchkM hρM).mp
        ((ZFSet.nameVal_checkName hG.2.1 y).symm ▸ hyρ)
      obtain ⟨A, hFA, _⟩ := hFFunc.2 y hyX
      obtain ⟨_, y', A', hEqR, hMax⟩ := ZFSet.mem_sep.mp (hFSub y A hFA)
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEqR
      have hAM : A ∈ M := pair_right_mem htr (htr.mem_of_mem hFM hFA)
      let D : ZFSet.{u} := pSet.sep (fun r ↦ ∃ a ∈ A, ZFSet.pair r a ∈ leSet)
      have hDM : D ∈ M :=
        (StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and
          (stDef_pairMem_const htr ⟨leSet, hleM⟩ 1 0))).congr (fun xs ↦
            ⟨fun ⟨a, ha, hra⟩ ↦ ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, hra⟩,
             fun ⟨a, ha, hra⟩ ↦ ⟨a.val, ha, hra⟩⟩) |>.sep_mem htr hcomp hpM
      obtain ⟨r, hrG, hrD, _⟩ := hG.exists_dense_below hZF hP hpM hleM hDM ZFSet.sep_subset hp₀G
        fun q hq hqp₀ ↦ by
          have hfmq : ZFSet.StFrcsMem pSet leSet q (ZFSet.checkName one y) ρ :=
            hfm₀.mono hP hq hqp₀
          obtain ⟨a, r, haA', hrP, hrq, hra⟩ :=
            hMax.2.2.2 ⟨q, htr.mem_of_mem hpM hq⟩ hq (h1 ▸ hfmq)
          exact ⟨r.val, ZFSet.mem_sep.mpr ⟨hrP, a.val, h2.symm ▸ haA', hra⟩, hrq⟩
      obtain ⟨hrP, a, haA, hra⟩ := ZFSet.mem_sep.mp hrD
      have haP : a ∈ pSet := hMax.1 (h2 ▸ haA)
      have haG : a ∈ G := hG.2.2.1 r hrG a haP hra
      have hmemσ : ZFSet.pair (ZFSet.checkName one y) a ∈ σ :=
        ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨(hC _).mpr ⟨y, hyX, rfl⟩, haP⟩,
          ⟨y, hyM⟩, ⟨A, hAM⟩, ⟨a, htr.mem_of_mem hpM haP⟩, rfl, hyX, hFA, haA⟩
      exact ⟨ZFSet.checkName one y, a, haG, hmemσ, ZFSet.nameVal_checkName hG.2.1 y⟩

end ZFClass
