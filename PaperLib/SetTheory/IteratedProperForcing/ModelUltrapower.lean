module

public import PaperLib.SetTheory.Forcing.ModelUltrafilter
public import PaperLib.SetTheory.IteratedProperForcing.ModelMeasure

/-!
# Internal Set-Sized Ultrapowers and Mostowski Collapse

Construction (under standard Lean axioms) of the internal set-sized ultrapower `Ult(V, U)` and its
Mostowski collapse `(N, π, j)` inside any transitive $\mathrm{ZFC}$-model `M`:
- `ultEqSet`, `ultMemSet`, `ultClass`, `ultQuot`, `ultEps` over an arbitrary index set `I ∈ M`
  and internal filter `U` (`ZFClass.IsModelFilterOn`)
- Internal extensionality (`ult_extensional`) for any internal ultrafilter
  (`ZFClass.IsModelUltrafilterOn`)
- Internal well-foundedness (`ult_isModelWellFounded`) for any internal countably complete
  (`ω₁`-complete) proper filter (`IsModelCountablyCompleteFilterOn`)
- Bundled Mostowski collapse `UltCollapse` (`val`, `jApp`, `val_mem_N`, `val_eq_iff`,
  `val_mem_iff`, `exists_rep`, `jApp_mem_N`, `jApp_eq_val_const`) and existence
  (`exists_ultCollapse`) for any internal countably complete ultrafilter
  (`IsModelCountablyCompleteUltrafilterOn`), together with bridges from
  `ZFClass.IsSupercompactMeasure`.
-/

public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal ZFClass

namespace PaperLib.SetTheory

section InternalCompleteFilters

/-- An internal proper filter `F` on `I` inside `M` is *countably complete* (`ω₁`-complete) if
it is closed under internal intersections of `ω`-indexed sequences `G : ω → F` belonging to `M`. -/
@[expose] def IsModelCountablyCompleteFilterOn (M : ZFClass.{u}) (F I : ZFSet.{u}) : Prop :=
  M.IsModelProperFilterOn F I ∧
  ∀ G ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet F G →
    I.sep (fun s ↦ ∀ ξ < Ordinal.omega0, ∀ A, ZFSet.pair ξ.toZFSet A ∈ G → s ∈ A) ∈ F

/-- An internal ultrafilter `U` on `I` inside `M` that is countably complete (`ω₁`-complete). -/
@[expose] def IsModelCountablyCompleteUltrafilterOn (M : ZFClass.{u}) (U I : ZFSet.{u}) : Prop :=
  M.IsModelUltrafilterOn U I ∧ IsModelCountablyCompleteFilterOn M U I

/-- Every member of an internal proper filter on `I` in `M` is nonempty. -/
theorem nonempty_of_mem_filter {M : ZFClass.{u}} {F I A : ZFSet.{u}}
    (hF : M.IsModelProperFilterOn F I) (hA : A ∈ F) : ∃ s, s ∈ A := by
  by_contra! hne
  have hEmp : A = ∅ :=
    ZFSet.ext fun s ↦ ⟨fun hs ↦ (hne s hs).elim, fun hs ↦ (ZFSet.notMem_empty s hs).elim⟩
  exact hF.2 (hEmp ▸ hA)

/-- Any supercompact measure `U` on `Psub` in `M` is an internal filter on `Psub` in `M`. -/
theorem isModelFilterOn_of_isSupercompactMeasure {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U) :
    M.IsModelFilterOn U Psub :=
  ⟨hU.U_mem, hU.Psub_mem,
    fun A hAU ↦
      mem_powersetM_iff.mpr ⟨hU.subset_Psub A hAU, hM.isTransitiveClass.mem_of_mem hU.U_mem hAU⟩,
    hU.Psub_mem_U,
    fun _ hAU _ hB hAB ↦
      let ⟨hBsub, hBM⟩ := mem_powersetM_iff.mp hB
      hU.upward _ hAU _ hBM hAB hBsub,
    fun _ hA _ hB ↦ hU.inter_mem hM hA hB⟩

/-- Any supercompact measure `U` on `Psub` in `M` is an internal proper filter on `Psub`. -/
theorem isModelProperFilterOn_of_isSupercompactMeasure {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U) :
    M.IsModelProperFilterOn U Psub :=
  ⟨isModelFilterOn_of_isSupercompactMeasure hM hU, hU.empty_notMem⟩

/-- Any supercompact measure `U` on `Psub` in `M` is an internal ultrafilter on `Psub`. -/
theorem isModelUltrafilterOn_of_isSupercompactMeasure {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U) :
    M.IsModelUltrafilterOn U Psub :=
  ⟨isModelProperFilterOn_of_isSupercompactMeasure hM hU, fun A hAP ↦
    let ⟨hAsub, hAM⟩ := mem_powersetM_iff.mp hAP
    hU.ultra A hAM hAsub⟩

/-- Any supercompact measure `U` on `Psub` in `M` is countably complete (`ω₁`-complete). -/
theorem isModelCountablyCompleteFilterOn_of_isSupercompactMeasure {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) :
    IsModelCountablyCompleteFilterOn M U Psub :=
  ⟨isModelProperFilterOn_of_isSupercompactMeasure hM hU,
    fun G hGM hGfunc ↦ hU.complete Ordinal.omega0 hU.omega0_lt G hGM hGfunc⟩

/-- Any supercompact measure `U` on `Psub` in `M` is a countably complete ultrafilter. -/
theorem isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ lam : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) :
    IsModelCountablyCompleteUltrafilterOn M U Psub :=
  ⟨isModelUltrafilterOn_of_isSupercompactMeasure hM hU,
    isModelCountablyCompleteFilterOn_of_isSupercompactMeasure hM hU⟩

end InternalCompleteFilters

section SetUltrapower

/-- Set of `s ∈ I` where functions `f, g` agree. -/
@[expose] noncomputable def ultEqSet (I f g : ZFSet.{u}) : ZFSet.{u} :=
  I.sep fun s ↦ ∃ y, ZFSet.pair s y ∈ f ∧ ZFSet.pair s y ∈ g

/-- Set of `s ∈ I` where `f(s) ∈ g(s)`. -/
@[expose] noncomputable def ultMemSet (I f g : ZFSet.{u}) : ZFSet.{u} :=
  I.sep fun s ↦ ∃ y z, ZFSet.pair s y ∈ f ∧ ZFSet.pair s z ∈ g ∧ y ∈ z

/-- Ultrapower equivalence class of `f ∈ F` modulo `U`. -/
@[expose] noncomputable def ultClass (I U F f : ZFSet.{u}) : ZFSet.{u} :=
  F.sep fun g ↦ ultEqSet I f g ∈ U

/-- Quotient set `F / U` of equivalence classes in `M`. -/
@[expose] noncomputable def ultQuot (M : ZFClass.{u}) (I U F : ZFSet.{u}) : ZFSet.{u} :=
  (powersetM M F).sep fun c ↦ ∃ f ∈ F, c = ultClass I U F f

/-- Ultrapower membership relation on `ultQuot M I U F`. -/
noncomputable def ultEps (M : ZFClass.{u}) (I U F : ZFSet.{u}) : ZFSet.{u} :=
  ((ultQuot M I U F).prod (ultQuot M I U F)).sep fun w ↦
    ∃ f ∈ F, ∃ g ∈ F, w = ZFSet.pair (ultClass I U F f) (ultClass I U F g) ∧
      ultMemSet I f g ∈ U

theorem mem_ultEqSet_iff {I f g s : ZFSet.{u}} :
    s ∈ ultEqSet I f g ↔ s ∈ I ∧ ∃ y, ZFSet.pair s y ∈ f ∧ ZFSet.pair s y ∈ g :=
  ZFSet.mem_sep

theorem mem_ultMemSet_iff {I f g s : ZFSet.{u}} :
    s ∈ ultMemSet I f g ↔
      s ∈ I ∧ ∃ y z, ZFSet.pair s y ∈ f ∧ ZFSet.pair s z ∈ g ∧ y ∈ z :=
  ZFSet.mem_sep

@[simp]
theorem mem_ultClass_iff {I U F f g : ZFSet.{u}} :
    g ∈ ultClass I U F f ↔ g ∈ F ∧ ultEqSet I f g ∈ U :=
  ZFSet.mem_sep

theorem ultEqSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {I f g : ZFSet.{u}}
    (hI : I ∈ M) (hf : f ∈ M) (hg : g ∈ M) : ultEqSet I f g ∈ M :=
  let htr := hM.isTransitiveClass
  (ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨fun ⟨y, h1, h2⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hf h1)⟩, h1, h2⟩,
      fun ⟨y, h1, h2⟩ ↦ ⟨y.val, h1, h2⟩⟩) <|
    ModelDef.ex <| (mDef_pairMem_const htr ⟨f, hf⟩ 1 0).and
      (mDef_pairMem_const htr ⟨g, hg⟩ 1 0)).sep_mem htr hM.satisfiesComprehension hI

theorem ultMemSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {I f g : ZFSet.{u}}
    (hI : I ∈ M) (hf : f ∈ M) (hg : g ∈ M) : ultMemSet I f g ∈ M :=
  let htr := hM.isTransitiveClass
  (ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hf h1)⟩,
        ⟨z, pfa_pairR_mem htr (htr.mem_of_mem hg h2)⟩, h1, h2, h3⟩,
      fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨y.val, z.val, h1, h2, h3⟩⟩) <|
    ModelDef.ex <| ModelDef.ex <| (mDef_pairMem_const htr ⟨f, hf⟩ 2 1).and <|
      (mDef_pairMem_const htr ⟨g, hg⟩ 2 0).and (ModelDef.of_mem 1 0)).sep_mem
    htr hM.satisfiesComprehension hI

theorem mDef_ultEqSet_mem_U {M : ZFClass.{u}} (hM : M.IsZFModel) {I U : ZFSet.{u}}
    (hI : I ∈ M) (hU : U ∈ M) :
    ModelDef M 2 fun xs ↦ ultEqSet I (xs 0).val (xs 1).val ∈ U :=
  let htr := hM.isTransitiveClass
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      refine ⟨⟨_, htr.mem_of_mem hU h⟩, h, fun s ↦ ?_⟩
      rw [mem_ultEqSet_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨y, h1, h2⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property h1)⟩, h1, h2⟩,
         fun ⟨y, h1, h2⟩ ↦ ⟨y.val, h1, h2⟩⟩
    · rintro ⟨A, hAU, hAIff⟩
      have hEq : A.val = ultEqSet I (xs 0).val (xs 1).val := ZFSet.ext fun s ↦ by
        rw [mem_ultEqSet_iff]
        constructor
        · intro hs
          obtain ⟨hsI, y, h1, h2⟩ := (hAIff ⟨s, htr.mem_of_mem A.property hs⟩).mp hs
          exact ⟨hsI, y.val, h1, h2⟩
        · rintro ⟨hsI, y, h1, h2⟩
          exact (hAIff ⟨s, htr.mem_of_mem hI hsI⟩).mpr
            ⟨hsI, ⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property h1)⟩, h1, h2⟩
      exact hEq ▸ hAU) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨U, hU⟩).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨I, hI⟩).and <|
        ModelDef.ex <| ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 3]).and
          ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 4])

theorem mDef_ultMemSet_mem_U {M : ZFClass.{u}} (hM : M.IsZFModel) {I U : ZFSet.{u}}
    (hI : I ∈ M) (hU : U ∈ M) :
    ModelDef M 2 fun xs ↦ ultMemSet I (xs 0).val (xs 1).val ∈ U :=
  let htr := hM.isTransitiveClass
  ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · intro h
      refine ⟨⟨_, htr.mem_of_mem hU h⟩, h, fun s ↦ ?_⟩
      rw [mem_ultMemSet_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property h1)⟩,
            ⟨z, pfa_pairR_mem htr (htr.mem_of_mem (xs 1).property h2)⟩, h1, h2, h3⟩,
         fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨y.val, z.val, h1, h2, h3⟩⟩
    · rintro ⟨A, hAU, hAIff⟩
      have hEq : A.val = ultMemSet I (xs 0).val (xs 1).val := ZFSet.ext fun s ↦ by
        rw [mem_ultMemSet_iff]
        constructor
        · intro hs
          obtain ⟨hsI, y, z, h1, h2, h3⟩ := (hAIff ⟨s, htr.mem_of_mem A.property hs⟩).mp hs
          exact ⟨hsI, y.val, z.val, h1, h2, h3⟩
        · rintro ⟨hsI, y, z, h1, h2, h3⟩
          exact (hAIff ⟨s, htr.mem_of_mem hI hsI⟩).mpr
            ⟨hsI, ⟨y, pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property h1)⟩,
              ⟨z, pfa_pairR_mem htr (htr.mem_of_mem (xs 1).property h2)⟩, h1, h2, h3⟩
      exact hEq ▸ hAU) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨U, hU⟩).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨I, hI⟩).and <|
        ModelDef.ex <| ModelDef.ex <|
          ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 4]).and <|
          ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 5]).and (ModelDef.of_mem 1 0)

theorem ultClass_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {I U F f : ZFSet.{u}}
    (hI : I ∈ M) (hU : U ∈ M) (hF : F ∈ M) (hf : f ∈ M) :
    ultClass I U F f ∈ M :=
  ((mDef_ultEqSet_mem_U hM hI hU).fix ⟨f, hf⟩).sep_mem
    hM.isTransitiveClass hM.satisfiesComprehension hF

theorem ultQuot_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {I U F : ZFSet.{u}}
    (hI : I ∈ M) (hU : U ∈ M) (hF : F ∈ M) : ultQuot M I U F ∈ M :=
  let htr := hM.isTransitiveClass
  (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
    constructor
    · rintro ⟨f, hfF, hcEq⟩
      refine ⟨⟨f, htr.mem_of_mem hF hfF⟩, hfF, fun g ↦ ?_⟩
      rw [hcEq, mem_ultClass_iff]
    · rintro ⟨f, hfF, hiff⟩
      refine ⟨f.val, hfF, ZFSet.ext fun g ↦ ?_⟩
      rw [mem_ultClass_iff]
      exact ⟨fun hg ↦ (hiff ⟨g, htr.mem_of_mem (xs 0).property hg⟩).mp hg,
        fun ⟨hgF, hU'⟩ ↦ (hiff ⟨g, htr.mem_of_mem hF hgF⟩).mpr ⟨hgF, hU'⟩⟩) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨F, hF⟩).and <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
        (ModelDef.of_mem_const 0 ⟨F, hF⟩).and
          ((mDef_ultEqSet_mem_U hM hI hU).relabel ![1, 0])).sep_mem
    htr hM.satisfiesComprehension (hM.powersetM_mem hF)

theorem ultEps_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {I U F : ZFSet.{u}}
    (hI : I ∈ M) (hU : U ∈ M) (hF : F ∈ M) : ultEps M I U F ∈ M :=
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hQM := ultQuot_mem hM hI hU hF
  (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
    constructor
    · rintro ⟨f, hfF, g, hgF, hw, hmem⟩
      refine ⟨⟨f, htr.mem_of_mem hF hfF⟩, hfF, ⟨g, htr.mem_of_mem hF hgF⟩, hgF,
        ⟨_, ultClass_mem hM hI hU hF (htr.mem_of_mem hF hfF)⟩,
        ⟨_, ultClass_mem hM hI hU hF (htr.mem_of_mem hF hgF)⟩,
        fun _ ↦ mem_ultClass_iff, fun _ ↦ mem_ultClass_iff, hw, hmem⟩
    · rintro ⟨f, hfF, g, hgF, cf, cg, hcf, hcg, hw, hmem⟩
      have e1 : cf.val = ultClass I U F f.val := ZFSet.ext fun h ↦ by
        rw [mem_ultClass_iff]
        exact ⟨fun hh ↦ (hcf ⟨h, htr.mem_of_mem cf.property hh⟩).mp hh,
          fun ⟨hhF, hU'⟩ ↦ (hcf ⟨h, htr.mem_of_mem hF hhF⟩).mpr ⟨hhF, hU'⟩⟩
      have e2 : cg.val = ultClass I U F g.val := ZFSet.ext fun h ↦ by
        rw [mem_ultClass_iff]
        exact ⟨fun hh ↦ (hcg ⟨h, htr.mem_of_mem cg.property hh⟩).mp hh,
          fun ⟨hhF, hU'⟩ ↦ (hcg ⟨h, htr.mem_of_mem hF hhF⟩).mpr ⟨hhF, hU'⟩⟩
      exact ⟨f.val, hfF, g.val, hgF, e1 ▸ e2 ▸ hw, hmem⟩) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨F, hF⟩).and <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨F, hF⟩).and <|
    ModelDef.ex <| ModelDef.ex <|
      (ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
        (ModelDef.of_mem_const 0 ⟨F, hF⟩).and
          ((mDef_ultEqSet_mem_U hM hI hU).relabel ![4, 0])).and <|
      (ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨F, hF⟩).and
          ((mDef_ultEqSet_mem_U hM hI hU).relabel ![3, 0])).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 4]).and
        ((mDef_ultMemSet_mem_U hM hI hU).relabel ![3, 2])).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hQM hQM)

theorem ultEqSet_refl {M : ZFClass.{u}} {I U V f : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hf : ZFSet.IsFunc I V f) :
    ultEqSet I f f ∈ U := by
  have hEq : ultEqSet I f f = I := ZFSet.ext fun s ↦
    ⟨fun h ↦ (mem_ultEqSet_iff.mp h).1, fun hs ↦
      let ⟨y, hsy, _⟩ := hf.2 s hs
      mem_ultEqSet_iff.mpr ⟨hs, y, hsy, hsy⟩⟩
  rw [hEq]; exact hU.2.2.2.1

theorem ultEqSet_symm {I f g : ZFSet.{u}} : ultEqSet I f g = ultEqSet I g f :=
  ZFSet.ext fun s ↦ by
    simp only [mem_ultEqSet_iff]; exact and_congr_right fun _ ↦
      exists_congr fun _ ↦ and_comm

theorem ultEqSet_trans {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f g h : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hfM : f ∈ M) (hg : ZFSet.IsFunc I V g) (hhM : h ∈ M)
    (h1 : ultEqSet I f g ∈ U) (h2 : ultEqSet I g h ∈ U) :
    ultEqSet I f h ∈ U := by
  obtain ⟨_, hIM, _, _, hup, hinter⟩ := hU
  refine hup _ (hinter _ h1 _ h2) _
    (mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultEqSet_mem hM hIM hfM hhM⟩) (fun s hs ↦ ?_)
  obtain ⟨h1s, h2s⟩ := ZFSet.mem_inter.mp hs
  obtain ⟨hsI, y, hfy, hgy⟩ := mem_ultEqSet_iff.mp h1s
  obtain ⟨_, z, hgz, hhz⟩ := mem_ultEqSet_iff.mp h2s
  have hyz : y = z := (hg.2 s hsI).unique hgy hgz
  exact mem_ultEqSet_iff.mpr ⟨hsI, y, hfy, hyz ▸ hhz⟩

theorem ultClass_eq_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f g : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hf : f ∈ funcSpaceM M I V) (hg : g ∈ funcSpaceM M I V) :
    ultClass I U (funcSpaceM M I V) f = ultClass I U (funcSpaceM M I V) g ↔
      ultEqSet I f g ∈ U := by
  obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf
  obtain ⟨hgF, hgM⟩ := mem_funcSpaceM_iff.mp hg
  constructor
  · intro hEq
    have hgMem : g ∈ ultClass I U (funcSpaceM M I V) g :=
      mem_ultClass_iff.mpr ⟨hg, ultEqSet_refl hU hgF⟩
    exact (mem_ultClass_iff.mp (hEq ▸ hgMem)).2
  · intro hfg
    refine ZFSet.ext fun h ↦ ?_
    simp only [mem_ultClass_iff]
    refine and_congr_right fun hh ↦ ?_
    obtain ⟨_, hhM⟩ := mem_funcSpaceM_iff.mp hh
    exact ⟨fun hfh ↦ ultEqSet_trans hM hU hgM hfF hhM (ultEqSet_symm ▸ hfg) hfh,
      fun hgh ↦ ultEqSet_trans hM hU hfM hgF hhM hfg hgh⟩

theorem pair_ultClass_mem_ultEps_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f g : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hVM : V ∈ M)
    (hf : f ∈ funcSpaceM M I V) (hg : g ∈ funcSpaceM M I V) :
    let F := funcSpaceM M I V
    ZFSet.pair (ultClass I U F f) (ultClass I U F g) ∈ ultEps M I U F ↔
      ultMemSet I f g ∈ U := by
  intro F
  have ⟨hUM, hIM, _, _, hup, hinter⟩ := hU
  have hFM : F ∈ M := hM.funcSpaceM_mem hIM hVM
  obtain ⟨_, hfM⟩ := mem_funcSpaceM_iff.mp hf
  obtain ⟨_, hgM⟩ := mem_funcSpaceM_iff.mp hg
  rw [ultEps, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨_, f', hf', g', hg', hEq, hmem⟩
    obtain ⟨he1, he2⟩ := ZFSet.pair_injective hEq
    have hff' : ultEqSet I f f' ∈ U := (ultClass_eq_iff hM hU hf hf').mp he1
    have hgg' : ultEqSet I g g' ∈ U := (ultClass_eq_iff hM hU hg hg').mp he2
    obtain ⟨hf'F, _⟩ := mem_funcSpaceM_iff.mp hf'
    obtain ⟨hg'F, _⟩ := mem_funcSpaceM_iff.mp hg'
    refine hup _ (hinter _ (hinter _ hff' _ hgg') _ hmem) _
      (mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultMemSet_mem hM hIM hfM hgM⟩) (fun s hs ↦ ?_)
    obtain ⟨h12, h3⟩ := ZFSet.mem_inter.mp hs
    obtain ⟨h1, h2⟩ := ZFSet.mem_inter.mp h12
    obtain ⟨hsI, y, hfy, hf'y⟩ := mem_ultEqSet_iff.mp h1
    obtain ⟨_, z, hgz, hg'z⟩ := mem_ultEqSet_iff.mp h2
    obtain ⟨_, y', z', hf'y', hg'z', hyz'⟩ := mem_ultMemSet_iff.mp h3
    have hy : y = y' := (hf'F.2 s hsI).unique hf'y hf'y'
    have hz : z = z' := (hg'F.2 s hsI).unique hg'z hg'z'
    exact mem_ultMemSet_iff.mpr ⟨hsI, y, z, hfy, hgz, hy ▸ hz ▸ hyz'⟩
  · intro hmem
    have hcfQ : ultClass I U F f ∈ ultQuot M I U F := ZFSet.mem_sep.mpr
      ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultClass_mem hM hIM hUM hFM hfM⟩,
       f, hf, rfl⟩
    have hcgQ : ultClass I U F g ∈ ultQuot M I U F := ZFSet.mem_sep.mpr
      ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultClass_mem hM hIM hUM hFM hgM⟩,
       g, hg, rfl⟩
    exact ⟨⟨hcfQ, hcgQ⟩, f, hf, g, hg, rfl, hmem⟩

private theorem ult_diff_witness_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {I f g : ZFSet.{u}} (hI : I ∈ M) (hfM : f ∈ M) (hgM : g ∈ M) :
    I.sep (fun s ↦ ∃ y z, ZFSet.pair s y ∈ f ∧ ZFSet.pair s z ∈ g ∧ ∃ w ∈ y, w ∉ z) ∈ M :=
  let htr := hM.isTransitiveClass
  (ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    exact ⟨fun ⟨y, z, h1, h2, w, hw1, hw2⟩ ↦
        ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hfM h1)⟩,
         ⟨z, pfa_pairR_mem htr (htr.mem_of_mem hgM h2)⟩, h1, h2,
         ⟨w, htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hfM h1)) hw1⟩, hw1, hw2⟩,
      fun ⟨y, z, h1, h2, w, hw1, hw2⟩ ↦ ⟨y.val, z.val, h1, h2, w.val, hw1, hw2⟩⟩) <|
    ModelDef.ex <| ModelDef.ex <|
      (mDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
      (mDef_pairMem_const htr ⟨g, hgM⟩ 2 0).and <|
      ModelDef.ex <| (ModelDef.of_mem 0 2).and (ModelDef.of_mem 0 1).not).sep_mem
    htr hM.satisfiesComprehension hI

/-- Internal extensionality of `(ultQuot, ultEps)` for an arbitrary internal ultrafilter `U` on
`I ∈ M` and transitive `V ∈ M` with `∅ ∈ V`. -/
theorem ult_extensional {M : ZFClass.{u}} (hM : M.IsZFCModel) {I U V : ZFSet.{u}}
    (hU : M.IsModelUltrafilterOn U I)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V) :
    let F := funcSpaceM M I V
    ∀ a ∈ ultQuot M I U F, ∀ b ∈ ultQuot M I U F,
      (∀ c ∈ ultQuot M I U F,
        ZFSet.pair c a ∈ ultEps M I U F ↔ ZFSet.pair c b ∈ ultEps M I U F) → a = b := by
  intro F
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hProp : M.IsModelProperFilterOn U I := hU.1
  have hFilt : M.IsModelFilterOn U I := hProp.1
  have ⟨hUM, hIM, _, _, hup, hinter⟩ := hFilt
  have hultra := hU.2
  have hFM : F ∈ M := hzf.funcSpaceM_mem hIM hVM
  intro a ha b hb hiff
  obtain ⟨_, f, hfF, rfl⟩ := ZFSet.mem_sep.mp ha
  obtain ⟨_, g, hgF, rfl⟩ := ZFSet.mem_sep.mp hb
  obtain ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hfF
  obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
  refine (ultClass_eq_iff hzf hFilt hfF hgF).mpr ?_
  by_contra hne
  have hdiffU : I \ ultEqSet I f g ∈ U :=
    (hultra _ (mem_powersetM_iff.mpr
      ⟨ZFSet.sep_subset, ultEqSet_mem hzf hIM hfM hgM⟩)).resolve_left hne
  let A₁ := I.sep fun s ↦ ∃ y z, ZFSet.pair s y ∈ f ∧ ZFSet.pair s z ∈ g ∧ ∃ w ∈ y, w ∉ z
  let A₂ := I.sep fun s ↦ ∃ z y, ZFSet.pair s z ∈ g ∧ ZFSet.pair s y ∈ f ∧ ∃ w ∈ z, w ∉ y
  have hA₁M : A₁ ∈ M := ult_diff_witness_mem hzf hIM hfM hgM
  have hA₂M : A₂ ∈ M := ult_diff_witness_mem hzf hIM hgM hfM
  have hcov : I \ ultEqSet I f g ⊆ A₁ ∪ A₂ := fun s hs ↦ by
    obtain ⟨hsI, hneq⟩ := ZFSet.mem_sdiff.mp hs
    obtain ⟨y, hsy, _⟩ := hfFunc.2 s hsI
    obtain ⟨z, hsz, _⟩ := hgFunc.2 s hsI
    have hyz : y ≠ z := fun hEq ↦ hneq (mem_ultEqSet_iff.mpr ⟨hsI, y, hsy, hEq ▸ hsz⟩)
    by_cases h1 : ∃ w ∈ y, w ∉ z
    · exact ZFSet.mem_union.mpr (.inl (ZFSet.mem_sep.mpr ⟨hsI, y, z, hsy, hsz, h1⟩))
    · push Not at h1
      have h2 : ∃ w ∈ z, w ∉ y := by
        by_contra! h2; exact hyz (ZFSet.ext fun w ↦ ⟨h1 w, h2 w⟩)
      exact ZFSet.mem_union.mpr (.inr (ZFSet.mem_sep.mpr ⟨hsI, z, y, hsz, hsy, h2⟩))
  have hor : A₁ ∈ U ∨ A₂ ∈ U := by
    rcases hultra A₁ (mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hA₁M⟩) with h1 | h1c
    · exact .inl h1
    · refine .inr (hup _ (hinter _ hdiffU _ h1c) A₂
        (mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hA₂M⟩) (fun s hs ↦ ?_))
      obtain ⟨hd, hnc⟩ := ZFSet.mem_inter.mp hs
      exact (ZFSet.mem_union.mp (hcov hd)).resolve_left (ZFSet.mem_sdiff.mp hnc).2
  have hcontra : ∀ (f₁ f₂ : ZFSet.{u}), f₁ ∈ F → f₂ ∈ F →
      I.sep (fun s ↦ ∃ y z, ZFSet.pair s y ∈ f₁ ∧ ZFSet.pair s z ∈ f₂ ∧ ∃ w ∈ y, w ∉ z) ∈ U →
      (∀ c ∈ ultQuot M I U F,
        ZFSet.pair c (ultClass I U F f₁) ∈ ultEps M I U F →
        ZFSet.pair c (ultClass I U F f₂) ∈ ultEps M I U F) → False := by
    intro f₁ f₂ hf₁ hf₂ hAU himp
    obtain ⟨hf₁F, hf₁M⟩ := mem_funcSpaceM_iff.mp hf₁
    obtain ⟨hf₂F, hf₂M⟩ := mem_funcSpaceM_iff.mp hf₂
    let A := I.sep fun s ↦ ∃ y z, ZFSet.pair s y ∈ f₁ ∧ ZFSet.pair s z ∈ f₂ ∧ ∃ w ∈ y, w ∉ z
    have hAM : A ∈ M := htr.mem_of_mem hUM hAU
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun s w ↦
      (s ∈ A → ∃ y z, ZFSet.pair s y ∈ f₁ ∧ ZFSet.pair s z ∈ f₂ ∧ w ∈ y ∧ w ∉ z) ∧
      (s ∉ A → w = ∅)
    have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
      ModelDef.congr (fun xs ↦ by
        simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]
        refine and_congr_left fun _ ↦ imp_congr_right fun _ ↦ ?_
        exact ⟨fun ⟨y, z, h1, h2, hw1, hw2⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hf₁M h1)⟩,
            ⟨z, pfa_pairR_mem htr (htr.mem_of_mem hf₂M h2)⟩, h1, h2, hw1, hw2⟩,
          fun ⟨y, z, h1, h2, hw1, hw2⟩ ↦ ⟨y.val, z.val, h1, h2, hw1, hw2⟩⟩) <|
        ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).imp <|
          ModelDef.ex <| ModelDef.ex <|
            (mDef_pairMem_const htr ⟨f₁, hf₁M⟩ 2 1).and <|
            (mDef_pairMem_const htr ⟨f₂, hf₂M⟩ 2 0).and <|
            (ModelDef.of_mem 3 1).and (ModelDef.of_mem 3 0).not).and <|
        ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).not.imp
          (ModelDef.of_const_eq 1 ⟨∅, hzf.isRudimentaryClosed.1⟩))
    have hRtot : ∀ s ∈ I, ∃ w ∈ V, R s w := fun s _ ↦ by
      by_cases hsA : s ∈ A
      · obtain ⟨_, y, z, hsy, hsz, w, hwy, hwz⟩ := ZFSet.mem_sep.mp hsA
        have hyV : y ∈ V := (ZFSet.pair_mem_prod.mp (hf₁F.1 hsy)).2
        exact ⟨w, hVtr y hyV hwy, fun _ ↦ ⟨y, z, hsy, hsz, hwy, hwz⟩, fun hn ↦ (hn hsA).elim⟩
      · exact ⟨∅, hempV, fun h ↦ (hsA h).elim, fun _ ↦ rfl⟩
    obtain ⟨h, hhM, hhFunc, hhSpec⟩ := hM.pfa_exists_choice hIM hVM hRdef hRtot
    have hhF : h ∈ F := mem_funcSpaceM_iff.mpr ⟨hhFunc, hhM⟩
    have hcQ : ultClass I U F h ∈ ultQuot M I U F := ZFSet.mem_sep.mpr
      ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultClass_mem hzf hIM hUM hFM hhM⟩,
       h, hhF, rfl⟩
    have hmem1 : ultMemSet I h f₁ ∈ U :=
      hup A hAU _ (mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, ultMemSet_mem hzf hIM hhM hf₁M⟩)
        (fun s hsA ↦ by
          have hsI : s ∈ I := ZFSet.sep_subset hsA
          obtain ⟨w, hsw, _⟩ := hhFunc.2 s hsI
          obtain ⟨y, _, hsy, _, hwy, _⟩ := (hhSpec s hsI w hsw).1 hsA
          exact mem_ultMemSet_iff.mpr ⟨hsI, w, y, hsw, hsy, hwy⟩)
    have hmem2 : ultMemSet I h f₂ ∈ U :=
      (pair_ultClass_mem_ultEps_iff hzf hFilt hVM hhF hf₂).mp
        (himp _ hcQ ((pair_ultClass_mem_ultEps_iff hzf hFilt hVM hhF hf₁).mpr hmem1))
    obtain ⟨s, hs⟩ := nonempty_of_mem_filter hProp (hinter _ hAU _ hmem2)
    obtain ⟨hsA, hsm⟩ := ZFSet.mem_inter.mp hs
    obtain ⟨hsI, w, z, hsw, hsz, hwz⟩ := mem_ultMemSet_iff.mp hsm
    obtain ⟨_, z', _, hsz', _, hwnz'⟩ := (hhSpec s hsI w hsw).1 hsA
    have hzz : z = z' := (hf₂F.2 s hsI).unique hsz hsz'
    exact hwnz' (hzz ▸ hwz)
  rcases hor with h1 | h2
  · exact hcontra f g hfF hgF h1 fun c hc h ↦ (hiff c hc).mp h
  · exact hcontra g f hgF hfF h2 fun c hc h ↦ (hiff c hc).mpr h

/-- Internal well-foundedness of `(ultQuot, ultEps)` via countable (`ω₁`-)completeness of an
internal proper filter `U` on `I ∈ M`. -/
theorem ult_isModelWellFounded {M : ZFClass.{u}} (hM : M.IsZFCModel) {I U V : ZFSet.{u}}
    (hU : IsModelCountablyCompleteFilterOn M U I) (hVM : V ∈ M) :
    let F := funcSpaceM M I V
    IsModelWellFounded M (ultQuot M I U F) (ultEps M I U F) := by
  intro F
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hProp : M.IsModelProperFilterOn U I := hU.1
  have hFilt : M.IsModelFilterOn U I := hProp.1
  have ⟨hUM, hIM, _, _, _, _⟩ := hFilt
  have hcomp := hU.2
  have hFM : F ∈ M := hzf.funcSpaceM_mem hIM hVM
  have hEM : ultEps M I U F ∈ M := ultEps_mem hzf hIM hUM hFM
  refine hM.isModelWellFounded_of_no_desc_seq hEM ?_
  rintro ⟨seq, hseqM, hseqFunc, hdesc⟩
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  let Rrep : ZFSet.{u} → ZFSet.{u} → Prop := fun a f ↦
    ∃ c, ZFSet.pair a c ∈ seq ∧ f ∈ c
  have hRrepDef : ModelDef M 2 fun xs ↦ Rrep (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rrep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, pfa_pairR_mem htr (htr.mem_of_mem hseqM h1)⟩, h1, h2⟩,
        fun ⟨c, h1, h2⟩ ↦ ⟨c.val, h1, h2⟩⟩) <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨seq, hseqM⟩ 1 0).and (ModelDef.of_mem 2 0)
  have hRrepTot : ∀ a ∈ Ordinal.omega0.toZFSet, ∃ f ∈ F, Rrep a f := fun a ha ↦ by
    obtain ⟨c, hac, _⟩ := hseqFunc.2 a ha
    have hcQ : c ∈ ultQuot M I U F := (ZFSet.pair_mem_prod.mp (hseqFunc.1 hac)).2
    obtain ⟨_, f, hfF, rfl⟩ := ZFSet.mem_sep.mp hcQ
    obtain ⟨hfFunc, _⟩ := mem_funcSpaceM_iff.mp hfF
    exact ⟨f, hfF, _, hac, mem_ultClass_iff.mpr ⟨hfF, ultEqSet_refl hFilt hfFunc⟩⟩
  obtain ⟨rep, hrepM, hrepFunc, hrepSpec⟩ := hM.pfa_exists_choice hωM hFM hRrepDef hRrepTot
  have hrep_class : ∀ n : ℕ,
      ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet =
        ultClass I U F (ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet) := fun n ↦ by
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hnf : ZFSet.pair (n : Ordinal.{u}).toZFSet
        (ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet) ∈ rep :=
      pair_zfApp_mem_of_isFunc hrepFunc hnω
    obtain ⟨c, hnc, hfc⟩ := hrepSpec _ hnω _ hnf
    have hcEq : c = ZFSet.zfApp seq (n : Ordinal.{u}).toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hseqFunc.isZFPartialFunc hnc).symm
    have hcQ : c ∈ ultQuot M I U F := (ZFSet.pair_mem_prod.mp (hseqFunc.1 hnc)).2
    obtain ⟨_, g, hgF, hcClass⟩ := ZFSet.mem_sep.mp hcQ
    have hfF : ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet ∈ F :=
      (ZFSet.pair_mem_prod.mp (hrepFunc.1 hnf)).2
    have hfgU : ultEqSet I g (ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet) ∈ U :=
      (mem_ultClass_iff.mp (hcClass ▸ hfc)).2
    exact hcEq.symm.trans (hcClass.trans ((ultClass_eq_iff hzf hFilt hgF hfF).mpr hfgU))
  let G := (Ordinal.omega0.toZFSet.prod U).sep fun p ↦
    ∃ a A : M, p = ZFSet.pair a.val A.val ∧ ∃ b f₁ f₂ : M,
      b.val = insert a.val a.val ∧ ZFSet.pair a.val f₁.val ∈ rep ∧ ZFSet.pair b.val f₂.val ∈ rep ∧
      ∀ s : M, s.val ∈ A.val ↔ s.val ∈ ultMemSet I f₂.val f₁.val
  have hGM : G ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine exists_congr fun a ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
        exists_congr fun b ↦ exists_congr fun f₁ ↦ exists_congr fun f₂ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          forall_congr' fun s ↦ iff_congr Iff.rfl ?_
      rw [mem_ultMemSet_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem f₂.property h1)⟩,
            ⟨z, pfa_pairR_mem htr (htr.mem_of_mem f₁.property h2)⟩, h1, h2, h3⟩,
         fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨y.val, z.val, h1, h2, h3⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
          ((uDef_isInsert.toModelDef htr).relabel ![4, 4, 2]).and <|
          (mDef_pairMem_const htr ⟨rep, hrepM⟩ 4 1).and <|
          (mDef_pairMem_const htr ⟨rep, hrepM⟩ 2 0).and <|
          ModelDef.all <| (ModelDef.of_mem 0 4).iff <|
            (ModelDef.of_mem_const 0 ⟨I, hIM⟩).and <|
            ModelDef.ex <| ModelDef.ex <|
              ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 3]).and <|
              ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 4]).and
                (ModelDef.of_mem 1 0)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hωM hUM)
  have hGfunc : ZFSet.IsFunc Ordinal.omega0.toZFSet U G := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    have hn1 : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
        insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
    set f₁ := ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet
    set f₂ := ZFSet.zfApp rep ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    have hf₁p : ZFSet.pair (n : Ordinal.{u}).toZFSet f₁ ∈ rep :=
      pair_zfApp_mem_of_isFunc hrepFunc ha
    have hf₂p : ZFSet.pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet f₂ ∈ rep :=
      pair_zfApp_mem_of_isFunc hrepFunc hn1ω
    have hf₁F : f₁ ∈ F := (ZFSet.pair_mem_prod.mp (hrepFunc.1 hf₁p)).2
    have hf₂F : f₂ ∈ F := (ZFSet.pair_mem_prod.mp (hrepFunc.1 hf₂p)).2
    have hmemU : ultMemSet I f₂ f₁ ∈ U := by
      have hd := hdesc n
      rw [hrep_class (n + 1), hrep_class n] at hd
      exact (pair_ultClass_mem_ultEps_iff hzf hFilt hVM hf₂F hf₁F).mp hd
    refine ⟨ultMemSet I f₂ f₁, ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hmemU⟩, ⟨_, htr.mem_of_mem hωM ha⟩,
       ⟨_, htr.mem_of_mem hUM hmemU⟩, rfl, ⟨_, htr.mem_of_mem hωM hn1ω⟩,
       ⟨f₁, htr.mem_of_mem hFM hf₁F⟩, ⟨f₂, htr.mem_of_mem hFM hf₂F⟩,
       hn1, hf₁p, hf₂p, fun _ ↦ Iff.rfl⟩, fun B hB ↦ ?_⟩
    obtain ⟨_, a', B', hEq, b', f₁', f₂', hb', h1', h2', hBIff⟩ := ZFSet.mem_sep.mp hB
    obtain ⟨haEq, hBEq⟩ := ZFSet.pair_injective hEq
    have hbEq : b'.val = ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by rw [hb', ← haEq, hn1]
    have ef1 : f₁'.val = f₁ :=
      (ZFSet.zfApp_eq_of_pair_mem hrepFunc.isZFPartialFunc (haEq ▸ h1')).symm
    have ef2 : f₂'.val = f₂ :=
      (ZFSet.zfApp_eq_of_pair_mem hrepFunc.isZFPartialFunc (hbEq ▸ h2')).symm
    refine ZFSet.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have hsM : s ∈ M := htr.mem_of_mem (pfa_pairR_mem htr (htr.mem_of_mem hGM hB)) hs
      exact ef1 ▸ ef2 ▸ (hBIff ⟨s, hsM⟩).mp (hBEq ▸ hs)
    · have hsM : s ∈ M := htr.mem_of_mem (htr.mem_of_mem hUM hmemU) hs
      exact hBEq.symm ▸ (hBIff ⟨s, hsM⟩).mpr (ef1.symm ▸ ef2.symm ▸ hs)
  obtain ⟨s, hs⟩ := nonempty_of_mem_filter hProp (hcomp G hGM hGfunc)
  obtain ⟨hsI, hall⟩ := ZFSet.mem_sep.mp hs
  let val : ℕ → ZFSet.{u} := fun n ↦ ZFSet.zfApp (ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet) s
  have hstep : ∀ n : ℕ, val (n + 1) ∈ val n := fun n ↦ by
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
    obtain ⟨A, hnA, _⟩ := hGfunc.2 (n : Ordinal.{u}).toZFSet hnω
    have hsA := hall (n : Ordinal.{u}) (Ordinal.natCast_lt_omega0 n) A hnA
    obtain ⟨_, a', A', hEq, b', f₁', f₂', hb', h1', h2', hAIff⟩ := ZFSet.mem_sep.mp hnA
    obtain ⟨haEq, hAEq⟩ := ZFSet.pair_injective hEq
    have hn1 : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
        insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hbEq : b'.val = ((n + 1 : ℕ) : Ordinal.{u}).toZFSet := by rw [hb', ← haEq, hn1]
    have ef1 : f₁'.val = ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hrepFunc.isZFPartialFunc (haEq ▸ h1')).symm
    have ef2 : f₂'.val = ZFSet.zfApp rep ((n + 1 : ℕ) : Ordinal.{u}).toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hrepFunc.isZFPartialFunc (hbEq ▸ h2')).symm
    have hsm : s ∈ ultMemSet I f₂'.val f₁'.val :=
      (hAIff ⟨s, htr.mem_of_mem hIM hsI⟩).mp (hAEq ▸ hsA)
    obtain ⟨_, y, z, hsy, hsz, hyz⟩ := mem_ultMemSet_iff.mp hsm
    have hf₁F : ZFSet.zfApp rep (n : Ordinal.{u}).toZFSet ∈ F := zfApp_mem_of_isFunc hrepFunc hnω
    have hf₂F : ZFSet.zfApp rep ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ F :=
      zfApp_mem_of_isFunc hrepFunc hn1ω
    have ey : y = val (n + 1) :=
      (ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hf₂F).1.isZFPartialFunc (ef2 ▸ hsy)).symm
    have ez : z = val n :=
      (ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hf₁F).1.isZFPartialFunc (ef1 ▸ hsz)).symm
    exact ey ▸ ez ▸ hyz
  have hno : ∀ x : ZFSet.{u}, ∀ n : ℕ, val n = x → False := fun x ↦ by
    induction x using wellFounded_mem.induction with
    | h x ih =>
      intro n hEq
      exact ih (val (n + 1)) (hEq ▸ hstep n) (n + 1) rfl
  exact hno (val 0) 0 rfl

/-- Bundled internal Mostowski collapse `(N, π, j)` of the set-sized ultrapower `Ult(V, U)`
inside `M`. -/
structure UltCollapse (M : ZFClass.{u}) (I U V : ZFSet.{u}) where
  /-- The transitive Mostowski collapse of the internal ultrapower `Ult(V, U)`. -/
  N : ZFSet.{u}
  hNM : N ∈ M
  hNtr : N.IsTransitive
  /-- The Mostowski collapsing bijection from the quotient `ultQuot` onto `N`. -/
  π : ZFSet.{u}
  hπM : π ∈ M
  hπBij : ZFSet.IsZFBijection (ultQuot M I U (funcSpaceM M I V)) N π
  hπIso : ∀ a ∈ ultQuot M I U (funcSpaceM M I V),
    ∀ b ∈ ultQuot M I U (funcSpaceM M I V),
      ZFSet.pair a b ∈ ultEps M I U (funcSpaceM M I V) ↔
        ZFSet.zfApp π a ∈ ZFSet.zfApp π b
  /-- The elementary embedding `j : V → N` induced by constant functions. -/
  j : ZFSet.{u}
  hjM : j ∈ M
  hjFunc : ZFSet.IsFunc V N j
  hjVal : ∀ a ∈ V,
    ZFSet.zfApp j a = ZFSet.zfApp π (ultClass I U (funcSpaceM M I V) (I.prod {a}))

/-- Collapsed value `[f]_U ↦ π([f]_U)` of a function `f ∈ funcSpaceM M I V`. -/
@[expose] noncomputable def UltCollapse.val {M : ZFClass.{u}} {I U V : ZFSet.{u}}
    (uc : UltCollapse M I U V) (f : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.zfApp uc.π (ultClass I U (funcSpaceM M I V) f)

/-- Elementary embedding evaluation `a ↦ j(a)` on `V`. -/
@[expose] noncomputable def UltCollapse.jApp {M : ZFClass.{u}} {I U V : ZFSet.{u}}
    (uc : UltCollapse M I U V) (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.zfApp uc.j a

theorem UltCollapse.val_mem_N {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f : ZFSet.{u}}
    (hIM : I ∈ M) (hUM : U ∈ M) (hVM : V ∈ M)
    (uc : UltCollapse M I U V) (hf : f ∈ funcSpaceM M I V) : uc.val f ∈ uc.N := by
  have hFM : funcSpaceM M I V ∈ M := hM.funcSpaceM_mem hIM hVM
  have hcQ : ultClass I U (funcSpaceM M I V) f ∈ ultQuot M I U (funcSpaceM M I V) :=
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
      ultClass_mem hM hIM hUM hFM (mem_funcSpaceM_iff.mp hf).2⟩, f, hf, rfl⟩
  exact zfApp_mem_of_isFunc uc.hπBij.1 hcQ

theorem UltCollapse.jApp_mem_N {M : ZFClass.{u}} {I U V a : ZFSet.{u}}
    (uc : UltCollapse M I U V) (ha : a ∈ V) : uc.jApp a ∈ uc.N :=
  zfApp_mem_of_isFunc uc.hjFunc ha

theorem UltCollapse.jApp_eq_val_const {M : ZFClass.{u}} {I U V a : ZFSet.{u}}
    (uc : UltCollapse M I U V) (ha : a ∈ V) :
    uc.jApp a = uc.val (I.prod {a}) := uc.hjVal a ha

theorem UltCollapse.val_eq_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f g : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hVM : V ∈ M) (uc : UltCollapse M I U V)
    (hf : f ∈ funcSpaceM M I V) (hg : g ∈ funcSpaceM M I V) :
    uc.val f = uc.val g ↔ ultEqSet I f g ∈ U := by
  have ⟨hUM, hIM, _, _, _, _⟩ := hU
  have hFM : funcSpaceM M I V ∈ M := hM.funcSpaceM_mem hIM hVM
  have hcfQ : ultClass I U (funcSpaceM M I V) f ∈ ultQuot M I U (funcSpaceM M I V) :=
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
      ultClass_mem hM hIM hUM hFM (mem_funcSpaceM_iff.mp hf).2⟩, f, hf, rfl⟩
  have hcgQ : ultClass I U (funcSpaceM M I V) g ∈ ultQuot M I U (funcSpaceM M I V) :=
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
      ultClass_mem hM hIM hUM hFM (mem_funcSpaceM_iff.mp hg).2⟩, g, hg, rfl⟩
  rw [← ultClass_eq_iff hM hU hf hg]
  constructor
  · intro hEq
    exact uc.hπBij.2.1 _ hcfQ _ hcgQ (uc.val f)
      (pair_zfApp_mem_of_isFunc uc.hπBij.1 hcfQ)
      (hEq ▸ pair_zfApp_mem_of_isFunc uc.hπBij.1 hcgQ)
  · intro hEq; exact congrArg (ZFSet.zfApp uc.π) hEq

theorem UltCollapse.val_mem_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {I U V f g : ZFSet.{u}}
    (hU : M.IsModelFilterOn U I) (hVM : V ∈ M) (uc : UltCollapse M I U V)
    (hf : f ∈ funcSpaceM M I V) (hg : g ∈ funcSpaceM M I V) :
    uc.val f ∈ uc.val g ↔ ultMemSet I f g ∈ U := by
  have ⟨hUM, hIM, _, _, _, _⟩ := hU
  have hFM : funcSpaceM M I V ∈ M := hM.funcSpaceM_mem hIM hVM
  have hcfQ : ultClass I U (funcSpaceM M I V) f ∈ ultQuot M I U (funcSpaceM M I V) :=
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
      ultClass_mem hM hIM hUM hFM (mem_funcSpaceM_iff.mp hf).2⟩, f, hf, rfl⟩
  have hcgQ : ultClass I U (funcSpaceM M I V) g ∈ ultQuot M I U (funcSpaceM M I V) :=
    ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
      ultClass_mem hM hIM hUM hFM (mem_funcSpaceM_iff.mp hg).2⟩, g, hg, rfl⟩
  exact (uc.hπIso _ hcfQ _ hcgQ).symm.trans (pair_ultClass_mem_ultEps_iff hM hU hVM hf hg)

theorem UltCollapse.exists_rep {M : ZFClass.{u}} {I U V : ZFSet.{u}}
    (uc : UltCollapse M I U V) {y : ZFSet.{u}} (hy : y ∈ uc.N) :
    ∃ f ∈ funcSpaceM M I V, uc.val f = y := by
  obtain ⟨c, hcQ, hcy⟩ := uc.hπBij.2.2 y hy
  obtain ⟨_, f, hfF, rfl⟩ := ZFSet.mem_sep.mp hcQ
  exact ⟨f, hfF, ZFSet.zfApp_eq_of_pair_mem uc.hπBij.1.isZFPartialFunc hcy⟩

/-- Existence of the internal Mostowski collapse `(N, π, j)` of `Ult(V, U)` inside `M` for any
internal countably complete (`ω₁`-complete) ultrafilter `U` on `I ∈ M`. -/
theorem exists_ultCollapse {M : ZFClass.{u}} (hM : M.IsZFCModel) {I U V : ZFSet.{u}}
    (hU : IsModelCountablyCompleteUltrafilterOn M U I)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V) :
    Nonempty (UltCollapse M I U V) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hUltra : M.IsModelUltrafilterOn U I := hU.1
  have hCC : IsModelCountablyCompleteFilterOn M U I := hU.2
  obtain ⟨hUM, hIM, _, _, _, _⟩ := hUltra.1.1
  let F := funcSpaceM M I V
  have hFM : F ∈ M := hzf.funcSpaceM_mem hIM hVM
  have hQM : ultQuot M I U F ∈ M := ultQuot_mem hzf hIM hUM hFM
  have hEM : ultEps M I U F ∈ M := ultEps_mem hzf hIM hUM hFM
  obtain ⟨N, hNM, hNtr, π, hπM, hπBij, hπIso⟩ :=
    hzf.exists_mostowski_collapse hQM hEM (ult_isModelWellFounded hM hCC hVM)
      (ult_extensional hM hUltra hVM hVtr hempV)
  let j := (V.prod N).sep fun w ↦
    ∃ a ∈ V, ∃ y ∈ N, w = ZFSet.pair a y ∧
      ZFSet.pair (ultClass I U F (I.prod {a})) y ∈ π
  have hjM : j ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val]
      constructor
      · rintro ⟨a, haV, y, hyN, hw, hπp⟩
        have haM : a ∈ M := htr.mem_of_mem hVM haV
        let ca := I.prod {a}
        have hcaM : ca ∈ M := hrud.prod_mem hIM (hrud.singleton_mem haM)
        refine ⟨⟨a, haM⟩, haV, ⟨y, htr.mem_of_mem hNM hyN⟩, hyN, hw,
          ⟨{a}, hrud.singleton_mem haM⟩, ⟨ca, hcaM⟩,
          ⟨_, ultClass_mem hzf hIM hUM hFM hcaM⟩,
          by ext; simp, rfl, fun _ ↦ mem_ultClass_iff, hπp⟩
      · rintro ⟨a, haV, y, hyN, hw, s, ca, c, hsEq, hcaEq, hcIff, hπp⟩
        have hs1 : s.val = {a.val} := hsEq.trans (by ext; simp)
        have hca : ca.val = I.prod {a.val} := by rw [hcaEq, hs1]
        have hc : c.val = ultClass I U F (I.prod {a.val}) := ZFSet.ext fun g ↦ by
          rw [mem_ultClass_iff]
          exact ⟨fun hg ↦ hca ▸ (hcIff ⟨g, htr.mem_of_mem c.property hg⟩).mp hg,
            fun ⟨hgF, hU'⟩ ↦ (hcIff ⟨g, htr.mem_of_mem hFM hgF⟩).mpr ⟨hgF, hca.symm ▸ hU'⟩⟩
        exact ⟨a.val, haV, y.val, hyN, hw, hc ▸ hπp⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨V, hVM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨N, hNM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| ModelDef.ex <| ModelDef.ex <|
        ((uDef_isUpair.toModelDef htr).relabel ![4, 4, 2]).and <|
        (((uDef_isProd.toModelDef htr).fix ⟨I, hIM⟩).relabel ![2, 1]).and <|
        (ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
          (ModelDef.of_mem_const 0 ⟨F, hFM⟩).and
            ((mDef_ultEqSet_mem_U hzf hIM hUM).relabel ![2, 0])).and
        (mDef_pairMem_const htr ⟨π, hπM⟩ 0 3)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hVM hNM)
  have hjPair : ∀ a y, ZFSet.pair a y ∈ j ↔
      a ∈ V ∧ y ∈ N ∧ ZFSet.pair (ultClass I U F (I.prod {a})) y ∈ π := fun a y ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hy⟩, a', _, y', _, hEq, hπp⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨ha, hy, hπp⟩
    · rintro ⟨ha, hy, hπp⟩
      exact ⟨⟨ha, hy⟩, a, ha, y, hy, rfl, hπp⟩
  have hjFunc : ZFSet.IsFunc V N j := by
    refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
    have haM : a ∈ M := htr.mem_of_mem hVM ha
    have hcaFunc : ZFSet.IsFunc I V (I.prod {a}) :=
      ⟨fun w hw ↦ by
          obtain ⟨s, hs, t, ht, rfl⟩ := ZFSet.mem_prod.mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mp ht ▸ ha⟩,
       fun s hs ↦ ⟨a, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
         fun y hy ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2⟩⟩
    have hcaF : I.prod {a} ∈ F :=
      mem_funcSpaceM_iff.mpr ⟨hcaFunc, hrud.prod_mem hIM (hrud.singleton_mem haM)⟩
    have hcQ : ultClass I U F (I.prod {a}) ∈ ultQuot M I U F := ZFSet.mem_sep.mpr
      ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset,
        ultClass_mem hzf hIM hUM hFM (mem_funcSpaceM_iff.mp hcaF).2⟩, _, hcaF, rfl⟩
    obtain ⟨y, hcy, hyuniq⟩ := hπBij.1.2 _ hcQ
    have hyN : y ∈ N := (ZFSet.pair_mem_prod.mp (hπBij.1.1 hcy)).2
    exact ⟨y, (hjPair a y).mpr ⟨ha, hyN, hcy⟩, fun y' hy' ↦ hyuniq y' ((hjPair a y').mp hy').2.2⟩
  refine ⟨⟨N, hNM, hNtr, π, hπM, hπBij, hπIso, j, hjM, hjFunc, fun a ha ↦ ?_⟩⟩
  have hap : ZFSet.pair a (ZFSet.zfApp j a) ∈ j := pair_zfApp_mem_of_isFunc hjFunc ha
  exact (ZFSet.zfApp_eq_of_pair_mem hπBij.1.isZFPartialFunc ((hjPair a _).mp hap).2.2).symm

end SetUltrapower

end PaperLib.SetTheory
