module

public import PaperLib.SetTheory.IteratedProperForcing.ModelLos

/-!
# Supercompact Embeddings, Critical Point, and `λ`-Closure inside `M`

This module develops the core structural properties of the internal Mostowski collapse
`uc : UltCollapse M Psub U V` of a supercompact ultrapower `Ult(V, U)` over a transitive `ZFC`
ground model `M`:

1. **`UniformDef` transfer**: `UltCollapse.los_uniformDef` and `UltCollapse.elementary_uniformDef`,
   immediately transferring ordinals, ordered pairs, functions, and evaluations.
2. **Critical point `κ` and `j ↾ H_κ = id`**: `jApp_eq_self_of_trcl_card_lt`, `jApp_ord_eq_self`,
   `jApp_eq_self_of_mem_rankSlice_kappa`, `val_traceKappa`, `kappa_mem_jApp_kappa`, and
   `jApp_restrict_kappa_eq`.
3. **`λ`-closure (`N^λ ⊆ N`)**: `mDef_uc_val`, `exists_surjection_of_modelCard_le`,
   `exists_diag_func`, `exists_index_of_diag_mem`, `exists_rep_of_trcl_card_le`, and
   `mem_N_of_trcl_card_le`.
-/

@[expose] public section

open FirstOrder Language ZFClass

universe u

section RankAndUniform

namespace ZFClass

open PaperLib.SetTheory

theorem rankSlice_isTransitive {M : ZFClass.{u}} (htr : M.IsTransitiveClass) (θ : Ordinal.{u}) :
    (rankSlice M θ).IsTransitive := fun _ hy _ hxy ↦
  let ⟨hyr, hyM⟩ := mem_rankSlice_iff.mp hy
  mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hxy).trans (ZFSet.mem_vonNeumann.mp hyr)),
     htr.mem_of_mem hyM hxy⟩

theorem empty_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFModel) {θ : Ordinal.{u}} (hθ : 0 < θ) :
    (∅ : ZFSet.{u}) ∈ rankSlice M θ :=
  mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (by simpa using hθ), hM.isRudimentaryClosed.1⟩

theorem ord_mem_rankSlice {M : ZFClass.{u}} {α θ : Ordinal.{u}} (hαM : α.toZFSet ∈ M)
    (hαθ : α < θ) : α.toZFSet ∈ rankSlice M θ :=
  mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (by simpa [Ordinal.rank_toZFSet] using hαθ), hαM⟩

theorem rankSlice_subset_of_le {M : ZFClass.{u}} {θ₁ θ₂ : Ordinal.{u}} (hle : θ₁ ≤ θ₂) :
    rankSlice M θ₁ ⊆ rankSlice M θ₂ := fun _ hz ↦
  let ⟨hzr, hzM⟩ := mem_rankSlice_iff.mp hz
  mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp hzr).trans_le hle), hzM⟩

theorem pair_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFModel) {α : Ordinal.{u}}
    {a b : ZFSet.{u}} (ha : a ∈ rankSlice M α) (hb : b ∈ rankSlice M α) :
    ZFSet.pair a b ∈ rankSlice M (α + 2) := by
  have hrud := hM.isRudimentaryClosed
  obtain ⟨har, haM⟩ := mem_rankSlice_iff.mp ha
  obtain ⟨hbr, hbM⟩ := mem_rankSlice_iff.mp hb
  have h1 : ({a} : ZFSet.{u}).rank ≤ α :=
    ZFSet.subset_vonNeumann.mp fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ har
  have h2 : ({a, b} : ZFSet.{u}).rank ≤ α :=
    ZFSet.subset_vonNeumann.mp fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact har
      · exact ZFSet.mem_singleton.mp hz' ▸ hbr
  have hp : (ZFSet.pair a b).rank ≤ α + 1 :=
    ZFSet.subset_vonNeumann.mp fun z hz ↦ by
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le h1)
      · exact ZFSet.mem_singleton.mp hz' ▸ ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le h2)
  have hlt : α + 1 < α + 2 := by
    rw [show α + 2 = (α + 1) + 1 by rw [add_assoc]; norm_num]
    exact Order.lt_succ _
  exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hp.trans_lt hlt), hrud.pair_mem haM hbM⟩

theorem setClass_isTransitiveClass {V : ZFSet.{u}} (hV : V.IsTransitive) :
    (setClass V).IsTransitiveClass :=
  fun x hx _ hy ↦ hV x hx hy

/-- Patch a function `g` on `A ⊆ D` with default value `d₀ ∈ B` outside `A`. -/
noncomputable def patchFunc (D B A g d₀ : ZFSet.{u}) : ZFSet.{u} :=
  (D.prod B).sep fun p ↦
    ∃ s y, p = ZFSet.pair s y ∧ ((s ∈ A ∧ ZFSet.pair s y ∈ g) ∨ (s ∉ A ∧ y = d₀))

@[simp]
theorem mem_patchFunc_iff {D B A g d₀ p : ZFSet.{u}} :
    p ∈ patchFunc D B A g d₀ ↔
      p ∈ D.prod B ∧ ∃ s y, p = ZFSet.pair s y ∧
        ((s ∈ A ∧ ZFSet.pair s y ∈ g) ∨ (s ∉ A ∧ y = d₀)) := ZFSet.mem_sep

theorem patchFunc_mem {M : ZFClass.{u}} (hM : M.IsZFModel) {D B A g d₀ : ZFSet.{u}}
    (hDM : D ∈ M) (hBM : B ∈ M) (hAM : A ∈ M) (hgM : g ∈ M) (hd₀M : d₀ ∈ M) :
    patchFunc D B A g d₀ ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  exact (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val, Subtype.ext_iff]
    constructor
    · rintro ⟨s, y, hp, hdisj⟩
      have hpair := hp ▸ (xs 0).property
      exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨y, pfa_pairR_mem htr hpair⟩, hp, hdisj⟩
    · rintro ⟨s, y, hp, hdisj⟩; exact ⟨s.val, y.val, hp, hdisj⟩) <|
    ModelDef.ex <| ModelDef.ex <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ((ModelDef.of_mem_const 1 ⟨A, hAM⟩).and (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0)).or <|
      ((ModelDef.of_mem_const 1 ⟨A, hAM⟩).not.and (ModelDef.of_const_eq 0 ⟨d₀, hd₀M⟩))).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hDM hBM)

theorem patchFunc_isFunc {D B A g d₀ : ZFSet.{u}} (hd₀ : d₀ ∈ B)
    (hA : ∀ s ∈ A, s ∈ D → ∃! y, ZFSet.pair s y ∈ g ∧ y ∈ B)
    (hpf : ∀ s ∈ A, ∀ y₁ y₂, ZFSet.pair s y₁ ∈ g → ZFSet.pair s y₂ ∈ g → y₁ = y₂) :
    ZFSet.IsFunc D B (patchFunc D B A g d₀) := by
  refine ⟨ZFSet.sep_subset, fun s hsD ↦ ?_⟩
  by_cases hsA : s ∈ A
  · obtain ⟨y, ⟨hsy, hyB⟩, _⟩ := hA s hsA hsD
    refine ⟨y, mem_patchFunc_iff.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hsD, hyB⟩, s, y, rfl, .inl ⟨hsA, hsy⟩⟩, fun y' hy' ↦ ?_⟩
    obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp hy'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rcases hdisj with ⟨_, hsy'⟩ | ⟨hn, _⟩
    · exact hpf s hsA y' y hsy' hsy
    · exact (hn hsA).elim
  · refine ⟨d₀, mem_patchFunc_iff.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hsD, hd₀⟩, s, d₀, rfl, .inr ⟨hsA, rfl⟩⟩, fun y' hy' ↦ ?_⟩
    obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp hy'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rcases hdisj with ⟨hm, _⟩ | ⟨_, hEq0⟩
    · exact (hsA hm).elim
    · exact hEq0

/-- Constant function `s ↦ a` on `Psub` into `V`. -/
theorem constFunc_mem_funcSpaceM {M : ZFClass.{u}} (hM : M.IsZFModel) {Psub V a : ZFSet.{u}}
    (hPsub : Psub ∈ M) (hVM : V ∈ M) (ha : a ∈ V) :
    Psub.prod {a} ∈ funcSpaceM M Psub V :=
  mem_funcSpaceM_iff.mpr
    ⟨⟨fun w hw ↦ by
        obtain ⟨s, hs, t, ht, rfl⟩ := ZFSet.mem_prod.mp hw
        exact ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mp ht ▸ ha⟩,
      fun s hs ↦ ⟨a, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
        fun _ hy ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2⟩⟩,
     hM.isRudimentaryClosed.prod_mem hPsub
       (hM.isRudimentaryClosed.singleton_mem (hM.isTransitiveClass.mem_of_mem hVM ha))⟩

theorem zfApp_constFunc {M : ZFClass.{u}} (hM : M.IsZFModel) {Psub V a s : ZFSet.{u}}
    (hPsub : Psub ∈ M) (hVM : V ∈ M) (ha : a ∈ V) (hs : s ∈ Psub) :
    ZFSet.zfApp (Psub.prod {a}) s = a :=
  ZFSet.zfApp_eq_of_pair_mem
    (mem_funcSpaceM_iff.mp (constFunc_mem_funcSpaceM hM hPsub hVM ha)).1.isZFPartialFunc
    (ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩)

end ZFClass

namespace PaperLib.SetTheory

/-- Transfer any `UniformDef IsTransitiveClass` predicate via Łoś's theorem. -/
theorem UltCollapse.los_uniformDef {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) {k : ℕ}
    {P : ∀ N : ZFClass.{u}, (Fin k → N) → Prop} (hP : UniformDef IsTransitiveClass k P)
    (fs : Fin k → ZFSet.{u}) (hfs : ∀ i, fs i ∈ funcSpaceM M Psub V) :
    P (setClass uc.N)
        (fun i ↦ ⟨uc.val (fs i), uc.val_mem_N hM.isZFModel hU.Psub_mem hU.U_mem hVM (hfs i)⟩) ↔
      Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        P (setClass V) (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)) ∈ U := by
  obtain ⟨φ, hφ⟩ := hP
  let gs0 : Fin 0 → ZFSet.{u} := fun j ↦ j.elim0
  have hgs0 : ∀ j : Fin 0, gs0 j ∈ funcSpaceM M Psub V := fun j ↦ j.elim0
  have hLos := uc.los hM hU hVM hempV φ fs gs0 hfs hgs0
  have h0 : (fun j : Fin 0 ↦
        ⟨uc.val (gs0 j), uc.val_mem_N hM.isZFModel hU.Psub_mem hU.U_mem hVM (hgs0 j)⟩ :
        Fin 0 → setClass uc.N) = default :=
    Subsingleton.elim _ _
  rw [h0] at hLos
  rw [hφ (setClass uc.N) (setClass_isTransitiveClass uc.hNtr), Formula.Realize, hLos]
  have hEq : Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
      BoundedFormula.Realize (M := setClass V) φ
        (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs0 j) s,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0 j)).1 hs⟩)) =
      Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        P (setClass V) (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
          zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)) :=
    ZFSet.ext fun s ↦ by
      simp only [ZFSet.mem_sep]
      refine and_congr_right fun hs ↦ ⟨fun ⟨_, h⟩ ↦ ⟨hs, ?_⟩, fun ⟨_, h⟩ ↦ ⟨hs, ?_⟩⟩
      · rw [hφ (setClass V) (setClass_isTransitiveClass hVtr), Formula.Realize]
        exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).mp h
      · rw [hφ (setClass V) (setClass_isTransitiveClass hVtr), Formula.Realize] at h
        exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).mp h
  rw [hEq]

/-- Transfer any `UniformDef IsTransitiveClass` predicate across `j : V → uc.N`. -/
theorem UltCollapse.elementary_uniformDef {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) {k : ℕ}
    {P : ∀ N : ZFClass.{u}, (Fin k → N) → Prop} (hP : UniformDef IsTransitiveClass k P)
    (a : Fin k → setClass V) :
    P (setClass V) a ↔
      P (setClass uc.N) (fun i ↦ ⟨uc.jApp (a i).val, uc.jApp_mem_N (a i).property⟩) := by
  obtain ⟨φ, hφ⟩ := hP
  rw [hφ (setClass V) (setClass_isTransitiveClass hVtr),
    hφ (setClass uc.N) (setClass_isTransitiveClass uc.hNtr)]
  exact uc.elementary hM hU hVM hempV φ a

theorem UltCollapse.jApp_isOrdinal {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V a : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) (ha : a ∈ V) (hord : a.IsOrdinal) :
    (uc.jApp a).IsOrdinal :=
  (uc.elementary_uniformDef hM hU hVM hVtr hempV uDef_isOrd ![⟨a, ha⟩]).mp hord

theorem UltCollapse.jApp_mem_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam : Ordinal.{u}}
    {Psub U V a b : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (uc : UltCollapse M Psub U V) (ha : a ∈ V) (hb : b ∈ V) :
    uc.jApp a ∈ uc.jApp b ↔ a ∈ b := by
  rw [uc.jApp_eq_val_const ha, uc.jApp_eq_val_const hb,
    uc.val_mem_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hU) hVM
      (constFunc_mem_funcSpaceM hM hU.Psub_mem hVM ha)
      (constFunc_mem_funcSpaceM hM hU.Psub_mem hVM hb)]
  constructor
  · intro hUmem
    obtain ⟨s, hs⟩ := hU.nonempty_of_mem hUmem
    obtain ⟨_, y, z, hsy, hsz, hyz⟩ := mem_ultMemSet_iff.mp hs
    have hy : y = a := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hsy).2
    have hz : z = b := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hsz).2
    exact hy ▸ hz ▸ hyz
  · intro hab
    have hEq : ultMemSet Psub (Psub.prod {a}) (Psub.prod {b}) = Psub := ZFSet.ext fun s ↦
      ⟨fun h ↦ (mem_ultMemSet_iff.mp h).1, fun hs ↦ mem_ultMemSet_iff.mpr
        ⟨hs, a, b, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
          ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩, hab⟩⟩
    rw [hEq]; exact hU.Psub_mem_U

theorem UltCollapse.jApp_eq_iff {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam : Ordinal.{u}}
    {Psub U V a b : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (uc : UltCollapse M Psub U V) (ha : a ∈ V) (hb : b ∈ V) :
    uc.jApp a = uc.jApp b ↔ a = b := by
  rw [uc.jApp_eq_val_const ha, uc.jApp_eq_val_const hb,
    uc.val_eq_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hU) hVM
      (constFunc_mem_funcSpaceM hM hU.Psub_mem hVM ha)
      (constFunc_mem_funcSpaceM hM hU.Psub_mem hVM hb)]
  constructor
  · intro hUeq
    obtain ⟨s, hs⟩ := hU.nonempty_of_mem hUeq
    obtain ⟨_, y, hsy, hsy'⟩ := mem_ultEqSet_iff.mp hs
    exact (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hsy).2).symm.trans
      (ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hsy').2)
  · rintro rfl
    exact ultEqSet_refl (isModelFilterOn_of_isSupercompactMeasure hM hU)
      (mem_funcSpaceM_iff.mp (constFunc_mem_funcSpaceM hM hU.Psub_mem hVM ha)).1

theorem UltCollapse.jApp_pair {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V a b : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) (hp : ZFSet.pair a b ∈ V) :
    uc.jApp (ZFSet.pair a b) = ZFSet.pair (uc.jApp a) (uc.jApp b) := by
  have ha : a ∈ V := pfa_pairL_mem (setClass_isTransitiveClass hVtr) hp
  have hb : b ∈ V := pfa_pairR_mem (setClass_isTransitiveClass hVtr) hp
  exact (uc.elementary_uniformDef hM hU hVM hVtr hempV uDef_isPair
    ![⟨a, ha⟩, ⟨b, hb⟩, ⟨ZFSet.pair a b, hp⟩]).mp rfl

theorem UltCollapse.jApp_isFunc {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V A B f : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) (hA : A ∈ V) (hB : B ∈ V) (hf : f ∈ V)
    (hfunc : ZFSet.IsFunc A B f) :
    ZFSet.IsFunc (uc.jApp A) (uc.jApp B) (uc.jApp f) :=
  (uc.elementary_uniformDef hM hU hVM hVtr hempV uDef_isFunc ![⟨A, hA⟩, ⟨B, hB⟩, ⟨f, hf⟩]).mp hfunc

theorem UltCollapse.jApp_zfApp {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V A B f a : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) (hA : A ∈ V) (hB : B ∈ V) (hf : f ∈ V)
    (hfunc : ZFSet.IsFunc A B f) (ha : a ∈ A) :
    uc.jApp (ZFSet.zfApp f a) = ZFSet.zfApp (uc.jApp f) (uc.jApp a) := by
  have hp : ZFSet.pair a (ZFSet.zfApp f a) ∈ f := pair_zfApp_mem_of_isFunc hfunc ha
  have hpV : ZFSet.pair a (ZFSet.zfApp f a) ∈ V := hVtr f hf hp
  have hmemN : ZFSet.pair (uc.jApp a) (uc.jApp (ZFSet.zfApp f a)) ∈ uc.jApp f := by
    rw [← uc.jApp_pair hM hU hVM hVtr hempV hpV]
    exact (uc.jApp_mem_iff hM.isZFModel hU hVM hpV hf).mpr hp
  exact (ZFSet.zfApp_eq_of_pair_mem
    (uc.jApp_isFunc hM hU hVM hVtr hempV hA hB hf hfunc).isZFPartialFunc hmemN).symm

theorem UltCollapse.val_pair {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V f g h : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V)
    (hf : f ∈ funcSpaceM M Psub V) (hg : g ∈ funcSpaceM M Psub V) (hh : h ∈ funcSpaceM M Psub V)
    (heq : ∀ s ∈ Psub, ZFSet.zfApp h s = ZFSet.pair (ZFSet.zfApp f s) (ZFSet.zfApp g s)) :
    uc.val h = ZFSet.pair (uc.val f) (uc.val g) := by
  have hlos := (uc.los_uniformDef hM hU hVM hVtr hempV uDef_isPair ![f, g, h]
    (fun i ↦ by fin_cases i <;> assumption)).mpr
  have hS : Psub.sep (fun s ↦ ∃ _ : s ∈ Psub,
      ZFSet.zfApp h s = ZFSet.pair (ZFSet.zfApp f s) (ZFSet.zfApp g s)) = Psub :=
    ZFSet.ext fun s ↦ ⟨fun h ↦ ZFSet.sep_subset h, fun hs ↦ ZFSet.mem_sep.mpr ⟨hs, hs, heq s hs⟩⟩
  refine hlos ?_
  change Psub.sep (fun s ↦ ∃ _ : s ∈ Psub,
    ZFSet.zfApp h s = ZFSet.pair (ZFSet.zfApp f s) (ZFSet.zfApp g s)) ∈ U
  rw [hS]; exact hU.Psub_mem_U

end PaperLib.SetTheory

end RankAndUniform

section CriticalPoint

namespace PaperLib.SetTheory

/-- Every set `x ∈ V` with `M.modelCard (ZFSet.trcl {x}) < κ` is fixed by `uc.jApp`. -/
theorem UltCollapse.jApp_eq_self_of_trcl_card_lt {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (uc : UltCollapse M Psub U V) :
    ∀ x ∈ V, M.modelCard (ZFSet.trcl {x}) < κ → uc.jApp x = x := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hUfilt : M.IsModelFilterOn U Psub := isModelFilterOn_of_isSupercompactMeasure hzf hU
  intro x
  induction x using wellFounded_mem.induction with
  | h x ih =>
    intro hxV hxCard
    have hxM : x ∈ M := htr.mem_of_mem hVM hxV
    have htrclM : ZFSet.trcl {x} ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
    have hsub_trcl : x ⊆ ZFSet.trcl {x} := fun y hy ↦
      (ZFSet.isTransitive_trcl {x}) x (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)) hy
    have hylt : ∀ y ∈ x, uc.jApp y = y := fun y hy ↦ by
      have hyV : y ∈ V := hVtr x hxV hy
      have hySub : ZFSet.trcl {y} ⊆ ZFSet.trcl {x} :=
        ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x})
          (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hsub_trcl hy)
      have hyCard : M.modelCard (ZFSet.trcl {y}) < κ :=
        (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem (htr.mem_of_mem hxM hy)))
          htrclM hySub).trans_lt hxCard
      exact ih y hy hyV hyCard
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzN : z ∈ uc.N := uc.hNtr _ (uc.jApp_mem_N hxV) hz
      obtain ⟨g, hgF, rfl⟩ := uc.exists_rep hzN
      obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
      have hmemU : ultMemSet Psub g (Psub.prod {x}) ∈ U := by
        rw [uc.jApp_eq_val_const hxV] at hz
        exact (uc.val_mem_iff hzf hUfilt hVM hgF
          (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hxV)).mp hz
      let A := ultMemSet Psub g (Psub.prod {x})
      have hAM : A ∈ M :=
        ultMemSet_mem hzf hU.Psub_mem hgM (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem hxM))
      obtain ⟨s₀, hs₀⟩ := hU.nonempty_of_mem hmemU
      obtain ⟨_, x₀, x', _, hs₀x', hx₀x'⟩ := mem_ultMemSet_iff.mp hs₀
      have hx₀x : x₀ ∈ x := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hs₀x').2 ▸ hx₀x'
      have hx₀M : x₀ ∈ M := htr.mem_of_mem hxM hx₀x
      let g' := patchFunc Psub x A g x₀
      have hg'M : g' ∈ M := patchFunc_mem hzf hU.Psub_mem hxM hAM hgM hx₀M
      have hg'Func : ZFSet.IsFunc Psub x g' :=
        patchFunc_isFunc hx₀x (fun s hsA hsP ↦ by
          obtain ⟨_, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
          have hyx : y ∈ x := ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hsu).2 ▸ hyu
          exact ⟨y, ⟨hsy, hyx⟩, fun y' ⟨hsy', _⟩ ↦ (hgFunc.2 s hsP).unique hsy' hsy⟩)
          (fun s hsA y₁ y₂ h1 h2 ↦
            (hgFunc.2 s (mem_ultMemSet_iff.mp hsA).1).unique h1 h2)
      have hxCard' : M.modelCard x < κ :=
        (hM.modelCard_le_of_subset hxM htrclM hsub_trcl).trans_lt hxCard
      obtain ⟨y, hyx, hyU⟩ := hU.exists_mem_of_modelCard_lt hM hxM hxCard' hg'M hg'Func
      have hInt : A ∩ Psub.sep (fun s ↦ ZFSet.pair s y ∈ g') ∈ U :=
        hU.inter_mem hzf hmemU hyU
      have hEqU : ultEqSet Psub g (Psub.prod {y}) ∈ U :=
        hU.upward _ hInt _ (ultEqSet_mem hzf hU.Psub_mem hgM
          (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hxM hyx))))
          (fun s hs ↦ by
            obtain ⟨hsA, hsy'⟩ := ZFSet.mem_inter.mp hs
            obtain ⟨hsP, hpair⟩ := ZFSet.mem_sep.mp hsy'
            obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp hpair
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
            rcases hdisj with ⟨_, hsy⟩ | ⟨hn, _⟩
            · exact mem_ultEqSet_iff.mpr ⟨hsP, y, hsy,
                ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩⟩
            · exact (hn hsA).elim) (fun _ hs ↦ (mem_ultEqSet_iff.mp hs).1)
      have hval : uc.val g = uc.jApp y := by
        rw [uc.jApp_eq_val_const (hVtr x hxV hyx)]
        exact (uc.val_eq_iff hzf hUfilt hVM hgF
          (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM (hVtr x hxV hyx))).mpr hEqU
      exact (hval.trans (hylt y hyx)) ▸ hyx
    · have hzV : z ∈ V := hVtr x hxV hz
      rw [← hylt z hz]
      exact (uc.jApp_mem_iff hzf hU hVM hzV hxV).mpr hz

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

theorem modelCard_trcl_empty_lt {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ : Ordinal.{u}}
    (hκ : Ordinal.omega0 < κ) (hκM : κ.toZFSet ∈ M) :
    M.modelCard (ZFSet.trcl {(∅ : ZFSet.{u})}) < κ := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have h1lt : (1 : Ordinal.{u}) < κ :=
    (show (1 : Ordinal.{u}) < Ordinal.omega0 by simp).trans hκ
  have htrcl0 : ZFSet.trcl {(∅ : ZFSet.{u})} ⊆ (1 : Ordinal.{u}).toZFSet :=
    ZFSet.trcl_subset_of_isTransitive (ZFSet.isOrdinal_toZFSet 1).isTransitive
      (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸
        Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr zero_lt_one)
  have h1M : (1 : Ordinal.{u}).toZFSet ∈ M := hzf.ord_mem_of_lt h1lt hκM
  exact ((hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hrud.1)) h1M htrcl0).trans
    (hM.modelCard_toZFSet_le h1M)).trans_lt h1lt

end ZFClass

namespace PaperLib.SetTheory

theorem UltCollapse.jApp_empty {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hempV : (∅ : ZFSet.{u}) ∈ V)
    (uc : UltCollapse M Psub U V) :
    uc.jApp ∅ = ∅ :=
  uc.jApp_eq_self_of_trcl_card_lt hM hU hVM hVtr ∅ hempV
    (modelCard_trcl_empty_lt hM hU.omega0_lt hU.κ_card.1)

theorem UltCollapse.jApp_ord_eq_self {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (uc : UltCollapse M Psub U V)
    {α : Ordinal.{u}} (hακ : α < κ) (hαV : α.toZFSet ∈ V) :
    uc.jApp α.toZFSet = α.toZFSet := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hαM : α.toZFSet ∈ M := hzf.isTransitiveClass.mem_of_mem hVM hαV
  have htrcl : ZFSet.trcl {α.toZFSet} ⊆ (α + 1).toZFSet :=
    ZFSet.trcl_subset_of_isTransitive (ZFSet.isOrdinal_toZFSet (α + 1)).isTransitive
      (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ α))
  have hα1lt : α + 1 < κ := by
    by_contra! hge
    have hEq : α + 1 = κ := le_antisymm (Order.succ_le_of_lt hακ) hge
    have hαinf : Ordinal.omega0 ≤ α := by
      by_contra! hfin
      have hlt' : α + 1 < Ordinal.omega0 := by
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
        rw [show (n : Ordinal.{u}) + 1 = ((n + 1 : ℕ) : Ordinal.{u}) by simp]
        exact Ordinal.natCast_lt_omega0 (n + 1)
      exact not_lt_of_ge hge (hlt'.trans hU.omega0_lt)
    have hcard : M.modelCard (α + 1).toZFSet ≤ α := by
      have hEqU : (α + 1).toZFSet = α.toZFSet ∪ {α.toZFSet} := by
        rw [Ordinal.toZFSet_add_one]; ext z; simp [ZFSet.mem_insert_iff, or_comm]
      have h1M : ({α.toZFSet} : ZFSet.{u}) ∈ M := hrud.singleton_mem hαM
      let μ := M.modelCard α.toZFSet
      have hωμ : Ordinal.omega0 ≤ μ := by
        rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0]
        exact hM.modelCard_le_of_subset hzf.pfa_omega0_mem hαM
          (Ordinal.toZFSet_subset_toZFSet_iff.mpr hαinf)
      have hsub : M.modelCard ({α.toZFSet} : ZFSet.{u}) ≤ μ :=
        (hM.modelCard_le_iff_exists_injection h1M hαM).mpr
          ⟨({ZFSet.pair α.toZFSet ∅} : ZFSet.{u}),
            hrud.singleton_mem (hrud.pair_mem hαM hrud.1),
            ⟨⟨fun p hp ↦ by
                rw [ZFSet.mem_singleton.mp hp]
                exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl,
                  Ordinal.toZFSet_zero ▸
                    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hαinf)⟩,
              fun a ha ↦ ⟨∅, ZFSet.mem_singleton.mp ha ▸ ZFSet.mem_singleton.mpr rfl,
                fun y hy ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩⟩,
             fun a₁ ha₁ a₂ ha₂ _ _ _ ↦
               (ZFSet.mem_singleton.mp ha₁).trans (ZFSet.mem_singleton.mp ha₂).symm⟩⟩
      have hule := hM.modelCard_union_le hαM h1M hωμ
        (hM.isInnerModelCardinal_modelCard hαM) le_rfl hsub
      rw [← hEqU] at hule
      exact hule.trans (hM.modelCard_toZFSet_le hαM)
    have hκle : κ ≤ α := by
      have hκSelf : M.modelCard (α + 1).toZFSet = κ := by
        rw [hEq]; exact hM.modelCard_toZFSet_of_isInnerModelCardinal hU.κ_card
      exact hκSelf ▸ hcard
    exact not_lt_of_ge hκle hακ
  have hα1M : (α + 1).toZFSet ∈ M := hzf.ord_mem_of_lt hα1lt hU.κ_card.1
  have htrclCard : M.modelCard (ZFSet.trcl {α.toZFSet}) < κ :=
    ((hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hαM)) hα1M htrcl).trans
      (hM.modelCard_toZFSet_le hα1M)).trans_lt hα1lt
  exact uc.jApp_eq_self_of_trcl_card_lt hM hU hVM hVtr α.toZFSet hαV htrclCard

theorem UltCollapse.jApp_eq_self_of_mem_rankSlice_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {Psub U V : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hVM : V ∈ M) (hVtr : V.IsTransitive)
    (uc : UltCollapse M Psub U V) {x : ZFSet.{u}} (hxK : x ∈ rankSlice M κ) (hxV : x ∈ V) :
    uc.jApp x = x := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hxr, hxM⟩ := mem_rankSlice_iff.mp hxK
  have hαlt : x.rank < κ := ZFSet.mem_vonNeumann.mp hxr
  have hα1lt : x.rank + 1 < κ := by
    by_contra! hge
    have hEq : x.rank + 1 = κ := le_antisymm (Order.succ_le_of_lt hαlt) hge
    have hαM : x.rank.toZFSet ∈ M := hzf.ord_mem_of_lt hαlt hκ.2.1.1
    have hpow := hM.modelCard_powersetM_lt_of_isModelSupercompact hκ hαlt
    have hκCard : M.modelCard (x.rank + 1).toZFSet = κ := by
      rw [hEq]; exact hM.modelCard_toZFSet_of_isInnerModelCardinal hκ.2.1
    have hle : (x.rank + 1).toZFSet ⊆ powersetM M x.rank.toZFSet := fun z hz ↦ by
      have hzM : z ∈ M := htr.mem_of_mem (hEq ▸ hκ.2.1.1) hz
      refine mem_powersetM_iff.mpr ⟨fun w hw ↦ ?_, hzM⟩
      obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      obtain ⟨δ, hδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hw
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδ.trans_le (Order.lt_succ_iff.mp hγ))
    have hlt' : κ < κ := calc
      κ = M.modelCard (x.rank + 1).toZFSet := hκCard.symm
      _ ≤ M.modelCard (powersetM M x.rank.toZFSet) :=
        hM.modelCard_le_of_subset (hEq ▸ hκ.2.1.1) (hzf.powersetM_mem hαM) hle
      _ < κ := hpow
    exact lt_irrefl κ hlt'
  have htrclSub : ZFSet.trcl {x} ⊆ rankSlice M (x.rank + 1) :=
    ZFSet.trcl_subset_of_isTransitive (rankSlice_isTransitive htr (x.rank + 1))
      (fun z hz ↦ by
        rw [ZFSet.mem_singleton.mp hz]
        exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ x.rank), hxM⟩)
  have hV1M : rankSlice M (x.rank + 1) ∈ M := hzf.pfa_rSlice_mem (hzf.ord_mem_of_lt hα1lt hκ.2.1.1)
  have hcard : M.modelCard (ZFSet.trcl {x}) < κ :=
    (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hxM)) hV1M htrclSub).trans_lt
      (hM.modelCard_rankSlice_lt_of_isModelSupercompact hκ hα1lt)
  exact uc.jApp_eq_self_of_trcl_card_lt hM hU hVM hVtr x hxV hcard

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

/-- The trace function `s ↦ s ∩ κ` (defaulting to `∅` off the measure-1 set where `s ∩ κ ∈ κ`). -/
noncomputable def traceKappa (Psub : ZFSet.{u}) (κ : Ordinal.{u}) : ZFSet.{u} :=
  (Psub.prod κ.toZFSet).sep fun p ↦
    ∃ s y, p = ZFSet.pair s y ∧
      ((s ∩ κ.toZFSet ∈ κ.toZFSet ∧ y = s ∩ κ.toZFSet) ∨
       (s ∩ κ.toZFSet ∉ κ.toZFSet ∧ y = ∅))

@[simp]
theorem mem_traceKappa_iff {Psub : ZFSet.{u}} {κ : Ordinal.{u}} {p : ZFSet.{u}} :
    p ∈ traceKappa Psub κ ↔
      p ∈ Psub.prod κ.toZFSet ∧ ∃ s y, p = ZFSet.pair s y ∧
        ((s ∩ κ.toZFSet ∈ κ.toZFSet ∧ y = s ∩ κ.toZFSet) ∨
         (s ∩ κ.toZFSet ∉ κ.toZFSet ∧ y = ∅)) := ZFSet.mem_sep

theorem traceKappa_mem_funcSpaceM {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hκsub : κ.toZFSet ⊆ V) :
    traceKappa Psub κ ∈ funcSpaceM M Psub V := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hκM : κ.toZFSet ∈ M := hU.κ_card.1
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet :=
    Ordinal.toZFSet_zero ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hU.omega0_lt)
  have hdef : ModelDef M 1 fun xs ↦
      ∃ s y, (xs 0).val = ZFSet.pair s y ∧
        ((s ∩ κ.toZFSet ∈ κ.toZFSet ∧ y = s ∩ κ.toZFSet) ∨
         (s ∩ κ.toZFSet ∉ κ.toZFSet ∧ y = ∅)) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      constructor
      · rintro ⟨s, y, hEq, hdisj⟩
        have hp := hEq ▸ (xs 0).property
        have hsM : s ∈ M := pfa_pairL_mem htr hp
        have hyM : y ∈ M := pfa_pairR_mem htr hp
        exact ⟨⟨s, hsM⟩, ⟨y, hyM⟩, hEq, ⟨s ∩ κ.toZFSet, hrud.inter_mem hsM hκM⟩, rfl, hdisj⟩
      · rintro ⟨s, y, hEq, t, htEq, hdisj⟩
        exact ⟨s.val, y.val, hEq, htEq ▸ hdisj⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <|
          ((((uDef_isInter.toModelDef htr).relabel ![1, 0, 2]).fix ⟨κ.toZFSet, hκM⟩).relabel
            ![2, 0]).and <|
          (((ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).and (ModelDef.of_eq 1 0)).or
           ((ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).not.and
             (ModelDef.of_const_eq 1 ⟨∅, hrud.1⟩)))
  have hmemM : traceKappa Psub κ ∈ M :=
    hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hU.Psub_mem hκM)
  refine mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ ?_, fun s hsP ↦ ?_⟩, hmemM⟩
  · obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hp)
    exact ZFSet.pair_mem_prod.mpr ⟨hs, hκsub hy⟩
  · by_cases hsk : s ∩ κ.toZFSet ∈ κ.toZFSet
    · refine ⟨s ∩ κ.toZFSet, mem_traceKappa_iff.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hsk⟩, s, s ∩ κ.toZFSet, rfl, .inl ⟨hsk, rfl⟩⟩,
        fun y hy ↦ ?_⟩
      obtain ⟨_, _, _, hEq, hdisj⟩ := mem_traceKappa_iff.mp hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨_, rfl⟩ | ⟨hn, _⟩
      · rfl
      · exact (hn hsk).elim
    · refine ⟨∅, mem_traceKappa_iff.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, h0κ⟩, s, ∅, rfl, .inr ⟨hsk, rfl⟩⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, _, _, hEq, hdisj⟩ := mem_traceKappa_iff.mp hy
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨hm, _⟩ | ⟨_, rfl⟩
      · exact (hsk hm).elim
      · rfl

end ZFClass

namespace PaperLib.SetTheory

theorem UltCollapse.val_traceKappa {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hκsub : κ.toZFSet ⊆ V)
    (uc : UltCollapse M Psub U V) :
    uc.val (traceKappa Psub κ) = κ.toZFSet := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hUfilt : M.IsModelFilterOn U Psub := isModelFilterOn_of_isSupercompactMeasure hzf hU
  have htkF : traceKappa Psub κ ∈ funcSpaceM M Psub V := traceKappa_mem_funcSpaceM hzf hU hκsub
  have htkM : traceKappa Psub κ ∈ M := (mem_funcSpaceM_iff.mp htkF).2
  have hordU := hU.inter_kappa_ord_mem hM
  refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have hzN : z ∈ uc.N := uc.hNtr _ (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM htkF) hz
    obtain ⟨g, hgF, rfl⟩ := uc.exists_rep hzN
    obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
    have hmemU : ultMemSet Psub g (traceKappa Psub κ) ∈ U :=
      (uc.val_mem_iff hzf hUfilt hVM hgF htkF).mp hz
    let C := ultMemSet Psub g (traceKappa Psub κ) ∩
      Psub.sep (fun s ↦ (s ∩ κ.toZFSet).IsOrdinal ∧ s ∩ κ.toZFSet ∈ κ.toZFSet)
    have hCU : C ∈ U := hU.inter_mem hzf hmemU hordU
    have hCM : C ∈ M := htr.mem_of_mem hU.U_mem hCU
    have h0lam : (∅ : ZFSet.{u}) ∈ lam.toZFSet := Ordinal.toZFSet_zero ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Ordinal.omega0_pos.trans hU.omega0_lt).trans_le hU.le_lam)
    have hC_prop : ∀ s ∈ C, ∀ y, ZFSet.pair s y ∈ g → y ∈ s ∩ κ.toZFSet := fun s hsC y hsy ↦ by
      obtain ⟨hsm, hsord⟩ := ZFSet.mem_inter.mp hsC
      obtain ⟨hsP, y', u, hsy', hsu, hyu⟩ := mem_ultMemSet_iff.mp hsm
      have hsk : s ∩ κ.toZFSet ∈ κ.toZFSet := (ZFSet.mem_sep.mp hsord).2.2
      obtain ⟨_, _, _, hEq, hdisj⟩ := mem_traceKappa_iff.mp hsu
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hu : u = s ∩ κ.toZFSet := by
        rcases hdisj with ⟨_, rfl⟩ | ⟨hn, _⟩
        · rfl
        · exact (hn hsk).elim
      have hyEq : y = y' := (hgFunc.2 s hsP).unique hsy hsy'
      exact hyEq ▸ hu ▸ hyu
    let g' := patchFunc Psub lam.toZFSet C g ∅
    have hg'M : g' ∈ M := patchFunc_mem hzf hU.Psub_mem hU.lam_card.1 hCM hgM hrud.1
    have hg'Func : ZFSet.IsFunc Psub lam.toZFSet g' :=
      patchFunc_isFunc h0lam (fun s hsC hsP ↦ by
        obtain ⟨y, hsy, huniq⟩ := hgFunc.2 s hsP
        have hylam : y ∈ lam.toZFSet :=
          Ordinal.toZFSet_subset_toZFSet_iff.mpr hU.le_lam
            (ZFSet.mem_inter.mp (hC_prop s hsC y hsy)).2
        exact ⟨y, ⟨hsy, hylam⟩, fun y' ⟨hsy', _⟩ ↦ huniq y' hsy'⟩)
        (fun s hsC y₁ y₂ h1 h2 ↦
          (hgFunc.2 s (mem_ultMemSet_iff.mp (ZFSet.mem_inter.mp hsC).1).1).unique h1 h2)
    have hreg : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ g' ∧ y ∈ s) ∈ U := by
      have hregM : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ g' ∧ y ∈ s) ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val]
          exact ⟨fun ⟨y, hy, hys⟩ ↦ ⟨⟨y, htr.mem_of_mem (xs 0).property hys⟩, hy, hys⟩,
            fun ⟨y, hy, hys⟩ ↦ ⟨y.val, hy, hys⟩⟩) <|
          ModelDef.ex <| (mDef_pairMem_const htr ⟨g', hg'M⟩ 1 0).and (ModelDef.of_mem 0 1)).sep_mem
          htr hzf.satisfiesComprehension hU.Psub_mem
      refine hU.upward C hCU _ hregM (fun s hsC ↦ ?_) ZFSet.sep_subset
      have hsP : s ∈ Psub := (mem_ultMemSet_iff.mp (ZFSet.mem_inter.mp hsC).1).1
      obtain ⟨y, hsy, _⟩ := hgFunc.2 s hsP
      have hysk := hC_prop s hsC y hsy
      have hylam : y ∈ lam.toZFSet :=
        Ordinal.toZFSet_subset_toZFSet_iff.mpr hU.le_lam (ZFSet.mem_inter.mp hysk).2
      exact ZFSet.mem_sep.mpr ⟨hsP, y, mem_patchFunc_iff.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hylam⟩, s, y, rfl, .inl ⟨hsC, hsy⟩⟩,
        (ZFSet.mem_inter.mp hysk).1⟩
    obtain ⟨β, hβlam, hβU⟩ := hU.fodor hzf hg'M hg'Func hreg
    have hInt : C ∩ Psub.sep (fun s ↦ ZFSet.pair s β.toZFSet ∈ g') ∈ U :=
      hU.inter_mem hzf hCU hβU
    obtain ⟨s₀, hs₀⟩ := hU.nonempty_of_mem hInt
    have hβκ : β < κ := by
      obtain ⟨hs₀C, hs₀β⟩ := ZFSet.mem_inter.mp hs₀
      obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp (ZFSet.mem_sep.mp hs₀β).2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      rcases hdisj with ⟨_, hsg⟩ | ⟨hn, _⟩
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mp (ZFSet.mem_inter.mp (hC_prop s₀ hs₀C _ hsg)).2
      · exact (hn hs₀C).elim
    have hβV : β.toZFSet ∈ V := hκsub (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ)
    have hEqU : ultEqSet Psub g (Psub.prod {β.toZFSet}) ∈ U :=
      hU.upward _ hInt _ (ultEqSet_mem hzf hU.Psub_mem hgM
        (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hU.lam_card.1
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam)))))
        (fun s hs ↦ by
          obtain ⟨hsC, hsβ⟩ := ZFSet.mem_inter.mp hs
          obtain ⟨hsP, hp⟩ := ZFSet.mem_sep.mp hsβ
          obtain ⟨_, _, _, hEq, hdisj⟩ := mem_patchFunc_iff.mp hp
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          rcases hdisj with ⟨_, hsg⟩ | ⟨hn, _⟩
          · exact mem_ultEqSet_iff.mpr ⟨hsP, β.toZFSet, hsg,
              ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩⟩
          · exact (hn hsC).elim) (fun _ hs ↦ (mem_ultEqSet_iff.mp hs).1)
    have hval : uc.val g = uc.jApp β.toZFSet := by
      rw [uc.jApp_eq_val_const hβV]
      exact (uc.val_eq_iff hzf hUfilt hVM hgF
        (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hβV)).mpr hEqU
    rw [hval, uc.jApp_ord_eq_self hM hU hVM hVtr hβκ hβV]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ
  · obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    have hαV : α.toZFSet ∈ V := hκsub hz
    rw [← uc.jApp_ord_eq_self hM hU hVM hVtr hακ hαV, uc.jApp_eq_val_const hαV]
    refine (uc.val_mem_iff hzf hUfilt hVM
      (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hαV) htkF).mpr ?_
    have hInt := hU.inter_mem hzf hordU (hU.fine α (hακ.trans_le hU.le_lam))
    refine hU.upward _ hInt _ (ultMemSet_mem hzf hU.Psub_mem
      (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hVM hαV))) htkM)
      (fun s hs ↦ ?_) (fun _ hs ↦ (mem_ultMemSet_iff.mp hs).1)
    obtain ⟨hsord, hsα⟩ := ZFSet.mem_inter.mp hs
    obtain ⟨hsP, _, hsk⟩ := ZFSet.mem_sep.mp hsord
    have hαs : α.toZFSet ∈ s := (ZFSet.mem_sep.mp hsα).2
    exact mem_ultMemSet_iff.mpr ⟨hsP, α.toZFSet, s ∩ κ.toZFSet,
      ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩,
      mem_traceKappa_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hsk⟩, s, s ∩ κ.toZFSet, rfl,
        .inl ⟨hsk, rfl⟩⟩,
      ZFSet.mem_inter.mpr ⟨hαs, hz⟩⟩

theorem UltCollapse.kappa_mem_jApp_kappa {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hVtr : V.IsTransitive) (hκV : κ.toZFSet ∈ V)
    (uc : UltCollapse M Psub U V) :
    κ.toZFSet ∈ uc.jApp κ.toZFSet := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  have hκsub : κ.toZFSet ⊆ V := fun _ hz ↦ hVtr _ hκV hz
  have htkF := traceKappa_mem_funcSpaceM hzf hU hκsub
  have hmem : uc.val (traceKappa Psub κ) ∈ uc.val (Psub.prod {κ.toZFSet}) := by
    refine (uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hVM htkF
      (constFunc_mem_funcSpaceM hzf hU.Psub_mem hVM hκV)).mpr ?_
    refine hU.upward _ (hU.inter_kappa_ord_mem hM) _
      (ultMemSet_mem hzf hU.Psub_mem (mem_funcSpaceM_iff.mp htkF).2
        (hrud.prod_mem hU.Psub_mem (hrud.singleton_mem hU.κ_card.1)))
      (fun s hs ↦ ?_) (fun _ hs ↦ (mem_ultMemSet_iff.mp hs).1)
    obtain ⟨hsP, _, hsk⟩ := ZFSet.mem_sep.mp hs
    exact mem_ultMemSet_iff.mpr ⟨hsP, s ∩ κ.toZFSet, κ.toZFSet,
      mem_traceKappa_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hsk⟩, s, s ∩ κ.toZFSet, rfl,
        .inl ⟨hsk, rfl⟩⟩,
      ZFSet.pair_mem_prod.mpr ⟨hsP, ZFSet.mem_singleton.mpr rfl⟩, hsk⟩
  rw [uc.val_traceKappa hM hU hVM hVtr hκsub, ← uc.jApp_eq_val_const hκV] at hmem
  exact hmem

theorem UltCollapse.jApp_restrict_kappa_eq {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) {Psub U V φ : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hVM : V ∈ M) (hVtr : V.IsTransitive)
    (hempV : (∅ : ZFSet.{u}) ∈ V) (uc : UltCollapse M Psub U V)
    (hκV : κ.toZFSet ∈ V) (hVκV : rankSlice M κ ∈ V) (hφV : φ ∈ V)
    (hφFunc : ZFSet.IsFunc κ.toZFSet (rankSlice M κ) φ) :
    ZFSet.zfRestrict (uc.jApp φ) κ.toZFSet = φ := by
  let hzf := hM.isZFModel
  have hjFunc := uc.jApp_isFunc hM hU hVM hVtr hempV hκV hVκV hφV hφFunc
  have hκsub : κ.toZFSet ⊆ V := fun _ hz ↦ hVtr _ hκV hz
  have hVκsub : rankSlice M κ ⊆ V := fun _ hz ↦ hVtr _ hVκV hz
  refine ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨hpj, a, haκ, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hp
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haκ
    have hval := uc.jApp_zfApp hM hU hVM hVtr hempV hκV hVκV hφV hφFunc haκ
    have hαFix := uc.jApp_ord_eq_self hM hU hVM hVtr hακ (hκsub haκ)
    have hφaK : ZFSet.zfApp φ α.toZFSet ∈ rankSlice M κ := zfApp_mem_of_isFunc hφFunc haκ
    have hφaFix := uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVM hVtr hφaK (hVκsub hφaK)
    have hbEq : b = ZFSet.zfApp φ α.toZFSet := by
      have h1 := ZFSet.zfApp_eq_of_pair_mem hjFunc.isZFPartialFunc hpj
      rw [← hαFix, ← hval, hφaFix] at h1
      exact h1.symm
    exact hbEq ▸ pair_zfApp_mem_of_isFunc hφFunc haκ
  · obtain ⟨a, haκ, b, hbK, rfl⟩ := ZFSet.mem_prod.mp (hφFunc.1 hp)
    obtain ⟨α, hακ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haκ
    have hpV : ZFSet.pair α.toZFSet b ∈ V := hVtr φ hφV hp
    have hmem : ZFSet.pair (uc.jApp α.toZFSet) (uc.jApp b) ∈ uc.jApp φ := by
      rw [← uc.jApp_pair hM hU hVM hVtr hempV hpV]
      exact (uc.jApp_mem_iff hzf hU hVM hpV hφV).mpr hp
    rw [uc.jApp_ord_eq_self hM hU hVM hVtr hακ (hκsub haκ),
      uc.jApp_eq_self_of_mem_rankSlice_kappa hM hκ hU hVM hVtr hbK (hVκsub hbK)] at hmem
    exact ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hmem, haκ⟩

end PaperLib.SetTheory

end CriticalPoint

section LambdaClosure

namespace ZFClass

open PaperLib.SetTheory

/-- Internal definability of the collapse evaluation `f ∈ funcSpaceM M Psub V ∧ uc.val f = y`. -/
theorem mDef_uc_val {M : ZFClass.{u}} (hM : M.IsZFModel) {Psub U V : ZFSet.{u}}
    (hPsub : Psub ∈ M) (hUM : U ∈ M) (hVM : V ∈ M) (uc : UltCollapse M Psub U V) :
    ModelDef M 2 fun xs ↦ (xs 0).val ∈ funcSpaceM M Psub V ∧ uc.val (xs 0).val = (xs 1).val := by
  let htr := hM.isTransitiveClass
  let F := funcSpaceM M Psub V
  have hFM : F ∈ M := hM.funcSpaceM_mem hPsub hVM
  refine ModelDef.congr (fun xs ↦ ?_) <|
    (ModelDef.of_mem_const 0 ⟨F, hFM⟩).and <| ModelDef.ex <|
      (mDef_pairMem_const htr ⟨uc.π, uc.hπM⟩ 0 2).and <|
      ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
        (ModelDef.of_mem_const 0 ⟨F, hFM⟩).and
          ((mDef_ultEqSet_mem_U hM hPsub hUM).relabel ![2, 0])
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun hfF ↦ ⟨fun hval ↦ ?_, fun ⟨c, hcπ, hiff⟩ ↦ ?_⟩
  · have hcM : ultClass Psub U F (xs 0).val ∈ M :=
      ultClass_mem hM hPsub hUM hFM (htr.mem_of_mem hFM hfF)
    have hcQ : ultClass Psub U F (xs 0).val ∈ ultQuot M Psub U F :=
      ZFSet.mem_sep.mpr ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hcM⟩, (xs 0).val, hfF, rfl⟩
    refine ⟨⟨ultClass Psub U F (xs 0).val, hcM⟩,
      hval ▸ pair_zfApp_mem_of_isFunc uc.hπBij.1 hcQ, fun g ↦ mem_ultClass_iff⟩
  · have hcEq : c.val = ultClass Psub U F (xs 0).val := ZFSet.ext fun g ↦ by
      rw [mem_ultClass_iff]
      constructor
      · intro hgc; exact (hiff ⟨g, htr.mem_of_mem c.property hgc⟩).mp hgc
      · rintro ⟨hgF, hUeq⟩; exact (hiff ⟨g, htr.mem_of_mem hFM hgF⟩).mpr ⟨hgF, hUeq⟩
    exact ZFSet.zfApp_eq_of_pair_mem uc.hπBij.1.isZFPartialFunc (hcEq ▸ hcπ)

theorem exists_surjection_of_modelCard_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {A : ZFSet.{u}} {lam : Ordinal.{u}} (hAM : A ∈ M) (hne : ∃ y₀, y₀ ∈ A)
    (hlamM : lam.toZFSet ∈ M) (hle : M.modelCard A ≤ lam) :
    ∃ e ∈ M, ZFSet.IsFunc lam.toZFSet A e ∧
      ∀ y ∈ A, ∃ β < lam, ZFSet.pair β.toZFSet y ∈ e := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  obtain ⟨y₀, hy₀A⟩ := hne
  have hy₀M : y₀ ∈ M := htr.mem_of_mem hAM hy₀A
  set μ := M.modelCard A
  have hμM : μ.toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hAM).1
  obtain ⟨b, hbM, hbBij⟩ := hM.exists_bijection_modelCard hAM
  let e := patchFunc lam.toZFSet A μ.toZFSet b y₀
  have heM : e ∈ M := patchFunc_mem hzf hlamM hAM hμM hbM hy₀M
  have heFunc : ZFSet.IsFunc lam.toZFSet A e :=
    patchFunc_isFunc hy₀A (fun ξ hξμ _ ↦ by
      obtain ⟨y, hξy, huniq⟩ := hbBij.1.2 ξ hξμ
      exact ⟨y, ⟨hξy, (ZFSet.pair_mem_prod.mp (hbBij.1.1 hξy)).2⟩,
        fun y' ⟨hξy', _⟩ ↦ huniq y' hξy'⟩)
      (fun ξ hξμ y₁ y₂ h1 h2 ↦ (hbBij.1.2 ξ hξμ).unique h1 h2)
  refine ⟨e, heM, heFunc, fun y hyA ↦ ?_⟩
  obtain ⟨ξ, hξμ, hξy⟩ := hbBij.2.2 y hyA
  obtain ⟨β, hβμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξμ
  have hβlam : β < lam := hβμ.trans_le hle
  exact ⟨β, hβlam, mem_patchFunc_iff.mpr ⟨ZFSet.pair_mem_prod.mpr
    ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam, hyA⟩, β.toZFSet, y, rfl, .inl ⟨hξμ, hξy⟩⟩⟩

/-- Build the diagonal set-valued function `s ↦ { zfApp (zfApp E β) s | β ∈ s }` inside `M`. -/
theorem exists_diag_func {M : ZFClass.{u}} (hM : M.IsZFModel) {lam : Ordinal.{u}}
    {Psub W E : ZFSet.{u}} (hPsub : Psub ∈ M) (hWM : W ∈ M) (hEM : E ∈ M)
    (hPsub_sub : ∀ s ∈ Psub, s ⊆ lam.toZFSet)
    (hEFunc : ZFSet.IsFunc lam.toZFSet (funcSpaceM M Psub W) E) :
    ∃ f ∈ M, ZFSet.IsFunc Psub (powersetM M W) f ∧
      ∀ s ∈ Psub, ∀ z, z ∈ ZFSet.zfApp f s ↔
        ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hdef : ModelDef M 1 fun xs ↦
      ∃ s Y, (xs 0).val = ZFSet.pair s Y ∧
        ∀ z : M, z.val ∈ Y ↔ ∃ β : M, β.val ∈ s ∧ ∃ g : M,
          ZFSet.pair β.val g.val ∈ E ∧ ZFSet.pair s z.val ∈ g.val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨s, Y, hp, hY⟩
        have hpair := hp ▸ (xs 0).property
        exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨Y, pfa_pairR_mem htr hpair⟩, hp, hY⟩
      · rintro ⟨s, Y, hp, hY⟩; exact ⟨s.val, Y.val, hp, hY⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.all <| (ModelDef.of_mem 0 1).iff <|
          ModelDef.ex <| (ModelDef.of_mem 0 3).and <|
          ModelDef.ex <| (mDef_pairMem_const htr ⟨E, hEM⟩ 1 0).and
            (uDef_pairMem.toModelDef htr |>.relabel ![4, 2, 0])
  let f := (Psub.prod (powersetM M W)).sep fun p ↦
    ∃ s Y, p = ZFSet.pair s Y ∧
      ∀ z : M, z.val ∈ Y ↔ ∃ β : M, β.val ∈ s ∧ ∃ g : M,
        ZFSet.pair β.val g.val ∈ E ∧ ZFSet.pair s z.val ∈ g.val
  have hfM : f ∈ M :=
    hdef.sep_mem htr hM.satisfiesComprehension (hrud.prod_mem hPsub (hM.powersetM_mem hWM))
  have hYdef : ∀ s ∈ Psub,
      let Y := W.sep fun z ↦ ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s
      Y ∈ powersetM M W ∧
        ∀ z : M, z.val ∈ Y ↔ ∃ β : M, β.val ∈ s ∧ ∃ g : M,
          ZFSet.pair β.val g.val ∈ E ∧ ZFSet.pair s z.val ∈ g.val := fun s hsP ↦ by
    have hsM : s ∈ M := htr.mem_of_mem hPsub hsP
    have hYM : W.sep (fun z ↦ ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s) ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨β, hβs, hzEq⟩
          have hβlam : β ∈ lam.toZFSet := hPsub_sub s hsP hβs
          have hgF : ZFSet.zfApp E β ∈ funcSpaceM M Psub W := zfApp_mem_of_isFunc hEFunc hβlam
          exact ⟨⟨β, htr.mem_of_mem hsM hβs⟩, hβs, ⟨ZFSet.zfApp E β, (mem_funcSpaceM_iff.mp hgF).2⟩,
            pair_zfApp_mem_of_isFunc hEFunc hβlam,
            hzEq ▸ pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgF).1 hsP⟩
        · rintro ⟨β, hβs, g, hβg, hsz⟩
          have hgEq : g.val = ZFSet.zfApp E β.val :=
            (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβg).symm
          have hgF : ZFSet.zfApp E β.val ∈ funcSpaceM M Psub W :=
            zfApp_mem_of_isFunc hEFunc (hPsub_sub s hsP hβs)
          exact ⟨β.val, hβs,
            (ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hgF).1.isZFPartialFunc
              (hgEq ▸ hsz)).symm⟩) <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨s, hsM⟩).and <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨E, hEM⟩ 1 0).and <|
          ((uDef_pairMem.toModelDef htr).fix ⟨s, hsM⟩).relabel ![2, 0]).sep_mem
        htr hM.satisfiesComprehension hWM
    refine ⟨mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hYM⟩, fun z ↦ ?_⟩
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, β, hβs, hzEq⟩
      have hβlam : β ∈ lam.toZFSet := hPsub_sub s hsP hβs
      have hgF : ZFSet.zfApp E β ∈ funcSpaceM M Psub W := zfApp_mem_of_isFunc hEFunc hβlam
      exact ⟨⟨β, htr.mem_of_mem hsM hβs⟩, hβs, ⟨ZFSet.zfApp E β, (mem_funcSpaceM_iff.mp hgF).2⟩,
        pair_zfApp_mem_of_isFunc hEFunc hβlam,
        hzEq ▸ pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgF).1 hsP⟩
    · rintro ⟨β, hβs, g, hβg, hsz⟩
      have hβlam : β.val ∈ lam.toZFSet := hPsub_sub s hsP hβs
      have hgEq : g.val = ZFSet.zfApp E β.val :=
        (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβg).symm
      have hgF : ZFSet.zfApp E β.val ∈ funcSpaceM M Psub W := zfApp_mem_of_isFunc hEFunc hβlam
      have hzEq : z.val = ZFSet.zfApp (ZFSet.zfApp E β.val) s :=
        (ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp hgF).1.isZFPartialFunc (hgEq ▸ hsz)).symm
      exact ⟨hzEq ▸ zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgF).1 hsP, β.val, hβs, hzEq⟩
  have hfFunc : ZFSet.IsFunc Psub (powersetM M W) f := by
    refine ⟨ZFSet.sep_subset, fun s hsP ↦ ?_⟩
    let Y := W.sep fun z ↦ ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s
    obtain ⟨hYP, hYiff⟩ := hYdef s hsP
    refine ⟨Y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hYP⟩, s, Y, rfl, hYiff⟩,
      fun Y' hY' ↦ ?_⟩
    obtain ⟨hpair, _, _, hEq, hY'iff⟩ := ZFSet.mem_sep.mp hY'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hY'M : Y' ∈ M := (mem_powersetM_iff.mp (ZFSet.pair_mem_prod.mp hpair).2).2
    have hYM : Y ∈ M := (mem_powersetM_iff.mp hYP).2
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · exact (hYiff ⟨z, htr.mem_of_mem hY'M hz⟩).mpr ((hY'iff ⟨z, htr.mem_of_mem hY'M hz⟩).mp hz)
    · exact (hY'iff ⟨z, htr.mem_of_mem hYM hz⟩).mpr ((hYiff ⟨z, htr.mem_of_mem hYM hz⟩).mp hz)
  refine ⟨f, hfM, hfFunc, fun s hsP z ↦ ?_⟩
  let Y := W.sep fun z ↦ ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s
  obtain ⟨hYP, hYiff⟩ := hYdef s hsP
  have hfY : ZFSet.zfApp f s = Y := ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc
    (ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hYP⟩, s, Y, rfl, hYiff⟩)
  rw [hfY, ZFSet.mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨β, hβs, hzEq⟩ ↦
    ⟨hzEq ▸ zfApp_mem_of_isFunc
      (mem_funcSpaceM_iff.mp (zfApp_mem_of_isFunc hEFunc (hPsub_sub s hsP hβs))).1 hsP,
     β, hβs, hzEq⟩⟩

/-- **Fodor pressing-down for a diagonal function `f(s) = { zfApp (zfApp E β) s | β ∈ s }`**:
if `g(s) ∈ f(s)` on a measure-1 set, then `g(s) = zfApp (zfApp E β) s` on a measure-1 set for a
fixed `β < lam`. -/
theorem exists_index_of_diag_mem {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam : Ordinal.{u}} {Psub U W E f g : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hEM : E ∈ M) (hfM : f ∈ M) (hgM : g ∈ M)
    (hEFunc : ZFSet.IsFunc lam.toZFSet (funcSpaceM M Psub W) E)
    (hfFunc : ZFSet.IsFunc Psub (powersetM M W) f)
    (hfSpec : ∀ s ∈ Psub, ∀ z, z ∈ ZFSet.zfApp f s ↔
      ∃ β ∈ s, z = ZFSet.zfApp (ZFSet.zfApp E β) s)
    (hmemU : ultMemSet Psub g f ∈ U) :
    ∃ β < lam, ultEqSet Psub g (ZFSet.zfApp E β.toZFSet) ∈ U := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let A := ultMemSet Psub g f
  have hAM : A ∈ M := ultMemSet_mem hzf hU.Psub_mem hgM hfM
  have h0lam : (∅ : ZFSet.{u}) ∈ lam.toZFSet := Ordinal.toZFSet_zero ▸
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.omega0_pos.trans hU.omega0_lt).trans_le hU.le_lam)
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun s β ↦
    (s ∈ A ∧ β ∈ s ∧ ∃ y h, ZFSet.pair s y ∈ g ∧ ZFSet.pair β h ∈ E ∧ ZFSet.pair s y ∈ h) ∨
    (s ∉ A ∧ β = ∅)
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      refine or_congr_left (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
      constructor
      · rintro ⟨y, h, hsy, hβh, hsyh⟩
        exact ⟨⟨y, pfa_pairR_mem htr (htr.mem_of_mem hgM hsy)⟩,
          ⟨h, pfa_pairR_mem htr (htr.mem_of_mem hEM hβh)⟩, hsy, hβh, hsyh⟩
      · rintro ⟨y, h, hsy, hβh, hsyh⟩; exact ⟨y.val, h.val, hsy, hβh, hsyh⟩) <|
      ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <| (ModelDef.of_mem 1 0).and <|
        ModelDef.ex <| ModelDef.ex <|
          (mDef_pairMem_const htr ⟨g, hgM⟩ 2 1).and <|
          (mDef_pairMem_const htr ⟨E, hEM⟩ 3 0).and
          ((uDef_pairMem.toModelDef htr).relabel ![2, 1, 0])).or <|
      ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).not.and (ModelDef.of_const_eq 1 ⟨∅, hrud.1⟩))
  have htot : ∀ s ∈ Psub, ∃ β ∈ lam.toZFSet, R s β := fun s hsP ↦ by
    by_cases hsA : s ∈ A
    · obtain ⟨_, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
      have huEq : u = ZFSet.zfApp f s :=
        (ZFSet.zfApp_eq_of_pair_mem hfFunc.isZFPartialFunc hsu).symm
      obtain ⟨β, hβs, hyEq⟩ := (hfSpec s hsP y).mp (huEq ▸ hyu)
      have hβlam : β ∈ lam.toZFSet := ((hU.mem_Psub_iff s).mp hsP).2.1 hβs
      have hEF : ZFSet.zfApp E β ∈ funcSpaceM M Psub W := zfApp_mem_of_isFunc hEFunc hβlam
      exact ⟨β, hβlam, .inl ⟨hsA, hβs, y, ZFSet.zfApp E β, hsy,
        pair_zfApp_mem_of_isFunc hEFunc hβlam,
        hyEq ▸ pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hEF).1 hsP⟩⟩
    · exact ⟨∅, h0lam, .inr ⟨hsA, rfl⟩⟩
  obtain ⟨h, hhM, hhFunc, hhR⟩ := hM.pfa_exists_choice hU.Psub_mem hU.lam_card.1 hRdef htot
  have hreg : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ h ∧ y ∈ s) ∈ U := by
    have hregM : Psub.sep (fun s ↦ ∃ y, ZFSet.pair s y ∈ h ∧ y ∈ s) ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val]
        exact ⟨fun ⟨y, hy, hys⟩ ↦ ⟨⟨y, htr.mem_of_mem (xs 0).property hys⟩, hy, hys⟩,
          fun ⟨y, hy, hys⟩ ↦ ⟨y.val, hy, hys⟩⟩) <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨h, hhM⟩ 1 0).and (ModelDef.of_mem 0 1)).sep_mem
        htr hzf.satisfiesComprehension hU.Psub_mem
    refine hU.upward A hmemU _ hregM (fun s hsA ↦ ?_) ZFSet.sep_subset
    have hsP : s ∈ Psub := (mem_ultMemSet_iff.mp hsA).1
    obtain ⟨β, hsβ, _⟩ := hhFunc.2 s hsP
    rcases hhR s hsP β hsβ with ⟨_, hβs, _⟩ | ⟨hn, _⟩
    · exact ZFSet.mem_sep.mpr ⟨hsP, β, hsβ, hβs⟩
    · exact (hn hsA).elim
  obtain ⟨β, hβlam, hβU⟩ := hU.fodor hzf hhM hhFunc hreg
  have hInt := hU.inter_mem hzf hmemU hβU
  have hEβF : ZFSet.zfApp E β.toZFSet ∈ funcSpaceM M Psub W :=
    zfApp_mem_of_isFunc hEFunc (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam)
  refine ⟨β, hβlam, hU.upward _ hInt _
    (ultEqSet_mem hzf hU.Psub_mem hgM (mem_funcSpaceM_iff.mp hEβF).2) (fun s hs ↦ ?_)
    (fun _ hs ↦ (mem_ultEqSet_iff.mp hs).1)⟩
  obtain ⟨hsA, hsβ⟩ := ZFSet.mem_inter.mp hs
  obtain ⟨hsP, hsh⟩ := ZFSet.mem_sep.mp hsβ
  rcases hhR s hsP β.toZFSet hsh with ⟨_, _, y, k, hsy, hβk, hsyk⟩ | ⟨hn, _⟩
  · have hkEq : k = ZFSet.zfApp E β.toZFSet :=
      (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβk).symm
    exact mem_ultEqSet_iff.mpr ⟨hsP, y, hsy, hkEq ▸ hsyk⟩
  · exact (hn hsA).elim

end ZFClass

namespace PaperLib.SetTheory

/-- **`λ`-closure representation**: every `x ∈ rankSlice M θ` with `M.modelCard (trcl {x}) ≤ lam`
is represented in `Ult(rankSlice M θ, U)` by a function `f : Psub → rankSlice M (x.rank + 1)`. -/
theorem UltCollapse.exists_rep_of_trcl_card_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hθM : θ.toZFSet ∈ M) (hθpos : 0 < θ)
    (uc : UltCollapse M Psub U (rankSlice M θ)) :
    ∀ x ∈ rankSlice M θ, M.modelCard (ZFSet.trcl {x}) ≤ lam →
      ∃ f ∈ funcSpaceM M Psub (rankSlice M (x.rank + 1)), uc.val f = x := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hUfilt : M.IsModelFilterOn U Psub := isModelFilterOn_of_isSupercompactMeasure hzf hU
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hfunc_sub : ∀ {α : Ordinal.{u}}, α ≤ θ →
      funcSpaceM M Psub (rankSlice M α) ⊆ funcSpaceM M Psub (rankSlice M θ) := fun hle f hf ↦ by
    obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf
    exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfF.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hle hy⟩, hfF.2⟩, hfM⟩
  intro x
  induction x using wellFounded_mem.induction with
  | h x ih =>
    intro hxθ hxCard
    obtain ⟨hxr, hxM⟩ := mem_rankSlice_iff.mp hxθ
    have hxrθ : x.rank < θ := ZFSet.mem_vonNeumann.mp hxr
    have hxr1le : x.rank + 1 ≤ θ := Order.succ_le_of_lt hxrθ
    have hVxM : rankSlice M x.rank ∈ M := hzf.pfa_rSlice_mem (hzf.pfa_rank_mem hxM)
    have hVx1M : rankSlice M (x.rank + 1) ∈ M :=
      hzf.pfa_rSlice_mem (hzf.succ_ord_mem (hzf.pfa_rank_mem hxM))
    by_cases hne : ∃ y₀, y₀ ∈ x
    · have htrclM : ZFSet.trcl {x} ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
      have hxSubTrcl : x ⊆ ZFSet.trcl {x} := fun y hy ↦
        (ZFSet.isTransitive_trcl {x}) x (ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)) hy
      have hxCard' : M.modelCard x ≤ lam :=
        (hM.modelCard_le_of_subset hxM htrclM hxSubTrcl).trans hxCard
      obtain ⟨e, heM, heFunc, heSurj⟩ :=
        exists_surjection_of_modelCard_le hM hxM hne hU.lam_card.1 hxCard'
      let Fx := funcSpaceM M Psub (rankSlice M x.rank)
      have hFxM : Fx ∈ M := hzf.funcSpaceM_mem hU.Psub_mem hVxM
      have hRdef : ModelDef M 2 fun xs ↦ (xs 1).val ∈ funcSpaceM M Psub (rankSlice M θ) ∧
          uc.val (xs 1).val = (xs 0).val :=
        (mDef_uc_val hzf hU.Psub_mem hU.U_mem hVθM uc).relabel ![1, 0]
      have htot : ∀ y ∈ x, ∃ g ∈ Fx,
          g ∈ funcSpaceM M Psub (rankSlice M θ) ∧ uc.val g = y := fun y hyx ↦ by
        have hyθ : y ∈ rankSlice M θ := hVθtr x hxθ hyx
        have hySub : ZFSet.trcl {y} ⊆ ZFSet.trcl {x} :=
          ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_trcl {x})
            (fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ hxSubTrcl hyx)
        have hyCard : M.modelCard (ZFSet.trcl {y}) ≤ lam :=
          (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem (htr.mem_of_mem hxM hyx)))
            htrclM hySub).trans hxCard
        obtain ⟨g, hgF, hgVal⟩ := ih y hyx hyθ hyCard
        have hy1le : y.rank + 1 ≤ x.rank := Order.succ_le_of_lt (ZFSet.rank_lt_of_mem hyx)
        have hgFx : g ∈ Fx := by
          obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
          exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
            obtain ⟨s, hs, w, hw, rfl⟩ := ZFSet.mem_prod.mp (hgFunc.1 hp)
            exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hy1le hw⟩, hgFunc.2⟩, hgM⟩
        exact ⟨g, hgFx, hfunc_sub hxrθ.le hgFx, hgVal⟩
      obtain ⟨rep, hrepM, hrepFunc, hrepVal⟩ := hM.pfa_exists_choice hxM hFxM hRdef htot
      let E := ZFSet.pfaCmp lam.toZFSet Fx e rep
      have hEM : E ∈ M := hzf.pfaComp_mem hU.lam_card.1 hFxM heM hrepM
      have hEFunc : ZFSet.IsFunc lam.toZFSet Fx E := ZFSet.zfComp_isFunc heFunc hrepFunc
      obtain ⟨f, hfM, hfFunc, hfSpec⟩ := exists_diag_func hzf hU.Psub_mem hVxM hEM
        (fun s hs ↦ ((hU.mem_Psub_iff s).mp hs).2.1) hEFunc
      have hPsubV1 : powersetM M (rankSlice M x.rank) ⊆ rankSlice M (x.rank + 1) := fun Y hY ↦ by
        obtain ⟨hYsub, hYM⟩ := mem_powersetM_iff.mp hY
        have hYrk : Y.rank ≤ x.rank :=
          ZFSet.subset_vonNeumann.mp fun w hw ↦ (mem_rankSlice_iff.mp (hYsub hw)).1
        exact mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le hYrk), hYM⟩
      have hfF1 : f ∈ funcSpaceM M Psub (rankSlice M (x.rank + 1)) :=
        mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
          obtain ⟨s, hs, Y, hY, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hp)
          exact ZFSet.pair_mem_prod.mpr ⟨hs, hPsubV1 hY⟩, hfFunc.2⟩, hfM⟩
      have hfFθ : f ∈ funcSpaceM M Psub (rankSlice M θ) := hfunc_sub hxr1le hfF1
      refine ⟨f, hfF1, ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
      · have hzN : z ∈ uc.N := uc.hNtr _ (uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVθM hfFθ) hz
        obtain ⟨g, hgF, rfl⟩ := uc.exists_rep hzN
        have hmemU : ultMemSet Psub g f ∈ U := (uc.val_mem_iff hzf hUfilt hVθM hgF hfFθ).mp hz
        obtain ⟨β, hβlam, hEqU⟩ := exists_index_of_diag_mem hM hU hEM hfM
          (mem_funcSpaceM_iff.mp hgF).2 hEFunc hfFunc hfSpec hmemU
        have hβMem : β.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
        have hEβFx : ZFSet.zfApp E β.toZFSet ∈ Fx := zfApp_mem_of_isFunc hEFunc hβMem
        have hvalEq : uc.val g = uc.val (ZFSet.zfApp E β.toZFSet) :=
          (uc.val_eq_iff hzf hUfilt hVθM hgF (hfunc_sub hxrθ.le hEβFx)).mpr hEqU
        have hβE := pair_zfApp_mem_of_isFunc hEFunc hβMem
        obtain ⟨_, _, y, hβy, hyE⟩ := ZFSet.pair_mem_zfComp_iff.mp hβE
        have hyx : y ∈ x := (ZFSet.pair_mem_prod.mp (heFunc.1 hβy)).2
        have hvalY : uc.val (ZFSet.zfApp E β.toZFSet) = y := (hrepVal y hyx _ hyE).2
        exact (hvalEq.trans hvalY) ▸ hyx
      · obtain ⟨β, hβlam, hβz⟩ := heSurj z hz
        have hβMem : β.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam
        obtain ⟨g, hzg, _⟩ := hrepFunc.2 z hz
        have hβg : ZFSet.pair β.toZFSet g ∈ E :=
          ZFSet.pair_mem_zfComp_iff.mpr ⟨hβMem, (ZFSet.pair_mem_prod.mp (hrepFunc.1 hzg)).2,
            z, hβz, hzg⟩
        have hgEq : g = ZFSet.zfApp E β.toZFSet :=
          (ZFSet.zfApp_eq_of_pair_mem hEFunc.isZFPartialFunc hβg).symm
        have hgFθ : g ∈ funcSpaceM M Psub (rankSlice M θ) := (hrepVal z hz g hzg).1
        have hgVal : uc.val g = z := (hrepVal z hz g hzg).2
        rw [← hgVal]
        refine (uc.val_mem_iff hzf hUfilt hVθM hgFθ hfFθ).mpr ?_
        refine hU.upward _ (hU.fine β hβlam) _
          (ultMemSet_mem hzf hU.Psub_mem (mem_funcSpaceM_iff.mp hgFθ).2 hfM)
          (fun s hs ↦ ?_) (fun _ hs ↦ (mem_ultMemSet_iff.mp hs).1)
        obtain ⟨hsP, hβs⟩ := ZFSet.mem_sep.mp hs
        have hsg : ZFSet.pair s (ZFSet.zfApp g s) ∈ g :=
          pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hgFθ).1 hsP
        have hsf : ZFSet.pair s (ZFSet.zfApp f s) ∈ f := pair_zfApp_mem_of_isFunc hfFunc hsP
        exact mem_ultMemSet_iff.mpr ⟨hsP, ZFSet.zfApp g s, ZFSet.zfApp f s, hsg, hsf,
          (hfSpec s hsP _).mpr ⟨β.toZFSet, hβs, hgEq ▸ rfl⟩⟩
    · have hx0 : x = ∅ := ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hne ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
      subst hx0
      have hemp1 : (∅ : ZFSet.{u}) ∈ rankSlice M ((∅ : ZFSet.{u}).rank + 1) :=
        empty_mem_rankSlice hzf (Order.lt_succ_of_le zero_le)
      have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
      refine ⟨Psub.prod {∅}, constFunc_mem_funcSpaceM hzf hU.Psub_mem hVx1M hemp1, ?_⟩
      rw [← uc.jApp_eq_val_const hempθ]
      exact uc.jApp_empty hM hU hVθM hVθtr hempθ

theorem UltCollapse.mem_N_of_trcl_card_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hθM : θ.toZFSet ∈ M) (hθpos : 0 < θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {x : ZFSet.{u}} (hxθ : x ∈ rankSlice M θ) (hxCard : M.modelCard (ZFSet.trcl {x}) ≤ lam) :
    x ∈ uc.N := by
  obtain ⟨f, hf1, hval⟩ := uc.exists_rep_of_trcl_card_le hM hU hθM hθpos x hxθ hxCard
  have hle : x.rank + 1 ≤ θ :=
    Order.succ_le_of_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hxθ).1)
  have hfθ : f ∈ funcSpaceM M Psub (rankSlice M θ) := by
    obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf1
    exact mem_funcSpaceM_iff.mpr ⟨⟨fun p hp ↦ by
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfF.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hs, rankSlice_subset_of_le hle hy⟩, hfF.2⟩, hfM⟩
  exact hval ▸ uc.val_mem_N hM.isZFModel hU.Psub_mem hU.U_mem (hM.isZFModel.pfa_rSlice_mem hθM) hfθ

end PaperLib.SetTheory

end LambdaClosure
