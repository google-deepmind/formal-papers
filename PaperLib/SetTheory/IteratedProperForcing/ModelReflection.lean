module

public import PaperLib.SetTheory.IteratedProperForcing.ForcedProper
public import PaperLib.SetTheory.IteratedProperForcing.ProperClasses
import Mathlib.ModelTheory.Skolem

/-!
# Countable Elementary Reflection for Forcing and Trivial/Mixed Forced Properness

This module establishes the Downward Löwenheim–Skolem + Mostowski collapse reflection framework
for arbitrary transitive $\mathrm{ZFC}$ models `M`:

1. **Mostowski Collapse & Countable Elementary Submodels (`CountableReflection`)**:
   - `ZFClass.mostowskiCollapse`, `ZFClass.mem_mostowskiCollapse_iff`,
     `ZFClass.mostowskiCollapse_inj_on`, `ZFClass.mostowskiCollapse_mem_iff`
   - `ZFClass.IsZFCModel.exists_countable_elementary_collapse`
   - `ZFClass.IsZFCModel.forces_of_countable_reflection`
   - `ZFClass.IsZFCModel.isForcedProper_of_countable_reflection`
2. **Global Forced Properness of Trivial and Mixed Name Posets (`TrivialAndMixProper`)**:
   - `ZFClass.IsZFCModel.isModelProper_indiscrete`, `ZFClass.nameVal_trivNameLe`,
     `ZFClass.uDef_isTrivNameLe`, `ZFClass.IsZFCModel.isForcedProper_trivNameLe`,
     `ZFClass.IsZFCModel.isForcedProper_mixNameLe`
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Mostowski Collapse and Countable Elementary Reflection -/

section CountableReflection

/-- Well-founded Mostowski collapse of a set `S : Set ZFSet.{u}`. -/
noncomputable def mostowskiCollapse (S : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  ZFSet.mem_wf.fix fun x ih ↦
    ZFSet.iUnion fun z : x.sep (· ∈ S) ↦ {ih z.val (ZFSet.mem_sep.mp z.property).1}

@[simp]
theorem mem_mostowskiCollapse_iff {S : Set ZFSet.{u}} {x w : ZFSet.{u}} :
    w ∈ mostowskiCollapse S x ↔ ∃ z ∈ S, z ∈ x ∧ w = mostowskiCollapse S z := by
  conv_lhs => rw [mostowskiCollapse, WellFounded.fix_eq]
  rw [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨z, hz⟩, hw⟩
    obtain ⟨hzx, hzS⟩ := ZFSet.mem_sep.mp hz
    exact ⟨z, hzS, hzx, ZFSet.mem_singleton.mp hw⟩
  · rintro ⟨z, hzS, hzx, rfl⟩
    exact ⟨⟨z, ZFSet.mem_sep.mpr ⟨hzx, hzS⟩⟩, ZFSet.mem_singleton.mpr rfl⟩

/-- On an extensional set `S`, `mostowskiCollapse S` is injective. -/
theorem mostowskiCollapse_inj_on {S : Set ZFSet.{u}}
    (hext : ∀ x ∈ S, ∀ y ∈ S, (∀ z ∈ S, z ∈ x ↔ z ∈ y) → x = y) :
    ∀ x ∈ S, ∀ y ∈ S, mostowskiCollapse S x = mostowskiCollapse S y → x = y := by
  intro x
  refine ZFSet.mem_wf.induction
    (C := fun x ↦ x ∈ S → ∀ y ∈ S, mostowskiCollapse S x = mostowskiCollapse S y → x = y)
    x fun x ih hxS y hyS hEq ↦ hext x hxS y hyS fun z hzS ↦ ?_
  constructor
  · intro hzx
    have hmem : mostowskiCollapse S z ∈ mostowskiCollapse S y :=
      hEq ▸ mem_mostowskiCollapse_iff.mpr ⟨z, hzS, hzx, rfl⟩
    obtain ⟨z', hz'S, hz'y, hzEq⟩ := mem_mostowskiCollapse_iff.mp hmem
    exact ih z hzx hzS z' hz'S hzEq ▸ hz'y
  · intro hzy
    have hmem : mostowskiCollapse S z ∈ mostowskiCollapse S x :=
      hEq.symm ▸ mem_mostowskiCollapse_iff.mpr ⟨z, hzS, hzy, rfl⟩
    obtain ⟨z', hz'S, hz'x, hzEq⟩ := mem_mostowskiCollapse_iff.mp hmem
    exact (ih z' hz'x hz'S z hzS hzEq.symm).symm ▸ hz'x

/-- On an extensional set `S`, `mostowskiCollapse S` preserves and reflects membership. -/
theorem mostowskiCollapse_mem_iff {S : Set ZFSet.{u}}
    (hext : ∀ x ∈ S, ∀ y ∈ S, (∀ z ∈ S, z ∈ x ↔ z ∈ y) → x = y)
    {x y : ZFSet.{u}} (hxS : x ∈ S) :
    mostowskiCollapse S x ∈ mostowskiCollapse S y ↔ x ∈ y := by
  rw [mem_mostowskiCollapse_iff]
  constructor
  · rintro ⟨z, hzS, hzy, hEq⟩
    exact (mostowskiCollapse_inj_on hext x hxS z hzS hEq).symm ▸ hzy
  · intro hxy
    exact ⟨x, hxS, hxy, rfl⟩

private noncomputable def embedFun {M₀ M : ZFClass.{u}} (e : M₀ ↪ₑ[Language.set] M)
    (x : ZFSet.{u}) : ZFSet.{u} :=
  @dite _ (x ∈ M₀) (Classical.dec _) (fun hx ↦ (e ⟨x, hx⟩).val) (fun _ ↦ ∅)

private lemma embedFun_of_mem {M₀ M : ZFClass.{u}} (e : M₀ ↪ₑ[Language.set] M)
    {x : ZFSet.{u}} (hx : x ∈ M₀) : embedFun e x = (e ⟨x, hx⟩).val := by
  unfold embedFun; split_ifs; rfl

private lemma isElementaryEmbedding_of_hom {M₀ M : ZFClass.{u}} (e : M₀ ↪ₑ[Language.set] M) :
    IsElementaryEmbedding M₀ M (embedFun e) := by
  refine ⟨fun x hx ↦ by rw [embedFun_of_mem e hx]; exact (e ⟨x, hx⟩).property, fun n φ xs ↦ ?_⟩
  have h1 := (e.map_boundedFormula φ Empty.elim xs).symm
  have heq : (e ∘ Empty.elim : Empty → M) = Empty.elim := funext fun x ↦ x.elim
  have hxs : (e ∘ xs) = fun i ↦
      (⟨embedFun e (xs i).val, by rw [embedFun_of_mem e (xs i).property]; exact (e
          (xs i)).property⟩ : M) := by
    funext i; exact Subtype.ext (embedFun_of_mem e (xs i).property).symm
  rw [heq, hxs] at h1
  exact h1

private lemma isZFCModel_of_elementaryEmbedding {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (hM : M.IsZFCModel) (e : M₀ ↪ₑ[Language.set] M) : M₀.IsZFCModel := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let j : ZFSet.{u} → ZFSet.{u} := embedFun e
  have hj : IsElementaryEmbedding M₀ M j := isElementaryEmbedding_of_hom e
  have hEmpty : (∅ : ZFSet.{u}) ∈ M₀ := by
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) uDef_isEmpty
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj Fin.elim0).mpr
      ⟨⟨∅, hrud.empty_mem⟩, rfl⟩
    exact hw ▸ w.property
  have hOmega : ZFSet.omega ∈ M₀ := by
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) uDef_isOmega
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj Fin.elim0).mpr
      ⟨⟨Ordinal.omega0.toZFSet, hzf.pfa_omega0_mem⟩, rfl⟩
    exact (hw.trans ZFSet.omega_eq_toZFSet_omega0.symm) ▸ w.property
  have hUpair : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M₀ → y ∈ M₀ → ({x, y} : ZFSet.{u}) ∈ M₀ := by
    intro x y hx hy
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) (n := 2) (uDef_isUpair.relabel ![1, 2, 0])
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩, ⟨y, hy⟩]).mpr
      ⟨⟨{j x, j y}, hrud.upair_mem (hj.1 x hx) (hj.1 y hy)⟩, rfl⟩
    exact hw ▸ w.property
  have hSUnion : ∀ ⦃x : ZFSet.{u}⦄, x ∈ M₀ → ZFSet.sUnion x ∈ M₀ := by
    intro x hx
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) (n := 1) (uDef_isSUnion.relabel ![1, 0])
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩]).mpr
      ⟨⟨ZFSet.sUnion (j x), hrud.sUnion_mem (hj.1 x hx)⟩, rfl⟩
    exact hw ▸ w.property
  have hSdiff : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M₀ → y ∈ M₀ → x \ y ∈ M₀ := by
    intro x y hx hy
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) (n := 2) (uDef_isSdiff.relabel ![1, 2, 0])
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩, ⟨y, hy⟩]).mpr
      ⟨⟨j x \ j y, hrud.sdiff_mem (hj.1 x hx) (hj.1 y hy)⟩, rfl⟩
    exact hw ▸ w.property
  have hProd : ∀ ⦃x y : ZFSet.{u}⦄, x ∈ M₀ → y ∈ M₀ → ZFSet.prod x y ∈ M₀ := by
    intro x y hx hy
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) (n := 2) (uDef_isProd.relabel ![1, 2, 0])
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩, ⟨y, hy⟩]).mpr
      ⟨⟨ZFSet.prod (j x) (j y), hrud.prod_mem (hj.1 x hx) (hj.1 y hy)⟩, rfl⟩
    exact hw ▸ w.property
  have hRud₀ : M₀.IsRudimentaryClosed := ⟨hEmpty, hOmega, hUpair, hSUnion, hSdiff, hProd⟩
  have hPow₀ : M₀.SatisfiesPowerset := by
    intro x hx
    have hU := UniformDef.ex (C := IsTransitiveClass.{u}) (n := 1)
      (uDef_isPowersetM.relabel ![1, 0])
    obtain ⟨w, hw⟩ := (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩]).mpr
      ⟨⟨powersetM M (j x), hzf.powersetM_mem (hj.1 x hx)⟩, rfl⟩
    have hwEq : w.val = powersetM M₀ x := hw
    change powersetM M₀ x ∈ M₀
    exact hwEq ▸ w.property
  have hComp₀ : M₀.SatisfiesComprehension := by
    intro x hx φ
    let φ2 : Language.set.BoundedFormula M₀ 2 :=
      BoundedFormula.relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1)) φ
    let ψ : Language.set.BoundedFormula M₀ 0 :=
      (((Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inr 0))).iff
        (((Term.var (Sum.inr 1)).bdMem (Term.var (Sum.inl ⟨x, hx⟩))) ⊓ φ2)).all.ex
    have hφ2 : ∀ {N : ZFClass.{u}} (v : M₀ → N) (y z : N),
        φ2.Realize v ![y, z] ↔ φ.Realize (Sum.elim v ![z]) := by
      intro N v y z
      rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
        show (![y, z] ∘ Fin.natAdd 2 : Fin 0 → N) = default from Subsingleton.elim _ _]
      refine iff_of_eq (congrArg (BoundedFormula.Realize φ · default) (funext fun t ↦ ?_))
      rcases t with _ | i
      · rfl
      · fin_cases i; rfl
    have hψM : ψ.Realize e default := by
      let φM : Language.set.Formula (M ⊕ Fin 1) := φ.relabel (Sum.map e id)
      let y := (e ⟨x, hx⟩).val.sep fun z ↦ ∃ hz : z ∈ M, φM.Realize (Sum.elim id ![⟨z, hz⟩])
      have hyM : y ∈ M := hzf.satisfiesComprehension.sep_mem (e ⟨x, hx⟩).property φM
      simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_inf, Term.realize_bdMem,
        Term.realize_var, Sum.elim_inr, Sum.elim_inl]
      refine ⟨⟨y, hyM⟩, fun z ↦ ?_⟩
      have hsnoc : Fin.snoc (Fin.snoc default (⟨y, hyM⟩ : M)) z = ![⟨y, hyM⟩, z] := by
        funext i; fin_cases i <;> rfl
      rw [hsnoc, hφ2]
      change z.val ∈ y ↔ z.val ∈ (e ⟨x, hx⟩).val ∧ φ.Realize (Sum.elim e ![z])
      rw [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ?_
      have hrel : φM.Realize (Sum.elim id ![z]) ↔ φ.Realize (Sum.elim e ![z]) := by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg φ.Realize (funext fun t ↦ by rcases t with _ | _ <;> rfl))
      exact ⟨fun ⟨_, h⟩ ↦ hrel.mp h, fun h ↦ ⟨z.property, hrel.mpr h⟩⟩
    have hψ0 : ψ.Realize id default := by
      have h := e.map_boundedFormula ψ id default
      have hdef : (e ∘ (default : Fin 0 → M₀)) = default := funext fun i ↦ Fin.elim0 i
      rw [Function.comp_id, hdef] at h
      exact h.mp hψM
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_inf, Term.realize_bdMem, Term.realize_var, Sum.elim_inr,
      Sum.elim_inl] at hψ0
    obtain ⟨y, hy⟩ := hψ0
    have hEq : y.val = x.sep fun z ↦ ∃ hz : z ∈ M₀, φ.Realize (Sum.elim id ![⟨z, hz⟩]) := by
      ext z
      rw [ZFSet.mem_sep]
      constructor
      · intro hzy
        have hzM₀ : z ∈ M₀ := htr₀.mem_of_mem y.property hzy
        have h1 := hy ⟨z, hzM₀⟩
        have hsnoc : Fin.snoc (Fin.snoc default y) (⟨z, hzM₀⟩ : M₀) = ![y, ⟨z, hzM₀⟩] := by
          funext i; fin_cases i <;> rfl
        rw [hsnoc, hφ2] at h1
        obtain ⟨hzx, hφz⟩ := h1.mp hzy
        exact ⟨hzx, hzM₀, hφz⟩
      · rintro ⟨hzx, hzM₀, hφz⟩
        have h1 := hy ⟨z, hzM₀⟩
        have hsnoc : Fin.snoc (Fin.snoc default y) (⟨z, hzM₀⟩ : M₀) = ![y, ⟨z, hzM₀⟩] := by
          funext i; fin_cases i <;> rfl
        rw [hsnoc, hφ2] at h1
        exact h1.mpr ⟨hzx, hφz⟩
    exact hEq ▸ y.property
  have hRep₀ : M₀.SatisfiesReplacement := by
    intro x hx ψ huniq
    let ψM : Language.set.Formula (M ⊕ Fin 2) := ψ.relabel (Sum.map e id)
    have hrelψ : ∀ (a b : M), ψM.Realize (Sum.elim id ![a, b]) ↔ ψ.Realize (Sum.elim e ![a, b]) :=
      fun a b ↦ by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg ψ.Realize (funext fun t ↦ by rcases t with _ | _ <;> rfl))
    let ψ_ab : Language.set.BoundedFormula M₀ 2 :=
      BoundedFormula.relabel (Sum.elim Sum.inl (Fin.cases (Sum.inr 0) (fun _ ↦ Sum.inr 1))) ψ
    let ψ_ac : Language.set.BoundedFormula M₀ 3 :=
      BoundedFormula.relabel (Sum.elim Sum.inl (Fin.cases (Sum.inr 0) (fun _ ↦ Sum.inr 2))) ψ
    let φUniq : Language.set.BoundedFormula M₀ 0 :=
      (((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl ⟨x, hx⟩))).imp <|
        (ψ_ab ⊓ (((ψ_ac.imp ((Term.var (Sum.inr (2 : Fin 3))).bdEqual
          (Term.var (Sum.inr 1)))).all))).ex).all
    have hψab : ∀ {N : ZFClass.{u}} (v : M₀ → N) (a b : N),
        ψ_ab.Realize v ![a, b] ↔ ψ.Realize (Sum.elim v ![a, b]) := by
      intro N v a b
      rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
        show (![a, b] ∘ Fin.natAdd 2 : Fin 0 → N) = default from Subsingleton.elim _ _]
      refine iff_of_eq (congrArg (BoundedFormula.Realize ψ · default) (funext fun t ↦ ?_))
      rcases t with _ | i
      · rfl
      · fin_cases i <;> rfl
    have hψac : ∀ {N : ZFClass.{u}} (v : M₀ → N) (a b c : N),
        ψ_ac.Realize v ![a, b, c] ↔ ψ.Realize (Sum.elim v ![a, c]) := by
      intro N v a b c
      rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
        show (![a, b, c] ∘ Fin.natAdd 3 : Fin 0 → N) = default from Subsingleton.elim _ _]
      refine iff_of_eq (congrArg (BoundedFormula.Realize ψ · default) (funext fun t ↦ ?_))
      rcases t with _ | i
      · rfl
      · fin_cases i <;> rfl
    have hUniq0 : φUniq.Realize id default := by
      simp only [φUniq, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        Term.realize_bdMem, Term.realize_var, Sum.elim_inr, Sum.elim_inl]
      intro a ha
      obtain ⟨b, hb, hbuniq⟩ := huniq a ha
      refine ⟨b, ?_, fun c hc ↦ ?_⟩
      · have hs : Fin.snoc (Fin.snoc default a) b = ![a, b] := by funext i; fin_cases i <;> rfl
        rw [hs, hψab]; exact hb
      · have hs : Fin.snoc (Fin.snoc (Fin.snoc default a) b) c = ![a, b, c] := by
          funext i; fin_cases i <;> rfl
        rw [hs, hψac] at hc
        exact hbuniq c hc
    have hUniqM : φUniq.Realize e default := by
      have h := e.map_boundedFormula φUniq id default
      have hdef : (e ∘ (default : Fin 0 → M₀)) = default := funext fun i ↦ Fin.elim0 i
      rw [Function.comp_id, hdef] at h
      exact h.mpr hUniq0
    have huniqM : ∀ a : M, a.val ∈ (e ⟨x, hx⟩).val →
        ∃! b : M, ψM.Realize (Sum.elim id ![a, b]) := by
      simp only [φUniq, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
        Term.realize_bdMem, Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hUniqM
      intro a ha
      obtain ⟨b, hb, hbuniq⟩ := hUniqM a ha
      refine ⟨b, (hrelψ a b).mpr ?_, fun c hc ↦ ?_⟩
      · have hs : Fin.snoc (Fin.snoc default a) b = ![a, b] := by funext i; fin_cases i <;> rfl
        rw [hs, hψab] at hb; exact hb
      · have hs : Fin.snoc (Fin.snoc (Fin.snoc default a) b) c = ![a, b, c] := by
          funext i; fin_cases i <;> rfl
        exact hbuniq c (by rw [hs, hψac]; exact (hrelψ a c).mp hc)
    obtain ⟨yM, hyMM, hyMspec⟩ :=
        hzf.satisfiesReplacement (e ⟨x, hx⟩).val (e ⟨x, hx⟩).property ψM huniqM
    let ψ_az : Language.set.BoundedFormula M₀ 3 :=
      BoundedFormula.relabel (Sum.elim Sum.inl (Fin.cases (Sum.inr 2) (fun _ ↦ Sum.inr 1))) ψ
    have hψaz : ∀ {N : ZFClass.{u}} (v : M₀ → N) (y z a : N),
        ψ_az.Realize v ![y, z, a] ↔ ψ.Realize (Sum.elim v ![a, z]) := by
      intro N v y z a
      rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
        show (![y, z, a] ∘ Fin.natAdd 3 : Fin 0 → N) = default from Subsingleton.elim _ _]
      refine iff_of_eq (congrArg (BoundedFormula.Realize ψ · default) (funext fun t ↦ ?_))
      rcases t with _ | i
      · rfl
      · fin_cases i <;> rfl
    let φRep : Language.set.BoundedFormula M₀ 0 :=
      (((Term.var (Sum.inr (1 : Fin 2))).bdMem (Term.var (Sum.inr 0))).iff <|
        (((Term.var (Sum.inr (2 : Fin 3))).bdMem (Term.var (Sum.inl ⟨x, hx⟩))) ⊓ ψ_az).ex).all.ex
    have hRepM : φRep.Realize e default := by
      simp only [φRep, BoundedFormula.realize_ex, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_inf, Term.realize_bdMem,
        Term.realize_var, Sum.elim_inr, Sum.elim_inl]
      refine ⟨⟨yM, hyMM⟩, fun z ↦ ?_⟩
      change z.val ∈ yM ↔ ∃ a : M, a.val ∈ (e ⟨x, hx⟩).val ∧ ψ_az.Realize e _
      rw [hyMspec z.val]
      constructor
      · rintro ⟨_, a, ha, hψa⟩
        refine ⟨a, ha, ?_⟩
        have hs : Fin.snoc (Fin.snoc (Fin.snoc default (⟨yM, hyMM⟩ : M)) z) a =
            ![⟨yM, hyMM⟩, z, a] := by funext i; fin_cases i <;> rfl
        rw [hs, hψaz]; exact (hrelψ a z).mp hψa
      · rintro ⟨a, ha, hψa⟩
        have hs : Fin.snoc (Fin.snoc (Fin.snoc default (⟨yM, hyMM⟩ : M)) z) a =
            ![⟨yM, hyMM⟩, z, a] := by funext i; fin_cases i <;> rfl
        rw [hs, hψaz] at hψa
        exact ⟨z.property, a, ha, (hrelψ a z).mpr hψa⟩
    have hRep0 : φRep.Realize id default := by
      have h := e.map_boundedFormula φRep id default
      have hdef : (e ∘ (default : Fin 0 → M₀)) = default := funext fun i ↦ Fin.elim0 i
      rw [Function.comp_id, hdef] at h
      exact h.mp hRepM
    simp only [φRep, BoundedFormula.realize_ex, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_inf, Term.realize_bdMem,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl] at hRep0
    obtain ⟨y₀, hy₀⟩ := hRep0
    refine ⟨y₀.val, y₀.property, fun z ↦ ?_⟩
    constructor
    · intro hzy
      have hzM₀ : z ∈ M₀ := htr₀.mem_of_mem y₀.property hzy
      obtain ⟨a, ha, hψa⟩ := (hy₀ ⟨z, hzM₀⟩).mp hzy
      have hs : Fin.snoc (Fin.snoc (Fin.snoc default y₀) (⟨z, hzM₀⟩ : M₀)) a =
          ![y₀, ⟨z, hzM₀⟩, a] := by funext i; fin_cases i <;> rfl
      rw [hs, hψaz] at hψa
      exact ⟨hzM₀, a, ha, hψa⟩
    · rintro ⟨hzM₀, a, ha, hψa⟩
      refine (hy₀ ⟨z, hzM₀⟩).mpr ⟨a, ha, ?_⟩
      have hs : Fin.snoc (Fin.snoc (Fin.snoc default y₀) (⟨z, hzM₀⟩ : M₀)) a =
          ![y₀, ⟨z, hzM₀⟩, a] := by funext i; fin_cases i <;> rfl
      rw [hs, hψaz]; exact hψa
  have hChoice₀ : M₀.SatisfiesChoice := by
    intro x hx h0x
    have hU : UniformDef IsTransitiveClass.{u} 1 fun C xs ↦
        ∃ c : C, ∃ u : C, u.val = ZFSet.sUnion (xs 0).val ∧ ZFSet.IsFunc (xs 0).val u.val c.val ∧
          ∀ a ∈ (xs 0).val, ∀ y, ZFSet.pair a y ∈ c.val → y ∈ a :=
      UniformDef.congr (fun C hCtr xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        refine exists_congr fun c ↦ exists_congr fun u ↦ and_congr_right fun _ ↦
          and_congr_right fun _ ↦ ⟨fun h a ha y hay ↦ h a.val ha y.val hay,
            fun h a ha y hay ↦ h ⟨a, hCtr.mem_of_mem (xs 0).property ha⟩ ha
              ⟨y, pfa_pairR_mem hCtr (hCtr.mem_of_mem c.property hay)⟩ hay⟩) <|
        UniformDef.ex <| UniformDef.ex <|
          (uDef_isSUnion.relabel ![2, 0]).and <|
          (uDef_isFunc.relabel ![2, 0, 1]).and <|
          UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
          UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 3]).imp (UniformDef.of_mem 0 1)
    have h0jx : (∅ : ZFSet.{u}) ∉ j x := by
      have hE : UniformDef IsTransitiveClass.{u} 1 fun _ xs ↦ (∅ : ZFSet.{u}) ∈ (xs 0).val :=
        UniformDef.congr (fun C hCtr xs ↦ by
          simp only [Matrix.cons_val_zero]
          exact ⟨fun hmem ↦ ⟨⟨∅, hCtr.mem_of_mem (xs 0).property hmem⟩, rfl, hmem⟩,
            fun ⟨e, he, hmem⟩ ↦ he ▸ hmem⟩) <|
          UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and (UniformDef.of_mem 0 1)
      intro hmem
      exact h0x ((hE.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩]).mpr hmem)
    obtain ⟨cM, hcMM, hcFunc, hcCh⟩ := hM.satisfiesChoice (j x) (hj.1 x hx) h0jx
    have hMwit : ∃ c : M, ∃ u : M, u.val = ZFSet.sUnion (j x) ∧ ZFSet.IsFunc (j x) u.val c.val ∧
        ∀ a ∈ j x, ∀ y, ZFSet.pair a y ∈ c.val → y ∈ a :=
      ⟨⟨cM, hcMM⟩, ⟨ZFSet.sUnion (j x), hrud.sUnion_mem (hj.1 x hx)⟩, rfl, hcFunc, hcCh⟩
    obtain ⟨c, u, huEq, hcF, hcC⟩ :=
      (hU.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨x, hx⟩]).mpr hMwit
    exact ⟨c.val, c.property, huEq ▸ hcF, hcC⟩
  exact ⟨⟨htr₀, hRud₀, hPow₀, hComp₀, hRep₀⟩, hChoice₀⟩

/-- **Downward Löwenheim–Skolem + Mostowski Collapse** for transitive $\mathrm{ZFC}$ models:
for any `M.IsZFCModel` and any finite tuple `v : Fin k → M`, there exist a countable transitive
$\mathrm{ZFC}$ model `M₀` and an elementary embedding `j : M₀ ↪ₑ M` covering `v`. -/
theorem IsZFCModel.exists_countable_elementary_collapse {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {k : ℕ} (v : Fin k → M) :
    ∃ (M₀ : ZFClass.{u}) (j : ZFSet.{u} → ZFSet.{u}),
      M₀.Countable ∧ M₀.IsZFCModel ∧ IsElementaryEmbedding M₀ M j ∧
      ∀ i : Fin k, ∃ x ∈ M₀, j x = (v i).val := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have h1 : (Cardinal.aleph0 : Cardinal.{u + 1}) ≤ Cardinal.aleph0 := le_rfl
  have h2 : Cardinal.lift.{u + 1} (Cardinal.mk (Set.range v)) ≤
      Cardinal.lift.{u + 1} (Cardinal.aleph0 : Cardinal.{u + 1}) := by
    rw [Cardinal.lift_id, Cardinal.lift_id]
    exact (Set.finite_range v).mk_lt_aleph0.le
  have h3 : Cardinal.lift.{u + 1} (Language.set).card ≤
      Cardinal.lift.{0} (Cardinal.aleph0 : Cardinal.{u + 1}) := by
    rw [Language.set.card_eq_one, Cardinal.lift_one, Cardinal.lift_id']
    simp
  have h4 : Cardinal.lift.{u + 1} (Cardinal.aleph0 : Cardinal.{u + 1}) ≤
      Cardinal.lift.{u + 1} (Cardinal.mk M) := by
    rw [Cardinal.lift_id, Cardinal.lift_id]
    have hEq : (Cardinal.aleph0 : Cardinal.{u + 1}) = Cardinal.mk (ULift.{u + 1} ℕ) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    rw [hEq]
    refine Cardinal.mk_le_of_injective (f := fun n : ULift.{u + 1} ℕ ↦
      (⟨(n.down : Ordinal.{u}).toZFSet,
        hzf.ord_mem_of_lt (Ordinal.natCast_lt_omega0 n.down) hzf.pfa_omega0_mem⟩ : M)) ?_
    intro m n hEq
    exact ULift.ext (Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val hEq)))
  obtain ⟨S, hvS, hScard⟩ :=
    FirstOrder.Language.exists_elementarySubstructure_card_eq (L := Language.set) (M := M)
      (Set.range v) (Cardinal.aleph0 : Cardinal.{u + 1}) h1 h2 h3 h4
  rw [Cardinal.lift_id, Cardinal.lift_id] at hScard
  have hScnt : Countable S := Cardinal.mk_le_aleph0_iff.mp hScard.le
  let S0 : Set ZFSet.{u} := Subtype.val '' (S : Set M)
  have hExt : ∀ x ∈ S0, ∀ y ∈ S0, (∀ z ∈ S0, z ∈ x ↔ z ∈ y) → x = y := by
    rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩ hiff
    let φExt : Language.set.Formula (Fin 2) :=
      ((((Term.var (Sum.inr (0 : Fin 1))).bdMem (Term.var (Sum.inl (0 : Fin 2)))).iff
        ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl 1)))).all).imp
        ((Term.var (Sum.inl (0 : Fin 2))).bdEqual (Term.var (Sum.inl 1)))
    have hφ : φExt.Realize ![a, b] := by
      simp only [φExt, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
        Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro hall
      apply Subtype.ext; apply ZFSet.ext; intro z
      constructor
      · intro hza
        exact (hall ⟨z, htr.mem_of_mem a.property hza⟩).mp hza
      · intro hzb
        exact (hall ⟨z, htr.mem_of_mem b.property hzb⟩).mpr hzb
    have hφS := (S.isElementary φExt ![⟨a, haS⟩, ⟨b, hbS⟩]).mp hφ
    simp only [φExt, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hφS
    have heqS : (⟨a, haS⟩ : S) = ⟨b, hbS⟩ := hφS fun z ↦
      hiff z.val.val ⟨z.val, z.property, rfl⟩
    exact congrArg (fun t : S ↦ t.val.val) heqS
  let M₀ : ZFClass.{u} := Set.range (fun a : S ↦ mostowskiCollapse S0 a.val.val)
  have hM₀cnt : M₀.Countable := Set.countable_range _
  have hM₀tr : M₀.IsTransitiveClass := by
    rintro _ ⟨a, rfl⟩ w hw
    obtain ⟨z, ⟨b, hbS, rfl⟩, _, rfl⟩ := mem_mostowskiCollapse_iff.mp hw
    exact ⟨⟨b, hbS⟩, rfl⟩
  let toM₀ : S → M₀ := fun a ↦ ⟨mostowskiCollapse S0 a.val.val, ⟨a, rfl⟩⟩
  have htoM₀_bij : Function.Bijective toM₀ := by
    refine ⟨fun a b hEq ↦ ?_, fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
    have h1 := mostowskiCollapse_inj_on hExt a.val.val ⟨a.val, a.property, rfl⟩ b.val.val ⟨b.val,
        b.property, rfl⟩
      (congrArg Subtype.val hEq)
    exact Subtype.ext (Subtype.ext h1)
  let eqv : S ≃[Language.set] M₀ :=
    { Equiv.ofBijective toM₀ htoM₀_bij with
      map_fun' := fun f _ ↦ Empty.elim f
      map_rel' := fun R xs ↦ by
        cases R
        change mostowskiCollapse S0 (xs 0).val.val ∈ mostowskiCollapse S0 (xs 1).val.val ↔
          (xs 0).val.val ∈ (xs 1).val.val
        exact mostowskiCollapse_mem_iff hExt ⟨(xs 0).val, (xs 0).property, rfl⟩ }
  let e : M₀ ↪ₑ[Language.set] M :=
    { toFun := fun x ↦ (eqv.symm x).val
      map_formula' := fun n φ xs ↦ by
        have h1 := S.isElementary φ (fun i ↦ eqv.symm (xs i))
        have h2 := StrongHomClass.realize_formula eqv.symm φ (v := xs)
        exact h1.trans h2 }
  have hM₀zfc : M₀.IsZFCModel := isZFCModel_of_elementaryEmbedding hM₀tr hM e
  refine ⟨M₀, embedFun e, hM₀cnt, hM₀zfc, isElementaryEmbedding_of_hom e, fun i ↦ ?_⟩
  have hviS : v i ∈ S := hvS ⟨i, rfl⟩
  let x : M₀ := eqv ⟨v i, hviS⟩
  refine ⟨x.val, x.property, ?_⟩
  rw [embedFun_of_mem e x.property]
  change (eqv.symm (eqv ⟨v i, hviS⟩)).val.val = (v i).val
  rw [eqv.symm_apply_apply]

private lemma isElementaryEmbedding_empty {M₀ M : ZFClass.{u}} (htr₀ : M₀.IsTransitiveClass)
    (htr : M.IsTransitiveClass) {j : ZFSet.{u} → ZFSet.{u}}
    (hj : IsElementaryEmbedding M₀ M j) (he₀ : (∅ : ZFSet.{u}) ∈ M₀) : j ∅ = ∅ :=
  (uDef_isEmpty.iff_of_isElementaryEmbedding htr₀ htr hj ![⟨∅, he₀⟩]).mp rfl

/-- **Countable Reflection Principle for `PfaForces`**: to prove
`PfaForces M pSet leSet p₀ φ v default`
for an arbitrary transitive `ZFC` model `M`, it suffices to prove `φ` in `M₀[G₀]` for every
countable transitive `ZFC` model `M₀` and `M₀`-generic filter `G₀` containing the reflected
condition `p₀'`, under an arbitrary `UniformDef IsZFCModel` side hypothesis `R`. -/
theorem IsZFCModel.forces_of_countable_reflection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {m k : ℕ} (φ : Language.set.Formula (Fin m))
    {R : ∀ C : ZFClass.{u}, (Fin (3 + (m + k)) → C) → Prop}
    (hRdef : UniformDef IsZFCModel.{u} (3 + (m + k)) R)
    {pSet leSet p₀ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hp₀ : p₀ ∈ pSet)
    (v : Fin m → M) (w : Fin k → M)
    (hRM : R M (Fin.append
      ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨p₀, hM.isZFModel.isTransitiveClass.mem_of_mem hpM hp₀⟩]
      (Fin.append v w)))
    (hrefl : ∀ (M₀ : ZFClass.{u}), M₀.Countable → ∀ hM₀ : M₀.IsZFCModel,
      ∀ (pSet₀ leSet₀ p₀' : ZFSet.{u}) (hp₀M : pSet₀ ∈ M₀) (hle₀M : leSet₀ ∈ M₀)
        (_hP₀ : ZFSet.IsZFForcingPoset pSet₀ leSet₀ ∅) (hp₀' : p₀' ∈ pSet₀)
        (v₀ : Fin m → M₀) (w₀ : Fin k → M₀),
        R M₀ (Fin.append
          ![⟨pSet₀, hp₀M⟩, ⟨leSet₀, hle₀M⟩,
            ⟨p₀', hM₀.isZFModel.isTransitiveClass.mem_of_mem hp₀M hp₀'⟩]
          (Fin.append v₀ w₀)) →
        ∀ G₀ : Set ZFSet.{u}, p₀' ∈ G₀ → M₀.IsGenericFilter pSet₀ leSet₀ ∅ G₀ →
          φ.Realize (M := M₀.genericExtension G₀)
            (fun i ↦ ⟨ZFSet.nameVal G₀ (v₀ i).val, ⟨(v₀ i).val, (v₀ i).property, rfl⟩⟩)) :
    PfaForces M pSet leSet p₀ φ (fun i ↦ (v i).val) default := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let tuple : Fin (3 + (m + k)) → M :=
    Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨p₀, htr.mem_of_mem hpM hp₀⟩] (Fin.append v w)
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let pre : Fin (3 + (m + k)) → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre : ∀ idx, j (pre idx).val = (tuple idx).val := fun idx ↦
    (Classical.choose_spec (hcov idx)).2
  let pSet₀ : M₀ := pre (Fin.castAdd (m + k) 0)
  let leSet₀ : M₀ := pre (Fin.castAdd (m + k) 1)
  let p₀' : M₀ := pre (Fin.castAdd (m + k) 2)
  let v₀ : Fin m → M₀ := fun i ↦ pre (Fin.natAdd 3 (Fin.castAdd k i))
  let w₀ : Fin k → M₀ := fun i ↦ pre (Fin.natAdd 3 (Fin.natAdd m i))
  have hjP : j pSet₀.val = pSet := by
    simpa [pSet₀, tuple, Fin.append_left] using hpre (Fin.castAdd (m + k) 0)
  have hjle : j leSet₀.val = leSet := by
    simpa [leSet₀, tuple, Fin.append_left] using hpre (Fin.castAdd (m + k) 1)
  have hjp₀ : j p₀'.val = p₀ := by
    simpa [p₀', tuple, Fin.append_left] using hpre (Fin.castAdd (m + k) 2)
  have hjv : ∀ i, j (v₀ i).val = (v i).val := fun i ↦ by
    simpa [v₀, tuple, Fin.append_right, Fin.append_left] using
      hpre (Fin.natAdd 3 (Fin.castAdd k i))
  have hje : j ∅ = ∅ := isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset pSet₀.val leSet₀.val ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pSet₀, leSet₀, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [hjP, hjle, hje] using hP)
  have hp₀' : p₀'.val ∈ pSet₀.val :=
    ((UniformDef.of_mem (C := IsTransitiveClass.{u}) (0 : Fin 2) 1)
      |>.iff_of_isElementaryEmbedding htr₀ htr hj ![p₀', pSet₀]).mpr
      (by simpa [hjp₀, hjP] using hp₀)
  have hpreEq : Fin.append ![pSet₀, leSet₀, p₀'] (Fin.append v₀ w₀) = pre := by
    funext idx
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
    · fin_cases a <;> rfl
    · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) b <;>
        simp only [Fin.append_right, Fin.append_left, v₀, w₀]
  have hR₀ : R M₀ (Fin.append ![pSet₀, leSet₀, p₀'] (Fin.append v₀ w₀)) := by
    rw [hpreEq]
    refine (hRdef.iff_of_isElementaryEmbedding hM₀ hM hj pre).mpr ?_
    have hImg : (fun idx ↦ (⟨j (pre idx).val, hj.1 (pre idx).val (pre idx).property⟩ : M)) =
        tuple := by
      funext idx; exact Subtype.ext (hpre idx)
    rw [hImg]; exact hRM
  have hFor₀ : PfaForces M₀ pSet₀.val leSet₀.val p₀'.val φ (fun i ↦ (v₀ i).val) default := by
    refine forces_of_dense hP₀ hp₀' fun q hq hqp₀' ↦ ?_
    obtain ⟨G₀, hqG₀, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hq
    have hp₀'G₀ : p₀'.val ∈ G₀ := hG₀.2.2.1 q hqG₀ p₀'.val hp₀' hqp₀'
    have hReal := hrefl M₀ hM₀cnt hM₀ pSet₀.val leSet₀.val p₀'.val pSet₀.property leSet₀.property
        hP₀ hp₀' v₀ w₀
      hR₀ G₀ hp₀'G₀ hG₀
    obtain ⟨r₀, hr₀G₀, hForR₀⟩ :=
      (forces_formula_truth_iff hzf₀ hP₀ pSet₀.property leSet₀.property hG₀ v₀ φ).mp hReal
    obtain ⟨r, hrG₀, hrq, hrr₀⟩ := hG₀.2.2.2.1 q hqG₀ r₀ hr₀G₀
    exact ⟨r, hG₀.1 r hrG₀, hrq, hForR₀.mono hP₀ (hG₀.1 r hrG₀) hrr₀⟩
  let fargs : Fin (3 + m) → M₀ := Fin.append ![pSet₀, leSet₀, p₀'] v₀
  have hForM := ((uDef_forces_formula φ).iff_of_isElementaryEmbedding hzf₀ hzf hj fargs).mp (by
    have h0 : (fargs ⟨0, by omega⟩).val = pSet₀.val := rfl
    have h1 : (fargs ⟨1, by omega⟩).val = leSet₀.val := rfl
    have h2 : (fargs ⟨2, by omega⟩).val = p₀'.val := rfl
    have hv' : (fun i : Fin m ↦ (fargs ⟨3 + i.val, by omega⟩).val) = fun i ↦ (v₀ i).val := by
      funext i; simp [fargs, Fin.append, Fin.addCases]
    rw [h0, h1, h2, hv']; exact hFor₀)
  have h0M : j (fargs ⟨0, by omega⟩).val = pSet := hjP
  have h1M : j (fargs ⟨1, by omega⟩).val = leSet := hjle
  have h2M : j (fargs ⟨2, by omega⟩).val = p₀ := hjp₀
  have hvM : (fun i : Fin m ↦ j (fargs ⟨3 + i.val, by omega⟩).val) = fun i ↦ (v i).val := by
    funext i; simpa [fargs, Fin.append, Fin.addCases] using hjv i
  simpa only [h0M, h1M, h2M, hvM] using hForM

/-- **Countable Reflection Principle for `IsForcedProper`**: to prove
`IsForcedProper M pSet leSet Q leDot`, it suffices to prove `(M₀[G₀]).IsModelProper Q₀ leDot₀^{G₀}`
for every countable transitive `ZFC` model `M₀` and `M₀`-generic filter `G₀`, under an arbitrary
`UniformDef IsZFCModel` side hypothesis `R`. -/
theorem IsZFCModel.isForcedProper_of_countable_reflection {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {k : ℕ} {R : ∀ C : ZFClass.{u}, (Fin (4 + k) → C) → Prop}
    (hRdef : UniformDef IsZFCModel.{u} (4 + k) R)
    {pSet leSet Q leDot : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal) (hleDotM : leDot ∈ M)
    (hNP : IsNamePoset pSet leSet Q leDot) (w : Fin k → M)
    (hRM : R M (Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩] w))
    (hrefl : ∀ (M₀ : ZFClass.{u}), M₀.Countable → ∀ _hM₀ : M₀.IsZFCModel,
      ∀ (pSet₀ leSet₀ Q₀ leDot₀ : ZFSet.{u}) (hp₀M : pSet₀ ∈ M₀) (hle₀M : leSet₀ ∈ M₀)
        (hQ₀M : Q₀ ∈ M₀) (hleDot₀M : leDot₀ ∈ M₀),
        ZFSet.IsZFForcingPoset pSet₀ leSet₀ ∅ → Q₀.IsOrdinal →
        IsNamePoset pSet₀ leSet₀ Q₀ leDot₀ →
        ∀ (w₀ : Fin k → M₀),
          R M₀ (Fin.append ![⟨pSet₀, hp₀M⟩, ⟨leSet₀, hle₀M⟩, ⟨Q₀, hQ₀M⟩, ⟨leDot₀, hleDot₀M⟩] w₀) →
          ∀ G₀ : Set ZFSet.{u}, M₀.IsGenericFilter pSet₀ leSet₀ ∅ G₀ →
            (M₀.genericExtension G₀).IsModelProper Q₀ (ZFSet.nameVal G₀ leDot₀) ∅) :
    IsForcedProper M pSet leSet Q leDot := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  let tuple : Fin (4 + k) → M :=
    Fin.append ![⟨pSet, hpM⟩, ⟨leSet, hleM⟩, ⟨Q, hQM⟩, ⟨leDot, hleDotM⟩] w
  obtain ⟨M₀, j, hM₀cnt, hM₀, hj, hcov⟩ := hM.exists_countable_elementary_collapse tuple
  let hzf₀ := hM₀.isZFModel; let htr₀ := hzf₀.isTransitiveClass
  let pre : Fin (4 + k) → M₀ := fun idx ↦
    ⟨Classical.choose (hcov idx), (Classical.choose_spec (hcov idx)).1⟩
  have hpre : ∀ idx, j (pre idx).val = (tuple idx).val := fun idx ↦
    (Classical.choose_spec (hcov idx)).2
  let pSet₀ : M₀ := pre (Fin.castAdd k 0)
  let leSet₀ : M₀ := pre (Fin.castAdd k 1)
  let Q₀ : M₀ := pre (Fin.castAdd k 2)
  let leDot₀ : M₀ := pre (Fin.castAdd k 3)
  let w₀ : Fin k → M₀ := fun i ↦ pre (Fin.natAdd 4 i)
  have hjP : j pSet₀.val = pSet := by
    simpa [pSet₀, tuple, Fin.append_left] using hpre (Fin.castAdd k 0)
  have hjle : j leSet₀.val = leSet := by
    simpa [leSet₀, tuple, Fin.append_left] using hpre (Fin.castAdd k 1)
  have hjQ : j Q₀.val = Q := by
    simpa [Q₀, tuple, Fin.append_left] using hpre (Fin.castAdd k 2)
  have hjleDot : j leDot₀.val = leDot := by
    simpa [leDot₀, tuple, Fin.append_left] using hpre (Fin.castAdd k 3)
  have hje : j ∅ = ∅ := isElementaryEmbedding_empty htr₀ htr hj hzf₀.isRudimentaryClosed.empty_mem
  have hP₀ : ZFSet.IsZFForcingPoset pSet₀.val leSet₀.val ∅ :=
    (uDef_isForcingPoset.iff_of_isElementaryEmbedding htr₀ htr hj
      ![pSet₀, leSet₀, ⟨∅, hzf₀.isRudimentaryClosed.empty_mem⟩]).mpr
      (by simpa [hjP, hjle, hje] using hP)
  have hQ₀ : Q₀.val.IsOrdinal :=
    (uDef_isOrd.iff_of_isElementaryEmbedding htr₀ htr hj ![Q₀]).mpr (by simpa [hjQ] using hQ)
  have hNP₀ : IsNamePoset pSet₀.val leSet₀.val Q₀.val leDot₀.val := by
    have hCM : IsClassNamePoset M pSet leSet Q leDot :=
      (isClassNamePoset_iff_isNamePoset hzf hpM hleM hQM hleDotM).mpr hNP
    have hC₀ : IsClassNamePoset M₀ pSet₀.val leSet₀.val Q₀.val leDot₀.val :=
      (uDef_isClassNamePoset.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pSet₀, leSet₀, Q₀, leDot₀]).mpr (by simpa [hjP, hjle, hjQ, hjleDot] using hCM)
    exact (isClassNamePoset_iff_isNamePoset hzf₀ pSet₀.property leSet₀.property Q₀.property
        leDot₀.property).mp hC₀
  have hpreEq : Fin.append ![pSet₀, leSet₀, Q₀, leDot₀] w₀ = pre := by
    funext idx
    refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) idx
    · fin_cases a <;> rfl
    · simp only [Fin.append_right, w₀]
  have hR₀ : R M₀ (Fin.append ![pSet₀, leSet₀, Q₀, leDot₀] w₀) := by
    rw [hpreEq]
    refine (hRdef.iff_of_isElementaryEmbedding hM₀ hM hj pre).mpr ?_
    have hImg : (fun idx ↦ (⟨j (pre idx).val, hj.1 (pre idx).val (pre idx).property⟩ : M)) =
        tuple := by
      funext idx; exact Subtype.ext (hpre idx)
    rw [hImg]; exact hRM
  have hFP₀ : IsForcedProper M₀ pSet₀.val leSet₀.val Q₀.val leDot₀.val := by
    refine ⟨hQ₀, hNP₀, forces_of_dense hP₀ hP₀.1 fun q hq _ ↦ ?_⟩
    obtain ⟨G₀, hqG₀, hG₀⟩ := exists_isGenericFilter_of_countable hM₀cnt hP₀ hq
    have hPropG₀ :=
        hrefl M₀ hM₀cnt hM₀ pSet₀.val leSet₀.val Q₀.val leDot₀.val pSet₀.property leSet₀.property
      Q₀.property leDot₀.property hP₀ hQ₀ hNP₀ w₀ hR₀ G₀ hG₀
    obtain ⟨r₀, hr₀G₀, hForR₀⟩ := exists_forces_fProperCore_of_isModelProper hM₀ hP₀ pSet₀.property
      leSet₀.property Q₀.property hQ₀ leDot₀.property hG₀ hPropG₀
    obtain ⟨r, hrG₀, hrq, hrr₀⟩ := hG₀.2.2.2.1 q hqG₀ r₀ hr₀G₀
    exact ⟨r, hG₀.1 r hrG₀, hrq, hForR₀.mono hP₀ (hG₀.1 r hrG₀) hrr₀⟩
  have hCFP₀ : IsClassForcedProper M₀ pSet₀.val leSet₀.val Q₀.val leDot₀.val :=
    (isClassForcedProper_iff_isForcedProper hzf₀ pSet₀.property leSet₀.property Q₀.property
        leDot₀.property).mpr hFP₀
  have hCFPM : IsClassForcedProper M pSet leSet Q leDot := by
    simpa [hjP, hjle, hjQ, hjleDot] using
      (uDef_isClassForcedProper.iff_of_isElementaryEmbedding htr₀ htr hj
        ![pSet₀, leSet₀, Q₀, leDot₀]).mp hCFP₀
  exact (isClassForcedProper_iff_isForcedProper hzf hpM hleM hQM hleDotM).mp hCFPM

end CountableReflection

/-! ### 2. Global Forced Properness of Trivial and Mixed Name Posets -/

section TrivialAndMixProper

/-- Any indiscrete forcing poset `(Q, Q.prod Q, ∅)` (`∅ ∈ Q ∈ M`) is `M`-`σ`-closed and hence
`M`-proper. -/
theorem IsZFCModel.isModelProper_indiscrete {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {Q : ZFSet.{u}} (hQM : Q ∈ M) (heQ : (∅ : ZFSet.{u}) ∈ Q) :
    M.IsModelProper Q (Q.prod Q) ∅ := by
  let hrud := hM.isZFModel.isRudimentaryClosed
  have hP : ZFSet.IsZFForcingPoset Q (Q.prod Q) ∅ :=
    ⟨heQ, fun _ h ↦ h,
     fun a ha ↦ ZFSet.pair_mem_prod.mpr ⟨ha, ha⟩,
     fun a ha _ _ c hc _ _ ↦ ZFSet.pair_mem_prod.mpr ⟨ha, hc⟩,
     fun a ha ↦ ZFSet.pair_mem_prod.mpr ⟨ha, heQ⟩⟩
  refine hM.isModelProper_of_isModelSigmaClosed
    ⟨hP, hQM, hrud.prod_mem hQM hQM, hrud.empty_mem, fun f _ hfFunc _ ↦ ?_⟩
  refine ⟨∅, heQ, fun n ↦ ZFSet.pair_mem_prod.mpr ⟨heQ, ?_⟩⟩
  have hfDom := (ZFSet.isFunc_iff_partialFunc.mp hfFunc).2.1
  have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
  exact (ZFSet.pair_mem_prod.mp (hfFunc.1 (ZFSet.pair_zfApp_mem (hfDom.symm ▸ hnω)))).2

/-- `trivNameLe Q` evaluates to `Q.prod Q` in every generic extension (`∅ ∈ G`). -/
theorem nameVal_trivNameLe {Q : ZFSet.{u}} {G : Set ZFSet.{u}} (heG : (∅ : ZFSet.{u}) ∈ G) :
    ZFSet.nameVal G (trivNameLe Q) = Q.prod Q := by
  ext w
  rw [ZFSet.mem_nameVal_iff, ZFSet.mem_prod]
  constructor
  · rintro ⟨σ, p, _, hmem, rfl⟩
    obtain ⟨a, ha, b, hb, hEq⟩ := mem_trivNameLe_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [ZFSet.nameVal_checkName heG]
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨ZFSet.checkName ∅ (ZFSet.pair a b), ∅, heG,
      mem_trivNameLe_iff.mpr ⟨a, ha, b, hb, rfl⟩, ZFSet.nameVal_checkName heG _⟩

/-- `trivNameLe Q` is uniformly first-order definable over transitive `ZF` models. -/
theorem uDef_isTrivNameLe :
    UniformDef IsZFModel.{u} 2 (fun _ xs ↦ (xs 1).val = trivNameLe (xs 0).val) := by
  have hBody : UniformDef IsZFModel.{u} 3
      (fun _ xs ↦ ∃ a ∈ (xs 1).val, ∃ b ∈ (xs 1).val,
        (xs 0).val = ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) ∅) :=
    UniformDef.congr (fun C hC xs ↦ by
      let htr := hC.isTransitiveClass; let hrud := hC.isRudimentaryClosed
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, b, hb, hw⟩
        have haC : a ∈ C := htr.mem_of_mem (xs 1).property ha
        have hbC : b ∈ C := htr.mem_of_mem (xs 1).property hb
        refine ⟨⟨a, haC⟩, ha, ⟨b, hbC⟩, hb, ⟨∅, hrud.empty_mem⟩, rfl,
          ⟨ZFSet.pair a b, hrud.pair_mem haC hbC⟩, rfl,
          ⟨ZFSet.checkName ∅ (ZFSet.pair a b),
            hC.pfa_check_mem hrud.empty_mem (hrud.pair_mem haC hbC)⟩,
          (hasCheckName_iff_eq hC (hrud.pair_mem haC hbC)).mpr rfl, hw⟩
      · rintro ⟨a, ha, b, hb, e, he, z, hz, c, hc, hw⟩
        rw [hz] at hc
        have hcEq : c.val = ZFSet.checkName ∅ (ZFSet.pair a.val b.val) :=
          (hasCheckName_iff_eq hC (hrud.pair_mem a.property b.property)).mp hc
        exact ⟨a.val, ha, b.val, hb, by rw [hw, hcEq, he]⟩) <|
      UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
      UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
      UniformDef.ex <| ((uDef_isEmpty.mono fun _ (h : IsZFModel _) ↦ h.isTransitiveClass).relabel
        ![0]).and <|
      UniformDef.ex <| ((uDef_isPair.mono fun _ (h : IsZFModel _) ↦ h.isTransitiveClass).relabel
        ![3, 2, 0]).and <|
      UniformDef.ex <| ((uDef_hasCheckName.mono
        fun _ (h : IsZFModel _) ↦ h.isTransitiveClass).relabel ![1, 0]).and <|
      ((uDef_isPair.mono fun _ (h : IsZFModel _) ↦ h.isTransitiveClass).relabel ![0, 2, 5])
  refine UniformDef.congr (fun C hC xs ↦ ?_)
    (UniformDef.all ((UniformDef.of_mem 0 2).iff hBody))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro hEq w
    change w.val ∈ (xs 1).val ↔ _
    rw [hEq, mem_trivNameLe_iff]
  · intro hall
    apply ZFSet.ext; intro w
    rw [mem_trivNameLe_iff]
    constructor
    · intro hw
      exact (hall ⟨w, hC.isTransitiveClass.mem_of_mem (xs 1).property hw⟩).mp hw
    · rintro ⟨a, ha, b, hb, rfl⟩
      have hwM : ZFSet.pair (ZFSet.checkName ∅ (ZFSet.pair a b)) ∅ ∈ C :=
        hC.isRudimentaryClosed.pair_mem
          (hC.pfa_check_mem hC.isRudimentaryClosed.empty_mem
            (hC.isRudimentaryClosed.pair_mem
              (hC.isTransitiveClass.mem_of_mem (xs 0).property ha)
              (hC.isTransitiveClass.mem_of_mem (xs 0).property hb)))
          hC.isRudimentaryClosed.empty_mem
      exact (hall ⟨_, hwM⟩).mpr ⟨a, ha, b, hb, rfl⟩

/-- `trivNameLe Q` is globally `IsForcedProper` over any forcing poset in `M` (`Q` an ordinal
with `∅ ∈ Q`). -/
theorem IsZFCModel.isForcedProper_trivNameLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (heQ : (∅ : ZFSet.{u}) ∈ Q) :
    IsForcedProper M pSet leSet Q (trivNameLe Q) := by
  have hNP : IsNamePoset pSet leSet Q (trivNameLe Q) := isNamePoset_trivNameLe hP heQ
  have hleDotM : trivNameLe Q ∈ M := hM.isZFModel.trivNameLe_mem hQM
  have hRdef : UniformDef IsZFCModel.{u} (4 + 0) (fun _ xs ↦ (xs 3).val = trivNameLe (xs 2).val) :=
    (uDef_isTrivNameLe.mono fun _ h ↦ h.isZFModel).relabel ![2, 3]
  refine hM.isForcedProper_of_countable_reflection (k := 0) hRdef hP hpM hleM hQM hQ hleDotM hNP
    Fin.elim0 rfl fun M₀ _ hM₀ pSet₀ leSet₀ Q₀ leDot₀ hp₀M hle₀M hQ₀M _ hP₀ _ hNP₀ _ hEq G₀ hG₀ ↦ ?_
  have hleEq : leDot₀ = trivNameLe Q₀ := hEq
  rw [hleEq, nameVal_trivNameLe hG₀.2.1]
  have hMG := genericExtension_isZFCModel hM₀ hP₀ hp₀M hle₀M hG₀
  have hQM_G : Q₀ ∈ M₀.genericExtension G₀ :=
    pfa_subset_genExt hM₀.isZFModel hM₀.isZFModel.isRudimentaryClosed.empty_mem hG₀ hQ₀M
  exact hMG.isModelProper_indiscrete hQM_G hNP₀.1

/-- Unconditional mixing lemma for `IsForcedProper`: given `p₀` forcing `leRaw` to be a proper
poset on an ordinal `Q` (`∅ ∈ Q`), `mixNameLe pSet leSet Q p₀ leRaw` is `IsForcedProper`. -/
theorem IsZFCModel.isForcedProper_mixNameLe {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet Q p₀ leRaw : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet ∅)
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hQM : Q ∈ M) (hQ : Q.IsOrdinal)
    (heQ : (∅ : ZFSet.{u}) ∈ Q) (hp₀ : p₀ ∈ pSet)
    (hNPmix : IsNamePoset pSet leSet Q (mixNameLe pSet leSet Q p₀ leRaw))
    (hsub : ForcesSub pSet leSet p₀ leRaw (ZFSet.checkName ∅ (Q.prod Q)))
    (hfor : PfaForces (setClass (nameSlice M pSet (properSliceOrd Q))) pSet leSet p₀ fProperCore
      ![ZFSet.checkName ∅ Q, leRaw, ZFSet.checkName ∅ Ordinal.omega0.toZFSet] default) :
    IsForcedProper M pSet leSet Q (mixNameLe pSet leSet Q p₀ leRaw) :=
  isForcedProper_mixNameLe_of_triv hP hp₀
    (hM.isForcedProper_trivNameLe hP hpM hleM hQM hQ heQ) hNPmix hsub hfor

end TrivialAndMixProper

end ZFClass
