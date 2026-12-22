module

public import PaperLib.SetTheory.IteratedProperForcing.ModelUltrapower

/-!
# Łoś's Theorem, Elementarity, and Collapse Uniformity

Proof (under standard Lean axioms) of Łoś's Theorem and elementary embedding properties for
internal set-sized ultrapowers `UltCollapse M Psub U V`:
- `mDef_realize_setClass`: satisfaction of any `Language.set.BoundedFormula` in `V ∈ M` is
  definable in `M`.
- `UltCollapse.los`: full Łoś's Theorem for `Ult(V, U)`.
- `UltCollapse.elementary`: elementarity of `j : V → N` for every `Language.set.Formula`.
- `UltCollapse.val_eq_of_subset` / `UltCollapse.jApp_eq_of_subset`: independence of `π([f]_U)`
  and `j(a)` from the ambient transitive cutoff `V₁ ⊆ V₂`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

open PaperLib.SetTheory

section LosTheorem

private theorem mDef_all_mem_const {M : ZFClass.{u}} {V : ZFSet.{u}} (hVM : V ∈ M) :
    ∀ n : ℕ, ModelDef M n fun xs ↦ ∀ i : Fin n, (xs i).val ∈ V := by
  intro n
  induction n with
  | zero => exact ModelDef.congr (fun _ ↦ ⟨fun _ ↦ trivial, fun _ i ↦ i.elim0⟩) ModelDef.of_true
  | succ r ih =>
    exact ModelDef.congr (fun xs ↦
      ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hs⟩ i ↦ Fin.cases h0 hs i⟩)
      ((ModelDef.of_mem_const 0 ⟨V, hVM⟩).and (ih.relabel Fin.succ))

/-- Satisfaction of any `Language.set.BoundedFormula` inside a set `V ∈ M` (evaluated on
`Fin k` free and `Fin m` bound parameters inside `V`) is `ModelDef M (k + m)`. -/
theorem mDef_realize_setClass {M : ZFClass.{u}} (hM : M.IsZFModel) {V : ZFSet.{u}} (hVM : V ∈ M) :
    ∀ {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m),
      ModelDef M (k + m) fun xs ↦
        (∀ i : Fin (k + m), (xs i).val ∈ V) ∧
        ∃ h : ∀ i : Fin (k + m), (xs i).val ∈ V,
          φ.Realize (M := setClass V)
            (fun i ↦ ⟨(xs (Fin.castAdd m i)).val, h (Fin.castAdd m i)⟩)
            (fun j ↦ ⟨(xs (Fin.natAdd k j)).val, h (Fin.natAdd k j)⟩) := by
  intro k m φ
  induction φ with
  | falsum =>
    exact ModelDef.congr (fun _ ↦ ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ h.elim⟩) ModelDef.of_false
  | equal t₁ t₂ =>
    rename_i n
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var v₁ =>
    cases t₂ with
    | func f _ => exact Empty.elim f
    | var v₂ =>
    let idx : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
    refine ModelDef.congr (fun xs ↦ ?_)
      ((mDef_all_mem_const hVM (k + n)).and (ModelDef.of_eq (idx v₁) (idx v₂)))
    constructor
    · rintro ⟨hall, _, hreal⟩
      refine ⟨hall, Subtype.ext ?_⟩
      change Term.realize (M := setClass V) _ (Term.var v₁) =
        Term.realize (M := setClass V) _ (Term.var v₂) at hreal
      simp only [Term.realize_var] at hreal
      cases v₁ <;> cases v₂ <;> simpa [idx] using congrArg Subtype.val hreal
    · rintro ⟨hall, hEq⟩
      refine ⟨hall, hall, ?_⟩
      change Term.realize (M := setClass V) _ (Term.var v₁) =
        Term.realize (M := setClass V) _ (Term.var v₂)
      simp only [Term.realize_var]
      cases v₁ <;> cases v₂ <;> exact Subtype.ext (by simpa [idx] using congrArg Subtype.val hEq)
  | rel R ts =>
    rename_i n l
    cases R
    cases h0 : ts 0 with
    | func f _ => exact Empty.elim f
    | var v₁ =>
    cases h1 : ts 1 with
    | func f _ => exact Empty.elim f
    | var v₂ =>
    let idx : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
    refine ModelDef.congr (fun xs ↦ ?_)
      ((mDef_all_mem_const hVM (k + n)).and (ModelDef.of_mem (idx v₁) (idx v₂)))
    constructor
    · rintro ⟨hall, _, hreal⟩
      refine ⟨hall, ?_⟩
      change (Term.realize (M := setClass V) _ (ts 0)).val ∈
        (Term.realize (M := setClass V) _ (ts 1)).val at hreal
      rw [h0, h1] at hreal
      cases v₁ <;> cases v₂ <;> simpa [idx] using hreal
    · rintro ⟨hall, hrel⟩
      refine ⟨hall, hall, ?_⟩
      change (Term.realize (M := setClass V) _ (ts 0)).val ∈
        (Term.realize (M := setClass V) _ (ts 1)).val
      rw [h0, h1]
      cases v₁ <;> cases v₂ <;> simpa [idx] using hrel
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rename_i n
    refine ModelDef.congr (fun xs ↦ ?_) ((mDef_all_mem_const hVM (k + n)).and (ih₁.imp ih₂))
    simp only [BoundedFormula.realize_imp]
    constructor
    · rintro ⟨hall, _, hreal⟩
      exact ⟨hall, fun ⟨_, _, h1⟩ ↦ ⟨hall, hall, hreal h1⟩⟩
    · rintro ⟨hall, himp⟩
      exact ⟨hall, hall, fun h1 ↦ (himp ⟨hall, hall, h1⟩).2.choose_spec⟩
  | all ψ ih =>
    rename_i n
    let f : Fin (k + (n + 1)) → Fin ((k + n) + 1) := fun i ↦
      if h : i.val < k + n then (⟨i.val, h⟩ : Fin (k + n)).succ else 0
    have hf_cast : ∀ i : Fin k, f (Fin.castAdd (n + 1) i) = (Fin.castAdd n i).succ := fun i ↦ by
      have hi : i.val < k + n := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k n)
      exact Fin.ext (by simp [f, hi])
    have hf_nat_cast : ∀ j : Fin n,
        f (Fin.natAdd k j.castSucc) = (Fin.natAdd k j).succ := fun j ↦ by
      have hj : k + j.val < k + n := Nat.add_lt_add_left j.isLt k
      exact Fin.ext (by simp [f, hj])
    have hf_last : f (Fin.last (k + n)) = 0 := by
      exact Fin.ext (by simp [f])
    refine ModelDef.congr (fun xs ↦ ?_)
      ((mDef_all_mem_const hVM (k + n)).and
        (ModelDef.all ((ModelDef.of_mem_const 0 ⟨V, hVM⟩).imp (ih.relabel f))))
    simp only [BoundedFormula.realize_all, Function.comp_apply]
    constructor
    · rintro ⟨hall, _, hreal⟩
      refine ⟨hall, fun a haV ↦ ?_⟩
      have haV' : a.val ∈ V := by simpa using haV
      have hall' : ∀ i : Fin (k + (n + 1)), (Matrix.vecCons a xs (f i)).val ∈ V := fun i ↦ by
        by_cases hi : i.val < k + n
        · simpa [f, hi] using hall ⟨i.val, hi⟩
        · simpa [f, hi] using haV'
      refine ⟨hall', hall', ?_⟩
      have hr := hreal ⟨a.val, haV'⟩
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (funext fun i ↦ ?_)
        (funext fun j ↦ ?_)) |>.mp hr
      · exact Subtype.ext (by simp [hf_cast i])
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · exact Subtype.ext (by simp [hf_last])
        · exact Subtype.ext (by simp [hf_nat_cast j'])
    · rintro ⟨hall, hallA⟩
      refine ⟨hall, hall, fun y ↦ ?_⟩
      have hyM : y.val ∈ M := hM.isTransitiveClass.mem_of_mem hVM y.property
      obtain ⟨_, _, hr⟩ := hallA ⟨y.val, hyM⟩ y.property
      refine iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) (funext fun i ↦ ?_)
        (funext fun j ↦ ?_)) |>.mp hr
      · exact Subtype.ext (by simp [hf_cast i])
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · exact Subtype.ext (by simp [hf_last])
        · exact Subtype.ext (by simp [hf_nat_cast j'])

/-- Substituting `r` functions `fns : Fin r → funcSpaceM M Psub V` evaluated at `xs 0 ∈ Psub` into
a `ModelDef M (r + t)` predicate yields a `ModelDef M (1 + t)` predicate. -/
private theorem mDef_subst_eval {M : ZFClass.{u}} (hM : M.IsZFModel) {Psub V : ZFSet.{u}}
    (hPsub : Psub ∈ M) :
    ∀ {r t : ℕ} (fns : Fin r → ZFSet.{u}) (hfns : ∀ i, fns i ∈ funcSpaceM M Psub V)
      {R : (Fin (r + t) → M) → Prop}, ModelDef M (r + t) R →
      ModelDef M (1 + t) fun xs ↦
        (xs 0).val ∈ Psub ∧
        R (fun idx ↦ if h : idx.val < r then
            ⟨ZFSet.zfApp (fns ⟨idx.val, h⟩) (xs 0).val,
              hM.zfApp_mem (mem_funcSpaceM_iff.mp (hfns ⟨idx.val, h⟩)).2⟩
          else xs ⟨1 + (idx.val - r), by omega⟩) := by
  intro r
  induction r with
  | zero =>
    intro t fns _ R hR
    refine ModelDef.congr (fun xs ↦ ?_)
      ((ModelDef.of_mem_const 0 ⟨Psub, hPsub⟩).and (hR.relabel (fun i : Fin (0 + t) ↦
        ⟨1 + i.val, by omega⟩)))
    refine and_congr_right fun _ ↦ iff_of_eq (congrArg R (funext fun idx ↦ ?_))
    simp only [Function.comp_apply, not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  | succ r ih =>
    intro t fns hfns R hR
    let htr := hM.isTransitiveClass
    have hfn0F : ZFSet.IsFunc Psub V (fns 0) := (mem_funcSpaceM_iff.mp (hfns 0)).1
    have hfn0M : fns 0 ∈ M := (mem_funcSpaceM_iff.mp (hfns 0)).2
    let fidx : Fin (r + 1 + t) → Fin (r + (1 + t)) := fun idx ↦
      if idx.val = 0 then ⟨r, by omega⟩
      else if idx.val < r + 1 then ⟨idx.val - 1, by omega⟩
      else ⟨idx.val, by omega⟩
    let R' : (Fin (r + (1 + t)) → M) → Prop := fun ys ↦ R (ys ∘ fidx)
    have hR' : ModelDef M (r + (1 + t)) R' := hR.relabel fidx
    have hstep := ih (t := 1 + t) (fun i ↦ fns i.succ) (fun i ↦ hfns i.succ) hR'
    let perm : Fin (1 + (1 + t)) → Fin (1 + t + 1) := fun j ↦
      if j.val = 0 then ⟨1, by omega⟩
      else if j.val = 1 then ⟨0, by omega⟩
      else ⟨j.val, by omega⟩
    have hstep' := hstep.relabel perm
    refine ModelDef.congr (fun xs ↦ ?_)
      (ModelDef.ex <| (mDef_pairMem_const htr ⟨fns 0, hfn0M⟩ 1 0).and hstep')
    simp only [Function.comp_apply, R']
    have hvecEq : ∀ (y : M), y.val = ZFSet.zfApp (fns 0) (xs 0).val →
        (fun idx : Fin (r + 1 + t) ↦
          if h : idx.val < r + 1 then
            ⟨ZFSet.zfApp (fns ⟨idx.val, h⟩) (xs 0).val,
              hM.zfApp_mem (mem_funcSpaceM_iff.mp (hfns ⟨idx.val, h⟩)).2⟩
          else xs ⟨1 + (idx.val - (r + 1)), by omega⟩) =
        ((fun j : Fin (r + (1 + t)) ↦
            if hj : j.val < r then
              ⟨ZFSet.zfApp (fns (⟨j.val, hj⟩ : Fin r).succ) (Matrix.vecCons y xs (perm 0)).val,
                hM.zfApp_mem (mem_funcSpaceM_iff.mp (hfns (⟨j.val, hj⟩ : Fin r).succ)).2⟩
            else
              Matrix.vecCons y xs (perm ⟨1 + (j.val - r), by omega⟩)) ∘ fidx) := fun y hyEq ↦
      funext fun idx ↦ by
      have hp0 : Matrix.vecCons y xs (perm 0) = xs 0 := by
        have h1 : perm 0 = (0 : Fin (1 + t)).succ := Fin.ext rfl
        rw [h1, Matrix.cons_val_succ]
      have hp1 : Matrix.vecCons y xs (perm ⟨1, by omega⟩) = y := by
        have h0 : perm ⟨1, by omega⟩ = 0 := Fin.ext rfl
        rw [h0, Matrix.cons_val_zero]
      simp only [Function.comp_apply]
      by_cases h0 : idx.val = 0
      · have h0' : idx.val < r + 1 := by omega
        have hf : fidx idx = ⟨r, by omega⟩ := by simp only [fidx, h0, ↓reduceIte]
        have hnr : ¬ r < r := lt_irrefl r
        have h1r : (⟨1 + (r - r), by omega⟩ : Fin (1 + (1 + t))) = ⟨1, by omega⟩ :=
          Fin.ext (by simp)
        simp only [h0', ↓reduceDIte, hf, hnr, h1r, hp1]
        exact Subtype.ext (by
          have : (⟨idx.val, h0'⟩ : Fin (r + 1)) = 0 := Fin.ext h0
          simp [this, hyEq])
      · by_cases hlt : idx.val < r + 1
        · have hsub : idx.val - 1 < r := by omega
          have hf : fidx idx = ⟨idx.val - 1, by omega⟩ := by simp only [fidx, h0, hlt, ↓reduceIte]
          simp only [hlt, ↓reduceDIte, hf, hsub, hp0]
          exact Subtype.ext (by
            have : (⟨idx.val - 1, hsub⟩ : Fin r).succ = ⟨idx.val, hlt⟩ := Fin.ext (by simp; omega)
            simp [this])
        · have hnlt : ¬ idx.val < r := by omega
          have hf : fidx idx = ⟨idx.val, by omega⟩ := by simp only [fidx, h0, hlt, ↓reduceIte]
          have hge2 : perm ⟨1 + (idx.val - r), by omega⟩ =
              (⟨1 + (idx.val - (r + 1)), by omega⟩ : Fin (1 + t)).succ := by
            have hne0 : 1 + (idx.val - r) ≠ 0 := by omega
            have hne1 : 1 + (idx.val - r) ≠ 1 := by omega
            apply Fin.ext
            simp only [perm, hne0, hne1, ↓reduceIte, Fin.val_succ]
            omega
          simp only [hlt, ↓reduceDIte, hf, hnlt, hge2, Matrix.cons_val_succ]
    have hcons1 : ∀ y : M, Matrix.vecCons y xs 1 = xs 0 := fun y ↦ by
      have h1 : (1 : Fin (1 + t + 1)) = (0 : Fin (1 + t)).succ :=
        Fin.ext (by
          simp only [Fin.val_one', Fin.val_succ, Fin.val_zero]
          exact Nat.mod_eq_of_lt (by omega))
      rw [h1, Matrix.cons_val_succ]
    have hcons0 : ∀ y : M, Matrix.vecCons y xs 0 = y := fun _ ↦ rfl
    have hp0' : ∀ y : M, Matrix.vecCons y xs (perm 0) = xs 0 := fun y ↦ by
      have h1 : perm 0 = (0 : Fin (1 + t)).succ := Fin.ext rfl
      rw [h1, Matrix.cons_val_succ]
    simp only [hcons1, hcons0]
    constructor
    · rintro ⟨hsP, hRval⟩
      refine ⟨⟨ZFSet.zfApp (fns 0) (xs 0).val, hM.zfApp_mem hfn0M⟩,
        pair_zfApp_mem_of_isFunc hfn0F hsP, ?_, ?_⟩
      · rw [hp0']; exact hsP
      · exact (iff_of_eq (congrArg R (hvecEq _ rfl))).mp hRval
    · rintro ⟨y, hyPair, hsP, hR'val⟩
      rw [hp0'] at hsP
      have hyEq : y.val = ZFSet.zfApp (fns 0) (xs 0).val :=
        (ZFSet.zfApp_eq_of_pair_mem hfn0F.isZFPartialFunc hyPair).symm
      exact ⟨hsP, (iff_of_eq (congrArg R (hvecEq y hyEq))).mpr hR'val⟩

end LosTheorem

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section UltCollapseLos

/-- **Łoś's Theorem** for the internal set-sized ultrapower `UltCollapse M Psub U V`. -/
theorem UltCollapse.los {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V) (uc : UltCollapse M Psub U V) :
    ∀ {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m)
      (fs : Fin k → ZFSet.{u}) (gs : Fin m → ZFSet.{u})
      (hfs : ∀ i, fs i ∈ funcSpaceM M Psub V) (hgs : ∀ j, gs j ∈ funcSpaceM M Psub V),
      φ.Realize (M := setClass uc.N)
        (fun i ↦ ⟨uc.val (fs i), uc.val_mem_N hM.isZFModel hU.Psub_mem hU.U_mem hVM (hfs i)⟩)
        (fun j ↦
          ⟨uc.val (gs j), uc.val_mem_N hM.isZFModel hU.Psub_mem hU.U_mem hVM (hgs j)⟩) ↔
      Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        φ.Realize (M := setClass V)
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
        ∈ U := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hUfilt : M.IsModelFilterOn U Psub := isModelFilterOn_of_isSupercompactMeasure hzf hU
  have hsep_mem : ∀ {k m : ℕ} (φ : Language.set.BoundedFormula (Fin k) m)
      (fs : Fin k → ZFSet.{u}) (gs : Fin m → ZFSet.{u})
      (hfs : ∀ i, fs i ∈ funcSpaceM M Psub V) (hgs : ∀ j, gs j ∈ funcSpaceM M Psub V),
      Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        φ.Realize (M := setClass V)
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
        ∈ M := by
    intro k m φ fs gs hfs hgs
    let fn : Fin (k + m) → ZFSet.{u} := fun idx ↦
      if h : idx.val < k then fs ⟨idx.val, h⟩ else gs ⟨idx.val - k, by omega⟩
    have hfnF : ∀ idx, fn idx ∈ funcSpaceM M Psub V := fun idx ↦ by
      by_cases h : idx.val < k <;> simp [fn, h, hfs, hgs]
    have hsub := mDef_subst_eval hzf hU.Psub_mem (t := 0) fn hfnF (mDef_realize_setClass hzf hVM φ)
    refine (ModelDef.congr (fun xs ↦ ?_) hsub).sep_mem htr hzf.satisfiesComprehension hU.Psub_mem
    constructor
    · rintro ⟨hsP, hreal⟩
      have hall : ∀ idx : Fin (k + m), ZFSet.zfApp (fn idx) (xs 0).val ∈ V := fun idx ↦
        zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfnF idx)).1 hsP
      refine ⟨hsP, fun idx ↦ by simp [idx.isLt, hall idx], fun idx ↦ by simp [idx.isLt, hall idx],
          ?_⟩
      refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i ↦ ?_)
        (funext fun j ↦ ?_))).mp hreal
      · have hi : i.val < k + m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)
        exact Subtype.ext (by simp [fn, hi, i.isLt])
      · have hj : k + j.val < k + m := Nat.add_lt_add_left j.isLt k
        exact Subtype.ext (by simp [fn, hj])
    · rintro ⟨hsP, _, _, hreal⟩
      refine ⟨hsP, ?_⟩
      refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ) (funext fun i ↦ ?_)
        (funext fun j ↦ ?_))).mp hreal
      · have hi : i.val < k + m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k m)
        exact Subtype.ext (by simp [fn, hi, i.isLt])
      · have hj : k + j.val < k + m := Nat.add_lt_add_left j.isLt k
        exact Subtype.ext (by simp [fn, hj])
  intro k m φ
  induction φ with
  | falsum =>
    intro fs gs hfs hgs
    have hEq : Psub.sep (fun s ↦ ∃ _ : s ∈ Psub, False) = ∅ :=
      ZFSet.ext fun s ↦
        ⟨fun h ↦ (ZFSet.mem_sep.mp h).2.2.elim, fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
    change False ↔ Psub.sep (fun s ↦ ∃ _ : s ∈ Psub, False) ∈ U
    rw [hEq, false_iff]
    exact hU.empty_notMem
  | equal t₁ t₂ =>
    rename_i n
    intro fs gs hfs hgs
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var v₁ =>
    cases t₂ with
    | func f _ => exact Empty.elim f
    | var v₂ =>
    let sel : Fin k ⊕ Fin n → ZFSet.{u} := Sum.elim fs gs
    have hsel : ∀ v, sel v ∈ funcSpaceM M Psub V := fun v ↦ by cases v <;> simp [sel, hfs, hgs]
    have hLHS : (BoundedFormula.equal (L := Language.set) (Term.var v₁) (Term.var v₂)).Realize
        (M := setClass uc.N)
        (fun i ↦ ⟨uc.val (fs i), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hfs i)⟩)
        (fun j ↦ ⟨uc.val (gs j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs j)⟩) ↔
        uc.val (sel v₁) = uc.val (sel v₂) := by
      change Term.realize (L := Language.set) (M := setClass uc.N) _ (Term.var v₁) =
        Term.realize (L := Language.set) (M := setClass uc.N) _ (Term.var v₂) ↔ _
      simp only [Term.realize_var]
      cases v₁ <;> cases v₂ <;> simp [sel, Subtype.ext_iff]
    rw [hLHS, uc.val_eq_iff hzf hUfilt hVM (hsel v₁) (hsel v₂)]
    have hEq : ultEqSet Psub (sel v₁) (sel v₂) = Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        (BoundedFormula.equal (L := Language.set) (Term.var v₁) (Term.var v₂)).Realize
          (M := setClass V)
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩)) := by
      refine ZFSet.ext fun s ↦ ?_
      rw [mem_ultEqSet_iff, ZFSet.mem_sep]
      refine and_congr_right fun hsP ↦ ?_
      have hv1 : ZFSet.pair s (ZFSet.zfApp (sel v₁) s) ∈ sel v₁ :=
        pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hsel v₁)).1 hsP
      have hv2 : ZFSet.pair s (ZFSet.zfApp (sel v₂) s) ∈ sel v₂ :=
        pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hsel v₂)).1 hsP
      have hpf1 := (mem_funcSpaceM_iff.mp (hsel v₁)).1.isZFPartialFunc
      have hpf2 := (mem_funcSpaceM_iff.mp (hsel v₂)).1.isZFPartialFunc
      constructor
      · rintro ⟨y, h1, h2⟩
        refine ⟨hsP, ?_⟩
        change Term.realize (L := Language.set) (M := setClass V) _ (Term.var v₁) =
          Term.realize (L := Language.set) (M := setClass V) _ (Term.var v₂)
        simp only [Term.realize_var]
        have e1 := ZFSet.zfApp_eq_of_pair_mem hpf1 h1
        have e2 := ZFSet.zfApp_eq_of_pair_mem hpf2 h2
        cases v₁ <;> cases v₂ <;> exact Subtype.ext (by simpa [sel] using e1.trans e2.symm)
      · rintro ⟨_, hEq'⟩
        change Term.realize (L := Language.set) (M := setClass V) _ (Term.var v₁) =
          Term.realize (L := Language.set) (M := setClass V) _ (Term.var v₂) at hEq'
        simp only [Term.realize_var] at hEq'
        have e : ZFSet.zfApp (sel v₁) s = ZFSet.zfApp (sel v₂) s := by
          cases v₁ <;> cases v₂ <;> simpa [sel] using congrArg Subtype.val hEq'
        exact ⟨ZFSet.zfApp (sel v₁) s, hv1, e ▸ hv2⟩
    rw [hEq]
  | rel R ts =>
    rename_i n l
    cases R
    intro fs gs hfs hgs
    cases h0 : ts 0 with
    | func f _ => exact Empty.elim f
    | var v₁ =>
    cases h1 : ts 1 with
    | func f _ => exact Empty.elim f
    | var v₂ =>
    let sel : Fin k ⊕ Fin n → ZFSet.{u} := Sum.elim fs gs
    have hsel : ∀ v, sel v ∈ funcSpaceM M Psub V := fun v ↦ by cases v <;> simp [sel, hfs, hgs]
    have hLHS : (BoundedFormula.rel memSymb ts).Realize (M := setClass uc.N)
        (fun i ↦ ⟨uc.val (fs i), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hfs i)⟩)
        (fun j ↦ ⟨uc.val (gs j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs j)⟩) ↔
        uc.val (sel v₁) ∈ uc.val (sel v₂) := by
      change (Term.realize (M := setClass uc.N) _ (ts 0)).val ∈
        (Term.realize (M := setClass uc.N) _ (ts 1)).val ↔ _
      rw [h0, h1]
      cases v₁ <;> cases v₂ <;> simp [sel]
    rw [hLHS, uc.val_mem_iff hzf hUfilt hVM (hsel v₁) (hsel v₂)]
    have hEq : ultMemSet Psub (sel v₁) (sel v₂) = Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        (BoundedFormula.rel memSymb ts).Realize (M := setClass V)
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩)) := by
      refine ZFSet.ext fun s ↦ ?_
      rw [mem_ultMemSet_iff, ZFSet.mem_sep]
      refine and_congr_right fun hsP ↦ ?_
      have hv1 : ZFSet.pair s (ZFSet.zfApp (sel v₁) s) ∈ sel v₁ :=
        pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hsel v₁)).1 hsP
      have hv2 : ZFSet.pair s (ZFSet.zfApp (sel v₂) s) ∈ sel v₂ :=
        pair_zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hsel v₂)).1 hsP
      have hpf1 := (mem_funcSpaceM_iff.mp (hsel v₁)).1.isZFPartialFunc
      have hpf2 := (mem_funcSpaceM_iff.mp (hsel v₂)).1.isZFPartialFunc
      constructor
      · rintro ⟨y, z, h1', h2', hyz⟩
        refine ⟨hsP, ?_⟩
        change (Term.realize (M := setClass V) _ (ts 0)).val ∈
          (Term.realize (M := setClass V) _ (ts 1)).val
        rw [h0, h1]
        have e1 := ZFSet.zfApp_eq_of_pair_mem hpf1 h1'
        have e2 := ZFSet.zfApp_eq_of_pair_mem hpf2 h2'
        cases v₁ <;> cases v₂ <;> simpa [sel] using e1 ▸ e2 ▸ hyz
      · rintro ⟨_, hrel⟩
        change (Term.realize (M := setClass V) _ (ts 0)).val ∈
          (Term.realize (M := setClass V) _ (ts 1)).val at hrel
        rw [h0, h1] at hrel
        have hmem : ZFSet.zfApp (sel v₁) s ∈ ZFSet.zfApp (sel v₂) s := by
          cases v₁ <;> cases v₂ <;> simpa [sel] using hrel
        exact ⟨_, _, hv1, hv2, hmem⟩
    rw [hEq]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rename_i n
    intro fs gs hfs hgs
    rw [BoundedFormula.realize_imp, ih₁ fs gs hfs hgs, ih₂ fs gs hfs hgs]
    set S₁ := Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
      φ₁.Realize (M := setClass V)
        (fun i ↦ ⟨ZFSet.zfApp (fs i) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs j) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
    set S₂ := Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
      φ₂.Realize (M := setClass V)
        (fun i ↦ ⟨ZFSet.zfApp (fs i) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs j) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
    set S₁₂ := Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
      (φ₁.imp φ₂).Realize (M := setClass V)
        (fun i ↦ ⟨ZFSet.zfApp (fs i) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs j) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
    have hS₁M : S₁ ∈ M := hsep_mem φ₁ fs gs hfs hgs
    have hS₂M : S₂ ∈ M := hsep_mem φ₂ fs gs hfs hgs
    have hS₁₂M : S₁₂ ∈ M := hsep_mem (φ₁.imp φ₂) fs gs hfs hgs
    constructor
    · intro himp
      rcases hU.ultra S₁ hS₁M ZFSet.sep_subset with h1 | h1c
      · exact hU.upward S₂ (himp h1) S₁₂ hS₁₂M (fun s hs ↦ by
          obtain ⟨hsP, _, h2⟩ := ZFSet.mem_sep.mp hs
          exact ZFSet.mem_sep.mpr ⟨hsP, hsP, fun _ ↦ h2⟩) ZFSet.sep_subset
      · exact hU.upward (Psub \ S₁) h1c S₁₂ hS₁₂M (fun s hs ↦ by
          obtain ⟨hsP, hn1⟩ := ZFSet.mem_sdiff.mp hs
          exact ZFSet.mem_sep.mpr ⟨hsP, hsP,
            fun h1 ↦ (hn1 (ZFSet.mem_sep.mpr ⟨hsP, hsP, h1⟩)).elim⟩)
          ZFSet.sep_subset
    · intro h12 h1
      exact hU.upward _ (hU.inter_mem hzf h1 h12) S₂ hS₂M (fun s hs ↦ by
        obtain ⟨hs1, hs12⟩ := ZFSet.mem_inter.mp hs
        obtain ⟨hsP, _, h1'⟩ := ZFSet.mem_sep.mp hs1
        obtain ⟨_, _, h12'⟩ := ZFSet.mem_sep.mp hs12
        exact ZFSet.mem_sep.mpr ⟨hsP, hsP, h12' h1'⟩) ZFSet.sep_subset
  | all ψ ih =>
    rename_i n
    intro fs gs hfs hgs
    rw [BoundedFormula.realize_all]
    set S := Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
      ψ.all.Realize (M := setClass V)
        (fun i ↦ ⟨ZFSet.zfApp (fs i) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
        (fun j ↦ ⟨ZFSet.zfApp (gs j) s, zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩))
    have hSM : S ∈ M := hsep_mem ψ.all fs gs hfs hgs
    constructor
    · intro hall
      by_contra hnotS
      have hScU : Psub \ S ∈ U := (hU.ultra S hSM ZFSet.sep_subset).resolve_left hnotS
      let A := Psub \ S
      have hAM : A ∈ M := htr.mem_of_mem hU.U_mem hScU
      let fn : Fin (k + n) → ZFSet.{u} := fun idx ↦
        if h : idx.val < k then fs ⟨idx.val, h⟩ else gs ⟨idx.val - k, by omega⟩
      have hfnF : ∀ idx, fn idx ∈ funcSpaceM M Psub V := fun idx ↦ by
        by_cases h : idx.val < k <;> simp [fn, h, hfs, hgs]
      have hψDef := mDef_subst_eval hzf hU.Psub_mem (t := 1) fn hfnF
        (mDef_realize_setClass hzf hVM ψ)
      let R : ZFSet.{u} → ZFSet.{u} → Prop := fun s y ↦
        (s ∈ A → ∃ hs : s ∈ Psub, ∃ hy : y ∈ V,
          ¬ ψ.Realize (M := setClass V)
            (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
              zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
            (Fin.snoc (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
              zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hs⟩) ⟨y, hy⟩)) ∧
        (s ∉ A → y = ∅)
      have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
        ModelDef.congr (fun xs ↦ by
          simp only [R, Subtype.ext_iff]
          refine and_congr_left fun _ ↦ imp_congr_right fun hsA ↦ ?_
          have hsP : (xs 0).val ∈ Psub := (ZFSet.mem_sdiff.mp hsA).1
          have hfnV : ∀ idx : Fin (k + n), ZFSet.zfApp (fn idx) (xs 0).val ∈ V := fun idx ↦
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfnF idx)).1 hsP
          have hall_mem : ∀ hyV : (xs 1).val ∈ V, ∀ idx : Fin (k + (n + 1)),
              (if h : idx.val < k + n then
                  (⟨ZFSet.zfApp (fn ⟨idx.val, h⟩) (xs 0).val,
                    hzf.zfApp_mem (mem_funcSpaceM_iff.mp (hfnF ⟨idx.val, h⟩)).2⟩ : M)
                else xs ⟨1 + (idx.val - (k + n)), by omega⟩).val ∈ V := fun hyV idx ↦ by
            by_cases hlt : idx.val < k + n
            · simp [hlt, hfnV ⟨idx.val, hlt⟩]
            · have h1 : (⟨1 + (idx.val - (k + n)), by omega⟩ : Fin (1 + 1)) = 1 :=
                Fin.ext (by simp; omega)
              simp [hlt, h1, hyV]
          have harg_iff : ∀ hyV : (xs 1).val ∈ V,
              ∀ h : ∀ idx : Fin (k + (n + 1)),
                (if h : idx.val < k + n then
                    (⟨ZFSet.zfApp (fn ⟨idx.val, h⟩) (xs 0).val,
                      hzf.zfApp_mem (mem_funcSpaceM_iff.mp (hfnF ⟨idx.val, h⟩)).2⟩ : M)
                  else xs ⟨1 + (idx.val - (k + n)), by omega⟩).val ∈ V,
              ψ.Realize (M := setClass V)
                (fun i ↦ ⟨_, h (Fin.castAdd (n + 1) i)⟩)
                (fun j ↦ ⟨_, h (Fin.natAdd k j)⟩) ↔
              ψ.Realize (M := setClass V)
                (fun i ↦ ⟨ZFSet.zfApp (fs i) (xs 0).val,
                  zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hsP⟩)
                (Fin.snoc (fun j ↦ ⟨ZFSet.zfApp (gs j) (xs 0).val,
                  zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hsP⟩)
                  ⟨(xs 1).val, hyV⟩) := fun hyV h ↦
            iff_of_eq <| congrArg₂ (BoundedFormula.Realize ψ)
              (funext fun i ↦ Subtype.ext (by
                have hi : i.val < k + n := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k n)
                simp [fn, hi, i.isLt]))
              (funext <| Fin.lastCases
                (Subtype.ext (by simp))
                (fun j ↦ Subtype.ext (by
                  have hj : k + j.val < k + n := Nat.add_lt_add_left j.isLt k
                  simp [fn, hj])))
          constructor
          · rintro ⟨_, hyV, hnot⟩
            exact ⟨hyV, fun ⟨_, _, h, hreal⟩ ↦ hnot ((harg_iff hyV h).mp hreal)⟩
          · rintro ⟨hyV, hnot⟩
            exact ⟨hsP, hyV, fun hreal ↦ hnot ⟨hsP, hall_mem hyV, hall_mem hyV,
              (harg_iff hyV (hall_mem hyV)).mpr hreal⟩⟩) <|
          ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).imp <|
            (ModelDef.of_mem_const 1 ⟨V, hVM⟩).and hψDef.not).and
          ((ModelDef.of_mem_const 0 ⟨A, hAM⟩).not.imp
            (ModelDef.of_const_eq 1 ⟨∅, hzf.isRudimentaryClosed.1⟩))
      have hRtot : ∀ s ∈ Psub, ∃ y ∈ V, R s y := fun s hsP ↦ by
        by_cases hsA : s ∈ A
        · have hnS : s ∉ S := (ZFSet.mem_sdiff.mp hsA).2
          have hnot : ¬ ∀ y : setClass V, ψ.Realize (M := setClass V)
              (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
                zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hsP⟩)
              (Fin.snoc (fun j ↦ ⟨ZFSet.zfApp (gs j) s,
                zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs j)).1 hsP⟩) y) :=
            fun h ↦ hnS (ZFSet.mem_sep.mpr ⟨hsP, hsP, BoundedFormula.realize_all.mpr h⟩)
          push Not at hnot
          obtain ⟨y, hyNot⟩ := hnot
          exact ⟨y.val, y.property, fun _ ↦ ⟨hsP, y.property, hyNot⟩, fun hn ↦ (hn hsA).elim⟩
        · exact ⟨∅, hempV, fun h ↦ (hsA h).elim, fun _ ↦ rfl⟩
      obtain ⟨h, hhM, hhFunc, hhSpec⟩ := hM.pfa_exists_choice hU.Psub_mem hVM hRdef hRtot
      have hhF : h ∈ funcSpaceM M Psub V := mem_funcSpaceM_iff.mpr ⟨hhFunc, hhM⟩
      let gs' : Fin (n + 1) → ZFSet.{u} := Fin.snoc (α := fun _ ↦ ZFSet.{u}) gs h
      have hgs' : ∀ j : Fin (n + 1), gs' j ∈ funcSpaceM M Psub V :=
        Fin.lastCases (by simpa [gs'] using hhF) (fun j ↦ by simpa [gs'] using hgs j)
      have hEq1 : (fun j : Fin (n + 1) ↦
            ⟨uc.val (gs' j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs' j)⟩ :
            Fin (n + 1) → setClass uc.N) =
          Fin.snoc
            (fun j ↦ ⟨uc.val (gs j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs j)⟩)
            ⟨uc.val h, uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM hhF⟩ := funext <|
        Fin.lastCases (Subtype.ext (by simp [gs'])) (fun j ↦ Subtype.ext (by simp [gs']))
      have hT := (ih fs gs' hfs hgs').mp
        (hEq1.symm ▸ hall ⟨uc.val h, uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM hhF⟩)
      obtain ⟨s, hs⟩ := hU.nonempty_of_mem (hU.inter_mem hzf hScU hT)
      obtain ⟨hsA, hsT⟩ := ZFSet.mem_inter.mp hs
      obtain ⟨hsP, _, hreal_s⟩ := ZFSet.mem_sep.mp hsT
      have hsh : ZFSet.pair s (ZFSet.zfApp h s) ∈ h := pair_zfApp_mem_of_isFunc hhFunc hsP
      obtain ⟨_, _, hnot_s⟩ := (hhSpec s hsP _ hsh).1 hsA
      exact hnot_s ((iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) rfl (funext <|
        Fin.lastCases (Subtype.ext (by simp [gs'])) (fun j ↦ Subtype.ext (by simp [gs']))))).mp
        hreal_s)
    · intro hSU y
      obtain ⟨h, hhF, hyEq⟩ := uc.exists_rep y.property
      have hySub : y = ⟨uc.val h, uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM hhF⟩ :=
        Subtype.ext hyEq.symm
      rw [hySub]
      let gs' : Fin (n + 1) → ZFSet.{u} := Fin.snoc (α := fun _ ↦ ZFSet.{u}) gs h
      have hgs' : ∀ j : Fin (n + 1), gs' j ∈ funcSpaceM M Psub V :=
        Fin.lastCases (by simpa [gs'] using hhF) (fun j ↦ by simpa [gs'] using hgs j)
      have hEq1 : (fun j : Fin (n + 1) ↦
            ⟨uc.val (gs' j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs' j)⟩ :
            Fin (n + 1) → setClass uc.N) =
          Fin.snoc
            (fun j ↦ ⟨uc.val (gs j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs j)⟩)
            ⟨uc.val h, uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM hhF⟩ := funext <|
        Fin.lastCases (Subtype.ext (by simp [gs'])) (fun j ↦ Subtype.ext (by simp [gs']))
      rw [← hEq1, ih fs gs' hfs hgs']
      refine hU.upward S hSU _ (hsep_mem ψ fs gs' hfs hgs') (fun s hsS ↦ ?_) ZFSet.sep_subset
      obtain ⟨hsP, _, hall_s⟩ := ZFSet.mem_sep.mp hsS
      have hval_h : ZFSet.zfApp h s ∈ V := zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp hhF).1 hsP
      refine ZFSet.mem_sep.mpr ⟨hsP, hsP, ?_⟩
      have hr := (BoundedFormula.realize_all.mp hall_s) ⟨ZFSet.zfApp h s, hval_h⟩
      refine (iff_of_eq (congrArg₂ (BoundedFormula.Realize ψ) rfl (funext <|
        Fin.lastCases (Subtype.ext (by simp [gs'])) (fun j ↦ Subtype.ext (by simp [gs']))))).mp hr

/-- **Elementarity of `j : V → N`** for every `Language.set.Formula (Fin k)`. -/
theorem UltCollapse.elementary {M : ZFClass.{u}} (hM : M.IsZFCModel) {κ lam : Ordinal.{u}}
    {Psub U V : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hVM : V ∈ M) (hempV : (∅ : ZFSet.{u}) ∈ V) (uc : UltCollapse M Psub U V)
    {k : ℕ} (φ : Language.set.Formula (Fin k)) (a : Fin k → setClass V) :
    φ.Realize (M := setClass V) a ↔
      φ.Realize (M :=
          setClass uc.N) (fun i ↦ ⟨uc.jApp (a i).val, uc.jApp_mem_N (a i).property⟩) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let fs : Fin k → ZFSet.{u} := fun i ↦ Psub.prod {(a i).val}
  have hfs : ∀ i, fs i ∈ funcSpaceM M Psub V := fun i ↦
    mem_funcSpaceM_iff.mpr
      ⟨⟨fun w hw ↦ by
          obtain ⟨s, hs, t, ht, rfl⟩ := ZFSet.mem_prod.mp hw
          exact ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mp ht ▸ (a i).property⟩,
        fun s hs ↦ ⟨(a i).val, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
          fun y hy ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2⟩⟩,
       hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hVM (a i).property))⟩
  have hfs_app : ∀ i, ∀ s ∈ Psub, ZFSet.zfApp (fs i) s = (a i).val := fun i s hs ↦
    ZFSet.zfApp_eq_of_pair_mem (mem_funcSpaceM_iff.mp (hfs i)).1.isZFPartialFunc
      (ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩)
  let gs0 : Fin 0 → ZFSet.{u} := fun j ↦ j.elim0
  have hgs0 : ∀ j : Fin 0, gs0 j ∈ funcSpaceM M Psub V := fun j ↦ j.elim0
  have hLos := uc.los hM hU hVM hempV φ fs gs0 hfs hgs0
  have hN : (fun i ↦ ⟨uc.val (fs i), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hfs i)⟩ :
        Fin k → setClass uc.N) =
      fun i ↦ ⟨uc.jApp (a i).val, uc.jApp_mem_N (a i).property⟩ :=
    funext fun i ↦ Subtype.ext (uc.jApp_eq_val_const (a i).property).symm
  have h0 : (fun j : Fin 0 ↦
        ⟨uc.val (gs0 j), uc.val_mem_N hzf hU.Psub_mem hU.U_mem hVM (hgs0 j)⟩ :
        Fin 0 → setClass uc.N) = default :=
    Subsingleton.elim _ _
  rw [hN, h0] at hLos
  rw [Formula.Realize, Formula.Realize, hLos]
  by_cases hV : BoundedFormula.Realize (M := setClass V) φ a default
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hV⟩
    have hEq : Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        BoundedFormula.Realize (M := setClass V) φ
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs0 j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0 j)).1 hs⟩)) = Psub :=
      ZFSet.ext fun s ↦
        ⟨fun h ↦ ZFSet.sep_subset h, fun hs ↦ ZFSet.mem_sep.mpr ⟨hs, hs,
          (iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
            (funext fun i ↦ Subtype.ext (hfs_app i s hs).symm)
            (Subsingleton.elim _ _))).mp hV⟩⟩
    rw [hEq]; exact hU.Psub_mem_U
  · refine ⟨fun h ↦ (hV h).elim, fun hmem ↦ False.elim ?_⟩
    have hEq : Psub.sep (fun s ↦ ∃ hs : s ∈ Psub,
        BoundedFormula.Realize (M := setClass V) φ
          (fun i ↦ ⟨ZFSet.zfApp (fs i) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hfs i)).1 hs⟩)
          (fun j ↦ ⟨ZFSet.zfApp (gs0 j) s,
            zfApp_mem_of_isFunc (mem_funcSpaceM_iff.mp (hgs0 j)).1 hs⟩)) = ∅ :=
      ZFSet.ext fun s ↦
        ⟨fun h ↦ let ⟨hs, _, hreal⟩ := ZFSet.mem_sep.mp h
          (hV ((iff_of_eq (congrArg₂ (BoundedFormula.Realize φ)
            (funext fun i ↦ Subtype.ext (hfs_app i s hs))
            (Subsingleton.elim _ _))).mp hreal)).elim,
         fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
    exact hU.empty_notMem (hEq ▸ hmem)

/-- **Uniformity & Uniqueness** of the Mostowski collapse across transitive inclusions `V₁ ⊆ V₂`:
the collapsed value of any `f : Psub → V₁` (and hence `j(a)` for `a ∈ V₁`) is independent of the
ambient transitive cutoff `V`. -/
theorem UltCollapse.val_eq_of_subset {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam : Ordinal.{u}}
    {Psub U V₁ V₂ : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hV₁M : V₁ ∈ M) (hV₂M : V₂ ∈ M) (hV₁tr : V₁.IsTransitive) (hsub : V₁ ⊆ V₂)
    (hempV₁ : (∅ : ZFSet.{u}) ∈ V₁)
    (uc₁ : UltCollapse M Psub U V₁) (uc₂ : UltCollapse M Psub U V₂) :
    ∀ f ∈ funcSpaceM M Psub V₁, uc₁.val f = uc₂.val f := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hUfilt : M.IsModelFilterOn U Psub := isModelFilterOn_of_isSupercompactMeasure hM hU
  have hFsub : funcSpaceM M Psub V₁ ⊆ funcSpaceM M Psub V₂ := fun f hf ↦ by
    obtain ⟨hfF, hfM⟩ := mem_funcSpaceM_iff.mp hf
    exact mem_funcSpaceM_iff.mpr ⟨⟨fun w hw ↦ by
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hfF.1 hw)
      exact ZFSet.pair_mem_prod.mpr ⟨hs, hsub hy⟩, hfF.2⟩, hfM⟩
  have hmain : ∀ x : ZFSet.{u}, ∀ f ∈ funcSpaceM M Psub V₁, uc₁.val f = x →
      uc₁.val f = uc₂.val f := by
    intro x
    induction x using wellFounded_mem.induction with
    | h x ih =>
      intro f hfF hxEq
      obtain ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hfF
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hzN₁ : z ∈ uc₁.N := uc₁.hNtr _ (uc₁.val_mem_N hM hU.Psub_mem hU.U_mem hV₁M hfF) hz
        obtain ⟨g, hgF, rfl⟩ := uc₁.exists_rep hzN₁
        have hgEq : uc₁.val g = uc₂.val g := ih (uc₁.val g) (hxEq ▸ hz) g hgF rfl
        have hmem := (uc₁.val_mem_iff hM hUfilt hV₁M hgF hfF).mp hz
        exact hgEq ▸ (uc₂.val_mem_iff hM hUfilt hV₂M (hFsub hgF) (hFsub hfF)).mpr hmem
      · have hzN₂ : z ∈ uc₂.N :=
          uc₂.hNtr _ (uc₂.val_mem_N hM hU.Psub_mem hU.U_mem hV₂M (hFsub hfF)) hz
        obtain ⟨g, hgF, rfl⟩ := uc₂.exists_rep hzN₂
        obtain ⟨hgFunc, hgM⟩ := mem_funcSpaceM_iff.mp hgF
        have hmemU : ultMemSet Psub g f ∈ U :=
          (uc₂.val_mem_iff hM hUfilt hV₂M hgF (hFsub hfF)).mp hz
        let A := ultMemSet Psub g f
        have hAM : A ∈ M := ultMemSet_mem hM hU.Psub_mem hgM hfM
        let g' := (Psub.prod V₁).sep fun w ↦
          ∃ s y, w = ZFSet.pair s y ∧ ((s ∈ A ∧ ZFSet.pair s y ∈ g) ∨ (s ∉ A ∧ y = ∅))
        have hg'M : g' ∈ M :=
          (ModelDef.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val, Subtype.ext_iff]
            constructor
            · rintro ⟨s, y, hw, hdisj⟩
              have hpair := hw ▸ (xs 0).property
              exact ⟨⟨s, pfa_pairL_mem htr hpair⟩, ⟨y, pfa_pairR_mem htr hpair⟩, hw, hdisj⟩
            · rintro ⟨s, y, hw, hdisj⟩
              exact ⟨s.val, y.val, hw, hdisj⟩) <|
            ModelDef.ex <| ModelDef.ex <|
              ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
              ((ModelDef.of_mem_const 1 ⟨A, hAM⟩).and (mDef_pairMem_const htr ⟨g, hgM⟩ 1 0)).or <|
              ((ModelDef.of_mem_const 1 ⟨A, hAM⟩).not.and
                (ModelDef.of_const_eq 0 ⟨∅, hrud.1⟩))).sep_mem
            htr hM.satisfiesComprehension (hrud.prod_mem hU.Psub_mem hV₁M)
        have hg'Func : ZFSet.IsFunc Psub V₁ g' := by
          refine ⟨ZFSet.sep_subset, fun s hsP ↦ ?_⟩
          by_cases hsA : s ∈ A
          · obtain ⟨_, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
            have huV₁ : u ∈ V₁ := (ZFSet.pair_mem_prod.mp (hfFunc.1 hsu)).2
            have hyV₁ : y ∈ V₁ := hV₁tr u huV₁ hyu
            refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV₁⟩, s, y, rfl,
              .inl ⟨hsA, hsy⟩⟩, fun y' hy' ↦ ?_⟩
            obtain ⟨_, _, _, hEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
            rcases hdisj with ⟨_, hsy'⟩ | ⟨hn, _⟩
            · exact (hgFunc.2 s hsP).unique hsy' hsy
            · exact (hn hsA).elim
          · refine ⟨∅, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hempV₁⟩, s, ∅, rfl,
              .inr ⟨hsA, rfl⟩⟩, fun y' hy' ↦ ?_⟩
            obtain ⟨_, _, _, hEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
            obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
            rcases hdisj with ⟨hm, _⟩ | ⟨_, hEq0⟩
            · exact (hsA hm).elim
            · exact hEq0
        have hg'F : g' ∈ funcSpaceM M Psub V₁ := mem_funcSpaceM_iff.mpr ⟨hg'Func, hg'M⟩
        have hgg' : ultEqSet Psub g' g ∈ U :=
          hU.upward A hmemU _ (ultEqSet_mem hM hU.Psub_mem hg'M hgM) (fun s hsA ↦ by
            obtain ⟨hsP, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
            have hyV₁ : y ∈ V₁ := hV₁tr u (ZFSet.pair_mem_prod.mp (hfFunc.1 hsu)).2 hyu
            exact mem_ultEqSet_iff.mpr ⟨hsP, y, ZFSet.mem_sep.mpr
              ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV₁⟩, s, y, rfl, .inl ⟨hsA, hsy⟩⟩, hsy⟩)
            (fun _ hs ↦ (mem_ultEqSet_iff.mp hs).1)
        have hvalEq₂ : uc₂.val g' = uc₂.val g :=
          (uc₂.val_eq_iff hM hUfilt hV₂M (hFsub hg'F) hgF).mpr hgg'
        have hg'mem : uc₁.val g' ∈ uc₁.val f :=
          (uc₁.val_mem_iff hM hUfilt hV₁M hg'F hfF).mpr <|
            hU.upward A hmemU _ (ultMemSet_mem hM hU.Psub_mem hg'M hfM) (fun s hsA ↦ by
              obtain ⟨hsP, y, u, hsy, hsu, hyu⟩ := mem_ultMemSet_iff.mp hsA
              have hyV₁ : y ∈ V₁ := hV₁tr u (ZFSet.pair_mem_prod.mp (hfFunc.1 hsu)).2 hyu
              exact mem_ultMemSet_iff.mpr ⟨hsP, y, u, ZFSet.mem_sep.mpr
                ⟨ZFSet.pair_mem_prod.mpr ⟨hsP, hyV₁⟩, s, y, rfl, .inl ⟨hsA, hsy⟩⟩, hsu, hyu⟩)
              (fun _ hs ↦ (mem_ultMemSet_iff.mp hs).1)
        have hg'Eq : uc₁.val g' = uc₂.val g' := ih (uc₁.val g') (hxEq ▸ hg'mem) g' hg'F rfl
        exact (hg'Eq.trans hvalEq₂) ▸ hg'mem
  exact fun f hfF ↦ hmain (uc₁.val f) f hfF rfl

theorem UltCollapse.jApp_eq_of_subset {M : ZFClass.{u}} (hM : M.IsZFModel) {κ lam : Ordinal.{u}}
    {Psub U V₁ V₂ : ZFSet.{u}} (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hV₁M : V₁ ∈ M) (hV₂M : V₂ ∈ M) (hV₁tr : V₁.IsTransitive) (hsub : V₁ ⊆ V₂)
    (hempV₁ : (∅ : ZFSet.{u}) ∈ V₁)
    (uc₁ : UltCollapse M Psub U V₁) (uc₂ : UltCollapse M Psub U V₂)
    {a : ZFSet.{u}} (ha : a ∈ V₁) : uc₁.jApp a = uc₂.jApp a := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  rw [uc₁.jApp_eq_val_const ha, uc₂.jApp_eq_val_const (hsub ha)]
  refine uc₁.val_eq_of_subset hM hU hV₁M hV₂M hV₁tr hsub hempV₁ uc₂ _ ?_
  exact mem_funcSpaceM_iff.mpr
    ⟨⟨fun w hw ↦ by
        obtain ⟨s, hs, t, ht, rfl⟩ := ZFSet.mem_prod.mp hw
        exact ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mp ht ▸ ha⟩,
      fun s hs ↦ ⟨a, ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
        fun y hy ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hy).2⟩⟩,
     hrud.prod_mem hU.Psub_mem (hrud.singleton_mem (htr.mem_of_mem hV₁M ha))⟩

end UltCollapseLos

end PaperLib.SetTheory
