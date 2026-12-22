module

public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps

/-!
# Chain Condition Covering, Cardinal Preservation, and Nice-Name Counting

Consequences (under standard Lean axioms) of the $\kappa$-chain condition
(`HasModelChainCondition`) in any transitive $\mathrm{ZFC}$-model `M`:

1. **Covering Lemma (`ZFClass.IsZFCModel.cc_exists_covering`)**:
   Every function `f : A → B` in a $\kappa$-cc generic extension `M[G]` is covered by a ground-model
   function `F : A → powersetM M B` in `M` whose fibers all have $M$-cardinality `< κ`.
2. **Cardinal Preservation**:
   - `ZFClass.IsZFCModel.cc_preserves_regular_cardinals`: preserves every $M$-regular cardinal
     $\lambda \ge \kappa$.
   - `ZFClass.IsZFCModel.cc_preserves_cardinals_ge`: preserves every $M$-cardinal
     $\lambda \ge \kappa$ whenever $\kappa$ is $M$-regular.
3. **Antichain and Continuum Bounds below a Supercompact Cardinal**:
   - `ZFClass.IsZFCModel.modelCard_funcSpaceM_le_of_isModelSupercompact`: for supercompact $\kappa$,
     $|A|^M < \kappa$ and $|B|^M \le \kappa$ imply $|B^A|^M \le \kappa$.
   - `ZFClass.IsZFCModel.cc_modelCard_antichainsM_le`: $|\mathrm{Antichains}^M(P)|^M \le \kappa$
     for any $\kappa$-cc poset of size $\le \kappa$.
   - `ZFClass.IsZFCModel.cc_modelCard_powersetM_omega_le`: $|\mathcal{P}(\omega)^{M[G]}|^{M[G]}
     \le \kappa$.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal

namespace ZFClass

/-! ### 1. Covering Lemma for `κ`-cc Forcing -/

section Covering

private def funcUniqForm : Language.set.Formula (Fin 1) :=
  let f : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inl 0)
  let a : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 0)
  let b₁ : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 1)
  let b₂ : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 2)
  let w₁ : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 3)
  let w₂ : Language.set.Term (Fin 1 ⊕ Fin 5) := Term.var (Sum.inr 4)
  ((isPairBForm a b₁ w₁).imp <| (w₁.bdMem f).imp <|
    (isPairBForm a b₂ w₂).imp <| (w₂.bdMem f).imp (b₁.bdEqual b₂)).all.all.all.all.all

private theorem realize_funcUniqForm {M : ZFClass.{u}} (hM : M.IsZFModel) (f : M) :
    funcUniqForm.Realize (fun _ ↦ f) ↔
      ∀ a b₁ b₂ : M, ZFSet.pair a.val b₁.val ∈ f.val → ZFSet.pair a.val b₂.val ∈ f.val →
          b₁ = b₂ := by
  let hrud := hM.isRudimentaryClosed
  rw [Formula.Realize]
  simp only [funcUniqForm, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_isPairBForm hM, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h a b₁ b₂ h1 h2
    have hres := h a b₁ b₂ ⟨ZFSet.pair a.val b₁.val, hrud.pair_mem a.property b₁.property⟩
      ⟨ZFSet.pair a.val b₂.val, hrud.pair_mem a.property b₂.property⟩ (by simp [Fin.snoc])
      (by simpa [Fin.snoc] using h1) (by simp [Fin.snoc]) (by simpa [Fin.snoc] using h2)
    simpa [Fin.snoc] using hres
  · intro h a b₁ b₂ w₁ w₂ hw₁ h1 hw₂ h2
    have hw₁' : w₁.val = ZFSet.pair a.val b₁.val := by simpa [Fin.snoc] using hw₁
    have hw₂' : w₂.val = ZFSet.pair a.val b₂.val := by simpa [Fin.snoc] using hw₂
    have h1' : w₁.val ∈ f.val := by simpa [Fin.snoc] using h1
    have h2' : w₂.val ∈ f.val := by simpa [Fin.snoc] using h2
    simpa [Fin.snoc] using h a b₁ b₂ (hw₁' ▸ h1') (hw₂' ▸ h2')

private theorem forces_funcUniqForm_apply {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one r τ a b₁ b₂ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hb₁M : b₁ ∈ M) (hb₂M : b₂ ∈ M) (hr : r ∈ pSet)
    (hfor : PfaForces M pSet leSet r funcUniqForm (fun _ : Fin 1 ↦ τ) default)
    (h1 : ForcesMem pSet leSet r (ZFSet.checkName one (ZFSet.pair a b₁)) τ)
    (h2 : ForcesMem pSet leSet r (ZFSet.checkName one (ZFSet.pair a b₂)) τ) :
    b₁ = b₂ := by
  let hrud := hM.isRudimentaryClosed
  have hcaM : ZFSet.checkName one a ∈ M := hM.pfa_check_mem hone haM
  have hcb₁M : ZFSet.checkName one b₁ ∈ M := hM.pfa_check_mem hone hb₁M
  have hcb₂M : ZFSet.checkName one b₂ ∈ M := hM.pfa_check_mem hone hb₂M
  have hcw₁M : ZFSet.checkName one (ZFSet.pair a b₁) ∈ M :=
    hM.pfa_check_mem hone (hrud.pair_mem haM hb₁M)
  have hcw₂M : ZFSet.checkName one (ZFSet.pair a b₂) ∈ M :=
    hM.pfa_check_mem hone (hrud.pair_mem haM hb₂M)
  have h5 := (((((pfa_all _ _ _).mp hfor).2 _ hcaM |> (pfa_all _ _ _).mp).2 _ hcb₁M |>
    (pfa_all _ _ _).mp).2 _ hcb₂M |> (pfa_all _ _ _).mp).2 _ hcw₁M |> (pfa_all _ _ _).mp
  have hbody := h5.2 _ hcw₂M
  set xs : Fin 5 → ZFSet.{u} :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc default (ZFSet.checkName one a))
      (ZFSet.checkName one b₁)) (ZFSet.checkName one b₂))
      (ZFSet.checkName one (ZFSet.pair a b₁))) (ZFSet.checkName one (ZFSet.pair a b₂))
  have hxs0 : xs 0 = ZFSet.checkName one a := by simp [xs, Fin.snoc]
  have hxs1 : xs 1 = ZFSet.checkName one b₁ := by simp [xs, Fin.snoc]
  have hxs2 : xs 2 = ZFSet.checkName one b₂ := by simp [xs, Fin.snoc]
  have hxs3 : xs 3 = ZFSet.checkName one (ZFSet.pair a b₁) := by simp [xs, Fin.snoc]
  have hxs4 : xs 4 = ZFSet.checkName one (ZFSet.pair a b₂) := by simp [xs, Fin.snoc]
  have hp1 : PfaForces M pSet leSet r
      (isPairBForm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)) (Term.var (Sum.inr 3)))
      (fun _ : Fin 1 ↦ τ) xs :=
    forces_isPairBForm_checkName hM hP hone haM hb₁M hr _ _ _ _ _
      (by simp [evalSetTerm_var_inr, hxs0]) (by simp [evalSetTerm_var_inr, hxs1])
      (by simp [evalSetTerm_var_inr, hxs3])
  have hp2 : PfaForces M pSet leSet r
      (isPairBForm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2)) (Term.var (Sum.inr 4)))
      (fun _ : Fin 1 ↦ τ) xs :=
    forces_isPairBForm_checkName hM hP hone haM hb₂M hr _ _ _ _ _
      (by simp [evalSetTerm_var_inr, hxs0]) (by simp [evalSetTerm_var_inr, hxs2])
      (by simp [evalSetTerm_var_inr, hxs4])
  have hrr := hP.2.2.1 r hr
  have hs1 := ((pfa_imp _ _ _ _).mp hbody).2 r hr hrr hp1
  have hs2 := ((pfa_imp _ _ _ _).mp hs1).2 r hr hrr (by
    rw [pfa_bdMem, evalSetTerm_var_inr, evalSetTerm_var_inl, hxs3]; exact h1)
  have hs3 := ((pfa_imp _ _ _ _).mp hs2).2 r hr hrr hp2
  have hs4 := ((pfa_imp _ _ _ _).mp hs3).2 r hr hrr (by
    rw [pfa_bdMem, evalSetTerm_var_inr, evalSetTerm_var_inl, hxs4]; exact h2)
  have heq : ForcesEq pSet leSet r (ZFSet.checkName one b₁) (ZFSet.checkName one b₂) := by
    simpa [Term.bdEqual, pfa_equal, evalSetTerm_var_inr, hxs1, hxs2] using hs4
  exact (forcesEq_checkName_iff hP hr).mp heq

/-- **Covering Lemma for `κ`-cc Forcing**: if `(pSet, leSet, one)` satisfies the `κ`-chain
condition in `M.IsZFCModel`, then every function `f : A → B` in `M[G]` is covered by a
ground-model function `F : A → powersetM M B` in `M` whose values all have `M`-cardinality `< κ`. -/
theorem IsZFCModel.cc_exists_covering {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} {κ : Ordinal.{u}}
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    (hfMG : f ∈ M.genericExtension G) (hfFunc : ZFSet.IsFunc A B f) :
    ∃ F ∈ M, ZFSet.IsFunc A (M.powersetM B) F ∧
      (∀ a ∈ A, ∀ S, ZFSet.pair a S ∈ F → M.modelCard S < κ) ∧
      ∀ a ∈ A, ∀ b ∈ B, ZFSet.pair a b ∈ f → ∀ S, ZFSet.pair a S ∈ F → b ∈ S := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hP := hcc.1; have hpSet := hcc.2.1; have hleSet := hcc.2.2.1; have hone := hcc.2.2.2.1
  have hMGzf := genericExtension_isZFModel hzf hP hpSet hleSet hG
  obtain ⟨τ, hτM, rfl⟩ := hfMG
  have hreal : funcUniqForm.Realize
      (fun _ : Fin 1 ↦ (⟨ZFSet.nameVal G τ, ⟨τ, hτM, rfl⟩⟩ : M.genericExtension G)) := by
    rw [realize_funcUniqForm hMGzf]
    intro a b₁ b₂ h1 h2
    exact Subtype.ext (hfFunc.isZFPartialFunc.2 a.val b₁.val b₂.val h1 h2)
  obtain ⟨p₀, hp₀G, hp₀for⟩ :=
    (forces_formula_truth_iff hzf hP hpSet hleSet hG (fun _ : Fin 1 ↦ ⟨τ, hτM⟩)
      funcUniqForm).mp hreal
  have hp₀ : p₀ ∈ pSet := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hpSet hp₀
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func hone (hrud.prod_mem hAM hBM)
  have hFmem : ModelDef M 2 fun xs ↦ ForcesMem pSet leSet (xs 0).val (xs 1).val τ :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ((((uDef_forcesMem.toModelDef hzf).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
        ![1, 2, 0]).fix ⟨τ, hτM⟩
  let QRel : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop := fun a b q ↦
    q ∈ pSet ∧ ZFSet.pair q p₀ ∈ leSet ∧ ∃ w, w = ZFSet.pair a b ∧
      ∃ c, ZFSet.pair w c ∈ cf ∧ ForcesMem pSet leSet q c τ
  have hQRelDef : ModelDef M 3 fun xs ↦ QRel (xs 0).val (xs 1).val (xs 2).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [QRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨hq, hqp, w, hw, c, hwc, hf⟩
        exact ⟨hq, hqp, ⟨w, hw ▸ hrud.pair_mem (xs 0).property (xs 1).property⟩, hw,
          ⟨c, pfa_pairR_mem htr (htr.mem_of_mem hcfM hwc)⟩, hwc, hf⟩
      · rintro ⟨hq, hqp, w, hw, c, hwc, hf⟩
        exact ⟨hq, hqp, w.val, hw, c.val, hwc, hf⟩) <|
      (ModelDef.of_mem_const 2 ⟨pSet, hpSet⟩).and <|
      (((mDef_pairMem_const htr ⟨leSet, hleSet⟩ 1 0).fix ⟨p₀, hp₀M⟩).relabel ![2]).and <|
      ModelDef.ex <| ((uDef_isPair.toModelDef htr).relabel ![1, 2, 0]).and <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and (hFmem.relabel ![4, 0])
  have hQRel_iff : ∀ a ∈ A, ∀ b ∈ B, ∀ q,
      QRel a b q ↔ q ∈ pSet ∧ ZFSet.pair q p₀ ∈ leSet ∧
        ForcesMem pSet leSet q (ZFSet.checkName one (ZFSet.pair a b)) τ := fun a ha b hb q ↦ by
    have hab : ZFSet.pair a b ∈ A.prod B := ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨w, rfl, c, hwc, hf⟩
      have hcEq : c = ZFSet.checkName one (ZFSet.pair a b) := hcfpf.2 _ c _ hwc (hcfval _ hab)
      exact hcEq ▸ hf
    · intro hf
      exact ⟨ZFSet.pair a b, rfl, ZFSet.checkName one (ZFSet.pair a b), hcfval _ hab, hf⟩
  let Possible : ZFSet.{u} → ZFSet.{u} → Prop := fun a b ↦ ∃ q, QRel a b q
  have hPossDef : ModelDef M 2 fun xs ↦ Possible (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Possible, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q, htr.mem_of_mem hpSet hq.1⟩, hq⟩, fun ⟨q, hq⟩ ↦ ⟨q.val, hq⟩⟩) <|
      ModelDef.ex (hQRelDef.relabel ![1, 2, 0])
  let SOf : ZFSet.{u} → ZFSet.{u} := fun a ↦ B.sep (Possible a)
  have hSOfM : ∀ a ∈ M, SOf a ∈ M := fun a haM ↦
    (hPossDef.fix ⟨a, haM⟩).sep_mem htr hzf.satisfiesComprehension hBM
  let PB := M.powersetM B
  have hPBM : PB ∈ M := hzf.powersetM_mem hBM
  let F := (A.prod PB).sep fun z ↦
    ∃ a ∈ A, ∃ S ∈ PB, z = ZFSet.pair a S ∧ ∀ b ∈ B, b ∈ S ↔ Possible a b
  have hFM : F ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨a, ha, S, hS, hz, hiff⟩
        exact ⟨⟨a, htr.mem_of_mem hAM ha⟩, ha, ⟨S, htr.mem_of_mem hPBM hS⟩, hS, hz,
          fun b hb ↦ hiff b.val hb⟩
      · rintro ⟨a, ha, S, hS, hz, hiff⟩
        exact ⟨a.val, ha, S.val, hS, hz, fun b hb ↦ hiff ⟨b, htr.mem_of_mem hBM hb⟩ hb⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨PB, hPBM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all ((ModelDef.of_mem_const 0 ⟨B, hBM⟩).imp <|
        (ModelDef.of_mem 0 1).iff (hPossDef.relabel ![2, 0]))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hAM hPBM)
  have hFpair : ∀ a S, ZFSet.pair a S ∈ F ↔ a ∈ A ∧ S = SOf a := fun a S ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hSPB⟩, a', _, S', _, hEq, hiff⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hSB : S ⊆ B := (mem_powersetM_iff.mp hSPB).1
      refine ⟨ha, ZFSet.ext fun b ↦ ?_⟩
      rw [ZFSet.mem_sep]
      exact ⟨fun hbS ↦ ⟨hSB hbS, (hiff b (hSB hbS)).mp hbS⟩, fun ⟨hbB, hp⟩ ↦ (hiff b hbB).mpr hp⟩
    · rintro ⟨ha, rfl⟩
      have hSPB : SOf a ∈ PB :=
        mem_powersetM_iff.mpr ⟨ZFSet.sep_subset, hSOfM a (htr.mem_of_mem hAM ha)⟩
      exact ⟨⟨ha, hSPB⟩, a, ha, SOf a, hSPB, rfl, fun b hbB ↦ by
        rw [ZFSet.mem_sep]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hbB, h⟩⟩⟩
  have hFFunc : ZFSet.IsFunc A PB F :=
    ⟨ZFSet.sep_subset, fun a ha ↦ ⟨SOf a, (hFpair a (SOf a)).mpr ⟨ha, rfl⟩,
      fun S hS ↦ ((hFpair a S).mp hS).2⟩⟩
  refine ⟨F, hFM, hFFunc, fun a ha S haS ↦ ?_, fun a ha b hb hab S haS ↦ ?_⟩
  · have hSEq : S = SOf a := ((hFpair a S).mp haS).2
    subst hSEq
    have haM : a ∈ M := htr.mem_of_mem hAM ha
    have hSM : SOf a ∈ M := hSOfM a haM
    have hRtot : ∀ b ∈ SOf a, ∃ q ∈ pSet, QRel a b q := fun b hb ↦ by
      obtain ⟨_, q, hq⟩ := ZFSet.mem_sep.mp hb
      exact ⟨q, hq.1, hq⟩
    obtain ⟨g, hgM, hgFunc, hgSpec⟩ :=
      hM.pfa_exists_choice hSM hpSet (hQRelDef.fix ⟨a, haM⟩) hRtot
    have hcompat_eq : ∀ b₁ ∈ SOf a, ∀ b₂ ∈ SOf a, ∀ q₁ q₂,
        ZFSet.pair b₁ q₁ ∈ g → ZFSet.pair b₂ q₂ ∈ g →
        IsModelCompat pSet leSet q₁ q₂ → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ q₁ q₂ h1 h2 ⟨hq₁, hq₂, r, hr, hrq₁, hrq₂⟩
      have hb₁B : b₁ ∈ B := (ZFSet.mem_sep.mp hb₁).1
      have hb₂B : b₂ ∈ B := (ZFSet.mem_sep.mp hb₂).1
      obtain ⟨_, hq₁p₀, hf₁⟩ := (hQRel_iff a ha b₁ hb₁B q₁).mp (hgSpec b₁ hb₁ q₁ h1)
      obtain ⟨_, _, hf₂⟩ := (hQRel_iff a ha b₂ hb₂B q₂).mp (hgSpec b₂ hb₂ q₂ h2)
      have hrp₀ : ZFSet.pair r p₀ ∈ leSet := hP.2.2.2.1 r hr q₁ hq₁ p₀ hp₀ hrq₁ hq₁p₀
      exact forces_funcUniqForm_apply hzf hP hone haM (htr.mem_of_mem hBM hb₁B)
        (htr.mem_of_mem hBM hb₂B) hr (PfaForces.mono hP hr hrp₀ hp₀for)
        (ForcesMem.mono hP hr hrq₁ hf₁) (ForcesMem.mono hP hr hrq₂ hf₂)
    let R := ZFSet.pfaRn g
    have hRM : R ∈ M := hzf.zfRan_mem hgM
    have hRsub : R ⊆ pSet := fun q hq ↦ by
      obtain ⟨b, hbg⟩ := ZFSet.pfa_mem_ran_i.mp hq
      exact (ZFSet.pair_mem_prod.mp (hgFunc.1 hbg)).2
    have hRanti : ∀ q₁ ∈ R, ∀ q₂ ∈ R, q₁ ≠ q₂ →
        ¬ ∃ r ∈ pSet, ZFSet.pair r q₁ ∈ leSet ∧ ZFSet.pair r q₂ ∈ leSet := by
      intro q₁ hq₁ q₂ hq₂ hne ⟨r, hr, hrq₁, hrq₂⟩
      obtain ⟨b₁, hb₁g⟩ := ZFSet.pfa_mem_ran_i.mp hq₁
      obtain ⟨b₂, hb₂g⟩ := ZFSet.pfa_mem_ran_i.mp hq₂
      have hb₁S : b₁ ∈ SOf a := (ZFSet.pair_mem_prod.mp (hgFunc.1 hb₁g)).1
      have hb₂S : b₂ ∈ SOf a := (ZFSet.pair_mem_prod.mp (hgFunc.1 hb₂g)).1
      have hbEq : b₁ = b₂ :=
        hcompat_eq b₁ hb₁S b₂ hb₂S q₁ q₂ hb₁g hb₂g ⟨hRsub hq₁, hRsub hq₂, r, hr, hrq₁, hrq₂⟩
      exact hne (hgFunc.isZFPartialFunc.2 b₁ q₁ q₂ hb₁g (hbEq ▸ hb₂g))
    obtain ⟨α, hακ, h, hhM, hhInj⟩ := hcc.2.2.2.2.2 R hRM hRsub hRanti
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hcc.2.2.2.2.1.1
    have hgInj : ZFSet.IsZFInjection (SOf a) R g := by
      refine ⟨⟨fun w hw ↦ ?_, hgFunc.2⟩, fun b₁ hb₁ b₂ hb₂ q h1 h2 ↦ ?_⟩
      · obtain ⟨b, hb, q, _, rfl⟩ := ZFSet.mem_prod.mp (hgFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hb, ZFSet.pfa_mem_ran_i.mpr ⟨b, hw⟩⟩
      · have hqp : q ∈ pSet := (ZFSet.pair_mem_prod.mp (hgFunc.1 h1)).2
        exact hcompat_eq b₁ hb₁ b₂ hb₂ q q h1 h2 ⟨hqp, hqp, q, hqp, hP.2.2.1 q hqp, hP.2.2.1 q hqp⟩
    have hcompInj : ZFSet.IsZFInjection (SOf a) α.toZFSet (ZFSet.pfaCmp (SOf a) α.toZFSet g h) :=
      ZFSet.pfaCmp_isZFInj hgInj hhInj
    have hcompM : ZFSet.pfaCmp (SOf a) α.toZFSet g h ∈ M :=
      hzf.pfaComp_mem hSM hαM hgM hhM
    have hle : M.modelCard (SOf a) ≤ M.modelCard α.toZFSet :=
      (hM.modelCard_le_iff_exists_injection hSM hαM).mpr ⟨_, hcompM, hcompInj⟩
    exact (hle.trans (hM.modelCard_toZFSet_le hαM)).trans_lt hακ
  · have hSEq : S = SOf a := ((hFpair a S).mp haS).2
    subst hSEq
    have habM : ZFSet.pair a b ∈ M :=
      hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hBM hb)
    have hval : ZFSet.nameVal G (ZFSet.checkName one (ZFSet.pair a b)) ∈ ZFSet.nameVal G τ := by
      rw [ZFSet.nameVal_checkName hG.2.1]; exact hab
    obtain ⟨p₁, hp₁G, hp₁for⟩ :=
      (pfaMem_truth_iff hzf hP hpSet hleSet hG (hzf.pfa_check_mem hone habM) hτM).mp hval
    obtain ⟨q, hqG, hqp₀, hqp₁⟩ := hG.2.2.2.1 p₀ hp₀G p₁ hp₁G
    have hq : q ∈ pSet := hG.1 q hqG
    exact ZFSet.mem_sep.mpr ⟨hb, q, (hQRel_iff a ha b hb q).mpr
      ⟨hq, hqp₀, ForcesMem.mono hP hq hqp₁ hp₁for⟩⟩

end Covering

/-! ### 2. Cardinal and Regular Cardinal Preservation -/

section CardinalPreservation

/-- Helper: in `M.IsZFCModel`, if `λ` is `M`-regular and `S ⊆ λ.toZFSet` in `M` has
`M.modelCard S < λ`, then `S` is strictly bounded below some `β ∈ λ.toZFSet`. -/
theorem IsZFCModel.exists_strict_bound_of_modelCard_lt {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {lam : Ordinal.{u}} (hlam : M.IsInnerModelRegularCardinal lam)
    {S : ZFSet.{u}} (hSM : S ∈ M) (hSsub : S ⊆ lam.toZFSet) (hScard : M.modelCard S < lam) :
    ∃ β ∈ lam.toZFSet, ∀ c ∈ S, c ∈ β := by
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hSM
  have heFunc : ZFSet.IsFunc (M.modelCard S).toZFSet lam.toZFSet e :=
    ⟨fun w hw ↦ by
      obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (heBij.1.1 hw)
      exact ZFSet.pair_mem_prod.mpr ⟨ha, hSsub hc⟩, heBij.1.2⟩
  have hnotcof := hlam.2.2 (M.modelCard S) hScard
  have hnc : ¬ ∀ b ∈ lam.toZFSet, ∃ a ∈ (M.modelCard S).toZFSet, ∃ c ∈ lam.toZFSet,
      ZFSet.pair a c ∈ e ∧ (b = c ∨ b ∈ c) := fun hcof ↦ hnotcof ⟨e, heM, heFunc, hcof⟩
  push Not at hnc
  obtain ⟨β, hβlam, hβspec⟩ := hnc
  refine ⟨β, hβlam, fun c hcS ↦ ?_⟩
  obtain ⟨a, ha, hac⟩ := heBij.2.2 c hcS
  have hne := hβspec a ha c (hSsub hcS) hac
  obtain ⟨o₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hSsub hcS)
  obtain ⟨o₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβlam
  rcases lt_trichotomy o₁ o₂ with h | rfl | h
  · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  · exact (hne.1 rfl).elim
  · exact (hne.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)).elim

/-- Every `κ`-cc forcing preserves all `M`-regular cardinals `λ ≥ κ`. -/
theorem IsZFCModel.cc_preserves_regular_cardinals {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} {κ lam : Ordinal.{u}}
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hlam : M.IsInnerModelRegularCardinal lam) (hκlam : κ ≤ lam) :
    (M.genericExtension G).IsInnerModelRegularCardinal lam := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hone := hcc.2.2.2.1
  have hlamM : lam.toZFSet ∈ M := hlam.2.1.1
  have hnoncof : ∀ γ < lam, ¬ ∃ f ∈ M.genericExtension G,
      ZFSet.IsFunc γ.toZFSet lam.toZFSet f ∧
      ∀ b ∈ lam.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ lam.toZFSet,
        ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c) := by
    intro γ hγlam ⟨f, hfMG, hfFunc, hfcof⟩
    have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγlam hlamM
    obtain ⟨F, hFM, hFFunc, hFcard, hFcov⟩ :=
      hM.cc_exists_covering hcc hG hγM hlamM hfMG hfFunc
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun α β ↦
      ∀ S, ZFSet.pair α S ∈ F → ∀ c ∈ S, c ∈ β
    have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
      ModelDef.congr (fun xs ↦ by
        simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h S hS c hc ↦ h S.val hS c.val hc,
          fun h S hS c hc ↦
            have hSM : S ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hFM hS)
            h ⟨S, hSM⟩ hS ⟨c, htr.mem_of_mem hSM hc⟩ hc⟩) <|
        ModelDef.all <| (mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).imp <|
          ModelDef.all ((ModelDef.of_mem 0 1).imp (ModelDef.of_mem 0 3))
    have hRtot : ∀ α ∈ γ.toZFSet, ∃ β ∈ lam.toZFSet, R α β := fun α hα ↦ by
      obtain ⟨S, hαS, hSuniq⟩ := hFFunc.2 α hα
      have hSPB : S ∈ M.powersetM lam.toZFSet := (ZFSet.pair_mem_prod.mp (hFFunc.1 hαS)).2
      obtain ⟨hSsub, hSM⟩ := mem_powersetM_iff.mp hSPB
      obtain ⟨β, hβlam, hβbound⟩ := hM.exists_strict_bound_of_modelCard_lt hlam hSM hSsub
        ((hFcard α hα S hαS).trans_le hκlam)
      refine ⟨β, hβlam, fun S' hαS' c hc ↦ hβbound c (hSuniq S' hαS' ▸ hc)⟩
    obtain ⟨g, hgM, hgFunc, hgSpec⟩ := hM.pfa_exists_choice hγM hlamM hRdef hRtot
    have hgnotcof := hlam.2.2 γ hγlam
    have hnc : ¬ ∀ b ∈ lam.toZFSet, ∃ a ∈ γ.toZFSet, ∃ β ∈ lam.toZFSet,
        ZFSet.pair a β ∈ g ∧ (b = β ∨ b ∈ β) := fun hcof ↦ hgnotcof ⟨g, hgM, hgFunc, hcof⟩
    push Not at hnc
    obtain ⟨b₀, hb₀lam, hb₀spec⟩ := hnc
    obtain ⟨α, hα, c, hclam, hαc, hb₀le⟩ := hfcof b₀ hb₀lam
    obtain ⟨S, hαS, _⟩ := hFFunc.2 α hα
    obtain ⟨β, hαβ, _⟩ := hgFunc.2 α hα
    have hβlam : β ∈ lam.toZFSet := (ZFSet.pair_mem_prod.mp (hgFunc.1 hαβ)).2
    have hcS : c ∈ S := hFcov α hα c hclam hαc S hαS
    have hcβ : c ∈ β := hgSpec α hα β hαβ S hαS c hcS
    have hne := hb₀spec α hα β hβlam hαβ
    obtain ⟨o₀, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb₀lam
    obtain ⟨oβ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβlam
    obtain ⟨oc, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hclam
    have hoβ_lt : oβ < o₀ := by
      rcases lt_trichotomy oβ o₀ with h | rfl | h
      · exact h
      · exact (hne.1 rfl).elim
      · exact (hne.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)).elim
    have hoc_lt : oc < o₀ := (Ordinal.toZFSet_mem_toZFSet_iff.mp hcβ).trans hoβ_lt
    rcases hb₀le with hEq | hlt
    · exact hoc_lt.ne' (Ordinal.toZFSet_injective hEq)
    · exact hoc_lt.asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp hlt)
  have hlamCardMG : (M.genericExtension G).IsInnerModelCardinal lam :=
    ⟨pfa_subset_genExt hzf hone hG hlamM, fun β hβlam ⟨e, heMG, heBij⟩ ↦
      hnoncof β hβlam ⟨e, heMG, heBij.1, fun b hb ↦
        let ⟨a, ha, hab⟩ := heBij.2.2 b hb
        ⟨a, ha, b, hb, hab, .inl rfl⟩⟩⟩
  exact ⟨hlam.1, hlamCardMG, hnoncof⟩

/-- Every `κ`-cc forcing with `κ` regular in `M` preserves all `M`-cardinals `λ ≥ κ`. -/
theorem IsZFCModel.cc_preserves_cardinals_ge {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} {κ lam : Ordinal.{u}}
    (hκreg : M.IsInnerModelRegularCardinal κ)
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hlam : M.IsInnerModelCardinal lam) (hκlam : κ ≤ lam) :
    (M.genericExtension G).IsInnerModelCardinal lam := by
  let hzf := hM.isZFModel
  have hP := hcc.1; have hpSet := hcc.2.1; have hleSet := hcc.2.2.1; have hone := hcc.2.2.2.1
  rcases eq_or_lt_of_le hκlam with rfl | hlt
  · exact (hM.cc_preserves_regular_cardinals hcc hG hκreg le_rfl).2.1
  · have hMGzfc := genericExtension_isZFCModel hM hP hpSet hleSet hG
    have hMGzf := hMGzfc.isZFModel
    refine ⟨pfa_subset_genExt hzf hone hG hlam.1, fun β hβlam ⟨e, heMG, heBij⟩ ↦ ?_⟩
    set γ := max β κ
    have hγlt : γ < lam := max_lt hβlam hlt
    have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγlt hlam.1
    have hγω : Ordinal.omega0 ≤ γ := hκreg.1.trans (le_max_right _ _)
    set θ := M.innerModelOrdSucc γ
    obtain ⟨hγθ, _, hθmin⟩ := hzf.pfa_ordSucc_spec hγM
    have hθle : θ ≤ lam := hθmin lam hγlt hlam
    have hθreg : M.IsInnerModelRegularCardinal θ :=
      hM.pfa_isReg_ordSucc hγω hγM
    have hθCardMG : (M.genericExtension G).IsInnerModelCardinal θ :=
      (hM.cc_preserves_regular_cardinals hcc hG hθreg ((le_max_right β κ).trans hγθ.le)).2.1
    have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβlam hlam.1
    have hβMG : β.toZFSet ∈ M.genericExtension G := pfa_subset_genExt hzf hone hG hβM
    have hlamMG : lam.toZFSet ∈ M.genericExtension G :=
      pfa_subset_genExt hzf hone hG hlam.1
    have hθMG : θ.toZFSet ∈ M.genericExtension G := hθCardMG.1
    let eInv := ZFSet.pfaIv lam.toZFSet β.toZFSet e
    have heInvMG : eInv ∈ M.genericExtension G := hMGzf.pfaInv_mem hlamMG hβMG heMG
    have heInvBij : ZFSet.IsZFBijection lam.toZFSet β.toZFSet eInv :=
      ZFSet.pfaIv_isZFBij heBij
    let g := ZFSet.zfRestrict eInv θ.toZFSet
    have hgMG : g ∈ M.genericExtension G := hMGzf.zfRestrict_mem heInvMG hθMG
    have hθsub : θ.toZFSet ⊆ lam.toZFSet := fun z hz ↦ by
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans_le hθle)
    have hgInj : ZFSet.IsZFInjection θ.toZFSet β.toZFSet g := by
      refine ⟨⟨fun w hw ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
      · obtain ⟨hab, a, haθ, b, rfl⟩ := ZFSet.mem_zfRestrict_iff.mp hw
        exact ZFSet.pair_mem_prod.mpr ⟨haθ, (ZFSet.pair_mem_prod.mp (heInvBij.1.1 hab)).2⟩
      · obtain ⟨b, hab, hbuniq⟩ := heInvBij.1.2 a (hθsub ha)
        exact ⟨b, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hab, ha⟩,
          fun b' hb' ↦ hbuniq b' (ZFSet.pair_mem_zfRestrict_iff.mp hb').1⟩
      · have h1' := ZFSet.pair_mem_zfRestrict_iff.mp h1
        have h2' := ZFSet.pair_mem_zfRestrict_iff.mp h2
        exact heInvBij.2.1 a₁ (hθsub h1'.2) a₂ (hθsub h2'.2) b h1'.1 h2'.1
    have hcard_le : (M.genericExtension G).modelCard θ.toZFSet ≤
        (M.genericExtension G).modelCard β.toZFSet :=
      (hMGzfc.modelCard_le_iff_exists_injection hθMG hβMG).mpr ⟨g, hgMG, hgInj⟩
    rw [hMGzfc.modelCard_toZFSet_of_isInnerModelCardinal hθCardMG] at hcard_le
    have hβle : θ ≤ β := hcard_le.trans (hMGzfc.modelCard_toZFSet_le hβMG)
    exact not_lt_of_ge (hβle.trans (le_max_left β κ)) hγθ

end CardinalPreservation

/-! ### 3. Antichain and Continuum Bounds below a Supercompact Cardinal -/

section NiceNameCounting

/-- For a supercompact cardinal `κ` in `M.IsZFCModel`, if `M.modelCard A < κ` and
`M.modelCard B ≤ κ`, then `M.modelCard (funcSpaceM M A B) ≤ κ`. -/
theorem IsZFCModel.modelCard_funcSpaceM_le_of_isModelSupercompact {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {A B : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M)
    (hA : M.modelCard A < κ) (hB : M.modelCard B ≤ κ) :
    M.modelCard (funcSpaceM M A B) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hreg := hzf.isInnerModelRegularCardinal_of_isModelSupercompact hκ
  have hκM : κ.toZFSet ∈ M := hκ.2.1.1
  have hFS_AB : funcSpaceM M A B ∈ M := hzf.funcSpaceM_mem hAM hBM
  have hFS_Aκ : funcSpaceM M A κ.toZFSet ∈ M := hzf.funcSpaceM_mem hAM hκM
  -- Step 1: `funcSpaceM M A B` injects in `M` into `funcSpaceM M A κ.toZFSet`.
  obtain ⟨e, heM, heBij⟩ := hM.exists_bijection_modelCard hBM
  have hμM : (M.modelCard B).toZFSet ∈ M := (hM.isInnerModelCardinal_modelCard hBM).1
  let eInv := ZFSet.pfaIv B (M.modelCard B).toZFSet e
  have heInvM : eInv ∈ M := hzf.pfaInv_mem hBM hμM heM
  have heInvBij : ZFSet.IsZFBijection B (M.modelCard B).toZFSet eInv :=
    ZFSet.pfaIv_isZFBij heBij
  have hμsub : (M.modelCard B).toZFSet ⊆ κ.toZFSet := fun z hz ↦ by
    obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (ho.trans_le hB)
  have heInvInj : ZFSet.IsZFInjection B κ.toZFSet eInv :=
    ⟨⟨fun w hw ↦ by
        obtain ⟨b, hb, c, hc, rfl⟩ := ZFSet.mem_prod.mp (heInvBij.1.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨hb, hμsub hc⟩, heInvBij.1.2⟩,
      heInvBij.2.1⟩
  let φ := ((funcSpaceM M A B).prod (funcSpaceM M A κ.toZFSet)).sep fun w ↦
    ∃ f ∈ funcSpaceM M A B, ∃ g ∈ funcSpaceM M A κ.toZFSet,
      w = ZFSet.pair f g ∧ ∀ a ∈ A, ∀ c ∈ κ.toZFSet,
        ZFSet.pair a c ∈ g ↔ ∃ b ∈ B, ZFSet.pair a b ∈ f ∧ ZFSet.pair b c ∈ eInv
  have hφM : φ ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨f, hf, g, hg, hw, hiff⟩
        refine ⟨⟨f, htr.mem_of_mem hFS_AB hf⟩, hf, ⟨g, htr.mem_of_mem hFS_Aκ hg⟩, hg, hw,
          fun a ha c hc ↦ (hiff a.val ha c.val hc).trans
            ⟨fun ⟨b, hb, h1, h2⟩ ↦ ⟨⟨b, htr.mem_of_mem hBM hb⟩, hb, h1, h2⟩,
             fun ⟨b, hb, h1, h2⟩ ↦ ⟨b.val, hb, h1, h2⟩⟩⟩
      · rintro ⟨f, hf, g, hg, hw, hiff⟩
        refine ⟨f.val, hf, g.val, hg, hw, fun a ha c hc ↦
          (hiff ⟨a, htr.mem_of_mem hAM ha⟩ ha ⟨c, htr.mem_of_mem hκM hc⟩ hc).trans
            ⟨fun ⟨b, hb, h1, h2⟩ ↦ ⟨b.val, hb, h1, h2⟩,
             fun ⟨b, hb, h1, h2⟩ ↦ ⟨⟨b, htr.mem_of_mem hBM hb⟩, hb, h1, h2⟩⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨funcSpaceM M A B, hFS_AB⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨funcSpaceM M A κ.toZFSet, hFS_Aκ⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).imp <|
      ModelDef.all <| (ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).imp <|
        ((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).iff <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨B, hBM⟩).and <|
            ((uDef_pairMem.toModelDef htr).relabel ![2, 0, 4]).and
            (mDef_pairMem_const htr ⟨eInv, heInvM⟩ 0 1)).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hFS_AB hFS_Aκ)
  have hφpair : ∀ f g, ZFSet.pair f g ∈ φ ↔
      f ∈ funcSpaceM M A B ∧ g = ZFSet.pfaCmp A κ.toZFSet f eInv := fun f g ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hf, hg⟩, f', _, g', _, hEq, hiff⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hgFunc := (mem_funcSpaceM_iff.mp hg).1
      refine ⟨hf, ZFSet.ext fun w ↦ ?_⟩
      constructor
      · intro hw
        obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (hgFunc.1 hw)
        obtain ⟨b, _, h1, h2⟩ := (hiff a ha c hc).mp hw
        exact ZFSet.pair_mem_zfComp_iff.mpr ⟨ha, hc, b, h1, h2⟩
      · intro hw
        obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.sep_subset hw)
        obtain ⟨_, _, b, h1, h2⟩ := ZFSet.pair_mem_zfComp_iff.mp hw
        exact (hiff a ha c hc).mpr
          ⟨b, (ZFSet.pair_mem_prod.mp ((mem_funcSpaceM_iff.mp hf).1.1 h1)).2, h1, h2⟩
    · rintro ⟨hf, rfl⟩
      obtain ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hf
      have hcM : ZFSet.pfaCmp A κ.toZFSet f eInv ∈ M := hzf.pfaComp_mem hAM hκM hfM heInvM
      have hcFS : ZFSet.pfaCmp A κ.toZFSet f eInv ∈ funcSpaceM M A κ.toZFSet :=
        mem_funcSpaceM_iff.mpr ⟨ZFSet.zfComp_isFunc hfFunc heInvInj.1, hcM⟩
      refine ⟨⟨hf, hcFS⟩, f, hf, _, hcFS, rfl, fun a ha c hc ↦ ?_⟩
      rw [ZFSet.pair_mem_zfComp_iff]
      exact ⟨fun ⟨_, _, b, h1, h2⟩ ↦ ⟨b, (ZFSet.pair_mem_prod.mp (hfFunc.1 h1)).2, h1, h2⟩,
        fun ⟨b, _, h1, h2⟩ ↦ ⟨ha, hc, b, h1, h2⟩⟩
  have hφInj : ZFSet.IsZFInjection (funcSpaceM M A B) (funcSpaceM M A κ.toZFSet) φ := by
    refine ⟨⟨ZFSet.sep_subset, fun f hf ↦ ⟨ZFSet.pfaCmp A κ.toZFSet f eInv,
      (hφpair f _).mpr ⟨hf, rfl⟩, fun g hg ↦ ((hφpair f g).mp hg).2⟩⟩, ?_⟩
    intro f₁ hf₁ f₂ hf₂ g h1 h2
    have hEq : ZFSet.pfaCmp A κ.toZFSet f₁ eInv = ZFSet.pfaCmp A κ.toZFSet f₂ eInv :=
      ((hφpair f₁ g).mp h1).2.symm.trans ((hφpair f₂ g).mp h2).2
    have hf₁Func := (mem_funcSpaceM_iff.mp hf₁).1
    have hf₂Func := (mem_funcSpaceM_iff.mp hf₂).1
    refine ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf₁Func.1 hw)
      obtain ⟨c, hbc, _⟩ := heInvInj.1.2 b hb
      have hc : c ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (heInvInj.1.1 hbc)).2
      have hmem : ZFSet.pair a c ∈ ZFSet.pfaCmp A κ.toZFSet f₂ eInv :=
        hEq ▸ ZFSet.pair_mem_zfComp_iff.mpr ⟨ha, hc, b, hw, hbc⟩
      obtain ⟨_, _, b', hab', hb'c⟩ := ZFSet.pair_mem_zfComp_iff.mp hmem
      have hb'B : b' ∈ B := (ZFSet.pair_mem_prod.mp (hf₂Func.1 hab')).2
      exact heInvInj.2 b hb b' hb'B c hbc hb'c ▸ hab'
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hf₂Func.1 hw)
      obtain ⟨c, hbc, _⟩ := heInvInj.1.2 b hb
      have hc : c ∈ κ.toZFSet := (ZFSet.pair_mem_prod.mp (heInvInj.1.1 hbc)).2
      have hmem : ZFSet.pair a c ∈ ZFSet.pfaCmp A κ.toZFSet f₁ eInv :=
        hEq.symm ▸ ZFSet.pair_mem_zfComp_iff.mpr ⟨ha, hc, b, hw, hbc⟩
      obtain ⟨_, _, b', hab', hb'c⟩ := ZFSet.pair_mem_zfComp_iff.mp hmem
      have hb'B : b' ∈ B := (ZFSet.pair_mem_prod.mp (hf₁Func.1 hab')).2
      exact heInvInj.2 b hb b' hb'B c hbc hb'c ▸ hab'
  have hle1 : M.modelCard (funcSpaceM M A B) ≤ M.modelCard (funcSpaceM M A κ.toZFSet) :=
    (hM.modelCard_le_iff_exists_injection hFS_AB hFS_Aκ).mpr ⟨φ, hφM, hφInj⟩
  -- Step 2: `funcSpaceM M A κ.toZFSet ⊆ ⋃_{γ < κ} funcSpaceM M A γ.toZFSet` has `modelCard ≤ κ`.
  let RFS : M → M → Prop := fun γ X ↦
    ∀ f : M, f.val ∈ X.val ↔ ZFSet.IsFunc A γ.val f.val
  have hRFSdef : ModelDef M 2 fun xs ↦ RFS (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [RFS, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff
        (((uDef_isFunc.toModelDef htr).fix ⟨A, hAM⟩).relabel ![1, 0])
  have hRFStot : ∀ γ : M, γ.val ∈ κ.toZFSet → ∃! X : M, RFS γ X := fun γ _ ↦
    ⟨⟨funcSpaceM M A γ.val, hzf.funcSpaceM_mem hAM γ.property⟩,
      fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩,
      fun X hX ↦ Subtype.ext <| ZFSet.ext fun f ↦
        ⟨fun hf ↦ mem_funcSpaceM_iff.mpr
            ⟨(hX ⟨f, htr.mem_of_mem X.property hf⟩).mp hf, htr.mem_of_mem X.property hf⟩,
         fun hf ↦ let ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hf
            (hX ⟨f, hfM⟩).mpr hfFunc⟩⟩
  obtain ⟨Fam, hFamM, hFamIff⟩ := hRFSdef.replacement hzf.satisfiesReplacement hκM hRFStot
  have hFam_mem : ∀ X, X ∈ Fam ↔ ∃ γ < κ, X = funcSpaceM M A γ.toZFSet := fun X ↦ by
    rw [hFamIff]
    constructor
    · rintro ⟨hXM, γ, hγκ, hR⟩
      obtain ⟨o, ho, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγκ
      refine ⟨o, ho, ?_⟩
      have hEq := (hRFStot γ hγκ).choose_spec.2 ⟨X, hXM⟩ hR |>.trans
        ((hRFStot γ hγκ).choose_spec.2 ⟨funcSpaceM M A γ.val, hzf.funcSpaceM_mem hAM γ.property⟩
          (fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩)).symm
      exact (congrArg Subtype.val hEq).trans (by rw [hγEq])
    · rintro ⟨γ, hγκ, rfl⟩
      have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγκ hκM
      exact ⟨hzf.funcSpaceM_mem hAM hγM, ⟨γ.toZFSet, hγM⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ,
        fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩⟩
  let surjSet := (κ.toZFSet.prod Fam).sep fun w ↦
    ∃ γ ∈ κ.toZFSet, ∃ X ∈ Fam, w = ZFSet.pair γ X ∧
      ∀ f ∈ M, f ∈ X ↔ ZFSet.IsFunc A γ f
  have hsurjM : surjSet ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨γ, hγ, X, hX, hw, hiff⟩
        exact ⟨⟨γ, htr.mem_of_mem hκM hγ⟩, hγ, ⟨X, htr.mem_of_mem hFamM hX⟩, hX, hw,
          fun f ↦ hiff f.val f.property⟩
      · rintro ⟨γ, hγ, X, hX, hw, hiff⟩
        exact ⟨γ.val, hγ, X.val, hX, hw, fun f hf ↦ hiff ⟨f, hf⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Fam, hFamM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hRFSdef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hκM hFamM)
  have hsurjPair : ∀ γ X, ZFSet.pair γ X ∈ surjSet ↔
      γ ∈ κ.toZFSet ∧ X = funcSpaceM M A γ := fun γ X ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hγ, hXF⟩, γ', _, X', _, hEq, hiff⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      refine ⟨hγ, ZFSet.ext fun f ↦ ?_⟩
      rw [mem_funcSpaceM_iff]
      exact ⟨fun hf ↦ ⟨(hiff f (htr.mem_of_mem (htr.mem_of_mem hFamM hXF) hf)).mp hf,
          htr.mem_of_mem (htr.mem_of_mem hFamM hXF) hf⟩,
        fun ⟨hfFunc, hfM⟩ ↦ (hiff f hfM).mpr hfFunc⟩
    · rintro ⟨hγ, rfl⟩
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      have hXF : funcSpaceM M A o.toZFSet ∈ Fam := (hFam_mem _).mpr ⟨o, ho, rfl⟩
      exact ⟨⟨hγ, hXF⟩, o.toZFSet, hγ, _, hXF, rfl, fun f hfM ↦ by
        rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfM⟩⟩⟩
  have hFamCard : M.modelCard Fam ≤ κ := by
    have hle := hM.modelCard_le_of_surjection hκM hFamM hsurjM
      ⟨ZFSet.sep_subset, fun γ hγ ↦ ⟨funcSpaceM M A γ, (hsurjPair _ _).mpr ⟨hγ, rfl⟩,
        fun X hX ↦ ((hsurjPair _ _).mp hX).2⟩⟩
      (fun X hXF ↦ let ⟨γ, hγκ, hEq⟩ := (hFam_mem X).mp hXF
        ⟨γ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ,
          (hsurjPair _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ, hEq⟩⟩)
    exact hle.trans (hM.modelCard_toZFSet_le hκM)
  have hUCard : M.modelCard (ZFSet.sUnion Fam) ≤ κ := by
    refine hM.modelCard_sUnion_le hFamM hκ.1.le hκ.2.1 hFamCard fun X hXF ↦ ?_
    obtain ⟨γ, hγκ, rfl⟩ := (hFam_mem X).mp hXF
    have hγM : γ.toZFSet ∈ M := hzf.ord_mem_of_lt hγκ hκM
    exact (hM.modelCard_funcSpaceM_lt_of_isModelSupercompact hκ hAM hγM hA
      ((hM.modelCard_toZFSet_le hγM).trans_lt hγκ)).le
  have hsubU : funcSpaceM M A κ.toZFSet ⊆ ZFSet.sUnion Fam := fun f hf ↦ by
    obtain ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hf
    let R := ZFSet.pfaRn f
    have hRM : R ∈ M := hzf.zfRan_mem hfM
    have hRsub : R ⊆ κ.toZFSet := fun y hy ↦ by
      obtain ⟨a, haf⟩ := ZFSet.pfa_mem_ran_i.mp hy
      exact (ZFSet.pair_mem_prod.mp (hfFunc.1 haf)).2
    have hRsurj : ZFSet.IsFunc A R f :=
      ⟨fun w hw ↦ by
        obtain ⟨a, ha, y, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
        exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.pfa_mem_ran_i.mpr ⟨a, hw⟩⟩, hfFunc.2⟩
    have hRcard : M.modelCard R < κ :=
      (hM.modelCard_le_of_surjection hAM hRM hfM hRsurj fun y hy ↦
        let ⟨a, haf⟩ := ZFSet.pfa_mem_ran_i.mp hy
        ⟨a, (ZFSet.pair_mem_prod.mp (hfFunc.1 haf)).1, haf⟩).trans_lt hA
    obtain ⟨β, hβκ, hβbound⟩ := hM.exists_strict_bound_of_modelCard_lt hreg hRM hRsub hRcard
    obtain ⟨γ, hγκ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
    refine ZFSet.mem_sUnion.mpr ⟨funcSpaceM M A γ.toZFSet, (hFam_mem _).mpr ⟨γ, hγκ, rfl⟩,
      mem_funcSpaceM_iff.mpr ⟨⟨fun w hw ↦ ?_, hfFunc.2⟩, hfM⟩⟩
    obtain ⟨a, ha, y, _, rfl⟩ := ZFSet.mem_prod.mp (hfFunc.1 hw)
    exact ZFSet.pair_mem_prod.mpr ⟨ha, hβbound y (ZFSet.pfa_mem_ran_i.mpr ⟨a, hw⟩)⟩
  exact hle1.trans ((hM.modelCard_le_of_subset hFS_Aκ (hrud.sUnion_mem hFamM) hsubU).trans hUCard)

/-- For a supercompact cardinal `κ` in `M.IsZFCModel`, every `κ`-cc poset of `M`-cardinality `≤ κ`
has at most `κ` antichains in `M`. -/
theorem IsZFCModel.cc_modelCard_antichainsM_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet leSet one : ZFSet.{u}} (hcc : M.HasModelChainCondition pSet leSet one κ)
    (hpCard : M.modelCard pSet ≤ κ) :
    M.modelCard (antichainsM M pSet leSet) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hpSet := hcc.2.1; have hleSet := hcc.2.2.1; have hκM : κ.toZFSet ∈ M := hκ.2.1.1
  have hAM : antichainsM M pSet leSet ∈ M := hzf.antichainsM_mem hpSet hleSet
  -- Build `Fam = {funcSpaceM M α.toZFSet pSet | α < κ}` and `S = ⋃ Fam`.
  let RFS : M → M → Prop := fun α X ↦ ∀ f : M, f.val ∈ X.val ↔ ZFSet.IsFunc α.val pSet f.val
  have hRFSdef : ModelDef M 2 fun xs ↦ RFS (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [RFS, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff
        ((((uDef_isFunc.toModelDef htr).relabel ![1, 0, 2]).fix ⟨pSet, hpSet⟩).relabel ![1, 0])
  have hRFStot : ∀ α : M, α.val ∈ κ.toZFSet → ∃! X : M, RFS α X := fun α _ ↦
    ⟨⟨funcSpaceM M α.val pSet, hzf.funcSpaceM_mem α.property hpSet⟩,
      fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩,
      fun X hX ↦ Subtype.ext <| ZFSet.ext fun f ↦
        ⟨fun hf ↦ mem_funcSpaceM_iff.mpr
            ⟨(hX ⟨f, htr.mem_of_mem X.property hf⟩).mp hf, htr.mem_of_mem X.property hf⟩,
         fun hf ↦ let ⟨hfFunc, hfM⟩ := mem_funcSpaceM_iff.mp hf
            (hX ⟨f, hfM⟩).mpr hfFunc⟩⟩
  obtain ⟨Fam, hFamM, hFamIff⟩ := hRFSdef.replacement hzf.satisfiesReplacement hκM hRFStot
  have hFam_mem : ∀ X, X ∈ Fam ↔ ∃ α < κ, X = funcSpaceM M α.toZFSet pSet := fun X ↦ by
    rw [hFamIff]
    constructor
    · rintro ⟨hXM, α, hακ, hR⟩
      obtain ⟨o, ho, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hακ
      refine ⟨o, ho, ?_⟩
      have hEq := (hRFStot α hακ).choose_spec.2 ⟨X, hXM⟩ hR |>.trans
        ((hRFStot α hακ).choose_spec.2 ⟨funcSpaceM M α.val pSet, hzf.funcSpaceM_mem α.property
            hpSet⟩
          (fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩)).symm
      exact (congrArg Subtype.val hEq).trans (by rw [hαEq])
    · rintro ⟨α, hακ, rfl⟩
      have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκM
      exact ⟨hzf.funcSpaceM_mem hαM hpSet, ⟨α.toZFSet, hαM⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ,
        fun f ↦ by rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, f.property⟩⟩⟩
  let surjSet := (κ.toZFSet.prod Fam).sep fun w ↦
    ∃ α ∈ κ.toZFSet, ∃ X ∈ Fam, w = ZFSet.pair α X ∧ ∀ f ∈ M, f ∈ X ↔ ZFSet.IsFunc α pSet f
  have hsurjM : surjSet ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨α, hα, X, hX, hw, hiff⟩
        exact ⟨⟨α, htr.mem_of_mem hκM hα⟩, hα, ⟨X, htr.mem_of_mem hFamM hX⟩, hX, hw,
          fun f ↦ hiff f.val f.property⟩
      · rintro ⟨α, hα, X, hX, hw, hiff⟩
        exact ⟨α.val, hα, X.val, hX, hw, fun f hf ↦ hiff ⟨f, hf⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨κ.toZFSet, hκM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Fam, hFamM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hRFSdef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hκM hFamM)
  have hsurjPair : ∀ α X, ZFSet.pair α X ∈ surjSet ↔
      α ∈ κ.toZFSet ∧ X = funcSpaceM M α pSet := fun α X ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hα, hXF⟩, α', _, X', _, hEq, hiff⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      refine ⟨hα, ZFSet.ext fun f ↦ ?_⟩
      rw [mem_funcSpaceM_iff]
      exact ⟨fun hf ↦ ⟨(hiff f (htr.mem_of_mem (htr.mem_of_mem hFamM hXF) hf)).mp hf,
          htr.mem_of_mem (htr.mem_of_mem hFamM hXF) hf⟩,
        fun ⟨hfFunc, hfM⟩ ↦ (hiff f hfM).mpr hfFunc⟩
    · rintro ⟨hα, rfl⟩
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hα
      have hXF : funcSpaceM M o.toZFSet pSet ∈ Fam := (hFam_mem _).mpr ⟨o, ho, rfl⟩
      exact ⟨⟨hα, hXF⟩, o.toZFSet, hα, _, hXF, rfl, fun f hfM ↦ by
        rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfM⟩⟩⟩
  have hFamCard : M.modelCard Fam ≤ κ := by
    have hle := hM.modelCard_le_of_surjection hκM hFamM hsurjM
      ⟨ZFSet.sep_subset, fun α hα ↦ ⟨funcSpaceM M α pSet, (hsurjPair _ _).mpr ⟨hα, rfl⟩,
        fun X hX ↦ ((hsurjPair _ _).mp hX).2⟩⟩
      (fun X hXF ↦ let ⟨α, hακ, hEq⟩ := (hFam_mem X).mp hXF
        ⟨α.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ,
          (hsurjPair _ _).mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ, hEq⟩⟩)
    exact hle.trans (hM.modelCard_toZFSet_le hκM)
  let S := ZFSet.sUnion Fam
  have hSM : S ∈ M := hrud.sUnion_mem hFamM
  have hSCard : M.modelCard S ≤ κ := by
    refine hM.modelCard_sUnion_le hFamM hκ.1.le hκ.2.1 hFamCard fun X hXF ↦ ?_
    obtain ⟨α, hακ, rfl⟩ := (hFam_mem X).mp hXF
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκM
    exact hM.modelCard_funcSpaceM_le_of_isModelSupercompact hκ hαM hpSet
      ((hM.modelCard_toZFSet_le hαM).trans_lt hακ) hpCard
  -- Restrict `S` to functions whose range is an antichain, and map `g ↦ pfaRn g`.
  let S' := S.sep fun g ↦ ZFSet.pfaRn g ∈ antichainsM M pSet leSet
  have hRanDef : ModelDef M 2 fun xs ↦ (xs 1).val = ZFSet.pfaRn (xs 0).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h y
        rw [h, ZFSet.pfa_mem_ran_i]
        exact ⟨fun ⟨a, hay⟩ ↦ ⟨⟨a, pfa_pairL_mem htr (htr.mem_of_mem (xs 0).property hay)⟩, hay⟩,
          fun ⟨a, hay⟩ ↦ ⟨a.val, hay⟩⟩
      · intro h
        refine ZFSet.ext fun y ↦ ?_
        rw [ZFSet.pfa_mem_ran_i]
        constructor
        · intro hy
          obtain ⟨a, hay⟩ := (h ⟨y, htr.mem_of_mem (xs 1).property hy⟩).mp hy
          exact ⟨a.val, hay⟩
        · rintro ⟨a, hay⟩
          have hyM : y ∈ M := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hay)
          exact (h ⟨y, hyM⟩).mpr ⟨⟨a, pfa_pairL_mem htr (htr.mem_of_mem
              (xs 0).property hay)⟩, hay⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff
        (ModelDef.ex ((uDef_pairMem.toModelDef htr).relabel ![0, 1, 2]))
  have hS'M : S' ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h ↦ ⟨⟨ZFSet.pfaRn (xs 0).val, hzf.zfRan_mem (xs 0).property⟩, rfl, h⟩,
        fun ⟨A, hA, hmem⟩ ↦ hA ▸ hmem⟩) <|
      ModelDef.ex <| (hRanDef.relabel ![1, 0]).and
        (ModelDef.of_mem_const 0 ⟨antichainsM M pSet leSet, hAM⟩)).sep_mem
      htr hzf.satisfiesComprehension hSM
  let map := (S'.prod (antichainsM M pSet leSet)).sep fun w ↦
    ∃ g ∈ S', ∃ A ∈ antichainsM M pSet leSet, w = ZFSet.pair g A ∧ A = ZFSet.pfaRn g
  have hmapM : map ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨g, hg, A, hA, hw, hEq⟩
        exact ⟨⟨g, htr.mem_of_mem hS'M hg⟩, hg, ⟨A, htr.mem_of_mem hAM hA⟩, hA, hw, hEq⟩
      · rintro ⟨g, hg, A, hA, hw, hEq⟩
        exact ⟨g.val, hg, A.val, hA, hw, hEq⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨S', hS'M⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨antichainsM M pSet leSet, hAM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hRanDef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hS'M hAM)
  have hmapPair : ∀ g A, ZFSet.pair g A ∈ map ↔ g ∈ S' ∧ A = ZFSet.pfaRn g := fun g A ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hg, _⟩, g', _, A', _, hEq, hr⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hg, hr⟩
    · rintro ⟨hg, rfl⟩
      have hA : ZFSet.pfaRn g ∈ antichainsM M pSet leSet := (ZFSet.mem_sep.mp hg).2
      exact ⟨⟨hg, hA⟩, g, hg, _, hA, rfl, rfl⟩
  have hmapFunc : ZFSet.IsFunc S' (antichainsM M pSet leSet) map :=
    ⟨ZFSet.sep_subset, fun g hg ↦ ⟨ZFSet.pfaRn g, (hmapPair g _).mpr ⟨hg, rfl⟩,
      fun A hA ↦ ((hmapPair g A).mp hA).2⟩⟩
  have hmapSurj : ∀ A ∈ antichainsM M pSet leSet, ∃ g ∈ S', ZFSet.pair g A ∈ map := by
    intro A hA
    obtain ⟨hAM', hAanti⟩ := mem_antichainsM_iff.mp hA
    by_cases hne : ∃ a₀, a₀ ∈ A
    · obtain ⟨a₀, ha₀A⟩ := hne
      have ha₀p : a₀ ∈ pSet := hAanti.1 ha₀A
      have ha₀M : a₀ ∈ M := htr.mem_of_mem hAM' ha₀A
      obtain ⟨α, hακ, f, hfM, hfInj⟩ := hcc.2.2.2.2.2 A hAM' hAanti.1 fun p hp q hq hne' h ↦
        hAanti.2 p hp q hq hne' ⟨hAanti.1 hp, hAanti.1 hq, h⟩
      have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκM
      let g := (α.toZFSet.prod pSet).sep fun w ↦
        ∃ ξ ∈ α.toZFSet, ∃ a ∈ pSet, w = ZFSet.pair ξ a ∧
          (ZFSet.pair a ξ ∈ f ∨ ((∀ a' ∈ A, ZFSet.pair a' ξ ∉ f) ∧ a = a₀))
      have hgM : g ∈ M :=
        (ModelDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          constructor
          · rintro ⟨ξ, hξ, a, ha, hw, hcase⟩
            refine ⟨⟨ξ, htr.mem_of_mem hαM hξ⟩, hξ, ⟨a, htr.mem_of_mem hpSet ha⟩, ha, hw,
              hcase.imp id fun ⟨hno, ha0⟩ ↦ ⟨fun a' ha' ↦ hno a'.val ha', ha0⟩⟩
          · rintro ⟨ξ, hξ, a, ha, hw, hcase⟩
            refine ⟨ξ.val, hξ, a.val, ha, hw, hcase.imp id fun ⟨hno, ha0⟩ ↦
              ⟨fun a' ha' ↦ hno ⟨a', htr.mem_of_mem hAM' ha'⟩ ha', ha0⟩⟩) <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨α.toZFSet, hαM⟩).and <|
          ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
            (mDef_pairMem_const htr ⟨f, hfM⟩ 0 1).or <|
              (ModelDef.all ((ModelDef.of_mem_const 0 ⟨A, hAM'⟩).imp
                (mDef_pairMem_const htr ⟨f, hfM⟩ 0 2).not)).and
              (ModelDef.of_const_eq 0 ⟨a₀, ha₀M⟩)).sep_mem
          htr hzf.satisfiesComprehension (hrud.prod_mem hαM hpSet)
      have hgPair : ∀ ξ a, ZFSet.pair ξ a ∈ g ↔
          ξ ∈ α.toZFSet ∧ a ∈ pSet ∧
            (ZFSet.pair a ξ ∈ f ∨ ((∀ a' ∈ A, ZFSet.pair a' ξ ∉ f) ∧ a = a₀)) := fun ξ a ↦ by
        rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
        constructor
        · rintro ⟨⟨hξ, ha⟩, ξ', _, a', _, hEq, hc⟩
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
          exact ⟨hξ, ha, hc⟩
        · rintro ⟨hξ, ha, hc⟩
          exact ⟨⟨hξ, ha⟩, ξ, hξ, a, ha, rfl, hc⟩
      have hgFunc : ZFSet.IsFunc α.toZFSet pSet g := by
        refine ⟨ZFSet.sep_subset, fun ξ hξ ↦ ?_⟩
        by_cases hex : ∃ a ∈ A, ZFSet.pair a ξ ∈ f
        · obtain ⟨a, haA, haf⟩ := hex
          refine ⟨a, (hgPair ξ a).mpr ⟨hξ, hAanti.1 haA, .inl haf⟩, fun a' ha' ↦ ?_⟩
          rcases ((hgPair ξ a').mp ha').2.2 with ha'f | ⟨hno, _⟩
          · have ha'A : a' ∈ A := (ZFSet.pair_mem_prod.mp (hfInj.1.1 ha'f)).1
            exact hfInj.2 a' ha'A a haA ξ ha'f haf
          · exact (hno a haA haf).elim
        · push Not at hex
          refine ⟨a₀, (hgPair ξ a₀).mpr ⟨hξ, ha₀p, .inr ⟨hex, rfl⟩⟩, fun a' ha' ↦ ?_⟩
          rcases ((hgPair ξ a').mp ha').2.2 with ha'f | ⟨_, ha'0⟩
          · exact (hex a' (ZFSet.pair_mem_prod.mp (hfInj.1.1 ha'f)).1 ha'f).elim
          · exact ha'0
      have hgRan : ZFSet.pfaRn g = A := ZFSet.ext fun a ↦ by
        rw [ZFSet.pfa_mem_ran_i]
        constructor
        · rintro ⟨ξ, hξa⟩
          rcases ((hgPair ξ a).mp hξa).2.2 with haf | ⟨_, rfl⟩
          · exact (ZFSet.pair_mem_prod.mp (hfInj.1.1 haf)).1
          · exact ha₀A
        · intro haA
          obtain ⟨ξ, haξ, _⟩ := hfInj.1.2 a haA
          have hξα : ξ ∈ α.toZFSet := (ZFSet.pair_mem_prod.mp (hfInj.1.1 haξ)).2
          exact ⟨ξ, (hgPair ξ a).mpr ⟨hξα, hAanti.1 haA, .inl haξ⟩⟩
      have hgS : g ∈ S := ZFSet.mem_sUnion.mpr ⟨funcSpaceM M α.toZFSet pSet,
        (hFam_mem _).mpr ⟨α, hακ, rfl⟩, mem_funcSpaceM_iff.mpr ⟨hgFunc, hgM⟩⟩
      have hgS' : g ∈ S' := ZFSet.mem_sep.mpr ⟨hgS, hgRan ▸ hA⟩
      exact ⟨g, hgS', (hmapPair g A).mpr ⟨hgS', hgRan.symm⟩⟩
    · push Not at hne
      have hAeq : A = ∅ := ZFSet.ext fun z ↦
        ⟨fun h ↦ (hne z h).elim, fun h ↦ (ZFSet.notMem_empty z h).elim⟩
      subst hAeq
      have h0κ : (0 : Ordinal.{u}) < κ := Ordinal.omega0_pos.trans hκ.1
      have hempFunc : ZFSet.IsFunc (0 : Ordinal.{u}).toZFSet pSet ∅ := by
        rw [Ordinal.toZFSet_zero]
        exact ⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
      have hempS : (∅ : ZFSet.{u}) ∈ S := ZFSet.mem_sUnion.mpr
        ⟨funcSpaceM M (0 : Ordinal.{u}).toZFSet pSet, (hFam_mem _).mpr ⟨0, h0κ, rfl⟩,
          mem_funcSpaceM_iff.mpr ⟨hempFunc, hrud.1⟩⟩
      have hempRan : ZFSet.pfaRn ∅ = ∅ := ZFSet.ext fun z ↦ by
        rw [ZFSet.pfa_mem_ran_i]
        exact ⟨fun ⟨_, h⟩ ↦ (ZFSet.notMem_empty _ h).elim, fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
      have hempS' : (∅ : ZFSet.{u}) ∈ S' :=
        ZFSet.mem_sep.mpr ⟨hempS, by rw [hempRan]; exact hA⟩
      exact ⟨∅, hempS', (hmapPair ∅ ∅).mpr ⟨hempS', hempRan.symm⟩⟩
  exact (hM.modelCard_le_of_surjection hS'M hAM hmapM hmapFunc hmapSurj).trans
    ((hM.modelCard_le_of_subset hS'M hSM ZFSet.sep_subset).trans hSCard)

/-- For a supercompact cardinal `κ` in `M.IsZFCModel` and a `κ`-cc poset of `M`-cardinality `≤ κ`,
every generic extension `M[G]` satisfies `|P(ω)^{M[G]}|^{M[G]} ≤ κ`. -/
theorem IsZFCModel.cc_modelCard_powersetM_omega_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ)
    {pSet leSet one : ZFSet.{u}} (hcc : M.HasModelChainCondition pSet leSet one κ)
    (hpCard : M.modelCard pSet ≤ κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).modelCard
      ((M.genericExtension G).powersetM Ordinal.omega0.toZFSet) ≤ κ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hP := hcc.1; have hpSet := hcc.2.1; have hleSet := hcc.2.2.1; have hone := hcc.2.2.2.1
  have hMGzfc := genericExtension_isZFCModel hM hP hpSet hleSet hG
  have hMGzf := hMGzfc.isZFModel; have hMGtr := hMGzf.isTransitiveClass
  have hMGrud := hMGzf.isRudimentaryClosed
  have hωM : Ordinal.omega0.toZFSet ∈ M := hzf.pfa_omega0_mem
  have hωMG : Ordinal.omega0.toZFSet ∈ M.genericExtension G :=
    pfa_subset_genExt hzf hone hG hωM
  have hAM : antichainsM M pSet leSet ∈ M := hzf.antichainsM_mem hpSet hleSet
  let FS := funcSpaceM M Ordinal.omega0.toZFSet (antichainsM M pSet leSet)
  have hFSM : FS ∈ M := hzf.funcSpaceM_mem hωM hAM
  have hωCard : M.modelCard Ordinal.omega0.toZFSet < κ := by
    rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hM.isInnerModelCardinal_omega0]; exact hκ.1
  have hFSCard : M.modelCard FS ≤ κ :=
    hM.modelCard_funcSpaceM_le_of_isModelSupercompact hκ hωM hAM hωCard
      (hM.cc_modelCard_antichainsM_le hκ hcc hpCard)
  -- Build the nice-name assignment `psi : FS → Names` inside `M`.
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func hone hωM
  let Rnice : M → M → Prop := fun F σ ↦
    σ.val = niceSubName one Ordinal.omega0.toZFSet pSet F.val
  have hRniceDef : ModelDef M 2 fun xs ↦ Rnice (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [Rnice, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · intro h z
        rw [h, mem_niceSubName_iff]
        constructor
        · rintro ⟨x, hx, p, hp, hz, A, hxA, hpA⟩
          have hxM : x ∈ M := htr.mem_of_mem hωM hx
          have hcM : ZFSet.checkName one x ∈ M := hzf.pfa_check_mem hone hxM
          have hpM : p ∈ M := htr.mem_of_mem hpSet hp
          have hAM' : A ∈ M := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hxA)
          exact ⟨⟨x, hxM⟩, hx, ⟨ZFSet.checkName one x, hcM⟩, hcfval x hx, ⟨p, hpM⟩, hp, hz,
            ⟨A, hAM'⟩, hxA, hpA⟩
        · rintro ⟨x, hx, c, hxc, p, hp, hz, A, hxA, hpA⟩
          have hcEq : c.val = ZFSet.checkName one x.val :=
              hcfpf.2 x.val c.val _ hxc (hcfval x.val hx)
          exact ⟨x.val, hx, p.val, hp, hcEq ▸ hz, A.val, hxA, hpA⟩
      · intro h
        refine ZFSet.ext fun z ↦ ?_
        rw [mem_niceSubName_iff]
        constructor
        · intro hz
          obtain ⟨x, hx, c, hxc, p, hp, hzEq, A, hxA, hpA⟩ :=
            (h ⟨z, htr.mem_of_mem (xs 1).property hz⟩).mp hz
          have hcEq : c.val = ZFSet.checkName one x.val :=
              hcfpf.2 x.val c.val _ hxc (hcfval x.val hx)
          exact ⟨x.val, hx, p.val, hp, hcEq ▸ hzEq, A.val, hxA, hpA⟩
        · rintro ⟨x, hx, p, hp, rfl, A, hxA, hpA⟩
          have hxM : x ∈ M := htr.mem_of_mem hωM hx
          have hcM : ZFSet.checkName one x ∈ M := hzf.pfa_check_mem hone hxM
          have hpM : p ∈ M := htr.mem_of_mem hpSet hp
          have hAM' : A ∈ M := pfa_pairR_mem htr (htr.mem_of_mem (xs 0).property hxA)
          exact (h ⟨ZFSet.pair (ZFSet.checkName one x) p, hrud.pair_mem hcM hpM⟩).mpr
            ⟨⟨x, hxM⟩, hx, ⟨ZFSet.checkName one x, hcM⟩, hcfval x hx, ⟨p, hpM⟩, hp, rfl,
              ⟨A, hAM'⟩, hxA, hpA⟩) <|
      ModelDef.all <| (ModelDef.of_mem 0 2).iff <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hωM⟩).and <|
        ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
        ModelDef.ex <| ((uDef_pairMem.toModelDef htr).relabel ![3, 0, 5]).and (ModelDef.of_mem 1 0)
  have hRniceTot : ∀ F : M, F.val ∈ FS → ∃! σ : M, Rnice F σ := fun F _ ↦
    ⟨⟨niceSubName one Ordinal.omega0.toZFSet pSet F.val, hzf.niceSubName_mem hone hωM hpSet
        F.property⟩,
      rfl, fun σ hσ ↦ Subtype.ext hσ⟩
  obtain ⟨Names, hNamesM, hNamesIff⟩ :=
    hRniceDef.replacement hzf.satisfiesReplacement hFSM hRniceTot
  let psi := (FS.prod Names).sep fun w ↦
    ∃ F ∈ FS, ∃ σ ∈ Names, w = ZFSet.pair F σ ∧ σ = niceSubName one Ordinal.omega0.toZFSet pSet F
  have hpsiM : psi ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨F, hF, σ, hσ, hw, hEq⟩
        exact ⟨⟨F, htr.mem_of_mem hFSM hF⟩, hF, ⟨σ, htr.mem_of_mem hNamesM hσ⟩, hσ, hw, hEq⟩
      · rintro ⟨F, hF, σ, hσ, hw, hEq⟩
        exact ⟨F.val, hF, σ.val, hσ, hw, hEq⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨FS, hFSM⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Names, hNamesM⟩).and <|
      ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (hRniceDef.relabel ![1, 0])).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hFSM hNamesM)
  have hpsiPair : ∀ F σ, ZFSet.pair F σ ∈ psi ↔
      F ∈ FS ∧ σ = niceSubName one Ordinal.omega0.toZFSet pSet F := fun F σ ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hF, _⟩, F', _, σ', _, hEq, hr⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨hF, hr⟩
    · rintro ⟨hF, rfl⟩
      have hFM : F ∈ M := htr.mem_of_mem hFSM hF
      have hσN : niceSubName one Ordinal.omega0.toZFSet pSet F ∈ Names :=
        (hNamesIff _).mpr ⟨hzf.niceSubName_mem hone hωM hpSet hFM, ⟨F, hFM⟩, hF, rfl⟩
      exact ⟨⟨hF, hσN⟩, F, hF, _, hσN, rfl, rfl⟩
  -- Evaluate `Names` inside `M[G]` via `exists_nameVal_map`.
  obtain ⟨evName, hevNameM, hevSpec⟩ := hzf.exists_nameVal_map hone hNamesM
  let ev := ZFSet.nameVal G evName
  have hevMG : ev ∈ M.genericExtension G := ⟨evName, hevNameM, rfl⟩
  have hFSMG : FS ∈ M.genericExtension G := pfa_subset_genExt hzf hone hG hFSM
  have hNamesMG : Names ∈ M.genericExtension G := pfa_subset_genExt hzf hone hG hNamesM
  have hpsiMG : psi ∈ M.genericExtension G := pfa_subset_genExt hzf hone hG hpsiM
  let PW := (M.genericExtension G).powersetM Ordinal.omega0.toZFSet
  have hPWMG : PW ∈ M.genericExtension G := hMGzf.powersetM_mem hωMG
  let h := (FS.prod PW).sep fun w ↦
    ∃ F ∈ FS, ∃ Y ∈ PW, w = ZFSet.pair F Y ∧ ∃ σ ∈ Names,
      ZFSet.pair F σ ∈ psi ∧ ZFSet.pair σ Y ∈ ev
  have hhMG : h ∈ M.genericExtension G :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨F, hF, Y, hY, hw, σ, hσ, h1, h2⟩
        exact ⟨⟨F, hMGtr.mem_of_mem hFSMG hF⟩, hF, ⟨Y, hMGtr.mem_of_mem hPWMG hY⟩, hY, hw,
          ⟨σ, hMGtr.mem_of_mem hNamesMG hσ⟩, hσ, h1, h2⟩
      · rintro ⟨F, hF, Y, hY, hw, σ, hσ, h1, h2⟩
        exact ⟨F.val, hF, Y.val, hY, hw, σ.val, hσ, h1, h2⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨FS, hFSMG⟩).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨PW, hPWMG⟩).and <|
      ((uDef_isPair.toModelDef hMGtr).relabel ![1, 0, 2]).and <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨Names, hNamesMG⟩).and <|
        (mDef_pairMem_const hMGtr ⟨psi, hpsiMG⟩ 2 0).and
        (mDef_pairMem_const hMGtr ⟨ev, hevMG⟩ 0 1)).sep_mem
      hMGtr hMGzf.satisfiesComprehension (hMGrud.prod_mem hFSMG hPWMG)
  have hhPair : ∀ F Y, ZFSet.pair F Y ∈ h ↔
      F ∈ FS ∧ Y = ZFSet.nameVal G (niceSubName one Ordinal.omega0.toZFSet pSet F) := fun F Y ↦ by
    rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨hF, _⟩, F', _, Y', _, hEq, σ, _, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      have hσEq : σ = niceSubName one Ordinal.omega0.toZFSet pSet F := ((hpsiPair F σ).mp h1).2
      obtain ⟨σ', _, hEq'⟩ := (hevSpec G hG.2.1 _).mp h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq'
      exact ⟨hF, congrArg (ZFSet.nameVal G) hσEq⟩
    · rintro ⟨hF, rfl⟩
      have hFM : F ∈ M := htr.mem_of_mem hFSM hF
      let σ := niceSubName one Ordinal.omega0.toZFSet pSet F
      have hσM : σ ∈ M := hzf.niceSubName_mem hone hωM hpSet hFM
      have hσN : σ ∈ Names := (hNamesIff σ).mpr ⟨hσM, ⟨F, hFM⟩, hF, rfl⟩
      have hYsub : ZFSet.nameVal G σ ⊆ Ordinal.omega0.toZFSet := fun y hy ↦
        ((nameVal_niceSubName_iff hG.2.1 hG.1).mp hy).1
      have hYPW : ZFSet.nameVal G σ ∈ PW :=
        mem_powersetM_iff.mpr ⟨hYsub, ⟨σ, hσM, rfl⟩⟩
      exact ⟨⟨hF, hYPW⟩, F, hF, _, hYPW, rfl, σ, hσN, (hpsiPair F σ).mpr ⟨hF, rfl⟩,
        (hevSpec G hG.2.1 _).mpr ⟨σ, hσN, rfl⟩⟩
  have hhFunc : ZFSet.IsFunc FS PW h :=
    ⟨ZFSet.sep_subset, fun F hF ↦ ⟨ZFSet.nameVal G (niceSubName one Ordinal.omega0.toZFSet pSet F),
      (hhPair F _).mpr ⟨hF, rfl⟩, fun Y hY ↦ ((hhPair F Y).mp hY).2⟩⟩
  have hhSurj : ∀ Y ∈ PW, ∃ F ∈ FS, ZFSet.pair F Y ∈ h := fun Y hYPW ↦ by
    obtain ⟨hYsub, τ, hτM, rfl⟩ := mem_powersetM_iff.mp hYPW
    obtain ⟨F, hFFS, hFspec⟩ := hM.exists_niceSubName hP hpSet hleSet hωM hτM
    refine ⟨F, hFFS, (hhPair F _).mpr ⟨hFFS, ZFSet.ext fun y ↦ ?_⟩⟩
    rw [hFspec G hG y]
    exact ⟨fun hy ↦ ⟨hYsub hy, hy⟩, fun h' ↦ h'.2⟩
  have hle1 : (M.genericExtension G).modelCard PW ≤ (M.genericExtension G).modelCard FS :=
    hMGzfc.modelCard_le_of_surjection hFSMG hPWMG hhMG hhFunc hhSurj
  have hκM : κ.toZFSet ∈ M := hκ.2.1.1
  have hκMG : κ.toZFSet ∈ M.genericExtension G := pfa_subset_genExt hzf hone hG hκM
  obtain ⟨inj, hinjM, hinj⟩ := (hM.modelCard_le_iff_exists_injection hFSM hκM).mp
    (by simpa [hM.modelCard_toZFSet_of_isInnerModelCardinal hκ.2.1] using hFSCard)
  have hle2 : (M.genericExtension G).modelCard FS ≤ (M.genericExtension G).modelCard κ.toZFSet :=
    (hMGzfc.modelCard_le_iff_exists_injection hFSMG hκMG).mpr
      ⟨inj, pfa_subset_genExt hzf hone hG hinjM, hinj⟩
  exact hle1.trans (hle2.trans (hMGzfc.modelCard_toZFSet_le hκMG))

end NiceNameCounting

end ZFClass
