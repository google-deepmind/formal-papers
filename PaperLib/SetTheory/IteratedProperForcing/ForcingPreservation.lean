module

public import PaperLib.SetTheory.IteratedProperForcing.ModelWellOrder
import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.MostowskiCollapse

/-!
# Cardinal Preservation, Properness, and Forcing Preservation Theorems

Establishes the $\kappa$-cc covering lemma, cardinal and regularity preservation above $\kappa$,
and proper-forcing preservation of $(\omega_1)^M$, supplying the preservation components of
`ZFClass.cohen_fundamental_forcing`.

## Main declarations

- `ZFClass.IsZFModel.omega0_lt_modelOmegaOne`,
  `ZFClass.IsZFModel.isInnerModelCardinal_modelOmegaOne`,
  `ZFClass.IsZFCModel.isInnerModelRegularCardinal_modelOmegaOne`: uncountability, cardinality, and
  regularity of $(\omega_1)^M$ in transitive $\mathrm{ZF}$/$\mathrm{ZFC}$ models.
- `ZFClass.kappa_cc_covering`: $\kappa$-cc covering lemma bounding generic functions by small
  ground-model relations.
- `ZFClass.not_exists_cofinal_genericExtension_of_hasModelChainCondition`: a $\kappa$-cc forcing
  adds no cofinal map from $\gamma < \lambda$ into a regular cardinal $\lambda \ge \kappa$.
- `ZFClass.preserves_cardinals_and_regular_of_hasModelChainCondition_proof`: $\kappa$-cc forcing
  preserves cardinals and regular cardinals $\lambda \ge \kappa$.
- `ZFClass.preserves_modelOmegaOne_of_isModelProper_proof`: proper forcing preserves the
  regularity and value of $(\omega_1)^M$.
-/

public section

universe u

open FirstOrder FirstOrder.Language
open scoped Cardinal Ordinal

namespace ZFClass

section SyntacticForcingHelpers

private lemma realize_bdMem0 {M : ZFClass.{u}} {n : ℕ} (i j : Fin n) (v : Empty → M)
    (xs : Fin n → M) : (bdMem0 i j).Realize v xs ↔ (xs i).val ∈ (xs j).val := by
  change ((Term.var (Sum.inr i)).bdMem (Term.var (Sum.inr j))).Realize v xs ↔ _
  simp only [Term.realize_bdMem, Term.realize_var, Sum.elim_inr, relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private lemma exists_forces_singleVal {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one A B fdot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hAM : A ∈ M) (hBM : B ∈ M) (hfdotM : fdot ∈ M)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G fdot)) :
    ∃ p₀ ∈ G, ∀ r ∈ pSet, ZFSet.pair r p₀ ∈ leSet → ∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B,
      ZFSet.ForcesMem pSet leSet r (ZFSet.checkName one (ZFSet.pair a b₁)) fdot →
      ZFSet.ForcesMem pSet leSet r (ZFSet.checkName one (ZFSet.pair a b₂)) fdot →
      b₁ = b₂ := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let Bad : ZFSet.{u} := ((A.prod B).powerset.sep (· ∈ M)).sep fun u ↦
    ∃ a b₁ b₂ p₁ p₂ : M, a.val ∈ A ∧ b₁.val ∈ B ∧ b₂.val ∈ B ∧ b₁.val ≠ b₂.val ∧
      p₁.val = ZFSet.pair a.val b₁.val ∧ p₂.val = ZFSet.pair a.val b₂.val ∧ u = {p₁.val, p₂.val}
  have hBadM : Bad ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
      (IsDef.of_mem_const 4 ⟨A, hAM⟩).and <| (IsDef.of_mem_const 3 ⟨B, hBM⟩).and <|
      (IsDef.of_mem_const 2 ⟨B, hBM⟩).and <| (IsDef.of_eq 3 2).not.and <|
      ((zfDef_isPair.toIsDef hM).relabel ![4, 3, 1]).and <|
      ((zfDef_isPair.toIsDef hM).relabel ![4, 2, 0]).and <|
      ((zfDef_isUpair.toIsDef hM).relabel ![1, 0, 5])))))).sep_mem htr
    hM.satisfiesComprehension (hM.satisfiesPowerset _ (hrud.prod_mem hAM hBM))
  let φ : Language.set.BoundedFormula Empty 2 :=
    ((bdMem0 2 1).imp (((bdMem0 3 2).imp (bdMem0 3 0)).all.not)).all
  let τ : Fin 2 → M := ![⟨fdot, hfdotM⟩, ⟨ZFSet.checkName one Bad, hM.checkName_mem honeM hBadM⟩]
  have hreal : φ.Realize Empty.elim
      (fun i ↦ (⟨ZFSet.nameVal G (τ i).val, ⟨(τ i).val,
          (τ i).property, rfl⟩⟩ : M.genericExtension G)) := by
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_not, realize_bdMem0]
    intro u hu hall
    change u.val ∈ ZFSet.nameVal G (ZFSet.checkName one Bad) at hu
    rw [ZFSet.nameVal_checkName hG.2.1 Bad] at hu
    obtain ⟨_, a, b₁, b₂, p₁, p₂, ha, _, _, hne, hp₁, hp₂, huEq⟩ := ZFSet.mem_sep.mp hu
    have htrG := isTransitiveClass_genericExtension hM G
    have hp₁u : p₁.val ∈ u.val := huEq ▸ ZFSet.mem_insert _ _
    have hp₂u : p₂.val ∈ u.val := huEq ▸ ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl)
    have h1 : p₁.val ∈ ZFSet.nameVal G fdot := hall ⟨p₁.val, htrG.mem_of_mem u.property hp₁u⟩ hp₁u
    have h2 : p₂.val ∈ ZFSet.nameVal G fdot := hall ⟨p₂.val, htrG.mem_of_mem u.property hp₂u⟩ hp₂u
    exact hne ((hf.2 a.val ha).unique (hp₁ ▸ h1) (hp₂ ▸ h2))
  obtain ⟨p₀, hp₀G, hp₀F⟩ :=
    (forces_iff_realize_genericExtension hM hP hpM hleM honeM hG φ τ).mp hreal
  refine ⟨p₀, hp₀G, fun r hr hrp₀ a ha b₁ hb₁ b₂ hb₂ hfm₁ hfm₂ ↦ by_contra fun hne ↦ ?_⟩
  have haM := htr.mem_of_mem hAM ha; have hb₁M := htr.mem_of_mem hBM hb₁
  have hb₂M := htr.mem_of_mem hBM hb₂
  have hp₁M := hrud.pair_mem haM hb₁M; have hp₂M := hrud.pair_mem haM hb₂M
  let u : ZFSet.{u} := {ZFSet.pair a b₁, ZFSet.pair a b₂}
  have huM : u ∈ M := hrud.insert_mem hp₁M (hrud.insert_mem hp₂M hrud.empty_mem)
  have huBad : u ∈ Bad := ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun z hz ↦ by
    rcases ZFSet.mem_insert_iff.mp hz with rfl | hz
    · exact ZFSet.pair_mem_prod.mpr ⟨ha, hb₁⟩
    · rw [ZFSet.mem_singleton.mp hz]; exact ZFSet.pair_mem_prod.mpr ⟨ha, hb₂⟩, huM⟩,
    ⟨a, haM⟩, ⟨b₁, hb₁M⟩, ⟨b₂, hb₂M⟩, ⟨_, hp₁M⟩, ⟨_, hp₂M⟩, ha, hb₁, hb₂, hne, rfl, rfl, rfl⟩
  have hrF := hp₀F.mono hP hr hrp₀
  simp only [φ, forces_all, forces_imp, forces_not_iff, forces_bdMem0] at hrF
  have hnot := (hrF.2 ⟨ZFSet.checkName one u, hM.checkName_mem honeM huM⟩).2 r hr (hP.2.2.1 r hr)
    ((ZFSet.forcesMem_checkName_iff hP).mpr ⟨hr, huBad⟩)
  refine hnot.2 r hr (hP.2.2.1 r hr) ⟨hr, fun z ↦ ⟨hr, fun q hq hqr hzu ↦ ⟨hq, fun s hs hsq ↦ ?_⟩⟩⟩
  obtain ⟨t, ht, hts, π, _, hπ, _, hEq⟩ := hzu.2 s hs hsq
  obtain ⟨w, hwu, hpair⟩ := ZFSet.mem_checkName_iff.mp hπ
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
  have htr_le := hP.2.2.2.1 t ht q hq r hr (hP.2.2.2.1 t ht s hs q hq hts hsq) hqr
  have htfm : ZFSet.ForcesMem pSet leSet t z.val fdot := ZFSet.forcesMem_congr_left hP
    (by rcases ZFSet.mem_insert_iff.mp hwu with rfl | hw
        · exact hfm₁.mono hP ht htr_le
        · rw [ZFSet.mem_singleton.mp hw]; exact hfm₂.mono hP ht htr_le)
    (ZFSet.forcesEq_symm hEq)
  obtain ⟨v, hv, hvt, ρ, c, hρ, hvc, hEq2⟩ := htfm.2 t ht (hP.2.2.1 t ht)
  exact ⟨v, hv, hP.2.2.2.1 v hv t ht s hs hvt hts, ρ, c, hρ, hvc, hEq2⟩

private lemma exists_forces_totalOn {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one A B fdot : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hAM : A ∈ M) (hBM : B ∈ M) (hfdotM : fdot ∈ M)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G fdot)) :
    ∃ p₀ ∈ G, ∀ r ∈ pSet, ZFSet.pair r p₀ ∈ leSet → ∀ a ∈ A,
      ∃ d ∈ pSet, ZFSet.pair d r ∈ leSet ∧ ∃ b ∈ B,
        ZFSet.ForcesMem pSet leSet d (ZFSet.checkName one (ZFSet.pair a b)) fdot := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let Slices : ZFSet.{u} := ((A.prod B).powerset.sep (· ∈ M)).sep fun s ↦
    ∃ a : M, a.val ∈ A ∧ ∀ z : M, z.val ∈ s ↔ ∃ b : M, b.val ∈ B ∧ z.val = ZFSet.pair a.val b.val
  have hSlicesM : Slices ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex ((IsDef.of_mem_const 0 ⟨A, hAM⟩).and <|
      IsDef.all ((IsDef.of_mem 0 2).iff <| IsDef.ex ((IsDef.of_mem_const 0 ⟨B, hBM⟩).and
        ((zfDef_isPair.toIsDef hM).relabel ![2, 0, 1]))))).sep_mem htr
    hM.satisfiesComprehension (hM.satisfiesPowerset _ (hrud.prod_mem hAM hBM))
  let φ : Language.set.BoundedFormula Empty 2 :=
    ((bdMem0 2 1).imp ((bdMem0 3 2 ⊓ bdMem0 3 0).ex)).all
  let τ : Fin 2 → M := ![⟨fdot, hfdotM⟩,
    ⟨ZFSet.checkName one Slices, hM.checkName_mem honeM hSlicesM⟩]
  have hreal : φ.Realize Empty.elim
      (fun i ↦ (⟨ZFSet.nameVal G (τ i).val, ⟨(τ i).val,
          (τ i).property, rfl⟩⟩ : M.genericExtension G)) := by
    simp only [φ, BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, realize_bdMem0]
    intro s hs
    change s.val ∈ ZFSet.nameVal G (ZFSet.checkName one Slices) at hs
    rw [ZFSet.nameVal_checkName hG.2.1 Slices] at hs
    obtain ⟨_, a, ha, hsDef⟩ := ZFSet.mem_sep.mp hs
    obtain ⟨b, hab, _⟩ := hf.2 a.val ha
    have hbB := (ZFSet.pair_mem_prod.mp (hf.1 hab)).2
    have hps : ZFSet.pair a.val b ∈ s.val :=
      (hsDef ⟨_, hrud.pair_mem a.property (htr.mem_of_mem hBM hbB)⟩).mpr
        ⟨⟨b, htr.mem_of_mem hBM hbB⟩, hbB, rfl⟩
    exact ⟨⟨ZFSet.pair a.val b,
        (isTransitiveClass_genericExtension hM G).mem_of_mem s.property hps⟩,
      hps, hab⟩
  obtain ⟨p₀, hp₀G, hp₀F⟩ :=
    (forces_iff_realize_genericExtension hM hP hpM hleM honeM hG φ τ).mp hreal
  refine ⟨p₀, hp₀G, fun r hr hrp₀ a ha ↦ ?_⟩
  have haM := htr.mem_of_mem hAM ha
  let s : ZFSet.{u} := ({a} : ZFSet.{u}).prod B
  have hsM : s ∈ M := hrud.prod_mem (hrud.insert_mem haM hrud.empty_mem) hBM
  have hsSlices : s ∈ Slices := ZFSet.mem_sep.mpr ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr
    fun z hz ↦ let ⟨u, hu, b, hb, e⟩ := ZFSet.mem_prod.mp hz
      e ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mp hu ▸ ha, hb⟩, hsM⟩, ⟨a, haM⟩, ha,
    fun z ↦ ⟨fun hz ↦ let ⟨u, hu, b, hb, e⟩ := ZFSet.mem_prod.mp hz
        ⟨⟨b, htr.mem_of_mem hBM hb⟩, hb, e.trans (by rw [ZFSet.mem_singleton.mp hu])⟩,
      fun ⟨b, hb, e⟩ ↦ e ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hb⟩⟩⟩
  have hrF := hp₀F.mono hP hr hrp₀
  rw [show φ = ((bdMem0 2 1).imp ((bdMem0 3 2 ⊓ bdMem0 3 0).ex)).all from rfl, forces_all] at hrF
  have hspec := hrF.2 ⟨ZFSet.checkName one s, hM.checkName_mem honeM hsM⟩
  rw [forces_imp] at hspec
  have hex := hspec.2 r hr (hP.2.2.1 r hr) ((ZFSet.forcesMem_checkName_iff hP).mpr ⟨hr, hsSlices⟩)
  rw [forces_ex_iff] at hex
  obtain ⟨r₁, hr₁, hr₁r, qdot, hqF⟩ := hex.2 r hr (hP.2.2.1 r hr)
  rw [forces_inf_iff hP, forces_bdMem0, forces_bdMem0] at hqF
  obtain ⟨d, hd, hdr₁, π, _, hπ, _, hEq⟩ := hqF.1.2 r₁ hr₁ (hP.2.2.1 r₁ hr₁)
  obtain ⟨q, hqs, hpair⟩ := ZFSet.mem_checkName_iff.mp hπ
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
  obtain ⟨u, hu, b, hb, rfl⟩ := ZFSet.mem_prod.mp hqs
  rw [ZFSet.mem_singleton.mp hu] at hEq
  exact ⟨d, hd, hP.2.2.2.1 d hd r₁ hr₁ r hr hdr₁ hr₁r, b, hb,
    ZFSet.forcesMem_congr_left hP (hqF.2.mono hP hd hdr₁) hEq⟩

private lemma isDef_forcesMem_checkName_pair {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one fdot : ZFSet.{u}} (hpM : pSet ∈ M) (hleM : leSet ∈ M)
    (honeM : one ∈ M) (hfdotM : fdot ∈ M) :
    IsDef M 3 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 2).val
      (ZFSet.checkName one (ZFSet.pair (xs 0).val (xs 1).val)) fdot) := by
  let hrud := hM.isRudimentaryClosed
  have hdPair := zfDef_isPair.toIsDef hM
  have hdCheck := (hM.checkName_mem_and_def honeM).2
  have hdFM : IsDef M 2 (fun xs ↦ ZFSet.ForcesMem pSet leSet (xs 0).val (xs 1).val fdot) :=
    ((((((zfDef_forcesMem.toIsDef hM).fix ⟨pSet, hpM⟩).fix ⟨leSet, hleM⟩).relabel
      ![1, 2, 0]).fix ⟨fdot, hfdotM⟩).congr fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val])
  exact IsDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).property (xs 1).property⟩,
        ⟨_, hM.checkName_mem honeM (hrud.pair_mem (xs 0).property (xs 1).property)⟩, rfl, rfl, h⟩,
      fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [h2, h1] at h3; exact h3⟩) <|
    IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![2, 3, 1]).and <|
      (hdCheck.relabel ![1, 0]).and <|
      (hdFM.relabel ![4, 0]))

private lemma exists_bound_of_isZFInjection_lt_regular {M : ZFClass.{u}} (hM : M.IsZFModel)
    {lam α : Ordinal.{u}} (hreg : M.IsInnerModelRegularCardinal lam) (hαlam : α < lam)
    {Y e : ZFSet.{u}} (hYM : Y ∈ M) (hYsub : Y ⊆ lam.toZFSet)
    (heM : e ∈ M) (he : ZFSet.IsZFInjection Y α.toZFSet e) :
    ∃ b ∈ lam.toZFSet, ∀ y ∈ Y, y ∈ b := by
  have hαM := hM.toZFSet_mem_of_le hreg.2.1.1 hαlam.le
  obtain ⟨τ, hτle, hτM, k, hkM, hk⟩ :=
    PaperLib.ZFClass.IsZFModel.exists_ord_relIso_eps hM hYM hYsub
  have hτlt : τ < lam := lt_of_le_of_ne hτle fun hEq ↦
    PaperLib.ZFClass.IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal
      hM hreg.2.1 hαlam
      ⟨zfComp lam.toZFSet α.toZFSet k e,
        hM.zfComp_mem (hEq ▸ hτM) hYM hαM hkM heM (hEq ▸ hk.2.1.1),
        zfComp_isZFInjection (hEq ▸ hk.isZFBijection.isZFInjection) he⟩
  have hkFunc : ZFSet.IsFunc τ.toZFSet lam.toZFSet k :=
    ⟨fun p hp ↦ let ⟨u, hu, v, hv, hpEq⟩ := ZFSet.mem_prod.mp (hk.2.1.1 hp)
      hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hYsub hv⟩, hk.2.1.2⟩
  have hnotCof : ¬ ∀ b ∈ lam.toZFSet, ∃ t ∈ τ.toZFSet, ∃ c ∈ lam.toZFSet,
      ZFSet.pair t c ∈ k ∧ (b = c ∨ b ∈ c) :=
    fun hcof ↦ hreg.2.2 τ hτlt ⟨k, hkM, hkFunc, hcof⟩
  push Not at hnotCof
  obtain ⟨b, hb, hbound⟩ := hnotCof
  refine ⟨b, hb, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hty⟩ := hk.isZFBijection.2.2 y hy
  have hnot := hbound t ht y (hYsub hy) hty
  obtain ⟨δ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  obtain ⟨γ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hYsub hy)
  rcases lt_trichotomy γ δ with hlt | rfl | hgt
  · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
  · exact (hnot.1 rfl).elim
  · exact (hnot.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)).elim

end SyntacticForcingHelpers

section ChainConditionPreservation

/-- **$\kappa$-cc Covering Lemma**: if `P` has the $\kappa$-chain condition in `M` and `fdot`
names a function `A → B` in `M[G]`, then there is a ground-model relation `Cov ⊆ A × B` in `M`
containing the graph of `val_G fdot` whose fiber over each `a ∈ A` injects in `M` into some
ordinal `α < κ`. -/
theorem kappa_cc_covering {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} {κ : Ordinal.{u}}
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    {A B fdot : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfdotM : fdot ∈ M)
    (hf : ZFSet.IsFunc A B (ZFSet.nameVal G fdot)) :
    ∃ Cov ∈ M, Cov ⊆ A.prod B ∧
      (∀ a ∈ A, ∀ b, ZFSet.pair a b ∈ ZFSet.nameVal G fdot → ZFSet.pair a b ∈ Cov) ∧
      ∀ a ∈ A, ∃ α < κ, ∃ e ∈ M,
        ZFSet.IsZFInjection (B.sep fun b ↦ ZFSet.pair a b ∈ Cov) α.toZFSet e := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hP := hcc.1
  have hpM := hcc.2.1
  have hleM := hcc.2.2.1
  have honeM := hcc.2.2.2.1
  obtain ⟨p₀, hp₀G, hp₀SV⟩ :=
    exists_forces_singleVal hZF hP hpM hleM honeM hG hAM hBM hfdotM hf
  have hp₀p : p₀ ∈ pSet := hG.1 p₀ hp₀G
  have hp₀M : p₀ ∈ M := htr.mem_of_mem hpM hp₀p
  have hdFM := isDef_forcesMem_checkName_pair hZF hpM hleM honeM hfdotM
  have hdPair := zfDef_isPair.toIsDef hZF
  let Cov : ZFSet.{u} := (A.prod B).sep fun q ↦
    ∃ a b p : M, q = ZFSet.pair a.val b.val ∧ a.val ∈ A ∧ b.val ∈ B ∧ p.val ∈ pSet ∧
      ZFSet.pair p.val p₀ ∈ leSet ∧
      ZFSet.ForcesMem pSet leSet p.val (ZFSet.checkName one (ZFSet.pair a.val b.val)) fdot
  have hCovM : Cov ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex (IsDef.ex <|
      (hdPair.relabel ![2, 1, 3]).and <|
      (IsDef.of_mem_const 2 ⟨A, hAM⟩).and <|
      (IsDef.of_mem_const 1 ⟨B, hBM⟩).and <|
      (IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
      ((isDef_pairMem_fixedRight hZF ⟨leSet, hleM⟩ ⟨p₀, hp₀M⟩).relabel ![0]).and <|
      (hdFM.relabel ![2, 1, 0])))).sep_mem htr hcomp (hrud.prod_mem hAM hBM)
  have hCov_iff : ∀ a b, ZFSet.pair a b ∈ Cov ↔ a ∈ A ∧ b ∈ B ∧
      ∃ p ∈ pSet, ZFSet.pair p p₀ ∈ leSet ∧
        ZFSet.ForcesMem pSet leSet p (ZFSet.checkName one (ZFSet.pair a b)) fdot := fun a b ↦ by
    simp only [Cov, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨ha, hb⟩, a', b', p, hEq, _, _, hp, hpp₀, hfm⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
      exact ⟨ha, hb, p.val, hp, hpp₀, hfm⟩
    · rintro ⟨ha, hb, p, hp, hpp₀, hfm⟩
      exact ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hAM ha⟩, ⟨b, htr.mem_of_mem hBM hb⟩,
        ⟨p, htr.mem_of_mem hpM hp⟩, rfl, ha, hb, hp, hpp₀, hfm⟩
  refine ⟨Cov, hCovM, ZFSet.sep_subset, fun a ha b hab ↦ ?_, fun a ha ↦ ?_⟩
  · have hb := (ZFSet.pair_mem_prod.mp (hf.1 hab)).2
    have hpairM := hrud.pair_mem (htr.mem_of_mem hAM ha) (htr.mem_of_mem hBM hb)
    obtain ⟨p₁, hp₁G, hp₁F⟩ := (truth_forcesMem hZF hP hpM hleM hG
      (hZF.checkName_mem honeM hpairM) hfdotM).mp
      (by simpa [ZFSet.nameVal_checkName hG.2.1] using hab)
    obtain ⟨p, hpG, hpp₁, hpp₀⟩ := hG.2.2.2.1 p₁ hp₁G p₀ hp₀G
    have hpp := hG.1 p hpG
    exact (hCov_iff a b).mpr ⟨ha, hb, p, hpp, hpp₀, hp₁F.mono hP hpp hpp₁⟩
  · have haM := htr.mem_of_mem hAM ha
    let Ca : ZFSet.{u} := B.sep fun b ↦ ZFSet.pair a b ∈ Cov
    have hCaM : Ca ∈ M := ((isDef_pairMem_const hZF ⟨Cov, hCovM⟩ 0 1).fix ⟨a, haM⟩).sep_mem
      htr hcomp hBM
    let R : ZFSet.{u} → ZFSet.{u} → Prop := fun b p ↦ p ∈ pSet ∧ ZFSet.pair p p₀ ∈ leSet ∧
      ZFSet.ForcesMem pSet leSet p (ZFSet.checkName one (ZFSet.pair a b)) fdot
    have hdR : IsDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val) :=
      IsDef.congr (fun _ ↦ by
        simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      (IsDef.of_mem_const 1 ⟨pSet, hpM⟩).and <|
      ((isDef_pairMem_fixedRight hZF ⟨leSet, hleM⟩ ⟨p₀, hp₀M⟩).relabel ![1]).and <|
      (hdFM.fix ⟨a, haM⟩)
    obtain ⟨g, hgM, hgFunc, hgR⟩ := hM.exists_isFunc_of_isDef_rel hCaM hpM hdR fun b hb ↦
      let ⟨_, _, p, hp, hpp₀, hfm⟩ := (hCov_iff a b).mp (ZFSet.mem_sep.mp hb).2
      ⟨p, hp, hp, hpp₀, hfm⟩
    have hgCompat : ∀ b₁ p₁ b₂ p₂, ZFSet.pair b₁ p₁ ∈ g → ZFSet.pair b₂ p₂ ∈ g →
        (∃ r ∈ pSet, ZFSet.pair r p₁ ∈ leSet ∧ ZFSet.pair r p₂ ∈ leSet) → b₁ = b₂ := by
      rintro b₁ p₁ b₂ p₂ h1 h2 ⟨r, hr, hr1, hr2⟩
      obtain ⟨hp₁, hp₁p₀, hfm₁⟩ := hgR b₁ p₁ h1
      obtain ⟨_, _, hfm₂⟩ := hgR b₂ p₂ h2
      have hb₁ := (ZFSet.pair_mem_prod.mp (hgFunc.1 h1)).1
      have hb₂ := (ZFSet.pair_mem_prod.mp (hgFunc.1 h2)).1
      have hrp₀ := hP.2.2.2.1 r hr p₁ hp₁ p₀ hp₀p hr1 hp₁p₀
      exact hp₀SV r hr hrp₀ a ha _ (ZFSet.mem_sep.mp hb₁).1 _ (ZFSet.mem_sep.mp hb₂).1
        (hfm₁.mono hP hr hr1) (hfm₂.mono hP hr hr2)
    let Anti : ZFSet.{u} := pSet.sep fun p ↦ ∃ b ∈ Ca, ZFSet.pair b p ∈ g
    have hAntiM : Anti ∈ M := (IsDef.ex_mem (P := fun b xs ↦ ZFSet.pair b (xs 0).val ∈ g)
      htr ⟨Ca, hCaM⟩ ((isDef_pairMem_const hZF ⟨g, hgM⟩ 0 1).congr fun _ ↦ by
        simp only [Function.comp_apply, Fin.succ_zero_eq_one])).sep_mem
      htr hcomp hpM
    have hAnti : ∀ p₁ ∈ Anti, ∀ p₂ ∈ Anti, p₁ ≠ p₂ →
        ¬ ∃ r ∈ pSet, ZFSet.pair r p₁ ∈ leSet ∧ ZFSet.pair r p₂ ∈ leSet := by
      intro p₁ hp₁ p₂ hp₂ hne hcompat
      obtain ⟨_, b₁, hb₁, h1⟩ := ZFSet.mem_sep.mp hp₁
      obtain ⟨_, b₂, _, h2⟩ := ZFSet.mem_sep.mp hp₂
      have hbEq := hgCompat b₁ p₁ b₂ p₂ h1 h2 hcompat
      exact hne ((hgFunc.2 b₁ hb₁).unique h1 (hbEq ▸ h2))
    obtain ⟨α, hακ, e₀, he₀M, he₀⟩ := hcc.2.2.2.2.2 Anti hAntiM ZFSet.sep_subset hAnti
    have hgInj : ZFSet.IsZFInjection Ca Anti g :=
      ⟨⟨fun q hq ↦ let ⟨b, hb, p, hp, hEq⟩ := ZFSet.mem_prod.mp (hgFunc.1 hq)
          hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hb, ZFSet.mem_sep.mpr ⟨hp, b, hb, hEq ▸ hq⟩⟩,
        hgFunc.2⟩, fun b₁ _ b₂ _ p h1 h2 ↦
        let hp := (ZFSet.pair_mem_prod.mp (hgFunc.1 h1)).2
        hgCompat b₁ p b₂ p h1 h2 ⟨p, hp, hP.2.2.1 p hp, hP.2.2.1 p hp⟩⟩
    exact ⟨α, hακ, zfComp Ca α.toZFSet g e₀,
      hZF.zfComp_mem hCaM hAntiM (hZF.toZFSet_mem_of_le hcc.2.2.2.2.1.1 hακ.le)
        hgM he₀M hgInj.1.1,
      zfComp_isZFInjection hgInj he₀⟩

/-- If `P` has the $\kappa$-chain condition in `M`, then `M[G]` contains no cofinal function from
an ordinal `γ < lam` into a regular cardinal `lam ≥ κ` of `M`. -/
theorem not_exists_cofinal_genericExtension_of_hasModelChainCondition {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}} {κ lam : Ordinal.{u}}
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G)
    (hκlam : κ ≤ lam) (hreg : M.IsInnerModelRegularCardinal lam)
    {γ : Ordinal.{u}} (hγlam : γ < lam) :
    ¬ ∃ f ∈ M.genericExtension G, ZFSet.IsFunc γ.toZFSet lam.toZFSet f ∧
      ∀ b ∈ lam.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ lam.toZFSet,
        ZFSet.pair a c ∈ f ∧ (b = c ∨ b ∈ c) := by
  rintro ⟨f, hfN, hff, hcof⟩
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  obtain ⟨fdot, hfdotM, rfl⟩ := mem_genericExtension_iff.mp hfN
  have hlamM := hreg.2.1.1
  have hγM := hZF.toZFSet_mem_of_le hlamM hγlam.le
  obtain ⟨Cov, hCovM, _, hCovMem, hCovInj⟩ :=
    kappa_cc_covering hM hcc hG hγM hlamM hfdotM hff
  let cover : ZFSet.{u} → ZFSet.{u} := fun a ↦ lam.toZFSet.sep fun b ↦ ZFSet.pair a b ∈ Cov
  have hsup_mem : ∀ a ∈ γ.toZFSet, (cover a).sUnion ∈ lam.toZFSet := fun a ha ↦ by
    have haM := htr.mem_of_mem hγM ha
    have hcovM : cover a ∈ M := ((isDef_pairMem_const hZF ⟨Cov, hCovM⟩ 0 1).fix ⟨a, haM⟩).sep_mem
      htr hZF.satisfiesComprehension hlamM
    obtain ⟨α, hακ, e, heM, he⟩ := hCovInj a ha
    obtain ⟨b, hb, hbound⟩ := exists_bound_of_isZFInjection_lt_regular hZF hreg
      (hακ.trans_le hκlam) hcovM ZFSet.sep_subset heM he
    have hbOrd := (ZFSet.isOrdinal_toZFSet lam).mem hb
    have hsub : (cover a).sUnion ⊆ b := fun z hz ↦ by
      obtain ⟨c, hc, hzc⟩ := ZFSet.mem_sUnion.mp hz
      exact hbOrd.isTransitive.mem_trans hzc (hbound c hc)
    have huOrd : (cover a).sUnion.IsOrdinal :=
      ZFSet.isOrdinal_sUnion fun c hc ↦ (ZFSet.isOrdinal_toZFSet lam).mem (ZFSet.mem_sep.mp hc).1
    have hle : (cover a).sUnion.rank ≤ b.rank :=
      ZFSet.rank_le_iff.mpr fun w hw ↦ ZFSet.rank_lt_of_mem (hsub hw)
    have hlt : (cover a).sUnion.rank < lam :=
      hle.trans_lt (by simpa using ZFSet.rank_lt_of_mem hb)
    exact huOrd.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt
  have hcovU : ∀ a : M, (cover a.val).sUnion ∈ M := fun a ↦
    hrud.sUnion_mem (((isDef_pairMem_const hZF ⟨Cov, hCovM⟩ 0 1).fix a).sep_mem
      htr hZF.satisfiesComprehension hlamM)
  have hdefU : IsDef M 2 (fun xs ↦ (xs 0).val = (cover (xs 1).val).sUnion) :=
    (htr.isDef_eq_of_mem_iff (f := fun ps : Fin 1 → M ↦ (cover (ps 0).val).sUnion)
      (fun ps ↦ hcovU (ps 0))
      (Q := fun ps z ↦ ∃ c ∈ lam.toZFSet, ZFSet.pair (ps 0).val c ∈ Cov ∧ z ∈ c)
      (IsDef.ex_mem (P :=
          fun c ys ↦ ZFSet.pair (ys 1).val c ∈ Cov ∧ (ys 0).val ∈ c) htr ⟨_, hlamM⟩ <|
        ((isDef_pairMem_const hZF ⟨Cov, hCovM⟩ 2 0).and (IsDef.of_mem 1 0)).congr fun _ ↦ by
          simp only [Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two])
      fun ps z ↦ by simp only [cover, ZFSet.mem_sUnion, ZFSet.mem_sep, and_assoc]).congr
      fun _ ↦ by simp only [Function.comp_apply, Fin.succ_zero_eq_one]
  let g : ZFSet.{u} := (γ.toZFSet.prod lam.toZFSet).sep fun q ↦
    ∃ a u : M, a.val ∈ γ.toZFSet ∧ u.val = (cover a.val).sUnion ∧ q = ZFSet.pair a.val u.val
  have hgM : g ∈ M := (IsDef.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsDef.ex (IsDef.ex <|
      (IsDef.of_mem_const 1 ⟨_, hγM⟩).and <|
      (hdefU.relabel ![0, 1]).and <|
      ((zfDef_isPair.toIsDef hZF).relabel ![1, 0, 2]))).sep_mem htr hZF.satisfiesComprehension
    (hrud.prod_mem hγM hlamM)
  have hgFunc : ZFSet.IsFunc γ.toZFSet lam.toZFSet g :=
    ⟨ZFSet.sep_subset, fun a ha ↦ by
      have haM := htr.mem_of_mem hγM ha; have huL := hsup_mem a ha
      refine ⟨(cover a).sUnion, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, huL⟩,
        ⟨a, haM⟩, ⟨_, htr.mem_of_mem hlamM huL⟩, ha, rfl, rfl⟩, fun u hu ↦ ?_⟩
      obtain ⟨_, a', u', _, hu', hpEq⟩ := ZFSet.mem_sep.mp hu
      obtain ⟨haEq, huEq⟩ := ZFSet.pair_injective hpEq; rw [huEq, hu', haEq]⟩
  refine hreg.2.2 γ hγlam ⟨g, hgM, hgFunc, fun b hb ↦ ?_⟩
  obtain ⟨β, hβlam, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  have hβ1 : β + 1 < lam :=
    (PaperLib.ZFClass.IsZFModel.isSuccLimit_of_isInnerModelCardinal
      hZF hreg.1 hreg.2.1).succ_lt hβlam
  obtain ⟨a, ha, c, hc, hac, hbc⟩ := hcof (β + 1).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1)
  have hbc' : β.toZFSet ∈ c := by
    have hlt : β.toZFSet ∈ (β + 1).toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one β)
    rcases hbc with rfl | hmem
    · exact hlt
    · exact ((ZFSet.isOrdinal_toZFSet lam).mem hc).isTransitive.mem_trans hlt hmem
  have huL := hsup_mem a ha
  refine ⟨a, ha, (cover a).sUnion, huL, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, huL⟩,
    ⟨a, htr.mem_of_mem hγM ha⟩, ⟨_, htr.mem_of_mem hlamM huL⟩, ha, rfl, rfl⟩,
    Or.inr (ZFSet.mem_sUnion.mpr ⟨c, ZFSet.mem_sep.mpr ⟨hc, hCovMem a ha c hac⟩, hbc'⟩)⟩

/-- If `P` has the $\kappa$-chain condition in `M` for a regular cardinal `κ` of `M`, then the
generic extension `M[G]` preserves all cardinals and regular cardinals `lam ≥ κ` of `M`. -/
theorem preserves_cardinals_and_regular_of_hasModelChainCondition_proof {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}} {κ : Ordinal.{u}}
    (hregκ : M.IsInnerModelRegularCardinal κ)
    (hcc : M.HasModelChainCondition pSet leSet one κ)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
      (M.genericExtension G).IsInnerModelCardinal lam) ∧
    (∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelRegularCardinal lam →
      (M.genericExtension G).IsInnerModelRegularCardinal lam) := by
  let hZF := hM.isZFModel
  let hrud := hZF.isRudimentaryClosed
  have honeM := hcc.2.2.2.1
  have hκM := hcc.2.2.2.2.1.1
  have hcard : ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
      (M.genericExtension G).IsInnerModelCardinal lam := fun lam hκlam hlam ↦ by
    refine ⟨subset_genericExtension hZF honeM hG hlam.1, fun β hβlam ⟨f, hfN, hf⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hκlam with rfl | hκlt
    · exact not_exists_cofinal_genericExtension_of_hasModelChainCondition hM hcc hG le_rfl hregκ
        hβlam ⟨f, hfN, hf.1, fun b hb ↦ let ⟨a, ha, hab⟩ := hf.2.2 b hb
          ⟨a, ha, b, hb, hab, Or.inl rfl⟩⟩
    · obtain ⟨fdot, hfdotM, rfl⟩ := mem_genericExtension_iff.mp hfN
      have hlamM := hlam.1
      have hβM := hZF.toZFSet_mem_of_le hlamM hβlam.le
      obtain ⟨Cov, hCovM, _, hCovMem, hCovInj⟩ :=
        kappa_cc_covering hM hcc hG hβM hlamM hfdotM hf.1
      obtain ⟨Φ, hΦM, hΦ⟩ :=
        PaperLib.ZFClass.IsZFCModel.exists_isZFInjection_of_cov hM hβM hlamM hκM hCovM
          (fun y hy ↦ let ⟨a, ha, hay⟩ := hf.2.2 y hy; ⟨a, ha, hCovMem a ha y hay⟩)
          (fun a ha ↦ let ⟨α, hακ, e, heM, he⟩ := hCovInj a ha
            ⟨e, heM, ⟨fun p hp ↦ let ⟨u, hu, v, hv, hEq⟩ := ZFSet.mem_prod.mp (he.1.1 hp)
              let ⟨ξ, hξ, hvEq⟩ := Ordinal.mem_toZFSet_iff.mp hv
              hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hvEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
                (hξ.trans hακ)⟩, he.1.2⟩, he.2⟩)
      let δ : Ordinal.{u} := max β κ
      have hδlam : δ < lam := max_lt hβlam hκlt
      have hδM := hZF.toZFSet_mem_of_le hlamM hδlam.le
      obtain ⟨θ, hθδ, hθC, g, hgM, hg⟩ :=
        PaperLib.ZFClass.IsZFModel.exists_isInnerModelCardinal_bij hZF hδM
      have hθM := hθC.1
      have hθom : Ordinal.omega0 ≤ θ :=
        omega0_le_of_isZFBijection (hregκ.1.trans (le_max_right β κ)) hg
      obtain ⟨π, hπM, hπ⟩ :=
        PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self hZF hθom hθC
      have hginvM := hZF.zfInv_mem hθM hδM hgM
      have hginv := (zfInv_isZFBijection hg).isZFInjection
      obtain ⟨ψ₀, hψ₀M, hψ₀⟩ := PaperLib.ZFClass.IsZFModel.zfProdInj_of_injs
        hZF hδM hδM hθM hginvM hginvM hπM hginv hginv hπ
      have hQsub : β.toZFSet.prod κ.toZFSet ⊆ δ.toZFSet.prod δ.toZFSet := fun q hq ↦
        let ⟨a, ha, v, hv, e⟩ := ZFSet.mem_prod.mp hq
        let ⟨ξ₁, hξ₁, e₁⟩ := Ordinal.mem_toZFSet_iff.mp ha
        let ⟨ξ₂, hξ₂, e₂⟩ := Ordinal.mem_toZFSet_iff.mp hv
        e ▸ ZFSet.pair_mem_prod.mpr
          ⟨e₁ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ₁.trans_le (le_max_left β κ)),
           e₂ ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ₂.trans_le (le_max_right β κ))⟩
      obtain ⟨ψ, hψM, hψ⟩ := PaperLib.ZFClass.IsZFModel.zfInj_restrict
        hZF (hrud.prod_mem hβM hκM) hθM hψ₀M hQsub hψ₀
      exact PaperLib.ZFClass.IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal
        hZF hlam (hθδ.trans_lt hδlam)
        ⟨zfComp lam.toZFSet θ.toZFSet Φ ψ,
          hZF.zfComp_mem hlamM (hrud.prod_mem hβM hκM) hθM hΦM hψM hΦ.1.1,
          zfComp_isZFInjection hΦ hψ⟩
  exact ⟨hcard, fun lam hκlam hregLam ↦ ⟨hregLam.1, hcard lam hκlam hregLam.2.1, fun γ hγlam ↦
    not_exists_cofinal_genericExtension_of_hasModelChainCondition hM hcc hG hκlam hregLam hγlam⟩⟩

end ChainConditionPreservation

section ProperPreservation

/-- In any transitive $\mathrm{ZF}$ model `M`, `M.modelOmegaOne` strictly exceeds `ω`. -/
theorem IsZFModel.omega0_lt_modelOmegaOne {M : ZFClass.{u}} (hM : M.IsZFModel) :
    Ordinal.omega0 < M.modelOmegaOne :=
  PaperLib.ZFClass.IsZFModel.omega0_lt_innerModelOrdSucc_omega0 hM

/-- In any transitive $\mathrm{ZF}$ model `M`, `M.modelOmegaOne` is an inner-model cardinal of
`M`. -/
theorem IsZFModel.isInnerModelCardinal_modelOmegaOne {M : ZFClass.{u}} (hM : M.IsZFModel) :
    M.IsInnerModelCardinal M.modelOmegaOne :=
  PaperLib.ZFClass.IsZFModel.isInnerModelCardinal_innerModelOrdSucc_omega0 hM

/-- In any transitive $\mathrm{ZFC}$ model `M`, `M.modelOmegaOne` is a regular cardinal of
`M`. -/
theorem IsZFCModel.isInnerModelRegularCardinal_modelOmegaOne {M : ZFClass.{u}}
    (hM : M.IsZFCModel) : M.IsInnerModelRegularCardinal M.modelOmegaOne :=
  PaperLib.ZFClass.IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc_omega0 hM

/-- Proper forcing preserves $(\omega_1)^M$: if `P` is proper in `M`, then `M.modelOmegaOne`
remains a regular cardinal in `M[G]` and equals `(M.genericExtension G).modelOmegaOne`. -/
theorem preserves_modelOmegaOne_of_isModelProper_proof {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one : ZFSet.{u}} (hprop : M.IsModelProper pSet leSet one)
    {G : Set ZFSet.{u}} (hG : M.IsGenericFilter pSet leSet one G) :
    (M.genericExtension G).IsInnerModelRegularCardinal M.modelOmegaOne ∧
      (M.genericExtension G).modelOmegaOne = M.modelOmegaOne := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hP := hprop.1
  have hpM := hprop.2.1
  have hleM := hprop.2.2.1
  have honeM := hprop.2.2.2.1
  let ω0 := Ordinal.omega0
  let ω1 := M.modelOmegaOne
  have hωM : ω0.toZFSet ∈ M := hZF.omega0_toZFSet_mem
  have hω0lt : ω0 < ω1 := hZF.omega0_lt_modelOmegaOne
  have hω1Card : M.IsInnerModelCardinal ω1 := hZF.isInnerModelCardinal_modelOmegaOne
  have hω1Reg : M.IsInnerModelRegularCardinal ω1 := hM.isInnerModelRegularCardinal_modelOmegaOne
  have hω1M : ω1.toZFSet ∈ M := hω1Card.1
  have hN := isZFCModel_genericExtension_proof hM hP hpM hleM honeM hG
  have hNZF := hN.isZFModel
  have hdPair := zfDef_isPair.toIsDef hZF
  have hno_omega_cof : ¬ ∃ f ∈ M.genericExtension G, ZFSet.IsFunc ω0.toZFSet ω1.toZFSet f ∧
      ∀ b ∈ ω1.toZFSet, ∃ n ∈ ω0.toZFSet, ∃ c ∈ ω1.toZFSet,
        ZFSet.pair n c ∈ f ∧ (b = c ∨ b ∈ c) := by
    rintro ⟨f, hfN, hff, hcof⟩
    obtain ⟨fdot, hfdotM, rfl⟩ := mem_genericExtension_iff.mp hfN
    obtain ⟨p₁, hp₁G, hp₁SV⟩ :=
      exists_forces_singleVal hZF hP hpM hleM honeM hG hωM hω1M hfdotM hff
    obtain ⟨p₂, hp₂G, hp₂Tot⟩ :=
      exists_forces_totalOn hZF hP hpM hleM honeM hG hωM hω1M hfdotM hff
    obtain ⟨p₀, hp₀G, hp₀1, hp₀2⟩ := hG.2.2.2.1 p₁ hp₁G p₂ hp₂G
    have hp₀p : p₀ ∈ pSet := hG.1 p₀ hp₀G
    have hp₀M : p₀ ∈ M := htr.mem_of_mem hpM hp₀p
    have hp₀SV := fun r hr hrp₀ ↦
      hp₁SV r hr (hP.2.2.2.1 r hr p₀ hp₀p p₁ (hG.1 p₁ hp₁G) hrp₀ hp₀1)
    have hp₀Tot := fun r hr hrp₀ ↦
      hp₂Tot r hr (hP.2.2.2.1 r hr p₀ hp₀p p₂ (hG.1 p₂ hp₂G) hrp₀ hp₀2)
    have hdFM := isDef_forcesMem_checkName_pair hZF hpM hleM honeM hfdotM
    have hdefCompat : IsDef M 1 (fun xs ↦ ∃ s : M, s.val ∈ pSet ∧
        ZFSet.pair s.val (xs 0).val ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet) :=
      IsDef.congr (fun _ ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]) <|
      IsDef.ex <|
        (IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
        (isDef_pairMem_const hZF ⟨leSet, hleM⟩ 0 1).and <|
        (isDef_pairMem_fixedRight hZF ⟨leSet, hleM⟩ ⟨p₀, hp₀M⟩).relabel ![0]
    let P : (Fin 1 → M) → ZFSet.{u} → Prop := fun ps d ↦
      (∃ α : M, α.val ∈ ω1.toZFSet ∧
        ZFSet.ForcesMem pSet leSet d (ZFSet.checkName one (ZFSet.pair (ps 0).val α.val)) fdot) ∨
      ¬ ∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val d ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet
    have hdefP : IsDef M 2 (fun xs ↦ P (xs ∘ Fin.succ) (xs 0).val) :=
      ((IsDef.ex ((IsDef.of_mem_const 0 ⟨_, hω1M⟩).and (hdFM.relabel ![2, 0, 1]))).or
        (hdefCompat.relabel ![0]).not).congr fun _ ↦ by
          simp only [P, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]
    let D : ZFSet.{u} → ZFSet.{u} := fun n ↦ pSet.sep fun d ↦
      (∃ α : M, α.val ∈ ω1.toZFSet ∧
        ZFSet.ForcesMem pSet leSet d (ZFSet.checkName one (ZFSet.pair n α.val)) fdot) ∨
      ¬ ∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val d ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet
    have hDM : ∀ n : M, D n.val ∈ M := fun n ↦ hZF.sep_mem_param hpM hdefP ![n]
    have hDdense : ∀ n ∈ ω0.toZFSet, IsModelDenseSubset pSet leSet (D n) := fun n hn ↦
      ⟨ZFSet.sep_subset, fun p hp ↦ by
        by_cases hc : ∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val p ∈ leSet ∧
            ZFSet.pair s.val p₀ ∈ leSet
        · obtain ⟨s, hs, hsp, hsp₀⟩ := hc
          obtain ⟨d, hd, hds, α, hα, hfm⟩ := hp₀Tot s.val hs hsp₀ n hn
          exact ⟨d, ZFSet.mem_sep.mpr ⟨hd, Or.inl ⟨⟨α, htr.mem_of_mem hω1M hα⟩, hα, hfm⟩⟩,
            hP.2.2.2.1 d hd s.val hs p hp hds hsp⟩
        · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, Or.inr hc⟩, hP.2.2.1 p hp⟩⟩
    have hdefD : IsDef M 2 (fun xs ↦ (xs 1).val = D (xs 0).val) :=
      ((hZF.isDef_eq_sep hpM hdefP).relabel ![1, 0]).congr fun _ ↦ by
        simp only [P, D, Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
    let E : ZFSet.{u} := pSet.sep fun q ↦
      (∃ β : M, β.val ∈ ω1.toZFSet ∧
        ∀ n r α : M, n.val ∈ ω0.toZFSet → r.val ∈ pSet → ZFSet.pair r.val q ∈ leSet →
          α.val ∈ ω1.toZFSet →
          ZFSet.ForcesMem pSet leSet r.val (ZFSet.checkName one (ZFSet.pair n.val α.val)) fdot →
          α.val ∈ β.val) ∨
      ¬ ∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val q ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet
    have hEM : E ∈ M := (IsDef.congr (fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      (IsDef.ex <|
        (IsDef.of_mem_const 0 ⟨_, hω1M⟩).and <|
        IsDef.all (IsDef.all (IsDef.all <|
          (IsDef.of_mem_const 2 ⟨_, hωM⟩).imp <|
          (IsDef.of_mem_const 1 ⟨pSet, hpM⟩).imp <|
          (isDef_pairMem_const hZF ⟨leSet, hleM⟩ 1 4).imp <|
          (IsDef.of_mem_const 0 ⟨_, hω1M⟩).imp <|
          (hdFM.relabel ![2, 0, 1]).imp (IsDef.of_mem 0 3)))).or
        hdefCompat.not).sep_mem htr hcomp hpM
    have hEdense : ∀ p ∈ pSet, ∃ q ∈ E, ZFSet.pair q p ∈ leSet := fun p hp ↦ by
      by_cases hc : ∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val p ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet
      · obtain ⟨pBase, hpBase, hpBase_p, hpBase_p₀⟩ := hc
        obtain ⟨Dfam, hDfamM, hDfam⟩ := hdefD.replacement (P := fun n s ↦ s.val = D n.val)
          hZF.satisfiesReplacement hωM fun n _ ↦ ⟨⟨_, hDM n⟩, rfl, fun _ hs ↦ Subtype.ext hs⟩
        have hDnMem : ∀ n ∈ ω0.toZFSet, D n ∈ Dfam := fun n hn ↦
          let hnM := htr.mem_of_mem hωM hn
          (hDfam _).mpr ⟨hDM ⟨n, hnM⟩, ⟨n, hnM⟩, hn, rfl⟩
        let S : ZFSet.{u} :=
          insert pSet (insert leSet (insert one (insert pBase.val (insert Dfam ∅))))
        have hSM : S ∈ M := hrud.insert_mem hpM (hrud.insert_mem hleM
          (hrud.insert_mem honeM (hrud.insert_mem pBase.property
              (hrud.insert_mem hDfamM hrud.empty_mem))))
        let H : ZFSet.{u} := insert S S.transitiveClosure
        have hHM : H ∈ M := (hZF.insert_transitiveClosure_mem hSM).1
        have hHtr : H.IsTransitive := isTransitive_insert_tc S
        have hSH : ∀ u ∈ S, u ∈ H := fun u hu ↦
          ZFSet.mem_insert_of_mem _ (ZFSet.subset_transitiveClosure S hu)
        have hpH : pSet ∈ H := hSH _ (ZFSet.mem_insert _ _)
        have hleH : leSet ∈ H := hSH _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _))
        have honeH : one ∈ H := hSH _ (ZFSet.mem_insert_of_mem _
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _)))
        have hpBaseH : pBase.val ∈ H := hSH _ (ZFSet.mem_insert_of_mem _
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _))))
        have hDfamH : Dfam ∈ H := hSH _ (ZFSet.mem_insert_of_mem _
          (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert_of_mem _
            (ZFSet.mem_insert_of_mem _ (ZFSet.mem_insert _ _)))))
        obtain ⟨C, _, hCsub, hCcof, _, hCgen⟩ :=
          hprop.2.2.2.2 H hHM hHtr hpH hleH honeH
        let Y₀ : ZFSet.{u} := insert pBase.val Dfam
        have hY₀M : Y₀ ∈ M := hrud.insert_mem pBase.property hDfamM
        have hY₀sub : Y₀ ⊆ H := fun z hz ↦
          (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hpBaseH) fun hzd ↦ hHtr.mem_trans hzd hDfamH
        have hY₀cnt : M.IsModelCountable Y₀ := by
          let RY₀ : ZFSet.{u} → ZFSet.{u} → Prop := fun d k ↦ (d = pBase.val ∧ k = ∅) ∨
            (d ∈ Dfam ∧ d ≠ pBase.val ∧ ∃ n : M, n.val ∈ ω0.toZFSet ∧
              d = D n.val ∧ k = insert n.val n.val)
          have hdRY₀ : IsDef M 2 (fun xs ↦ RY₀ (xs 0).val (xs 1).val) :=
            IsDef.congr (fun _ ↦ by
              simp only [RY₀, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]) <|
            ((IsDef.of_const_eq 0 pBase).and (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)).or <|
            (IsDef.of_mem_const 0 ⟨Dfam, hDfamM⟩).and <| (IsDef.of_const_eq 0 pBase).not.and <|
            IsDef.ex <| (IsDef.of_mem_const 0 ⟨_, hωM⟩).and <|
              (hdefD.relabel ![0, 1]).and ((zfDef_isInsert.toIsDef hZF).relabel ![0, 0, 2])
          refine ⟨hY₀M, hZF.exists_isZFInjection_of_ord_rel hY₀M hωM hdRY₀ (fun d hd ↦ ?_)
            (fun d₁ _ d₂ _ k _ h1 h2 ↦ ?_)⟩
          · by_cases hdp : d = pBase.val
            · exact ⟨∅, Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
                Ordinal.omega0_pos, Or.inl ⟨hdp, rfl⟩⟩
            · have hdDfam : d ∈ Dfam := (ZFSet.mem_insert_iff.mp hd).resolve_left hdp
              obtain ⟨_, n, hn, hnd⟩ := (hDfam d).mp hdDfam
              exact ⟨insert n.val n.val, mem_omega0_succ hn, Or.inr ⟨hdDfam, hdp, n, hn, hnd, rfl⟩⟩
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, n₁, hn₁, hd₁, hk₁⟩ <;>
            rcases h2 with ⟨rfl, h0⟩ | ⟨_, _, n₂, hn₂, hd₂, hk₂⟩
            · rfl
            · exact (ZFSet.notMem_empty n₂.val (by rw [hk₂]; exact ZFSet.mem_insert _ _)).elim
            · exact (ZFSet.notMem_empty n₁.val (by rw [← h0, hk₁]; exact ZFSet.mem_insert _ _)).elim
            · rw [hd₁, hd₂, insert_self_inj_of_isOrdinal ((ZFSet.isOrdinal_toZFSet _).mem hn₁)
                ((ZFSet.isOrdinal_toZFSet _).mem hn₂) (hk₁.symm.trans hk₂)]
        obtain ⟨X, hXC, hY₀X⟩ := hCcof Y₀ hY₀M hY₀sub hY₀cnt
        obtain ⟨_, hXM, ι, hιM, hι⟩ := hCsub X hXC
        have hpBaseX : pBase.val ∈ X := hY₀X (ZFSet.mem_insert _ _)
        obtain ⟨q, hq, hq_pBase, hqGen⟩ := hCgen X hXC pBase.val hpBaseX hpBase
        have hq_p := hP.2.2.2.1 q hq pBase.val hpBase p hp hq_pBase hpBase_p
        have hq_p₀ := hP.2.2.2.1 q hq pBase.val hpBase p₀ hp₀p hq_pBase hpBase_p₀
        let A : ZFSet.{u} := ω1.toZFSet.sep fun α ↦
          ∃ n d : M, n.val ∈ ω0.toZFSet ∧ d.val ∈ X ∧ d.val ∈ pSet ∧
            (∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val d.val ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet) ∧
            ZFSet.ForcesMem pSet leSet d.val (ZFSet.checkName one (ZFSet.pair n.val α)) fdot
        have hAM : A ∈ M := (IsDef.congr (fun _ ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]) <|
          IsDef.ex (IsDef.ex <|
            (IsDef.of_mem_const 1 ⟨_, hωM⟩).and <|
            (IsDef.of_mem_const 0 ⟨X, hXM⟩).and <|
            (IsDef.of_mem_const 0 ⟨pSet, hpM⟩).and <|
            (hdefCompat.relabel ![0]).and <|
            (hdFM.relabel ![1, 2, 0]))).sep_mem htr hcomp hω1M
        obtain ⟨π, hπM, hπ⟩ :=
          PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self hZF le_rfl
            hZF.isInnerModelCardinal_omega0
        let R : ZFSet.{u} → ZFSet.{u} → Prop := fun α k ↦
          ∃ n d m nm : M, n.val ∈ ω0.toZFSet ∧ d.val ∈ X ∧ d.val ∈ pSet ∧
            (∃ s : M, s.val ∈ pSet ∧ ZFSet.pair s.val d.val ∈ leSet ∧ ZFSet.pair s.val p₀ ∈ leSet) ∧
            ZFSet.ForcesMem pSet leSet d.val (ZFSet.checkName one (ZFSet.pair n.val α)) fdot ∧
            ZFSet.pair d.val m.val ∈ ι ∧ nm.val = ZFSet.pair n.val m.val ∧ ZFSet.pair nm.val k ∈ π
        have hdefR : IsDef M 2 (fun xs ↦ R (xs 0).val (xs 1).val) :=
          IsDef.congr (fun _ ↦ by
            simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]) <|
          IsDef.ex (IsDef.ex (IsDef.ex (IsDef.ex <|
            (IsDef.of_mem_const 3 ⟨_, hωM⟩).and <|
            (IsDef.of_mem_const 2 ⟨X, hXM⟩).and <|
            (IsDef.of_mem_const 2 ⟨pSet, hpM⟩).and <|
            (hdefCompat.relabel ![2]).and <|
            (hdFM.relabel ![3, 4, 2]).and <|
            (isDef_pairMem_const hZF ⟨ι, hιM⟩ 2 1).and <|
            (hdPair.relabel ![3, 1, 0]).and <|
            (isDef_pairMem_const hZF ⟨π, hπM⟩ 0 5))))
        obtain ⟨F, hFM, hFInj⟩ := hZF.exists_isZFInjection_of_ord_rel hAM hωM hdefR
          (fun α hα ↦ by
            obtain ⟨_, n, d, hn, hdX, hdp, hcompd, hfm⟩ := ZFSet.mem_sep.mp hα
            obtain ⟨m, hdm, _⟩ := hι.1.2 d.val hdX
            have hmω := (ZFSet.pair_mem_prod.mp (hι.1.1 hdm)).2
            obtain ⟨k, hnmk, _⟩ := hπ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨hn, hmω⟩)
            exact ⟨k, (ZFSet.pair_mem_prod.mp (hπ.1.1 hnmk)).2, n, d,
              ⟨m, htr.mem_of_mem hωM hmω⟩, ⟨_, hrud.pair_mem n.property (htr.mem_of_mem hωM hmω)⟩,
              hn, hdX, hdp, hcompd, hfm, hdm, rfl, hnmk⟩)
          (fun α₁ hα₁ α₂ hα₂ k _ h1 h2 ↦ by
            obtain ⟨n₁, d₁, m₁, nm₁, hn₁, hd₁X, _, ⟨s, hs, hsd₁, hsp₀⟩, hfm₁, hdm₁, hnm₁, hπ₁⟩ := h1
            obtain ⟨n₂, d₂, m₂, nm₂, hn₂, hd₂X, _, _, hfm₂, hdm₂, hnm₂, hπ₂⟩ := h2
            have hm₁ := (ZFSet.pair_mem_prod.mp (hι.1.1 hdm₁)).2
            have hm₂ := (ZFSet.pair_mem_prod.mp (hι.1.1 hdm₂)).2
            have hnmEq := hπ.2 nm₁.val (hnm₁ ▸ ZFSet.pair_mem_prod.mpr ⟨hn₁, hm₁⟩)
              nm₂.val (hnm₂ ▸ ZFSet.pair_mem_prod.mpr ⟨hn₂, hm₂⟩) k hπ₁ hπ₂
            obtain ⟨hnEq, hmEq⟩ := ZFSet.pair_injective (hnm₁.symm.trans (hnmEq.trans hnm₂))
            have hdEq := hι.2 d₁.val hd₁X d₂.val hd₂X m₁.val hdm₁ (hmEq ▸ hdm₂)
            rw [← hnEq, ← hdEq] at hfm₂
            exact hp₀SV s hs hsp₀ n₁.val hn₁ α₁ (ZFSet.mem_sep.mp hα₁).1 α₂ (ZFSet.mem_sep.mp hα₂).1
              (hfm₁.mono hP hs hsd₁) (hfm₂.mono hP hs hsd₁))
        obtain ⟨β, hβω1, hbound⟩ := exists_bound_of_isZFInjection_lt_regular hZF hω1Reg hω0lt
          hAM ZFSet.sep_subset hFM hFInj
        refine ⟨q, ZFSet.mem_sep.mpr ⟨hq, Or.inl ⟨⟨β, htr.mem_of_mem hω1M hβω1⟩, hβω1,
          fun n r α hn hr hrq hα hfm ↦ ?_⟩⟩, hq_p⟩
        have hDnX : D n.val ∈ X := hY₀X (ZFSet.mem_insert_of_mem _ (hDnMem n.val hn))
        obtain ⟨d, hdDn, hdX, s, hs, hsr, hsd⟩ :=
            hqGen (D n.val) hDnX (hDdense n.val hn) r.val hr hrq
        have hsp₀ : ZFSet.pair s p₀ ∈ leSet :=
          hP.2.2.2.1 s hs q hq p₀ hp₀p (hP.2.2.2.1 s hs r.val hr q hq hsr hrq) hq_p₀
        have hdSpec := ZFSet.mem_sep.mp hdDn
        have hdM := htr.mem_of_mem hpM hdSpec.1
        rcases hdSpec.2 with ⟨α', hα', hfm'⟩ | hnotc
        · have hα'A : α'.val ∈ A := ZFSet.mem_sep.mpr ⟨hα', n, ⟨d, hdM⟩, hn, hdX, hdSpec.1,
            ⟨⟨s, htr.mem_of_mem hpM hs⟩, hs, hsd, hsp₀⟩, hfm'⟩
          have hαEq : α.val = α'.val := hp₀SV s hs hsp₀ n.val hn α.val hα α'.val hα'
            (hfm.mono hP hs hsr) (hfm'.mono hP hs hsd)
          exact hαEq ▸ hbound α'.val hα'A
        · exact (hnotc ⟨⟨s, htr.mem_of_mem hpM hs⟩, hs, hsd, hsp₀⟩).elim
      · exact ⟨p, ZFSet.mem_sep.mpr ⟨hp, Or.inr hc⟩, hP.2.2.1 p hp⟩
    obtain ⟨q, hqG, hqE⟩ := hG.2.2.2.2 E hEM ZFSet.sep_subset hEdense
    obtain ⟨s₀, hs₀G, hs₀q, hs₀p₀⟩ := hG.2.2.2.1 q hqG p₀ hp₀G
    have hs₀p := hG.1 s₀ hs₀G
    rcases (ZFSet.mem_sep.mp hqE).2 with ⟨β, hβω1, hbound⟩ | hnotc
    · obtain ⟨n, hn, c, hc, hnc, hβc⟩ := hcof β.val hβω1
      have hpairM := hrud.pair_mem (htr.mem_of_mem hωM hn) (htr.mem_of_mem hω1M hc)
      obtain ⟨r₁, hr₁G, hr₁F⟩ := (truth_forcesMem hZF hP hpM hleM hG
        (hZF.checkName_mem honeM hpairM) hfdotM).mp
        (by simpa [ZFSet.nameVal_checkName hG.2.1] using hnc)
      obtain ⟨r, hrG, hrr₁, hrq⟩ := hG.2.2.2.1 r₁ hr₁G q hqG
      have hrp := hG.1 r hrG
      have hcβ := hbound ⟨n, htr.mem_of_mem hωM hn⟩ ⟨r, htr.mem_of_mem hpM hrp⟩
        ⟨c, htr.mem_of_mem hω1M hc⟩ hn hrp hrq hc (hr₁F.mono hP hrp hrr₁)
      rcases hβc with rfl | hmem
      · exact ZFSet.mem_irrefl _ hcβ
      · exact ZFSet.mem_asymm hmem hcβ
    · exact hnotc ⟨⟨s₀, htr.mem_of_mem hpM hs₀p⟩, hs₀p, hs₀q, hs₀p₀⟩
  have hno_cof : ∀ γ < ω1, ¬ ∃ g ∈ M.genericExtension G, ZFSet.IsFunc γ.toZFSet ω1.toZFSet g ∧
      ∀ b ∈ ω1.toZFSet, ∃ a ∈ γ.toZFSet, ∃ c ∈ ω1.toZFSet,
        ZFSet.pair a c ∈ g ∧ (b = c ∨ b ∈ c) := by
    intro γ hγω1 ⟨g, hgN, hgF, hgcof⟩
    rcases eq_or_lt_of_le (zero_le (a := γ)) with rfl | hγpos
    · obtain ⟨a, ha, _⟩ := hgcof ∅ (Ordinal.toZFSet_zero ▸
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω0lt))
      exact ZFSet.notMem_empty a (Ordinal.toZFSet_zero ▸ ha)
    · have hγM := hZF.toZFSet_mem_of_le hω1M hγω1.le
      obtain ⟨h, hhM, hh⟩ :=
        PaperLib.ZFClass.IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc hZF hωM hγω1
      have h0γ : (∅ : ZFSet.{u}) ∈ γ.toZFSet :=
        Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hγpos
      let RS : ZFSet.{u} → ZFSet.{u} → Prop := fun n a ↦ ZFSet.pair a n ∈ h ∨
        ((∀ a' : M, a'.val ∈ γ.toZFSet → ZFSet.pair a'.val n ∉ h) ∧ a = ∅)
      have hdS : IsDef M 2 (fun xs ↦ RS (xs 0).val (xs 1).val) :=
        IsDef.congr (fun xs ↦ by simp only [RS, Matrix.cons_val_zero, Matrix.cons_val_one]) <|
        (isDef_pairMem_const hZF ⟨h, hhM⟩ 1 0).or <|
        (IsDef.all ((IsDef.of_mem_const 0 ⟨_, hγM⟩).imp
          (isDef_pairMem_const hZF ⟨h, hhM⟩ 0 1).not)).and
          (IsDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)
      obtain ⟨s, hsM, hsFunc, hsR⟩ := hM.exists_isFunc_of_isDef_rel hωM hγM hdS fun n _ ↦ by
        by_cases hex : ∃ a ∈ γ.toZFSet, ZFSet.pair a n ∈ h
        · obtain ⟨a, ha, han⟩ := hex; exact ⟨a, ha, Or.inl han⟩
        · exact ⟨∅, h0γ, Or.inr ⟨fun a ha han ↦ hex ⟨a.val, ha, han⟩, rfl⟩⟩
      have hsN := subset_genericExtension hZF honeM hG hsM
      refine hno_omega_cof ⟨zfComp ω0.toZFSet ω1.toZFSet s g,
        hNZF.zfComp_mem (subset_genericExtension hZF honeM hG hωM)
          (subset_genericExtension hZF honeM hG hγM) (subset_genericExtension hZF honeM hG hω1M)
          hsN hgN hsFunc.1,
        zfComp_isFunc hsFunc hgF, fun b hb ↦ ?_⟩
      obtain ⟨a, ha, c, hc, hac, hbc⟩ := hgcof b hb
      obtain ⟨n, han, _⟩ := hh.1.2 a ha
      have hnω := (ZFSet.pair_mem_prod.mp (hh.1.1 han)).2
      obtain ⟨a', hna', _⟩ := hsFunc.2 n hnω
      have ha'Eq : a' = a := by
        rcases hsR n a' hna' with ha'n | ⟨hno, _⟩
        · exact hh.2 a' (ZFSet.pair_mem_prod.mp (hh.1.1 ha'n)).1 a ha n ha'n han
        · exact (hno ⟨a, htr.mem_of_mem hγM ha⟩ ha han).elim
      exact ⟨n, hnω, c, hc, mem_zfComp_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hc⟩, n, a, c, rfl,
        ha'Eq ▸ hna', hac⟩, hbc⟩
  have hNω1Card : (M.genericExtension G).IsInnerModelCardinal ω1 :=
    ⟨subset_genericExtension hZF honeM hG hω1M, fun β hβω1 ⟨f, hfN, hf⟩ ↦
      hno_cof β hβω1 ⟨f, hfN, hf.1, fun b hb ↦ let ⟨a, ha, hab⟩ := hf.2.2 b hb
        ⟨a, ha, b, hb, hab, Or.inl rfl⟩⟩⟩
  refine ⟨⟨hω0lt.le, hNω1Card, hno_cof⟩, le_antisymm ?_ ?_⟩
  · exact (PaperLib.ZFClass.IsZFModel.innerModelOrdSucc_spec
      hNZF hNZF.omega0_toZFSet_mem).2.2 ω1 hω0lt hNω1Card
  · have hNspec :=
      PaperLib.ZFClass.IsZFModel.innerModelOrdSucc_spec hNZF hNZF.omega0_toZFSet_mem
    have hηMCard : M.IsInnerModelCardinal (M.genericExtension G).modelOmegaOne :=
      ⟨(toZFSet_mem_genericExtension_iff hZF honeM hG _).mp hNspec.2.1.1,
        fun β hβ ⟨f, hfM, hf⟩ ↦
          hNspec.2.1.2 β hβ ⟨f, subset_genericExtension hZF honeM hG hfM, hf⟩⟩
    exact (PaperLib.ZFClass.IsZFModel.innerModelOrdSucc_spec hZF hωM).2.2 _ hNspec.1 hηMCard

end ProperPreservation

end ZFClass
