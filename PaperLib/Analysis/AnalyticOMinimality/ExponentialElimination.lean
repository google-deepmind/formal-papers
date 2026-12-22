module

public import PaperLib.Analysis.AnalyticOMinimality.ExponentialExtension
public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Basic
import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension
import PaperLib.ModelTheory.Algebra.ModelCompleteness
import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import Mathlib.Topology.Order.Compact

/-!
# Quantifier Elimination, O-Minimality, and Model Completeness for $\mathbb{R}_{\mathrm{an},\exp}$

This module completes the proof of the van den Dries–Macintyre–Marker theorem (1994,
*Ann. of Math.* 140(1), 183–205) for $\mathbb{R}_{\mathrm{an},\exp}$ and
$\mathbb{R}_{\mathrm{an},\exp,\log}$:

1. **Global Saturated Embedding** (`Real.exists_embedding_of_saturated`): Zorn's lemma applied to
   `Real.exists_extension_oneStep_of_saturated` extends any partial `L_{an,exp,log}^*`-embedding
   from a substructure of `M` into a `lam`-saturated model `N` (with `#M < lam`) to a total
   embedding `M ↪ N`.
2. **Quantifier Elimination for `anStarExpLogFamily`**
   (`Real.hasQuantifierElimination_anStarExpLogFamily`): Shoenfield's primitive existential
   criterion via `Theory.exists_mem_iff_of_completeType_sep`, saturated elementary extensions, and
   `Real.exists_embedding_of_saturated`.
3. **Quantifier Elimination for `anExpLogFamily`** (`Real.hasQuantifierElimination_anExpLogFamily`):
   piecewise elimination of totalized inverse `dmmInvFun` and positive `d`-th roots
   `rootUnaryFun d` in terms of `expUnaryFun` and `logUnaryFun`.
4. **O-Minimality** (`Real.isOMinimal_anStarExpLogFamily`, `Real.isOMinimal_anExpLogFamily`,
   `Real.isOMinimal_anExpFamily`): compactness in `L_{an,exp,log}^*[[Unit]]`, sharp same-cut
   embeddings over `ℝ` (`Real.exists_embedding_over_reals_of_sameCut`), quantifier elimination, and
   Heine–Borel compactness on `[-R, R]`.
5. **Logarithm Unnesting, Existential Complement Closure, and Model Completeness**
   (`Real.isExistentialDefinableIn_anExp_compl`, `Real.isModelComplete_anExpFamily`,
   `Real.vanDenDriesMacintyreMarker_anExp_proof`): unnesting `logUnaryFun` into existential
   `anExpFamily`-formulas via `expUnaryFun`, deducing identical geometric o-minimal structures,
   existential complement closure, and model completeness of `realExpansionTheory anExpFamily`.

## Main Declarations

* `Real.exists_embedding_of_saturated`
* `Real.hasQuantifierElimination_anStarExpLogFamily`
* `Real.hasQuantifierElimination_anExpLogFamily`
* `Real.isOMinimal_anStarExpLogFamily`, `Real.isOMinimal_anExpLogFamily`,
  `Real.isOMinimal_anExpFamily`
* `Real.isExistentialDefinableIn_anExp_compl`, `Real.isModelComplete_anExpFamily`
* `Real.vanDenDriesMacintyreMarker_anExp_proof`
-/

universe w

namespace Real

open FirstOrder Language Structure Cardinal

private noncomputable abbrev L_expLog := realExpansion anStarExpLogFamily
private noncomputable abbrev T_expLog := realExpansionTheory anStarExpLogFamily
private noncomputable abbrev L_anExp := realExpansion anExpFamily
private noncomputable abbrev L_anExpLog := realExpansion anExpLogFamily

/-! ### 1. Global Saturated Embedding via Zorn's Lemma -/

private structure GlobalExt {M : Type w} {N : Type w}
    [L_expLog.Structure M] [L_expLog.Structure N]
    (B₀ : L_expLog.Substructure M) (f₀ : B₀ ↪[L_expLog] N) where
  sub : L_expLog.Substructure M
  emb : sub ↪[L_expLog] N
  le : B₀ ≤ sub
  ext : ∀ a : B₀, emb ⟨(a : M), le a.property⟩ = f₀ a

private noncomputable instance instPartialOrderGlobalExt {M : Type w} {N : Type w}
    [L_expLog.Structure M] [L_expLog.Structure N]
    {B₀ : L_expLog.Substructure M} {f₀ : B₀ ↪[L_expLog] N} :
    PartialOrder (GlobalExt B₀ f₀) where
  le p q := ∃ h : p.sub ≤ q.sub, ∀ a : p.sub, q.emb ⟨(a : M), h a.property⟩ = p.emb a
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans p q r hpq hqr := by
    obtain ⟨h1, e1⟩ := hpq
    obtain ⟨h2, e2⟩ := hqr
    exact ⟨h1.trans h2, fun a ↦ (e2 ⟨(a : M), h1 a.property⟩).trans (e1 a)⟩
  le_antisymm p q hpq hqp := by
    obtain ⟨h1, e1⟩ := hpq
    obtain ⟨h2, _⟩ := hqp
    have hsub : p.sub = q.sub := le_antisymm h1 h2
    cases p with
    | mk sub₁ emb₁ le₁ ext₁ =>
      cases q with
      | mk sub₂ emb₂ le₂ ext₂ =>
        dsimp only at hsub
        subst hsub
        congr 1
        ext a
        exact (e1 a).symm

private lemma fin_chain_upper {M : Type w} {N : Type w}
    [L_expLog.Structure M] [L_expLog.Structure N]
    {B₀ : L_expLog.Substructure M} {f₀ : B₀ ↪[L_expLog] N}
    {c : Set (GlobalExt B₀ f₀)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∀ {k : ℕ} (x : Fin k → M), (∀ i, ∃ p ∈ c, x i ∈ p.sub) →
      ∃ p₀ ∈ c, ∀ i, x i ∈ p₀.sub
  | 0, _, _ =>
    let ⟨p₀, hp₀⟩ := hne
    ⟨p₀, hp₀, fun i ↦ Fin.elim0 i⟩
  | k + 1, x, hx => by
    obtain ⟨p₁, hp₁, hx₁⟩ := hx 0
    obtain ⟨p₂, hp₂, hx₂⟩ :=
      fin_chain_upper hc hne (fun i : Fin k ↦ x i.succ) (fun i ↦ hx i.succ)
    rcases hc.total hp₁ hp₂ with h12 | h21
    · refine ⟨p₂, hp₂, fun i ↦ Fin.cases ?_ (fun j ↦ hx₂ j) i⟩
      exact h12.1 hx₁
    · refine ⟨p₁, hp₁, fun i ↦ Fin.cases hx₁ (fun j ↦ h21.1 (hx₂ j)) i⟩

public section

/-- **Global Saturated Embedding Theorem** (van den Dries–Macintyre–Marker 1994, §4):
in ordered-field models `M, N : Type w` of
`(realExpansionTheory anStarExpLogFamily).universalConsequences` with `N` `lam`-saturated and
`#M < lam`, every `L_{an,exp,log}^*`-embedding `f₀ : B₀ ↪ N` from a substructure `B₀ ≤ M` extends
to a total embedding `g : M ↪ N`. -/
theorem exists_embedding_of_saturated
    {M : Type w} {N : Type w}
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarExpLogFamily).Structure M]
    [(realExpansion anStarExpLogFamily).OrderedStructure M]
    [RealExpansionField anStarExpLogFamily M]
    [M ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    [(realExpansion anStarFamily).Structure M]
    [anStarToExpLog.IsExpansionOn M]
    [LinearOrder N] [Field N] [IsStrictOrderedRing N]
    [(realExpansion anStarExpLogFamily).Structure N]
    [(realExpansion anStarExpLogFamily).OrderedStructure N]
    [RealExpansionField anStarExpLogFamily N]
    [N ⊨ (realExpansionTheory anStarExpLogFamily).universalConsequences]
    [(realExpansion anStarFamily).Structure N]
    [anStarToExpLog.IsExpansionOn N]
    {lam : Cardinal.{w}}
    (B₀ : (realExpansion anStarExpLogFamily).Substructure M)
    (f₀ : B₀ ↪[realExpansion anStarExpLogFamily] N)
    (hsat : (realExpansion anStarExpLogFamily).IsLambdaSaturated N lam)
    (hcard : #M < lam) :
    ∃ g : M ↪[realExpansion anStarExpLogFamily] N, ∀ a : B₀, g a = f₀ a := by
  have hchain : ∀ c : Set (GlobalExt B₀ f₀), IsChain (· ≤ ·) c → BddAbove c := by
    intro c hc
    by_cases hne : c.Nonempty
    · let carrierU : Set M := ⋃ p ∈ c, (p.sub : Set M)
      have hagree : ∀ {p q : GlobalExt B₀ f₀}, p ∈ c → q ∈ c →
          ∀ (x : M) (hp : x ∈ p.sub) (hq : x ∈ q.sub), p.emb ⟨x, hp⟩ = q.emb ⟨x, hq⟩ := by
        intro p q hp hq x hxp hxq
        rcases hc.total hp hq with ⟨h12, e12⟩ | ⟨h21, e21⟩
        · exact (e12 ⟨x, hxp⟩).symm
        · exact e21 ⟨x, hxq⟩
      let subU : L_expLog.Substructure M :=
        { carrier := carrierU
          fun_mem := fun {n} fn x hx ↦ by
            have hx' : ∀ i, ∃ p ∈ c, x i ∈ p.sub := fun i ↦
              let ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hx i); ⟨p, hp, hxp⟩
            obtain ⟨p₀, hp₀, hmem⟩ := fin_chain_upper hc hne x hx'
            exact Set.mem_iUnion₂.mpr ⟨p₀, hp₀, p₀.sub.fun_mem fn x hmem⟩ }
      have hmemU : ∀ (x : subU), ∃ p ∈ c, (x : M) ∈ p.sub := fun x ↦
        let ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp x.property; ⟨p, hp, hxp⟩
      let valU : subU → N := fun x ↦ (hmemU x).choose.emb ⟨x.val, (hmemU x).choose_spec.2⟩
      have hvalU : ∀ {p : GlobalExt B₀ f₀}, p ∈ c → ∀ (x : subU) (hx : (x : M) ∈ p.sub),
          valU x = p.emb ⟨x.val, hx⟩ := fun hp x hx ↦
        hagree (hmemU x).choose_spec.1 hp x.val (hmemU x).choose_spec.2 hx
      let embU : subU ↪[L_expLog] N :=
        { toFun := valU
          inj' := fun x y hxy ↦ by
            obtain ⟨p₀, hp₀, hmem⟩ := fin_chain_upper hc hne ![x.val, y.val] fun i ↦ by
              fin_cases i
              · exact hmemU x
              · exact hmemU y
            have hx0 : x.val ∈ p₀.sub := hmem 0
            have hy0 : y.val ∈ p₀.sub := hmem 1
            rw [hvalU hp₀ x hx0, hvalU hp₀ y hy0] at hxy
            exact Subtype.ext (congrArg (Subtype.val : p₀.sub → M) (p₀.emb.injective hxy))
          map_fun' := fun {n} fn x ↦ by
            obtain ⟨p₀, hp₀, hmem⟩ :=
                fin_chain_upper hc hne (fun i ↦ (x i).val) (fun i ↦ hmemU (x i))
            have hfx : (funMap fn x : subU).val ∈ p₀.sub := p₀.sub.fun_mem fn _ hmem
            rw [hvalU hp₀ (funMap fn x) hfx]
            have harg : valU ∘ x = ⇑p₀.emb ∘ fun i ↦ ⟨(x i).val, hmem i⟩ :=
              funext fun i ↦ hvalU hp₀ (x i) (hmem i)
            rw [harg, ← p₀.emb.map_fun fn (fun i ↦ ⟨(x i).val, hmem i⟩)]
            rfl
          map_rel' := fun {n} r x ↦ by
            obtain ⟨p₀, hp₀, hmem⟩ :=
                fin_chain_upper hc hne (fun i ↦ (x i).val) (fun i ↦ hmemU (x i))
            have harg : valU ∘ x = ⇑p₀.emb ∘ fun i ↦ ⟨(x i).val, hmem i⟩ :=
              funext fun i ↦ hvalU hp₀ (x i) (hmem i)
            rw [harg]
            exact p₀.emb.map_rel r (fun i ↦ ⟨(x i).val, hmem i⟩) }
      obtain ⟨p_init, hp_init⟩ := hne
      have hleU : B₀ ≤ subU := fun x hx ↦
        Set.mem_iUnion₂.mpr ⟨p_init, hp_init, p_init.le hx⟩
      let ub : GlobalExt B₀ f₀ :=
        { sub := subU
          emb := embU
          le := hleU
          ext := fun a ↦ (hvalU hp_init ⟨a.val, hleU a.property⟩ (p_init.le a.property)).trans
              (p_init.ext a) }
      refine ⟨ub, fun p hp ↦ ?_⟩
      have hpu : p.sub ≤ subU := fun x hx ↦ Set.mem_iUnion₂.mpr ⟨p, hp, hx⟩
      exact ⟨hpu, fun a ↦ hvalU hp ⟨a.val, hpu a.property⟩ a.property⟩
    · refine ⟨⟨B₀, f₀, le_rfl, fun _ ↦ rfl⟩, fun p hp ↦ False.elim (hne ⟨p, hp⟩)⟩
  obtain ⟨m, hm_max⟩ := zorn_le hchain
  have hm_univ : ∀ b : M, b ∈ m.sub := by
    intro b
    by_contra hb
    have hcard_m1 : #(Set.range m.emb) ≤ #m.sub := Cardinal.mk_range_le
    have hcard_m2 : #m.sub ≤ #M := Cardinal.mk_le_of_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : m.sub → M))
    have hcard_m : #(Set.range m.emb) < lam := (hcard_m1.trans hcard_m2).trans_lt hcard
    obtain ⟨E, g, hBE, hbE, hgm⟩ :=
      exists_extension_oneStep_of_saturated m.sub m.emb b hsat hcard_m
    let m' : GlobalExt B₀ f₀ :=
      { sub := E
        emb := g
        le := m.le.trans hBE
        ext := fun a ↦ (hgm ⟨a.val, m.le a.property⟩).trans (m.ext a) }
    have hle_mm' : m ≤ m' := ⟨hBE, hgm⟩
    have hle_m'm : m' ≤ m := hm_max hle_mm'
    exact hb (hle_m'm.1 hbE)
  let g : M ↪[L_expLog] N :=
    { toFun := fun b ↦ m.emb ⟨b, hm_univ b⟩
      inj' := fun x y hxy ↦ congrArg Subtype.val (m.emb.injective hxy)
      map_fun' := fun {n} fn x ↦ by
        have h := m.emb.map_fun fn (fun i ↦ ⟨x i, hm_univ (x i)⟩)
        exact h
      map_rel' := fun {n} r x ↦ m.emb.map_rel r (fun i ↦ ⟨x i, hm_univ (x i)⟩) }
  exact ⟨g, fun a ↦ by
    change m.emb ⟨a.val, hm_univ a.val⟩ = f₀ a
    exact m.ext a⟩

end

/-! ### 2. Quantifier Elimination for `anStarExpLogFamily` -/

private lemma shiftBoundToFree_fin_qf {L : Language.{0, 0}} {k m : ℕ}
    {ψ : L.BoundedFormula (Fin k) (m + 1)} (hψ : ψ.IsQF) :
    ∃ ψ₁ : L.BoundedFormula (Fin (k + m)) 1, ψ₁.IsQF ∧
      ∀ {M : Type w} [L.Structure M] (v : Fin k → M) (xs : Fin m → M) (y : M),
        ψ.Realize v (Fin.snoc xs y) ↔ ψ₁.Realize (Fin.append v xs) ![y] := by
  let gk : Fin k ⊕ Fin (m + 1) → Fin (k + m) ⊕ Fin 1 :=
    Sum.elim (fun i ↦ Sum.inl (Fin.castAdd m i))
      (Fin.lastCases (Sum.inr 0) (fun j ↦ Sum.inl (Fin.natAdd k j)))
  have hval : ∀ {M : Type w} (v : Fin k → M) (xs : Fin m → M) (y : M),
      Sum.elim (Fin.append v xs) ![y] ∘ gk = Sum.elim v (Fin.snoc xs y) := fun v xs y ↦ by
    ext (i | j)
    · simp [gk]
    · exact Fin.lastCases (by simp [gk]) (fun _ ↦ by simp [gk]) j
  induction hψ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ _ ↦ Iff.rfl⟩
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ =>
      exact ⟨(t₁.relabel gk).bdEqual (t₂.relabel gk), (BoundedFormula.IsAtomic.equal _ _).isQF,
        fun v xs y ↦ by
          simp only [BoundedFormula.realize_bdEqual, Term.realize_relabel, hval]⟩
    | rel R ts =>
      exact ⟨R.boundedFormula (fun i ↦ (ts i).relabel gk),
        (BoundedFormula.IsAtomic.rel _ _).isQF,
        fun v xs y ↦ by simp only [BoundedFormula.realize_rel, Term.realize_relabel, hval]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨η₁, hη₁, hr₁⟩ := ih₁
    obtain ⟨η₂, hη₂, hr₂⟩ := ih₂
    exact ⟨η₁.imp η₂, hη₁.imp hη₂, fun v xs y ↦ by
      simp only [BoundedFormula.realize_imp, hr₁ v xs y, hr₂ v xs y]⟩

private lemma exists_isQF_ex_fin_one_expLog {k : ℕ}
    {ψ : L_expLog.BoundedFormula (Fin k) 1} (hψ : ψ.IsQF) :
    ∃ χ : L_expLog.Formula (Fin k), χ.IsQF ∧ (ψ.ex ⇔[T_expLog] χ) := by
  let σ : L_expLog[[Fin k]].Sentence := Formula.equivSentence ψ.ex
  let Δ_QF : Set L_expLog[[Fin k]].Sentence := {δ | δ.IsQF}
  have hex : ∃ δ ∈ Δ_QF, (L_expLog.lhomWithConstants (Fin k)).onTheory T_expLog ⊨ᵇ σ.iff δ := by
    rw [Theory.exists_mem_iff_of_completeType_sep (Δ := Δ_QF) BoundedFormula.IsQF.top
      BoundedFormula.isQF_bot (fun _ ha _ hb ↦ ha.inf hb) (fun _ ha _ hb ↦ ha.sup hb)]
    intro p q hpq hσp
    obtain ⟨M₁, a₁, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T_expLog) p
    obtain ⟨M₂, a₂, rfl⟩ := Theory.exists_modelType_is_realized_in (T := T_expLog) q
    have hqf_eq : L_expLog.QFEquivalentOnTuples a₁ a₂ :=
      Theory.CompleteType.qfEquivalentOnTuples_of_isQF_imp hpq
    have hex₁ : Formula.Realize ψ.ex a₁ := Theory.CompleteType.formula_mem_typeOf.mp hσp
    rw [Formula.Realize, BoundedFormula.realize_ex] at hex₁
    obtain ⟨y₁, hy₁⟩ := hex₁
    rw [show Fin.snoc (default : Fin 0 → M₁) y₁ = ![y₁] from
      funext fun i ↦ by fin_cases i; rfl] at hy₁
    let S₁ : L_expLog.Substructure M₁ := Substructure.closure L_expLog (Set.range a₁)
    let f₁ : S₁ ↪[L_expLog] M₂ := (Substructure.subtype _).comp hqf_eq.closureRangeEquiv.toEmbedding
    obtain ⟨N₂, sN₂, e, hsat⟩ :=
      L_expLog.exists_elementaryEmbedding_isLambdaSaturated M₂ (Order.succ #M₁)
    have hN₂_ne : Nonempty N₂ := Nonempty.map e inferInstance
    have hN₂_mod : N₂ ⊨ T_expLog := (e.theory_model_iff T_expLog).mp M₂.is_model
    have hM₁_u : M₁ ⊨ T_expLog.universalConsequences := ⟨fun τ hτ ↦ hτ.2.realize_sentence M₁⟩
    have hN₂_u : N₂ ⊨ T_expLog.universalConsequences := ⟨fun τ hτ ↦ hτ.2.realize_sentence N₂⟩
    refine with_anStarExpLog_orderedField (M := M₁) ?_
    intro _ _ _ _ _ _ _ _ _ _
    refine with_anStarExpLog_orderedField (M := N₂) ?_
    intro _ _ _ _ _ _ _ _ _ _
    obtain ⟨g, hgf⟩ :=
      exists_embedding_of_saturated S₁ (e.toEmbedding.comp f₁) hsat (Order.lt_succ #M₁)
    have hga : g ∘ a₁ = e ∘ a₂ := funext fun i ↦ by
      have ha₁i : a₁ i ∈ S₁ := Substructure.subset_closure (Set.mem_range_self i)
      have h1 : g (a₁ i) = e (f₁ ⟨a₁ i, ha₁i⟩) := hgf ⟨a₁ i, ha₁i⟩
      have h2 : f₁ ⟨a₁ i, ha₁i⟩ = a₂ i :=
        congrArg Subtype.val (hqf_eq.closureRangeEquiv_apply_range i)
      exact h1.trans (congrArg e h2)
    have hy₂_N : ψ.Realize (e ∘ a₂) ![g y₁] := by
      have h := (hψ.realize_embedding g (v := a₁) (xs := ![y₁])).mpr hy₁
      rw [hga] at h
      rwa [show g ∘ (![y₁] : Fin 1 → M₁) = ![g y₁] from funext fun i ↦ by fin_cases i; rfl] at h
    have hex₂_N : Formula.Realize ψ.ex (e ∘ a₂) := by
      rw [Formula.Realize, BoundedFormula.realize_ex]
      refine ⟨g y₁, ?_⟩
      rwa [show Fin.snoc (default : Fin 0 → N₂) (g y₁) = ![g y₁] from
        funext fun i ↦ by fin_cases i; rfl]
    have hex₂ : Formula.Realize ψ.ex a₂ := (e.map_formula ψ.ex a₂).mp hex₂_N
    exact Theory.CompleteType.formula_mem_typeOf.mpr hex₂
  obtain ⟨δ, hδ_qf, hmod⟩ := hex
  refine ⟨Formula.equivSentence.symm δ, hδ_qf.equivSentence_symm, ?_⟩
  rw [Theory.iff_iff_typesWith_eq, _root_.Equiv.apply_symm_apply]
  exact (Theory.onTheory_models_iff_typesWith_eq σ δ).mp hmod

private lemma realize_relabel_addCases {L : Language} {K : Type*} [L.Structure K] {k m : ℕ}
    (ψ₀ : L.Formula (Fin (k + m))) (v : Fin k → K) (xs : Fin m → K) :
    ((BoundedFormula.relabel (Fin.addCases Sum.inl Sum.inr : Fin (k + m) → Fin k ⊕ Fin m)
      ψ₀).castLE (Nat.add_zero m).le).Realize v xs ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
  have hcomp : Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero m)) ∘ Fin.castAdd 0) ∘
      (Fin.addCases Sum.inl Sum.inr : Fin (k + m) → Fin k ⊕ Fin m) = Fin.append v xs := by
    ext u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp
  rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero m), BoundedFormula.realize_relabel,
    Formula.Realize, hcomp]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

private lemma exists_isQF_ex_fin_expLog {k m : ℕ}
    {ψ : L_expLog.BoundedFormula (Fin k) (m + 1)} (hψ : ψ.IsQF) :
    ∃ χ : L_expLog.BoundedFormula (Fin k) m, χ.IsQF ∧ (ψ.ex ⇔[T_expLog] χ) := by
  obtain ⟨ψ₁, hψ₁_qf, hψ₁_real⟩ := shiftBoundToFree_fin_qf hψ
  obtain ⟨χ₀, hχ₀_qf, hχ₀_iff⟩ := exists_isQF_ex_fin_one_expLog hψ₁_qf
  let g : Fin (k + m) → Fin k ⊕ Fin m := Fin.addCases Sum.inl Sum.inr
  let χ : L_expLog.BoundedFormula (Fin k) m :=
    (BoundedFormula.relabel g χ₀).castLE (Nat.add_zero m).le
  refine ⟨χ, (hχ₀_qf.relabel g).castLE, ?_⟩
  intro M v xs
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  have h1 : (∃ y : M, ψ.Realize v (Fin.snoc xs y)) ↔ Formula.Realize ψ₁.ex (Fin.append v xs) := by
    rw [Formula.Realize, BoundedFormula.realize_ex]
    refine exists_congr fun y ↦ ?_
    rw [hψ₁_real v xs y, show Fin.snoc (default : Fin 0 → M) y = ![y] from
      funext fun i ↦ by fin_cases i; rfl]
  have h2 : Formula.Realize ψ₁.ex (Fin.append v xs) ↔ Formula.Realize χ₀ (Fin.append v xs) :=
    hχ₀_iff.realize_iff
  exact h1.trans (h2.trans (realize_relabel_addCases χ₀ v xs).symm)

public section

/-- **Quantifier Elimination for $\mathbb{R}_{\mathrm{an},\exp,\log}^*$**
(van den Dries–Macintyre–Marker 1994, Theorem 4.2): the complete theory of $\mathbb{R}$ in
`realExpansion anStarExpLogFamily` admits full quantifier elimination. -/
theorem hasQuantifierElimination_anStarExpLogFamily :
    (realExpansionTheory anStarExpLogFamily).HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_fin]
  intro k n φ
  refine φ.induction_on_exists_not
    (P := fun {m} θ ↦ ∃ χ : L_expLog.BoundedFormula (Fin k) m, χ.IsQF ∧ (θ ⇔[T_expLog] χ))
    (fun hψ ↦ ⟨_, hψ, Theory.Iff.refl _⟩)
    (fun ⟨χ, hχ, hIff⟩ ↦ ⟨χ.not, hχ.not, hIff.not⟩)
    (fun ⟨ψ, hψ, hIff⟩ ↦ ?_)
    (fun hEmpty ↦ ?_)
  · obtain ⟨χ, hχ, hχIff⟩ := exists_isQF_ex_fin_expLog hψ
    exact ⟨χ, hχ, hIff.ex.trans hχIff⟩
  · have hT := hEmpty.mono (Set.empty_subset T_expLog)
    exact ⟨fun ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ, hT.symm.trans h⟩,
      fun ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ, hT.trans h⟩⟩

end

/-! ### 3. Piecewise Elimination of Inverse and Roots (`anExpLogFamily` QE) -/

private def IsPiecewiseTermFun (F : Real.FunctionFamily) {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ l : List (Set (Fin n → ℝ) × ((Fin n → ℝ) → ℝ)),
    (∀ p ∈ l, IsQFDefinableIn F p.1 ∧ IsTermFun F p.2 ∧ ∀ x ∈ p.1, f x = p.2 x) ∧
    (∀ x : Fin n → ℝ, ∃ p ∈ l, x ∈ p.1)

private lemma isPiecewiseTermFun_of_isTermFun {F : Real.FunctionFamily} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) : IsPiecewiseTermFun F f :=
  ⟨[(Set.univ, f)], fun p hp ↦ by
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨IsQFDefinableIn.univ, hf, fun _ _ ↦ rfl⟩,
    fun _ ↦ ⟨(Set.univ, f), List.mem_singleton_self _, trivial⟩⟩

private lemma isPiecewiseTermFun_binOp {F : Real.FunctionFamily} {n : ℕ}
    (op : ℝ → ℝ → ℝ)
    (hop : ∀ {u v : (Fin n → ℝ) → ℝ},
      IsTermFun F u → IsTermFun F v → IsTermFun F (fun x ↦ op (u x) (v x)))
    {f g : (Fin n → ℝ) → ℝ} (hf : IsPiecewiseTermFun F f) (hg : IsPiecewiseTermFun F g) :
    IsPiecewiseTermFun F (fun x ↦ op (f x) (g x)) := by
  obtain ⟨l₁, hl₁, hc₁⟩ := hf
  obtain ⟨l₂, hl₂, hc₂⟩ := hg
  refine ⟨l₁.flatMap fun p ↦ l₂.map fun q ↦ (p.1 ∩ q.1, fun x ↦ op (p.2 x) (q.2 x)), ?_, ?_⟩
  · intro r hr
    obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hpQ, hpT, hpeq⟩ := hl₁ p hp
    obtain ⟨hqQ, hqT, hqeq⟩ := hl₂ q hq
    exact ⟨hpQ.inter hqQ, hop hpT hqT, fun x ⟨hxp, hxq⟩ ↦ by
      dsimp only; rw [hpeq x hxp, hqeq x hxq]⟩
  · intro x
    obtain ⟨p, hp, hxp⟩ := hc₁ x
    obtain ⟨q, hq, hxq⟩ := hc₂ x
    exact ⟨(p.1 ∩ q.1, fun y ↦ op (p.2 y) (q.2 y)),
      List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, hxp, hxq⟩

private lemma isPiecewiseTermFun_tuple {F : Real.FunctionFamily} {n : ℕ} :
    ∀ {k : ℕ} (g : Fin k → (Fin n → ℝ) → ℝ), (∀ j, IsPiecewiseTermFun F (g j)) →
      ∃ l : List (Set (Fin n → ℝ) × (Fin k → (Fin n → ℝ) → ℝ)),
        (∀ p ∈ l, IsQFDefinableIn F p.1 ∧ (∀ j, IsTermFun F (p.2 j)) ∧
          ∀ x ∈ p.1, ∀ j, g j x = p.2 j x) ∧
        (∀ x : Fin n → ℝ, ∃ p ∈ l, x ∈ p.1)
  | 0, _, _ =>
    ⟨[(Set.univ, Fin.elim0)],
      fun p hp ↦ by
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨IsQFDefinableIn.univ, fun j ↦ Fin.elim0 j, fun _ _ j ↦ Fin.elim0 j⟩,
      fun _ ↦ ⟨(Set.univ, Fin.elim0), List.mem_singleton_self _, trivial⟩⟩
  | k + 1, g, hg => by
    obtain ⟨l₀, hl₀, hc₀⟩ := hg 0
    obtain ⟨lt, hlt, hct⟩ :=
      isPiecewiseTermFun_tuple (fun j : Fin k ↦ g j.succ) (fun j ↦ hg j.succ)
    refine ⟨l₀.flatMap fun p ↦ lt.map fun q ↦ (p.1 ∩ q.1, Fin.cons p.2 q.2), ?_, ?_⟩
    · intro r hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hpQ, hpT, hpeq⟩ := hl₀ p hp
      obtain ⟨hqQ, hqT, hqeq⟩ := hlt q hq
      refine ⟨hpQ.inter hqQ, fun j ↦ Fin.cases hpT hqT j, fun x ⟨hxp, hxq⟩ j ↦ ?_⟩
      exact Fin.cases (hpeq x hxp) (fun i ↦ hqeq x hxq i) j
    · intro x
      obtain ⟨p, hp, hxp⟩ := hc₀ x
      obtain ⟨q, hq, hxq⟩ := hct x
      exact ⟨(p.1 ∩ q.1, Fin.cons p.2 q.2),
        List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩, hxp, hxq⟩

private lemma expUnaryFun_mem_anExpLog : expUnaryFun ∈ anExpLogFamily 1 :=
  Or.inl (Or.inr expUnaryFun_mem_expFunctionFamily)

private lemma logUnaryFun_mem_anExpLog : logUnaryFun ∈ anExpLogFamily 1 :=
  Or.inr logUnaryFun_mem_logFunctionFamily

private lemma isTermFun_neg {F : Real.FunctionFamily} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) : IsTermFun F (fun x ↦ -f x) := by
  have h := (IsTermFun.const (F := F) (n := n) (-1)).mul hf
  convert h using 1
  ext x; ring

private lemma isTermFun_exp_anExpLog {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anExpLogFamily f) : IsTermFun anExpLogFamily (fun x ↦ Real.exp (f x)) :=
  IsTermFun.apply expUnaryFun expUnaryFun_mem_anExpLog (fun _ ↦ f) (fun _ ↦ hf)

private lemma isTermFun_log_anExpLog {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anExpLogFamily f) :
    IsTermFun anExpLogFamily (fun x ↦ logUnaryFun (fun _ ↦ f x)) :=
  IsTermFun.apply logUnaryFun logUnaryFun_mem_anExpLog (fun _ ↦ f) (fun _ ↦ hf)

private lemma isPiecewiseTermFun_anExpLog_of_anStarExpLog {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anStarExpLogFamily f) : IsPiecewiseTermFun anExpLogFamily f := by
  induction hf with
  | proj i => exact isPiecewiseTermFun_of_isTermFun (IsTermFun.proj i)
  | const r => exact isPiecewiseTermFun_of_isTermFun (IsTermFun.const r)
  | add _ _ ih₁ ih₂ => exact isPiecewiseTermFun_binOp (· + ·) IsTermFun.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact isPiecewiseTermFun_binOp (· * ·) IsTermFun.mul ih₁ ih₂
  | @apply k h hh g _ ih =>
    obtain ⟨lt, hlt, hct⟩ := isPiecewiseTermFun_tuple g ih
    have hdirect : h ∈ anExpLogFamily k →
        IsPiecewiseTermFun anExpLogFamily (fun x ↦ h (fun j ↦ g j x)) := fun hh' ↦
      ⟨lt.map fun p ↦ (p.1, fun x ↦ h (fun j ↦ p.2 j x)),
        fun r hr ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
          obtain ⟨hpQ, hpT, hpeq⟩ := hlt p hp
          exact ⟨hpQ, IsTermFun.apply h hh' p.2 hpT, fun x hxp ↦
            congrArg h (funext fun j ↦ hpeq x hxp j)⟩,
        fun x ↦ by
          obtain ⟨p, hp, hxp⟩ := hct x
          exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hxp⟩⟩
    rcases hh with ((h_an | h_inv) | h_root) | (h_exp | h_log)
    · exact hdirect (Or.inl (Or.inl h_an))
    · rcases k with _ | _ | k
      · exact h_inv.elim
      · have heqh : h = dmmInvFun := mem_invFunctionFamily_one_iff.mp h_inv
        subst heqh
        let pieces (p : Set (Fin n → ℝ) × (Fin 1 → (Fin n → ℝ) → ℝ)) :
            List (Set (Fin n → ℝ) × ((Fin n → ℝ) → ℝ)) :=
          [ (p.1 ∩ {x | 0 < p.2 0 x},
              fun x ↦ Real.exp (-logUnaryFun (fun _ ↦ p.2 0 x))),
            (p.1 ∩ {x | p.2 0 x < 0},
              fun x ↦ -Real.exp (-logUnaryFun (fun _ ↦ -p.2 0 x))),
            (p.1 ∩ {x | p.2 0 x = 0}, fun _ ↦ 0) ]
        refine ⟨lt.flatMap pieces, ?_, ?_⟩
        · intro r hr
          obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨hpQ, hpT, hpeq⟩ := hlt p hp
          have h0T : IsTermFun anExpLogFamily (p.2 0) := hpT 0
          simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨hpQ.inter (IsQFDefinableIn.ltLocus IsTermFun.zero h0T),
              isTermFun_exp_anExpLog (isTermFun_neg (isTermFun_log_anExpLog h0T)),
              fun x ⟨hxp, hpos⟩ ↦ ?_⟩
            have hpos' : 0 < p.2 0 x := hpos
            dsimp only
            change (g 0 x)⁻¹ = _
            rw [hpeq x hxp 0, logUnaryFun_of_pos (x := fun _ ↦ p.2 0 x) hpos',
              Real.exp_neg, Real.exp_log hpos']
          · refine ⟨hpQ.inter (IsQFDefinableIn.ltLocus h0T IsTermFun.zero),
              isTermFun_neg (isTermFun_exp_anExpLog
                (isTermFun_neg (isTermFun_log_anExpLog (isTermFun_neg h0T)))),
              fun x ⟨hxp, hneg⟩ ↦ ?_⟩
            have hnpos : 0 < -p.2 0 x := neg_pos.mpr hneg
            dsimp only
            change (g 0 x)⁻¹ = _
            rw [hpeq x hxp 0, logUnaryFun_of_pos (x := fun _ ↦ -p.2 0 x) hnpos,
              Real.exp_neg, Real.exp_log hnpos, inv_neg, neg_neg]
          · refine ⟨hpQ.inter (IsQFDefinableIn.eqLocus h0T IsTermFun.zero),
              IsTermFun.zero, fun x ⟨hxp, hzero⟩ ↦ ?_⟩
            have hzero' : p.2 0 x = 0 := hzero
            dsimp only
            change (g 0 x)⁻¹ = 0
            rw [hpeq x hxp 0, hzero', inv_zero]
        · intro x
          obtain ⟨p, hp, hxp⟩ := hct x
          rcases lt_trichotomy (p.2 0 x) 0 with hneg | hzero | hpos
          · exact ⟨_, List.mem_flatMap.mpr
              ⟨p, hp, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hxp, hneg⟩
          · exact ⟨_, List.mem_flatMap.mpr
              ⟨p, hp, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩,
              hxp, hzero⟩
          · exact ⟨_, List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self ..⟩, hxp, hpos⟩
      · exact h_inv.elim
    · rcases k with _ | _ | k
      · exact h_root.elim
      · obtain ⟨d, rfl⟩ := mem_rootFunctionFamily_one_iff.mp h_root
        let c : ℝ := ((d + 1 : ℕ) : ℝ)⁻¹
        let pieces (p : Set (Fin n → ℝ) × (Fin 1 → (Fin n → ℝ) → ℝ)) :
            List (Set (Fin n → ℝ) × ((Fin n → ℝ) → ℝ)) :=
          [ (p.1 ∩ {x | 0 < p.2 0 x},
              fun x ↦ Real.exp (logUnaryFun (fun _ ↦ p.2 0 x) * c)),
            (p.1 ∩ basicSublevelSet (p.2 0) (fun _ ↦ 0), fun _ ↦ 0) ]
        refine ⟨lt.flatMap pieces, ?_, ?_⟩
        · intro r hr
          obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨hpQ, hpT, hpeq⟩ := hlt p hp
          have h0T : IsTermFun anExpLogFamily (p.2 0) := hpT 0
          simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · refine ⟨hpQ.inter (IsQFDefinableIn.ltLocus IsTermFun.zero h0T),
              isTermFun_exp_anExpLog ((isTermFun_log_anExpLog h0T).mul (IsTermFun.const c)),
              fun x ⟨hxp, hpos⟩ ↦ ?_⟩
            have hpos' : 0 < p.2 0 x := hpos
            have h0eq : g 0 x = p.2 0 x := hpeq x hxp 0
            dsimp only
            rw [rootUnaryFun_of_pos d (x := fun j ↦ g j x) (show 0 < g 0 x from h0eq.symm ▸ hpos'),
              h0eq, logUnaryFun_of_pos (x := fun _ ↦ p.2 0 x) hpos', Real.rpow_def_of_pos hpos']
          · refine ⟨hpQ.inter (IsQFDefinableIn.sublevel h0T IsTermFun.zero),
              IsTermFun.zero, fun x ⟨hxp, hle⟩ ↦ ?_⟩
            have hle' : p.2 0 x ≤ 0 := hle
            have h0eq : g 0 x = p.2 0 x := hpeq x hxp 0
            dsimp only
            rw [rootUnaryFun_of_nonpos d (x := fun j ↦ g j x)
              (show g 0 x ≤ 0 from h0eq.symm ▸ hle')]
        · intro x
          obtain ⟨p, hp, hxp⟩ := hct x
          rcases lt_or_ge 0 (p.2 0 x) with hpos | hle
          · exact ⟨_, List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self ..⟩, hxp, hpos⟩
          · exact ⟨_, List.mem_flatMap.mpr
              ⟨p, hp, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩, hxp, hle⟩
      · exact h_root.elim
    · exact hdirect (Or.inl (Or.inr h_exp))
    · exact hdirect (Or.inr h_log)

private lemma isQFDefinableIn_list_biUnion {F : Real.FunctionFamily} {n : ℕ} {α : Type*}
    (l : List α) (S : α → Set (Fin n → ℝ)) (hS : ∀ a ∈ l, IsQFDefinableIn F (S a)) :
    IsQFDefinableIn F {x : Fin n → ℝ | ∃ a ∈ l, x ∈ S a} := by
  induction l with
  | nil => exact IsQFDefinableIn.empty.of_eq (by ext x; simp)
  | cons a t ih =>
    have h1 := hS a (List.mem_cons_self ..)
    have h2 := ih (fun b hb ↦ hS b (List.mem_cons_of_mem a hb))
    exact (h1.union h2).of_eq (by ext x; simp)

private lemma isQFDefinableIn_anExpLog_of_anStarExpLog {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn anStarExpLogFamily S) : IsQFDefinableIn anExpLogFamily S := by
  induction hS with
  | @sublevel f g hf hg =>
    obtain ⟨l₁, hl₁, hc₁⟩ := isPiecewiseTermFun_anExpLog_of_anStarExpLog hf
    obtain ⟨l₂, hl₂, hc₂⟩ := isPiecewiseTermFun_anExpLog_of_anStarExpLog hg
    let pairs := l₁.flatMap fun p ↦ l₂.map fun q ↦ (p, q)
    have hU : IsQFDefinableIn anExpLogFamily
        {x : Fin n → ℝ | ∃ pq ∈ pairs, x ∈ pq.1.1 ∩ pq.2.1 ∩ basicSublevelSet pq.1.2 pq.2.2} := by
      refine isQFDefinableIn_list_biUnion pairs _ fun pq hpq ↦ ?_
      obtain ⟨p, hp, hpq⟩ := List.mem_flatMap.mp hpq
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpq
      obtain ⟨hpQ, hpT, _⟩ := hl₁ p hp
      obtain ⟨hqQ, hqT, _⟩ := hl₂ q hq
      exact (hpQ.inter hqQ).inter (IsQFDefinableIn.sublevel hpT hqT)
    refine hU.of_eq (Set.ext fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_basicSublevelSet_iff]
    constructor
    · rintro ⟨⟨p, q⟩, hpq, ⟨hxp, hxq⟩, hle⟩
      obtain ⟨p', hp', hpq⟩ := List.mem_flatMap.mp hpq
      obtain ⟨q', hq', heq⟩ := List.mem_map.mp hpq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [(hl₁ p' hp').2.2 x hxp, (hl₂ q' hq').2.2 x hxq]
      exact hle
    · intro hle
      obtain ⟨p, hp, hxp⟩ := hc₁ x
      obtain ⟨q, hq, hxq⟩ := hc₂ x
      refine ⟨(p, q), List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩,
        ⟨hxp, hxq⟩, ?_⟩
      rw [← (hl₁ p hp).2.2 x hxp, ← (hl₂ q hq).2.2 x hxq]
      exact hle
  | empty => exact IsQFDefinableIn.empty
  | univ => exact IsQFDefinableIn.univ
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

public section

/-- **Quantifier Elimination for $\mathbb{R}_{\mathrm{an},\exp,\log}$**
(van den Dries–Macintyre–Marker 1994, Corollary 4.7): the complete theory of $\mathbb{R}$ in
`realExpansion anExpLogFamily` admits full quantifier elimination. -/
theorem hasQuantifierElimination_anExpLogFamily :
    (realExpansionTheory anExpLogFamily).HasQuantifierElimination := by
  rw [realExpansionTheory_def, ← Structure.hasQuantifierElimination_iff_completeTheory,
    Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  let S : Set (Fin (k + n) → ℝ) := {z | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  have hS_def : (Set.univ : Set ℝ).Definable L_anExpLog S := by
    have h0 : (∅ : Set ℝ).Definable L_anExpLog S := by
      rw [Set.empty_definable_iff]
      let ψ₁ : L_anExpLog.Formula (Fin (k + n)) :=
        φ.toFormula.relabel finSumFinEquiv
      refine ⟨ψ₁, Set.ext fun z ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, S, ψ₁, Formula.realize_relabel,
        BoundedFormula.realize_toFormula]
      have h1 : (z ∘ finSumFinEquiv) ∘ Sum.inl = z ∘ Fin.castAdd n := funext fun i ↦ by simp
      have h2 : (z ∘ finSumFinEquiv) ∘ Sum.inr = z ∘ Fin.natAdd k := funext fun j ↦ by simp
      rw [h1, h2]
    exact h0.mono (Set.empty_subset _)
  have hS_star : IsQFDefinableIn anStarExpLogFamily S :=
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_anStarExpLogFamily).mp
      (realExpansion_definable_mono anExpLogFamily_subset_anStarExpLogFamily hS_def)
  have hS_qf : IsQFDefinableIn anExpLogFamily S :=
    isQFDefinableIn_anExpLog_of_anStarExpLog hS_star
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hS_qf)
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : L_anExpLog.BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ g).castLE, fun v xs ↦ ?_⟩
  have hmem : Fin.append v xs ∈ S ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append v xs)
  have hS_app : Fin.append v xs ∈ S ↔ φ.Realize v xs := by
    change φ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
    rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
      show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
  exact hS_app.symm.trans (hmem.trans (realize_relabel_addCases ψ₀ v xs).symm)

end

/-! ### 4. O-Minimality via Compactness and Sharp Same-Cut Embeddings Over `ℝ` -/

private noncomputable abbrev L_expLogC := L_expLog[[Unit]]
private noncomputable abbrev ιC : L_expLog →ᴸ L_expLogC := L_expLog.lhomWithConstants Unit
private noncomputable def cTermC : L_expLogC.Term Empty :=
  Constants.term (Sum.inr () : L_expLogC.Constants)
private noncomputable def rTermC (r : ℝ) : L_expLogC.Term Empty :=
  Term.func (Sum.inl (RealExpansionFunc.constSym r : L_expLog.Functions 0)) Fin.elim0

private noncomputable def ltSentC (r : ℝ) : L_expLogC.Sentence :=
  Relations.formula₂ (Sum.inl RealExpansionRel.leSym : L_expLogC.Relations 2) (rTermC r) cTermC ⊓
    (Term.equal (rTermC r) cTermC).not

private noncomputable def gtSentC (s : ℝ) : L_expLogC.Sentence :=
  Relations.formula₂ (Sum.inl RealExpansionRel.leSym : L_expLogC.Relations 2) cTermC (rTermC s) ⊓
    (Term.equal cTermC (rTermC s)).not

private noncomputable def evalSentC (θ : L_expLog.Formula (Fin 1)) : L_expLogC.Sentence :=
  (ιC.onFormula θ).subst (fun _ ↦ cTermC)

private lemma realize_rel_le_pair {K : Type*}
    [L_expLog.Structure K] [FirstOrder.Language.Structure L_expLogC K]
    [hExp : ιC.IsExpansionOn K] (t₁ t₂ : L_expLogC.Term Empty) :
    K ⊨ (Relations.formula₂ (Sum.inl RealExpansionRel.leSym : L_expLogC.Relations 2) t₁ t₂ ⊓
      (Term.equal t₁ t₂).not) ↔
      RelMap (L := L_expLog) RealExpansionRel.leSym
        ![t₁.realize (default : Empty → K), t₂.realize (default : Empty → K)] ∧
        t₁.realize (default : Empty → K) ≠ t₂.realize (default : Empty → K) := by
  rw [Sentence.realize_inf, Sentence.realize_not]
  refine and_congr ?_ (not_congr ?_)
  · exact (Formula.realize_rel₂ (R := (Sum.inl RealExpansionRel.leSym : L_expLogC.Relations 2))
      (t₁ := t₁) (t₂ := t₂) (v := (default : Empty → K))).trans
      (iff_of_eq (hExp.map_onRelation RealExpansionRel.leSym _))
  · exact Formula.realize_equal (t₁ := t₁) (t₂ := t₂) (x := (default : Empty → K))

private lemma realize_rTermC {K : Type*}
    [L_expLog.Structure K] [FirstOrder.Language.Structure L_expLogC K]
    [hExp : ιC.IsExpansionOn K] (r : ℝ) :
    Term.realize (L := L_expLogC) (M := K) (default : Empty → K) (rTermC r) =
      funMap (L := L_expLog) (RealExpansionFunc.constSym r) Fin.elim0 :=
  Eq.trans
    (congrArg (funMap (L := L_expLogC)
      (Sum.inl (RealExpansionFunc.constSym r : L_expLog.Functions 0))) (Subsingleton.elim _ _))
    (hExp.map_onFunction (RealExpansionFunc.constSym r : L_expLog.Functions 0) Fin.elim0)

private lemma exists_model_realizing_cut (Lset Uset : Set ℝ) (θ : L_expLog.Formula (Fin 1))
    (hfin : ∀ (A B : List ℝ), (∀ r ∈ A, r ∈ Lset) → (∀ s ∈ B, s ∈ Uset) →
      ∃ x : ℝ, (∀ r ∈ A, r < x) ∧ (∀ s ∈ B, x < s) ∧ θ.Realize ![x]) :
    ∃ (M : Type) (_ : L_expLog.Structure M) (_ : Nonempty M) (_ : M ⊨ T_expLog)
      (_ : LinearOrder M) (_ : Field M) (_ : IsStrictOrderedRing M)
      (_ : L_expLog.OrderedStructure M) (_ : RealExpansionField anStarExpLogFamily M)
      (_ : (realExpansion anStarFamily).Structure M) (_ : anStarToExpLog.IsExpansionOn M)
      (a : M),
      (∀ r ∈ Lset, dmmEmbed anStarExpLogFamily M r < a) ∧
      (∀ s ∈ Uset, a < dmmEmbed anStarExpLogFamily M s) ∧
      θ.Realize ![a] := by
  let Tcut : L_expLogC.Theory :=
    ιC.onTheory T_expLog ∪ (ltSentC '' Lset) ∪ (gtSentC '' Uset) ∪ {evalSentC θ}
  have hfsat : Tcut.IsFinitelySatisfiable := by
    intro Δ hΔ
    have hlist : ∀ l : List L_expLogC.Sentence, (∀ τ ∈ l, τ ∈ Tcut) →
        ∃ (A B : List ℝ), (∀ r ∈ A, r ∈ Lset) ∧ (∀ s ∈ B, s ∈ Uset) ∧
          ∀ τ ∈ l, τ ∈ ιC.onTheory T_expLog ∨ (∃ r ∈ A, τ = ltSentC r) ∨
            (∃ s ∈ B, τ = gtSentC s) ∨ τ = evalSentC θ := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨[], [], fun _ h ↦ (by cases h), fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
      | cons τ t ih =>
        intro hmem
        obtain ⟨A, B, hAL, hBU, hcov⟩ := ih (fun σ hσ ↦ hmem σ (List.mem_cons_of_mem τ hσ))
        have hτ : τ ∈ Tcut := hmem τ (List.mem_cons_self ..)
        rcases hτ with ((hT | ⟨r, hrL, rfl⟩) | ⟨s, hsU, rfl⟩) | hθeq
        · refine ⟨A, B, hAL, hBU, fun σ hσ ↦ ?_⟩
          rcases List.mem_cons.mp hσ with rfl | hσt
          · exact Or.inl hT
          · exact hcov σ hσt
        · refine ⟨r :: A, B, fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | huA
              · exact hrL
              · exact hAL u huA,
            hBU, fun σ hσ ↦ ?_⟩
          rcases List.mem_cons.mp hσ with rfl | hσt
          · exact Or.inr (Or.inl ⟨r, List.mem_cons_self .., rfl⟩)
          · rcases hcov σ hσt with h1 | ⟨r', hr', h2⟩ | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨r', List.mem_cons_of_mem r hr', h2⟩)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr h4))
        · refine ⟨A, s :: B, hAL, fun u hu ↦ by
              rcases List.mem_cons.mp hu with rfl | huB
              · exact hsU
              · exact hBU u huB,
            fun σ hσ ↦ ?_⟩
          rcases List.mem_cons.mp hσ with rfl | hσt
          · exact Or.inr (Or.inr (Or.inl ⟨s, List.mem_cons_self .., rfl⟩))
          · rcases hcov σ hσt with h1 | h2 | ⟨s', hs', h3⟩ | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl ⟨s', List.mem_cons_of_mem s hs', h3⟩))
            · exact Or.inr (Or.inr (Or.inr h4))
        · rw [Set.mem_singleton_iff] at hθeq
          subst hθeq
          refine ⟨A, B, hAL, hBU, fun σ hσ ↦ ?_⟩
          rcases List.mem_cons.mp hσ with rfl | hσt
          · exact Or.inr (Or.inr (Or.inr rfl))
          · exact hcov σ hσt
    obtain ⟨A, B, hAL, hBU, hcov⟩ :=
      hlist Δ.toList (fun τ hτ ↦ hΔ (Finset.mem_toList.mp hτ))
    obtain ⟨x, hAx, hBx, hθx⟩ := hfin A B hAL hBU
    let : (Language.constantsOn Unit).Structure ℝ := constantsOn.structure fun _ ↦ x
    let : L_expLogC.Structure ℝ := L_expLog.sumStructure (Language.constantsOn Unit) ℝ
    have : ιC.IsExpansionOn ℝ := LHom.sumInl_isExpansionOn ℝ
    have hr_eqR : ∀ r : ℝ,
        Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) (rTermC r) = r :=
      fun r ↦ realize_rTermC (K := ℝ) r
    have hc_eqR : Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) cTermC = x := rfl
    have : ℝ ⊨ (Δ : L_expLogC.Theory) := ⟨fun τ hτ ↦ by
      rcases hcov τ (Finset.mem_toList.mpr hτ) with ⟨σ, hσT, rfl⟩ | ⟨r, hrA, rfl⟩ |
          ⟨s, hsB, rfl⟩ | rfl
      · exact (ιC.realize_onSentence ℝ σ).mpr hσT
      · rw [ltSentC, realize_rel_le_pair (K := ℝ)]
        refine ⟨?_, ?_⟩
        · change Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) (rTermC r) ≤
            Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) cTermC
          rw [hr_eqR r, hc_eqR]; exact (hAx r hrA).le
        · change Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) (rTermC r) ≠
            Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) cTermC
          rw [hr_eqR r, hc_eqR]; exact (hAx r hrA).ne
      · rw [gtSentC, realize_rel_le_pair (K := ℝ)]
        refine ⟨?_, ?_⟩
        · change Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) cTermC ≤
            Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) (rTermC s)
          rw [hr_eqR s, hc_eqR]; exact (hBx s hsB).le
        · change Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) cTermC ≠
            Term.realize (L := L_expLogC) (M := ℝ) (default : Empty → ℝ) (rTermC s)
          rw [hr_eqR s, hc_eqR]; exact (hBx s hsB).ne
      · rw [evalSentC, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
          ← Formula.Realize, LHom.realize_onFormula]
        convert hθx using 1
        ext i; fin_cases i; exact hc_eqR⟩
    exact Theory.Model.isSatisfiable ℝ
  obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfsat
  let : L_expLog.Structure M := ιC.reduct M
  have : ιC.IsExpansionOn M := ιC.isExpansionOn_reduct M
  have hM_T : M ⊨ T_expLog :=
    (ιC.onTheory_model T_expLog).mp
      (M.is_model.mono (Set.subset_union_of_subset_left
        (Set.subset_union_of_subset_left Set.subset_union_left _) _))
  have hM_u : M ⊨ T_expLog.universalConsequences := ⟨fun τ hτ ↦ hτ.2.realize_sentence M⟩
  refine with_anStarExpLog_orderedField (M := M) ?_
  intro instLO instF instSOR instOrd instRef instAn hExpAn _ _ _
  let a : M := Term.realize (L := L_expLogC) (M := M) (default : Empty → M) cTermC
  have hr_eq : ∀ r : ℝ,
      Term.realize (L := L_expLogC) (M := M) (default : Empty → M) (rTermC r) =
        dmmEmbed anStarExpLogFamily M r := fun r ↦ by
    rw [realize_rTermC (K := M) r, realEmbed_def]
  have hltM : ∀ r ∈ Lset, dmmEmbed anStarExpLogFamily M r < a := by
    intro r hr
    have hsat : M ⊨ ltSentC r :=
      Theory.realize_sentence_of_mem Tcut
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨r, hr, rfl⟩)))
    obtain ⟨hle, hne⟩ := (realize_rel_le_pair (K := M) (rTermC r) cTermC).mp hsat
    rw [hr_eq r] at hle hne
    exact lt_of_le_of_ne ((relMap_leSym_iff (F := anStarExpLogFamily) _ _).mp hle) hne
  have hgtM : ∀ s ∈ Uset, a < dmmEmbed anStarExpLogFamily M s := by
    intro s hs
    have hsat : M ⊨ gtSentC s :=
      Theory.realize_sentence_of_mem Tcut
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨s, hs, rfl⟩))
    obtain ⟨hle, hne⟩ := (realize_rel_le_pair (K := M) cTermC (rTermC s)).mp hsat
    rw [hr_eq s] at hle hne
    exact lt_of_le_of_ne ((relMap_leSym_iff (F := anStarExpLogFamily) _ _).mp hle) hne
  have hθM : θ.Realize ![a] := by
    have hsat : M ⊨ evalSentC θ :=
      Theory.realize_sentence_of_mem Tcut (Set.mem_union_right _ (Set.mem_singleton _))
    rw [evalSentC, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
      ← Formula.Realize, LHom.realize_onFormula] at hsat
    convert hsat using 1
    ext i; fin_cases i; rfl
  exact ⟨M, inferInstance, inferInstance, hM_T, instLO, instF, instSOR, instOrd, instRef, instAn,
    hExpAn, a, hltM, hgtM, hθM⟩

private lemma not_both_realize_cut (Lset Uset : Set ℝ) (hLU : ∀ r : ℝ, r ∈ Lset ∨ r ∈ Uset)
    (φ : L_expLog.Formula (Fin 1))
    (h1 : ∀ (A B : List ℝ), (∀ r ∈ A, r ∈ Lset) → (∀ s ∈ B, s ∈ Uset) →
      ∃ x : ℝ, (∀ r ∈ A, r < x) ∧ (∀ s ∈ B, x < s) ∧ φ.Realize ![x])
    (h2 : ∀ (A B : List ℝ), (∀ r ∈ A, r ∈ Lset) → (∀ s ∈ B, s ∈ Uset) →
      ∃ x : ℝ, (∀ r ∈ A, r < x) ∧ (∀ s ∈ B, x < s) ∧ ¬ φ.Realize ![x]) :
    False := by
  obtain ⟨M, _, _, _, _, _, _, _, _, _, _, a, hltM, hgtM, hφM⟩ :=
    exists_model_realizing_cut Lset Uset φ h1
  obtain ⟨N, _, _, _, _, _, _, _, _, _, _, a', hltN, hgtN, hnotφN⟩ :=
    exists_model_realizing_cut Lset Uset φ.not fun A B hA hB ↦ by
      obtain ⟨x, hxA, hxB, hnx⟩ := h2 A B hA hB
      exact ⟨x, hxA, hxB, by simpa only [Formula.Realize, BoundedFormula.realize_not] using hnx⟩
  have hM_u : M ⊨ T_expLog.universalConsequences := ⟨fun τ hτ ↦ hτ.2.realize_sentence M⟩
  have hN_u : N ⊨ T_expLog.universalConsequences := ⟨fun τ hτ ↦ hτ.2.realize_sentence N⟩
  have hcut_lt : ∀ r : ℝ,
      dmmEmbed anStarExpLogFamily M r < a ↔ dmmEmbed anStarExpLogFamily N r < a' := fun r ↦ by
    rcases hLU r with hrL | hrU
    · exact iff_of_true (hltM r hrL) (hltN r hrL)
    · exact iff_of_false (not_lt_of_gt (hgtM r hrU)) (not_lt_of_gt (hgtN r hrU))
  have hcut_gt : ∀ r : ℝ,
      a < dmmEmbed anStarExpLogFamily M r ↔ a' < dmmEmbed anStarExpLogFamily N r := fun r ↦ by
    rcases hLU r with hrL | hrU
    · exact iff_of_false (not_lt_of_gt (hltM r hrL)) (not_lt_of_gt (hltN r hrL))
    · exact iff_of_true (hgtM r hrU) (hgtN r hrU)
  obtain ⟨E, g, haE, hga⟩ := exists_embedding_over_reals_of_sameCut hcut_lt hcut_gt
  have hpe := hasQuantifierElimination_anStarExpLogFamily.isPartialElementaryMap g
  have hiff := isPartialElementaryMap_iff.mp hpe 1 φ ![⟨a, haE⟩]
  have hleft : (Subtype.val : ↥(E : Set M) → M) ∘ (![⟨a, haE⟩] : Fin 1 → ↥(E : Set M)) = ![a] :=
    funext fun i ↦ by fin_cases i; rfl
  have hright : (g : ↥(E : Set M) → N) ∘ (![⟨a, haE⟩] : Fin 1 → ↥(E : Set M)) = ![a'] :=
    funext fun i ↦ by fin_cases i; exact hga
  rw [hleft, hright] at hiff
  have hφN : φ.Realize ![a'] := hiff.mp hφM
  exact (BoundedFormula.realize_not.mp hnotφN) hφN

private lemma list_exists_gt (A : List ℝ) : ∃ M : ℝ, ∀ r ∈ A, r ≤ M := by
  induction A with
  | nil => exact ⟨0, fun _ h ↦ (by cases h)⟩
  | cons r t ih =>
    obtain ⟨M, hM⟩ := ih
    exact ⟨max r M, fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | hut
      · exact le_max_left _ _
      · exact (hM u hut).trans (le_max_right _ _)⟩

private lemma list_exists_lt (B : List ℝ) : ∃ m : ℝ, ∀ s ∈ B, m ≤ s := by
  induction B with
  | nil => exact ⟨0, fun _ h ↦ (by cases h)⟩
  | cons s t ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨min s m, fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | hut
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hm u hut)⟩

private lemma list_exists_pos_below {r₀ : ℝ} (B : List ℝ) (hB : ∀ s ∈ B, r₀ < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ B, r₀ + δ ≤ s := by
  induction B with
  | nil => exact ⟨1, one_pos, fun _ h ↦ (by cases h)⟩
  | cons s t ih =>
    obtain ⟨δ, hδ, ht⟩ := ih (fun u hu ↦ hB u (List.mem_cons_of_mem s hu))
    have hs : 0 < s - r₀ := sub_pos.mpr (hB s (List.mem_cons_self ..))
    refine ⟨min δ (s - r₀), lt_min hδ hs, fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hut
    · linarith [min_le_right δ (u - r₀)]
    · linarith [min_le_left δ (s - r₀), ht u hut]

private lemma list_exists_pos_above {r₀ : ℝ} (A : List ℝ) (hA : ∀ r ∈ A, r < r₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ A, r ≤ r₀ - δ := by
  induction A with
  | nil => exact ⟨1, one_pos, fun _ h ↦ (by cases h)⟩
  | cons r t ih =>
    obtain ⟨δ, hδ, ht⟩ := ih (fun u hu ↦ hA u (List.mem_cons_of_mem r hu))
    have hr : 0 < r₀ - r := sub_pos.mpr (hA r (List.mem_cons_self ..))
    refine ⟨min δ (r₀ - r), lt_min hδ hr, fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hut
    · linarith [min_le_right δ (r₀ - u)]
    · linarith [min_le_left δ (r₀ - r), ht u hut]

private lemma eventually_const_pos_inf (φ : L_expLog.Formula (Fin 1)) :
    ∃ R : ℝ, (∀ x > R, φ.Realize ![x]) ∨ (∀ x > R, ¬ φ.Realize ![x]) := by
  by_contra h
  push Not at h
  refine not_both_realize_cut Set.univ ∅ (fun _ ↦ Or.inl trivial) φ ?_ ?_
  · intro A B _ hB
    obtain ⟨M, hM⟩ := list_exists_gt A
    obtain ⟨x, hxM, hφx⟩ := (h M).2
    exact ⟨x, fun r hr ↦ (hM r hr).trans_lt hxM, fun s hs ↦ False.elim (hB s hs), hφx⟩
  · intro A B _ hB
    obtain ⟨M, hM⟩ := list_exists_gt A
    obtain ⟨x, hxM, hnφx⟩ := (h M).1
    exact ⟨x, fun r hr ↦ (hM r hr).trans_lt hxM, fun s hs ↦ False.elim (hB s hs), hnφx⟩

private lemma eventually_const_neg_inf (φ : L_expLog.Formula (Fin 1)) :
    ∃ R : ℝ, (∀ x < R, φ.Realize ![x]) ∨ (∀ x < R, ¬ φ.Realize ![x]) := by
  by_contra h
  push Not at h
  refine not_both_realize_cut ∅ Set.univ (fun _ ↦ Or.inr trivial) φ ?_ ?_
  · intro A B hA _
    obtain ⟨m, hm⟩ := list_exists_lt B
    obtain ⟨x, hxm, hφx⟩ := (h m).2
    exact ⟨x, fun r hr ↦ False.elim (hA r hr), fun s hs ↦ hxm.trans_le (hm s hs), hφx⟩
  · intro A B hA _
    obtain ⟨m, hm⟩ := list_exists_lt B
    obtain ⟨x, hxm, hnφx⟩ := (h m).1
    exact ⟨x, fun r hr ↦ False.elim (hA r hr), fun s hs ↦ hxm.trans_le (hm s hs), hnφx⟩

private lemma eventually_const_right (φ : L_expLog.Formula (Fin 1)) (r₀ : ℝ) :
    ∃ δ > 0, (∀ x ∈ Set.Ioo r₀ (r₀ + δ), φ.Realize ![x]) ∨
      (∀ x ∈ Set.Ioo r₀ (r₀ + δ), ¬ φ.Realize ![x]) := by
  by_contra h
  push Not at h
  refine not_both_realize_cut (Set.Iic r₀) (Set.Ioi r₀) (fun r ↦ le_or_gt r r₀) φ ?_ ?_
  · intro A B hA hB
    obtain ⟨δ, hδ, hδB⟩ := list_exists_pos_below B hB
    obtain ⟨x, hx, hφx⟩ := (h δ hδ).2
    exact ⟨x, fun r hr ↦ lt_of_le_of_lt (hA r hr) hx.1,
      fun s hs ↦ lt_of_lt_of_le hx.2 (hδB s hs), hφx⟩
  · intro A B hA hB
    obtain ⟨δ, hδ, hδB⟩ := list_exists_pos_below B hB
    obtain ⟨x, hx, hnφx⟩ := (h δ hδ).1
    exact ⟨x, fun r hr ↦ lt_of_le_of_lt (hA r hr) hx.1,
      fun s hs ↦ lt_of_lt_of_le hx.2 (hδB s hs), hnφx⟩

private lemma eventually_const_left (φ : L_expLog.Formula (Fin 1)) (r₀ : ℝ) :
    ∃ δ > 0, (∀ x ∈ Set.Ioo (r₀ - δ) r₀, φ.Realize ![x]) ∨
      (∀ x ∈ Set.Ioo (r₀ - δ) r₀, ¬ φ.Realize ![x]) := by
  by_contra h
  push Not at h
  refine not_both_realize_cut (Set.Iio r₀) (Set.Ici r₀) (fun r ↦ lt_or_ge r r₀) φ ?_ ?_
  · intro A B hA hB
    obtain ⟨δ, hδ, hδA⟩ := list_exists_pos_above A hA
    obtain ⟨x, hx, hφx⟩ := (h δ hδ).2
    exact ⟨x, fun r hr ↦ lt_of_le_of_lt (hδA r hr) hx.1,
      fun s hs ↦ lt_of_lt_of_le hx.2 (hB s hs), hφx⟩
  · intro A B hA hB
    obtain ⟨δ, hδ, hδA⟩ := list_exists_pos_above A hA
    obtain ⟨x, hx, hnφx⟩ := (h δ hδ).1
    exact ⟨x, fun r hr ↦ lt_of_le_of_lt (hδA r hr) hx.1,
      fun s hs ↦ lt_of_lt_of_le hx.2 (hB s hs), hnφx⟩

private lemma isFiniteUnion_inter_const {S I : Set ℝ}
    (hI : I.IsFiniteUnionOfPointsAndIntervals)
    (hconst : (∀ x ∈ I, x ∈ S) ∨ (∀ x ∈ I, x ∉ S)) :
    (S ∩ I).IsFiniteUnionOfPointsAndIntervals := by
  rcases hconst with hsub | hdisj
  · rw [Set.inter_eq_right.mpr hsub]; exact hI
  · have hemp : S ∩ I = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxI⟩ ↦ hdisj x hxI hxS
    rw [hemp]; exact .empty

public section

/-- **O-Minimality of $\mathbb{R}_{\mathrm{an},\exp,\log}^*$**: `realExpansion anStarExpLogFamily`
is first-order o-minimal on `ℝ`. -/
theorem isOMinimal_anStarExpLogFamily :
    (realExpansion anStarExpLogFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro S hS
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hS)
  have hmemS : ∀ x : ℝ, x ∈ S ↔ φ.Realize ![x] := fun x ↦ by
    have h := Set.ext_iff.mp hφ ![x]
    simpa only [Set.mem_ofPred_eq, Matrix.cons_val_zero] using h
  obtain ⟨R₁, hR₁⟩ := eventually_const_pos_inf φ
  obtain ⟨R₂, hR₂⟩ := eventually_const_neg_inf φ
  let R : ℝ := max (max R₁ (-R₂)) 0 + 1
  have hR_ge₁ : R₁ ≤ R := by
    dsimp only [R]; linarith [le_max_left R₁ (-R₂), le_max_left (max R₁ (-R₂)) 0]
  have hR_le₂ : -R ≤ R₂ := by
    dsimp only [R]; linarith [le_max_right R₁ (-R₂), le_max_left (max R₁ (-R₂)) 0]
  have hIoi : (S ∩ Set.Ioi R).IsFiniteUnionOfPointsAndIntervals :=
    isFiniteUnion_inter_const (.Ioi R)
      (hR₁.imp (fun h x hx ↦ (hmemS x).mpr (h x (lt_of_le_of_lt hR_ge₁ hx)))
        (fun h x hx ↦ mt (hmemS x).mp (h x (lt_of_le_of_lt hR_ge₁ hx))))
  have hIio : (S ∩ Set.Iio (-R)).IsFiniteUnionOfPointsAndIntervals :=
    isFiniteUnion_inter_const (.Iio (-R))
      (hR₂.imp (fun h x hx ↦ (hmemS x).mpr (h x (lt_of_lt_of_le hx hR_le₂)))
        (fun h x hx ↦ mt (hmemS x).mp (h x (lt_of_lt_of_le hx hR_le₂))))
  have hloc : ∀ r : ℝ, ∃ ε > 0,
      (S ∩ Set.Ioo (r - ε) (r + ε)).IsFiniteUnionOfPointsAndIntervals := by
    intro r
    obtain ⟨δ₁, hδ₁, hright⟩ := eventually_const_right φ r
    obtain ⟨δ₂, hδ₂, hleft⟩ := eventually_const_left φ r
    let ε : ℝ := min δ₁ δ₂
    have hε : 0 < ε := lt_min hδ₁ hδ₂
    refine ⟨ε, hε, ?_⟩
    have hsplit : S ∩ Set.Ioo (r - ε) (r + ε) =
        (S ∩ Set.Ioo (r - ε) r) ∪ (S ∩ {r}) ∪ (S ∩ Set.Ioo r (r + ε)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxS, hlo, hhi⟩
        rcases lt_trichotomy x r with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨hxS, hlo, hlt⟩)
        · exact Or.inl (Or.inr ⟨hxS, rfl⟩)
        · exact Or.inr ⟨hxS, hgt, hhi⟩
      · rintro ((⟨hxS, hlo, hlt⟩ | ⟨hxS, rfl⟩) | ⟨hxS, hgt, hhi⟩)
        · exact ⟨hxS, hlo, hlt.trans (by linarith)⟩
        · exact ⟨hxS, by linarith, by linarith⟩
        · exact ⟨hxS, (by linarith : r - ε < r).trans hgt, hhi⟩
    rw [hsplit]
    have hL : (S ∩ Set.Ioo (r - ε) r).IsFiniteUnionOfPointsAndIntervals :=
      isFiniteUnion_inter_const (.Ioo (r - ε) r)
        (hleft.imp (fun h x hx ↦ (hmemS x).mpr (h x ⟨by linarith [hx.1, min_le_right δ₁ δ₂], hx.2⟩))
          (fun h x hx ↦ mt (hmemS x).mp (h x ⟨by linarith [hx.1, min_le_right δ₁ δ₂], hx.2⟩)))
    have hR : (S ∩ Set.Ioo r (r + ε)).IsFiniteUnionOfPointsAndIntervals :=
      isFiniteUnion_inter_const (.Ioo r (r + ε))
        (hright.imp (fun h x hx ↦ (hmemS x).mpr (h x ⟨hx.1, by linarith [hx.2, min_le_left δ₁ δ₂]⟩))
          (fun h x hx ↦ mt (hmemS x).mp (h x ⟨hx.1, by linarith [hx.2, min_le_left δ₁ δ₂]⟩)))
    have hC : (S ∩ {r}).IsFiniteUnionOfPointsAndIntervals :=
      Set.IsFiniteUnionOfPointsAndIntervals.of_finite
        ((Set.finite_singleton r).subset Set.inter_subset_right)
    exact (hL.union hC).union hR
  choose ε hε_pos hε_fin using hloc
  let U : ℝ → Set ℝ := fun r ↦ Set.Ioo (r - ε r) (r + ε r)
  have hcov : Set.Icc (-R) R ⊆ ⋃ r : ℝ, U r := fun r _ ↦
    Set.mem_iUnion.mpr ⟨r, by
      dsimp only [U]; exact ⟨by linarith [hε_pos r], by linarith [hε_pos r]⟩⟩
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover U (fun _ ↦ isOpen_Ioo) hcov
  have hS_eq : S = (S ∩ Set.Iio (-R)) ∪ (S ∩ Set.Ioi R) ∪ ⋃ r ∈ t, (S ∩ U r) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro hxS
      rcases lt_or_ge x (-R) with hlo | hge
      · exact Or.inl (Or.inl ⟨hxS, hlo⟩)
      · rcases lt_or_ge R x with hhi | hle
        · exact Or.inl (Or.inr ⟨hxS, hhi⟩)
        · obtain ⟨r, hr_mem, hxr⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨hge, hle⟩)
          exact Or.inr ⟨r, hr_mem, hxS, hxr⟩
    · rintro ((⟨hxS, _⟩ | ⟨hxS, _⟩) | ⟨_, _, hxS, _⟩) <;> exact hxS
  rw [hS_eq]
  exact (hIio.union hIoi).union
    (Set.IsFiniteUnionOfPointsAndIntervals.biUnion_finset t fun r _ ↦ hε_fin r)

/-- **O-Minimality of $\mathbb{R}_{\mathrm{an},\exp,\log}$**: `realExpansion anExpLogFamily` is
first-order o-minimal on `ℝ`. -/
theorem isOMinimal_anExpLogFamily :
    (realExpansion anExpLogFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro S hS
  exact isOMinimal_anStarExpLogFamily.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono anExpLogFamily_subset_anStarExpLogFamily hS)

/-- **O-Minimality of $\mathbb{R}_{\mathrm{an},\exp}$**: `realExpansion anExpFamily` is first-order
o-minimal on `ℝ`. -/
theorem isOMinimal_anExpFamily :
    (realExpansion anExpFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro S hS
  exact isOMinimal_anExpLogFamily.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono (fun _ _ hf ↦ Or.inl hf) hS)

end

/-! ### 5. Logarithm Unnesting, Existential Complement Closure, and Model Completeness -/

private lemma isExistentialDefinableIn_preimage_coord {F : Real.FunctionFamily} {n k : ℕ}
    {S : Set (Fin k → ℝ)} (hS : IsExistentialDefinableIn F S) (σ : Fin k → Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x ∘ σ ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  let τ : Fin (k + m) → Fin (n + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m (σ i)) (fun j ↦ Fin.natAdd n j)
  refine ⟨m, _, hA.preimage_coord τ, Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ ?_
  have hcomp : Fin.append x y ∘ τ = Fin.append (x ∘ σ) y := by
    ext u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [τ]
  rw [hcomp]

private lemma isExistentialDefinableIn_fin_iInter {F : Real.FunctionFamily} {n : ℕ} :
    ∀ {k : ℕ} (S : Fin k → Set (Fin n → ℝ)),
      (∀ j, IsExistentialDefinableIn F (S j)) →
      IsExistentialDefinableIn F {x : Fin n → ℝ | ∀ j : Fin k, x ∈ S j}
  | 0, _, _ => IsExistentialDefinableIn.univ.of_eq (by ext x; simp)
  | k + 1, S, hS => by
    have h0 := hS 0
    have ht := isExistentialDefinableIn_fin_iInter (fun j : Fin k ↦ S j.succ) (fun j ↦ hS j.succ)
    exact (h0.inter ht).of_eq (by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ])

private lemma expUnaryFun_mem_anExp : expUnaryFun ∈ anExpFamily 1 :=
  Or.inr expUnaryFun_mem_expFunctionFamily

private lemma isExistentialDefinableIn_anExp_binOp_graph {m : ℕ} (op : ℝ → ℝ → ℝ)
    (hop : IsTermFun anExpFamily
      (fun w : Fin (m + 1 + 2) → ℝ ↦
        op (w (Fin.natAdd (m + 1) 0)) (w (Fin.natAdd (m + 1) 1))))
    {f₁ f₂ : (Fin m → ℝ) → ℝ}
    (ih₁ : IsExistentialDefinableIn anExpFamily
      {z : Fin (m + 1) → ℝ | f₁ (z ∘ Fin.castSucc) = z (Fin.last m)})
    (ih₂ : IsExistentialDefinableIn anExpFamily
      {z : Fin (m + 1) → ℝ | f₂ (z ∘ Fin.castSucc) = z (Fin.last m)}) :
    IsExistentialDefinableIn anExpFamily
      {z : Fin (m + 1) → ℝ |
        op (f₁ (z ∘ Fin.castSucc)) (f₂ (z ∘ Fin.castSucc)) = z (Fin.last m)} := by
  let σ₁ : Fin (m + 1) → Fin (m + 1 + 2) :=
    Fin.lastCases (Fin.natAdd (m + 1) 0) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let σ₂ : Fin (m + 1) → Fin (m + 1 + 2) :=
    Fin.lastCases (Fin.natAdd (m + 1) 1) (fun i ↦ Fin.castAdd 2 i.castSucc)
  have h1 := isExistentialDefinableIn_preimage_coord ih₁ σ₁
  have h2 := isExistentialDefinableIn_preimage_coord ih₂ σ₂
  have h3 : IsExistentialDefinableIn anExpFamily
      {w : Fin (m + 1 + 2) → ℝ |
        op (w (Fin.natAdd (m + 1) 0)) (w (Fin.natAdd (m + 1) 1)) =
          w (Fin.castAdd 2 (Fin.last m))} :=
    IsExistentialDefinableIn.of_isQFDefinableIn
      (IsQFDefinableIn.eqLocus hop (IsTermFun.proj (Fin.castAdd 2 (Fin.last m))))
  refine ((h1.inter h2).inter h3).proj_append.of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have hσ₁ : ∀ u : Fin 2 → ℝ, (Fin.append z u ∘ σ₁) ∘ Fin.castSucc = z ∘ Fin.castSucc :=
    fun u ↦ funext fun i ↦ by simp [σ₁]
  have hσ₂ : ∀ u : Fin 2 → ℝ, (Fin.append z u ∘ σ₂) ∘ Fin.castSucc = z ∘ Fin.castSucc :=
    fun u ↦ funext fun i ↦ by simp [σ₂]
  constructor
  · rintro ⟨u, ⟨hu₁, hu₂⟩, hop_eq⟩
    rw [hσ₁ u] at hu₁
    rw [hσ₂ u] at hu₂
    simp only [Function.comp_apply, σ₁, σ₂, Fin.lastCases_last, Fin.append_right,
      Fin.append_left] at hu₁ hu₂ hop_eq
    rw [hu₁, hu₂, hop_eq]
  · intro heq
    refine ⟨![f₁ (z ∘ Fin.castSucc), f₂ (z ∘ Fin.castSucc)], ⟨?_, ?_⟩, ?_⟩
    · rw [hσ₁]; simp [σ₁]
    · rw [hσ₂]; simp [σ₂]
    · simpa using heq

private lemma isExistentialDefinableIn_anExp_graph {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun anExpLogFamily f) :
    IsExistentialDefinableIn anExpFamily
      {z : Fin (n + 1) → ℝ | f (z ∘ Fin.castSucc) = z (Fin.last n)} := by
  induction hf with
  | proj i =>
    exact IsExistentialDefinableIn.of_isQFDefinableIn
      (IsQFDefinableIn.eqLocus (IsTermFun.proj i.castSucc) (IsTermFun.proj (Fin.last n)))
  | const r =>
    exact IsExistentialDefinableIn.of_isQFDefinableIn
      (IsQFDefinableIn.eqLocus (IsTermFun.const r) (IsTermFun.proj (Fin.last n)))
  | add _ _ ih₁ ih₂ =>
    exact isExistentialDefinableIn_anExp_binOp_graph (· + ·)
      ((IsTermFun.proj (Fin.natAdd (n + 1) 0)).add (IsTermFun.proj (Fin.natAdd (n + 1) 1)))
      ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    exact isExistentialDefinableIn_anExp_binOp_graph (· * ·)
      ((IsTermFun.proj (Fin.natAdd (n + 1) 0)).mul (IsTermFun.proj (Fin.natAdd (n + 1) 1)))
      ih₁ ih₂
  | @apply k h hh g _ ih =>
    rcases hh with h_anExp | h_log
    · let σ (j : Fin k) : Fin (n + 1) → Fin (n + 1 + k) :=
        Fin.lastCases (Fin.natAdd (n + 1) j) (fun i ↦ Fin.castAdd k i.castSucc)
      have hall : IsExistentialDefinableIn anExpFamily
          {w : Fin (n + 1 + k) → ℝ | ∀ j : Fin k,
            w ∘ σ j ∈ {z : Fin (n + 1) → ℝ | g j (z ∘ Fin.castSucc) = z (Fin.last n)}} :=
        isExistentialDefinableIn_fin_iInter _ fun j ↦
          isExistentialDefinableIn_preimage_coord (ih j) (σ j)
      have htop : IsExistentialDefinableIn anExpFamily
          {w : Fin (n + 1 + k) → ℝ |
            h (fun j ↦ w (Fin.natAdd (n + 1) j)) = w (Fin.castAdd k (Fin.last n))} :=
        IsExistentialDefinableIn.of_isQFDefinableIn
          (IsQFDefinableIn.eqLocus
            (IsTermFun.apply h h_anExp _ fun j ↦ IsTermFun.proj (Fin.natAdd (n + 1) j))
            (IsTermFun.proj (Fin.castAdd k (Fin.last n))))
      refine (hall.inter htop).proj_append.of_eq (Set.ext fun z ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      have hσ : ∀ (u : Fin k → ℝ) (j : Fin k),
          (Fin.append z u ∘ σ j) ∘ Fin.castSucc = z ∘ Fin.castSucc :=
        fun u j ↦ funext fun i ↦ by simp [σ]
      constructor
      · rintro ⟨u, hu, hh_eq⟩
        have hu' : ∀ j, g j (z ∘ Fin.castSucc) = u j := fun j ↦ by
          have hj := hu j
          rw [hσ u j] at hj
          simpa [σ] using hj
        simp only [Fin.append_right, Fin.append_left] at hh_eq
        rw [← hh_eq]
        exact congrArg h (funext hu')
      · intro heq
        refine ⟨fun j ↦ g j (z ∘ Fin.castSucc), fun j ↦ ?_, ?_⟩
        · rw [hσ]; simp [σ]
        · simpa using heq
    · rcases k with _ | _ | k
      · exact h_log.elim
      · have heqh : h = logUnaryFun := mem_logFunctionFamily_one_iff.mp h_log
        subst heqh
        let σ₀ : Fin (n + 1) → Fin (n + 1 + 1) :=
          Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc)
        have harg := isExistentialDefinableIn_preimage_coord (ih 0) σ₀
        have hexp_term : IsTermFun anExpFamily
            (fun w : Fin (n + 1 + 1) → ℝ ↦ Real.exp (w (Fin.last n).castSucc)) :=
          IsTermFun.apply expUnaryFun expUnaryFun_mem_anExp
            (fun _ ↦ fun w ↦ w (Fin.last n).castSucc)
            (fun _ ↦ IsTermFun.proj (Fin.last n).castSucc)
        have hpos_branch : IsQFDefinableIn anExpFamily
            ({w : Fin (n + 1 + 1) → ℝ | 0 < w (Fin.last (n + 1))} ∩
              {w : Fin (n + 1 + 1) → ℝ |
                Real.exp (w (Fin.last n).castSucc) = w (Fin.last (n + 1))}) :=
          (IsQFDefinableIn.ltLocus IsTermFun.zero (IsTermFun.proj (Fin.last (n + 1)))).inter
            (IsQFDefinableIn.eqLocus hexp_term (IsTermFun.proj (Fin.last (n + 1))))
        have hnp_branch : IsQFDefinableIn anExpFamily
            (basicSublevelSet (fun w : Fin (n + 1 + 1) → ℝ ↦ w (Fin.last (n + 1))) (fun _ ↦ 0) ∩
              {w : Fin (n + 1 + 1) → ℝ | w (Fin.last n).castSucc = 0}) :=
          (IsQFDefinableIn.sublevel (IsTermFun.proj (Fin.last (n + 1))) IsTermFun.zero).inter
            (IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.last n).castSucc) IsTermFun.zero)
        have hrel : IsExistentialDefinableIn anExpFamily _ :=
          IsExistentialDefinableIn.of_isQFDefinableIn (hpos_branch.union hnp_branch)
        refine (harg.inter hrel).proj_snoc.of_eq (Set.ext fun z ↦ ?_)
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, mem_basicSublevelSet_iff]
        have hσ₀ : ∀ t : ℝ, (Fin.snoc z t ∘ σ₀) ∘ Fin.castSucc = z ∘ Fin.castSucc :=
          fun t ↦ funext fun i ↦ by simp [σ₀]
        constructor
        · rintro ⟨t, ht_arg, ⟨ht_pos, hexp⟩ | ⟨ht_le, hy0⟩⟩
          · rw [hσ₀ t] at ht_arg
            simp only [Function.comp_apply, σ₀, Fin.lastCases_last, Fin.snoc_last,
              Fin.snoc_castSucc] at ht_arg ht_pos hexp
            rw [logUnaryFun_of_pos (x := fun j ↦ g j (z ∘ Fin.castSucc)) (ht_arg.symm ▸ ht_pos),
              ht_arg, ← hexp, Real.log_exp]
          · rw [hσ₀ t] at ht_arg
            simp only [Function.comp_apply, σ₀, Fin.lastCases_last, Fin.snoc_last,
              Fin.snoc_castSucc] at ht_arg ht_le hy0
            rw [logUnaryFun_of_nonpos (x := fun j ↦ g j (z ∘ Fin.castSucc)) (ht_arg.symm ▸ ht_le),
              hy0]
        · intro heq
          refine ⟨g 0 (z ∘ Fin.castSucc), ?_, ?_⟩
          · rw [hσ₀]; simp [σ₀]
          · rcases lt_or_ge 0 (g 0 (z ∘ Fin.castSucc)) with hpos | hle
            · left
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              refine ⟨hpos, ?_⟩
              have hlog : Real.log (g 0 (z ∘ Fin.castSucc)) = z (Fin.last n) := by
                rwa [logUnaryFun_of_pos (x := fun j ↦ g j (z ∘ Fin.castSucc)) hpos] at heq
              rw [← hlog, Real.exp_log hpos]
            · right
              simp only [Fin.snoc_last, Fin.snoc_castSucc]
              refine ⟨hle, ?_⟩
              have hlog : (0 : ℝ) = z (Fin.last n) := by
                rwa [logUnaryFun_of_nonpos (x := fun j ↦ g j (z ∘ Fin.castSucc)) hle] at heq
              exact hlog.symm
      · exact h_log.elim

private lemma isExistentialDefinableIn_anExp_and_compl_of_qf_anExpLog {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn anExpLogFamily S) :
    IsExistentialDefinableIn anExpFamily S ∧ IsExistentialDefinableIn anExpFamily Sᶜ := by
  induction hS with
  | @sublevel f g hf hg =>
    let σ₁ : Fin (n + 1) → Fin (n + 2) :=
      Fin.lastCases (Fin.natAdd n 0) (fun i ↦ Fin.castAdd 2 i)
    let σ₂ : Fin (n + 1) → Fin (n + 2) :=
      Fin.lastCases (Fin.natAdd n 1) (fun i ↦ Fin.castAdd 2 i)
    have h1 := isExistentialDefinableIn_preimage_coord (isExistentialDefinableIn_anExp_graph hf) σ₁
    have h2 := isExistentialDefinableIn_preimage_coord (isExistentialDefinableIn_anExp_graph hg) σ₂
    have hσ₁ : ∀ (x : Fin n → ℝ) (u : Fin 2 → ℝ), (Fin.append x u ∘ σ₁) ∘ Fin.castSucc = x :=
      fun x u ↦ funext fun i ↦ by simp [σ₁]
    have hσ₂ : ∀ (x : Fin n → ℝ) (u : Fin 2 → ℝ), (Fin.append x u ∘ σ₂) ∘ Fin.castSucc = x :=
      fun x u ↦ funext fun i ↦ by simp [σ₂]
    constructor
    · have hle : IsExistentialDefinableIn anExpFamily
          (basicSublevelSet (fun w : Fin (n + 2) → ℝ ↦ w (Fin.natAdd n 0))
            (fun w : Fin (n + 2) → ℝ ↦ w (Fin.natAdd n 1))) :=
        IsExistentialDefinableIn.of_isQFDefinableIn
          (IsQFDefinableIn.sublevel (IsTermFun.proj (Fin.natAdd n 0))
            (IsTermFun.proj (Fin.natAdd n 1)))
      refine ((h1.inter h2).inter hle).proj_append.of_eq (Set.ext fun x ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_basicSublevelSet_iff]
      constructor
      · rintro ⟨u, ⟨hu₁, hu₂⟩, huv⟩
        rw [hσ₁ x u] at hu₁
        rw [hσ₂ x u] at hu₂
        simp only [Function.comp_apply, σ₁, σ₂, Fin.lastCases_last, Fin.append_right] at hu₁ hu₂ huv
        rw [hu₁, hu₂]; exact huv
      · intro hfg
        refine ⟨![f x, g x], ⟨?_, ?_⟩, ?_⟩
        · rw [hσ₁]; simp [σ₁]
        · rw [hσ₂]; simp [σ₂]
        · simpa using hfg
    · have hlt : IsExistentialDefinableIn anExpFamily
          {w : Fin (n + 2) → ℝ | w (Fin.natAdd n 1) < w (Fin.natAdd n 0)} :=
        IsExistentialDefinableIn.of_isQFDefinableIn
          (IsQFDefinableIn.ltLocus (IsTermFun.proj (Fin.natAdd n 1))
            (IsTermFun.proj (Fin.natAdd n 0)))
      refine ((h1.inter h2).inter hlt).proj_append.of_eq (Set.ext fun x ↦ ?_)
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_basicSublevelSet_iff,
        not_le]
      constructor
      · rintro ⟨u, ⟨hu₁, hu₂⟩, huv⟩
        rw [hσ₁ x u] at hu₁
        rw [hσ₂ x u] at hu₂
        simp only [Function.comp_apply, σ₁, σ₂, Fin.lastCases_last, Fin.append_right] at hu₁ hu₂ huv
        rw [hu₁, hu₂]; exact huv
      · intro hgf
        refine ⟨![f x, g x], ⟨?_, ?_⟩, ?_⟩
        · rw [hσ₁]; simp [σ₁]
        · rw [hσ₂]; simp [σ₂]
        · simpa using hgf
  | empty =>
    exact ⟨IsExistentialDefinableIn.empty,
      IsExistentialDefinableIn.univ.of_eq Set.compl_empty.symm⟩
  | univ =>
    exact ⟨IsExistentialDefinableIn.univ,
      IsExistentialDefinableIn.empty.of_eq Set.compl_univ.symm⟩
  | compl _ ih => exact ⟨ih.2, ih.1.of_eq (compl_compl _).symm⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.union ih₂.1, (ih₁.2.inter ih₂.2).of_eq (Set.compl_union _ _).symm⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.inter ih₂.1, (ih₁.2.union ih₂.2).of_eq (Set.compl_inter _ _).symm⟩

private lemma realize_alls_relabel_inr {L : Language} {K : Type*} [L.Structure K] {k : ℕ}
    (θ : L.Formula (Fin k)) :
    K ⊨ (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) θ).alls ↔
      ∀ v : Fin k → K, θ.Realize v := by
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_relabel, Sum.elim_comp_inr, Formula.Realize]
  refine ⟨fun h v ↦ ?_, fun h tup ↦ ?_⟩
  · have hv := h (v ∘ Fin.cast (Nat.add_zero k))
    have hcomp : (v ∘ Fin.cast (Nat.add_zero k)) ∘ Fin.castAdd 0 = v := by ext i; rfl
    rw [hcomp] at hv
    exact (congrArg (BoundedFormula.Realize θ v) (Subsingleton.elim _ _)).mp hv
  · exact (congrArg (BoundedFormula.Realize θ _) (Subsingleton.elim _ _)).mpr (h _)

public section

/-- `ℝ`-definable subsets of `Fin n → ℝ` coincide in `realExpansion anExpFamily` and
`realExpansion anExpLogFamily`. -/
theorem definable_anExp_iff_anExpLog {n : ℕ} {S : Set (Fin n → ℝ)} :
    (Set.univ : Set ℝ).Definable (realExpansion anExpFamily) S ↔
      (Set.univ : Set ℝ).Definable (realExpansion anExpLogFamily) S := by
  constructor
  · exact realExpansion_definable_mono (fun _ _ hf ↦ Or.inl hf)
  · intro hS
    have hqf : IsQFDefinableIn anExpLogFamily S :=
      (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
        hasQuantifierElimination_anExpLogFamily).mp hS
    exact (isExistentialDefinableIn_anExp_and_compl_of_qf_anExpLog hqf).1.definable_univ

/-- Existentially definable subsets of `Fin n → ℝ` in `Real.anExpFamily` are closed under
complement. -/
theorem isExistentialDefinableIn_anExp_compl (n : ℕ) (S : Set (Fin n → ℝ))
    (hS : IsExistentialDefinableIn anExpFamily S) :
    IsExistentialDefinableIn anExpFamily Sᶜ := by
  have hdef : (Set.univ : Set ℝ).Definable L_anExpLog Sᶜ :=
    (definable_anExp_iff_anExpLog.mp hS.definable_univ).compl
  have hqf : IsQFDefinableIn anExpLogFamily Sᶜ :=
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_anExpLogFamily).mp hdef
  exact (isExistentialDefinableIn_anExp_and_compl_of_qf_anExpLog hqf).1

/-- **Model Completeness of $\mathbb{R}_{\mathrm{an},\exp}$**
(van den Dries–Macintyre–Marker 1994, Theorem 4.2): every embedding between models of
`realExpansionTheory anExpFamily` is elementary. -/
theorem isModelComplete_anExpFamily :
    (realExpansionTheory anExpFamily).IsModelComplete := by
  intro M N f
  have hfwd : ∀ (k : ℕ) (φ : L_anExp.Formula (Fin k)) (a : Fin k → M),
      φ.Realize a → φ.Realize (f ∘ a) := by
    intro k φ a hφa
    let S : Set (Fin k → ℝ) := {x | φ.Realize x}
    have hS_def : (Set.univ : Set ℝ).Definable L_anExp S :=
      (Set.empty_definable_iff.mpr ⟨φ, rfl⟩).mono (Set.empty_subset _)
    have hS_ex : IsExistentialDefinableIn anExpFamily S :=
      (hasExistentialDefinableElimination_iff_compl_closed.mpr
        isExistentialDefinableIn_anExp_compl) k S hS_def
    rcases hS_ex with ⟨m, A, hA, hSA⟩
    obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
      ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hA)
    let g : Fin (k + m) → Fin k ⊕ Fin m := Fin.addCases Sum.inl Sum.inr
    let ψ : L_anExp.BoundedFormula (Fin k) m :=
      (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero m).le
    have hψ_qf : ψ.IsQF := (hψ₀.relabel g).castLE
    let σ : L_anExp.Sentence :=
      (BoundedFormula.relabel (Sum.inr : Fin k → Empty ⊕ Fin k) (φ.iff ψ.exs)).alls
    have hσR : ℝ ⊨ σ := by
      rw [realize_alls_relabel_inr]
      intro x
      rw [Formula.Realize, BoundedFormula.realize_iff, ← Formula.Realize, ← Formula.Realize,
        BoundedFormula.realize_exs]
      have hxS : φ.Realize x ↔ ∃ y : Fin m → ℝ, Fin.append x y ∈ A := by
        simpa only [S, Set.mem_ofPred_eq] using Set.ext_iff.mp hSA x
      refine hxS.trans (exists_congr fun y ↦ ?_)
      have hyA : Fin.append x y ∈ A ↔ Formula.Realize ψ₀ (Fin.append x y) := by
        simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append x y)
      exact hyA.trans (realize_relabel_addCases ψ₀ x y).symm
    have hσM : M ⊨ σ := Theory.realize_sentence_of_mem (realExpansionTheory anExpFamily) hσR
    have hσN : N ⊨ σ := Theory.realize_sentence_of_mem (realExpansionTheory anExpFamily) hσR
    have hiffM : φ.Realize a ↔ ψ.exs.Realize a := by
      have h := (realize_alls_relabel_inr _).mp hσM a
      simpa only [Formula.Realize, BoundedFormula.realize_iff] using h
    have hiffN : φ.Realize (f ∘ a) ↔ ψ.exs.Realize (f ∘ a) := by
      have h := (realize_alls_relabel_inr _).mp hσN (f ∘ a)
      simpa only [Formula.Realize, BoundedFormula.realize_iff] using h
    obtain ⟨ys, hys⟩ := BoundedFormula.realize_exs.mp (hiffM.mp hφa)
    have hysN : ψ.Realize (f ∘ a) (f ∘ ys) := (hψ_qf.realize_embedding f).mpr hys
    exact hiffN.mpr (BoundedFormula.realize_exs.mpr ⟨f ∘ ys, hysN⟩)
  refine ⟨⟨f, fun k φ a ↦ ⟨fun hfa ↦ ?_, hfwd k φ a⟩⟩, rfl⟩
  by_contra hna
  have hnot_a : φ.not.Realize a := by
    simpa only [Formula.Realize, BoundedFormula.realize_not] using hna
  exact (BoundedFormula.realize_not.mp (hfwd k φ.not a hnot_a)) hfa

/-- Complete proof of `Real.vanDenDriesMacintyreMarker_anExp`. -/
theorem vanDenDriesMacintyreMarker_anExp_proof :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn anExpFamily S →
        IsExistentialDefinableIn anExpFamily Sᶜ) ∧
    (realExpansionTheory anExpFamily).IsModelComplete ∧
    (∃ (hOmin : (realExpansion anExpFamily).IsOMinimal ℝ)
        (hOminLog : (realExpansion anExpLogFamily).IsOMinimal ℝ),
      toOMinimalStructureOfRealExpansion hOmin =
        toOMinimalStructureOfRealExpansion hOminLog) ∧
    (realExpansionTheory anExpLogFamily).HasQuantifierElimination := by
  refine ⟨isExistentialDefinableIn_anExp_compl, isModelComplete_anExpFamily, ?_,
    hasQuantifierElimination_anExpLogFamily⟩
  refine ⟨isOMinimal_anExpFamily, isOMinimal_anExpLogFamily, ?_⟩
  ext n A
  rw [toOMinimalStructureOfRealExpansion_isDefinable_iff,
    toOMinimalStructureOfRealExpansion_isDefinable_iff]
  exact definable_anExp_iff_anExpLog

end

end Real
