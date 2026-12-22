module

public import PaperLib.SetTheory.AntiFoundation.ClassModels
public import PaperLib.SetTheory.AntiFoundation.ClassicalAxioms

/-!
# Graph Externalization, Class-Model Absoluteness, and Transitive Rieger Classes

Develops Rieger's (1957) and Aczel's (1988) graph externalization `extGraph` from a Rieger class
model `M := classDom V dom` into `(V : Type u) [Language.set.Structure V]` modeling
`zfcMinusTheory`:

1. **Sentence relativization bridge**: `isRiegerClass_models_sentence`.
2. **Graph externalization**: `extGraph`, vertex/edge/child/parent transfer, `extGraph_inj`,
   and first-order definability `foDefOn_extGraph`.
3. **Absoluteness**: `reachableInGraph_extGraph_iff`, `isAPG_extGraph_iff`,
   `extGraph_descSubgraph`, `isGraphIso_extGraph_iff`, `approxRel_extGraph_iff`,
   `isGraphExt_extGraph_iff`, `isGraphIsoExt_extGraph_iff`, `starIso_extGraph_iff`,
   `extDescRel`, `intDescRel`, and `maxBisim_extGraph_iff`.
4. **Transitive Rieger classes and `ZFSet` witnesses**: `IsTransitiveRiegerClass`,
   `extGraph_eq_val_of_isTransitiveRiegerClass`, `isTransitiveRiegerClass_wfDomFormula`, and
   `zfset_graphExternalization_witnesses`.

All results are proved under standard Lean axioms.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Sentence relativization bridge -/

/-- A first-order $\mathcal{L}_\in$-sentence `σ` holds in `(classDom V dom,
classSetStructure V dom mem)` iff its syntactic relativization holds in `V`. -/
theorem isRiegerClass_models_sentence {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (_hR : IsRiegerClass V dom mem) (σ : Language.set.Sentence) :
    (V ⊨ Formula.relativizeSentence dom mem σ) ↔
      @Sentence.Realize Language.set (classDom V dom) (classSetStructure V dom mem) σ :=
  Formula.realize_relativizeSentence_iff dom mem σ

/-! ### 2. Graph externalization $\mathrm{ext}_{\mathbf{M}}(x)$ -/

private lemma foDefOn_dom {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1) {n : ℕ} (i : Fin n) :
    FODefOn V (fun xs : Fin n → V ↦ dom.Realize Empty.elim ![xs i]) :=
  (FODefOn.of_formula (BoundedFormula.plug1 dom i)).congr
    (BoundedFormula.realize_plug1 dom i Empty.elim ·)

private lemma foDefOn_rel2 {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1) (mem : Language.set.BoundedFormula Empty 2)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty 2) (i j : Fin n) :
    FODefOn V fun xs : Fin n → V ↦
      (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![xs i, xs j] :=
  ((FODefOn.of_formula _).relabel ![i, j]).congr fun xs ↦ by
    rw [show xs ∘ ![i, j] = ![xs i, xs j] by funext k; fin_cases k <;> rfl]

private lemma foDefOn_rel3 {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1) (mem : Language.set.BoundedFormula Empty 2)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty 3) (i j k : Fin n) :
    FODefOn V fun xs : Fin n → V ↦
      (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![xs i, xs j, xs k] :=
  ((FODefOn.of_formula _).relabel ![i, j, k]).congr fun xs ↦ by
    rw [show xs ∘ ![i, j, k] = ![xs i, xs j, xs k] by funext m; fin_cases m <;> rfl]

private lemma pair_mem_sing_prod {W : Type u} [Language.set.Structure W]
    (hW : W ⊨ zfcMinusTheory) {a B u w : W} :
    kuratowskiPair hW u w ∈ₛ cartProd hW (singletonSet hW a) B ↔ u = a ∧ w ∈ₛ B :=
  (setMem_cartProd_iff hW).trans ⟨fun ⟨_, _, ha, hb, heq⟩ ↦ by
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hW).mp heq
      exact ⟨(setMem_singletonSet_iff hW).mp ha, hb⟩,
    fun ⟨hu, hw⟩ ↦ ⟨u, w, (setMem_singletonSet_iff hW).mpr hu, hw, rfl⟩⟩

section ExtGraphSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
variable {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}

private noncomputable abbrev cPair (hR : IsRiegerClass V dom mem) (a b : classDom V dom) :=
  @kuratowskiPair _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) a b

private abbrev cDir (hR : IsRiegerClass V dom mem) (x : classDom V dom) : Prop :=
  @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x

private noncomputable abbrev cDesc (hR : IsRiegerClass V dom mem) (x a : classDom V dom) :=
  @descSubgraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x a

private abbrev cAPG (hR : IsRiegerClass V dom mem) (x : classDom V dom) : Prop :=
  @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x

private lemma realize_rel2 (φ : Language.set.BoundedFormula Empty 2) (a b : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![a.val, b.val] ↔
      @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 2 φ Empty.elim ![a, b] := by
  rw [show (![a.val, b.val] : Fin 2 → V) = Subtype.val ∘ ![a, b] by funext i; fin_cases i <;> rfl,
    BoundedFormula.realize_relativizeSet]

private lemma realize_rel3 (φ : Language.set.BoundedFormula Empty 3) (a b c : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem φ).Realize Empty.elim ![a.val, b.val, c.val] ↔
      @BoundedFormula.Realize _ _ (classSetStructure V dom mem) _ 3 φ Empty.elim ![a, b, c] := by
  rw [show (![a.val, b.val, c.val] : Fin 3 → V) = Subtype.val ∘ ![a, b, c] by
    funext i; fin_cases i <;> rfl, BoundedFormula.realize_relativizeSet]

private lemma mem_cc_iff (hR : IsRiegerClass V dom mem) {A : classDom V dom} {w : V} :
    w ∈ₛ classChildren hV hR A ↔
      ∃ hw : dom.Realize Empty.elim ![w], @setMem _ (classSetStructure V dom mem) ⟨w, hw⟩ A := by
  rw [setMem_classChildren_iff]; simp only [classDom_setMem_iff]; exact exists_prop.symm

private lemma val_mem_cc_iff (hR : IsRiegerClass V dom mem) {a A : classDom V dom} :
    a.val ∈ₛ classChildren hV hR A ↔ @setMem _ (classSetStructure V dom mem) a A := by
  rw [val_setMem_classChildren_iff, ← classDom_setMem_iff]

private lemma mem_realizeSep_iff (hR : IsRiegerClass V dom mem) {n : ℕ}
    {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P) (ps : Fin n → V) (A z : classDom V dom) :
    @setMem _ (classSetStructure V dom mem) z
        (realizeClassSet hV hR (FODefOn.sepSet hV hP ps (classChildren hV hR A))) ↔
      @setMem _ (classSetStructure V dom mem) z A ∧ P (Fin.snoc ps z.val) := by
  rw [classDom_setMem_iff, mem_realizeClassSet_iff, FODefOn.setMem_sepSet_iff,
    val_setMem_classChildren_iff, classDom_setMem_iff]

private lemma isApplied_classModel_iff (hR : IsRiegerClass V dom mem) (f a b : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem (BoundedFormula.isAppliedB 0 1 2)).Realize
        Empty.elim ![f.val, a.val, b.val] ↔
      @setMem _ (classSetStructure V dom mem) (cPair hV hR a b) f := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [realize_rel3, BoundedFormula.realize_isAppliedB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    isKuratowskiPair_iff_eq hM]
  exact ⟨fun ⟨_, hp, rfl⟩ ↦ hp, (⟨_, ·, rfl⟩)⟩

private lemma isPair_classModel_iff (hR : IsRiegerClass V dom mem) (p a b : classDom V dom) :
    (BoundedFormula.relativizeSet dom mem
        (isPairB 0 1 2)).Realize Empty.elim ![p.val, a.val, b.val] ↔
      p = cPair hV hR a b := by
  let _ := classSetStructure V dom mem; rw [realize_rel3, realize_isPairB_iff_isKuratowskiPair]
  exact isKuratowskiPair_iff_eq (hR.model_zfcMinusTheory hV)

private noncomputable def extGraphEdge (hR : IsRiegerClass V dom mem) (x : classDom V dom) : V :=
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  let vE := classChildren hV hR (@graphVert _ _ hM x)
  have hP : FODefOn V fun xs : Fin 3 → V ↦ ∃ u w : V, u ∈ₛ xs 0 ∧ w ∈ₛ xs 0 ∧
      xs 2 = kuratowskiPair hV u w ∧ (BoundedFormula.relativizeSet dom mem
        (BoundedFormula.isAppliedB 0 1 2)).Realize Empty.elim ![xs 1, u, w] :=
    (FODefOn.ex (FODefOn.ex ((FODefOn.of_mem 3 0).and ((FODefOn.of_mem 4 0).and
      ((FODefOn.eq_kuratowskiPair hV 2 3 4).and (foDefOn_rel3 dom mem
        (BoundedFormula.isAppliedB (0 : Fin 3) 1 2) 1 3 4)))))).congr fun _ ↦
      exists_congr fun _ ↦ exists_congr fun _ ↦ by simp only [Fin.snoc, Fin.castLT]; rfl
  FODefOn.sepSet hV hP ![vE, (@graphEdge _ _ hM x).val] (cartProd hV vE vE)

/-- Graph externalization $\mathrm{ext}_{\mathbf{M}}(x) \in V$ of `x : classDom V dom`. -/
noncomputable def extGraph (hR : IsRiegerClass V dom mem) (x : classDom V dom) : V := by
  classical
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  exact if @IsDirectedGraph _ _ hM x then mkGraph hV (classChildren hV hR (@graphVert _ _ hM x))
    (extGraphEdge hV hR x) (@graphPoint _ _ hM x).val else emptySet hV

/-- `emptySet hV` is never a directed pointed graph in `V ⊨ zfcMinusTheory`. -/
@[simp] theorem not_isDirectedGraph_emptySet : ¬ IsDirectedGraph hV (emptySet hV) := by
  rintro ⟨v, e, pt, heq, -⟩
  obtain ⟨s, _, _, -, hp⟩ := isKuratowskiPair_kuratowskiPair hV (kuratowskiPair hV v e) pt
  exact not_setMem_emptySet hV s (heq ▸ mkGraph_def hV v e pt ▸ (hp s).mpr (Or.inl rfl))

/-- Equation lemma for `extGraph` when `x` is not a directed graph in `M`. -/
theorem extGraph_of_not_isDirectedGraph (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : ¬ @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    extGraph hV hR x = emptySet hV := by
  classical
  rw [extGraph]; exact ite_eq_right_iff.mpr (absurd · hx)

private lemma extGraph_of_isDirectedGraph (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : cDir hV hR x) :
    let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
    extGraph hV hR x = mkGraph hV (classChildren hV hR (graphVert hM x))
      (extGraphEdge hV hR x) (graphPoint hM x).val := by
  classical
  rw [extGraph]; exact ite_eq_left_iff.mpr (absurd hx ·)

/-- `extGraph hV hR x` is a directed pointed graph in `V` iff `x` is one in `M`. -/
theorem isDirectedGraph_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} :
    IsDirectedGraph hV (extGraph hV hR x) ↔
      @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  by_cases hx : @IsDirectedGraph _ _ hM x
  · exact ⟨fun _ ↦ hx, fun _ ↦ extGraph_of_isDirectedGraph hV hR hx ▸ isDirectedGraph_mkGraph hV
      ((isRelOn_iff hV).mpr fun _ hp ↦ (setMem_cartProd_iff hV).mp
        ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1)
      ((val_mem_cc_iff hV hR).mpr hx.point_mem)⟩
  · rw [extGraph_of_not_isDirectedGraph hV hR hx]
    exact ⟨(absurd · (not_isDirectedGraph_emptySet hV)), (absurd · hx)⟩

/-- Vertex set of `extGraph hV hR x` for a directed graph `x` in `M`. -/
theorem graphVert_extGraph (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    graphVert hV (extGraph hV hR x) = classChildren hV hR
      (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) := by
  rw [extGraph_of_isDirectedGraph hV hR hx, graphVert_mkGraph]

/-- Distinguished point of `extGraph hV hR x` for a directed graph `x` in `M`. -/
theorem graphPoint_extGraph (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    graphPoint hV (extGraph hV hR x) =
      (@graphPoint _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x).val := by
  rw [extGraph_of_isDirectedGraph hV hR hx, graphPoint_mkGraph]

/-- Membership in the vertex set of `extGraph hV hR x`. -/
theorem setMem_graphVert_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (w : V) : w ∈ₛ graphVert hV (extGraph hV hR x) ↔ ∃ hw : dom.Realize Empty.elim ![w],
      @setMem _ (classSetStructure V dom mem) ⟨w, hw⟩
        (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) := by
  rw [graphVert_extGraph hV hR hx, mem_cc_iff hV hR]

/-- Subtype-element membership in the vertex set of `extGraph hV hR x`. -/
theorem val_setMem_graphVert_extGraph_iff (hR : IsRiegerClass V dom mem) {x a : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    a.val ∈ₛ graphVert hV (extGraph hV hR x) ↔ @setMem _ (classSetStructure V dom mem) a
      (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) := by
  rw [graphVert_extGraph hV hR hx, val_mem_cc_iff hV hR]

/-- Edge membership characterization for `extGraph hV hR x`. -/
theorem setMem_graphEdge_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (p : V) : p ∈ₛ graphEdge hV (extGraph hV hR x) ↔ ∃ a b : classDom V dom,
      p = kuratowskiPair hV a.val b.val ∧ @setMem _ (classSetStructure V dom mem)
        (@kuratowskiPair _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) a b)
        (@graphEdge _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) := by
  let _ := classSetStructure V dom mem
  rw [extGraph_of_isDirectedGraph hV hR hx, graphEdge_mkGraph]; dsimp only [extGraphEdge]
  rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  exact ⟨fun ⟨_, u, w, hu, hw, heq, happ⟩ ↦ ⟨⟨u, ((mem_cc_iff hV hR).mp hu).1⟩,
      ⟨w, ((mem_cc_iff hV hR).mp hw).1⟩, heq, (isApplied_classModel_iff hV hR _ _ _).mp happ⟩,
    fun ⟨a, b, heq, hed⟩ ↦ let ⟨ha, hb⟩ := hx.edge_mem hed; ⟨⟨a.val, b.val,
      (val_mem_cc_iff hV hR).mpr ha, (val_mem_cc_iff hV hR).mpr hb, heq⟩, a.val, b.val,
      (val_mem_cc_iff hV hR).mpr ha, (val_mem_cc_iff hV hR).mpr hb, heq,
      (isApplied_classModel_iff hV hR _ a b).mpr hed⟩⟩

/-- Ordered-pair edge membership characterization for `extGraph hV hR x`. -/
theorem kuratowskiPair_mem_graphEdge_extGraph_iff (hR : IsRiegerClass V dom mem)
    {x a b : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    kuratowskiPair hV a.val b.val ∈ₛ graphEdge hV (extGraph hV hR x) ↔
      @setMem _ (classSetStructure V dom mem)
        (@kuratowskiPair _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) a b)
        (@graphEdge _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :=
  (setMem_graphEdge_extGraph_iff hV hR hx _).trans ⟨fun ⟨_, _, heq, hed⟩ ↦ by
    obtain ⟨ha, hb⟩ := (kuratowskiPair_inj hV).mp heq
    exact Subtype.ext ha ▸ Subtype.ext hb ▸ hed, (⟨a, b, rfl, ·⟩)⟩

/-- Child sets of `extGraph hV hR x` are the externalized child sets of `x` in `M`. -/
theorem graphChildren_extGraph (hR : IsRiegerClass V dom mem) {x a : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    graphChildren hV (extGraph hV hR x) a.val = classChildren hV hR
      (@graphChildren _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x a) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  refine ext_of_model hV fun b ↦ ?_
  rw [setMem_graphChildren_iff, setMem_graphVert_extGraph_iff hV hR hx, mem_cc_iff hV hR]
  exact ⟨fun ⟨⟨hbd, hbv⟩, hed⟩ ↦ ⟨hbd, (setMem_graphChildren_iff hM).mpr
      ⟨hbv, (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx (b := ⟨b, hbd⟩)).mp hed⟩⟩,
    fun ⟨hbd, hch⟩ ↦ let ⟨hbv, hedM⟩ := (setMem_graphChildren_iff hM).mp hch
      ⟨⟨hbd, hbv⟩, (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx (b := ⟨b, hbd⟩)).mpr hedM⟩⟩

/-- Parent existence transfers between `x` in `M` and `extGraph hV hR x` in `V`. -/
theorem hasParent_extGraph_iff (hR : IsRiegerClass V dom mem) {x a : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    HasParent hV (extGraph hV hR x) a.val ↔
      @HasParent _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x a := by
  let _ := classSetStructure V dom mem; rw [hasParent_iff, hasParent_iff]
  exact ⟨fun ⟨u, hu, hed⟩ ↦ let ⟨hud, huv⟩ := (setMem_graphVert_extGraph_iff hV hR hx u).mp hu
      ⟨⟨u, hud⟩, huv,
        (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx (a := ⟨u, hud⟩) (b := a)).mp hed⟩,
    fun ⟨u, hu, hed⟩ ↦ ⟨u.val, (val_setMem_graphVert_extGraph_iff hV hR hx).mpr hu,
      (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx).mpr hed⟩⟩

/-- Parentless-pointhood transfers between `x` in `M` and `extGraph hV hR x` in `V`. -/
theorem hasParentlessPoint_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    HasParentlessPoint hV (extGraph hV hR x) ↔
      @HasParentlessPoint _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem; rw [hasParentlessPoint_iff, hasParentlessPoint_iff,
    graphPoint_extGraph hV hR hx, hasParent_extGraph_iff hV hR hx]

/-- `extGraph hV hR` is injective on directed graphs in `M`. -/
theorem extGraph_inj (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (hy : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)
    (heq : extGraph hV hR x = extGraph hV hR y) : x = y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have he_sub {u w} (hu : cDir hV hR u) (hw : cDir hV hR w)
      (he : extGraph hV hR u = extGraph hV hR w) {p} (hp : p ∈ₛ graphEdge hM u) :
      p ∈ₛ graphEdge hM w := by
    obtain ⟨_, _, -, -, rfl⟩ := ((isRelOn_iff hM).mp hu.edge_isRelOn) p hp
    exact (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hw).mp
      (he ▸ (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hu).mpr hp)
  have hv : graphVert hM x = graphVert hM y := (classChildren_inj hV hR).mp
    (by rw [← graphVert_extGraph hV hR hx, ← graphVert_extGraph hV hR hy, heq])
  have hp : graphPoint hM x = graphPoint hM y := Subtype.ext
    (by rw [← graphPoint_extGraph hV hR hx, ← graphPoint_extGraph hV hR hy, heq])
  have he : graphEdge hM x = graphEdge hM y :=
    ext_of_model hM fun _ ↦ ⟨he_sub hx hy heq, he_sub hy hx heq.symm⟩
  rw [← hx.mkGraph_eq, ← hy.mkGraph_eq, hv, he, hp]

/-- First-order definability in `V` of `∃ hx, xs 1 = extGraph hV hR ⟨xs 0, hx⟩`. -/
theorem foDefOn_extGraph (hR : IsRiegerClass V dom mem) :
    FODefOn V (fun xs : Fin 2 → V ↦
      ∃ hx : dom.Realize Empty.elim ![xs 0], xs 1 = extGraph hV hR ⟨xs 0, hx⟩) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  let rel {k} (φ : Language.set.BoundedFormula Empty k) := BoundedFormula.relativizeSet dom mem φ
  let dirR := rel (BoundedFormula.isDirectedGraphB (0 : Fin 1))
  let appR := rel (BoundedFormula.isAppliedB (0 : Fin 3) 1 2)
  let fV := BoundedFormula.eqGraphVertB (0 : Fin 2) 1
  let fE := BoundedFormula.eqGraphEdgeB (0 : Fin 2) 1
  let fP := BoundedFormula.eqGraphPointB (0 : Fin 2) 1
  let isC (w vx : V) := dom.Realize Empty.elim ![w] ∧ mem.Realize Empty.elim ![w, vx]
  let isE (p ve ex : V) := ∃ a b : V, a ∈ₛ ve ∧ b ∈ₛ ve ∧
    p = kuratowskiPair hV a b ∧ appR.Realize Empty.elim ![ex, a, b]
  have hdir : FODefOn V (fun xs : Fin 2 → V ↦ dirR.Realize Empty.elim ![xs 0]) :=
    ((FODefOn.of_formula _).relabel ![0]).congr fun xs ↦ by
      rw [show xs ∘ ![0] = ![xs 0] by funext k; fin_cases k; rfl]
  have hve : FODefOn V fun xs : Fin 7 → V ↦ ∀ w : V, w ∈ₛ xs 5 ↔ isC w (xs 2) :=
    (FODefOn.all ((FODefOn.of_mem (n := 8) 7 5).iff ((foDefOn_dom dom 7).and
      ((FODefOn.of_formula (BoundedFormula.plug2 mem 7 2)).congr
        (BoundedFormula.realize_plug2 mem 7 2 Empty.elim ·))))).congr fun _ ↦
      forall_congr' fun _ ↦ by simp only [Fin.snoc, Fin.castLT]; rfl
  have hee : FODefOn V fun xs : Fin 7 → V ↦ ∀ p : V, p ∈ₛ xs 6 ↔ isE p (xs 5) (xs 3) :=
    (FODefOn.all ((FODefOn.of_mem (n := 8) 7 6).iff (FODefOn.ex (FODefOn.ex
      ((FODefOn.of_mem (n := 10) 8 5).and ((FODefOn.of_mem 9 5).and ((FODefOn.eq_kuratowskiPair
        hV 7 8 9).and (foDefOn_rel3 dom mem (BoundedFormula.isAppliedB (0 : Fin 3) 1 2) 3 8
        9)))))))).congr fun _ ↦ forall_congr' fun _ ↦ iff_congr Iff.rfl (exists_congr fun _ ↦
      exists_congr fun _ ↦ by simp only [Fin.snoc, Fin.castLT, appR]; rfl)
  have hbody := (foDefOn_dom dom (n := 7) 2).and ((foDefOn_rel2 dom mem fV 2 0).and
    ((foDefOn_dom dom 3).and ((foDefOn_rel2 dom mem fE 3 0).and ((foDefOn_dom dom 4).and
    ((foDefOn_rel2 dom mem fP 4 0).and (hve.and (hee.and (FODefOn.eq_triple hV 1 5 6 4))))))))
  have hP_def : FODefOn V (fun xs : Fin 2 → V ↦ dom.Realize Empty.elim ![xs 0] ∧
      ((¬ dirR.Realize Empty.elim ![xs 0] ∧ xs 1 = emptySet hV) ∨
        (dirR.Realize Empty.elim ![xs 0] ∧ ∃ vx ex px ve ee : V,
          dom.Realize Empty.elim ![vx] ∧ (rel fV).Realize Empty.elim ![vx, xs 0] ∧
          dom.Realize Empty.elim ![ex] ∧ (rel fE).Realize Empty.elim ![ex, xs 0] ∧
          dom.Realize Empty.elim ![px] ∧ (rel fP).Realize Empty.elim ![px, xs 0] ∧
          (∀ w : V, w ∈ₛ ve ↔ isC w vx) ∧ (∀ p : V, p ∈ₛ ee ↔ isE p ve ex) ∧
          xs 1 = kuratowskiPair hV (kuratowskiPair hV ve ee) px))) :=
    ((foDefOn_dom dom (n := 2) 0).and ((hdir.not.and (FODefOn.eq_emptySet hV 1)).or
      (hdir.and hbody.ex.ex.ex.ex.ex))).congr fun _ ↦ and_congr_right fun _ ↦ or_congr_right
        (and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
          exists_congr fun _ ↦ exists_congr fun _ ↦ by simp only [Fin.snoc, Fin.castLT]; rfl)
  have hedge {xM : classDom V dom} (hdM : cDir hV hR xM) (p : V) :
      p ∈ₛ graphEdge hV (extGraph hV hR xM) ↔ isE p (graphVert hV (extGraph hV hR xM))
        (graphEdge hM xM).val :=
    (setMem_graphEdge_extGraph_iff hV hR hdM p).trans ⟨fun ⟨a, b, heq, hed⟩ ↦ by
        obtain ⟨ha, hb⟩ := hdM.edge_mem hed
        exact ⟨a.val, b.val, (val_setMem_graphVert_extGraph_iff hV hR hdM).mpr ha,
          (val_setMem_graphVert_extGraph_iff hV hR hdM).mpr hb, heq,
          (isApplied_classModel_iff hV hR _ a b).mpr hed⟩,
      fun ⟨a, b, ha, hb, heq, happ⟩ ↦ ⟨⟨a, ((setMem_graphVert_extGraph_iff hV hR hdM a).mp ha).1⟩,
        ⟨b, ((setMem_graphVert_extGraph_iff hV hR hdM b).mp hb).1⟩, heq,
        (isApplied_classModel_iff hV hR _ _ _).mp happ⟩⟩
  have hdir_iff (xM : classDom V dom) : dirR.Realize Empty.elim ![xM.val] ↔ cDir hV hR xM := by
    rw [show (![xM.val] : Fin 1 → V) = Subtype.val ∘ ![xM] by funext i; fin_cases i; rfl,
      BoundedFormula.realize_relativizeSet, BoundedFormula.realize_isDirectedGraphB hM]; rfl
  refine hP_def.congr fun xs ↦ ⟨fun ⟨hx0, hb⟩ ↦ ⟨hx0, ?_⟩, fun ⟨hx0, hx1⟩ ↦ ⟨hx0, ?_⟩⟩
  · let xM : classDom V dom := ⟨xs 0, hx0⟩
    rcases hb with ⟨hnd, hy⟩ |
        ⟨hd, vx, ex, px, ve, ee, hvx, hvr, hex, her, hpx, hpr, hve, hee, hy⟩
    · exact hy.trans (extGraph_of_not_isDirectedGraph hV hR (hnd ∘ (hdir_iff xM).mpr)).symm
    · have hdM := (hdir_iff xM).mp hd
      have hvx_eq : (⟨vx, hvx⟩ : classDom V dom) = graphVert hM xM :=
        (BoundedFormula.realize_eqGraphVertB hM 0 1 Empty.elim _).mp ((realize_rel2 _ _ _).mp hvr)
      have hex_eq : (⟨ex, hex⟩ : classDom V dom) = graphEdge hM xM :=
        (BoundedFormula.realize_eqGraphEdgeB hM 0 1 Empty.elim _).mp ((realize_rel2 _ _ _).mp her)
      have hpx_eq : (⟨px, hpx⟩ : classDom V dom) = graphPoint hM xM :=
        (BoundedFormula.realize_eqGraphPointB hM 0 1 Empty.elim _).mp
          ((realize_rel2 _ _ _).mp hpr)
      have hex_val : ex = (graphEdge hM xM).val := congrArg Subtype.val hex_eq
      have hpx_val : px = (graphPoint hM xM).val := congrArg Subtype.val hpx_eq
      have hve_eq : ve = graphVert hV (extGraph hV hR xM) := graphVert_extGraph hV hR hdM ▸
        ext_of_model hV fun w ↦ (hve w).trans (by rw [setMem_classChildren_iff, ← hvx_eq])
      have hee_eq : ee = graphEdge hV (extGraph hV hR xM) := ext_of_model hV fun p ↦ (hee p).trans
        (by rw [hve_eq, hex_val]; exact (hedge hdM p).symm)
      rw [hy, ← mkGraph_def, hve_eq, hee_eq, hpx_val, ← graphPoint_extGraph hV hR hdM,
        ((isDirectedGraph_extGraph_iff hV hR).mpr hdM).mkGraph_eq]
  · let xM : classDom V dom := ⟨xs 0, hx0⟩
    by_cases hdM : cDir hV hR xM
    · right; refine ⟨(hdir_iff xM).mpr hdM, _, _, _, _, _, (graphVert hM xM).property,
        (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphVertB hM 0 1 Empty.elim _).mpr rfl),
        (graphEdge hM xM).property, (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphEdgeB hM 0 1 Empty.elim _).mpr rfl),
        (graphPoint hM xM).property, (realize_rel2 _ _ xM).mpr
          ((BoundedFormula.realize_eqGraphPointB hM 0 1 Empty.elim _).mpr rfl),
        fun w ↦ by rw [graphVert_extGraph hV hR hdM, setMem_classChildren_iff], hedge hdM, ?_⟩
      rw [hx1, ← mkGraph_def, ← graphPoint_extGraph hV hR hdM,
        ((isDirectedGraph_extGraph_iff hV hR).mpr hdM).mkGraph_eq]
    · left; exact ⟨fun hd ↦ hdM ((hdir_iff xM).mp hd),
        hx1.trans (extGraph_of_not_isDirectedGraph hV hR hdM)⟩

end ExtGraphSection

/-! ### 3. Absoluteness of APGs, isomorphisms, and canonical bisimulation -/

section AbsolutenessSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
variable {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}

private noncomputable def extFn (hR : IsRiegerClass V dom mem) (A B f : classDom V dom) : V :=
  have hP : FODefOn V fun xs : Fin 2 → V ↦ ∃ u w : V, xs 1 = kuratowskiPair hV u w ∧
      (BoundedFormula.relativizeSet dom mem (BoundedFormula.isAppliedB (0 : Fin 3) 1 2)).Realize
        Empty.elim ![xs 0, u, w] :=
    (FODefOn.ex (FODefOn.ex ((FODefOn.eq_kuratowskiPair hV 1 2 3).and (foDefOn_rel3 dom mem
      (BoundedFormula.isAppliedB (0 : Fin 3) 1 2) 0 2 3)))).congr fun _ ↦ by
        simp only [Fin.snoc, Fin.castLT]; rfl
  FODefOn.sepSet hV hP ![f.val] (cartProd hV (classChildren hV hR A) (classChildren hV hR B))

private lemma setMem_extFn_iff (hR : IsRiegerClass V dom mem) {A B f : classDom V dom} {p : V} :
    p ∈ₛ extFn hV hR A B f ↔ ∃ a b : classDom V dom,
      @setMem _ (classSetStructure V dom mem) a A ∧
      @setMem _ (classSetStructure V dom mem) b B ∧ p = kuratowskiPair hV a.val b.val ∧
      @setMem _ (classSetStructure V dom mem) (cPair hV hR a b) f := by
  dsimp only [extFn]; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
  refine ⟨fun ⟨⟨u, w, hu, hw, heq'⟩, _, _, heq, happ⟩ ↦ ?_,
    fun ⟨a, b, ha, hb, heq, hab⟩ ↦ ⟨⟨a.val, b.val, (val_mem_cc_iff hV hR).mpr ha,
      (val_mem_cc_iff hV hR).mpr hb, heq⟩, a.val, b.val, heq,
      (isApplied_classModel_iff hV hR _ a b).mpr hab⟩⟩
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp (heq'.symm.trans heq)
  exact ⟨_, _, ((mem_cc_iff hV hR).mp hu).2, ((mem_cc_iff hV hR).mp hw).2, heq',
    (isApplied_classModel_iff hV hR _ _ _).mp happ⟩

private lemma extFn_isBijInto (hR : IsRiegerClass V dom mem) {A B f : classDom V dom}
    (hf : @IsBijInto _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) f A B) :
    IsBijInto hV (extFn hV hR A B f) (classChildren hV hR A) (classChildren hV hR B) ∧
      ∀ a : classDom V dom, @setMem _ (classSetStructure V dom mem) a A →
        fnApp hV (extFn hV hR A B f) a.val =
          (@fnApp _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) f a).val := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hmap : IsMapInto hV (extFn hV hR A B f) (classChildren hV hR A) (classChildren hV hR B) :=
    (isMapInto_iff hV).mpr ⟨fun p hp ↦ by
        obtain ⟨a, b, ha, hb, heq, _⟩ := (setMem_extFn_iff hV hR).mp hp
        exact ⟨a.val, b.val, (val_mem_cc_iff hV hR).mpr ha, (val_mem_cc_iff hV hR).mpr hb, heq⟩,
      fun x hx ↦ by
        obtain ⟨hxd, haM⟩ := (mem_cc_iff hV hR).mp hx
        obtain ⟨hm, hb⟩ := fnApp_mem_of_isMapInto hM hf.isMapInto haM
        refine ⟨_, (setMem_extFn_iff hV hR).mpr ⟨_, _, haM, hb, rfl, hm⟩, fun y hy ↦ ?_⟩
        obtain ⟨a', b', -, -, heq, hm'⟩ := (setMem_extFn_iff hV hR).mp hy
        obtain ⟨ha_eq, rfl⟩ := (kuratowskiPair_inj hV).mp heq
        exact congrArg Subtype.val ((isMapInto_isFn hM hf.isMapInto).2 ⟨x, hxd⟩ b' _
          ((Subtype.ext ha_eq : (⟨x, hxd⟩ : classDom V dom) = a') ▸ hm') hm)⟩
  refine ⟨(isBijInto_iff hV).mpr ⟨hmap, fun x₁ x₂ y _ _ h1 h2 ↦ ?_, fun y hy ↦ ?_⟩, fun a ha ↦
    let ⟨hm, hb⟩ := fnApp_mem_of_isMapInto hM hf.isMapInto ha
    fnApp_eq_of_mem hV (isMapInto_isFn hV hmap)
      ((setMem_extFn_iff hV hR).mpr ⟨_, _, ha, hb, rfl, hm⟩)⟩
  · obtain ⟨a₁, b₁, ha₁, _, heq1, hm1⟩ := (setMem_extFn_iff hV hR).mp h1
    obtain ⟨a₂, b₂, ha₂, _, heq2, hm2⟩ := (setMem_extFn_iff hV hR).mp h2
    obtain ⟨rfl, hy1⟩ := (kuratowskiPair_inj hV).mp heq1
    obtain ⟨rfl, hy2⟩ := (kuratowskiPair_inj hV).mp heq2
    exact congrArg Subtype.val
      (hf.isInjOn a₁ a₂ b₁ ha₁ ha₂ hm1 ((Subtype.ext (hy1.symm.trans hy2) : b₁ = b₂) ▸ hm2))
  · obtain ⟨hy', hyM⟩ := (mem_cc_iff hV hR).mp hy
    obtain ⟨a, ha, ham⟩ := hf.isSurjOnto ⟨y, hy'⟩ hyM
    exact ⟨a.val, (val_mem_cc_iff hV hR).mpr ha,
      (setMem_extFn_iff hV hR).mpr ⟨a, _, ha, hyM, rfl, ham⟩⟩

private noncomputable def intFn (hR : IsRiegerClass V dom mem)
    (A B : classDom V dom) (fV : V) : classDom V dom :=
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hP : FODefOn V fun xs : Fin 4 → V ↦ ∃ a b : V, a ∈ₛ xs 1 ∧ b ∈ₛ xs 2 ∧
      kuratowskiPair hV a b ∈ₛ xs 0 ∧ (BoundedFormula.relativizeSet dom mem
        (isPairB (0 : Fin 3) 1 2)).Realize Empty.elim ![xs 3, a, b] :=
    (FODefOn.ex (FODefOn.ex ((FODefOn.of_mem 4 1).and ((FODefOn.of_mem 5 2).and
      ((FODefOn.mem_kuratowskiPair hV 0 4 5).and
        (foDefOn_rel3 dom mem (isPairB (0 : Fin 3) 1 2) 3 4 5)))))).congr fun _ ↦ by
      simp only [Fin.snoc, Fin.castLT]; rfl
  realizeClassSet hV hR (FODefOn.sepSet hV hP ![fV, classChildren hV hR A, classChildren hV hR B]
    (classChildren hV hR (@cartProd _ _ hM A B)))

private lemma kuratowskiPair_mem_intFn_iff (hR : IsRiegerClass V dom mem)
    {A B a b : classDom V dom} {fV : V} :
    @setMem _ (classSetStructure V dom mem) (cPair hV hR a b) (intFn hV hR A B fV) ↔
      @setMem _ (classSetStructure V dom mem) a A ∧
      @setMem _ (classSetStructure V dom mem) b B ∧ kuratowskiPair hV a.val b.val ∈ₛ fV := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  dsimp only [intFn]; rw [mem_realizeSep_iff hV hR]
  refine ⟨fun ⟨_, u, w, hu, hw, hm, hp⟩ ↦ ?_, fun ⟨ha, hb, hm⟩ ↦
    ⟨(setMem_cartProd_iff hM).mpr ⟨a, b, ha, hb, rfl⟩, a.val, b.val, (val_mem_cc_iff hV hR).mpr ha,
      (val_mem_cc_iff hV hR).mpr hb, hm, (isPair_classModel_iff hV hR _ a b).mpr rfl⟩⟩
  obtain ⟨hu', huM⟩ := (mem_cc_iff hV hR).mp hu; obtain ⟨hw', hwM⟩ := (mem_cc_iff hV hR).mp hw
  obtain ⟨hau, hbw⟩ := (kuratowskiPair_inj hM).mp
    ((isPair_classModel_iff hV hR _ ⟨u, hu'⟩ ⟨w, hw'⟩).mp hp)
  rw [hau, hbw] at hm ⊢; exact ⟨huM, hwM, hm⟩

private lemma intFn_isBijInto (hR : IsRiegerClass V dom mem) {A B : classDom V dom} {fV : V}
    (hf : IsBijInto hV fV (classChildren hV hR A) (classChildren hV hR B)) :
    @IsBijInto _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (intFn hV hR A B fV) A B ∧
      ∀ a : classDom V dom, @setMem _ (classSetStructure V dom mem) a A →
        (@fnApp _ (classSetStructure V dom mem)
          (hR.model_zfcMinusTheory hV) (intFn hV hR A B fV) a).val = fnApp hV fV a.val := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hmap : @IsMapInto _ _ hM (intFn hV hR A B fV) A B := (isMapInto_iff hM).mpr
    ⟨fun p hp ↦ (setMem_cartProd_iff hM).mp
      (by dsimp only [intFn] at hp; rw [mem_realizeSep_iff hV hR] at hp; exact hp.1),
    fun a ha ↦ by
      obtain ⟨hmV, hbV⟩ := fnApp_mem_of_isMapInto hV hf.isMapInto ((val_mem_cc_iff hV hR).mpr ha)
      exact ⟨⟨_, ((mem_cc_iff hV hR).mp hbV).1⟩, (kuratowskiPair_mem_intFn_iff hV hR).mpr
        ⟨ha, ((mem_cc_iff hV hR).mp hbV).2, hmV⟩, fun y hy ↦ Subtype.ext ((isMapInto_isFn hV
          hf.isMapInto).2 a.val y.val _ ((kuratowskiPair_mem_intFn_iff hV hR).mp hy).2.2 hmV)⟩⟩
  refine ⟨(isBijInto_iff hM).mpr ⟨hmap, fun a₁ a₂ y ha₁ ha₂ h1 h2 ↦ Subtype.ext (hf.isInjOn a₁.val
    a₂.val y.val ((val_mem_cc_iff hV hR).mpr ha₁) ((val_mem_cc_iff hV hR).mpr ha₂)
    ((kuratowskiPair_mem_intFn_iff hV hR).mp h1).2.2
    ((kuratowskiPair_mem_intFn_iff hV hR).mp h2).2.2), fun b hb ↦ ?_⟩, fun a ha ↦ ?_⟩
  · obtain ⟨x, hx, hfx⟩ := hf.isSurjOnto b.val ((val_mem_cc_iff hV hR).mpr hb)
    exact ⟨⟨x, ((mem_cc_iff hV hR).mp hx).1⟩, ((mem_cc_iff hV hR).mp hx).2,
      (kuratowskiPair_mem_intFn_iff hV hR).mpr ⟨((mem_cc_iff hV hR).mp hx).2, hb, hfx⟩⟩
  · obtain ⟨hmV, hbV⟩ := fnApp_mem_of_isMapInto hV hf.isMapInto ((val_mem_cc_iff hV hR).mpr ha)
    exact congrArg Subtype.val (fnApp_eq_of_mem hM (isMapInto_isFn hM hmap)
      ((kuratowskiPair_mem_intFn_iff hV hR (b := ⟨_, ((mem_cc_iff hV hR).mp hbV).1⟩)).mpr
        ⟨ha, ((mem_cc_iff hV hR).mp hbV).2, hmV⟩))

private lemma mem_of_isGraphPath_closed {W : Type u} [Language.set.Structure W]
    (hW : W ⊨ zfcMinusTheory) {g n a b v S : W} (hp : IsGraphPath hW g n a b v)
    (ha : a ∈ₛ S) (hclosed : ∀ u w : W, u ∈ₛ S → w ∈ₛ graphVert hW g →
      kuratowskiPair hW u w ∈ₛ graphEdge hW g → w ∈ₛ S) : b ∈ₛ S := by
  obtain ⟨hn, hvMap, hv0, hvn, hvEdge⟩ := (isGraphPath_iff hW).mp hp
  let P : (Fin 4 → W) → Prop := fun xs ↦
    xs 3 ∈ₛ succSet hW (xs 0) → ∃ y : W, kuratowskiPair hW (xs 3) y ∈ₛ xs 2 ∧ y ∈ₛ xs 1
  have hP := ((FODefOn.letUnique₁ (fun xs ↦ succSet hW (xs 0)) (FODefOn.eq_succSet hW 4 0)
    (FODefOn.of_mem (3 : Fin 4).castSucc (Fin.last 4))).congr
    fun _ ↦ by rw [Fin.snoc_castSucc, Fin.snoc_last]).imp
    (FODefOn.ex ((FODefOn.mem_kuratowskiPair hW 2 3 4).and (FODefOn.of_mem 4 1)))
  have hstep : ∀ j : W, j ∈ₛ omegaSet hW →
      P (Fin.snoc ![n, S, v] j) → P (Fin.snoc ![n, S, v] (succSet hW j)) := fun j _ ih hjs ↦ by
    change succSet hW j ∈ₛ succSet hW n at hjs
    have hj_n : j ∈ₛ n := ((setMem_succSet_iff hW).mp hjs).elim (mem_omegaSet_isTransitiveSet hW
      hn _ · _ ((setMem_succSet_iff hW).mpr (Or.inr rfl)))
      (· ▸ (setMem_succSet_iff hW).mpr (Or.inr rfl))
    obtain ⟨y, hy, hyS⟩ := ih ((setMem_succSet_iff hW).mpr (Or.inl hj_n))
    have hsj := fnApp_mem_of_isMapInto hW hvMap hjs
    exact ⟨fnApp hW v (succSet hW j), hsj.1, hclosed y _ hyS hsj.2
      ((fnApp_eq_of_mem hW (isMapInto_isFn hW hvMap) hy).symm ▸ hvEdge j hj_n)⟩
  obtain ⟨y, hy, _⟩ := omegaSet_induction hW hP ![n, S, v]
    (fun _ ↦ ⟨a, hv0 ▸ (fnApp_mem_of_isMapInto hW hvMap (omegaSet_zero_mem_succ hW hn)).1, ha⟩)
    hstep n hn ((setMem_succSet_iff hW).mpr (Or.inr rfl))
  change kuratowskiPair hW n y ∈ₛ v at hy
  rwa [← hvn, fnApp_eq_of_mem hW (isMapInto_isFn hW hvMap) hy]

/-- Reachability in `extGraph hV hR x` agrees with reachability in `x` inside `M`. -/
theorem reachableInGraph_extGraph_iff (hR : IsRiegerClass V dom mem) {x a b : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) :
    ReachableInGraph hV (extGraph hV hR x) a.val b.val ↔
      @ReachableInGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x a b := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV; constructor
  · intro hr; obtain ⟨_, _, hp⟩ := (reachableInGraph_iff hV).mp hr
    have hp' := (isGraphPath_iff hV).mp hp
    have ha_v : a ∈ₛ graphVert hM x := by
      rw [← val_setMem_graphVert_extGraph_iff hV hR hx, ← hp'.2.2.1]
      exact (fnApp_mem_of_isMapInto hV hp'.2.1 (omegaSet_zero_mem_succ hV hp'.1)).2
    have hbS := mem_of_isGraphPath_closed hV hp
      (S := classChildren hV hR (graphVert hM (descSubgraph hM x a))) ((val_mem_cc_iff hV hR).mpr
        ((setMem_graphVert_descSubgraph_iff hM).mpr ⟨ha_v, reachableInGraph_self hM ha_v⟩))
      fun _ w hu hw hed ↦ by
        obtain ⟨hwd, hwM⟩ := (setMem_graphVert_extGraph_iff hV hR hx w).mp hw
        exact (val_mem_cc_iff hV hR).mpr ((setMem_graphVert_descSubgraph_iff hM).mpr ⟨hwM,
          reachableInGraph_step hM ((setMem_graphVert_descSubgraph_iff hM).mp
            ((mem_cc_iff hV hR).mp hu).2).2 hwM
            ((kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx (b := ⟨w, hwd⟩)).mp hed)⟩)
    exact ((setMem_graphVert_descSubgraph_iff hM).mp
      (classDom_setMem_iff.mpr ((setMem_classChildren_iff hV hR).mp hbS).2)).2
  · intro hr; obtain ⟨_, _, hp⟩ := (reachableInGraph_iff hM).mp hr
    have hp' := (isGraphPath_iff hM).mp hp
    have haV := (val_setMem_graphVert_extGraph_iff hV hR hx).mpr
      (hp'.2.2.1 ▸ (fnApp_mem_of_isMapInto hM hp'.2.1 (omegaSet_zero_mem_succ hM hp'.1)).2)
    let S := realizeClassSet hV hR (graphVert hV (descSubgraph hV (extGraph hV hR x) a.val))
    have hS {z : classDom V dom} : z ∈ₛ S ↔ z.val ∈ₛ graphVert hV (extGraph hV hR x) ∧
        ReachableInGraph hV (extGraph hV hR x) a.val z.val := by
      dsimp only [S]; rw [classDom_setMem_iff, mem_realizeClassSet_iff,
        setMem_graphVert_descSubgraph_iff]
    exact (hS.mp (mem_of_isGraphPath_closed hM hp (S := S)
      (hS.mpr ⟨haV, reachableInGraph_self hV haV⟩) fun _ w hu hw hed ↦
        let hwV := (val_setMem_graphVert_extGraph_iff hV hR hx).mpr hw
        hS.mpr ⟨hwV, reachableInGraph_step hV (hS.mp hu).2 hwV
          ((kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx).mpr hed)⟩)).2

/-- `extGraph hV hR x` is an accessible pointed graph (APG) in `V` iff `x` is an APG in `M`. -/
theorem isAPG_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} :
    IsAPG hV (extGraph hV hR x) ↔
      @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  by_cases hx : cDir hV hR x
  · rw [isAPG_iff hV, isAPG_iff hM, isDirectedGraph_extGraph_iff hV hR]
    refine and_congr_right fun _ ↦ ⟨fun hacc a ha ↦ ?_, fun hacc a ha ↦ ?_⟩
    · have hr := hacc a.val ((val_setMem_graphVert_extGraph_iff hV hR hx).mpr ha)
      rwa [graphPoint_extGraph hV hR hx, reachableInGraph_extGraph_iff hV hR hx] at hr
    · obtain ⟨had, haM⟩ := (setMem_graphVert_extGraph_iff hV hR hx a).mp ha
      rw [graphPoint_extGraph hV hR hx]
      exact (reachableInGraph_extGraph_iff hV hR hx).mpr (hacc ⟨a, had⟩ haM)
  · exact ⟨(absurd ·.isDirectedGraph (hx ∘ (isDirectedGraph_extGraph_iff hV hR).mp)),
      (absurd ·.isDirectedGraph hx)⟩

/-- Descendant subgraphs commute with graph externalization. -/
theorem extGraph_descSubgraph (hR : IsRiegerClass V dom mem) {x a : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (ha : @setMem _ (classSetStructure V dom mem) a
      (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)) :
    extGraph hV hR (@descSubgraph _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) x a) = descSubgraph hV (extGraph hV hR x) a.val := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  let dx := cDesc hV hR x a; have hdx := isDirectedGraph_descSubgraph hM hx ha
  have hdv := isDirectedGraph_descSubgraph hV ((isDirectedGraph_extGraph_iff hV hR).mpr hx)
    ((val_setMem_graphVert_extGraph_iff hV hR hx).mpr ha)
  have hv_eq : graphVert hV (extGraph hV hR dx) =
      graphVert hV (descSubgraph hV (extGraph hV hR x) a.val) := ext_of_model hV fun b ↦ by
    rw [setMem_graphVert_extGraph_iff hV hR hdx, setMem_graphVert_descSubgraph_iff,
      setMem_graphVert_extGraph_iff hV hR hx]
    exact ⟨fun ⟨hbd, hm⟩ ↦ let ⟨hbv, hr⟩ := (setMem_graphVert_descSubgraph_iff hM).mp hm
        ⟨⟨hbd, hbv⟩, (reachableInGraph_extGraph_iff hV hR hx).mpr hr⟩,
      fun ⟨⟨hbd, hbv⟩, hr⟩ ↦ ⟨hbd, (setMem_graphVert_descSubgraph_iff hM).mpr
        ⟨hbv, (reachableInGraph_extGraph_iff hV hR hx).mp hr⟩⟩⟩
  have he_eq : graphEdge hV (extGraph hV hR dx) =
      graphEdge hV (descSubgraph hV (extGraph hV hR x) a.val) :=
    ext_of_model hV fun p ↦ ⟨fun hp ↦ by
      obtain ⟨_, _, rfl, hed⟩ := (setMem_graphEdge_extGraph_iff hV hR hdx p).mp hp
      obtain ⟨hed_x, hu, hw⟩ := (kuratowskiPair_mem_graphEdge_descSubgraph_iff hM).mp hed
      exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
        ⟨(kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx).mpr hed_x,
          hv_eq ▸ (val_setMem_graphVert_extGraph_iff hV hR hdx).mpr hu,
          hv_eq ▸ (val_setMem_graphVert_extGraph_iff hV hR hdx).mpr hw⟩, fun hp ↦ by
      obtain ⟨u₀, w₀, -, -, rfl⟩ := ((isRelOn_iff hV).mp hdv.edge_isRelOn) p hp
      obtain ⟨hed_x, hu, hw⟩ := (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hp
      exact (kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hdx
          (b := ⟨w₀, ((setMem_graphVert_extGraph_iff hV hR hdx w₀).mp (hv_eq ▸ hw)).1⟩)).mpr
        ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hM).mpr
          ⟨(kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx).mp hed_x,
            ((setMem_graphVert_extGraph_iff hV hR hdx u₀).mp (hv_eq ▸ hu)).2,
            ((setMem_graphVert_extGraph_iff hV hR hdx w₀).mp (hv_eq ▸ hw)).2⟩)⟩
  rw [← ((isDirectedGraph_extGraph_iff hV hR).mpr hdx).mkGraph_eq, ← hdv.mkGraph_eq, hv_eq,
    he_eq, graphPoint_extGraph hV hR hdx, graphPoint_descSubgraph, graphPoint_descSubgraph]

/-- Graph isomorphism between `extGraph hV hR x` and `extGraph hV hR y` in `V` is equivalent to
internal graph isomorphism between `x` and `y` in `M`. -/
theorem isGraphIso_extGraph_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    IsGraphIso hV (extGraph hV hR x) (extGraph hV hR y) ↔
      @IsGraphIso _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [isGraphIso_iff hV, isGraphIso_iff hM, isAPG_extGraph_iff hV hR, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ⟨?_, ?_⟩
  · rintro ⟨fV, hf⟩; obtain ⟨hbjV, hptV, hedgeV⟩ := (isGraphIsoFun_iff hV).mp hf
    have hxd := hx.isDirectedGraph; have hyd := hy.isDirectedGraph
    rw [graphVert_extGraph hV hR hxd, graphVert_extGraph hV hR hyd] at hbjV
    obtain ⟨hbjM, happM⟩ := intFn_isBijInto hV hR hbjV
    refine ⟨intFn hV hR (graphVert hM x) (graphVert hM y) fV, (isGraphIsoFun_iff hM).mpr
      ⟨hbjM, Subtype.ext ((happM _ hx.point_mem).trans ?_), fun a b ha hb ↦ ?_⟩⟩
    · rw [← graphPoint_extGraph hV hR hxd, hptV, graphPoint_extGraph hV hR hyd]
    · rw [← kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hxd,
        hedgeV a.val b.val ((val_setMem_graphVert_extGraph_iff hV hR hxd).mpr ha)
          ((val_setMem_graphVert_extGraph_iff hV hR hxd).mpr hb), ← happM a ha,
        ← happM b hb, kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hyd]
  · rintro ⟨fM, hf⟩; obtain ⟨hbjM, hptM, hedgeM⟩ := (isGraphIsoFun_iff hM).mp hf
    obtain ⟨hbjV, happV⟩ := extFn_isBijInto hV hR hbjM
    have hxd := hx.isDirectedGraph; have hyd := hy.isDirectedGraph
    refine ⟨extFn hV hR (graphVert hM x) (graphVert hM y) fM,
      (isGraphIsoFun_iff hV).mpr ⟨?_, ?_, fun a₀ b₀ ha₀ hb₀ ↦ ?_⟩⟩
    · rwa [graphVert_extGraph hV hR hxd, graphVert_extGraph hV hR hyd]
    · rw [graphPoint_extGraph hV hR hxd, graphPoint_extGraph hV hR hyd,
        happV _ hx.point_mem, hptM]
    · rw [graphVert_extGraph hV hR hxd] at ha₀ hb₀
      obtain ⟨had, ha⟩ := (mem_cc_iff hV hR).mp ha₀; obtain ⟨hbd, hb⟩ := (mem_cc_iff hV hR).mp hb₀
      rw [kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hxd (a := ⟨a₀, had⟩) (b := ⟨b₀, hbd⟩),
        hedgeM ⟨a₀, had⟩ ⟨b₀, hbd⟩ ha hb, happV ⟨a₀, had⟩ ha, happV ⟨b₀, hbd⟩ hb,
        ← kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hyd]

private noncomputable abbrev ptChildrenM (hR : IsRiegerClass V dom mem) (g : classDom V dom) :=
  @graphChildren _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) g
    (@graphPoint _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) g)

private lemma children_rel_iff (hR : IsRiegerClass V dom mem) {u w : classDom V dom}
    (hu : cDir hV hR u) (hw : cDir hV hR w)
    (PV : V → V → Prop) (PM : classDom V dom → classDom V dom → Prop)
    (hrel : ∀ a b : classDom V dom,
      @setMem _ (classSetStructure V dom mem) a (ptChildrenM hV hR u) →
      @setMem _ (classSetStructure V dom mem) b (ptChildrenM hV hR w) →
      (PV (extGraph hV hR (cDesc hV hR u a)) (extGraph hV hR (cDesc hV hR w b)) ↔
        PM (cDesc hV hR u a) (cDesc hV hR w b))) :
    (∀ a₀ : V, a₀ ∈ₛ graphChildren hV (extGraph hV hR u) (graphPoint hV (extGraph hV hR u)) →
      ∃ b₀ : V, b₀ ∈ₛ graphChildren hV (extGraph hV hR w) (graphPoint hV (extGraph hV hR w)) ∧
        PV (descSubgraph hV (extGraph hV hR u) a₀) (descSubgraph hV (extGraph hV hR w) b₀)) ↔
    (∀ a : classDom V dom, @setMem _ (classSetStructure V dom mem) a (ptChildrenM hV hR u) →
      ∃ b : classDom V dom, @setMem _ (classSetStructure V dom mem) b (ptChildrenM hV hR w) ∧
        PM (cDesc hV hR u a) (cDesc hV hR w b)) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hcw {g : classDom V dom} (hg : cDir hV hR g) (z : V) :
      z ∈ₛ graphChildren hV (extGraph hV hR g) (graphPoint hV (extGraph hV hR g)) ↔
        ∃ hz : dom.Realize Empty.elim ![z],
          @setMem _ (classSetStructure V dom mem) ⟨z, hz⟩ (ptChildrenM hV hR g) := by
    rw [graphPoint_extGraph hV hR hg, graphChildren_extGraph hV hR hg, mem_cc_iff hV hR]
  have hcv {g a : classDom V dom} (hg : cDir hV hR g) :
      a.val ∈ₛ graphChildren hV (extGraph hV hR g) (graphPoint hV (extGraph hV hR g)) ↔
        @setMem _ (classSetStructure V dom mem) a (ptChildrenM hV hR g) := by
    rw [graphPoint_extGraph hV hR hg, graphChildren_extGraph hV hR hg, val_mem_cc_iff hV hR]
  refine ⟨fun h1 a ha ↦ ?_, fun h1 a₀ ha₀ ↦ ?_⟩
  · obtain ⟨b₀, hbV, hrelV⟩ := h1 a.val ((hcv hu).mpr ha); obtain ⟨hbd, hb_m⟩ := (hcw hw b₀).mp hbV
    rw [← extGraph_descSubgraph hV hR hu ((setMem_graphChildren_iff hM).mp ha).1,
      ← extGraph_descSubgraph hV hR hw ((setMem_graphChildren_iff hM).mp hb_m).1] at hrelV
    exact ⟨⟨b₀, hbd⟩, hb_m, (hrel a ⟨b₀, hbd⟩ ha hb_m).mp hrelV⟩
  · obtain ⟨had, ha_m⟩ := (hcw hu a₀).mp ha₀; obtain ⟨b, hb_m, hrelM⟩ := h1 ⟨a₀, had⟩ ha_m
    refine ⟨b.val, (hcv hw).mpr hb_m, ?_⟩
    rw [← extGraph_descSubgraph hV hR hu ((setMem_graphChildren_iff hM).mp ha_m).1,
      ← extGraph_descSubgraph hV hR hw ((setMem_graphChildren_iff hM).mp hb_m).1]
    exact (hrel ⟨a₀, had⟩ b ha_m hb_m).mpr hrelM

/-- Structural approximation `approxRel` is absolute under graph externalization. -/
theorem approxRel_extGraph_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    approxRel hV (extGraph hV hR x) (extGraph hV hR y) ↔
      @approxRel _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [approxRel_iff hV, approxRel_iff hM, isAPG_extGraph_iff hV hR, isAPG_extGraph_iff hV hR]
  have heq_iff {u w : classDom V dom} (hu : cDir hV hR u) (hw : cDir hV hR w)
      {a b : classDom V dom} (ha : a ∈ₛ ptChildrenM hV hR u) (hb : b ∈ₛ ptChildrenM hV hR w) :
      extGraph hV hR (cDesc hV hR u a) = extGraph hV hR (cDesc hV hR w b) ↔
        cDesc hV hR u a = cDesc hV hR w b :=
    ⟨extGraph_inj hV hR
      (isDirectedGraph_descSubgraph hM hu ((setMem_graphChildren_iff hM).mp ha).1)
      (isDirectedGraph_descSubgraph hM hw ((setMem_graphChildren_iff hM).mp hb).1),
      congrArg (extGraph hV hR)⟩
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ and_congr
    (children_rel_iff hV hR hx.isDirectedGraph hy.isDirectedGraph (· = ·) (· = ·)
      fun _ _ ↦ heq_iff hx.isDirectedGraph hy.isDirectedGraph)
    (children_rel_iff hV hR hy.isDirectedGraph hx.isDirectedGraph
      (fun gy gx ↦ gx = gy) (fun gy gx ↦ gx = gy)
      fun _ _ hb ha ↦ heq_iff hx.isDirectedGraph hy.isDirectedGraph ha hb)

private lemma vert_pred_iff_of_extGraph (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : cDir hV hR x) (PV : V → V → Prop) (PM : classDom V dom → classDom V dom → Prop)
    (hrel : ∀ a₁ a₂ : classDom V dom,
      @setMem _ (classSetStructure V dom mem) a₁
        (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) →
      @setMem _ (classSetStructure V dom mem) a₂
        (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) →
      (PV a₁.val a₂.val ↔ PM a₁ a₂)) :
    (∀ a₁ a₂ : V, a₁ ∈ₛ graphVert hV (extGraph hV hR x) →
      a₂ ∈ₛ graphVert hV (extGraph hV hR x) → PV a₁ a₂ → a₁ = a₂) ↔
    (∀ a₁ a₂ : classDom V dom,
      @setMem _ (classSetStructure V dom mem) a₁
        (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) →
      @setMem _ (classSetStructure V dom mem) a₂
        (@graphVert _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x) →
      PM a₁ a₂ → a₁ = a₂) :=
  ⟨fun hext a₁ a₂ h1 h2 hm ↦ Subtype.ext (hext a₁.val a₂.val
      ((val_setMem_graphVert_extGraph_iff hV hR hx).mpr h1)
      ((val_setMem_graphVert_extGraph_iff hV hR hx).mpr h2) ((hrel a₁ a₂ h1 h2).mpr hm)),
    fun hext a₁ a₂ h1 h2 hm ↦ by
      obtain ⟨hd₁, hm₁⟩ := (setMem_graphVert_extGraph_iff hV hR hx a₁).mp h1
      obtain ⟨hd₂, hm₂⟩ := (setMem_graphVert_extGraph_iff hV hR hx a₂).mp h2
      exact congrArg Subtype.val
        (hext ⟨a₁, hd₁⟩ ⟨a₂, hd₂⟩ hm₁ hm₂ ((hrel ⟨a₁, hd₁⟩ ⟨a₂, hd₂⟩ hm₁ hm₂).mp hm))⟩

/-- Graph extensionality (`IsGraphExt`) is absolute under graph externalization. -/
theorem isGraphExt_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} :
    IsGraphExt hV (extGraph hV hR x) ↔
      @IsGraphExt _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [isGraphExt_iff hV, isGraphExt_iff hM, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ vert_pred_iff_of_extGraph hV hR hx.isDirectedGraph
    (fun a₁ a₂ ↦ graphChildren hV (extGraph hV hR x) a₁ = graphChildren hV (extGraph hV hR x) a₂)
    (fun a₁ a₂ ↦ graphChildren hM x a₁ = graphChildren hM x a₂) fun _ _ _ _ ↦ by
      rw [graphChildren_extGraph hV hR hx.isDirectedGraph,
        graphChildren_extGraph hV hR hx.isDirectedGraph, classChildren_inj hV hR]

/-- Graph-isomorphism extensionality (`IsGraphIsoExt`) is absolute under graph externalization. -/
theorem isGraphIsoExt_extGraph_iff (hR : IsRiegerClass V dom mem) {x : classDom V dom} :
    IsGraphIsoExt hV (extGraph hV hR x) ↔
      @IsGraphIsoExt _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [isGraphIsoExt_iff hV, isGraphIsoExt_iff hM, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ vert_pred_iff_of_extGraph hV hR hx.isDirectedGraph
    (fun a₁ a₂ ↦ IsGraphIso hV (descSubgraph hV (extGraph hV hR x) a₁)
      (descSubgraph hV (extGraph hV hR x) a₂))
    (fun a₁ a₂ ↦ IsGraphIso hM (descSubgraph hM x a₁) (descSubgraph hM x a₂)) fun _ _ h1 h2 ↦ by
      rw [← extGraph_descSubgraph hV hR hx.isDirectedGraph h1,
        ← extGraph_descSubgraph hV hR hx.isDirectedGraph h2, isGraphIso_extGraph_iff hV hR]

private lemma isGraphIso_extGraph_rootExt (hR : IsRiegerClass V dom mem) {x : classDom V dom}
    (hx : cAPG hV hR x) :
    IsGraphIso hV (rootExt hV (extGraph hV hR x)) (extGraph hV hR
      (@rootExt _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  let hx' := hx.isDirectedGraph; let g := extGraph hV hR x
  have hg : IsAPG hV g := (isAPG_extGraph_iff hV hR).mpr hx
  by_cases hp : @HasParent _ _ hM x (graphPoint hM x)
  · have hpV : HasParent hV g (graphPoint hV g) := by
      rwa [graphPoint_extGraph hV hR hx', hasParent_extGraph_iff hV hR hx']
    let pV := freshElem hV (graphVert hV g); let pM := freshElem hM (graphVert hM x)
    have hpV_not : ¬ (pV ∈ₛ graphVert hV g) := freshElem_not_setMem hV _
    have hpM_not : ¬ (pM.val ∈ₛ graphVert hV g) :=
      fun hm ↦ freshElem_not_setMem hM _ ((val_setMem_graphVert_extGraph_iff hV hR hx').mp hm)
    let rV := rootExt hV g; let rM := extGraph hV hR (rootExt hM x)
    have hrM_dir := (isAPG_rootExt hM hx).isDirectedGraph
    have hV_rV (z : V) : z ∈ₛ graphVert hV rV ↔ z ∈ₛ graphVert hV g ∨ z = pV := by
      dsimp only [rV]
      rw [rootExt_of_hasParent hV hpV, graphVert_mkGraph, setMem_unionSet_iff,
        setMem_singletonSet_iff]
    have hV_rM (z : V) : z ∈ₛ graphVert hV rM ↔ z ∈ₛ graphVert hV g ∨ z = pM.val := by
      dsimp only [rM]
      rw [setMem_graphVert_extGraph_iff hV hR hrM_dir, rootExt_of_hasParent hM hp,
        graphVert_mkGraph]
      refine ⟨fun ⟨_, hm⟩ ↦ ((setMem_unionSet_iff hM).mp hm).imp
          (val_setMem_graphVert_extGraph_iff hV hR hx').mpr
          (congrArg Subtype.val ∘ (setMem_singletonSet_iff hM).mp), ?_⟩
      rintro (hm | rfl)
      · obtain ⟨d, m⟩ := (setMem_graphVert_extGraph_iff hV hR hx' z).mp hm
        exact ⟨d, (setMem_unionSet_iff hM).mpr (Or.inl m)⟩
      · exact ⟨pM.property, (setMem_unionSet_iff hM).mpr (Or.inr
          ((setMem_singletonSet_iff hM).mpr rfl))⟩
    have hE_rV (u w : V) : kuratowskiPair hV u w ∈ₛ graphEdge hV rV ↔
        kuratowskiPair hV u w ∈ₛ graphEdge hV g ∨
          (u = pV ∧ w ∈ₛ graphChildren hV g (graphPoint hV g)) := by
      dsimp only [rV]
      rw [rootExt_of_hasParent hV hpV, graphEdge_mkGraph, setMem_unionSet_iff,
        pair_mem_sing_prod hV]
    have hE_rM (a b : classDom V dom) : kuratowskiPair hV a.val b.val ∈ₛ graphEdge hV rM ↔
        kuratowskiPair hV a.val b.val ∈ₛ graphEdge hV g ∨
          (a = pM ∧ b.val ∈ₛ graphChildren hV g (graphPoint hV g)) := by
      dsimp only [rM]; rw [kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hrM_dir,
        rootExt_of_hasParent hM hp, graphEdge_mkGraph, setMem_unionSet_iff, pair_mem_sing_prod hM,
        kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx', graphPoint_extGraph hV hR hx',
        graphChildren_extGraph hV hR hx', val_mem_cc_iff hV hR]
    let f := insertSet hV (kuratowskiPair hV pV pM.val) (idFn hV (graphVert hV g))
    have hf_pair {u w : V} : kuratowskiPair hV u w ∈ₛ f ↔
        (u = pV ∧ w = pM.val) ∨ (u ∈ₛ graphVert hV g ∧ w = u) := by
      dsimp only [f]; rw [setMem_insertSet_iff, setMem_idFn_iff, kuratowskiPair_inj hV]
      exact or_congr_right ⟨fun ⟨a, ha, he⟩ ↦ by
          obtain ⟨rfl, h2⟩ := (kuratowskiPair_inj hV).mp he; exact ⟨ha, h2⟩,
        fun ⟨hu, hw⟩ ↦ ⟨u, hu, hw ▸ rfl⟩⟩
    have hmap : IsMapInto hV f (graphVert hV rV) (graphVert hV rM) := (isMapInto_iff hV).mpr
      ⟨fun p hp ↦ (setMem_insertSet_iff hV).mp hp |>.elim
          (· ▸ ⟨pV, pM.val, (hV_rV pV).mpr (Or.inr rfl), (hV_rM pM.val).mpr (Or.inr rfl), rfl⟩)
          fun hm ↦ let ⟨a, ha, h⟩ := (setMem_idFn_iff hV).mp hm
            h ▸ ⟨a, a, (hV_rV a).mpr (Or.inl ha), (hV_rM a).mpr (Or.inl ha), rfl⟩,
        fun z hz ↦ (hV_rV z).mp hz |>.elim
          (fun hzg ↦ ⟨z, hf_pair.mpr (Or.inr ⟨hzg, rfl⟩), fun y hy ↦ (hf_pair.mp hy).elim
            (fun h ↦ (hpV_not (h.1 ▸ hzg)).elim) (·.2)⟩)
          fun h ↦ h ▸ ⟨pM.val, hf_pair.mpr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ (hf_pair.mp hy).elim
            (·.2) (fun h ↦ (hpV_not h.1).elim)⟩⟩
    have happ_pt := fnApp_eq_of_mem hV (isMapInto_isFn hV hmap) (hf_pair.mpr (Or.inl ⟨rfl, rfl⟩))
    have happ_g {a : V} (ha : a ∈ₛ graphVert hV g) : fnApp hV f a = a :=
      fnApp_eq_of_mem hV (isMapInto_isFn hV hmap) (hf_pair.mpr (Or.inr ⟨ha, rfl⟩))
    have hbij : IsBijInto hV f (graphVert hV rV) (graphVert hV rM) :=
      (isBijInto_iff_fnApp hV).mpr ⟨hmap, fun u w hu hw heq ↦ by
        rcases (hV_rV u).mp hu with hug | rfl <;> rcases (hV_rV w).mp hw with hwg | rfl
        · rwa [happ_g hug, happ_g hwg] at heq
        · rw [happ_g hug, happ_pt] at heq; exact (hpM_not (heq ▸ hug)).elim
        · rw [happ_pt, happ_g hwg] at heq; exact (hpM_not (heq.symm ▸ hwg)).elim
        · rfl, fun y hy ↦ (hV_rM y).mp hy |>.elim
        (fun hyg ↦ ⟨y, (hV_rV y).mpr (Or.inl hyg), happ_g hyg⟩)
        (fun hy' ↦ ⟨pV, (hV_rV pV).mpr (Or.inr rfl), hy'.symm ▸ happ_pt⟩)⟩
    refine (isGraphIso_iff hV).mpr ⟨isAPG_rootExt hV hg,
      (isAPG_extGraph_iff hV hR).mpr (isAPG_rootExt hM hx), f,
      (isGraphIsoFun_iff hV).mpr ⟨hbij, ?_, fun u w hu hw ↦ ?_⟩⟩
    · rw [show graphPoint hV rV = pV by dsimp only [rV]; rw [rootExt_of_hasParent hV hpV,
          graphPoint_mkGraph], show graphPoint hV rM = pM.val by
          dsimp only [rM]; rw [graphPoint_extGraph hV hR hrM_dir, rootExt_of_hasParent hM hp,
            graphPoint_mkGraph], happ_pt]
    · have hnoV (u' : V) : ¬ kuratowskiPair hV u' pV ∈ₛ graphEdge hV rV := fun h ↦
        (hE_rV u' pV).mp h |>.elim (fun h ↦ hpV_not (hg.edge_mem h).2)
          (fun h ↦ hpV_not ((setMem_graphChildren_iff hV).mp h.2).1)
      have hnoM (a' : classDom V dom) : ¬ kuratowskiPair hV a'.val pM.val ∈ₛ graphEdge hV rM :=
        fun h ↦ (hE_rM a' pM).mp h |>.elim (fun h ↦ hpM_not (hg.edge_mem h).2)
          (fun h ↦ hpM_not ((setMem_graphChildren_iff hV).mp h.2).1)
      rcases (hV_rV w).mp hw with hwg | rfl <;> rcases (hV_rV u).mp hu with hug | rfl
      · obtain ⟨hud, _⟩ := (setMem_graphVert_extGraph_iff hV hR hx' u).mp hug
        obtain ⟨hwd, _⟩ := (setMem_graphVert_extGraph_iff hV hR hx' w).mp hwg
        rw [happ_g hug, happ_g hwg, hE_rV, hE_rM ⟨u, hud⟩ ⟨w, hwd⟩]
        exact ⟨(·.elim Or.inl fun h ↦ (hpV_not (h.1 ▸ hug)).elim),
          (·.elim Or.inl fun h ↦ (hpM_not (congrArg Subtype.val h.1 ▸ hug)).elim)⟩
      · obtain ⟨hwd, _⟩ := (setMem_graphVert_extGraph_iff hV hR hx' w).mp hwg
        rw [happ_pt, happ_g hwg, hE_rV, hE_rM pM ⟨w, hwd⟩]
        exact ⟨(·.elim (fun h ↦ (hpV_not (hg.edge_mem h).1).elim) (Or.inr ⟨rfl, ·.2⟩)),
          (·.elim (fun h ↦ (hpM_not (hg.edge_mem h).1).elim) (Or.inr ⟨rfl, ·.2⟩))⟩
      · obtain ⟨hud, _⟩ := (setMem_graphVert_extGraph_iff hV hR hx' u).mp hug
        rw [happ_g hug, happ_pt]; exact iff_of_false (hnoV u) (hnoM ⟨u, hud⟩)
      · rw [happ_pt]; exact iff_of_false (hnoV pV) (hnoM pM)
  · have hpV : ¬ HasParent hV g (graphPoint hV g) := by
      rwa [graphPoint_extGraph hV hR hx', hasParent_extGraph_iff hV hR hx']
    rw [rootExt_of_not_hasParent hV hpV, rootExt_of_not_hasParent hM hp]
    exact isGraphIso_refl hV hg

/-- Aczel's root-extension isomorphism $\cong^*$ (`starIso`) is absolute under `extGraph`. -/
theorem starIso_extGraph_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    starIso hV (extGraph hV hR x) (extGraph hV hR y) ↔
      @starIso _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [starIso_iff hV, starIso_iff hM, isAPG_extGraph_iff hV hR, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ⟨fun hiso ↦ ?_, fun hiso ↦ ?_⟩
  · exact (isGraphIso_extGraph_iff hV hR).mp (isGraphIso_trans hV (isGraphIso_symm hV
      (isGraphIso_extGraph_rootExt hV hR hx)) (isGraphIso_trans hV hiso
        (isGraphIso_extGraph_rootExt hV hR hy)))
  · exact isGraphIso_trans hV (isGraphIso_extGraph_rootExt hV hR hx) (isGraphIso_trans hV
      ((isGraphIso_extGraph_iff hV hR).mpr hiso)
      (isGraphIso_symm hV (isGraphIso_extGraph_rootExt hV hR hy)))

private noncomputable abbrev descUnionM (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :=
  @unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
    (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)

private noncomputable abbrev descUnionV (hR : IsRiegerClass V dom mem) (x y : classDom V dom) :=
  unionSet hV (descSubgraphSet hV (extGraph hV hR x)) (descSubgraphSet hV (extGraph hV hR y))

private lemma foDefOn_extQuad (hR : IsRiegerClass V dom mem) {Q : (Fin 6 → V) → Prop}
    (hQ : FODefOn V Q) : FODefOn V fun xs : Fin 2 → V ↦ ∃ u w u' w' : V,
      (∃ hu : dom.Realize Empty.elim ![u], u' = extGraph hV hR ⟨u, hu⟩) ∧
        (∃ hw : dom.Realize Empty.elim ![w], w' = extGraph hV hR ⟨w, hw⟩) ∧
        Q ![xs 0, xs 1, u, w, u', w'] :=
  (((((foDefOn_extGraph hV hR).relabel ![2, 4]).and
    (((foDefOn_extGraph hV hR).relabel ![3, 5]).and (hQ.relabel ![0, 1, 2, 3, 4, 5]))).congr
      fun _ ↦ by rw [show (fun i : Fin 6 ↦ _) ∘ ![0, 1, 2, 3, 4, 5] = ![_, _, _, _, _, _] by
        funext i; fin_cases i <;> rfl]).ex.ex.ex.ex).congr fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by
      simp only [Fin.snoc, Fin.castLT]; rfl

/-- Lift an internal relation `B_M` on `descSubgraphSet x ∪ descSubgraphSet y` in `M` to an
internal relation on `descSubgraphSet (extGraph x) ∪ descSubgraphSet (extGraph y)` in `V`. -/
noncomputable def extDescRel (hR : IsRiegerClass V dom mem) (x y B_M : classDom V dom) : V :=
  FODefOn.sepSet hV (foDefOn_extQuad hV hR ((FODefOn.eq_kuratowskiPair hV 1 4 5).and
    (foDefOn_rel3 dom mem (BoundedFormula.isAppliedB (0 : Fin 3) 1 2) 0 2 3))) ![B_M.val]
    (cartProd hV (descUnionV hV hR x y) (descUnionV hV hR x y))

private lemma mem_descUnion_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cDir hV hR x) (hy : cDir hV hR y) {u : classDom V dom}
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y)) :
    cDir hV hR u ∧ extGraph hV hR u ∈ₛ descUnionV hV hR x y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [setMem_unionSet_iff]; rcases (setMem_unionSet_iff hM).mp hu with h | h <;>
    obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
  exacts [⟨isDirectedGraph_descSubgraph hM hx ha, Or.inl ((setMem_descSubgraphSet_iff hV).mpr
    ⟨a.val, (val_setMem_graphVert_extGraph_iff hV hR hx).mpr ha, extGraph_descSubgraph hV hR hx
        ha⟩)⟩,
    ⟨isDirectedGraph_descSubgraph hM hy ha, Or.inr ((setMem_descSubgraphSet_iff hV).mpr
    ⟨a.val, (val_setMem_graphVert_extGraph_iff hV hR hy).mpr ha, extGraph_descSubgraph hV hR hy
        ha⟩)⟩]

private lemma mem_extDescUnion_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cDir hV hR x) (hy : cDir hV hR y) {w : V} (hw : w ∈ₛ descUnionV hV hR x y) :
    ∃ u : classDom V dom, @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y) ∧
      extGraph hV hR u = w := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rcases (setMem_unionSet_iff hV).mp hw with h | h <;>
    obtain ⟨a₀, ha₀, rfl⟩ := (setMem_descSubgraphSet_iff hV).mp h
  · obtain ⟨d, m⟩ := (setMem_graphVert_extGraph_iff hV hR hx a₀).mp ha₀
    exact ⟨_, (setMem_unionSet_iff hM).mpr (Or.inl ((setMem_descSubgraphSet_iff hM).mpr
      ⟨_, m, rfl⟩)), extGraph_descSubgraph hV hR hx m⟩
  · obtain ⟨d, m⟩ := (setMem_graphVert_extGraph_iff hV hR hy a₀).mp ha₀
    exact ⟨_, (setMem_unionSet_iff hM).mpr (Or.inr ((setMem_descSubgraphSet_iff hM).mpr
      ⟨_, m, rfl⟩)), extGraph_descSubgraph hV hR hy m⟩

/-- `extDescRel hV hR x y B_M` is a relation on
`descSubgraphSet hV (extGraph x) ∪ descSubgraphSet hV (extGraph y)`. -/
theorem extDescRel_isRelOn (hR : IsRiegerClass V dom mem) (x y B_M : classDom V dom) :
    IsRelOn hV (extDescRel hV hR x y B_M) (unionSet hV (descSubgraphSet hV (extGraph hV hR x))
      (descSubgraphSet hV (extGraph hV hR y))) := (isRelOn_iff hV).mpr fun _ hp ↦
  (setMem_cartProd_iff hV).mp ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hp).1

/-- Ordered-pair membership in `extDescRel hV hR x y B_M`. -/
theorem kuratowskiPair_mem_extDescRel_iff (hR : IsRiegerClass V dom mem)
    {x y B_M u w : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (hy : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)
    (hu : @setMem _ (classSetStructure V dom mem) u (@unionSet _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) x) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) y)))
    (hw : @setMem _ (classSetStructure V dom mem) w (@unionSet _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) x) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) y))) :
    kuratowskiPair hV (extGraph hV hR u) (extGraph hV hR w) ∈ₛ extDescRel hV hR x y B_M ↔
      @setMem _ (classSetStructure V dom mem) (@kuratowskiPair _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) u w) B_M := by
  obtain ⟨hud, huV⟩ := mem_descUnion_iff hV hR hx hy hu
  obtain ⟨hwd, hwV⟩ := mem_descUnion_iff hV hR hx hy hw
  dsimp only [extDescRel]; rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]; constructor
  · rintro ⟨_, u₀, w₀, u', w', ⟨hu₀, rfl⟩, ⟨hw₀, rfl⟩, heq, happ⟩
    obtain ⟨heq1, heq2⟩ := (kuratowskiPair_inj hV).mp heq
    have hu₀d := (isDirectedGraph_extGraph_iff hV hR).mp
      (heq1 ▸ (isDirectedGraph_extGraph_iff hV hR).mpr hud)
    have hw₀d := (isDirectedGraph_extGraph_iff hV hR).mp
      (heq2 ▸ (isDirectedGraph_extGraph_iff hV hR).mpr hwd)
    rw [extGraph_inj hV hR hud hu₀d heq1, extGraph_inj hV hR hwd hw₀d heq2]
    exact (isApplied_classModel_iff hV hR B_M ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩).mp happ
  · exact fun h ↦ ⟨⟨_, _, huV, hwV, rfl⟩, u.val, w.val, _, _, ⟨u.property, rfl⟩, ⟨w.property,
      rfl⟩, rfl,
      (isApplied_classModel_iff hV hR B_M u w).mpr h⟩

/-- Internalize an external relation `B_V` on
`descSubgraphSet (extGraph x) ∪ descSubgraphSet (extGraph y)` to `M`. -/
noncomputable def intDescRel (hR : IsRiegerClass V dom mem) (x y : classDom V dom)
    (B_V : V) : classDom V dom :=
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  realizeClassSet hV hR (FODefOn.sepSet hV (foDefOn_extQuad hV hR
    ((FODefOn.mem_kuratowskiPair hV 0 4 5).and (foDefOn_rel3 dom mem (isPairB (0 : Fin 3) 1 2)
      1 2 3))) ![B_V] (classChildren hV hR (@cartProd (classDom V dom) _ hM
        (descUnionM hV hR x y) (descUnionM hV hR x y))))

/-- `intDescRel hV hR x y B_V` is an internal relation on
`descSubgraphSet hM x ∪ descSubgraphSet hM y`. -/
theorem intDescRel_isRelOn (hR : IsRiegerClass V dom mem) (x y : classDom V dom) (B_V : V) :
    let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
    @IsRelOn _ (classSetStructure V dom mem) hM (intDescRel hV hR x y B_V)
      (@unionSet _ (classSetStructure V dom mem) hM
        (@descSubgraphSet _ (classSetStructure V dom mem) hM x)
        (@descSubgraphSet _ (classSetStructure V dom mem) hM y)) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  exact (isRelOn_iff hM).mpr fun p hp ↦ (setMem_cartProd_iff hM).mp
    (by dsimp only [intDescRel] at hp; rw [mem_realizeSep_iff hV hR] at hp; exact hp.1)

/-- Ordered-pair membership in `intDescRel hV hR x y B_V`. -/
theorem kuratowskiPair_mem_intDescRel_iff (hR : IsRiegerClass V dom mem)
    {x y u w : classDom V dom} {B_V : V}
    (hu : @setMem _ (classSetStructure V dom mem) u (@unionSet _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) x) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) y)))
    (hw : @setMem _ (classSetStructure V dom mem) w (@unionSet _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) x) (@descSubgraphSet _ (classSetStructure V dom mem)
        (hR.model_zfcMinusTheory hV) y))) :
    @setMem _ (classSetStructure V dom mem)
        (@kuratowskiPair _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) u w)
        (intDescRel hV hR x y B_V) ↔
      kuratowskiPair hV (extGraph hV hR u) (extGraph hV hR w) ∈ₛ B_V := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  dsimp only [intDescRel]; rw [mem_realizeSep_iff hV hR]; constructor
  · rintro ⟨_, u₀, w₀, u', w', ⟨hu₀, rfl⟩, ⟨hw₀, rfl⟩, hmem, hpair⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hM).mp
      ((isPair_classModel_iff hV hR (@kuratowskiPair _ _ hM u w) ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩).mp hpair)
    exact hmem
  · exact fun h ↦ ⟨(setMem_cartProd_iff hM).mpr ⟨u, w, hu, hw, rfl⟩, u.val, w.val, _, _,
      ⟨u.property, rfl⟩,
      ⟨w.property, rfl⟩, h, (isPair_classModel_iff hV hR _ u w).mpr rfl⟩

private lemma descUnion_all_isAPG (hR : IsRiegerClass V dom mem) {x y : classDom V dom}
    (hx : cAPG hV hR x) (hy : cAPG hV hR y) :
    (∀ g, @setMem _ (classSetStructure V dom mem) g (descUnionM hV hR x y) → cAPG hV hR g) ∧
      (∀ g : V, g ∈ₛ descUnionV hV hR x y → IsAPG hV g) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hM' (g) (hg : g ∈ₛ descUnionM hV hR x y) : IsAPG hM g := by
    rcases (setMem_unionSet_iff hM).mp hg with h | h <;>
      obtain ⟨a, ha, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
    · exact isAPG_descSubgraph hM hx.isDirectedGraph ha
    · exact isAPG_descSubgraph hM hy.isDirectedGraph ha
  exact ⟨hM', fun g hg ↦ by
    obtain ⟨u, hu, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg
    exact (isAPG_extGraph_iff hV hR).mpr (hM' u hu)⟩

/-- Regularity (`IsRegularRelOn`) is preserved and reflected by `extDescRel`. -/
theorem isRegularRelOn_extDescRel_iff (hR : IsRiegerClass V dom mem) {x y B_M : classDom V dom}
    (hx : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (hy : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)
    (hb : @IsRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M
      (@unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
        (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y))) :
    IsRegularRelOn hV (extDescRel hV hR x y B_M)
        (unionSet hV (descSubgraphSet hV (extGraph hV hR x))
          (descSubgraphSet hV (extGraph hV hR y))) ↔
      @IsRegularRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M
        (@unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  obtain ⟨hAPG_M, hAPG_V⟩ := descUnion_all_isAPG hV hR hx hy
  have htr {u w} (hu : u ∈ₛ descUnionM hV hR x y) (hw : w ∈ₛ descUnionM hV hR x y) :=
    kuratowskiPair_mem_extDescRel_iff hV hR (B_M := B_M) hx.isDirectedGraph hy.isDirectedGraph
      hu hw
  have hmu {u} (hu : u ∈ₛ descUnionM hV hR x y) :=
    (mem_descUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hu).2
  have hex {g} (hg : g ∈ₛ descUnionV hV hR x y) :=
    mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg
  rw [isRegularRelOn_iff hV, isRegularRelOn_iff hM, isEquivOnRel_iff hV, isEquivOnRel_iff hM,
    isReflOnRel_iff hV, isReflOnRel_iff hM, isSymmOnRel_iff hV, isSymmOnRel_iff hM,
    isTransOnRel_iff hV, isTransOnRel_iff hM]; constructor
  · rintro ⟨_, ⟨⟨_, hrefl⟩, ⟨_, hsymm⟩, ⟨_, htrans⟩⟩, ha, hi⟩
    exact ⟨hAPG_M, ⟨⟨hb, fun u hu ↦ (htr hu hu).mp (hrefl _ (hmu hu))⟩,
      ⟨hb, fun u w hu hw m ↦ (htr hw hu).mp (hsymm _ _ (hmu hu) (hmu hw) ((htr hu hw).mpr m))⟩,
      ⟨hb, fun u w z hu hw hz m1 m2 ↦ (htr hu hz).mp (htrans _ _ _ (hmu hu) (hmu hw) (hmu hz)
        ((htr hu hw).mpr m1) ((htr hw hz).mpr m2))⟩⟩,
      fun u w hu hw h ↦ (htr hu hw).mp
        (ha _ _ (hmu hu) (hmu hw) ((approxRel_extGraph_iff hV hR).mpr h)),
      fun u w hu hw h ↦ (htr hu hw).mp
        (hi _ _ (hmu hu) (hmu hw) ((isGraphIso_extGraph_iff hV hR).mpr h))⟩
  · rintro ⟨_, ⟨⟨_, hrefl⟩, ⟨_, hsymm⟩, ⟨_, htrans⟩⟩, ha, hi⟩
    have hr := extDescRel_isRelOn hV hR x y B_M
    refine ⟨hAPG_V, ⟨⟨hr, fun g hg ↦ ?_⟩, ⟨hr, fun g₁ g₂ h1 h2 m ↦ ?_⟩,
      ⟨hr, fun g₁ g₂ g₃ h1 h2 h3 m1 m2 ↦ ?_⟩⟩, fun g₁ g₂ h1 h2 h ↦ ?_, fun g₁ g₂ h1 h2 h ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := hex hg; exact (htr hu hu).mpr (hrefl u hu)
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hw hu).mpr (hsymm u w hu hw ((htr hu hw).mp m))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      obtain ⟨z, hz, rfl⟩ := hex h3
      exact (htr hu hz).mpr (htrans u w z hu hw hz ((htr hu hw).mp m1) ((htr hw hz).mp m2))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hu hw).mpr (ha u w hu hw ((approxRel_extGraph_iff hV hR).mp h))
    · obtain ⟨u, hu, rfl⟩ := hex h1; obtain ⟨w, hw, rfl⟩ := hex h2
      exact (htr hu hw).mpr (hi u w hu hw ((isGraphIso_extGraph_iff hV hR).mp h))

private lemma descSubgraph_mem_descUnion (hR : IsRiegerClass V dom mem) {x y u a : classDom V dom}
    (hx : cDir hV hR x) (hy : cDir hV hR y)
    (hu : @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y))
    (ha : @setMem _ (classSetStructure V dom mem) a (ptChildrenM hV hR u)) :
    @setMem _ (classSetStructure V dom mem) (cDesc hV hR u a) (descUnionM hV hR x y) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hau := ((setMem_graphChildren_iff hM).mp ha).1
  dsimp only [cDesc]; rw [setMem_unionSet_iff]
  rcases (setMem_unionSet_iff hM).mp hu with h | h <;>
    obtain ⟨c, hc, rfl⟩ := (setMem_descSubgraphSet_iff hM).mp h
  · rw [descSubgraph_descSubgraph hM hx hc hau]
    exact Or.inl ((setMem_descSubgraphSet_iff hM).mpr
      ⟨a, ((setMem_graphVert_descSubgraph_iff hM).mp hau).1, rfl⟩)
  · rw [descSubgraph_descSubgraph hM hy hc hau]
    exact Or.inr ((setMem_descSubgraphSet_iff hM).mpr
      ⟨a, ((setMem_graphVert_descSubgraph_iff hM).mp hau).1, rfl⟩)

private lemma isBisimRelOn_transfer (hR : IsRiegerClass V dom mem) {x y B_M : classDom V dom}
    {B_V : V} (hx : cAPG hV hR x) (hy : cAPG hV hR y) (hbV : IsRelOn hV B_V (descUnionV hV hR x y))
    (hbM : @IsRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M
      (descUnionM hV hR x y))
    (hp : ∀ u w : classDom V dom,
      @setMem _ (classSetStructure V dom mem) u (descUnionM hV hR x y) →
      @setMem _ (classSetStructure V dom mem) w (descUnionM hV hR x y) →
      (kuratowskiPair hV (extGraph hV hR u) (extGraph hV hR w) ∈ₛ B_V ↔
        @setMem _ (classSetStructure V dom mem) (cPair hV hR u w) B_M)) :
    IsBisimRelOn hV B_V (descUnionV hV hR x y) ↔ @IsBisimRelOn _ (classSetStructure V dom mem)
      (hR.model_zfcMinusTheory hV) B_M (descUnionM hV hR x y) := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  obtain ⟨hAPG_M, hAPG_V⟩ := descUnion_all_isAPG hV hR hx hy
  have hsub {u a} (hu : u ∈ₛ descUnionM hV hR x y) (ha : a ∈ₛ ptChildrenM hV hR u) :=
    descSubgraph_mem_descUnion hV hR hx.isDirectedGraph hy.isDirectedGraph hu ha
  have dir₁ {u w} (hu : u ∈ₛ descUnionM hV hR x y) (hw : w ∈ₛ descUnionM hV hR x y) :=
    children_rel_iff hV hR (hAPG_M u hu).isDirectedGraph (hAPG_M w hw).isDirectedGraph
      (fun g₁ g₂ ↦ kuratowskiPair hV g₁ g₂ ∈ₛ B_V) (fun g₁ g₂ ↦ cPair hV hR g₁ g₂ ∈ₛ B_M)
      fun _ _ ha hb ↦ hp _ _ (hsub hu ha) (hsub hw hb)
  have dir₂ {u w} (hu : u ∈ₛ descUnionM hV hR x y) (hw : w ∈ₛ descUnionM hV hR x y) :=
    children_rel_iff hV hR (hAPG_M w hw).isDirectedGraph (hAPG_M u hu).isDirectedGraph
      (fun g₂ g₁ ↦ kuratowskiPair hV g₁ g₂ ∈ₛ B_V) (fun g₂ g₁ ↦ cPair hV hR g₁ g₂ ∈ₛ B_M)
      fun _ _ hb ha ↦ hp _ _ (hsub hu ha) (hsub hw hb)
  rw [isBisimRelOn_iff hV, isBisimRelOn_iff hM]; constructor
  · rintro ⟨_, _, hstep⟩; refine ⟨hAPG_M, hbM, fun u w huw ↦ ?_⟩
    obtain ⟨_, _, hu, hw, heq⟩ := ((isRelOn_iff hM).mp hbM) _ huw
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hM).mp heq
    obtain ⟨h1, h2⟩ := hstep _ _ ((hp u w hu hw).mpr huw)
    exact ⟨(dir₁ hu hw).mp h1, (dir₂ hu hw).mp h2⟩
  · rintro ⟨_, _, hstep⟩; refine ⟨hAPG_V, hbV, fun g₁ g₂ hg12 ↦ ?_⟩
    obtain ⟨_, _, hg1, hg2, heq⟩ := ((isRelOn_iff hV).mp hbV) _ hg12
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    obtain ⟨u, hu, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg1
    obtain ⟨w, hw, rfl⟩ := mem_extDescUnion_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hg2
    obtain ⟨h1, h2⟩ := hstep u w ((hp u w hu hw).mp hg12)
    exact ⟨(dir₁ hu hw).mpr h1, (dir₂ hu hw).mpr h2⟩

/-- Bisimulation (`IsBisimRelOn`) is preserved and reflected by `extDescRel`. -/
theorem isBisimRelOn_extDescRel_iff (hR : IsRiegerClass V dom mem) {x y B_M : classDom V dom}
    (hx : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
    (hy : @IsAPG _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)
    (hb : @IsRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M
      (@unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
        (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
        (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y))) :
    IsBisimRelOn hV (extDescRel hV hR x y B_M)
        (unionSet hV (descSubgraphSet hV (extGraph hV hR x))
          (descSubgraphSet hV (extGraph hV hR y))) ↔
      @IsBisimRelOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M
        (@unionSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x)
          (@descSubgraphSet _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y)) := by
  let _ := classSetStructure V dom mem
  exact isBisimRelOn_transfer hV hR hx hy (extDescRel_isRelOn hV hR x y B_M) hb fun _ _ hu hw ↦
    kuratowskiPair_mem_extDescRel_iff hV hR hx.isDirectedGraph hy.isDirectedGraph hu hw

/-- Relation-bisimulation extensionality (`IsRelSimExtOn`) transfers across `extDescRel`. -/
theorem isRelSimExtOn_extDescRel_iff (hR : IsRiegerClass V dom mem) {x y B_M : classDom V dom}
    (hy : @IsDirectedGraph _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) y) :
    IsRelSimExtOn hV (extDescRel hV hR x y B_M) (extGraph hV hR x) ↔
      @IsRelSimExtOn _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) B_M x := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  have hm {a} (ha : a ∈ₛ graphVert hM x) : descSubgraph hM x a ∈ₛ descUnionM hV hR x y :=
    (setMem_unionSet_iff hM).mpr (Or.inl ((setMem_descSubgraphSet_iff hM).mpr ⟨a, ha, rfl⟩))
  rw [isRelSimExtOn_iff hV, isRelSimExtOn_iff hM, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ vert_pred_iff_of_extGraph hV hR hx.isDirectedGraph
    (fun a₁ a₂ ↦ kuratowskiPair hV (descSubgraph hV (extGraph hV hR x) a₁)
      (descSubgraph hV (extGraph hV hR x) a₂) ∈ₛ extDescRel hV hR x y B_M)
    (fun a₁ a₂ ↦ kuratowskiPair hM (descSubgraph hM x a₁) (descSubgraph hM x a₂) ∈ₛ B_M)
    fun a₁ a₂ h1 h2 ↦ by rw [← extGraph_descSubgraph hV hR hx.isDirectedGraph h1,
      ← extGraph_descSubgraph hV hR hx.isDirectedGraph h2, kuratowskiPair_mem_extDescRel_iff hV hR
        hx.isDirectedGraph hy (hm h1) (hm h2)]

/-- Maximal bisimulation `maxBisim` is absolute under graph externalization. -/
theorem maxBisim_extGraph_iff (hR : IsRiegerClass V dom mem) {x y : classDom V dom} :
    maxBisim hV (extGraph hV hR x) (extGraph hV hR y) ↔
      @maxBisim _ (classSetStructure V dom mem) (hR.model_zfcMinusTheory hV) x y := by
  let _ := classSetStructure V dom mem; let hM := hR.model_zfcMinusTheory hV
  rw [maxBisim_iff hV, maxBisim_iff hM, isAPG_extGraph_iff hV hR, isAPG_extGraph_iff hV hR]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  have hx_mem : x ∈ₛ descUnionM hV hR x y := (setMem_unionSet_iff hM).mpr (Or.inl
    ((setMem_descSubgraphSet_iff hM).mpr ⟨_, hx.point_mem, (descSubgraph_point hM hx).symm⟩))
  have hy_mem : y ∈ₛ descUnionM hV hR x y := (setMem_unionSet_iff hM).mpr (Or.inr
    ((setMem_descSubgraphSet_iff hM).mpr ⟨_, hy.point_mem, (descSubgraph_point hM hy).symm⟩))
  exact ⟨fun ⟨B_V, hbis, hxy⟩ ↦ ⟨intDescRel hV hR x y B_V, (isBisimRelOn_transfer hV hR hx hy
      ((isBisimRelOn_iff hV).mp hbis).2.1 (intDescRel_isRelOn hV hR x y B_V)
      fun _ _ hu hw ↦ (kuratowskiPair_mem_intDescRel_iff hV hR hu hw).symm).mp hbis,
      (kuratowskiPair_mem_intDescRel_iff hV hR hx_mem hy_mem).mpr hxy⟩,
    fun ⟨B_M, hbis, hxy⟩ ↦ ⟨extDescRel hV hR x y B_M,
      (isBisimRelOn_extDescRel_iff hV hR hx hy ((isBisimRelOn_iff hM).mp hbis).2.1).mpr hbis,
      (kuratowskiPair_mem_extDescRel_iff hV hR hx.isDirectedGraph hy.isDirectedGraph
        hx_mem hy_mem).mpr hxy⟩⟩

end AbsolutenessSection

/-! ### 4. Transitive Rieger classes and `ZFSet` witnesses -/

/-- A Rieger class `(dom, mem)` in `V` is *transitive* if `dom` is downward-closed under `∈ₛ`
and `mem` agrees with ambient `∈ₛ` on `classDom V dom`. -/
def IsTransitiveRiegerClass (V : Type u) [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) : Prop :=
  IsRiegerClass V dom mem ∧
    (∀ x : classDom V dom, ∀ y : V, y ∈ₛ x.val → dom.Realize Empty.elim ![y]) ∧
    ∀ x y : classDom V dom, mem.Realize Empty.elim ![x.val, y.val] ↔ x.val ∈ₛ y.val

/-- Characterization of `IsTransitiveRiegerClass`. -/
@[simp] theorem isTransitiveRiegerClass_iff {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2} :
    IsTransitiveRiegerClass V dom mem ↔ IsRiegerClass V dom mem ∧
      (∀ x : classDom V dom, ∀ y : V, y ∈ₛ x.val → dom.Realize Empty.elim ![y]) ∧
      ∀ x y : classDom V dom, mem.Realize Empty.elim ![x.val, y.val] ↔ x.val ∈ₛ y.val := Iff.rfl

/-- Underlying `IsRiegerClass` projection of `IsTransitiveRiegerClass`. -/
theorem IsTransitiveRiegerClass.isRiegerClass {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hT : IsTransitiveRiegerClass V dom mem) : IsRiegerClass V dom mem := hT.1

/-- Transitivity projection of `IsTransitiveRiegerClass`. -/
theorem IsTransitiveRiegerClass.mem_dom {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hT : IsTransitiveRiegerClass V dom mem) {x : classDom V dom} {y : V}
    (hy : y ∈ₛ x.val) : dom.Realize Empty.elim ![y] := hT.2.1 x y hy

/-- Membership-agreement projection of `IsTransitiveRiegerClass`. -/
theorem IsTransitiveRiegerClass.mem_iff {V : Type u} [Language.set.Structure V]
    {dom : Language.set.BoundedFormula Empty 1} {mem : Language.set.BoundedFormula Empty 2}
    (hT : IsTransitiveRiegerClass V dom mem) (x y : classDom V dom) :
    mem.Realize Empty.elim ![x.val, y.val] ↔ x.val ∈ₛ y.val := hT.2.2 x y

/-- For any transitive Rieger class `(dom, mem)`, graph externalization is the identity on
internal directed pointed graphs: `extGraph hV hT.isRiegerClass x = x.1`. -/
theorem extGraph_eq_val_of_isTransitiveRiegerClass {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {dom : Language.set.BoundedFormula Empty 1}
    {mem : Language.set.BoundedFormula Empty 2} (hT : IsTransitiveRiegerClass V dom mem)
    {x : classDom V dom}
    (hx : @IsDirectedGraph _ (classSetStructure V dom mem)
      (hT.isRiegerClass.model_zfcMinusTheory hV) x) :
    extGraph hV hT.isRiegerClass x = x.val := by
  let _ := classSetStructure V dom mem; let hR := hT.isRiegerClass
  let hM := hR.model_zfcMinusTheory hV
  have hchild (z : classDom V dom) : classChildren hV hR z = z.val := ext_of_model hV fun w ↦
    (setMem_classChildren_iff hV hR).trans ⟨fun ⟨hw, hm⟩ ↦ (hT.mem_iff ⟨w, hw⟩ z).mp hm,
      fun hwx ↦ ⟨hT.mem_dom hwx, (hT.mem_iff ⟨w, hT.mem_dom hwx⟩ z).mpr hwx⟩⟩
  have hmem_v {s : classDom V dom} {Q : V → Prop} (hQ : ∀ z : classDom V dom, z ∈ₛ s ↔ Q z.val)
      (hQd : ∀ w, Q w → dom.Realize Empty.elim ![w]) (w : V) : w ∈ₛ s.val ↔ Q w :=
    ⟨fun hw ↦ (hQ ⟨w, hT.mem_dom hw⟩).mp (classDom_setMem_iff.mpr ((hT.mem_iff _ _).mpr hw)),
      fun hq ↦ (hT.mem_iff ⟨w, hQd w hq⟩ s).mp (classDom_setMem_iff.mp ((hQ _).mpr hq))⟩
  have hpair_val (a b : classDom V dom) : (kuratowskiPair hM a b).val =
      kuratowskiPair hV a.val b.val :=
    let ⟨sM, tM, hsM, htM, hpM⟩ := isKuratowskiPair_kuratowskiPair hM a b
    (isKuratowskiPair_iff_eq hV).mp ⟨sM.val, tM.val,
      hmem_v (fun z ↦ (hsM z).trans Subtype.ext_iff) (fun _ h ↦ h ▸ a.property),
      hmem_v (fun z ↦ (htM z).trans (or_congr Subtype.ext_iff Subtype.ext_iff))
        (fun _ h ↦ h.elim (· ▸ a.property) (· ▸ b.property)),
      hmem_v (fun z ↦ (hpM z).trans (or_congr Subtype.ext_iff Subtype.ext_iff))
        (fun _ h ↦ h.elim (· ▸ sM.property) (· ▸ tM.property))⟩
  have he_eq : graphEdge hV (extGraph hV hR x) = (graphEdge hM x).val := ext_of_model hV fun p ↦
    ⟨fun hp ↦ let ⟨a, b, heq, hed⟩ := (setMem_graphEdge_extGraph_iff hV hR hx p).mp hp
      heq ▸ hpair_val a b ▸ (hT.mem_iff (kuratowskiPair hM a b) (graphEdge hM x)).mp
        (classDom_setMem_iff.mp hed), fun hp ↦ by
      have hpM : ⟨p, hT.mem_dom hp⟩ ∈ₛ graphEdge hM x :=
        classDom_setMem_iff.mpr ((hT.mem_iff ⟨p, hT.mem_dom hp⟩ _).mpr hp)
      obtain ⟨a, b, -, -, heq⟩ := ((isRelOn_iff hM).mp hx.edge_isRelOn) _ hpM
      have heq_V : p = kuratowskiPair hV a.val b.val :=
        (congrArg Subtype.val heq).trans (hpair_val a b)
      rw [heq_V, kuratowskiPair_mem_graphEdge_extGraph_iff hV hR hx]; exact heq ▸ hpM⟩
  have hmk : (mkGraph hM (graphVert hM x) (graphEdge hM x) (graphPoint hM x)).val =
      mkGraph hV (graphVert hM x).val (graphEdge hM x).val (graphPoint hM x).val := by
    rw [mkGraph_def hM, mkGraph_def hV, hpair_val, hpair_val]
  rw [← ((isDirectedGraph_extGraph_iff hV hR).mpr hx).mkGraph_eq, graphVert_extGraph hV hR hx,
    hchild, he_eq, graphPoint_extGraph hV hR hx, ← hmk, hx.mkGraph_eq]

/-- `(wfDomFormula, bmem 0 1)` forms a transitive Rieger class in any `V ⊨ zfcMinusTheory`. -/
theorem isTransitiveRiegerClass_wfDomFormula {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) : IsTransitiveRiegerClass V wfDomFormula.{u} (bmem 0 1) := by
  have hmem (x y : classDom V wfDomFormula.{u}) :
      (bmem 0 1).Realize Empty.elim ![x.val, y.val] ↔ x.val ∈ₛ y.val := by
    simp only [realize_bmem, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine isTransitiveRiegerClass_iff.mpr ⟨isRiegerClass_iff.mpr ⟨fun x y h ↦ Subtype.ext
      (ext_of_model hV fun w ↦ ⟨fun hwx ↦ (hmem _ _).mp ((h ⟨w, (realize_wfDomFormula_iff hV w).mpr
          (isWF_mem hV (wfDom.isWF hV x) hwx)⟩).mp ((hmem _ _).mpr hwx)),
        fun hwy ↦ (hmem _ _).mp ((h ⟨w, (realize_wfDomFormula_iff hV w).mpr
          (isWF_mem hV (wfDom.isWF hV y) hwy)⟩).mpr ((hmem _ _).mpr hwy))⟩),
    fun x ↦ ⟨x.val, fun _ ↦ hmem _ _⟩,
    fun s hs ↦ ⟨⟨s, (realize_wfDomFormula_iff hV s).mpr (isWF_of_subset_isWF hV fun w hw ↦
      (realize_wfDomFormula_iff hV w).mp (hs w hw))⟩, fun _ ↦ hmem _ _⟩⟩,
    fun x y hy ↦ (realize_wfDomFormula_iff hV y).mpr (isWF_mem hV (wfDom.isWF hV x) hy), hmem⟩

/-- Concrete `ZFSet` witnesses for graph externalization on `wfDom ZFSet.{u}`. -/
theorem zfset_graphExternalization_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let hT := isTransitiveRiegerClass_wfDomFormula.{u + 1} hZF
    let hR := hT.isRiegerClass; let hM := hR.model_zfcMinusTheory hZF
    let _ := classSetStructure ZFSet.{u} wfDomFormula.{u + 1} (bmem 0 1)
    let g₀ := @canonicalPic (classDom ZFSet.{u} wfDomFormula.{u + 1}) _ hM (@emptySet _ _ hM)
    let e₀ := @emptySet (classDom ZFSet.{u} wfDomFormula.{u + 1}) _ hM
    IsTransitiveRiegerClass ZFSet.{u} wfDomFormula.{u + 1} (bmem 0 1) ∧
      extGraph hZF hR g₀ = g₀.val ∧ IsAPG hZF (extGraph hZF hR g₀) ∧
      IsGraphExt hZF (extGraph hZF hR g₀) ∧ IsGraphIsoExt hZF (extGraph hZF hR g₀) ∧
      starIso hZF (extGraph hZF hR g₀) (extGraph hZF hR g₀) ∧
      maxBisim hZF (extGraph hZF hR g₀) (extGraph hZF hR g₀) ∧
      extGraph hZF hR e₀ = emptySet hZF ∧ ¬ IsDirectedGraph hZF (extGraph hZF hR e₀) := by
  intro hZF hT hR hM _ g₀ e₀
  have hapg : @IsAPG (classDom ZFSet.{u} wfDomFormula.{u + 1}) _ hM g₀ := isAPG_canonicalPic hM _
  have hiso_ext : @IsGraphIsoExt (classDom ZFSet.{u} wfDomFormula.{u + 1}) _ hM g₀ :=
    (isGraphIsoExt_iff hM).mpr ⟨hapg, fun a₁ a₂ h1 h2 _ ↦ by
      have hsing : @IsTransitiveSet (classDom ZFSet.{u} wfDomFormula.{u + 1}) _
          (@singletonSet _ _ hM e₀) := fun a ha b hb ↦ by
        rw [(setMem_singletonSet_iff hM).mp ha] at hb; exact (not_setMem_emptySet hM b hb).elim
      dsimp only [g₀] at h1 h2; rw [graphVert_canonicalPic hM,
        trcl_eq_self_of_isTransitiveSet hM hsing, setMem_singletonSet_iff hM] at h1 h2
      exact h1.trans h2.symm⟩
  exact ⟨hT, extGraph_eq_val_of_isTransitiveRiegerClass hZF hT hapg.isDirectedGraph,
    (isAPG_extGraph_iff hZF hR).mpr hapg, (isGraphExt_extGraph_iff hZF hR).mpr
      (isGraphExt_canonicalPic hM _), (isGraphIsoExt_extGraph_iff hZF hR).mpr hiso_ext,
    (starIso_extGraph_iff hZF hR).mpr
      ((starIso_iff hM).mpr ⟨hapg, hapg, isGraphIso_refl hM (isAPG_rootExt hM hapg)⟩),
    (maxBisim_extGraph_iff hZF hR).mpr (maxBisim_of_isBisimGraphRel hM
      ((UniformFODef.isGraphIso (0 : Fin 2) 1).foDefOn _ hM)
      (isBisimGraphRel_isGraphIso hM) (isGraphIso_refl hM hapg)),
    extGraph_of_not_isDirectedGraph hZF hR (not_isDirectedGraph_emptySet hM),
    fun hd ↦ not_isDirectedGraph_emptySet hM ((isDirectedGraph_extGraph_iff hZF hR).mp hd)⟩

end FirstOrder.Language
