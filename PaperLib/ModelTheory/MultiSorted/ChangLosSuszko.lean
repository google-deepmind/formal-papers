module

public import PaperLib.ModelTheory.MultiSorted.InductiveTheory

import PaperLib.ModelTheory.MultiSorted.ElementaryAmalgamation
import PaperLib.ModelTheory.MultiSorted.SandwichStep

/-!
# Inductive Multi-Sorted Theories and the Chang-Łoś-Suszko Theorem

This module defines inductive ($\forall\exists$-axiomatizable) multi-sorted theories
(`MSTheory.IsInductive`), chain-closed theories (`MSTheory.IsChainClosed`), and
directed-colimit-closed theories (`MSTheory.IsDirectedColimitClosed`) over an arbitrary sort type
`S : Type w` (allowing empty sort carriers unconditionally), and proves the full 3-way multi-sorted
Chang-Łoś-Suszko theorem (`MSTheory.isInductive_tfae`) together with concrete separating examples.

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.IsInductive`,
  `FirstOrder.MSLanguage.MSTheory.IsChainClosed`,
  `FirstOrder.MSLanguage.MSTheory.IsDirectedColimitClosed`: inductive, chain-closed, and
  directed-colimit-closed multi-sorted theories.
- `FirstOrder.MSLanguage.MSTheory.IsInductive.models_msDirectLimit`,
  `FirstOrder.MSLanguage.MSTheory.IsInductive.isDirectedColimitClosed`,
  `FirstOrder.MSLanguage.MSTheory.IsDirectedColimitClosed.isChainClosed`,
  `FirstOrder.MSLanguage.MSTheory.IsChainClosed.isInductive`: closure and axiomatizability bridges.
- `FirstOrder.MSLanguage.MSTheory.isInductive_iff_isDirectedColimitClosed`,
  `FirstOrder.MSLanguage.MSTheory.isInductive_iff_isChainClosed`,
  `FirstOrder.MSLanguage.MSTheory.isChainClosed_iff_isDirectedColimitClosed`,
  `FirstOrder.MSLanguage.MSTheory.isInductive_tfae`: the multi-sorted Chang-Łoś-Suszko equivalence.
-/

section ChangLosSuszko

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- A multi-sorted theory `T : L.MSTheory` is *inductive* (`IsInductive`) when it is semantically
equivalent to a theory consisting entirely of universal-existential ($\forall\exists$) sentences. -/
@[expose] public def MSTheory.IsInductive (T : L.MSTheory) : Prop :=
  ∃ T₀ : L.MSTheory, (∀ φ ∈ T₀, φ.IsUniversalExistential) ∧
    ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T ↔ M ⊨ T₀

/-- Definitional unfolding of `MSTheory.IsInductive`. -/
public lemma MSTheory.isInductive_def (T : L.MSTheory) :
    T.IsInductive ↔ ∃ T₀ : L.MSTheory, (∀ φ ∈ T₀, φ.IsUniversalExistential) ∧
      ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T ↔ M ⊨ T₀ := Iff.rfl

/-- Characterization of `MSTheory.IsInductive` via universal-existential axiomatizability. -/
public lemma MSTheory.isInductive_iff {T : L.MSTheory} :
    T.IsInductive ↔ ∃ T₀ : L.MSTheory, (∀ φ ∈ T₀, φ.IsUniversalExistential) ∧
      ∀ (M : S → Type (max u v w)) [L.MSStructure M], M ⊨ T ↔ M ⊨ T₀ := Iff.rfl

/-- The class of models of `T` in `Type (max u v w)` is closed under colimits of nonempty linearly
ordered chains of `L`-embeddings (`IsChainClosed`). -/
@[expose] public def MSTheory.IsChainClosed (T : L.MSTheory) : Prop :=
  ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
    (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
    (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T

/-- Definitional unfolding of `MSTheory.IsChainClosed`. -/
public lemma MSTheory.isChainClosed_def (T : L.MSTheory) :
    T.IsChainClosed ↔
      ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
        (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
        (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T := Iff.rfl

/-- Characterization of `MSTheory.IsChainClosed` via colimits of nonempty chains of embeddings. -/
public lemma MSTheory.isChainClosed_iff {T : L.MSTheory} :
    T.IsChainClosed ↔
      ∀ (ι : Type (max u v w)) [LinearOrder ι] [Nonempty ι]
        (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
        (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T := Iff.rfl

/-- The class of models of `T` in `Type (max u v w)` is closed under directed colimits of
`L`-embeddings (`IsDirectedColimitClosed`). -/
@[expose] public def MSTheory.IsDirectedColimitClosed (T : L.MSTheory) : Prop :=
  ∀ (ι : Type (max u v w)) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
    (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T

/-- Definitional unfolding of `MSTheory.IsDirectedColimitClosed`. -/
public lemma MSTheory.isDirectedColimitClosed_def (T : L.MSTheory) :
    T.IsDirectedColimitClosed ↔
      ∀ (ι : Type (max u v w)) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
        (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T := Iff.rfl

/-- Characterization of `MSTheory.IsDirectedColimitClosed` via directed colimits of embeddings. -/
public lemma MSTheory.isDirectedColimitClosed_iff {T : L.MSTheory} :
    T.IsDirectedColimitClosed ↔
      ∀ (ι : Type (max u v w)) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (G : ι → S → Type (max u v w)) [∀ i, L.MSStructure (G i)]
        (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f),
        (∀ i, G i ⊨ T) → MSDirectLimit G f hf ⊨ T := Iff.rfl

private lemma models_iff_of_small_equiv {T T₀ : L.MSTheory}
    (hT₀_iff : ∀ (M₀ : S → Type (max u v w)) [L.MSStructure M₀], M₀ ⊨ T ↔ M₀ ⊨ T₀)
    (M : S → Type w₁) [L.MSStructure M] : M ⊨ T ↔ M ⊨ T₀ := by
  obtain ⟨M_s, inst_s, ⟨g⟩⟩ := exists_small_elementaryEmbedding (L := L) M
  have h₁ : M ⊨ T ↔ @MSTheory.Models S L M_s inst_s T :=
    ⟨fun h φ hφ ↦ (g.map_sentence φ).mpr (h φ hφ),
      fun h φ hφ ↦ (g.map_sentence φ).mp (h φ hφ)⟩
  have h₂ : M ⊨ T₀ ↔ @MSTheory.Models S L M_s inst_s T₀ :=
    ⟨fun h φ hφ ↦ (g.map_sentence φ).mpr (h φ hφ),
      fun h φ hφ ↦ (g.map_sentence φ).mp (h φ hφ)⟩
  exact h₁.trans ((@hT₀_iff M_s inst_s).trans h₂.symm)

/-- Every inductive theory is closed under arbitrary directed colimits of `L`-embeddings in every
universe. -/
public theorem MSTheory.IsInductive.models_msDirectLimit {T : L.MSTheory} (hT : T.IsInductive)
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (G : ι → S → Type w₁) [∀ i, L.MSStructure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪[L] G j) (hf : IsMSDirectedSystem L G f)
    (hG : ∀ i, G i ⊨ T) :
    MSDirectLimit G f hf ⊨ T := by
  obtain ⟨T₀, hT₀_ae, hT₀_iff⟩ := hT
  rw [models_iff_of_small_equiv hT₀_iff (MSDirectLimit G f hf)]
  intro φ hφ
  exact MSDirectLimit.realize_of_isUniversalExistential hf (hT₀_ae φ hφ)
    fun i ↦ (models_iff_of_small_equiv hT₀_iff (G i)).mp (hG i) φ hφ

/-- Every inductive multi-sorted theory is closed under directed colimits
(`IsDirectedColimitClosed`). -/
public theorem MSTheory.IsInductive.isDirectedColimitClosed {T : L.MSTheory}
    (hT : T.IsInductive) : T.IsDirectedColimitClosed :=
  fun _ _ _ _ G _ f hf hG ↦ hT.models_msDirectLimit G f hf hG

/-- Every directed-colimit-closed multi-sorted theory is closed under linear chains
(`IsChainClosed`). -/
public theorem MSTheory.IsDirectedColimitClosed.isChainClosed {T : L.MSTheory}
    (hT : T.IsDirectedColimitClosed) : T.IsChainClosed :=
  fun ι _ _ G _ f hf hG ↦ hT ι G f hf hG

private structure CLSChainState (T : L.MSTheory) where
  A : S → Type (max u v w)
  B : S → Type (max u v w)
  strA : L.MSStructure A
  strB : L.MSStructure B
  e : @Embedding S L A B strA strB
  modelsB : @MSTheory.Models S L B strB T
  aeA : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) →
    @MSSentence.Realize S L A strA φ
  reflE : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
    ∀ v : (∀ s, BVar Δ s → A s),
      @MSFormula.Realize S L B strB _ ψ (fun s u ↦ e s (v s u)) →
      @MSFormula.Realize S L A strA _ ψ v

private lemma clsChainState_next {T : L.MSTheory} (P : CLSChainState T) :
    ∃ (P' : CLSChainState T)
      (j : @ElementaryEmbedding S L P.A P'.A P.strA P'.strA)
      (g : @Embedding S L P.B P'.A P.strB P'.strA),
      @Embedding.comp S L P.A P.B P'.A P.strA P.strB P'.strA g P.e =
        @ElementaryEmbedding.toEmbedding S L P.A P'.A P.strA P'.strA j := by
  obtain ⟨A₁, strA₁, j, g, hcomm⟩ :=
    @exists_elementary_sandwich_step S L P.A P.B P.strA P.strB P.e P.reflE
  have hae₁ : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) →
      @MSSentence.Realize S L A₁ strA₁ φ :=
    fun φ hφ hmod ↦
      (@ElementaryEmbedding.map_sentence S L P.A A₁ P.strA strA₁ j φ).mp (P.aeA φ hφ hmod)
  obtain ⟨B₁, strB₁, e₁, hTB₁, hrefl₁⟩ :=
    @exists_model_reflecting_existential S L T A₁ strA₁ hae₁
  exact ⟨⟨A₁, B₁, strA₁, strB₁, e₁, hTB₁, hae₁, hrefl₁⟩, j, g, hcomm⟩

/-- If `T : L.MSTheory` is closed under colimits of chains (`T.IsChainClosed`), then `T` is
inductive (`T.IsInductive`). -/
public theorem MSTheory.IsChainClosed.isInductive {T : L.MSTheory} (hchain : T.IsChainClosed) :
    T.IsInductive := by
  classical
  let T_ae : L.MSTheory := { φ : L.MSSentence | φ.IsUniversalExistential ∧ (T ⊨ᵇ φ) }
  refine ⟨T_ae, fun _ h ↦ h.1, fun M₀ instM₀ ↦ ⟨fun hM₀ φ ⟨_, hmod⟩ ↦
      hmod M₀ hM₀ (fun _ ↦ Empty.elim) BVar.elimNil, fun hM₀_ae ↦ ?_⟩⟩
  have hae₀ : ∀ φ : L.MSSentence, φ.IsUniversalExistential → (T ⊨ᵇ φ) → M₀ ⊨ φ :=
    fun φ hφ hmod ↦ hM₀_ae φ ⟨hφ, hmod⟩
  obtain ⟨B₀, strB₀, e₀, hTB₀, hrefl₀⟩ := exists_model_reflecting_existential M₀ hae₀
  let P₀ : CLSChainState T := ⟨M₀, B₀, instM₀, strB₀, e₀, hTB₀, hae₀, hrefl₀⟩
  choose nextState nextJ nextG hnextComm using fun P : CLSChainState T ↦ clsChainState_next P
  let st : ℕ → CLSChainState T := fun n ↦ Nat.rec P₀ (fun _ Q ↦ nextState Q) n
  let carA : ℕ → S → Type (max u v w) := fun n ↦ (st n).A
  let carB : ℕ → S → Type (max u v w) := fun n ↦ (st n).B
  let strA_n : ∀ n, L.MSStructure (carA n) := fun n ↦ (st n).strA
  let strB_n : ∀ n, L.MSStructure (carB n) := fun n ↦ (st n).strB
  let _ := strA_n; let _ := strB_n
  let e_n : ∀ n, @Embedding S L (carA n) (carB n) (strA_n n) (strB_n n) := fun n ↦ (st n).e
  let g_n : ∀ n, @Embedding S L (carB n) (carA (n + 1)) (strB_n n) (strA_n (n + 1)) :=
    fun n ↦ nextG (st n)
  let j_n : ∀ n, @ElementaryEmbedding S L (carA n) (carA (n + 1)) (strA_n n) (strA_n (n + 1)) :=
    fun n ↦ nextJ (st n)
  let fA : ∀ n, @Embedding S L (carA n) (carA (n + 1)) (strA_n n) (strA_n (n + 1)) :=
    fun n ↦ @ElementaryEmbedding.toEmbedding S L _ _ (strA_n n) (strA_n (n + 1)) (j_n n)
  let fB : ∀ n, @Embedding S L (carB n) (carB (n + 1)) (strB_n n) (strB_n (n + 1)) :=
    fun n ↦ @Embedding.comp S L _ _ _ (strB_n n) (strA_n (n + 1)) (strB_n (n + 1))
      (e_n (n + 1)) (g_n n)
  have hA_comm : ∀ n,
      @Embedding.comp S L _ _ _ (strA_n n) (strB_n n) (strA_n (n + 1)) (g_n n) (e_n n) = fA n :=
    fun n ↦ hnextComm (st n)
  have hB_comm : ∀ n,
      @Embedding.comp S L _ _ _ (strB_n n) (strA_n (n + 1)) (strB_n (n + 1))
        (e_n (n + 1)) (g_n n) = fB n := fun _ ↦ rfl
  let hfA := isMSDirectedSystem_natChainEmbedding fA
  let hfB := isMSDirectedSystem_natChainEmbedding fB
  let isoLim : MSDirectLimit carA (natChainEmbedding fA) hfA ≃[L]
      MSDirectLimit carB (natChainEmbedding fB) hfB :=
    MSDirectLimit.intertwinedNatChainEquiv e_n g_n hA_comm hB_comm
  let ιU := ULift.{max u v w} ℕ
  let _ : LinearOrder ιU := LinearOrder.lift' ULift.down ULift.down_injective
  let GU : ιU → S → Type (max u v w) := fun i ↦ (st i.down).B
  let _ : ∀ i, L.MSStructure (GU i) := fun i ↦ (st i.down).strB
  let fU : ∀ i j : ιU, i ≤ j → GU i ↪[L] GU j :=
    fun i j hij ↦ natChainEmbedding fB i.down j.down hij
  have hfU : IsMSDirectedSystem L GU fU :=
    ⟨fun i hii s x ↦ hfB.1 i.down hii s x,
      fun i j k hij hjk s x ↦ hfB.2 i.down j.down k.down hij hjk s x⟩
  have hmod_limU : MSDirectLimit GU fU hfU ⊨ T :=
    hchain ιU GU fU hfU (fun i ↦ (st i.down).modelsB)
  let liftToU : MSDirectLimit carB (natChainEmbedding fB) hfB ↪[L]
      MSDirectLimit GU fU hfU :=
    MSDirectLimit.lift hfB (fun n ↦ MSDirectLimit.of hfU (ULift.up n))
      fun _ _ hmn s y ↦ MSDirectLimit.ofStage_map hfU hmn s y
  let liftFromU : MSDirectLimit GU fU hfU ↪[L]
      MSDirectLimit carB (natChainEmbedding fB) hfB :=
    MSDirectLimit.lift hfU (fun i ↦ MSDirectLimit.of hfB i.down)
      fun _ _ hij s y ↦ MSDirectLimit.ofStage_map hfB hij s y
  let isoBU : MSDirectLimit carB (natChainEmbedding fB) hfB ≃[L]
      MSDirectLimit GU fU hfU :=
    { toEquiv := fun s ↦
        { toFun := liftToU s
          invFun := liftFromU s
          left_inv := fun z ↦ by
            obtain ⟨n, y, rfl⟩ := MSDirectLimit.exists_ofStage hfB s z; rfl
          right_inv := fun z ↦ by
            obtain ⟨i, y, rfl⟩ := MSDirectLimit.exists_ofStage hfU s z; rfl }
      map_fun' := liftToU.map_fun'
      map_rel' := liftToU.map_rel' }
  have hmod_limB : MSDirectLimit carB (natChainEmbedding fB) hfB ⊨ T :=
    fun φ hφ ↦ (isoBU.realize_sentence φ).mpr (hmod_limU φ hφ)
  have hmod_limA : MSDirectLimit carA (natChainEmbedding fA) hfA ⊨ T :=
    fun φ hφ ↦ (isoLim.realize_sentence φ).mpr (hmod_limB φ hφ)
  have helem_fA : ∀ m n (hmn : m ≤ n) {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → carA m s),
      φ.Realize (fun s u ↦ natChainEmbedding fA m n hmn s (v s u)) ↔ φ.Realize v := by
    intro m n hmn
    induction hmn with
    | refl => intro Δ φ v; simp
    | @step k hmk ih =>
      have hmk' : m ≤ k := hmk
      intro Δ φ v
      let _ := strA_n (k + 1)
      have hstep_elem := (j_n k).map_formula' φ
        (fun s u ↦ natChainEmbedding fA m k hmk' s (v s u))
      have heq_fn :
          (fun s u ↦ natChainEmbedding fA m (k + 1) (Nat.le_succ_of_le hmk') s (v s u)) =
          fun s u ↦ j_n k s (natChainEmbedding fA m k hmk' s (v s u)) := by
        funext s u
        rw [natChainEmbedding_succ fA hmk']; rfl
      rw [heq_fn]
      exact hstep_elem.trans (ih φ v)
  let elem0 : M₀ ↪ₑ[L] MSDirectLimit carA (natChainEmbedding fA) hfA :=
    MSDirectLimit.ofElementary hfA helem_fA 0
  exact fun φ hφ ↦ (elem0.map_sentence φ).mpr (hmod_limA φ hφ)

/-- Equivalence between `MSTheory.IsInductive` and `MSTheory.IsDirectedColimitClosed`. -/
public theorem MSTheory.isInductive_iff_isDirectedColimitClosed {T : L.MSTheory} :
    T.IsInductive ↔ T.IsDirectedColimitClosed :=
  ⟨MSTheory.IsInductive.isDirectedColimitClosed,
    fun h ↦ h.isChainClosed.isInductive⟩

/-- Equivalence between `MSTheory.IsInductive` and `MSTheory.IsChainClosed`. -/
public theorem MSTheory.isInductive_iff_isChainClosed {T : L.MSTheory} :
    T.IsInductive ↔ T.IsChainClosed :=
  ⟨fun h ↦ h.isDirectedColimitClosed.isChainClosed, MSTheory.IsChainClosed.isInductive⟩

/-- Equivalence between `MSTheory.IsChainClosed` and `MSTheory.IsDirectedColimitClosed`. -/
public theorem MSTheory.isChainClosed_iff_isDirectedColimitClosed {T : L.MSTheory} :
    T.IsChainClosed ↔ T.IsDirectedColimitClosed :=
  ⟨fun h ↦ h.isInductive.isDirectedColimitClosed, MSTheory.IsDirectedColimitClosed.isChainClosed⟩

/-- **Multi-Sorted Chang-Łoś-Suszko Theorem**: for any multi-sorted theory `T : L.MSTheory`
(allowing empty sort carriers unconditionally), the following are equivalent:
1. `T` is $\forall\exists$-axiomatizable (`T.IsInductive`);
2. the class of models of `T` is closed under colimits of chains of embeddings (`T.IsChainClosed`);
3. the class of models of `T` is closed under directed colimits of embeddings
   (`T.IsDirectedColimitClosed`). -/
public theorem MSTheory.isInductive_tfae (T : L.MSTheory) :
    List.TFAE [T.IsInductive, T.IsChainClosed, T.IsDirectedColimitClosed] := by
  tfae_have 1 → 3 := MSTheory.IsInductive.isDirectedColimitClosed
  tfae_have 3 → 2 := MSTheory.IsDirectedColimitClosed.isChainClosed
  tfae_have 2 → 1 := MSTheory.IsChainClosed.isInductive
  tfae_finish

/-- The empty multi-sorted theory is inductive (`IsInductive`). -/
@[simp] public theorem MSTheory.isInductive_empty : (∅ : L.MSTheory).IsInductive :=
  ⟨∅, fun _ h ↦ False.elim h, fun _ _ ↦ Iff.rfl⟩

@[instance_reducible] private def instBinRelStrictNat (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{max u v w} ℕ) where
  funMap f _ := f.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down < (xs (hm ▸ 1)).down else False }

attribute [local instance] instBinRelStrictNat in
/-- Positive witness for `MSTheory.IsInductive`: the non-empty $\forall\exists$ theory asserting
irreflexivity and seriality (`∀ x, ¬ R(x, x)` and `∀ x, ∃ y, R(x, y)`) on sort `0` over
`binaryRelLang (ULift ℕ)` is satisfiable on `(ULift ℕ, <)` and inductive. -/
theorem MSTheory.exists_isInductive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (_ : T.Nonempty)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.IsInductive := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := binaryRelLang.{u, v, w} S₀
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let σ_irrefl : L₀.MSSentence :=
    MSBoundedFormula.all s₀ <|
      ∼(.rel R₀ (Fin.cases (.var (Sum.inr .zero))
        (Fin.cases (.var (Sum.inr .zero)) fun i ↦ i.elim0)))
  let σ_serial : L₀.MSSentence :=
    MSBoundedFormula.all s₀ <| MSBoundedFormula.ex s₀ <|
      .rel R₀ (Fin.cases (.var (Sum.inr (.succ .zero)))
        (Fin.cases (.var (Sum.inr .zero)) fun i ↦ i.elim0))
  let T₀ : L₀.MSTheory := {σ_irrefl, σ_serial}
  have hUE : ∀ φ ∈ T₀, φ.IsUniversalExistential := by
    rintro φ (rfl | rfl)
    · exact .all s₀ (.of_isExistential (.of_isQF (MSBoundedFormula.isAtomic_rel R₀ _).isQF.not))
    · exact .all s₀ (.of_isExistential (.ex s₀
        (.of_isQF (MSBoundedFormula.isAtomic_rel R₀ _).isQF)))
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} ℕ
  have hmod₀ : M₀ ⊨ T₀ := by
    rintro φ (rfl | rfl)
    · intro x
      rw [MSBoundedFormula.realize_not, MSBoundedFormula.realize_rel]
      dsimp only [MSStructure.relMap, instBinRelStrictNat]
      rw [Set.mem_ofPred]
      exact Nat.lt_irrefl x.down
    · intro x
      rw [MSBoundedFormula.realize_ex]
      refine ⟨ULift.up (x.down + 1), ?_⟩
      rw [MSBoundedFormula.realize_rel]
      dsimp only [MSStructure.relMap, instBinRelStrictNat]
      rw [Set.mem_ofPred]
      exact Nat.lt_succ_self x.down
  exact ⟨S₀, nontrivial_ulift_nat, L₀, T₀, ⟨σ_irrefl, Or.inl rfl⟩, M₀,
    fun _ ↦ nontrivial_ulift_nat, instBinRelStrictNat S₀, hmod₀,
    ⟨T₀, hUE, fun _ _ ↦ Iff.rfl⟩⟩

/-- Positive witness for `MSTheory.IsDirectedColimitClosed` on a non-empty satisfiable theory with
nontrivial sort and structure carriers. -/
theorem MSTheory.exists_isDirectedColimitClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (_ : T.Nonempty)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.IsDirectedColimitClosed := by
  obtain ⟨S₀, hS₀, L₀, T₀, hne, M₀, hnt, inst₀, hmod, hInd⟩ :=
    MSTheory.exists_isInductive.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, hne, M₀, hnt, inst₀, hmod, hInd.isDirectedColimitClosed⟩

/-- Positive witness for `MSTheory.IsChainClosed` on a non-empty satisfiable theory with nontrivial
sort and structure carriers. -/
theorem MSTheory.exists_isChainClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (_ : T.Nonempty)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      T.IsChainClosed := by
  obtain ⟨S₀, hS₀, L₀, T₀, hne, M₀, hnt, inst₀, hmod, hDir⟩ :=
    MSTheory.exists_isDirectedColimitClosed.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, hne, M₀, hnt, inst₀, hmod, hDir.isChainClosed⟩

@[instance_reducible] private def instBinRelFinChain (S₀ : Type w) (n : ℕ) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{max u v w} (Fin (n + 1))) where
  funMap f _ := f.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down.val < (xs (hm ▸ 1)).down.val else False }

attribute [local instance] instBinRelFinChain in
/-- Negative witness: the $\exists\forall$ sentence asserting existence of a strictly maximal
element (`∃ x : s₀, ∀ y : s₀, ¬ R(x, y)`) is not inductive. -/
theorem MSTheory.exists_not_isInductive :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.IsInductive := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := binaryRelLang.{u, v, w} S₀
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ULift.up (PLift.up rfl)
  let σ_max : L₀.MSSentence :=
    MSBoundedFormula.ex s₀ <| MSBoundedFormula.all s₀ <|
      ∼(.rel R₀ (Fin.cases (.var (Sum.inr (.succ .zero)))
        (Fin.cases (.var (Sum.inr .zero)) fun i ↦ i.elim0)))
  refine ⟨S₀, nontrivial_ulift_nat, L₀, {σ_max}, fun hind ↦ ?_⟩
  let G : ℕ → S₀ → Type (max u v w) := fun n _ ↦ ULift.{max u v w} (Fin (n + 1))
  let step : ∀ n : ℕ, G n ↪[L₀] G (n + 1) := fun n ↦
    { toEmbedding := fun _ ↦
        ⟨fun x ↦ ULift.up x.down.castSucc, fun x y h ↦
          ULift.ext (Fin.castSucc_injective _ (ULift.up.inj h))⟩
      map_fun' := fun f _ ↦ f.elim
      map_rel' := fun {m _} _ xs ↦ by
        dsimp only [MSStructure.relMap, instBinRelFinChain]
        rw [Set.mem_ofPred, Set.mem_ofPred]
        split_ifs with hm
        · subst hm; rfl
        · rfl }
  have hmodG : ∀ n, G n ⊨ ({σ_max} : L₀.MSTheory) := fun n φ hφ ↦ by
    rcases Set.mem_singleton_iff.mp hφ with rfl
    rw [MSSentence.realize_iff]; dsimp only [σ_max]
    rw [MSBoundedFormula.realize_ex]
    refine ⟨ULift.up (Fin.last n), ?_⟩
    rw [MSBoundedFormula.realize_all]
    intro y
    rw [MSBoundedFormula.realize_not, MSBoundedFormula.realize_rel]
    dsimp only [MSStructure.relMap, instBinRelFinChain]
    rw [Set.mem_ofPred]
    exact Nat.not_lt_of_le (Nat.lt_succ_iff.mp y.down.isLt)
  have hlim_mod := hind.models_msDirectLimit G (natChainEmbedding step)
    (isMSDirectedSystem_natChainEmbedding step) hmodG σ_max (Set.mem_singleton σ_max)
  rw [MSSentence.realize_iff] at hlim_mod; dsimp only [σ_max] at hlim_mod
  rw [MSBoundedFormula.realize_ex] at hlim_mod
  obtain ⟨x_lim, hx_lim⟩ := hlim_mod
  rw [MSBoundedFormula.realize_all] at hx_lim
  obtain ⟨n, x₀, rfl⟩ := MSDirectLimit.exists_ofStage
    (isMSDirectedSystem_natChainEmbedding step) s₀ x_lim
  let y_next : G (n + 1) s₀ := ULift.up (Fin.last (n + 1))
  have hrel_n1 : (Fin.cases (step n s₀ x₀) (Fin.cases y_next fun i ↦ i.elim0)) ∈
      MSStructure.relMap (L := L₀) (M := G (n + 1)) R₀ := by
    dsimp only [MSStructure.relMap, instBinRelFinChain]
    rw [Set.mem_ofPred]
    exact x₀.down.isLt
  have hrel_lim := (MSDirectLimit.relMap_ofStage_iff
    (isMSDirectedSystem_natChainEmbedding step) (n + 1) (R := R₀)
    (Fin.cases (step n s₀ x₀) (Fin.cases y_next fun i ↦ i.elim0))).mpr hrel_n1
  have hy_spec := hx_lim
    (MSDirectLimit.ofStage (isMSDirectedSystem_natChainEmbedding step) (n + 1) s₀ y_next)
  rw [MSBoundedFormula.realize_not, MSBoundedFormula.realize_rel] at hy_spec
  apply hy_spec
  convert hrel_lim using 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ fun j ↦ j.elim0) i
  · exact (MSDirectLimit.ofStage_natChainEmbedding_step step n s₀ x₀).symm
  · rfl

/-- Negative witness for `MSTheory.IsDirectedColimitClosed` on a nontrivial sort type. -/
theorem MSTheory.exists_not_isDirectedColimitClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.IsDirectedColimitClosed := by
  obtain ⟨S₀, hS₀, L₀, T₀, hnInd⟩ := MSTheory.exists_not_isInductive.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, fun h ↦ hnInd (MSTheory.isInductive_iff_isDirectedColimitClosed.mpr h)⟩

/-- Negative witness for `MSTheory.IsChainClosed` on a nontrivial sort type. -/
theorem MSTheory.exists_not_isChainClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory),
      ¬ T.IsChainClosed := by
  obtain ⟨S₀, hS₀, L₀, T₀, hnInd⟩ := MSTheory.exists_not_isInductive.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, fun h ↦ hnInd h.isInductive⟩

end FirstOrder.MSLanguage

end ChangLosSuszko
