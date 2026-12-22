module

public import PaperLib.ModelTheory.Saturation.ElementaryChain

/-!
# $\aleph_0$-Saturated Elementary Extensions and Small-Variable Formula Compactness

This module proves Chang–Keisler's theorem on the unconditional existence of $\aleph_0$-saturated
elementary extensions for arbitrary first-order languages $\mathcal{L}$ without any countability
restriction on $\mathcal{L}.\mathrm{Symbols}$, together with compactness and universe-transfer
theorems for sets of formulas and semantic entailment over `Small` variable types, and omitted-type
witnesses showing properness of $\aleph_0$-saturated extensions over uncountable constant
languages.

## Main declarations

- `FirstOrder.Language.Aleph0SaturatedExtension`,
  `FirstOrder.Language.aleph0SaturatedEmbedding`,
  `FirstOrder.Language.isLambdaSaturated_aleph0SaturatedExtension`,
  `FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_aleph0_sameUniv`: canonical
  same-universe $\aleph_0$-saturated elementary extension in `Type (max u v w)`.
- `FirstOrder.Language.Aleph0SaturatedExtensionOf`,
  `FirstOrder.Language.aleph0SaturatedEmbeddingOf`,
  `FirstOrder.Language.isLambdaSaturated_aleph0SaturatedExtensionOf`,
  `FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_aleph0`: canonical
  $\aleph_0$-saturated elementary extension in `Type (max u v w)` for structures in an arbitrary
  universe `Type w`.
- `FirstOrder.Language.shrinkFormulaTheory`,
  `FirstOrder.Language.isSatisfiable_shrinkFormulaTheory_iff`,
  `FirstOrder.Language.Formula.exists_model_realize_iff_univ`,
  `FirstOrder.Language.Formula.exists_model_realize_iff_forall_finset`,
  `FirstOrder.Language.Formula.forall_model_realize_imp_iff_univ`,
  `FirstOrder.Language.Formula.forall_model_realize_imp_iff_exists_finset`: universe-transfer and
  compactness bridges for formula satisfiability and semantic entailment over `Small` variable
  types.
- `FirstOrder.Language.cofiniteOneType`,
  `FirstOrder.Language.isDirectedOneType_cofiniteOneType`,
  `FirstOrder.Language.exists_nontrivial_isDirectedOneType`,
  `FirstOrder.Language.exists_nontrivial_not_isDirectedOneType`,
  `FirstOrder.Language.not_isLambdaSaturated_constantsOn_self_aleph0`,
  `FirstOrder.Language.exists_notMem_range_aleph0SaturatedEmbedding_constantsOn`: cofinite-locus
  directed $1$-types, non-vacuity witnesses, and properness of canonical $\aleph_0$-saturated
  extensions over arbitrary infinite constant languages.

## References

* Ivo Düntsch, Rafał Gruszczyński, Paula Menchón, *Betweenness algebras*, arXiv:2309.00159
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section AlephZeroSaturatedExtensions

/- Explicit universes `u`, `v`, and `w` keep countable direct limits over `ℕ` inside
`Type (max u v w)` while allowing general `M : Type w` to lift via `ULift.{max u v} M`. -/
universe u v w

open Cardinal

namespace FirstOrder.Language

/-- Iterated countable chain of same-universe one-step elementary extensions starting at $M_0 = M$
and setting $M_{k+1} = L.\mathrm{OneStepExtension}\,M_k$, paired with its stage $L$-structure. -/
noncomputable def saturationChainAux (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] : ℕ → Σ N : Type (max u v w), L.Structure N
  | 0 => ⟨M, inferInstance⟩
  | k + 1 =>
    let prev := L.saturationChainAux M k
    let _ : L.Structure prev.1 := prev.2
    ⟨L.OneStepExtension prev.1, inferInstance⟩

/-- Stage $k$ carrier $M_k$ of the countable saturation elementary chain over $M$. -/
def SaturationChainStage (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M] (k : ℕ) :
    Type (max u v w) :=
  (L.saturationChainAux M k).1

/- Global `L.Structure` instance on `SaturationChainStage`, a fresh `def` carrier. -/
/-- Canonical $L$-structure on `FirstOrder.Language.SaturationChainStage`. -/
noncomputable instance instStructureSaturationChainStage (L : Language.{u, v})
    (M : Type (max u v w)) [L.Structure M] (k : ℕ) :
    L.Structure (L.SaturationChainStage M k) :=
  (L.saturationChainAux M k).2

/-- Step elementary embedding $M_k \hookrightarrow_e M_{k+1}$ of the countable saturation chain. -/
noncomputable def saturationChainStep (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M]
    (k : ℕ) :
    L.SaturationChainStage M k ↪ₑ[L] L.SaturationChainStage M (k + 1) :=
  L.oneStepEmbedding (L.SaturationChainStage M k)

/-- Definitional equality for `FirstOrder.Language.saturationChainStep`. -/
lemma saturationChainStep_def (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M]
    (k : ℕ) :
    L.saturationChainStep M k = L.oneStepEmbedding (L.SaturationChainStage M k) :=
  rfl

/-- Canonical same-universe $\aleph_0$-saturated elementary extension carrier $M^*$ of an
$L$-structure $M$, constructed as the direct limit of `FirstOrder.Language.SaturationChainStage`.
-/
def Aleph0SaturatedExtension (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  Language.DirectLimit (L.SaturationChainStage M)
    (fun i j h ↦ (natElementaryChain (L.saturationChainStep M) i j h).toEmbedding)

/- Global `L.Structure` instance on `Aleph0SaturatedExtension`, a fresh `def` carrier. -/
/-- Canonical $L$-structure on `FirstOrder.Language.Aleph0SaturatedExtension`. -/
noncomputable instance instStructureAleph0SaturatedExtension (L : Language.{u, v})
    (M : Type (max u v w)) [L.Structure M] :
    L.Structure (L.Aleph0SaturatedExtension M) :=
  DirectLimit.instStructureDirectLimit (L.SaturationChainStage M)
    (fun i j h ↦ (natElementaryChain (L.saturationChainStep M) i j h).toEmbedding)

/-- Canonical elementary embedding from stage $k$ into
`FirstOrder.Language.Aleph0SaturatedExtension`. -/
noncomputable def aleph0SaturatedStageEmbedding (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] (k : ℕ) :
    L.SaturationChainStage M k ↪ₑ[L] L.Aleph0SaturatedExtension M :=
  DirectLimit.ofElementary L ℕ (L.SaturationChainStage M)
    (natElementaryChain (L.saturationChainStep M)) k

/-- Definitional equality for `FirstOrder.Language.aleph0SaturatedStageEmbedding`. -/
lemma aleph0SaturatedStageEmbedding_def (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] (k : ℕ) :
    L.aleph0SaturatedStageEmbedding M k =
      DirectLimit.ofElementary L ℕ (L.SaturationChainStage M)
        (natElementaryChain (L.saturationChainStep M)) k :=
  rfl

/-- Compatibility of `FirstOrder.Language.aleph0SaturatedStageEmbedding` with
`FirstOrder.Language.saturationChainStep`. -/
@[simp, grind =]
theorem aleph0SaturatedStageEmbedding_step (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] (k : ℕ) (x : L.SaturationChainStage M k) :
    L.aleph0SaturatedStageEmbedding M (k + 1) (L.saturationChainStep M k x) =
      L.aleph0SaturatedStageEmbedding M k x := by
  change DirectLimit.ofElementary L ℕ (L.SaturationChainStage M)
      (natElementaryChain (L.saturationChainStep M)) (k + 1) (L.saturationChainStep M k x) =
    DirectLimit.ofElementary L ℕ (L.SaturationChainStage M)
      (natElementaryChain (L.saturationChainStep M)) k x
  have hstep :
      L.saturationChainStep M k x =
        natElementaryChain (L.saturationChainStep M) k (k + 1) (Nat.le_succ k) x := by
    rw [natElementaryChain_succ (L.saturationChainStep M) le_rfl, natElementaryChain_self]
    rfl
  rw [hstep]
  exact DirectLimit.ofElementary_f (L.SaturationChainStage M)
    (natElementaryChain (L.saturationChainStep M)) (Nat.le_succ k) x

/-- Canonical elementary embedding of $M$ into `FirstOrder.Language.Aleph0SaturatedExtension`. -/
noncomputable def aleph0SaturatedEmbedding (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] :
    M ↪ₑ[L] L.Aleph0SaturatedExtension M :=
  L.aleph0SaturatedStageEmbedding M 0

/-- Definitional equality for `FirstOrder.Language.aleph0SaturatedEmbedding`. -/
lemma aleph0SaturatedEmbedding_def (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] :
    L.aleph0SaturatedEmbedding M = L.aleph0SaturatedStageEmbedding M 0 :=
  rfl

/-- `FirstOrder.Language.Aleph0SaturatedExtension` is nonempty if and only if $M$ is nonempty. -/
@[simp]
theorem nonempty_aleph0SaturatedExtension_iff (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] :
    Nonempty (L.Aleph0SaturatedExtension M) ↔ Nonempty M :=
  (L.aleph0SaturatedEmbedding M).nonempty_iff

/- Global `Nonempty` instance on `Aleph0SaturatedExtension` when $M$ is nonempty. -/
/-- `FirstOrder.Language.Aleph0SaturatedExtension` inherits `Nonempty` from $M$. -/
instance instNonemptyAleph0SaturatedExtension (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] [Nonempty M] :
    Nonempty (L.Aleph0SaturatedExtension M) :=
  (L.nonempty_aleph0SaturatedExtension_iff M).mpr ‹Nonempty M›

/- Global `Nontrivial` instance on `Aleph0SaturatedExtension` when $M$ is nontrivial. -/
/-- `FirstOrder.Language.Aleph0SaturatedExtension` inherits `Nontrivial` from $M$ via injectivity
of `FirstOrder.Language.aleph0SaturatedEmbedding`. -/
instance instNontrivialAleph0SaturatedExtension (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] [Nontrivial M] :
    Nontrivial (L.Aleph0SaturatedExtension M) :=
  (L.aleph0SaturatedEmbedding M).injective.nontrivial

/-- **Chang–Keisler $\aleph_0$-Saturated Elementary Extension Theorem (Concrete Form)**: For any
first-order language $L$ and any $L$-structure $M$ in universe $\max(u, v, w)$ (with no
countability assumption on $L.\mathrm{Symbols}$), `FirstOrder.Language.Aleph0SaturatedExtension` is
$\aleph_0$-saturated. -/
theorem isLambdaSaturated_aleph0SaturatedExtension (L : Language.{u, v}) (M : Type (max u v w))
    [L.Structure M] :
    L.IsLambdaSaturated (L.Aleph0SaturatedExtension M) ℵ₀ := by
  rw [isLambdaSaturated_iff_forall_isDirectedOneType]
  intro I hI a p hp
  have : Finite I := mk_lt_aleph0_iff.mp hI
  obtain ⟨k, ak, rfl⟩ :=
    DirectLimit.exists_tuple_ofElementary (L.SaturationChainStage M)
      (natElementaryChain (L.saturationChainStep M)) a
  have hpk : L.IsDirectedOneType ak p :=
    ((L.aleph0SaturatedStageEmbedding M k).isDirectedOneType_comp_iff ak p).mp hp
  obtain ⟨c, hc⟩ := L.exists_realize_oneStepExtension (L.SaturationChainStage M k) ak p hpk
  refine ⟨L.aleph0SaturatedStageEmbedding M (k + 1) c, fun φ hφ ↦ ?_⟩
  have hmap := (L.aleph0SaturatedStageEmbedding M (k + 1)).map_formula φ
    (Sum.elim (L.saturationChainStep M k ∘ ak) (fun _ : Unit ↦ c))
  have hreal := hmap.mpr (hc φ hφ)
  have hcomp :
      ⇑(L.aleph0SaturatedStageEmbedding M (k + 1)) ∘
          Sum.elim (L.saturationChainStep M k ∘ ak) (fun _ : Unit ↦ c) =
        Sum.elim (⇑(L.aleph0SaturatedStageEmbedding M k) ∘ ak)
          (fun _ : Unit ↦ L.aleph0SaturatedStageEmbedding M (k + 1) c) := by
    ext (i | _)
    · exact L.aleph0SaturatedStageEmbedding_step M k (ak i)
    · rfl
  rwa [hcomp] at hreal

/-- **Chang–Keisler $\aleph_0$-Saturated Elementary Extension Theorem (Same-Universe Form)**:
Every $L$-structure $M$ in universe $\max(u, v, w)$ admits an $\aleph_0$-saturated elementary
extension $M^*$ in the same universe without any countability hypothesis on $L$. -/
theorem exists_elementaryEmbedding_isLambdaSaturated_aleph0_sameUniv
    (L : Language.{u, v}) (M : Type (max u v w)) [L.Structure M] :
    ∃ (MStar : Type (max u v w)) (_ : L.Structure MStar) (_ : M ↪ₑ[L] MStar),
      L.IsLambdaSaturated MStar ℵ₀ :=
  ⟨L.Aleph0SaturatedExtension M, inferInstance, L.aleph0SaturatedEmbedding M,
    L.isLambdaSaturated_aleph0SaturatedExtension M⟩

/-- Canonical $\aleph_0$-saturated elementary extension carrier in universe $\max(u, v, w)$ for an
$L$-structure $M$ in an arbitrary universe $w$. -/
def Aleph0SaturatedExtensionOf (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Type (max u v w) :=
  @Aleph0SaturatedExtension L (ULift.{max u v} M) (L.uliftStructure M)

/- Global `L.Structure` instance on `Aleph0SaturatedExtensionOf`, a fresh `def` carrier. -/
/-- Canonical $L$-structure on `FirstOrder.Language.Aleph0SaturatedExtensionOf`. -/
noncomputable instance instStructureAleph0SaturatedExtensionOf (L : Language.{u, v})
    (M : Type w) [L.Structure M] :
    L.Structure (L.Aleph0SaturatedExtensionOf M) :=
  @instStructureAleph0SaturatedExtension L (ULift.{max u v} M) (L.uliftStructure M)

/-- Canonical elementary embedding of $M$ into `FirstOrder.Language.Aleph0SaturatedExtensionOf`
for an $L$-structure $M$ in an arbitrary universe $w$. -/
noncomputable def aleph0SaturatedEmbeddingOf (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    M ↪ₑ[L] L.Aleph0SaturatedExtensionOf M :=
  let _ : L.Structure (ULift.{max u v} M) := L.uliftStructure M
  (L.aleph0SaturatedEmbedding (ULift.{max u v} M)).comp
    (uliftStructureEquiv.{u, v, w, max u v} L M).toElementaryEmbedding

/-- Definitional equality for `FirstOrder.Language.aleph0SaturatedEmbeddingOf`. -/
lemma aleph0SaturatedEmbeddingOf_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.aleph0SaturatedEmbeddingOf M =
      @ElementaryEmbedding.comp L M (ULift.{max u v} M) (L.Aleph0SaturatedExtensionOf M) _
        (L.uliftStructure M) _
        (@aleph0SaturatedEmbedding L (ULift.{max u v} M) (L.uliftStructure M))
        (@Language.Equiv.toElementaryEmbedding L M (ULift.{max u v} M) _ (L.uliftStructure M)
          (uliftStructureEquiv.{u, v, w, max u v} L M)) :=
  rfl

/-- `FirstOrder.Language.Aleph0SaturatedExtensionOf` is nonempty if and only if $M$ is nonempty. -/
@[simp]
theorem nonempty_aleph0SaturatedExtensionOf_iff (L : Language.{u, v}) (M : Type w)
    [L.Structure M] :
    Nonempty (L.Aleph0SaturatedExtensionOf M) ↔ Nonempty M :=
  (L.aleph0SaturatedEmbeddingOf M).nonempty_iff

/- Global `Nonempty` instance on `Aleph0SaturatedExtensionOf` when $M$ is nonempty. -/
/-- `FirstOrder.Language.Aleph0SaturatedExtensionOf` inherits `Nonempty` from $M$. -/
instance instNonemptyAleph0SaturatedExtensionOf (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    Nonempty (L.Aleph0SaturatedExtensionOf M) :=
  (L.nonempty_aleph0SaturatedExtensionOf_iff M).mpr ‹Nonempty M›

/- Global `Nontrivial` instance on `Aleph0SaturatedExtensionOf` when $M$ is nontrivial. -/
/-- `FirstOrder.Language.Aleph0SaturatedExtensionOf` inherits `Nontrivial` from $M$. -/
instance instNontrivialAleph0SaturatedExtensionOf (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Nontrivial M] :
    Nontrivial (L.Aleph0SaturatedExtensionOf M) :=
  (L.aleph0SaturatedEmbeddingOf M).injective.nontrivial

/-- `FirstOrder.Language.Aleph0SaturatedExtensionOf` is $\aleph_0$-saturated for every
$L$-structure $M$. -/
theorem isLambdaSaturated_aleph0SaturatedExtensionOf (L : Language.{u, v}) (M : Type w)
    [L.Structure M] :
    L.IsLambdaSaturated (L.Aleph0SaturatedExtensionOf M) ℵ₀ :=
  @isLambdaSaturated_aleph0SaturatedExtension L (ULift.{max u v} M) (L.uliftStructure M)

/-- **Chang–Keisler $\aleph_0$-Saturated Elementary Extension Theorem (General Universe Form)**:
For any first-order language $L$ and any $L$-structure $M$ in universe $w$, there exists an
$\aleph_0$-saturated $L$-structure $M^*$ in universe $\max(u, v, w)$ admitting an elementary
embedding $M \hookrightarrow_e M^*$, without any countability hypothesis on $L$. -/
theorem exists_elementaryEmbedding_isLambdaSaturated_aleph0
    (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    ∃ (MStar : Type (max u v w)) (_ : L.Structure MStar) (_ : M ↪ₑ[L] MStar),
      L.IsLambdaSaturated MStar ℵ₀ :=
  ⟨L.Aleph0SaturatedExtensionOf M, inferInstance, L.aleph0SaturatedEmbeddingOf M,
    L.isLambdaSaturated_aleph0SaturatedExtensionOf M⟩

end FirstOrder.Language

end AlephZeroSaturatedExtensions

section SmallFormulaCompactness

/- Explicit universes `u`, `v`, `w`, `w₁`, and `w₂` allow `L : Language.{u, v}`,
`[Small.{max u v} α]`, and model universes `Type (max u v w)`, `Type (max u v w₁)`, and
`Type (max u v w₂)` to vary independently. -/
universe u v w w₁ w₂

namespace FirstOrder.Language

variable {L : Language.{u, v}}

variable (L) in
/-- Sentence theory in the constant expansion over `Shrink` associated to a formula set
$\Gamma \subseteq L.\mathrm{Formula}\,\alpha$ over a `Small` variable index type $\alpha$. -/
noncomputable def shrinkFormulaTheory {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) : (L[[Shrink.{max u v} α]]).Theory :=
  Formula.equivSentence '' (Formula.relabel (equivShrink.{max u v} α) '' Γ)

variable (L) in
/-- Definitional equality for `FirstOrder.Language.shrinkFormulaTheory`. -/
lemma shrinkFormulaTheory_def {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) :
    L.shrinkFormulaTheory Γ =
      Formula.equivSentence '' (Formula.relabel (equivShrink.{max u v} α) '' Γ) :=
  rfl

/-- Membership characterization for `FirstOrder.Language.shrinkFormulaTheory`. -/
@[grind =]
lemma mem_shrinkFormulaTheory_iff {α : Type*} [Small.{max u v} α]
    {Γ : Set (L.Formula α)} {σ : (L[[Shrink.{max u v} α]]).Sentence} :
    σ ∈ L.shrinkFormulaTheory Γ ↔
      ∃ ψ ∈ Γ, Formula.equivSentence (ψ.relabel (equivShrink.{max u v} α)) = σ := by
  simp only [shrinkFormulaTheory, Set.mem_image, exists_exists_and_eq_and]

/-- Realizing a formula set $\Gamma \subseteq L.\mathrm{Formula}\,\alpha$ over a `Small` variable
type $\alpha$ in any nonempty $L$-structure $M$ yields satisfiability of
`FirstOrder.Language.shrinkFormulaTheory`. -/
theorem isSatisfiable_shrinkFormulaTheory_of_realize {α : Type*} [Small.{max u v} α]
    {Γ : Set (L.Formula α)} {M : Type w₁} [Nonempty M] [L.Structure M] {x : α → M}
    (hx : ∀ ψ ∈ Γ, ψ.Realize x) :
    (L.shrinkFormulaTheory Γ).IsSatisfiable := by
  let _ : (constantsOn (Shrink.{max u v} α)).Structure M :=
    constantsOn.structure (x ∘ (equivShrink.{max u v} α).symm)
  have hmod : M ⊨ L.shrinkFormulaTheory Γ := by
    rw [Theory.model_iff]
    rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    rw [← Formula.realize_equivSentence_symm, _root_.Equiv.symm_apply_apply,
      Formula.realize_relabel]
    have hcomp : (x ∘ (equivShrink.{max u v} α).symm) ∘ equivShrink.{max u v} α = x := by
      ext a
      simp
    rw [hcomp]
    exact hx ψ hψ
  exact Theory.Model.isSatisfiable M

/-- Satisfiability of `FirstOrder.Language.shrinkFormulaTheory` produces a realizing nonempty model
in universe $\max(u, v, w)$ for any target universe $w$ via `ULift`. -/
theorem exists_model_realize_of_isSatisfiable_shrinkFormulaTheory {α : Type*} [Small.{max u v} α]
    {Γ : Set (L.Formula α)} (h : (L.shrinkFormulaTheory Γ).IsSatisfiable) :
    ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
      ∀ ψ ∈ Γ, ψ.Realize x := by
  obtain ⟨N₀⟩ := h
  let N : Type (max u v) := N₀.Carrier
  let _ : L.Structure N := (L.lhomWithConstants (Shrink.{max u v} α)).reduct N
  have _ : (L.lhomWithConstants (Shrink.{max u v} α)).IsExpansionOn N :=
    (L.lhomWithConstants (Shrink.{max u v} α)).isExpansionOn_reduct N
  let x₀ : α → N := fun a ↦ (L.con (equivShrink.{max u v} α a) : N)
  let M : Type (max u v w) := ULift.{w} N
  let sM : L.Structure M := uliftStructure.{u, v, max u v, w} L N
  let e : @Language.Equiv L N M _ sM := uliftStructureEquiv.{u, v, max u v, w} L N
  refine ⟨M, inferInstance, sM, e ∘ x₀, fun ψ hψ ↦ ?_⟩
  let _ : L.Structure M := sM
  have hmem : Formula.equivSentence (ψ.relabel (equivShrink.{max u v} α)) ∈
      L.shrinkFormulaTheory Γ := ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
  have hrealN : N ⊨ Formula.equivSentence (ψ.relabel (equivShrink.{max u v} α)) :=
    N₀.is_model.realize_of_mem _ hmem
  rw [Formula.realize_equivSentence, Formula.realize_relabel] at hrealN
  exact (e.toElementaryEmbedding.map_formula ψ x₀).mpr hrealN

/-- `FirstOrder.Language.shrinkFormulaTheory` is satisfiable if and only if $\Gamma$ is
simultaneously realized in some nonempty $L$-structure in universe $\max(u, v, w)$. -/
theorem isSatisfiable_shrinkFormulaTheory_iff {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) :
    (L.shrinkFormulaTheory Γ).IsSatisfiable ↔
      ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
        ∀ ψ ∈ Γ, ψ.Realize x :=
  ⟨exists_model_realize_of_isSatisfiable_shrinkFormulaTheory,
    fun ⟨_, _, _, _, hx⟩ ↦ isSatisfiable_shrinkFormulaTheory_of_realize hx⟩

/-- **Universe Transfer for Small-Variable Formula Satisfiability**: Over a `Small` variable type
$\alpha$, simultaneous satisfiability of $\Gamma \subseteq L.\mathrm{Formula}\,\alpha$ in universe
$\max(u, v, w_1)$ is equivalent to simultaneous satisfiability in universe $\max(u, v, w_2)$. -/
theorem Formula.exists_model_realize_iff_univ {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) :
    (∃ (M : Type (max u v w₁)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
        ∀ ψ ∈ Γ, ψ.Realize x) ↔
      ∃ (M : Type (max u v w₂)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
        ∀ ψ ∈ Γ, ψ.Realize x :=
  (isSatisfiable_shrinkFormulaTheory_iff.{u, v, w₁, _} Γ).symm.trans
    (isSatisfiable_shrinkFormulaTheory_iff.{u, v, w₂, _} Γ)

/-- Transfer of simultaneous formula realization over a `Small` variable type $\alpha$ from an
arbitrary nonempty $L$-structure $N$ to universe $\max(u, v, w)$. -/
theorem Formula.exists_model_realize_of_realize {α : Type*} [Small.{max u v} α]
    {Γ : Set (L.Formula α)} {N : Type w₁} [Nonempty N] [L.Structure N] {x : α → N}
    (hx : ∀ ψ ∈ Γ, ψ.Realize x) :
    ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (y : α → M),
      ∀ ψ ∈ Γ, ψ.Realize y :=
  exists_model_realize_of_isSatisfiable_shrinkFormulaTheory
    (isSatisfiable_shrinkFormulaTheory_of_realize hx)

/-- **Compactness for Small-Variable Formula Sets**: Over a `Small` variable type $\alpha$, a set
of formulas $\Gamma \subseteq L.\mathrm{Formula}\,\alpha$ is simultaneously satisfiable in some
nonempty $L$-structure in universe $\max(u, v, w)$ if and only if every `Finset` subset
$\Delta \subseteq \Gamma$ is simultaneously satisfiable in some nonempty $L$-structure in universe
$\max(u, v, w)$. -/
theorem Formula.exists_model_realize_iff_forall_finset {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) :
    (∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
        ∀ ψ ∈ Γ, ψ.Realize x) ↔
      ∀ Δ : Finset (L.Formula α), (↑Δ : Set (L.Formula α)) ⊆ Γ →
        ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
          ∀ ψ ∈ Δ, ψ.Realize x := by
  refine ⟨fun ⟨M, hne, hstr, x, hx⟩ Δ hΔ ↦ ⟨M, hne, hstr, x, fun ψ hψ ↦ hx ψ (hΔ hψ)⟩,
    fun hfin ↦ ?_⟩
  rw [← isSatisfiable_shrinkFormulaTheory_iff.{u, v, w, _},
    Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T₀ hT₀
  classical
  have hchoose : ∀ σ : T₀, ∃ ψ ∈ Γ,
      Formula.equivSentence (ψ.relabel (equivShrink.{max u v} α)) = σ.val := by
    intro σ
    rcases hT₀ σ.property with ⟨_, ⟨ψ, hψ, rfl⟩, h_eq⟩
    exact ⟨ψ, hψ, h_eq⟩
  let Δ : Finset (L.Formula α) := T₀.attach.image (fun σ ↦ Classical.choose (hchoose σ))
  have hΔ : (↑Δ : Set (L.Formula α)) ⊆ Γ := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨σ, -, rfl⟩
    exact (Classical.choose_spec (hchoose σ)).1
  have hsatΔ : (L.shrinkFormulaTheory (↑Δ : Set (L.Formula α))).IsSatisfiable :=
    (isSatisfiable_shrinkFormulaTheory_iff.{u, v, w, _} (↑Δ : Set (L.Formula α))).mpr (hfin Δ hΔ)
  refine hsatΔ.mono fun σ hσ ↦ ?_
  let σ' : T₀ := ⟨σ, hσ⟩
  have hmem : Classical.choose (hchoose σ') ∈ (↑Δ : Set (L.Formula α)) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨σ', Finset.mem_attach _ _, rfl⟩)
  exact ⟨_, ⟨Classical.choose (hchoose σ'), hmem, rfl⟩, (Classical.choose_spec (hchoose σ')).2⟩

/-- Refutation characterization of semantic formula entailment $\Gamma \models \varphi$ across
nonempty $L$-structures in universe $\max(u, v, w)$. -/
theorem Formula.forall_model_realize_imp_iff_not_exists {α : Type*}
    (S : Set (L.Formula α)) (φ : L.Formula α) :
    (∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (x : α → M),
        (∀ ψ ∈ S, ψ.Realize x) → φ.Realize x) ↔
      ¬ ∃ (M : Type (max u v w)) (_ : Nonempty M) (_ : L.Structure M) (x : α → M),
        ∀ ψ ∈ insert φ.not S, ψ.Realize x := by
  constructor
  · rintro hall ⟨M, hne, hstr, x, hx⟩
    have hnot : φ.not.Realize x := hx φ.not (Set.mem_insert _ _)
    rw [Formula.realize_not] at hnot
    exact hnot (hall M x fun ψ hψ ↦ hx ψ (Set.mem_insert_of_mem _ hψ))
  · intro hno M hne hstr x hx
    by_contra hnot
    refine hno ⟨M, hne, hstr, x, fun ψ hψ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hψ with rfl | hψS
    · exact Formula.realize_not.mpr hnot
    · exact hx ψ hψS

/-- **Universe Transfer for Small-Variable Formula Entailment**: Over a `Small` variable type
$\alpha$, semantic entailment $\Gamma \models \varphi$ across universe $\max(u, v, w_1)$ is
equivalent to semantic entailment across universe $\max(u, v, w_2)$. -/
theorem Formula.forall_model_realize_imp_iff_univ {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) (φ : L.Formula α) :
    (∀ (M : Type (max u v w₁)) [Nonempty M] [L.Structure M] (x : α → M),
        (∀ ψ ∈ Γ, ψ.Realize x) → φ.Realize x) ↔
      ∀ (M : Type (max u v w₂)) [Nonempty M] [L.Structure M] (x : α → M),
        (∀ ψ ∈ Γ, ψ.Realize x) → φ.Realize x := by
  rw [Formula.forall_model_realize_imp_iff_not_exists.{u, v, w₁, _},
    Formula.forall_model_realize_imp_iff_not_exists.{u, v, w₂, _},
    Formula.exists_model_realize_iff_univ.{u, v, w₁, w₂, _} (insert φ.not Γ)]

/-- Semantic entailment $\Gamma \models \varphi$ across universe $\max(u, v, w)$ over a `Small`
variable type $\alpha$ transfers to every nonempty $L$-structure $N$ in an arbitrary universe. -/
theorem Formula.realize_of_forall_model_realize_imp {α : Type*} [Small.{max u v} α]
    {Γ : Set (L.Formula α)} {φ : L.Formula α}
    (hent : ∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (x : α → M),
      (∀ ψ ∈ Γ, ψ.Realize x) → φ.Realize x)
    {N : Type w₁} [Nonempty N] [L.Structure N] {x : α → N} (hx : ∀ ψ ∈ Γ, ψ.Realize x) :
    φ.Realize x := by
  by_contra hnot
  have hcons : ∀ ψ ∈ insert φ.not Γ, ψ.Realize x := by
    intro ψ hψ
    rcases Set.mem_insert_iff.mp hψ with rfl | hψΓ
    · exact Formula.realize_not.mpr hnot
    · exact hx ψ hψΓ
  exact (Formula.forall_model_realize_imp_iff_not_exists Γ φ).mp hent
    (Formula.exists_model_realize_of_realize.{u, v, w, w₁, _} hcons)

/-- **Entailment Compactness for Small-Variable Formulas**: Over a `Small` variable type $\alpha$,
$\Gamma$ semantically entails $\varphi$ across all nonempty $L$-structures in universe
$\max(u, v, w)$ if and only if some `Finset` subset $\Delta \subseteq \Gamma$ semantically entails
$\varphi$ across all nonempty $L$-structures in universe $\max(u, v, w)$. -/
theorem Formula.forall_model_realize_imp_iff_exists_finset {α : Type*} [Small.{max u v} α]
    (Γ : Set (L.Formula α)) (φ : L.Formula α) :
    (∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (x : α → M),
        (∀ ψ ∈ Γ, ψ.Realize x) → φ.Realize x) ↔
      ∃ Δ : Finset (L.Formula α), (↑Δ : Set (L.Formula α)) ⊆ Γ ∧
        ∀ (M : Type (max u v w)) [Nonempty M] [L.Structure M] (x : α → M),
          (∀ ψ ∈ Δ, ψ.Realize x) → φ.Realize x := by
  rw [Formula.forall_model_realize_imp_iff_not_exists Γ φ,
    Formula.exists_model_realize_iff_forall_finset.{u, v, w, _} (insert φ.not Γ), not_forall]
  classical
  constructor
  · rintro ⟨Δ₀, hΔ₀⟩
    rw [not_imp] at hΔ₀
    rcases hΔ₀ with ⟨hΔ₀_sub, hno₀⟩
    let Δ : Finset (L.Formula α) := Δ₀.erase φ.not
    have hΔ_sub : (↑Δ : Set (L.Formula α)) ⊆ Γ := by
      intro ψ hψ
      have hmem : ψ ∈ (↑Δ₀ : Set (L.Formula α)) := Finset.mem_of_mem_erase hψ
      rcases Set.mem_insert_iff.mp (hΔ₀_sub hmem) with rfl | hψΓ
      · exact False.elim ((Finset.mem_erase.mp hψ).1 rfl)
      · exact hψΓ
    refine ⟨Δ, hΔ_sub, fun M hne hstr x hx ↦ ?_⟩
    by_contra hnot
    refine hno₀ ⟨M, hne, hstr, x, fun ψ hψ ↦ ?_⟩
    by_cases h_eq : ψ = φ.not
    · subst h_eq
      exact Formula.realize_not.mpr hnot
    · exact hx ψ (Finset.mem_erase.mpr ⟨h_eq, hψ⟩)
  · rintro ⟨Δ, hΔ_sub, hentΔ⟩
    refine ⟨insert φ.not Δ, not_imp.mpr ⟨?_, fun ⟨M, hne, hstr, x, hx⟩ ↦ ?_⟩⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset_insert hΔ_sub
    · have hnot : φ.not.Realize x := hx φ.not (Finset.mem_insert_self _ _)
      rw [Formula.realize_not] at hnot
      exact hnot (hentΔ M x fun ψ hψ ↦ hx ψ (Finset.mem_insert_of_mem hψ))

end FirstOrder.Language

end SmallFormulaCompactness

section OmittedTypesAndWitnesses

/- Explicit universes `u`, `v`, and `w` support general non-vacuity and uncountable-language
omitted-type witnesses. -/
universe u v w

open Cardinal

namespace FirstOrder.Language

variable {L : Language.{u, v}}

variable (L) in
/-- Set of formulas in $L.\mathrm{Formula}\,(I \oplus \mathrm{Unit})$ whose failure locus over
$a : I \to M$ is finite (`FirstOrder.Language.cofiniteOneType`). -/
def cofiniteOneType {M : Type w} [L.Structure M] {I : Type*}
    (a : I → M) : Set (L.Formula (I ⊕ Unit)) :=
  { φ | { m : M | ¬ φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) }.Finite }

variable (L) in
/-- Definitional equality for `FirstOrder.Language.cofiniteOneType`. -/
lemma cofiniteOneType_def {M : Type w} [L.Structure M] {I : Type*} (a : I → M) :
    L.cofiniteOneType a =
      { φ | { m : M | ¬ φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) }.Finite } :=
  rfl

/-- Membership characterization for `FirstOrder.Language.cofiniteOneType`. -/
@[simp, grind =]
theorem mem_cofiniteOneType_iff {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {φ : L.Formula (I ⊕ Unit)} :
    φ ∈ L.cofiniteOneType a ↔
      { m : M | ¬ φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) }.Finite :=
  Iff.rfl

/-- Over any infinite $L$-structure $M$, `FirstOrder.Language.cofiniteOneType` is a directed
finitely satisfiable $1$-type over every parameter tuple $a : I \to M$. -/
theorem isDirectedOneType_cofiniteOneType {M : Type w} [L.Structure M] [Infinite M]
    {I : Type*} (a : I → M) :
    L.IsDirectedOneType a (L.cofiniteOneType a) := by
  rw [isDirectedOneType_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [cofiniteOneType]
  · intro φ hφ ψ hψ
    refine (hφ.union hψ).subset fun m hm ↦ ?_
    simp only [Set.mem_ofPred_eq, Formula.realize_inf, not_and_or] at hm
    exact hm
  · intro φ hφ
    have hinf : (Set.univ \ { m : M | ¬ φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) }).Infinite :=
      Set.infinite_univ.sdiff hφ
    obtain ⟨m, -, hm⟩ := hinf.nonempty
    exact ⟨m, not_not.mp hm⟩

/-- For any $L$-structure $M$ and parameter tuple $a : I \to M$, the singleton $\{\bot\}$ is not a
directed finitely satisfiable $1$-type. -/
theorem not_isDirectedOneType_singleton_bot {M : Type w} [L.Structure M] {I : Type*}
    (a : I → M) :
    ¬ L.IsDirectedOneType a ({⊥} : Set (L.Formula (I ⊕ Unit))) := by
  intro hp
  obtain ⟨m, hm⟩ := hp.exists_realize (Set.mem_singleton ⊥)
  exact hm

/-- Positive `Nontrivial` non-vacuity witness for `FirstOrder.Language.IsDirectedOneType`. -/
theorem exists_nontrivial_isDirectedOneType :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M)
      (p : Set (Language.empty.Formula (Fin 0 ⊕ Unit))),
      Language.empty.IsDirectedOneType (Fin.elim0 : Fin 0 → M) p := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact ⟨ℤ, inferInstance, inferInstance, Language.empty.cofiniteOneType Fin.elim0,
    isDirectedOneType_cofiniteOneType Fin.elim0⟩

/-- Negative `Nontrivial` non-tautology witness for `FirstOrder.Language.IsDirectedOneType`. -/
theorem exists_nontrivial_not_isDirectedOneType :
    ∃ (M : Type) (_ : Nontrivial M) (_ : Language.empty.Structure M)
      (p : Set (Language.empty.Formula (Fin 0 ⊕ Unit))),
      ¬ Language.empty.IsDirectedOneType (Fin.elim0 : Fin 0 → M) p := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  exact ⟨ℤ, inferInstance, inferInstance, {⊥}, not_isDirectedOneType_singleton_bot Fin.elim0⟩

private def neqConstFormula {α : Type u} (d : (Language.constantsOn α).Constants) :
    (Language.constantsOn α).Formula (PEmpty.{u + 1} ⊕ Unit) :=
  ∼((Term.var (Sum.inl (Sum.inr ()))).bdEqual (Constants.term d))

private lemma realize_neqConstFormula {α : Type u}
    (a : PEmpty.{u + 1} → α) (d : α) (x : α) :
    (neqConstFormula (α := α) d).Realize (Sum.elim a (fun _ : Unit ↦ x)) ↔ x ≠ d := by
  let d' : (Language.constantsOn α).Constants := d
  change (neqConstFormula d').Realize (Sum.elim a (fun _ : Unit ↦ x)) ↔ x ≠ d
  simp only [neqConstFormula, Formula.Realize, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Term.realize_constants]
  exact Iff.rfl

private lemma neqConstFormula_mem_cofiniteOneType {α : Type u} (d : α) :
    neqConstFormula d ∈
      (Language.constantsOn α).cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α) := by
  rw [mem_cofiniteOneType_iff]
  refine (Set.finite_singleton d).subset fun m hm ↦ ?_
  simp only [Set.mem_ofPred_eq, realize_neqConstFormula, not_not, Set.mem_singleton_iff] at hm ⊢
  exact hm

/-- Any infinite type $\alpha$ equipped with its canonical `FirstOrder.Language.constantsOn`
structure omits `FirstOrder.Language.cofiniteOneType` over the empty tuple and is therefore not
$\aleph_0$-saturated. -/
theorem not_isLambdaSaturated_constantsOn_self_aleph0 (α : Type u) [Infinite α] :
    ¬ (Language.constantsOn α).IsLambdaSaturated α ℵ₀ := by
  intro hsat
  rw [isLambdaSaturated_iff_forall_isDirectedOneType] at hsat
  have hI : #(PEmpty : Type u) < ℵ₀ := by simpa using Cardinal.aleph0_pos
  obtain ⟨c, hc⟩ := hsat hI (PEmpty.elim : PEmpty.{u + 1} → α)
    ((Language.constantsOn α).cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α))
    (isDirectedOneType_cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α))
  exact ((realize_neqConstFormula _ c c).mp (hc (neqConstFormula c)
    (neqConstFormula_mem_cofiniteOneType c))) rfl

/-- For any infinite type $\alpha$, `FirstOrder.Language.Aleph0SaturatedExtension` over
`FirstOrder.Language.constantsOn` contains a nonstandard element outside the range of
`FirstOrder.Language.aleph0SaturatedEmbedding`, witnessing proper elementary extension even over
uncountable symbol sets such as $\alpha = \mathcal{P}(\mathbb{N})$. -/
theorem exists_notMem_range_aleph0SaturatedEmbedding_constantsOn (α : Type u) [Infinite α] :
    ∃ z : (Language.constantsOn α).Aleph0SaturatedExtension α,
      z ∉ Set.range ((Language.constantsOn α).aleph0SaturatedEmbedding α) := by
  let Lc := Language.constantsOn α
  let e := Lc.aleph0SaturatedEmbedding α
  have hsat := Lc.isLambdaSaturated_aleph0SaturatedExtension α
  rw [isLambdaSaturated_iff_forall_isDirectedOneType] at hsat
  have hp : Lc.IsDirectedOneType (e ∘ (PEmpty.elim : PEmpty.{u + 1} → α))
      (Lc.cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α)) :=
    (e.isDirectedOneType_comp_iff (PEmpty.elim : PEmpty.{u + 1} → α) _).mpr
      (isDirectedOneType_cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α))
  have hI : #(PEmpty : Type u) < ℵ₀ := by simpa using Cardinal.aleph0_pos
  obtain ⟨z, hz⟩ := hsat hI (e ∘ (PEmpty.elim : PEmpty.{u + 1} → α))
    (Lc.cofiniteOneType (PEmpty.elim : PEmpty.{u + 1} → α)) hp
  refine ⟨z, ?_⟩
  rintro ⟨d, rfl⟩
  have hreal := hz (neqConstFormula d) (neqConstFormula_mem_cofiniteOneType d)
  have hcomp :
      ⇑e ∘ Sum.elim (PEmpty.elim : PEmpty.{u + 1} → α) (fun _ : Unit ↦ d) =
        Sum.elim (⇑e ∘ (PEmpty.elim : PEmpty.{u + 1} → α)) (fun _ : Unit ↦ e d) := by
    ext (i | _)
    · exact PEmpty.elim i
    · rfl
  rw [← hcomp, e.map_formula (neqConstFormula d)] at hreal
  exact ((realize_neqConstFormula _ d d).mp hreal) rfl

/-- The symbol type of `FirstOrder.Language.constantsOn` over $\mathcal{P}(\mathbb{N})$ is
uncountable, demonstrating that `FirstOrder.Language.isLambdaSaturated_aleph0SaturatedExtension`
applies beyond countable languages. -/
theorem not_countable_constantsOn_set_nat_symbols :
    ¬ Countable (Language.constantsOn (Set ℕ)).Symbols := by
  intro hcount
  have hinj : Function.Injective
      (fun s : Set ℕ ↦ (Sum.inl ⟨0, s⟩ : (Language.constantsOn (Set ℕ)).Symbols)) := by
    intro s₁ s₂ h
    injection h with h'
    exact eq_of_heq (Sigma.mk.inj h').2
  have : Countable (Set ℕ) := Function.Injective.countable hinj
  have hle : #(Set ℕ) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hlt : ℵ₀ < #(Set ℕ) := by
    rw [Cardinal.mk_set, Cardinal.mk_nat]
    exact Cardinal.cantor ℵ₀
  exact not_lt_of_ge hle hlt

end FirstOrder.Language

end OmittedTypesAndWitnesses
