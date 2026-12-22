module

public import PaperLib.SetTheory.AntiFoundation.Ordinals.WellOrdering

/-!
# Cumulative Hierarchy, Well-Founded Kernel $\mathbf{WF}(\emptyset)$, and Scott's Trick

This module develops the internal cumulative hierarchy $(V_\alpha)_{\alpha \in \mathrm{Ord}^V}$,
the well-founded kernel $\mathbf{WF}(\emptyset)$, minimal ordinal rank, Scott's trick, the inner
model $(\mathbf{WF}(\emptyset), \in_V) \models \mathrm{ZFC}$ (including Foundation), and
concrete `ZFSet` sanity checks inside any first-order model
`(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`:

1. **Cumulative hierarchy `wfStage`**: `wfStage`, `mem_wfStage_iff`, `wfStage_zero`,
   `wfStage_succ`, `mem_wfStage_succ_iff`, `wfStage_limit`, `isTransitiveSet_wfStage`,
   `wfStage_mono_of_mem`, `wfStage_mem_of_mem`, `ordinal_subset_wfStage`,
   `ordinal_mem_wfStage_succ`, and `UniformFODef.isOrdinal_and_eq_wfStage`.
2. **Well-founded kernel `IsWF`, `wfRank`, and Scott's trick**: `IsWF`, `UniformFODef.isWF`,
   closure properties under internal set operations, `wfRank`, `wfRank_isOrdinal`,
   `mem_wfStage_iff_wfRank_lt`, `mem_wfStage_succ_iff_wfRank_le`, `wfRank_lt_of_mem`,
   `wfRank_eq_sUnion_succ`, `UniformFODef.isWF_and_eq_wfRank`, `isWF_of_subset_isWF`,
   `isWF_foundation`, and `exists_scottMinRankSet_of_FODef`.
3. **Inner model $(\mathbf{WF}(\emptyset), \in_V) \models \mathrm{ZFC}$**: `wfDomFormula`,
   `wfDom`, `isWF_model_zfcMinusTheory`, `foundationSentence`, and `isWF_model_foundationSentence`.
4. **Concrete `ZFSet` witnesses**: positive and negative checks on `ZFSet.model_zfcMinusTheory`.

## Main declarations

* `FirstOrder.Language.wfStage`, `mem_wfStage_iff`, `wfStage_zero`, `wfStage_succ`,
  `wfStage_limit`, `isTransitiveSet_wfStage`, `wfStage_mono_of_mem`, `wfStage_mem_of_mem`,
  `ordinal_subset_wfStage`, `UniformFODef.isOrdinal_and_eq_wfStage`.
* `FirstOrder.Language.IsWF`, `UniformFODef.isWF`, `wfRank`, `wfRank_isOrdinal`,
  `mem_wfStage_iff_wfRank_lt`, `mem_wfStage_succ_iff_wfRank_le`, `wfRank_lt_of_mem`,
  `wfRank_eq_sUnion_succ`, `isWF_foundation`, `exists_scottMinRankSet_of_FODef`.
* `FirstOrder.Language.wfDomFormula`, `wfDom`, `isWF_model_zfcMinusTheory`,
  `foundationSentence`, `isWF_model_foundationSentence`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Cumulative hierarchy `wfStage` -/

/-- One-step recursion predicate for `wfStage`: `xs 2` equals the union of powersets of values
of `xs 1` below `xs 0`. -/
def WfStageStep {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (xs : Fin 3 → V) : Prop :=
  ∀ x : V, x ∈ₛ xs 2 ↔ ∃ β : V, β ∈ₛ xs 0 ∧
    ∃ y : V, kuratowskiPair hV β y ∈ₛ xs 1 ∧ ∀ w : V, w ∈ₛ x → w ∈ₛ y

private lemma uniformFODef_wfStageStep :
    UniformFODef (fun _ _ hV xs ↦ WfStageStep hV xs) :=
  (UniformFODef.all ((UniformFODef.of_mem 3 2).iff
    (UniformFODef.bdEx 0 (UniformFODef.ex
      ((UniformFODef.mem_kuratowskiPair 1 4 5).and
        (UniformFODef.isSubset 3 5)))))).congr
    fun _ _ _ _ ↦ Iff.rfl

private lemma wfStageStep_existsUnique {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (α g : V) (_ : IsOrdinal α) (hg : IsFnOn hV g α) :
    ∃! z : V, WfStageStep hV (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 α) g) z) := by
  have hP : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ y : V, kuratowskiPair hV (xs 1) y ∈ₛ xs 0 ∧ xs 2 = powersetSet hV y) :=
    (UniformFODef.ex ((UniformFODef.mem_kuratowskiPair 0 1 3).and
      (UniformFODef.eq_powersetSet 2 3))).foDefOn V hV
  let s := FODefOn.imageSet hV hP ![g] α (fun β _ p₁ p₂ h1 h2 ↦ by
    obtain ⟨y₁, hy₁, hp₁⟩ := h1
    obtain ⟨y₂, hy₂, hp₂⟩ := h2
    change kuratowskiPair hV β y₁ ∈ₛ g at hy₁
    change kuratowskiPair hV β y₂ ∈ₛ g at hy₂
    change p₁ = powersetSet hV y₁ at hp₁
    change p₂ = powersetSet hV y₂ at hp₂
    have heq : y₁ = y₂ := hg.1.2 β y₁ y₂ hy₁ hy₂
    rw [hp₁, hp₂, heq])
  let z := sUnionSet hV s
  refine ⟨z, fun x ↦ ?_, fun z' hz' ↦ ext_of_model hV fun x ↦ ?_⟩
  · change x ∈ₛ z ↔ _
    rw [setMem_sUnionSet_iff]
    constructor
    · rintro ⟨P, hPs, hxP⟩
      obtain ⟨β, hβα, y, hy, hPeq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hPs
      change kuratowskiPair hV β y ∈ₛ g at hy
      change P = powersetSet hV y at hPeq
      rw [hPeq, setMem_powersetSet_iff] at hxP
      exact ⟨β, hβα, y, hy, hxP⟩
    · rintro ⟨β, hβα, y, hy, hxy⟩
      refine ⟨powersetSet hV y, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨β, hβα, y, hy, rfl⟩,
        (setMem_powersetSet_iff hV).mpr hxy⟩
  · refine (hz' x).trans ?_
    change (∃ β : V, β ∈ₛ α ∧ ∃ y : V, kuratowskiPair hV β y ∈ₛ g ∧ ∀ w : V, w ∈ₛ x → w ∈ₛ y) ↔
      x ∈ₛ z
    rw [setMem_sUnionSet_iff]
    constructor
    · rintro ⟨β, hβα, y, hy, hxy⟩
      exact ⟨powersetSet hV y, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨β, hβα, y, hy, rfl⟩,
        (setMem_powersetSet_iff hV).mpr hxy⟩
    · rintro ⟨P, hPs, hxP⟩
      obtain ⟨β, hβα, y, hy, hPeq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hPs
      change kuratowskiPair hV β y ∈ₛ g at hy
      change P = powersetSet hV y at hPeq
      rw [hPeq, setMem_powersetSet_iff] at hxP
      exact ⟨β, hβα, y, hy, hxP⟩

section WFStage

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The `α`-th stage `wfStage hV α` ($V_\alpha$) of the internal cumulative hierarchy in
`V ⊨ zfcMinusTheory`, defined by internal transfinite recursion on `IsOrdinal`. -/
noncomputable def wfStage (α : V) : V :=
  ordRec hV (WfStageStep hV) Fin.elim0 α

/-- Membership characterization for `wfStage hV α` when `α` is an internal ordinal:
`x ∈ₛ V_α ↔ ∃ β ∈ₛ α, x ⊆ V_β`. -/
theorem mem_wfStage_iff {α x : V} (hα : IsOrdinal α) :
    x ∈ₛ wfStage hV α ↔ ∃ β : V, β ∈ₛ α ∧ ∀ w : V, w ∈ₛ x → w ∈ₛ wfStage hV β := by
  have hspec := ordRec_spec hV (uniformFODef_wfStageStep.foDefOn V hV) Fin.elim0
    (wfStageStep_existsUnique hV) hα
  have hstep := hspec.2.1 x
  dsimp only [WfStageStep] at hstep
  refine hstep.trans ⟨?_, ?_⟩
  · rintro ⟨β, hβα, y, hy, hxy⟩
    have hy_eq : y = wfStage hV β := by
      dsimp only [wfStage]
      rw [← hspec.2.2 β hβα]
      exact (fnApp_eq_of_mem hV hspec.1.1.1 hy).symm
    exact ⟨β, hβα, fun w hwx ↦ hy_eq ▸ hxy w hwx⟩
  · rintro ⟨β, hβα, hxw⟩
    obtain ⟨y, hy⟩ := hspec.1.1.2.2 β hβα
    have hy_eq : y = wfStage hV β := by
      dsimp only [wfStage]
      rw [← hspec.2.2 β hβα]
      exact (fnApp_eq_of_mem hV hspec.1.1.1 hy).symm
    exact ⟨β, hβα, y, hy, fun w hwx ↦ hy_eq ▸ hxw w hwx⟩

/-- Base stage identity: $V_{\emptyset^V} = \emptyset^V$. -/
@[simp]
theorem wfStage_zero : wfStage hV (emptySet hV) = emptySet hV :=
  ext_of_model hV fun x ↦ by
    rw [mem_wfStage_iff hV (isOrdinal_emptySet hV)]
    exact ⟨fun ⟨β, hβ, _⟩ ↦ (not_setMem_emptySet hV β hβ).elim,
      fun hx ↦ (not_setMem_emptySet hV x hx).elim⟩

/-- Monotonicity of `wfStage` along ordinal membership: `β ∈ₛ α → V_β ⊆ V_α`. -/
theorem wfStage_mono_of_mem {α β : V} (hα : IsOrdinal α) (hβα : β ∈ₛ α) :
    ∀ x : V, x ∈ₛ wfStage hV β → x ∈ₛ wfStage hV α := fun x hx ↦ by
  obtain ⟨γ, hγβ, hxw⟩ := (mem_wfStage_iff hV (hα.mem_isOrdinal hβα)).mp hx
  exact (mem_wfStage_iff hV hα).mpr ⟨γ, hα.1.mem_trans hβα hγβ, hxw⟩

/-- Every stage `wfStage hV α` is a transitive set in `V`. -/
theorem isTransitiveSet_wfStage {α : V} (hα : IsOrdinal α) : IsTransitiveSet (wfStage hV α) := by
  intro x hx z hzx
  obtain ⟨β, hβα, hxw⟩ := (mem_wfStage_iff hV hα).mp hx
  exact wfStage_mono_of_mem hV hα hβα z (hxw z hzx)

/-- Successor stage identity: $V_{S^V(\alpha)} = \mathcal{P}^V(V_\alpha)$. -/
theorem wfStage_succ {α : V} (hα : IsOrdinal α) :
    wfStage hV (succSet hV α) = powersetSet hV (wfStage hV α) := by
  refine ext_of_model hV fun x ↦ ?_
  rw [mem_wfStage_iff hV (isOrdinal_succSet hV hα), setMem_powersetSet_iff]
  constructor
  · rintro ⟨β, hβs, hxw⟩
    rcases (setMem_succSet_iff hV).mp hβs with hβα | rfl
    · exact fun w hwx ↦ wfStage_mono_of_mem hV hα hβα w (hxw w hwx)
    · exact hxw
  · intro hsub
    exact ⟨α, (setMem_succSet_iff hV).mpr (Or.inr rfl), hsub⟩

/-- Subset characterization for successor stages: `x ∈ₛ V_{S(α)} ↔ ∀ z, z ∈ₛ x → z ∈ₛ V_α`. -/
theorem mem_wfStage_succ_iff {α x : V} (hα : IsOrdinal α) :
    x ∈ₛ wfStage hV (succSet hV α) ↔ ∀ z : V, z ∈ₛ x → z ∈ₛ wfStage hV α := by
  rw [wfStage_succ hV hα, setMem_powersetSet_iff]

/-- Stage membership along ordinal membership: `β ∈ₛ α → wfStage hV β ∈ₛ wfStage hV α`. -/
theorem wfStage_mem_of_mem {α β : V} (hα : IsOrdinal α) (hβα : β ∈ₛ α) :
    wfStage hV β ∈ₛ wfStage hV α :=
  (mem_wfStage_iff hV hα).mpr ⟨β, hβα, fun _ h ↦ h⟩

/-- Limit stage characterization: if `α` is closed under `succSet`, then
`x ∈ₛ wfStage hV α ↔ ∃ β ∈ₛ α, x ∈ₛ wfStage hV β`. -/
theorem wfStage_limit {α : V} (hα : IsOrdinal α) (hlim : ∀ β : V, β ∈ₛ α → succSet hV β ∈ₛ α)
    {x : V} : x ∈ₛ wfStage hV α ↔ ∃ β : V, β ∈ₛ α ∧ x ∈ₛ wfStage hV β := by
  constructor
  · intro hx
    obtain ⟨β, hβα, hxw⟩ := (mem_wfStage_iff hV hα).mp hx
    exact ⟨succSet hV β, hlim β hβα, (mem_wfStage_succ_iff hV (hα.mem_isOrdinal hβα)).mpr hxw⟩
  · rintro ⟨β, hβα, hxβ⟩
    exact wfStage_mono_of_mem hV hα hβα x hxβ

end WFStage

/-- `IsOrdinal (xs a) ∧ xs t = wfStage hV (xs a)` is `UniformFODef`. -/
theorem UniformFODef.isOrdinal_and_eq_wfStage {n : ℕ} (t a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      IsOrdinal (xs a) ∧ xs t = wfStage hV (xs a)) :=
  UniformFODef.isOrdinal_and_eq_ordRec _ uniformFODef_wfStageStep
    (fun _ _ hV _ α g hα hg ↦ wfStageStep_existsUnique hV α g hα hg) Fin.elim0 t a

section WFStageOrdinals

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Every internal ordinal `α` satisfies `α ⊆ wfStage hV α`. -/
theorem ordinal_subset_wfStage {α : V} (hα : IsOrdinal α) :
    ∀ ξ : V, ξ ∈ₛ α → ξ ∈ₛ wfStage hV α := by
  have hP : FODefOn V (fun xs : Fin 1 → V ↦ ∀ ξ : V, ξ ∈ₛ xs 0 →
      ∃ v : V, (IsOrdinal (xs 0) ∧ v = wfStage hV (xs 0)) ∧ ξ ∈ₛ v) :=
    (UniformFODef.bdAll 0 (UniformFODef.ex
      (((UniformFODef.isOrdinal_and_eq_wfStage 2 0).and
        (UniformFODef.of_mem 1 2))))).foDefOn V hV
  have h := ordinal_induction hV hP Fin.elim0 (fun β hβ ih ξ hξβ ↦ by
    refine ⟨wfStage hV β, ⟨hβ, rfl⟩, (mem_wfStage_iff hV hβ).mpr ⟨ξ, hξβ, fun η hηξ ↦ ?_⟩⟩
    obtain ⟨v, ⟨_, rfl⟩, hηv⟩ := ih ξ hξβ η hηξ
    exact hηv) α hα
  intro ξ hξα
  obtain ⟨v, ⟨_, rfl⟩, hξv⟩ := h ξ hξα
  exact hξv

/-- Every internal ordinal `α` belongs to `wfStage hV (succSet hV α)`. -/
theorem ordinal_mem_wfStage_succ {α : V} (hα : IsOrdinal α) :
    α ∈ₛ wfStage hV (succSet hV α) :=
  (mem_wfStage_succ_iff hV hα).mpr (ordinal_subset_wfStage hV hα)

end WFStageOrdinals

/-! ### 2. Well-founded kernel `IsWF`, `wfRank`, and Scott's trick -/

section WellFoundedKernel

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The well-founded kernel $\mathbf{WF}(\emptyset)$ inside `V ⊨ zfcMinusTheory`:
`x` lies in some stage `wfStage hV α` for an internal ordinal `α`. -/
def IsWF (x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ₛ wfStage hV α

/-- Characterization of `IsWF`. -/
theorem isWF_iff {x : V} : IsWF hV x ↔ ∃ α : V, IsOrdinal α ∧ x ∈ₛ wfStage hV α :=
  Iff.rfl

end WellFoundedKernel

/-- `IsWF hV (xs i)` is `UniformFODef`. -/
theorem UniformFODef.isWF {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsWF hV (xs i)) :=
  (UniformFODef.ex ((UniformFODef.ex
    ((UniformFODef.isOrdinal_and_eq_wfStage (Fin.last (n + 1)) (Fin.last n).castSucc).and
      (UniformFODef.of_mem i.castSucc.castSucc (Fin.last (n + 1))))))).congr
    fun _ _ hV _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun ⟨α, _, ⟨hα, rfl⟩, hx⟩ ↦ ⟨α, hα, hx⟩,
        fun ⟨α, hα, hx⟩ ↦ ⟨α, wfStage hV α, ⟨hα, rfl⟩, hx⟩⟩

/-- Definable predicate expressing `x ∈ₛ wfStage hV (succSet hV β)` whenever `IsOrdinal β`. -/
def InSuccStage {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (x β : V) : Prop :=
  ∃ s v : V, s = succSet hV β ∧ IsOrdinal s ∧ v = wfStage hV s ∧ x ∈ₛ v

/-- Characterization of `InSuccStage` for an internal ordinal `β`:
`InSuccStage hV x β ↔ x ∈ₛ wfStage hV (succSet hV β)`. -/
theorem inSuccStage_iff {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {x β : V} (hβ : IsOrdinal β) :
    InSuccStage hV x β ↔ x ∈ₛ wfStage hV (succSet hV β) :=
  ⟨fun ⟨_, _, rfl, _, rfl, hx⟩ ↦ hx,
    fun hx ↦ ⟨succSet hV β, wfStage hV (succSet hV β), rfl, isOrdinal_succSet hV hβ, rfl, hx⟩⟩

private lemma uniformFODef_inSuccStage {n : ℕ} (x β : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ InSuccStage hV (xs x) (xs β)) :=
  (UniformFODef.ex (UniformFODef.ex
    ((UniformFODef.eq_succSet (Fin.last n).castSucc β.castSucc.castSucc).and
      ((UniformFODef.isOrdinal_and_eq_wfStage (Fin.last (n + 1)) (Fin.last n).castSucc).and
        (UniformFODef.of_mem x.castSucc.castSucc (Fin.last (n + 1))))))).congr
    fun _ _ _ _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact ⟨fun ⟨s, v, hs, ⟨hso, hv⟩, hx⟩ ↦ ⟨s, v, hs, hso, hv, hx⟩,
        fun ⟨s, v, hs, hso, hv, hx⟩ ↦ ⟨s, v, hs, ⟨hso, hv⟩, hx⟩⟩

section WFClosures

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Downward `∈ₛ`-closure of `IsWF`: `IsWF hV x → y ∈ₛ x → IsWF hV y`. -/
theorem isWF_mem {x y : V} (hx : IsWF hV x) (hyx : y ∈ₛ x) : IsWF hV y := by
  obtain ⟨α, hα, hxα⟩ := hx
  exact ⟨α, hα, (isTransitiveSet_wfStage hV hα) x hxα y hyx⟩

/-- If every element of `x` belongs to `wfStage hV α` (for an ordinal `α`), then `IsWF hV x`. -/
theorem isWF_of_subset {α x : V} (hα : IsOrdinal α)
    (hsub : ∀ y : V, y ∈ₛ x → y ∈ₛ wfStage hV α) : IsWF hV x :=
  ⟨succSet hV α, isOrdinal_succSet hV hα, (mem_wfStage_succ_iff hV hα).mpr hsub⟩

/-- Every stage `wfStage hV α` belongs to `IsWF hV`. -/
theorem isWF_wfStage {α : V} (hα : IsOrdinal α) : IsWF hV (wfStage hV α) :=
  ⟨succSet hV α, isOrdinal_succSet hV hα,
    wfStage_mem_of_mem hV (isOrdinal_succSet hV hα) ((setMem_succSet_iff hV).mpr (Or.inr rfl))⟩

/-- Every internal ordinal belongs to `IsWF hV`. -/
theorem isWF_of_isOrdinal {α : V} (hα : IsOrdinal α) : IsWF hV α :=
  ⟨succSet hV α, isOrdinal_succSet hV hα, ordinal_mem_wfStage_succ hV hα⟩

/-- `emptySet hV` belongs to `IsWF hV`. -/
theorem isWF_emptySet : IsWF hV (emptySet hV) :=
  isWF_of_isOrdinal hV (isOrdinal_emptySet hV)

/-- `omegaSet hV` belongs to `IsWF hV`. -/
theorem isWF_omegaSet : IsWF hV (omegaSet hV) :=
  isWF_of_isOrdinal hV (isOrdinal_omegaSet hV)

private lemma exists_common_wfStage {x y : V} (hx : IsWF hV x) (hy : IsWF hV y) :
    ∃ γ : V, IsOrdinal γ ∧ x ∈ₛ wfStage hV γ ∧ y ∈ₛ wfStage hV γ := by
  obtain ⟨α, hα, hxα⟩ := hx
  obtain ⟨β, hβ, hyβ⟩ := hy
  rcases ordinal_trichotomy hV hα hβ with hlt | rfl | hgt
  · exact ⟨β, hβ, wfStage_mono_of_mem hV hβ hlt x hxα, hyβ⟩
  · exact ⟨α, hα, hxα, hyβ⟩
  · exact ⟨α, hα, hxα, wfStage_mono_of_mem hV hα hgt y hyβ⟩

/-- `IsWF hV` is closed under `pairSet hV`. -/
theorem isWF_pairSet {x y : V} (hx : IsWF hV x) (hy : IsWF hV y) :
    IsWF hV (pairSet hV x y) := by
  obtain ⟨γ, hγ, hxγ, hyγ⟩ := exists_common_wfStage hV hx hy
  refine isWF_of_subset hV hγ fun z hz ↦ ?_
  rcases (setMem_pairSet_iff hV).mp hz with rfl | rfl <;> assumption

/-- `IsWF hV` is closed under `singletonSet hV`. -/
theorem isWF_singletonSet {x : V} (hx : IsWF hV x) : IsWF hV (singletonSet hV x) :=
  isWF_pairSet hV hx hx

/-- `IsWF hV` is closed under `succSet hV`. -/
theorem isWF_succSet {x : V} (hx : IsWF hV x) : IsWF hV (succSet hV x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  refine isWF_of_subset hV hα fun z hz ↦ ?_
  rcases (setMem_succSet_iff hV).mp hz with hzx | rfl
  · exact (isTransitiveSet_wfStage hV hα) x hxα z hzx
  · exact hxα

/-- `IsWF hV` is closed under `kuratowskiPair hV`. -/
theorem isWF_kuratowskiPair {x y : V} (hx : IsWF hV x) (hy : IsWF hV y) :
    IsWF hV (kuratowskiPair hV x y) :=
  isWF_pairSet hV (isWF_singletonSet hV hx) (isWF_pairSet hV hx hy)

/-- `IsWF hV` is closed under `sUnionSet hV`. -/
theorem isWF_sUnionSet {x : V} (hx : IsWF hV x) : IsWF hV (sUnionSet hV x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  refine isWF_of_subset hV hα fun z hz ↦ ?_
  obtain ⟨y, hyx, hzy⟩ := (setMem_sUnionSet_iff hV).mp hz
  exact (isTransitiveSet_wfStage hV hα) y ((isTransitiveSet_wfStage hV hα) x hxα y hyx) z hzy

/-- `IsWF hV` is closed under `unionSet hV`. -/
theorem isWF_unionSet {x y : V} (hx : IsWF hV x) (hy : IsWF hV y) :
    IsWF hV (unionSet hV x y) :=
  isWF_sUnionSet hV (isWF_pairSet hV hx hy)

/-- `IsWF hV` is closed under `powersetSet hV`. -/
theorem isWF_powersetSet {x : V} (hx : IsWF hV x) : IsWF hV (powersetSet hV x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  refine isWF_of_subset hV (isOrdinal_succSet hV hα) fun z hz ↦ ?_
  rw [mem_wfStage_succ_iff hV hα]
  intro w hwz
  exact (isTransitiveSet_wfStage hV hα) x hxα w ((setMem_powersetSet_iff hV).mp hz w hwz)

/-- `IsWF hV` is closed under `sepFormulaSet hV`. -/
theorem isWF_sepFormulaSet {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 2))
    (ps : Fin n → V) {a : V} (ha : IsWF hV a) : IsWF hV (sepFormulaSet hV φ ps a) := by
  obtain ⟨α, hα, haα⟩ := ha
  refine isWF_of_subset hV hα fun z hz ↦ ?_
  exact (isTransitiveSet_wfStage hV hα) a haα z ((setMem_sepFormulaSet_iff hV).mp hz).1

/-- Existence and uniqueness of the `∈ₛ`-minimal ordinal rank of `x` when `IsWF hV x`. -/
theorem exists_min_wfRank {x : V} (hx : IsWF hV x) :
    ∃! μ : V, IsOrdinal μ ∧ x ∈ₛ wfStage hV (succSet hV μ) ∧
      ∀ β : V, IsOrdinal β → x ∈ₛ wfStage hV (succSet hV β) → ¬ (β ∈ₛ μ) := by
  obtain ⟨α, hα, hxα⟩ := hx
  obtain ⟨β₀, hβ₀α, hsub⟩ := (mem_wfStage_iff hV hα).mp hxα
  have hβ₀ := hα.mem_isOrdinal hβ₀α
  have hxβ₀ : InSuccStage hV x β₀ :=
    (inSuccStage_iff hV hβ₀).mpr ((mem_wfStage_succ_iff hV hβ₀).mpr hsub)
  obtain ⟨μ, hμ, hμ_in, hmin⟩ := exists_min_ordinal_of_FODef hV
    ((uniformFODef_inSuccStage 0 1).foDefOn V hV) ![x] ⟨β₀, hβ₀, hxβ₀⟩
  refine ⟨μ, ⟨hμ, (inSuccStage_iff hV hμ).mp hμ_in, fun β hβ hxβ ↦ ?_⟩,
    fun μ' ⟨hμ', hxμ', hmin'⟩ ↦ ?_⟩
  · exact hmin β hβ ((inSuccStage_iff hV hβ).mpr hxβ)
  · rcases ordinal_trichotomy hV hμ' hμ with hlt | rfl | hgt
    · exact ((hmin μ' hμ' ((inSuccStage_iff hV hμ').mpr hxμ')) hlt).elim
    · rfl
    · exact ((hmin' μ hμ ((inSuccStage_iff hV hμ).mp hμ_in)) hgt).elim

/-- Minimal ordinal rank `wfRank hV x` of a well-founded set `x` in `V ⊨ zfcMinusTheory`:
the `∈ₛ`-least ordinal `β` such that `x ∈ₛ wfStage hV (succSet hV β)` (equivalently `x ⊆ V_β`),
defaulting to `emptySet hV` outside `IsWF hV`. -/
noncomputable def wfRank (x : V) : V :=
  @dite V (IsWF hV x) (Classical.propDecidable _)
    (fun hx ↦ Classical.choose (exists_min_wfRank hV hx).exists) (fun _ ↦ emptySet hV)

/-- `wfRank hV x` is always an internal ordinal. -/
@[simp]
theorem wfRank_isOrdinal (x : V) : IsOrdinal (wfRank hV x) := by
  dsimp only [wfRank]
  split_ifs with hx
  · exact (Classical.choose_spec (exists_min_wfRank hV hx).exists).1
  · exact isOrdinal_emptySet hV

private lemma wfRank_spec {x : V} (hx : IsWF hV x) :
    x ∈ₛ wfStage hV (succSet hV (wfRank hV x)) ∧
      ∀ β : V, IsOrdinal β → x ∈ₛ wfStage hV (succSet hV β) → ¬ (β ∈ₛ wfRank hV x) := by
  have heq : wfRank hV x = Classical.choose (exists_min_wfRank hV hx).exists := by
    rw [wfRank, dite_eq_left_of_eq_true (eq_true hx)]
  rw [heq]
  exact (Classical.choose_spec (exists_min_wfRank hV hx).exists).2

/-- Rank characterization of successor stages: for `IsWF hV x` and `IsOrdinal γ`,
`x ∈ₛ wfStage hV (succSet hV γ) ↔ wfRank hV x ∈ₛ γ ∨ wfRank hV x = γ`. -/
theorem mem_wfStage_succ_iff_wfRank_le {x γ : V} (hx : IsWF hV x) (hγ : IsOrdinal γ) :
    x ∈ₛ wfStage hV (succSet hV γ) ↔ wfRank hV x ∈ₛ γ ∨ wfRank hV x = γ := by
  have hspec := wfRank_spec hV hx
  have hrk := wfRank_isOrdinal hV x
  constructor
  · intro hxγ
    rcases ordinal_trichotomy hV hrk hγ with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact (hspec.2 γ hγ hxγ hgt).elim
  · rintro (hlt | rfl)
    · have hsub : ∀ z : V, z ∈ₛ x → z ∈ₛ wfStage hV (wfRank hV x) :=
        (mem_wfStage_succ_iff hV hrk).mp hspec.1
      exact (mem_wfStage_succ_iff hV hγ).mpr fun z hz ↦
        wfStage_mono_of_mem hV hγ hlt z (hsub z hz)
    · exact hspec.1

/-- Rank characterization of stages: for `IsWF hV x` and `IsOrdinal γ`,
`x ∈ₛ wfStage hV γ ↔ wfRank hV x ∈ₛ γ`. -/
theorem mem_wfStage_iff_wfRank_lt {x γ : V} (hx : IsWF hV x) (hγ : IsOrdinal γ) :
    x ∈ₛ wfStage hV γ ↔ wfRank hV x ∈ₛ γ := by
  rw [mem_wfStage_iff hV hγ]
  constructor
  · rintro ⟨β, hβγ, hsub⟩
    have hxβ : x ∈ₛ wfStage hV (succSet hV β) :=
      (mem_wfStage_succ_iff hV (hγ.mem_isOrdinal hβγ)).mpr hsub
    rcases (mem_wfStage_succ_iff_wfRank_le hV hx (hγ.mem_isOrdinal hβγ)).mp hxβ with
        hlt | heq
    · exact hγ.1.mem_trans hβγ hlt
    · exact heq ▸ hβγ
  · intro hlt
    have hsub := (mem_wfStage_succ_iff hV (wfRank_isOrdinal hV x)).mp (wfRank_spec hV hx).1
    exact ⟨wfRank hV x, hlt, hsub⟩

/-- Strict rank monotonicity along membership: `IsWF hV x → y ∈ₛ x → wfRank hV y ∈ₛ wfRank hV x`. -/
theorem wfRank_lt_of_mem {x y : V} (hx : IsWF hV x) (hyx : y ∈ₛ x) :
    wfRank hV y ∈ₛ wfRank hV x := by
  have hy := isWF_mem hV hx hyx
  have hmem := (mem_wfStage_succ_iff hV (wfRank_isOrdinal hV x)).mp (wfRank_spec hV hx).1 y hyx
  exact (mem_wfStage_iff_wfRank_lt hV hy (wfRank_isOrdinal hV x)).mp hmem

/-- Uniqueness characterization of `wfRank hV x` for `IsWF hV x`. -/
theorem wfRank_eq_iff {x r : V} (hx : IsWF hV x) :
    r = wfRank hV x ↔ IsOrdinal r ∧ InSuccStage hV x r ∧
      ∀ β : V, β ∈ₛ r → ¬ InSuccStage hV x β := by
  constructor
  · rintro rfl
    have hrk := wfRank_isOrdinal hV x
    refine ⟨hrk, (inSuccStage_iff hV hrk).mpr (wfRank_spec hV hx).1, fun β hβr hβ ↦ ?_⟩
    exact (wfRank_spec hV hx).2 β (hrk.mem_isOrdinal hβr)
      ((inSuccStage_iff hV (hrk.mem_isOrdinal hβr)).mp hβ) hβr
  · rintro ⟨hr, hr_in, hmin⟩
    refine (exists_min_wfRank hV hx).unique
      ⟨hr, (inSuccStage_iff hV hr).mp hr_in, fun β hβ hxβ hβr ↦
        hmin β hβr ((inSuccStage_iff hV hβ).mpr hxβ)⟩
      ⟨wfRank_isOrdinal hV x, (wfRank_spec hV hx).1, (wfRank_spec hV hx).2⟩

end WFClosures

/-- `IsWF hV (xs a) ∧ xs r = wfRank hV (xs a)` is `UniformFODef`. -/
theorem UniformFODef.isWF_and_eq_wfRank {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      IsWF hV (xs a) ∧ xs r = wfRank hV (xs a)) := by
  have h1 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsWF hV (xs a)) :=
    UniformFODef.isWF a
  have h2 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsOrdinal (xs r)) :=
    UniformFODef.isOrdinal r
  have h3 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ InSuccStage hV (xs a) (xs r)) :=
    uniformFODef_inSuccStage a r
  have h4 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ β : V, β ∈ₛ xs r → ¬ InSuccStage hV (xs a) β) :=
    (UniformFODef.bdAll r (uniformFODef_inSuccStage a.castSucc (Fin.last n)).not).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine (h1.and (h2.and (h3.and h4))).congr fun _ _ hV xs ↦ ?_
  refine and_congr_right fun hxa ↦ ?_
  exact (wfRank_eq_iff hV hxa).symm

section WFRankAndScott

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Recursive formula for `wfRank`: for every `IsWF hV x`,
`ξ ∈ₛ wfRank hV x ↔ ∃ y : V, y ∈ₛ x ∧ ξ ∈ₛ succSet hV (wfRank hV y)`. -/
theorem mem_wfRank_iff {x ξ : V} (hx : IsWF hV x) :
    ξ ∈ₛ wfRank hV x ↔ ∃ y : V, y ∈ₛ x ∧ ξ ∈ₛ succSet hV (wfRank hV y) := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      ∃ r : V, (IsWF hV (xs 0) ∧ r = wfRank hV (xs 0)) ∧ xs 1 = succSet hV r) :=
    (UniformFODef.ex ((UniformFODef.isWF_and_eq_wfRank 2 0).and
      (UniformFODef.eq_succSet 1 2))).foDefOn V hV
  let ρ := sUnionSet hV (FODefOn.imageSet hV hP ![] x (fun y _ s₁ s₂ h1 h2 ↦ by
    obtain ⟨r₁, ⟨_, hr₁⟩, hs₁⟩ := h1
    obtain ⟨r₂, ⟨_, hr₂⟩, hs₂⟩ := h2
    change r₁ = wfRank hV y at hr₁
    change r₂ = wfRank hV y at hr₂
    change s₁ = succSet hV r₁ at hs₁
    change s₂ = succSet hV r₂ at hs₂
    rw [hs₁, hs₂, hr₁, hr₂]))
  have hρ_mem : ∀ η : V, η ∈ₛ ρ ↔ ∃ y : V, y ∈ₛ x ∧ η ∈ₛ succSet hV (wfRank hV y) := fun η ↦ by
    dsimp only [ρ]
    rw [setMem_sUnionSet_iff]
    constructor
    · rintro ⟨S, hS, hηS⟩
      obtain ⟨y, hyx, r, ⟨_, hr⟩, hS_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hS
      change r = wfRank hV y at hr
      change S = succSet hV r at hS_eq
      exact ⟨y, hyx, hr ▸ hS_eq ▸ hηS⟩
    · rintro ⟨y, hyx, hη⟩
      refine ⟨succSet hV (wfRank hV y),
        (FODefOn.setMem_imageSet_iff (hV := hV)).mpr
          ⟨y, hyx, wfRank hV y, ⟨isWF_mem hV hx hyx, rfl⟩, rfl⟩,
        hη⟩
  have hρ_ord : IsOrdinal ρ := isOrdinal_sUnionSet hV fun S hS ↦ by
    obtain ⟨y, _, r, ⟨_, hr⟩, hS_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hS
    change r = wfRank hV y at hr
    change S = succSet hV r at hS_eq
    exact hS_eq ▸ hr ▸ isOrdinal_succSet hV (wfRank_isOrdinal hV y)
  have hρ_eq : wfRank hV x = ρ := by
    have h1 : ∀ η : V, η ∈ₛ ρ → η ∈ₛ wfRank hV x := by
      intro η hη
      obtain ⟨y, hyx, hηy⟩ := (hρ_mem η).mp hη
      have hlt := wfRank_lt_of_mem hV hx hyx
      rcases (setMem_succSet_iff hV).mp hηy with hηlt | rfl
      · exact (wfRank_isOrdinal hV x).1.mem_trans hlt hηlt
      · exact hlt
    have hxρ : x ∈ₛ wfStage hV (succSet hV ρ) := by
      rw [mem_wfStage_succ_iff hV hρ_ord]
      intro y hyx
      refine (mem_wfStage_iff_wfRank_lt hV (isWF_mem hV hx hyx) hρ_ord).mpr ?_
      exact (hρ_mem _).mpr ⟨y, hyx, (setMem_succSet_iff hV).mpr (Or.inr rfl)⟩
    rcases (mem_wfStage_succ_iff_wfRank_le hV hx hρ_ord).mp hxρ with hlt | heq
    · exact ((wfRank_isOrdinal hV x).notMem_self (h1 _ hlt)).elim
    · exact heq
  rw [hρ_eq]
  exact hρ_mem ξ

/-- Recursive union identity for `wfRank`: `wfRank hV x` equals the union of
`{succSet hV (wfRank hV y) | y ∈ₛ x}`. -/
theorem wfRank_eq_sUnion_succ {x : V} (hx : IsWF hV x) :
    wfRank hV x = sUnionSet hV (FODefOn.imageSet hV
      ((UniformFODef.ex ((UniformFODef.isWF_and_eq_wfRank 2 0).and
        (UniformFODef.eq_succSet 1 2))).foDefOn V hV) ![] x
      (fun y _ s₁ s₂ h1 h2 ↦ by
        obtain ⟨r₁, ⟨_, hr₁⟩, hs₁⟩ := h1
        obtain ⟨r₂, ⟨_, hr₂⟩, hs₂⟩ := h2
        change r₁ = wfRank hV y at hr₁
        change r₂ = wfRank hV y at hr₂
        change s₁ = succSet hV r₁ at hs₁
        change s₂ = succSet hV r₂ at hs₂
        rw [hs₁, hs₂, hr₁, hr₂])) := by
  refine ext_of_model hV fun ξ ↦ (mem_wfRank_iff hV hx).trans ?_
  rw [setMem_sUnionSet_iff]
  constructor
  · rintro ⟨y, hyx, hξ⟩
    exact ⟨succSet hV (wfRank hV y),
      (FODefOn.setMem_imageSet_iff (hV := hV)).mpr
        ⟨y, hyx, wfRank hV y, ⟨isWF_mem hV hx hyx, rfl⟩, rfl⟩,
      hξ⟩
  · rintro ⟨S, hS, hξS⟩
    obtain ⟨y, hyx, r, ⟨_, hr⟩, hS_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hS
    change r = wfRank hV y at hr
    change S = succSet hV r at hS_eq
    exact ⟨y, hyx, hr ▸ hS_eq ▸ hξS⟩

/-- Any set `b : V` all of whose elements lie in `IsWF hV` itself lies in `IsWF hV`. -/
theorem isWF_of_subset_isWF {b : V} (hb : ∀ y : V, y ∈ₛ b → IsWF hV y) : IsWF hV b := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      ∃ r : V, (IsWF hV (xs 0) ∧ r = wfRank hV (xs 0)) ∧ xs 1 = succSet hV r) :=
    (UniformFODef.ex ((UniformFODef.isWF_and_eq_wfRank 2 0).and
      (UniformFODef.eq_succSet 1 2))).foDefOn V hV
  let γ := sUnionSet hV (FODefOn.imageSet hV hP ![] b (fun y _ s₁ s₂ h1 h2 ↦ by
    obtain ⟨r₁, ⟨_, hr₁⟩, hs₁⟩ := h1
    obtain ⟨r₂, ⟨_, hr₂⟩, hs₂⟩ := h2
    change r₁ = wfRank hV y at hr₁
    change r₂ = wfRank hV y at hr₂
    change s₁ = succSet hV r₁ at hs₁
    change s₂ = succSet hV r₂ at hs₂
    rw [hs₁, hs₂, hr₁, hr₂]))
  have hγ_ord : IsOrdinal γ := isOrdinal_sUnionSet hV fun S hS ↦ by
    obtain ⟨y, _, r, ⟨_, hr⟩, hS_eq⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hS
    change r = wfRank hV y at hr
    change S = succSet hV r at hS_eq
    exact hS_eq ▸ hr ▸ isOrdinal_succSet hV (wfRank_isOrdinal hV y)
  refine isWF_of_subset hV hγ_ord fun y hyb ↦ ?_
  refine (mem_wfStage_iff_wfRank_lt hV (hb y hyb) hγ_ord).mpr ?_
  refine (setMem_sUnionSet_iff hV).mpr ⟨succSet hV (wfRank hV y),
    (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨y, hyb, wfRank hV y, ⟨hb y hyb, rfl⟩, rfl⟩,
    (setMem_succSet_iff hV).mpr (Or.inr rfl)⟩

/-- Foundation inside `IsWF hV`: every nonempty `x` in `IsWF hV` has an `∈ₛ`-minimal element. -/
theorem isWF_foundation {x : V} (hx : IsWF hV x) (hne : ∃ z : V, z ∈ₛ x) :
    ∃ m : V, m ∈ₛ x ∧ ∀ z : V, z ∈ₛ m → ¬ (z ∈ₛ x) := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      ∃ y : V, y ∈ₛ xs 0 ∧ (IsWF hV y ∧ xs 1 = wfRank hV y)) :=
    (UniformFODef.bdEx 0 (UniformFODef.isWF_and_eq_wfRank 1 2)).foDefOn V hV
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨μ, -, ⟨m, hm, -, rfl⟩, hmin⟩ := exists_min_ordinal_of_FODef hV hP ![x]
    ⟨wfRank hV z₀, wfRank_isOrdinal hV z₀, ⟨z₀, hz₀, isWF_mem hV hx hz₀, rfl⟩⟩
  refine ⟨m, hm, fun z hzm hzx ↦ ?_⟩
  exact hmin (wfRank hV z) (wfRank_isOrdinal hV z) ⟨z, hzx, isWF_mem hV hx hzx, rfl⟩
    (wfRank_lt_of_mem hV (isWF_mem hV hx hm) hzm)

/-- Scott's trick in `V ⊨ zfcMinusTheory`: for any nonempty `FODefOn` subclass `P` of `IsWF hV`
with parameters `ps`, the minimal-rank elements `{x ∈ P | ∀ y ∈ P, rk(x) ≤ rk(y)}` form a
nonempty internal set in `IsWF hV`. -/
theorem exists_scottMinRankSet_of_FODef {n : ℕ} {P : (Fin (n + 1) → V) → Prop}
    (hP : FODefOn V P) (ps : Fin n → V)
    (hne : ∃ x : V, IsWF hV x ∧ P (Fin.snoc ps x)) :
    ∃ S : V, IsWF hV S ∧ (∃ z : V, z ∈ₛ S) ∧
      ∀ x : V, x ∈ₛ S ↔ IsWF hV x ∧ P (Fin.snoc ps x) ∧
        ∀ y : V, IsWF hV y → P (Fin.snoc ps y) →
          wfRank hV x ∈ₛ wfRank hV y ∨ wfRank hV x = wfRank hV y := by
  have hRank : FODefOn V (fun xs : Fin (n + 1) → V ↦
      ∃ x : V, P (Fin.snoc (fun i ↦ xs i.castSucc) x) ∧
        (IsWF hV x ∧ xs (Fin.last n) = wfRank hV x)) :=
    (hP.relabel (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (n + 1))) |>.and
      ((UniformFODef.isWF_and_eq_wfRank (Fin.last n).castSucc (Fin.last (n + 1))).foDefOn V
        hV)).ex.congr fun _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact exists_congr fun _ ↦ and_congr_left fun _ ↦ iff_of_eq (by
        congr 1; funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i)
  obtain ⟨x₀, hx₀, hPx₀⟩ := hne
  have hsnoc : ∀ r : V, (fun i : Fin n ↦ (Fin.snoc ps r : Fin (n + 1) → V) i.castSucc) = ps :=
    fun r ↦ funext fun i ↦ by simp [Fin.snoc_castSucc]
  obtain ⟨μ, hμ, ⟨w, hPw, hw, hμ_eq⟩, hmin⟩ := exists_min_ordinal_of_FODef hV hRank ps
    ⟨wfRank hV x₀, wfRank_isOrdinal hV x₀, ⟨x₀, (hsnoc _).symm ▸ hPx₀, hx₀, by simp⟩⟩
  rw [hsnoc] at hPw
  rw [Fin.snoc_last] at hμ_eq
  have hμ_eq' : wfRank hV w = μ := hμ_eq.symm
  have hQ : FODefOn V (fun xs : Fin (n + 2) → V ↦
      P (Fin.snoc (fun i ↦ xs i.castSucc.castSucc) (xs (Fin.last (n + 1)))) ∧
      (IsWF hV (xs (Fin.last (n + 1))) ∧
        xs (Fin.last n).castSucc = wfRank hV (xs (Fin.last (n + 1))))) :=
    (hP.relabel (Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (n + 1)))).and
      ((UniformFODef.isWF_and_eq_wfRank (Fin.last n).castSucc (Fin.last (n + 1))).foDefOn V
        hV) |>.congr fun _ ↦ and_congr_left fun _ ↦ iff_of_eq (by
      congr 1; funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i)
  let S := FODefOn.sepSet hV hQ (Fin.snoc ps μ) (wfStage hV (succSet hV μ))
  have hS_mem : ∀ x : V, x ∈ₛ S ↔ x ∈ₛ wfStage hV (succSet hV μ) ∧
      P (Fin.snoc ps x) ∧ IsWF hV x ∧ μ = wfRank hV x := fun x ↦ by
    dsimp only [S]
    rw [FODefOn.setMem_sepSet_iff]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨S, isWF_of_subset hV (isOrdinal_succSet hV hμ) fun z hz ↦ ((hS_mem z).mp hz).1,
    ⟨w, (hS_mem w).mpr ⟨(mem_wfStage_succ_iff_wfRank_le hV hw hμ).mpr (Or.inr hμ_eq'),
      hPw, hw, hμ_eq'.symm⟩⟩, fun x ↦ ?_⟩
  rw [hS_mem]
  constructor
  · rintro ⟨_, hPx, hx, hr⟩
    refine ⟨hx, hPx, fun y hy hPy ↦ ?_⟩
    rw [← hr]
    rcases ordinal_trichotomy hV hμ (wfRank_isOrdinal hV y) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr heq
    · exact (hmin (wfRank hV y) (wfRank_isOrdinal hV y)
        ⟨y, (hsnoc _).symm ▸ hPy, hy, by simp⟩ hgt).elim
  · rintro ⟨hx, hPx, hle⟩
    have hrk_eq : μ = wfRank hV x := by
      rcases hle w hw hPw with hlt | heq
      · exact (hmin (wfRank hV x) (wfRank_isOrdinal hV x)
          ⟨x, (hsnoc _).symm ▸ hPx, hx, by simp⟩ (hμ_eq' ▸ hlt)).elim
      · exact hμ_eq'.symm.trans heq.symm
    exact ⟨(mem_wfStage_succ_iff_wfRank_le hV hx hμ).mpr (Or.inr hrk_eq.symm), hPx, hx, hrk_eq⟩

end WFRankAndScott

/-! ### 3. Inner model $(\mathbf{WF}(\emptyset), \in_V) \models \mathrm{ZFC}$ -/

/-- First-order Axiom of Foundation in `Language.set`:
`∀ x, (∃ y, y ∈ x) → ∃ m, m ∈ x ∧ ∀ z, z ∈ m → ¬ (z ∈ x)`. -/
def foundationSentence : Language.set.Sentence :=
  (((bmem (1 : Fin 2) 0).ex).imp
    ((bmem (1 : Fin 2) 0 ⊓ ((bmem (2 : Fin 3) 1).imp (bmem (2 : Fin 3) 0).not).all).ex)).all

private lemma realize_foundationSentence_iff {M : Type u} [Language.set.Structure M] :
    (M ⊨ foundationSentence) ↔
      ∀ x : M, (∃ y : M, y ∈ₛ x) → ∃ m : M, m ∈ₛ x ∧ ∀ z : M, z ∈ₛ m → ¬ (z ∈ₛ x) := by
  simp only [Sentence.Realize, foundationSentence, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_bmem]
  rfl

/-- Uniform syntactic 1-ary formula defining `IsWF` in every model `V ⊨ zfcMinusTheory`. -/
noncomputable def wfDomFormula : Language.set.BoundedFormula Empty 1 :=
  Classical.choose (UniformFODef.isWF.{u} (0 : Fin 1))

/-- Realization equivalence for `wfDomFormula`. -/
@[simp]
theorem realize_wfDomFormula_iff {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (x : V) :
    (wfDomFormula.{u}).Realize Empty.elim ![x] ↔ IsWF hV x :=
  (Classical.choose_spec (UniformFODef.isWF.{u} (0 : Fin 1)) V hV ![x]).trans Iff.rfl

/-- Domain type `{x : V // IsWF hV x}` (via `wfDomFormula`) of the well-founded kernel
$\mathbf{WF}(\emptyset)$ in `V ⊨ zfcMinusTheory`. -/
abbrev wfDom (V : Type u) [Language.set.Structure V] : Type u :=
  {x : V // (wfDomFormula.{u}).Realize Empty.elim ![x]}

section WFModel

private lemma wfDom_mem_iff {V : Type u} [Language.set.Structure V] {a b : wfDom V} :
    @setMem (wfDom V) (classSetStructure V wfDomFormula.{u} (bmem 0 1)) a b ↔ a.val ∈ₛ b.val := by
  let _ := classSetStructure V wfDomFormula.{u} (bmem 0 1)
  change (bmem (0 : Fin 2) 1).Realize Empty.elim ![a.val, b.val] ↔ _
  simp only [realize_bmem, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every element of `wfDom V` satisfies `IsWF hV`. -/
theorem wfDom.isWF {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (a : wfDom V) : IsWF hV a.val :=
  (realize_wfDomFormula_iff hV a.val).mp a.property

/-- Construct a `wfDom V` element from `IsWF hV x`. -/
def wfDom.mk {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (x : V) (hx : IsWF hV x) : wfDom V :=
  ⟨x, (realize_wfDomFormula_iff hV x).mpr hx⟩

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma realize_extensionalitySentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ extensionalitySentence) ↔
      ∀ x y : M, (∀ z : M, z ∈ₛ x ↔ z ∈ₛ y) → x = y := by
  change @Sentence.Realize Language.set M _
    (((((bmem (2 : Fin 3) 0).iff (bmem (2 : Fin 3) 1)).all).imp (beq (0 : Fin 2) 1)).all).all ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, realize_bmem, realize_beq]
  rfl

private lemma realize_emptySentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ emptySentence) ↔ ∃ e : M, ∀ z : M, ¬ (z ∈ₛ e) := by
  change @Sentence.Realize Language.set M _ (((bmem (1 : Fin 2) 0).not.all).ex) ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_not, realize_bmem]
  rfl

private lemma realize_pairingSentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ pairingSentence) ↔
      ∀ x y : M, ∃ p : M, ∀ z : M, z ∈ₛ p ↔ z = x ∨ z = y := by
  change @Sentence.Realize Language.set M _
    (((((bmem (3 : Fin 4) 2).iff (beq (3 : Fin 4) 0 ⊔ beq (3 : Fin 4) 1)).all).ex).all).all ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_bmem, realize_beq]
  rfl

private lemma realize_unionSentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ unionSentence) ↔
      ∀ x : M, ∃ u : M, ∀ z : M, z ∈ₛ u ↔ ∃ y : M, y ∈ₛ x ∧ z ∈ₛ y := by
  change @Sentence.Realize Language.set M _
    ((((bmem (2 : Fin 3) 1).iff ((bmem (3 : Fin 4) 0 ⊓ bmem (2 : Fin 4) 3).ex)).all).ex).all ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_inf,
    realize_bmem]
  rfl

private lemma realize_powersetSentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ powersetSentence) ↔
      ∀ x : M, ∃ p : M, ∀ z : M, z ∈ₛ p ↔ ∀ w : M, w ∈ₛ z → w ∈ₛ x := by
  change @Sentence.Realize Language.set M _
    ((((bmem (2 : Fin 3) 1).iff
      (((bmem (3 : Fin 4) 2).imp (bmem (3 : Fin 4) 0)).all)).all).ex).all ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_iff, BoundedFormula.realize_imp,
    realize_bmem]
  rfl

private lemma realize_infinitySentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ infinitySentence) ↔
      ∃ I : M,
        (∃ e : M, e ∈ₛ I ∧ ∀ z : M, ¬ (z ∈ₛ e)) ∧
        ∀ x : M, x ∈ₛ I → ∃ s : M, s ∈ₛ I ∧ ∀ z : M, z ∈ₛ s ↔ z ∈ₛ x ∨ z = x := by
  change @Sentence.Realize Language.set M _
    ((((bmem (1 : Fin 2) 0 ⊓ (bmem (2 : Fin 3) 1).not.all).ex) ⊓
      (((bmem (1 : Fin 2) 0).imp
        ((bmem (2 : Fin 3) 0 ⊓
          ((bmem (3 : Fin 4) 2).iff (bmem (3 : Fin 4) 1 ⊔ beq (3 : Fin 4) 1)).all).ex)).all)).ex)
      ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    realize_bmem, realize_beq]
  rfl

private lemma realize_choiceSentence_wf {M : Type u} [Language.set.Structure M] :
    (M ⊨ choiceSentence) ↔
      ∀ x : M, (∀ y : M, y ∈ₛ x → ∃ z : M, z ∈ₛ y) →
        ∃ f : M,
          (∀ p : M, p ∈ₛ f → ∃ y : M, y ∈ₛ x ∧ ∃ z : M, z ∈ₛ y ∧
            IsKuratowskiPair p y z) ∧
          (∀ y : M, y ∈ₛ x → ∃ z : M, z ∈ₛ y ∧ ∃ p : M, p ∈ₛ f ∧
            IsKuratowskiPair p y z) ∧
          (∀ y z₁ z₂ p₁ p₂ : M, p₁ ∈ₛ f → p₂ ∈ₛ f →
            IsKuratowskiPair p₁ y z₁ → IsKuratowskiPair p₂ y z₂ → z₁ = z₂) := by
  change @Sentence.Realize Language.set M _
    ((((bmem (1 : Fin 2) 0).imp (bmem (2 : Fin 3) 1).ex).all).imp
      (((((bmem (2 : Fin 3) 1).imp
            ((bmem (3 : Fin 4) 0 ⊓ (bmem (4 : Fin 5) 3 ⊓ isPairB 2 3 4).ex).ex)).all) ⊓
        (((bmem (2 : Fin 3) 0).imp
            ((bmem (3 : Fin 4) 2 ⊓ (bmem (4 : Fin 5) 1 ⊓ isPairB 4 2 3).ex).ex)).all) ⊓
        ((((((bmem (5 : Fin 7) 1).imp
            ((bmem (6 : Fin 7) 1).imp
              ((isPairB (5 : Fin 7) 2 3).imp
                ((isPairB (6 : Fin 7) 2 4).imp (beq (3 : Fin 7) 4))))).all).all).all).all).all).ex)
      ).all ↔ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_bmem, realize_beq, realize_isPairB_iff_isKuratowskiPair, and_assoc]
  rfl

private lemma realize_separationSentence_wf {M : Type u} [Language.set.Structure M]
    (n : ℕ) (φ : Language.set.BoundedFormula Empty (n + 2)) :
    (M ⊨ separationSentence n φ) ↔
      ∀ (ps : Fin n → M) (a : M), ∃ b : M, ∀ z : M,
        z ∈ₛ b ↔ z ∈ₛ a ∧ φ.Realize Empty.elim (Fin.snoc (Fin.snoc ps a) z) := by
  change @Sentence.Realize Language.set M _
    ((((bmem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
        (bmem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc ⊓
          φ.reindexBound (Fin.snoc (fun i : Fin (n + 1) ↦ i.castSucc.castSucc)
            (Fin.last (n + 2))))).all).ex).alls ↔ _
  have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hcomp : ∀ (xs : Fin (n + 1) → M) (b z : M),
      Fin.snoc (Fin.snoc xs b) z ∘
        Fin.snoc (fun i : Fin (n + 1) ↦ i.castSucc.castSucc) (Fin.last (n + 2)) =
      Fin.snoc xs z := by
    intro xs b z; funext i
    refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_bmem, BoundedFormula.realize_reindexBound, hcomp, hdef]
  constructor
  · intro h ps a
    obtain ⟨b, hb⟩ := h (Fin.snoc ps a)
    refine ⟨b, fun z ↦ ?_⟩
    simpa [Fin.snoc_last, Fin.snoc_castSucc] using hb z
  · intro h xs
    rw [← Fin.snoc_init_self xs]
    obtain ⟨b, hb⟩ := h (Fin.init xs) (xs (Fin.last n))
    refine ⟨b, fun z ↦ ?_⟩
    simpa [Fin.snoc_last, Fin.snoc_castSucc] using hb z

private lemma realize_replacementSentence_wf {M : Type u} [Language.set.Structure M]
    (n : ℕ) (ψ : Language.set.BoundedFormula Empty (n + 2)) :
    (M ⊨ replacementSentence n ψ) ↔
      ∀ (ps : Fin n → M) (a : M),
        (∀ x : M, x ∈ₛ a → ∀ y₁ y₂ : M,
          ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₁) →
          ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y₂) → y₁ = y₂) →
        ∃ b : M, ∀ y : M, y ∈ₛ b ↔
          ∃ x : M, x ∈ₛ a ∧ ψ.Realize Empty.elim (Fin.snoc (Fin.snoc ps x) y) := by
  change @Sentence.Realize Language.set M _
    (((((bmem (Fin.last (n + 1)) (Fin.last n).castSucc).imp
        (((ψ.reindexBound
            (Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
              (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 2)).castSucc)).imp
          ((ψ.reindexBound
              (Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
                (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 3)))).imp
            (beq (Fin.last (n + 2)).castSucc (Fin.last (n + 3))))).all).all).all)).imp
      ((((bmem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
          ((bmem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc ⊓
            ψ.reindexBound
              (Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
                (Fin.last (n + 3))) (Fin.last (n + 2)).castSucc)).ex)).all).ex)).alls ↔ _
  have hdef : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have hc₁ : ∀ (xs : Fin (n + 1) → M) (x y₁ y₂ : M),
      Fin.snoc (Fin.snoc (Fin.snoc xs x) y₁) y₂ ∘
        Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 2)).castSucc =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y₁ := by
    intro xs x y₁ y₂; funext i
    refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp)
      (fun k ↦ by simp [Fin.snoc_castSucc, Fin.init]) j) i
  have hc₂ : ∀ (xs : Fin (n + 1) → M) (x y₁ y₂ : M),
      Fin.snoc (Fin.snoc (Fin.snoc xs x) y₁) y₂ ∘
        Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 3)) =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y₂ := by
    intro xs x y₁ y₂; funext i
    refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp)
      (fun k ↦ by simp [Fin.snoc_castSucc, Fin.init]) j) i
  have hc₃ : ∀ (xs : Fin (n + 1) → M) (b y x : M),
      Fin.snoc (Fin.snoc (Fin.snoc xs b) y) x ∘
        Fin.snoc (Fin.snoc (fun i : Fin n ↦ i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3))) (Fin.last (n + 2)).castSucc =
      Fin.snoc (Fin.snoc (Fin.init xs) x) y := by
    intro xs b y x; funext i
    refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp)
      (fun k ↦ by simp [Fin.snoc_castSucc, Fin.init]) j) i
  rw [Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_iff, BoundedFormula.realize_inf, realize_bmem, realize_beq,
    BoundedFormula.realize_reindexBound, hc₁, hc₂, hc₃, hdef]
  constructor
  · intro h ps a huniq
    have h1 := h (Fin.snoc ps a)
    simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at h1
    exact h1 huniq
  · intro h xs huniq
    rw [← Fin.snoc_init_self xs] at huniq ⊢
    simp only [Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc] at huniq ⊢
    exact h (Fin.init xs) (xs (Fin.last n)) huniq

include hV in
private lemma wfDom_isKuratowskiPair_iff {p y z : wfDom V} :
    @IsKuratowskiPair (wfDom V) (classSetStructure V wfDomFormula.{u} (bmem 0 1)) p y z ↔
      IsKuratowskiPair p.val y.val z.val := by
  let _ := classSetStructure V wfDomFormula.{u} (bmem 0 1)
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    refine ⟨s.val, t.val, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩,
        fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
    · have hw' := isWF_mem hV (wfDom.isWF hV s) hw
      exact congrArg Subtype.val ((hs (wfDom.mk hV w hw')).mp
        ((wfDom_mem_iff (a := wfDom.mk hV w hw') (b := s)).mpr hw))
    · subst hw; exact (wfDom_mem_iff (a := y) (b := s)).mp ((hs y).mpr rfl)
    · have hw' := isWF_mem hV (wfDom.isWF hV t) hw
      rcases (ht (wfDom.mk hV w hw')).mp
          ((wfDom_mem_iff (a := wfDom.mk hV w hw') (b := t)).mpr hw) with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rcases hw with rfl | rfl
      · exact (wfDom_mem_iff (a := y) (b := t)).mp ((ht y).mpr (Or.inl rfl))
      · exact (wfDom_mem_iff (a := z) (b := t)).mp ((ht z).mpr (Or.inr rfl))
    · have hw' := isWF_mem hV (wfDom.isWF hV p) hw
      rcases (hp (wfDom.mk hV w hw')).mp
          ((wfDom_mem_iff (a := wfDom.mk hV w hw') (b := p)).mpr hw) with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rcases hw with rfl | rfl
      · exact (wfDom_mem_iff (a := s) (b := p)).mp ((hp s).mpr (Or.inl rfl))
      · exact (wfDom_mem_iff (a := t) (b := p)).mp ((hp t).mpr (Or.inr rfl))
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_wf : IsWF hV s := by
      have heq : s = singletonSet hV y.val := ext_of_model hV fun w ↦ (hs w).trans
        (setMem_singletonSet_iff hV).symm
      exact heq ▸ isWF_singletonSet hV (wfDom.isWF hV y)
    have ht_wf : IsWF hV t := by
      have heq : t = pairSet hV y.val z.val := ext_of_model hV fun w ↦ (ht w).trans
        (setMem_pairSet_iff hV).symm
      exact heq ▸ isWF_pairSet hV (wfDom.isWF hV y) (wfDom.isWF hV z)
    refine ⟨wfDom.mk hV s hs_wf, wfDom.mk hV t ht_wf, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [wfDom_mem_iff]; change w.val ∈ₛ s ↔ w = y; rw [hs, Subtype.ext_iff]
    · rw [wfDom_mem_iff]; change w.val ∈ₛ t ↔
        w = y ∨ w = z; rw [ht, Subtype.ext_iff, Subtype.ext_iff]
    · rw [wfDom_mem_iff]
      rw [hp, Subtype.ext_iff, Subtype.ext_iff]
      exact Iff.rfl

include hV in
/-- The well-founded kernel `wfDom V` equipped with `classSetStructure V wfDomFormula (bmem 0 1)`
models `zfcMinusTheory`. -/
theorem isWF_model_zfcMinusTheory :
    @Theory.Model Language.set (wfDom V) (classSetStructure V wfDomFormula.{u} (bmem 0 1))
      zfcMinusTheory := by
  let _ := classSetStructure V wfDomFormula.{u} (bmem 0 1)
  rw [Theory.model_iff]
  intro σ hσ
  have hmem_zf := hσ
  change σ ∈ ({extensionalitySentence, emptySentence, pairingSentence, unionSentence,
    powersetSentence, infinitySentence, choiceSentence} ∪
    (⋃ n : ℕ, Set.range (separationSentence n)) ∪
    (⋃ n : ℕ, Set.range (replacementSentence n))) at hmem_zf
  rcases hmem_zf with (h_base | h_sep) | h_rep
  · rcases h_base with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realize_extensionalitySentence_wf]
      intro x y hxy
      refine Subtype.ext (ext_of_model hV fun z ↦ ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩)
      · have hz := isWF_mem hV (wfDom.isWF hV x) hzx
        exact (wfDom_mem_iff (a := wfDom.mk hV z hz) (b := y)).mp
          ((hxy (wfDom.mk hV z hz)).mp
            ((wfDom_mem_iff (a := wfDom.mk hV z hz) (b := x)).mpr hzx))
      · have hz := isWF_mem hV (wfDom.isWF hV y) hzy
        exact (wfDom_mem_iff (a := wfDom.mk hV z hz) (b := x)).mp
          ((hxy (wfDom.mk hV z hz)).mpr
            ((wfDom_mem_iff (a := wfDom.mk hV z hz) (b := y)).mpr hzy))
    · rw [realize_emptySentence_wf]
      refine ⟨wfDom.mk hV (emptySet hV) (isWF_emptySet hV), fun z hz ↦ ?_⟩
      exact not_setMem_emptySet hV z.val (wfDom_mem_iff.mp hz)
    · rw [realize_pairingSentence_wf]
      intro x y
      refine ⟨wfDom.mk hV (pairSet hV x.val y.val)
          (isWF_pairSet hV (wfDom.isWF hV x) (wfDom.isWF hV y)), fun z ↦ ?_⟩
      rw [wfDom_mem_iff]
      change z.val ∈ₛ pairSet hV x.val y.val ↔ z = x ∨ z = y
      rw [setMem_pairSet_iff, Subtype.ext_iff, Subtype.ext_iff]
    · rw [realize_unionSentence_wf]
      intro x
      refine ⟨wfDom.mk hV (sUnionSet hV x.val) (isWF_sUnionSet hV (wfDom.isWF hV x)), fun z ↦ ?_⟩
      rw [wfDom_mem_iff]
      change z.val ∈ₛ sUnionSet hV x.val ↔ ∃ y : wfDom V, y ∈ₛ x ∧ z ∈ₛ y
      simp only [wfDom_mem_iff]
      rw [setMem_sUnionSet_iff]
      exact ⟨fun ⟨y, hyx, hzy⟩ ↦
          ⟨wfDom.mk hV y (isWF_mem hV (wfDom.isWF hV x) hyx), hyx, hzy⟩,
        fun ⟨y, hyx, hzy⟩ ↦ ⟨y.val, hyx, hzy⟩⟩
    · rw [realize_powersetSentence_wf]
      intro x
      refine ⟨wfDom.mk hV (powersetSet hV x.val) (isWF_powersetSet hV
          (wfDom.isWF hV x)), fun z ↦ ?_⟩
      rw [wfDom_mem_iff]
      change z.val ∈ₛ powersetSet hV x.val ↔ ∀ w : wfDom V, w ∈ₛ z → w ∈ₛ x
      simp only [wfDom_mem_iff]
      rw [setMem_powersetSet_iff]
      exact ⟨fun h w hw ↦ h w.val hw,
        fun h w hw ↦ h (wfDom.mk hV w (isWF_mem hV (wfDom.isWF hV z) hw)) hw⟩
    · rw [realize_infinitySentence_wf]
      refine ⟨wfDom.mk hV (omegaSet hV) (isWF_omegaSet hV),
        ⟨wfDom.mk hV (emptySet hV) (isWF_emptySet hV),
          wfDom_mem_iff.mpr (emptySet_mem_omegaSet hV),
          fun z hz ↦ not_setMem_emptySet hV z.val (wfDom_mem_iff.mp hz)⟩,
        fun x hx ↦ ?_⟩
      refine ⟨wfDom.mk hV (succSet hV x.val) (isWF_succSet hV (wfDom.isWF hV x)),
        wfDom_mem_iff.mpr (succSet_mem_omegaSet hV (wfDom_mem_iff.mp hx)), fun z ↦ ?_⟩
      rw [wfDom_mem_iff]
      change z.val ∈ₛ succSet hV x.val ↔ z ∈ₛ x ∨ z = x
      rw [wfDom_mem_iff, setMem_succSet_iff, Subtype.ext_iff]
    · rw [realize_choiceSentence_wf]
      intro x hx
      obtain ⟨f, hf1, hf2, hf3⟩ := exists_choice_of_model hV x.val fun y hyx ↦
        let ⟨z, hzy⟩ := hx (wfDom.mk hV y (isWF_mem hV (wfDom.isWF hV x) hyx))
          (wfDom_mem_iff.mpr hyx)
        ⟨z.val, wfDom_mem_iff.mp hzy⟩
      have hf_wf : IsWF hV f := by
        refine isWF_of_subset_isWF hV fun p hp ↦ ?_
        obtain ⟨y, hyx, z, hzy, hpair⟩ := hf1 p hp
        have hy_wf := isWF_mem hV (wfDom.isWF hV x) hyx
        have hz_wf := isWF_mem hV hy_wf hzy
        have heq : p = kuratowskiPair hV y z := (isKuratowskiPair_iff_eq hV).mp hpair
        exact heq ▸ isWF_kuratowskiPair hV hy_wf hz_wf
      refine ⟨wfDom.mk hV f hf_wf, fun p hp ↦ ?_, fun y hyx ↦ ?_,
          fun y z₁ z₂ p₁ p₂ hp₁ hp₂ h1 h2 ↦ ?_⟩
      · obtain ⟨y, hyx, z, hzy, hpair⟩ := hf1 p.val (wfDom_mem_iff.mp hp)
        have hy_wf := isWF_mem hV (wfDom.isWF hV x) hyx
        have hz_wf := isWF_mem hV hy_wf hzy
        exact ⟨wfDom.mk hV y hy_wf, wfDom_mem_iff.mpr hyx, wfDom.mk hV z hz_wf,
          wfDom_mem_iff.mpr hzy, (wfDom_isKuratowskiPair_iff hV).mpr hpair⟩
      · obtain ⟨z, hzy, p, hpf, hpair⟩ := hf2 y.val (wfDom_mem_iff.mp hyx)
        have hz_wf := isWF_mem hV (wfDom.isWF hV y) hzy
        have hp_wf := isWF_mem hV hf_wf hpf
        exact ⟨wfDom.mk hV z hz_wf, wfDom_mem_iff.mpr hzy, wfDom.mk hV p hp_wf,
          wfDom_mem_iff.mpr hpf, (wfDom_isKuratowskiPair_iff hV).mpr hpair⟩
      · exact Subtype.ext (hf3 y.val z₁.val z₂.val p₁.val p₂.val (wfDom_mem_iff.mp hp₁)
          (wfDom_mem_iff.mp hp₂)
          ((wfDom_isKuratowskiPair_iff hV).mp h1) ((wfDom_isKuratowskiPair_iff hV).mp h2))
  · obtain ⟨_, ⟨n, rfl⟩, φ, rfl⟩ := h_sep
    rw [realize_separationSentence_wf]
    intro ps a
    let ψ : Language.set.BoundedFormula Empty (n + 2) :=
      BoundedFormula.relativizeSet wfDomFormula.{u} (bmem 0 1) φ
    let b := sepFormulaSet hV ψ (fun i ↦ (ps i).val) a.val
    refine ⟨wfDom.mk hV b (isWF_sepFormulaSet hV ψ _ (wfDom.isWF hV a)), fun z ↦ ?_⟩
    simp only [wfDom_mem_iff]
    change z.val ∈ₛ b ↔ _
    rw [setMem_sepFormulaSet_iff]
    refine and_congr_right fun _ ↦ ?_
    have hvec : Fin.snoc (Fin.snoc (fun i ↦ (ps i).val) a.val) z.val =
        Subtype.val ∘ Fin.snoc (Fin.snoc ps a) z := by
      funext i
      refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp [Fin.snoc_castSucc])
        (fun k ↦ by simp [Fin.snoc_castSucc]) j) i
    rw [hvec]
    exact BoundedFormula.realize_relativizeSet wfDomFormula.{u} (bmem 0 1) φ Empty.elim
      (Fin.snoc (Fin.snoc ps a) z)
  · obtain ⟨_, ⟨n, rfl⟩, ψ, rfl⟩ := h_rep
    rw [realize_replacementSentence_wf]
    intro ps a huniq
    let ψ' : Language.set.BoundedFormula Empty (n + 2) :=
      BoundedFormula.plug1 wfDomFormula.{u} (Fin.last (n + 1)) ⊓
        BoundedFormula.relativizeSet wfDomFormula.{u} (bmem 0 1) ψ
    have hψ'_iff : ∀ (x y : V) (hx : x ∈ₛ a.val),
        (ψ'.Realize Empty.elim (Fin.snoc (Fin.snoc (fun i ↦ (ps i).val) x) y) ↔
          ∃ hy : (wfDomFormula.{u}).Realize Empty.elim ![y],
            @BoundedFormula.Realize Language.set (wfDom V)
              (classSetStructure V wfDomFormula.{u} (bmem 0 1)) _ (n + 2) ψ Empty.elim
              (Fin.snoc (Fin.snoc ps (wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx)))
                ⟨y, hy⟩)) := by
      intro x y hx
      have hvec : ∀ hy : (wfDomFormula.{u}).Realize Empty.elim ![y],
          Fin.snoc (Fin.snoc (fun i ↦ (ps i).val) x) y =
            Subtype.val ∘ Fin.snoc (Fin.snoc ps
              (wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx))) ⟨y, hy⟩ := by
        intro hy; funext i
        refine Fin.lastCases (by simp) (fun j ↦ Fin.lastCases
          (by simp [Fin.snoc_castSucc]; rfl) (fun k ↦ by simp [Fin.snoc_castSucc]) j) i
      simp only [ψ', BoundedFormula.realize_inf, BoundedFormula.realize_plug1, Fin.snoc_last]
      constructor
      · rintro ⟨hy, hrel⟩
        refine ⟨hy, (BoundedFormula.realize_relativizeSet wfDomFormula.{u} (bmem 0 1) ψ Empty.elim
          (Fin.snoc (Fin.snoc ps (wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx)))
            ⟨y, hy⟩)).mp ?_⟩
        rwa [← hvec hy]
      · rintro ⟨hy, hrel⟩
        refine ⟨hy, ?_⟩
        rw [hvec hy]
        exact (BoundedFormula.realize_relativizeSet wfDomFormula.{u} (bmem 0 1) ψ Empty.elim
          (Fin.snoc (Fin.snoc ps (wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx)))
            ⟨y, hy⟩)).mpr hrel
    have huniq' : ∀ x : V, x ∈ₛ a.val → ∀ y₁ y₂ : V,
        ψ'.Realize Empty.elim (Fin.snoc (Fin.snoc (fun i ↦ (ps i).val) x) y₁) →
        ψ'.Realize Empty.elim (Fin.snoc (Fin.snoc (fun i ↦ (ps i).val) x) y₂) → y₁ = y₂ := by
      intro x hx y₁ y₂ h1 h2
      obtain ⟨hy₁, hr₁⟩ := (hψ'_iff x y₁ hx).mp h1
      obtain ⟨hy₂, hr₂⟩ := (hψ'_iff x y₂ hx).mp h2
      exact congrArg Subtype.val
        (huniq (wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx)) (wfDom_mem_iff.mpr hx)
          ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hr₁ hr₂)
    let b := imageFormulaSet hV ψ' (fun i ↦ (ps i).val) a.val huniq'
    have hb_wf : IsWF hV b := by
      refine isWF_of_subset_isWF hV fun y hyb ↦ ?_
      obtain ⟨x, hx, hxy⟩ := (setMem_imageFormulaSet_iff (hV := hV)).mp hyb
      obtain ⟨hy, _⟩ := (hψ'_iff x y hx).mp hxy
      exact (realize_wfDomFormula_iff hV y).mp hy
    refine ⟨wfDom.mk hV b hb_wf, fun y ↦ ?_⟩
    rw [wfDom_mem_iff]
    change y.val ∈ₛ b ↔ _
    rw [setMem_imageFormulaSet_iff]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨hy', hrel⟩ := (hψ'_iff x y.val hx).mp hxy
      have heq : (⟨y.val, hy'⟩ : wfDom V) = y := Subtype.ext rfl
      exact ⟨wfDom.mk hV x (isWF_mem hV (wfDom.isWF hV a) hx), wfDom_mem_iff.mpr hx, heq ▸ hrel⟩
    · rintro ⟨x, hx, hrel⟩
      have hx' := wfDom_mem_iff.mp hx
      refine ⟨x.val, hx', (hψ'_iff x.val y.val hx').mpr ⟨y.property, ?_⟩⟩
      have heq : wfDom.mk hV x.val (isWF_mem hV (wfDom.isWF hV a) hx') = x := Subtype.ext rfl
      rwa [heq]

include hV in
/-- The well-founded kernel `wfDom V` equipped with `classSetStructure V wfDomFormula (bmem 0 1)`
satisfies the Axiom of Foundation `foundationSentence`. -/
theorem isWF_model_foundationSentence :
    @Sentence.Realize Language.set (wfDom V) (classSetStructure V wfDomFormula.{u} (bmem 0 1))
      foundationSentence := by
  let _ := classSetStructure V wfDomFormula.{u} (bmem 0 1)
  rw [realize_foundationSentence_iff]
  intro x ⟨y, hyx⟩
  obtain ⟨m, hmx, hmin⟩ := isWF_foundation hV (wfDom.isWF hV x) ⟨y.val, wfDom_mem_iff.mp hyx⟩
  exact ⟨wfDom.mk hV m (isWF_mem hV (wfDom.isWF hV x) hmx), wfDom_mem_iff.mpr hmx,
    fun z hzm hzx ↦ hmin z.val (wfDom_mem_iff.mp hzm) (wfDom_mem_iff.mp hzx)⟩

end WFModel

/-! ### 4. Concrete `ZFSet` witnesses -/

section ZFSetWitnesses

/-- Concrete `ZFSet` witnesses for cumulative stages, `IsWF`, and `wfRank` on
`ZFSet.model_zfcMinusTheory`. -/
theorem zfset_wf_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    wfStage hZF ∅ = (∅ : ZFSet.{u}) ∧
      wfStage hZF (succSet hZF ∅) = ({∅} : ZFSet.{u}) ∧
      wfStage hZF (succSet hZF ∅) ≠ wfStage hZF ∅ ∧
      IsWF hZF (∅ : ZFSet.{u}) ∧ IsWF hZF (omegaSet hZF) ∧
      wfRank hZF (∅ : ZFSet.{u}) = ∅ ∧
      wfRank hZF ({∅} : ZFSet.{u}) = succSet hZF ∅ := by
  intro hZF
  have he : emptySet hZF = (∅ : ZFSet.{u}) :=
    ext_of_model hZF fun z ↦
      ⟨fun hz ↦ (not_setMem_emptySet hZF z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  have hs0 : wfStage hZF ∅ = (∅ : ZFSet.{u}) := by
    simpa [he] using wfStage_zero hZF
  have hord0 : IsOrdinal (∅ : ZFSet.{u}) := he ▸ isOrdinal_emptySet hZF
  have hs1 : wfStage hZF (succSet hZF ∅) = ({∅} : ZFSet.{u}) := by
    rw [wfStage_succ hZF hord0, hs0]
    refine ext_of_model hZF fun z ↦ ?_
    rw [setMem_powersetSet_iff]
    change (∀ w : ZFSet.{u}, w ∈ z → w ∈ (∅ : ZFSet.{u})) ↔ z ∈ ({∅} : ZFSet.{u})
    rw [ZFSet.mem_singleton]
    exact ⟨fun h ↦ ZFSet.ext fun w ↦
        ⟨fun hw ↦ (ZFSet.notMem_empty w (h w hw)).elim, fun hw ↦ (ZFSet.notMem_empty w hw).elim⟩,
      fun hz w hw ↦ (ZFSet.notMem_empty w (hz ▸ hw)).elim⟩
  have hne : wfStage hZF (succSet hZF ∅) ≠ wfStage hZF ∅ := by
    intro heq
    have hm : (∅ : ZFSet.{u}) ∈ wfStage hZF (succSet hZF ∅) := by
      rw [hs1]; exact ZFSet.mem_singleton.mpr rfl
    rw [heq, hs0] at hm
    exact ZFSet.notMem_empty ∅ hm
  have hwf0 : IsWF hZF (∅ : ZFSet.{u}) := he ▸ isWF_emptySet hZF
  have hwf_om : IsWF hZF (omegaSet hZF) := isWF_omegaSet hZF
  have hrk0 : wfRank hZF (∅ : ZFSet.{u}) = ∅ := by
    have hle := (mem_wfStage_succ_iff_wfRank_le hZF hwf0 hord0).mp (by
      rw [hs1]; exact ZFSet.mem_singleton.mpr rfl)
    rcases hle with hlt | heq
    · exact (ZFSet.notMem_empty _ hlt).elim
    · exact heq
  have hrk1 : wfRank hZF ({∅} : ZFSet.{u}) = succSet hZF ∅ := by
    have hsing : singletonSet hZF (emptySet hZF) = ({∅} : ZFSet.{u}) := ext_of_model hZF fun z ↦ by
      rw [setMem_singletonSet_iff, he]; exact (ZFSet.mem_singleton).symm
    have hwf1 : IsWF hZF ({∅} : ZFSet.{u}) := hsing ▸ isWF_singletonSet hZF (isWF_emptySet hZF)
    have hlt0 : wfRank hZF (∅ : ZFSet.{u}) ∈ₛ wfRank hZF ({∅} : ZFSet.{u}) :=
      wfRank_lt_of_mem hZF hwf1 (ZFSet.mem_singleton.mpr rfl)
    rw [hrk0] at hlt0
    have hle := (mem_wfStage_succ_iff_wfRank_le hZF hwf1 (isOrdinal_succSet hZF hord0)).mp (by
      rw [wfStage_succ hZF (isOrdinal_succSet hZF hord0), setMem_powersetSet_iff, hs1]
      intro w hw; exact hw)
    rcases hle with hlt1 | heq
    · have hmem : wfRank hZF ({∅} : ZFSet.{u}) ∈ₛ succSet hZF ∅ := hlt1
      rcases (setMem_succSet_iff hZF).mp hmem with h0 | h0
      · exact (ZFSet.notMem_empty _ h0).elim
      · rw [h0] at hlt0; exact (ZFSet.notMem_empty _ hlt0).elim
    · exact heq
  exact ⟨hs0, hs1, hne, hwf0, hwf_om, hrk0, hrk1⟩

/-- Concrete `ZFSet` sanity check for `epsRel`, `isStrictWellOrder_epsRel`, and
`ordinal_collapse` on `{∅, {∅}}`. -/
theorem zfset_ordinal_collapse_witness :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let a : ZFSet.{u} := {∅, {∅}}
    IsOrdinal a ∧ IsStrictWellOrder hZF (epsRel hZF a) a ∧
      ∃ α f : ZFSet.{u}, IsOrdinal α ∧ IsOrderIso hZF f a (epsRel hZF a) α (epsRel hZF α) := by
  intro hZF a
  have he : emptySet hZF = (∅ : ZFSet.{u}) :=
    ext_of_model hZF fun z ↦
      ⟨fun hz ↦ (not_setMem_emptySet hZF z hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
  have hs0 : succSet hZF (emptySet hZF) = ({∅} : ZFSet.{u}) := by
    refine ext_of_model hZF fun z ↦ ?_
    rw [setMem_succSet_iff, he]
    change z ∈ (∅ : ZFSet.{u}) ∨ z = ∅ ↔ z ∈ ({∅} : ZFSet.{u})
    rw [ZFSet.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun hz ↦ (ZFSet.notMem_empty z hz).elim) id, fun hz ↦ Or.inr hz⟩
  have hs1 : succSet hZF (succSet hZF (emptySet hZF)) = a := by
    refine ext_of_model hZF fun z ↦ ?_
    rw [setMem_succSet_iff, hs0]
    change z ∈ ({∅} : ZFSet.{u}) ∨ z = {∅} ↔ z ∈ ({∅, {∅}} : ZFSet.{u})
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.mem_singleton]
  have hord : IsOrdinal a :=
    hs1 ▸ isOrdinal_succSet hZF (isOrdinal_succSet hZF (isOrdinal_emptySet hZF))
  have hwo : IsStrictWellOrder hZF (epsRel hZF a) a := isStrictWellOrder_epsRel hZF hord
  obtain ⟨α, f, hα, hf, -⟩ := ordinal_collapse hZF hwo
  exact ⟨hord, hwo, α, f, hα, hf⟩

end ZFSetWitnesses

end FirstOrder.Language
