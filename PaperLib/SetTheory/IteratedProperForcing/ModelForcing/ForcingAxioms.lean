module

public import PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic

/-!
# Internal Chain Conditions and Relativized Forcing Axioms

Internal chain conditions and relativized forcing axioms (under standard Lean axioms) inside a
transitive
class `M`, built on `PaperLib.SetTheory.IteratedProperForcing.ModelForcing.Basic`:

1. **Internal dense subsets, filters, and chain conditions**:
   `ZFClass.IsModelDenseSubset`, `ZFClass.IsModelFilterIn`, `ZFClass.HasModelChainCondition`, and
   `ZFClass.HasModelCCC`, together with base-case and sharpness witnesses (in Lean with standard
   axioms) (`ZFClass.hasModelChainCondition_trivial`, `ZFClass.not_hasModelChainCondition_zero`).
2. **Internal properness and stationary preservation**:
   `ZFClass.IsModelProper` with positive non-vacuity bridges
   (`ZFClass.isModelProper_univ_of_isModelCountable`, `ZFClass.nontrivial_isModelProper_univ`),
   and `ZFClass.IsModelPreservesStationaryOmegaOne`.
3. **Relativized forcing axioms and Suslin's Hypothesis**:
   `ZFClass.SatisfiesModelForcingAxiomOn`, `ZFClass.SatisfiesModelMA`, `ZFClass.SatisfiesModelPFA`,
   `ZFClass.SatisfiesModelMM`, and `ZFClass.SatisfiesModelSuslinHypothesis`.

## Main declarations

- `ZFClass.IsModelDenseSubset`, `ZFClass.IsModelFilterIn`, `ZFClass.HasModelChainCondition`,
  `ZFClass.HasModelCCC`, `ZFClass.hasModelChainCondition_trivial`,
  `ZFClass.not_hasModelChainCondition_zero`.
- `ZFClass.IsModelProper`, `ZFClass.isModelProper_univ_of_isModelCountable`,
  `ZFClass.nontrivial_isModelProper_univ`, `ZFClass.IsModelPreservesStationaryOmegaOne`.
- `ZFClass.SatisfiesModelForcingAxiomOn`, `ZFClass.SatisfiesModelMA`, `ZFClass.SatisfiesModelPFA`,
  `ZFClass.SatisfiesModelMM`, `ZFClass.SatisfiesModelSuslinHypothesis`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

/-! ### Internal Chain Conditions and Relativized Forcing Axioms -/

section InternalForcingAxioms

/-- `IsModelDenseSubset pSet leSet D` asserts that `D ⊆ pSet` is downward dense in
`(pSet, leSet)`. -/
def IsModelDenseSubset (pSet leSet D : ZFSet.{u}) : Prop :=
  D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet

theorem isModelDenseSubset_def (pSet leSet D : ZFSet.{u}) :
    IsModelDenseSubset pSet leSet D = (D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet) :=
  rfl

@[simp, grind =]
theorem isModelDenseSubset_iff {pSet leSet D : ZFSet.{u}} :
    IsModelDenseSubset pSet leSet D ↔ D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet :=
  Iff.rfl

/-- `IsModelFilterIn pSet leSet one G` asserts that the set `G : ZFSet` is a filter in
`(pSet, leSet, one)`. -/
def IsModelFilterIn (pSet leSet one G : ZFSet.{u}) : Prop :=
  G ⊆ pSet ∧ one ∈ G ∧
  (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
  ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet

theorem isModelFilterIn_def (pSet leSet one G : ZFSet.{u}) :
    IsModelFilterIn pSet leSet one G =
      (G ⊆ pSet ∧ one ∈ G ∧
        (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
        ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) := rfl

@[simp, grind =]
theorem isModelFilterIn_iff {pSet leSet one G : ZFSet.{u}} :
    IsModelFilterIn pSet leSet one G ↔
      G ⊆ pSet ∧ one ∈ G ∧
      (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
      ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet := Iff.rfl

/-- `M.HasModelChainCondition pSet leSet one κ` asserts that `(pSet, leSet, one) ∈ M` satisfies
the `κ`-chain condition inside `M`: every antichain `A ∈ M` of `pSet` injects in `M` into some
ordinal `α < κ`. -/
def HasModelChainCondition (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (κ : Ordinal.{u}) :
    Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧
  pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
  M.IsInnerModelCardinal κ ∧
  ∀ A ∈ M, A ⊆ pSet →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) →
    ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection A α.toZFSet f

theorem hasModelChainCondition_def (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u})
    (κ : Ordinal.{u}) :
    M.HasModelChainCondition pSet leSet one κ =
      (ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        M.IsInnerModelCardinal κ ∧
        ∀ A ∈ M, A ⊆ pSet →
          (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
            ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) →
          ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection A α.toZFSet f) := rfl

@[simp, grind =]
theorem hasModelChainCondition_iff {M : ZFClass.{u}} {pSet leSet one : ZFSet.{u}}
    {κ : Ordinal.{u}} :
    M.HasModelChainCondition pSet leSet one κ ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
      M.IsInnerModelCardinal κ ∧
      ∀ A ∈ M, A ⊆ pSet →
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
          ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) →
        ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection A α.toZFSet f := Iff.rfl

/-- Internal countable chain condition (`M`-ccc): `M.HasModelChainCondition pSet leSet one
M.modelOmegaOne`. -/
def HasModelCCC (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) : Prop :=
  M.HasModelChainCondition pSet leSet one M.modelOmegaOne

theorem hasModelCCC_def (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) :
    M.HasModelCCC pSet leSet one = M.HasModelChainCondition pSet leSet one M.modelOmegaOne := rfl

@[simp, grind =]
theorem hasModelCCC_iff {M : ZFClass.{u}} {pSet leSet one : ZFSet.{u}} :
    M.HasModelCCC pSet leSet one ↔ M.HasModelChainCondition pSet leSet one M.modelOmegaOne :=
  Iff.rfl

/-- Base case (under standard Lean axioms): the trivial forcing poset satisfies
`HasModelChainCondition` in `Set.univ`
for every cardinal `κ ≥ 2` (in particular for `ω₁`). -/
theorem hasModelChainCondition_trivial {κ : Ordinal.{u}} (h2 : (2 : Ordinal.{u}) ≤ κ)
    (hκ : IsInnerModelCardinal (Set.univ : ZFClass.{u}) κ) :
    HasModelChainCondition (Set.univ : ZFClass.{u}) ({∅} : ZFSet.{u}) {ZFSet.pair ∅ ∅} ∅ κ := by
  refine ⟨ZFSet.isZFForcingPoset_trivial, trivial, trivial, trivial, hκ, fun A _ hAsub _ ↦ ?_⟩
  refine ⟨1, (by norm_num : (1 : Ordinal.{u}) < 2).trans_le h2, ?_⟩
  by_cases h0 : (∅ : ZFSet.{u}) ∈ A
  · have hAeq : A = {∅} := ZFSet.ext fun z ↦
      ⟨fun hz ↦ hAsub hz, fun hz ↦ ZFSet.mem_singleton.mp hz ▸ h0⟩
    have h1eq : (1 : Ordinal.{u}).toZFSet = {∅} := by
      rw [show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm, Ordinal.toZFSet_add_one,
        Ordinal.toZFSet_zero]
      ext z; simp
    refine ⟨{ZFSet.pair ∅ ∅}, trivial, ?_⟩
    rw [hAeq, h1eq]
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ _ _ ↦
      (ZFSet.mem_singleton.mp ha₁).trans (ZFSet.mem_singleton.mp ha₂).symm⟩
    · rw [ZFSet.mem_singleton.mp hp]
      exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mpr rfl⟩
    · rw [ZFSet.mem_singleton.mp ha]
      exact ⟨∅, ZFSet.mem_singleton.mpr rfl, fun c hc ↦
        (ZFSet.pair_injective (ZFSet.mem_singleton.mp hc)).2⟩
  · have hAeq : A = ∅ := ZFSet.ext fun z ↦
      ⟨fun hz ↦ (h0 (ZFSet.mem_singleton.mp (hAsub hz) ▸ hz)).elim,
       fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    exact ⟨∅, trivial, hAeq ▸ ZFSet.isZFInjection_empty _⟩

/-- Sharpness witness: no forcing poset satisfies the `0`-chain condition in any class `M`. -/
theorem not_hasModelChainCondition_zero (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) :
    ¬ M.HasModelChainCondition pSet leSet one 0 := by
  intro ⟨_, _, _, _, h0card, hcc⟩
  have hemp : (∅ : ZFSet.{u}) ∈ M := Ordinal.toZFSet_zero ▸ h0card.1
  obtain ⟨α, hα0, _⟩ := hcc ∅ hemp (ZFSet.empty_subset _) (fun _ h ↦ (ZFSet.notMem_empty _ h).elim)
  exact not_lt_of_ge (zero_le (a := α)) hα0

/-- Internal properness in `M`: for every transitive set `H ∈ M` containing `pSet, leSet, one`,
there exists a club family `C ∈ M` of `M`-countable subsets of `H` (cofinal in `[H]^ω` and closed
under ascending `ω`-chains inside `M`) such that every `X ∈ C` and `p ∈ X ∩ pSet` admit an
`(X, P)`-generic extension `q ≤ p` meeting every dense `D ∈ X`. -/
def IsModelProper (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
  ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
    ∃ C ∈ M,
      (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
      (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
      (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
        (∀ m n : ℕ, m ≤ n → ∀ X Y,
          ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
          ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
        H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
          ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
      ∀ X ∈ C, ∀ p ∈ X, p ∈ pSet →
        ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
          ∀ D ∈ X, IsModelDenseSubset pSet leSet D →
            ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
              ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet

theorem isModelProper_def (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) :
    M.IsModelProper pSet leSet one =
      (ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
          ∃ C ∈ M,
            (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
            (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
            (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
              (∀ m n : ℕ, m ≤ n → ∀ X Y,
                ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
                ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
              H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
                ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
            ∀ X ∈ C, ∀ p ∈ X, p ∈ pSet →
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∀ D ∈ X, IsModelDenseSubset pSet leSet D →
                  ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                    ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet,
                      ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet) := rfl

@[grind =]
theorem isModelProper_iff {M : ZFClass.{u}} {pSet leSet one : ZFSet.{u}} :
    M.IsModelProper pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        ∀ H ∈ M, H.IsTransitive → pSet ∈ H → leSet ∈ H → one ∈ H →
          ∃ C ∈ M,
            (∀ X ∈ C, X ⊆ H ∧ M.IsModelCountable X) ∧
            (∀ Y ∈ M, Y ⊆ H → M.IsModelCountable Y → ∃ X ∈ C, Y ⊆ X) ∧
            (∀ f ∈ M, ZFSet.IsFunc Ordinal.omega0.toZFSet C f →
              (∀ m n : ℕ, m ≤ n → ∀ X Y,
                ZFSet.pair (m : Ordinal.{u}).toZFSet X ∈ f →
                ZFSet.pair (n : Ordinal.{u}).toZFSet Y ∈ f → X ⊆ Y) →
              H.sep (fun z ↦ ∃ n : ℕ, ∃ X,
                ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X) ∈ C) ∧
            ∀ X ∈ C, ∀ p ∈ X, p ∈ pSet →
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∀ D ∈ X, IsModelDenseSubset pSet leSet D →
                  ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                    ∃ d ∈ D, d ∈ X ∧ ∃ s ∈ pSet,
                      ZFSet.pair s r ∈ leSet ∧ ZFSet.pair s d ∈ leSet := Iff.rfl

/-- Positive non-vacuity bridge (under standard Lean axioms): every countable forcing poset is
internally proper over
`Set.univ`. -/
theorem isModelProper_univ_of_isModelCountable {pSet leSet one : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hcnt : IsModelCountable (Set.univ : ZFClass.{u}) pSet) :
    IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one := by
  classical
  refine ⟨hP, trivial, trivial, trivial, fun H _ hHtr hpH _ _ ↦ ?_⟩
  have hpSubH : pSet ⊆ H := fun _ hz ↦ hHtr pSet hpH hz
  let C : ZFSet.{u} :=
    H.powerset.sep fun X ↦ IsModelCountable (Set.univ : ZFClass.{u}) X ∧ pSet ⊆ X
  have hmemC : ∀ X : ZFSet.{u}, X ∈ C ↔
      X ⊆ H ∧ IsModelCountable (Set.univ : ZFClass.{u}) X ∧ pSet ⊆ X := by
    intro X
    simp [C, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨C, trivial, fun X hX ↦ ⟨(hmemC X).mp hX |>.1, (hmemC X).mp hX |>.2.1⟩,
    fun Y _ hYH hYcnt ↦ ?_, fun f _ hf _ ↦ ?_, fun X hX p hpX hpp ↦ ?_⟩
  · refine ⟨Y ∪ pSet, (hmemC _).mpr ⟨fun z hz ↦ ?_, ?_, fun z hz ↦ ZFSet.mem_union.mpr (.inr hz)⟩,
      fun z hz ↦ ZFSet.mem_union.mpr (.inl hz)⟩
    · rcases ZFSet.mem_union.mp hz with hY | hP'
      · exact hYH hY
      · exact hpSubH hP'
    · rw [isModelCountable_univ_iff] at hYcnt hcnt ⊢
      have hcard : (Y ∪ pSet).card ≤ Y.card + pSet.card := by
        rw [← Cardinal.lift_le.{u + 1}, Cardinal.lift_add, ← ZFSet.cardinalMk_coe_sort,
          ← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
        have hsum : Cardinal.mk (↥Y ⊕ ↥pSet) = Cardinal.mk (↥Y) + Cardinal.mk (↥pSet) := by
          simp
        rw [← hsum]
        let fsum : ↥(Y ∪ pSet) → ↥Y ⊕ ↥pSet := fun z ↦
          if hz : z.val ∈ Y then Sum.inl ⟨z.val, hz⟩
          else Sum.inr ⟨z.val, (ZFSet.mem_union.mp z.property).resolve_left hz⟩
        refine Cardinal.mk_le_of_injective (f := fsum) fun a b hab ↦ ?_
        by_cases ha : a.val ∈ Y <;> by_cases hb : b.val ∈ Y
        · simp only [fsum, ha, hb, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hab
          exact Subtype.ext hab
        · simp [fsum, ha, hb] at hab
        · simp [fsum, ha, hb] at hab
        · simp only [fsum, ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hab
          exact Subtype.ext hab
      exact hcard.trans ((add_le_add hYcnt hcnt).trans (by simp))
  · let U : ZFSet.{u} :=
      H.sep fun z ↦ ∃ n : ℕ, ∃ X, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f ∧ z ∈ X
    have hUsub : U ⊆ H := ZFSet.sep_subset
    have hXex : ∀ n : ℕ, ∃ X ∈ C, ZFSet.pair (n : Ordinal.{u}).toZFSet X ∈ f := fun n ↦ by
      obtain ⟨X, hpX, _⟩ := hf.2 (n : Ordinal.{u}).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
      exact ⟨X, (ZFSet.pair_mem_prod.mp (hf.1 hpX)).2, hpX⟩
    have hpSubU : pSet ⊆ U := by
      obtain ⟨X₀, hX₀C, hpair₀⟩ := hXex 0
      intro z hz
      exact ZFSet.mem_sep.mpr ⟨hpSubH hz, 0, X₀, hpair₀, ((hmemC X₀).mp hX₀C).2.2 hz⟩
    have hUcnt : IsModelCountable (Set.univ : ZFClass.{u}) U := by
      rw [isModelCountable_univ_iff]
      let Xf : ℕ → ZFSet.{u} := fun n ↦ Classical.choose (hXex n)
      have hXfC : ∀ n : ℕ, Xf n ∈ C := fun n ↦ (Classical.choose_spec (hXex n)).1
      have hXfp : ∀ n : ℕ, ZFSet.pair (n : Ordinal.{u}).toZFSet (Xf n) ∈ f :=
        fun n ↦ (Classical.choose_spec (hXex n)).2
      have hUmem : ∀ z : U, ∃ n : ℕ, z.val ∈ Xf n := fun z ↦ by
        obtain ⟨_, n, X, hpair, hzX⟩ := ZFSet.mem_sep.mp z.property
        obtain ⟨Y, _, huniq⟩ := hf.2 (n : Ordinal.{u}).toZFSet
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
        have hEq : X = Xf n := (huniq X hpair).trans (huniq (Xf n) (hXfp n)).symm
        exact ⟨n, hEq ▸ hzX⟩
      have hcard_le : Cardinal.mk U ≤ Cardinal.mk (Σ n : ℕ, Xf n) := by
        refine Cardinal.mk_le_of_injective
          (f := fun z : U ↦ ⟨Classical.choose (hUmem z), ⟨z.val, Classical.choose_spec (hUmem z)⟩⟩)
          fun a b hab ↦ ?_
        exact Subtype.ext (congrArg (fun p : Σ n : ℕ, Xf n ↦ p.2.val) hab)
      have hsum_le : Cardinal.mk (Σ n : ℕ, Xf n) ≤ Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u}) := by
        rw [Cardinal.mk_sigma]
        calc Cardinal.sum (fun n : ℕ ↦ Cardinal.mk (Xf n))
            ≤ Cardinal.sum (fun _ : ℕ ↦ Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u})) := by
              refine Cardinal.sum_le_sum _ _ fun n ↦ ?_
              rw [ZFSet.cardinalMk_coe_sort]
              exact Cardinal.lift_le.mpr
                (isModelCountable_univ_iff.mp ((hmemC (Xf n)).mp (hXfC n)).2.1)
          _ = Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u}) := by
              rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0]
              simp
      rw [← Cardinal.lift_le.{u + 1}, ← ZFSet.cardinalMk_coe_sort]
      exact hcard_le.trans hsum_le
    exact (hmemC U).mpr ⟨hUsub, hUcnt, hpSubU⟩
  · refine ⟨p, hpp, hP.2.2.1 p hpp, fun D _ hD r hr _ ↦ ?_⟩
    obtain ⟨d, hdD, hdr⟩ := hD.2 r hr
    have hdp : d ∈ pSet := hD.1 hdD
    exact ⟨d, hdD, ((hmemC X).mp hX).2.2 hdp, d, hdp, hdr, hP.2.2.1 d hdp⟩

/-- Concrete nontrivial positive witness for `IsModelProper` over `Set.univ`: the two-element
forcing chain `({∅, {∅}}, ≤, {∅})` is nontrivial and internally proper. -/
theorem nontrivial_isModelProper_univ :
    ∃ pSet leSet one : ZFSet.{u},
      (∃ a ∈ pSet, ∃ b ∈ pSet, a ≠ b) ∧
      IsModelProper (Set.univ : ZFClass.{u}) pSet leSet one := by
  classical
  let one : ZFSet.{u} := {∅}
  let pSet : ZFSet.{u} := insert (∅ : ZFSet.{u}) {one}
  let leSet : ZFSet.{u} :=
    insert (ZFSet.pair (∅ : ZFSet.{u}) ∅)
      (insert (ZFSet.pair (∅ : ZFSet.{u}) one) {ZFSet.pair one one})
  have hp0 : (∅ : ZFSet.{u}) ∈ pSet := ZFSet.mem_insert_iff.mpr (.inl rfl)
  have hp1 : one ∈ pSet := ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))
  have h01 : (∅ : ZFSet.{u}) ≠ one := fun h ↦ by
    have hmem : (∅ : ZFSet.{u}) ∈ one := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hmem
    exact ZFSet.notMem_empty ∅ hmem
  have hP : ZFSet.IsZFForcingPoset pSet leSet one := by
    refine ⟨hp1, fun z hz ↦ ?_, fun x hx ↦ ?_, fun x hx y hy z hz hxy hyz ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [leSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ZFSet.pair_mem_prod.mpr ⟨hp0, hp0⟩
      · exact ZFSet.pair_mem_prod.mpr ⟨hp0, hp1⟩
      · exact ZFSet.pair_mem_prod.mpr ⟨hp1, hp1⟩
    · simp only [pSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [leSet]
    · simp only [leSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at hxy hyz ⊢
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨rfl, h2⟩
      · exact .inr (.inl ⟨rfl, h2⟩)
      · exact (h01 h1).elim
      · exact (h01 h1.symm).elim
      · exact (h01 h1.symm).elim
      · exact .inr (.inl ⟨rfl, h2⟩)
      · exact (h01 h1.symm).elim
      · exact (h01 h1.symm).elim
      · exact .inr (.inr ⟨rfl, h2⟩)
    · simp only [pSet, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [leSet]
  have hcnt : IsModelCountable (Set.univ : ZFClass.{u}) pSet := by
    rw [isModelCountable_univ_iff]
    have hcard : pSet.card ≤ ((2 : ℕ) : Cardinal.{u}) := by
      rw [← Cardinal.lift_le.{u + 1}, ← ZFSet.cardinalMk_coe_sort]
      have hfin : Cardinal.mk pSet ≤ Cardinal.mk (ULift.{u + 1} Bool) := by
        refine Cardinal.mk_le_of_injective
          (f := fun z : pSet ↦ ULift.up (decide (z.val = ∅))) fun a b hab ↦ ?_
        have hbool : decide (a.val = ∅) = decide (b.val = ∅) := congrArg ULift.down hab
        have ha := ZFSet.mem_insert_iff.mp a.property
        have hb := ZFSet.mem_insert_iff.mp b.property
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
        · exact Subtype.ext (ha0.trans hb0.symm)
        · rw [ZFSet.mem_singleton] at hb1
          simp [ha0, hb1, h01.symm] at hbool
        · rw [ZFSet.mem_singleton] at ha1
          simp [ha1, hb0, h01.symm] at hbool
        · rw [ZFSet.mem_singleton] at ha1 hb1
          exact Subtype.ext (ha1.trans hb1.symm)
      simpa using hfin
    exact hcard.trans (Cardinal.natCast_lt_aleph0 (n := 2)).le
  exact ⟨pSet, leSet, one, ⟨∅, hp0, one, hp1, h01⟩,
    isModelProper_univ_of_isModelCountable hP hcnt⟩

/-- Internal preservation of stationary subsets of $(\omega_1)^M$ by `(pSet, leSet, one)` inside
`M`: for every `M`-stationary subset `S ⊆ (ω₁)^M`, every condition `p ∈ pSet`, and every
internal forcing club name `C ∈ M` (a family of sets `C_α ⊆ pSet` indexed by `α < (ω₁)^M` that
is downward closed, unboundedly dense, and closed at limits), there exist `q ≤ p` and `α ∈ S`
with `q ∈ C_α`. -/
def IsModelPreservesStationaryOmegaOne (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) : Prop :=
  ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
  ∀ S ∈ M, S ⊆ M.modelOmegaOne.toZFSet → M.IsModelStationary M.modelOmegaOne S →
    ∀ C ∈ M,
      (∀ α < M.modelOmegaOne, ∀ p ∈ pSet, ∀ q ∈ pSet,
        ZFSet.pair q p ∈ leSet → ZFSet.pair α.toZFSet p ∈ C → ZFSet.pair α.toZFSet q ∈ C) →
      (∀ α < M.modelOmegaOne, ∀ p ∈ pSet,
        ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
          ∃ β < M.modelOmegaOne, α ≤ β ∧ ZFSet.pair β.toZFSet q ∈ C) →
      (∀ δ < M.modelOmegaOne, Order.IsSuccLimit δ → ∀ q ∈ pSet,
        (∀ β < δ, ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
            ∃ γ < δ, β ≤ γ ∧ ZFSet.pair γ.toZFSet s ∈ C) →
        ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
          ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair δ.toZFSet s ∈ C) →
      ∀ p ∈ pSet, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
        ∃ α < M.modelOmegaOne, α.toZFSet ∈ S ∧ ZFSet.pair α.toZFSet q ∈ C

theorem isModelPreservesStationaryOmegaOne_def (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) :
    M.IsModelPreservesStationaryOmegaOne pSet leSet one =
      (ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        ∀ S ∈ M, S ⊆ M.modelOmegaOne.toZFSet → M.IsModelStationary M.modelOmegaOne S →
          ∀ C ∈ M,
            (∀ α < M.modelOmegaOne, ∀ p ∈ pSet, ∀ q ∈ pSet,
              ZFSet.pair q p ∈ leSet → ZFSet.pair α.toZFSet p ∈ C →
                ZFSet.pair α.toZFSet q ∈ C) →
            (∀ α < M.modelOmegaOne, ∀ p ∈ pSet,
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∃ β < M.modelOmegaOne, α ≤ β ∧ ZFSet.pair β.toZFSet q ∈ C) →
            (∀ δ < M.modelOmegaOne, Order.IsSuccLimit δ → ∀ q ∈ pSet,
              (∀ β < δ, ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
                  ∃ γ < δ, β ≤ γ ∧ ZFSet.pair γ.toZFSet s ∈ C) →
              ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair δ.toZFSet s ∈ C) →
            ∀ p ∈ pSet, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
              ∃ α < M.modelOmegaOne, α.toZFSet ∈ S ∧ ZFSet.pair α.toZFSet q ∈ C) := rfl

@[grind =]
theorem isModelPreservesStationaryOmegaOne_iff {M : ZFClass.{u}} {pSet leSet one : ZFSet.{u}} :
    M.IsModelPreservesStationaryOmegaOne pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
        ∀ S ∈ M, S ⊆ M.modelOmegaOne.toZFSet → M.IsModelStationary M.modelOmegaOne S →
          ∀ C ∈ M,
            (∀ α < M.modelOmegaOne, ∀ p ∈ pSet, ∀ q ∈ pSet,
              ZFSet.pair q p ∈ leSet → ZFSet.pair α.toZFSet p ∈ C →
                ZFSet.pair α.toZFSet q ∈ C) →
            (∀ α < M.modelOmegaOne, ∀ p ∈ pSet,
              ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
                ∃ β < M.modelOmegaOne, α ≤ β ∧ ZFSet.pair β.toZFSet q ∈ C) →
            (∀ δ < M.modelOmegaOne, Order.IsSuccLimit δ → ∀ q ∈ pSet,
              (∀ β < δ, ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
                  ∃ γ < δ, β ≤ γ ∧ ZFSet.pair γ.toZFSet s ∈ C) →
              ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
                ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧ ZFSet.pair δ.toZFSet s ∈ C) →
            ∀ p ∈ pSet, ∃ q ∈ pSet, ZFSet.pair q p ∈ leSet ∧
              ∃ α < M.modelOmegaOne, α.toZFSet ∈ S ∧ ZFSet.pair α.toZFSet q ∈ C := Iff.rfl

/-- Generic relativized forcing axiom `FA(Γ, κ)` inside a transitive class `M`: every forcing
poset `(pSet, leSet, one) ∈ M` satisfying `Γ` and every family `𝒟 ∈ M` of dense subsets of `M`-size
`≤ κ` admits a `𝒟`-generic filter `G ∈ M`. -/
def SatisfiesModelForcingAxiomOn (M : ZFClass.{u})
    (Γ : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (κ : Ordinal.{u}) : Prop :=
  ∀ pSet leSet one : ZFSet.{u},
    ZFSet.IsZFForcingPoset pSet leSet one → pSet ∈ M → leSet ∈ M → one ∈ M →
    Γ pSet leSet one →
    ∀ 𝒟 ∈ M, (∀ D ∈ 𝒟, IsModelDenseSubset pSet leSet D) →
      (∃ f ∈ M, ZFSet.IsZFInjection 𝒟 κ.toZFSet f) →
      ∃ G ∈ M, IsModelFilterIn pSet leSet one G ∧ ∀ D ∈ 𝒟, ∃ d ∈ G, d ∈ D

theorem satisfiesModelForcingAxiomOn_def (M : ZFClass.{u})
    (Γ : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (κ : Ordinal.{u}) :
    M.SatisfiesModelForcingAxiomOn Γ κ =
      ∀ pSet leSet one : ZFSet.{u},
        ZFSet.IsZFForcingPoset pSet leSet one → pSet ∈ M → leSet ∈ M → one ∈ M →
        Γ pSet leSet one →
        ∀ 𝒟 ∈ M, (∀ D ∈ 𝒟, IsModelDenseSubset pSet leSet D) →
          (∃ f ∈ M, ZFSet.IsZFInjection 𝒟 κ.toZFSet f) →
          ∃ G ∈ M, IsModelFilterIn pSet leSet one G ∧ ∀ D ∈ 𝒟, ∃ d ∈ G, d ∈ D := rfl

@[grind =]
theorem satisfiesModelForcingAxiomOn_iff {M : ZFClass.{u}}
    {Γ : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {κ : Ordinal.{u}} :
    M.SatisfiesModelForcingAxiomOn Γ κ ↔
      ∀ pSet leSet one : ZFSet.{u},
        ZFSet.IsZFForcingPoset pSet leSet one → pSet ∈ M → leSet ∈ M → one ∈ M →
        Γ pSet leSet one →
        ∀ 𝒟 ∈ M, (∀ D ∈ 𝒟, IsModelDenseSubset pSet leSet D) →
          (∃ f ∈ M, ZFSet.IsZFInjection 𝒟 κ.toZFSet f) →
          ∃ G ∈ M, IsModelFilterIn pSet leSet one G ∧ ∀ D ∈ 𝒟, ∃ d ∈ G, d ∈ D := Iff.rfl

/-- Relativized Martin's Axiom `MA` inside `M`: for every `M`-cardinal `κ` strictly below the
continuum of `M`, every `M`-ccc forcing poset satisfies `FA(ccc, κ)` in `M`. -/
def SatisfiesModelMA (M : ZFClass.{u}) : Prop :=
  ∀ κ : Ordinal.{u}, M.IsInnerModelCardinal κ →
    (∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
      ¬ ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f) →
    M.SatisfiesModelForcingAxiomOn M.HasModelCCC κ

theorem satisfiesModelMA_def (M : ZFClass.{u}) :
    M.SatisfiesModelMA =
      ∀ κ : Ordinal.{u}, M.IsInnerModelCardinal κ →
        (∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
          ¬ ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f) →
        M.SatisfiesModelForcingAxiomOn M.HasModelCCC κ := rfl

@[grind =]
theorem satisfiesModelMA_iff {M : ZFClass.{u}} :
    M.SatisfiesModelMA ↔
      ∀ κ : Ordinal.{u}, M.IsInnerModelCardinal κ →
        (∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
          ¬ ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f) →
        M.SatisfiesModelForcingAxiomOn M.HasModelCCC κ := Iff.rfl

/-- Relativized Proper Forcing Axiom `PFA` inside `M`: `FA(proper, (ω₁)^M)` in `M`. -/
def SatisfiesModelPFA (M : ZFClass.{u}) : Prop :=
  M.SatisfiesModelForcingAxiomOn M.IsModelProper M.modelOmegaOne

theorem satisfiesModelPFA_def (M : ZFClass.{u}) :
    M.SatisfiesModelPFA = M.SatisfiesModelForcingAxiomOn M.IsModelProper M.modelOmegaOne := rfl

@[grind =]
theorem satisfiesModelPFA_iff {M : ZFClass.{u}} :
    M.SatisfiesModelPFA ↔ M.SatisfiesModelForcingAxiomOn M.IsModelProper M.modelOmegaOne := Iff.rfl

/-- Relativized Martin's Maximum `MM` inside `M`: `FA(preserves stationary ω₁, (ω₁)^M)` in `M`. -/
def SatisfiesModelMM (M : ZFClass.{u}) : Prop :=
  M.SatisfiesModelForcingAxiomOn M.IsModelPreservesStationaryOmegaOne M.modelOmegaOne

theorem satisfiesModelMM_def (M : ZFClass.{u}) :
    M.SatisfiesModelMM =
      M.SatisfiesModelForcingAxiomOn M.IsModelPreservesStationaryOmegaOne M.modelOmegaOne := rfl

@[grind =]
theorem satisfiesModelMM_iff {M : ZFClass.{u}} :
    M.SatisfiesModelMM ↔
      M.SatisfiesModelForcingAxiomOn M.IsModelPreservesStationaryOmegaOne M.modelOmegaOne := Iff.rfl

/-- Relativized Suslin's Hypothesis `SH` inside `M`: no set-theoretic tree `(T, R) ∈ M` (partial
order with strict predecessor sets internally well-ordered in `M`) without an `M`-injection into
`ω` has all its `M`-chains and `M`-antichains `M`-countable. -/
def SatisfiesModelSuslinHypothesis (M : ZFClass.{u}) : Prop :=
  ∀ T R : ZFSet.{u}, T ∈ M → R ∈ M →
    R ⊆ T.prod T →
    (∀ x ∈ T, ZFSet.pair x x ∈ R) →
    (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
      ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) →
    (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
      ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) →
    (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
      (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) →
    ¬ M.IsModelCountable T →
    (∃ C ∈ M, C ⊆ T ∧
      (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
      ¬ M.IsModelCountable C) ∨
    (∃ A ∈ M, A ⊆ T ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) ∧
      ¬ M.IsModelCountable A)

theorem satisfiesModelSuslinHypothesis_def (M : ZFClass.{u}) :
    M.SatisfiesModelSuslinHypothesis =
      ∀ T R : ZFSet.{u}, T ∈ M → R ∈ M →
        R ⊆ T.prod T →
        (∀ x ∈ T, ZFSet.pair x x ∈ R) →
        (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) →
        (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
          ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) →
        (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
          ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) →
        (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
          (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) →
        ¬ M.IsModelCountable T →
        (∃ C ∈ M, C ⊆ T ∧
          (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
          ¬ M.IsModelCountable C) ∨
        (∃ A ∈ M, A ⊆ T ∧
          (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) ∧
          ¬ M.IsModelCountable A) := rfl

@[grind =]
theorem satisfiesModelSuslinHypothesis_iff {M : ZFClass.{u}} :
    M.SatisfiesModelSuslinHypothesis ↔
      ∀ T R : ZFSet.{u}, T ∈ M → R ∈ M →
        R ⊆ T.prod T →
        (∀ x ∈ T, ZFSet.pair x x ∈ R) →
        (∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y) →
        (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
          ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R) →
        (∀ t ∈ T, ∀ x ∈ T, ∀ y ∈ T, ZFSet.pair x t ∈ R → ZFSet.pair y t ∈ R →
          ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) →
        (∀ t ∈ T, ∀ S ∈ M, S ⊆ T → (∀ x ∈ S, x ≠ t ∧ ZFSet.pair x t ∈ R) →
          (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, y ≠ m → ZFSet.pair y m ∉ R) →
        ¬ M.IsModelCountable T →
        (∃ C ∈ M, C ⊆ T ∧
          (∀ x ∈ C, ∀ y ∈ C, ZFSet.pair x y ∈ R ∨ ZFSet.pair y x ∈ R) ∧
          ¬ M.IsModelCountable C) ∨
        (∃ A ∈ M, A ⊆ T ∧
          (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ZFSet.pair x y ∉ R) ∧
          ¬ M.IsModelCountable A) := Iff.rfl

end InternalForcingAxioms

end ZFClass
