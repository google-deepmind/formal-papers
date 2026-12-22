module

public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.CoreModelPredicates
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.IterationTree

/-!
# Relativized Model Cardinals and Generic Filters

Foundational relativized cardinal and generic-filter infrastructure (under standard Lean axioms)
built
directly on `ZFClass.IsInnerModelCardinal`, `ZFClass.innerModelOrdSucc`, `ZFSet.IsZFForcingPoset`,
`ZFSet.nameVal`, `ZFSet.checkName`, `ZFClass.IsGenericFilter`, and `ZFClass.genericExtension` from
`PaperLib.SetTheory.FineStructureDeterminacy`:

1. **Relativized cardinals, powersets, and continuum inside a transitive class `M`**:
   `ZFClass.modelOmegaOne`, `ZFClass.modelOmegaTwo`, `ZFClass.HasModelEquinumerous`,
   `ZFClass.HasModelContinuumEq`, `ZFClass.HasModelOmegaTwoEq`, `ZFClass.HasModelWeakPowerEq`,
   and `ZFClass.IsModelCountable`, with ambient `Set.univ` bridges and Cantor refutation (under
   standard Lean axioms)
   refutation `ZFClass.not_hasModelContinuumEq_omega0_univ`.
2. **Countable-model Rasiowa–Sikorski and generic-extension base cases**:
   `ZFClass.exists_isGenericFilter_of_countable` (existence of an `M`-generic filter containing any
   prescribed condition `p₀ ∈ pSet` whenever `M.Countable`),
   `ZFClass.countable_genericExtension_of_countable`,
   `ZFClass.isGenericFilter_trivial`, `ZFClass.genericExtension_univ_eq`, and
   `ZFClass.not_isGenericFilter_empty`.

## Main declarations

- `ZFClass.modelOmegaOne`, `ZFClass.modelOmegaTwo`, `ZFClass.modelOmegaOne_univ`,
  `ZFClass.modelOmegaTwo_univ`, `ZFClass.modelOmegaOne_eq_of_isInnerModelCardinal_iff`,
  `ZFClass.modelOmegaTwo_eq_of_isInnerModelCardinal_iff`, `ZFClass.HasModelEquinumerous`,
  `ZFClass.HasModelContinuumEq`, `ZFClass.HasModelOmegaTwoEq`, `ZFClass.HasModelWeakPowerEq`,
  `ZFClass.not_hasModelContinuumEq_omega0_univ`, `ZFClass.IsModelCountable`,
  `ZFClass.isModelCountable_univ_iff`.
- `ZFClass.exists_isGenericFilter_of_countable`, `ZFClass.countable_genericExtension_of_countable`,
  `ZFClass.isGenericFilter_trivial`, `ZFClass.genericExtension_univ_eq`,
  `ZFClass.not_isGenericFilter_empty`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

/-! ### 1. Relativized Cardinals, Powersets, and Continuum in a Transitive Class -/

section ModelCardinals

/-- The first uncountable cardinal $(\omega_1)^M = (\omega^+)^M$ computed inside a class `M`. -/
noncomputable def modelOmegaOne (M : ZFClass.{u}) : Ordinal.{u} :=
  M.innerModelOrdSucc Ordinal.omega0

theorem modelOmegaOne_def (M : ZFClass.{u}) :
    M.modelOmegaOne = M.innerModelOrdSucc Ordinal.omega0 := rfl

/-- The second uncountable cardinal $(\omega_2)^M = ((\omega_1)^M)^+$ computed inside `M`. -/
noncomputable def modelOmegaTwo (M : ZFClass.{u}) : Ordinal.{u} :=
  M.innerModelOrdSucc M.modelOmegaOne

theorem modelOmegaTwo_def (M : ZFClass.{u}) :
    M.modelOmegaTwo = M.innerModelOrdSucc M.modelOmegaOne := rfl

/-- In `Set.univ`, `modelOmegaOne Set.univ = (Cardinal.aleph 1).ord`. -/
@[simp]
theorem modelOmegaOne_univ :
    modelOmegaOne (Set.univ : ZFClass.{u}) = (Cardinal.aleph 1 : Cardinal.{u}).ord := by
  rw [modelOmegaOne_def, innerModelOrdSucc_univ_eq, Ordinal.card_omega0, Cardinal.succ_aleph0]

/-- In `Set.univ`, `modelOmegaTwo Set.univ = (Cardinal.aleph 2).ord`. -/
@[simp]
theorem modelOmegaTwo_univ :
    modelOmegaTwo (Set.univ : ZFClass.{u}) = (Cardinal.aleph 2 : Cardinal.{u}).ord := by
  rw [modelOmegaTwo_def, modelOmegaOne_univ, innerModelOrdSucc_univ_eq, Cardinal.card_ord,
    Cardinal.succ_aleph]
  norm_num

/-- Two classes with the same inner-model cardinals compute the same $(\omega_1)^M$ whenever an
inner-model cardinal exists above $\omega$. -/
theorem modelOmegaOne_eq_of_isInnerModelCardinal_iff {M N : ZFClass.{u}}
    (hcard : ∀ α : Ordinal.{u}, N.IsInnerModelCardinal α ↔ M.IsInnerModelCardinal α)
    (hex : ∃ γ : Ordinal.{u}, Ordinal.omega0 < γ ∧ M.IsInnerModelCardinal γ) :
    N.modelOmegaOne = M.modelOmegaOne := by
  have hexN : ∃ γ : Ordinal.{u}, Ordinal.omega0 < γ ∧ N.IsInnerModelCardinal γ :=
    let ⟨γ, hlt, hc⟩ := hex; ⟨γ, hlt, (hcard γ).mpr hc⟩
  rw [modelOmegaOne_def, modelOmegaOne_def, innerModelOrdSucc_eq_sInf hexN,
    innerModelOrdSucc_eq_sInf hex]
  congr 1
  exact Set.ext fun γ ↦ and_congr_right fun _ ↦ hcard γ

/-- Two classes with the same inner-model cardinals compute the same $(\omega_2)^M$ whenever
inner-model cardinals exist above $\omega$ and above $(\omega_1)^M$. -/
theorem modelOmegaTwo_eq_of_isInnerModelCardinal_iff {M N : ZFClass.{u}}
    (hcard : ∀ α : Ordinal.{u}, N.IsInnerModelCardinal α ↔ M.IsInnerModelCardinal α)
    (hex1 : ∃ γ : Ordinal.{u}, Ordinal.omega0 < γ ∧ M.IsInnerModelCardinal γ)
    (hex2 : ∃ γ : Ordinal.{u}, M.modelOmegaOne < γ ∧ M.IsInnerModelCardinal γ) :
    N.modelOmegaTwo = M.modelOmegaTwo := by
  have h1 := modelOmegaOne_eq_of_isInnerModelCardinal_iff hcard hex1
  have hex2N : ∃ γ : Ordinal.{u}, M.modelOmegaOne < γ ∧ N.IsInnerModelCardinal γ :=
    let ⟨γ, hlt, hc⟩ := hex2; ⟨γ, hlt, (hcard γ).mpr hc⟩
  rw [modelOmegaTwo_def, modelOmegaTwo_def, h1, innerModelOrdSucc_eq_sInf hex2N,
    innerModelOrdSucc_eq_sInf hex2]
  congr 1
  exact Set.ext fun γ ↦ and_congr_right fun _ ↦ hcard γ

/-- Two sets `x, y ∈ M` are *equinumerous inside `M`* if `M` contains a set-theoretic bijection
between `x` and `y`. -/
def HasModelEquinumerous (M : ZFClass.{u}) (x y : ZFSet.{u}) : Prop :=
  x ∈ M ∧ y ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection x y f

theorem hasModelEquinumerous_def (M : ZFClass.{u}) (x y : ZFSet.{u}) :
    M.HasModelEquinumerous x y = (x ∈ M ∧ y ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection x y f) := rfl

@[simp, grind =]
theorem hasModelEquinumerous_iff {M : ZFClass.{u}} {x y : ZFSet.{u}} :
    M.HasModelEquinumerous x y ↔
      x ∈ M ∧ y ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection x y f := Iff.rfl

/-- `M.HasModelContinuumEq κ` asserts that `κ` is an `M`-cardinal and the internal powerset
$\mathcal{P}^M(\omega)$ is equinumerous in `M` with `κ.toZFSet`
(i.e. $(2^{\aleph_0})^M = \kappa$). -/
def HasModelContinuumEq (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsInnerModelCardinal κ ∧
  ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
    M.HasModelEquinumerous p κ.toZFSet

theorem hasModelContinuumEq_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.HasModelContinuumEq κ =
      (M.IsInnerModelCardinal κ ∧
        ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
          M.HasModelEquinumerous p κ.toZFSet) := rfl

@[simp, grind =]
theorem hasModelContinuumEq_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    M.HasModelContinuumEq κ ↔
      M.IsInnerModelCardinal κ ∧
      ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ Ordinal.omega0.toZFSet) ∧
        M.HasModelEquinumerous p κ.toZFSet := Iff.rfl

/-- Sharpness witness (Cantor's theorem): in `Set.univ`, $(2^{\aleph_0})^V \neq \omega$. -/
theorem not_hasModelContinuumEq_omega0_univ :
    ¬ HasModelContinuumEq (Set.univ : ZFClass.{u}) Ordinal.omega0 := by
  rintro ⟨_, p, _, hp, _, _, f, _, hf⟩
  have hp_eq : p = Ordinal.omega0.toZFSet.powerset := by
    ext z
    rw [hp z, ZFSet.mem_powerset]
    simp
  rw [hp_eq] at hf
  have hcard := ZFSet.card_eq_of_isZFBijection hf
  rw [ZFSet.card_powerset, Ordinal.card_toZFSet, Ordinal.card_omega0] at hcard
  exact (Cardinal.cantor ℵ₀).ne' hcard

/-- `M.HasModelOmegaTwoEq κ` asserts that `κ` is the least `M`-cardinal strictly above
`M.modelOmegaOne` (i.e. $\kappa = (\omega_2)^M$). -/
def HasModelOmegaTwoEq (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsInnerModelCardinal κ ∧ M.modelOmegaOne < κ ∧
    ∀ γ : Ordinal.{u}, M.modelOmegaOne < γ → M.IsInnerModelCardinal γ → κ ≤ γ

theorem hasModelOmegaTwoEq_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.HasModelOmegaTwoEq κ =
      (M.IsInnerModelCardinal κ ∧ M.modelOmegaOne < κ ∧
        ∀ γ : Ordinal.{u}, M.modelOmegaOne < γ → M.IsInnerModelCardinal γ → κ ≤ γ) := rfl

@[simp, grind =]
theorem hasModelOmegaTwoEq_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    M.HasModelOmegaTwoEq κ ↔
      M.IsInnerModelCardinal κ ∧ M.modelOmegaOne < κ ∧
        ∀ γ : Ordinal.{u}, M.modelOmegaOne < γ → M.IsInnerModelCardinal γ → κ ≤ γ := Iff.rfl

/-- `M.HasModelWeakPowerEq κ` asserts that `κ` is an `M`-cardinal satisfying $(2^{<\kappa})^M =
\kappa$, i.e., for every $M$-cardinal $\mu < \kappa$, $\mathcal{P}^M(\mu)$ injects in `M` into
`κ.toZFSet`. -/
def HasModelWeakPowerEq (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  M.IsInnerModelCardinal κ ∧
  ∀ μ < κ, M.IsInnerModelCardinal μ →
    ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ μ.toZFSet) ∧
      ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f

theorem hasModelWeakPowerEq_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.HasModelWeakPowerEq κ =
      (M.IsInnerModelCardinal κ ∧
        ∀ μ < κ, M.IsInnerModelCardinal μ →
          ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ μ.toZFSet) ∧
            ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f) := rfl

@[simp, grind =]
theorem hasModelWeakPowerEq_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    M.HasModelWeakPowerEq κ ↔
      M.IsInnerModelCardinal κ ∧
      ∀ μ < κ, M.IsInnerModelCardinal μ →
        ∃ p ∈ M, (∀ z, z ∈ p ↔ z ∈ M ∧ z ⊆ μ.toZFSet) ∧
          ∃ f ∈ M, ZFSet.IsZFInjection p κ.toZFSet f := Iff.rfl

/-- `M.IsModelCountable x` asserts that `M` contains an injection from `x` into `ω.toZFSet`. -/
def IsModelCountable (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFInjection x Ordinal.omega0.toZFSet f

theorem isModelCountable_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.IsModelCountable x = (x ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFInjection x Ordinal.omega0.toZFSet f) := rfl

@[grind =]
theorem isModelCountable_iff {M : ZFClass.{u}} {x : ZFSet.{u}} :
    M.IsModelCountable x ↔
      x ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFInjection x Ordinal.omega0.toZFSet f := Iff.rfl

/-- Over `Set.univ`, `IsModelCountable Set.univ x` is equivalent to `x.card ≤ ℵ₀`. -/
@[simp]
theorem isModelCountable_univ_iff {x : ZFSet.{u}} :
    IsModelCountable (Set.univ : ZFClass.{u}) x ↔ x.card ≤ ℵ₀ := by
  constructor
  · rintro ⟨_, f, _, hf⟩
    have hle := ZFSet.card_le_of_isZFInjection hf
    rwa [Ordinal.card_toZFSet, Ordinal.card_omega0] at hle
  · intro hx
    have hle : Cardinal.mk x ≤ Cardinal.lift.{u + 1} (ℵ₀ : Cardinal.{u}) := by
      rw [ZFSet.cardinalMk_coe_sort]
      exact Cardinal.lift_le.mpr hx
    have hle' : Cardinal.mk x ≤ Cardinal.mk (ULift.{u + 1} ℕ) := by
      simpa using hle
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hle'
    let f : ZFSet.{u} :=
      (x.prod Ordinal.omega0.toZFSet).sep fun p ↦
        ∃ a : x, p = ZFSet.pair a.val ((g a).down : Ordinal.{u}).toZFSet
    refine ⟨trivial, f, trivial, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, ?_⟩
    · refine ⟨((g ⟨a, ha⟩).down : Ordinal.{u}).toZFSet, ZFSet.mem_sep.mpr ⟨?_, ⟨a, ha⟩, rfl⟩, ?_⟩
      · exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (Ordinal.natCast_lt_omega0 _)⟩
      · intro b hb
        obtain ⟨_, a', ha'⟩ := ZFSet.mem_sep.mp hb
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ha'
        rfl
    · intro a₁ _ a₂ _ b h₁ h₂
      obtain ⟨_, a₁', ha₁'⟩ := ZFSet.mem_sep.mp h₁
      obtain ⟨_, a₂', ha₂'⟩ := ZFSet.mem_sep.mp h₂
      obtain ⟨rfl, hb₁⟩ := ZFSet.pair_inj.mp ha₁'
      obtain ⟨rfl, hb₂⟩ := ZFSet.pair_inj.mp ha₂'
      have hnat : (g a₁').down = (g a₂').down :=
        Nat.cast_injective (Ordinal.toZFSet_injective (hb₁.symm.trans hb₂))
      exact congrArg Subtype.val (g.injective (ULift.ext hnat))

end ModelCardinals

/-! ### 2. Countable-Model Rasiowa–Sikorski and Generic-Extension Base Cases -/

section GenericFilters

/-- **Countable-model Rasiowa–Sikorski Lemma** (under standard Lean axioms): for any countable
class `M` and any
set-theoretic forcing preorder `(pSet, leSet, one)` with `p₀ ∈ pSet`, there exists an `M`-generic
filter `G ⊆ pSet` containing `p₀`. -/
theorem exists_isGenericFilter_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    {pSet leSet one : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    {p₀ : ZFSet.{u}} (hp₀ : p₀ ∈ pSet) :
    ∃ G : Set ZFSet.{u}, p₀ ∈ G ∧ M.IsGenericFilter pSet leSet one G := by
  classical
  obtain ⟨hone, hle_sub, hrefl, htrans, htop⟩ := hP
  let 𝒟 : Set ZFSet.{u} :=
    {D ∈ M | D ⊆ pSet ∧ ∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet}
  have h𝒟cnt : 𝒟.Countable := hMcnt.mono fun _ h ↦ h.1
  by_cases h𝒟ne : 𝒟.Nonempty
  · obtain ⟨enum, henum⟩ := h𝒟cnt.exists_eq_range h𝒟ne
    have henum_mem : ∀ n : ℕ, enum n ∈ 𝒟 := fun n ↦ by
      rw [henum]; exact ⟨n, rfl⟩
    let step : ℕ → {p : ZFSet.{u} // p ∈ pSet} → {p : ZFSet.{u} // p ∈ pSet} := fun n p ↦
      let hex := (henum_mem n).2.2 p.val p.property
      ⟨Classical.choose hex, (henum_mem n).2.1 (Classical.choose_spec hex).1⟩
    let seq : ℕ → {p : ZFSet.{u} // p ∈ pSet} :=
      Nat.rec ⟨p₀, hp₀⟩ fun n cur ↦ step n cur
    have hseq_step : ∀ n : ℕ, ZFSet.pair (seq (n + 1)).val (seq n).val ∈ leSet := fun n ↦
      (Classical.choose_spec ((henum_mem n).2.2 (seq n).val (seq n).property)).2
    have hseq_memD : ∀ n : ℕ, (seq (n + 1)).val ∈ enum n := fun n ↦
      (Classical.choose_spec ((henum_mem n).2.2 (seq n).val (seq n).property)).1
    have hseq_mono : ∀ {m n : ℕ}, m ≤ n → ZFSet.pair (seq n).val (seq m).val ∈ leSet := by
      intro m n hmn
      induction hmn with
      | refl => exact hrefl (seq m).val (seq m).property
      | @step k hmk ih =>
        exact htrans _ (seq (k + 1)).property _ (seq k).property _ (seq m).property
          (hseq_step k) ih
    let G : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ pSet ∧ ∃ n : ℕ, ZFSet.pair (seq n).val q ∈ leSet}
    refine ⟨G, ⟨hp₀, 0, hrefl p₀ hp₀⟩, fun _ hq ↦ hq.1, ⟨hone, 0, htop _ (seq 0).property⟩,
      fun p hp q hq hpq ↦ ?_, fun p hp q hq ↦ ?_, fun D hDM hDsub hDdense ↦ ?_⟩
    · obtain ⟨hp1, n, hnp⟩ := hp
      exact ⟨hq, n, htrans _ (seq n).property p hp1 q hq hnp hpq⟩
    · obtain ⟨hp1, m, hmp⟩ := hp
      obtain ⟨hq1, n, hnq⟩ := hq
      let k := max m n
      refine ⟨(seq k).val, ⟨(seq k).property, k, hrefl _ (seq k).property⟩,
        htrans _ (seq k).property _ (seq m).property p hp1 (hseq_mono (le_max_left m n)) hmp,
        htrans _ (seq k).property _ (seq n).property q hq1 (hseq_mono (le_max_right m n)) hnq⟩
    · have hD : D ∈ 𝒟 := ⟨hDM, hDsub, hDdense⟩
      rw [henum] at hD
      obtain ⟨n, rfl⟩ := hD
      exact ⟨(seq (n + 1)).val, ⟨(seq (n + 1)).property, n + 1, hrefl _ (seq (n + 1)).property⟩,
        hseq_memD n⟩
  · let G : Set ZFSet.{u} := {q : ZFSet.{u} | q ∈ pSet ∧ ZFSet.pair p₀ q ∈ leSet}
    refine ⟨G, ⟨hp₀, hrefl p₀ hp₀⟩, fun _ hq ↦ hq.1, ⟨hone, htop p₀ hp₀⟩,
      fun p hp q hq hpq ↦ ⟨hq, htrans p₀ hp₀ p hp.1 q hq hp.2 hpq⟩,
      fun p hp q hq ↦ ⟨p₀, ⟨hp₀, hrefl p₀ hp₀⟩, hp.2, hq.2⟩, fun D hDM hDsub hDdense ↦ ?_⟩
    exact (h𝒟ne ⟨D, hDM, hDsub, hDdense⟩).elim

/-- Generic extensions of countable classes remain countable (under standard Lean axioms). -/
theorem countable_genericExtension_of_countable {M : ZFClass.{u}} (hMcnt : M.Countable)
    (G : Set ZFSet.{u}) : (M.genericExtension G).Countable := by
  have hEq : M.genericExtension G = ZFSet.nameVal G '' M := by
    ext y
    rw [mem_genericExtension_iff, Set.mem_image]
  rw [hEq]
  exact hMcnt.image _

/-- Base case (under standard Lean axioms): `{∅}` is `M`-generic for the trivial forcing poset
  `({∅},
{⟨∅, ∅⟩}, ∅)`
for every class `M`. -/
theorem isGenericFilter_trivial (M : ZFClass.{u}) :
    M.IsGenericFilter ({∅} : ZFSet.{u}) {ZFSet.pair ∅ ∅} ∅ {∅} := by
  refine ⟨fun p hp ↦ by rw [Set.mem_singleton_iff.mp hp]; exact ZFSet.mem_singleton.mpr rfl,
    Set.mem_singleton_iff.mpr rfl,
    fun p hp q hq _ ↦ Set.mem_singleton_iff.mpr (ZFSet.mem_singleton.mp hq),
    fun p hp q hq ↦ ⟨∅, Set.mem_singleton_iff.mpr rfl,
      by rw [Set.mem_singleton_iff.mp hp]; exact ZFSet.mem_singleton.mpr rfl,
      by rw [Set.mem_singleton_iff.mp hq]; exact ZFSet.mem_singleton.mpr rfl⟩,
    fun D _ hDsub hDdense ↦ ?_⟩
  obtain ⟨d, hdD, _⟩ := hDdense ∅ (ZFSet.mem_singleton.mpr rfl)
  have hd0 : d = ∅ := ZFSet.mem_singleton.mp (hDsub hdD)
  exact ⟨d, Set.mem_singleton_iff.mpr hd0, hdD⟩

/-- Base case (under standard Lean axioms): any filter containing `one` leaves `Set.univ` invariant
under
`genericExtension`. -/
theorem genericExtension_univ_eq {one : ZFSet.{u}} {G : Set ZFSet.{u}} (hone : one ∈ G) :
    genericExtension (Set.univ : ZFClass.{u}) G = Set.univ := by
  ext y
  rw [mem_genericExtension_iff]
  simp only [Set.mem_univ, true_and, iff_true]
  exact ⟨ZFSet.checkName one y, ZFSet.nameVal_checkName hone y⟩

/-- Sharpness witness: the empty set is never an `M`-generic filter. -/
theorem not_isGenericFilter_empty (M : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) :
    ¬ M.IsGenericFilter pSet leSet one ∅ :=
  fun h ↦ h.2.1

end GenericFilters

end ZFClass
