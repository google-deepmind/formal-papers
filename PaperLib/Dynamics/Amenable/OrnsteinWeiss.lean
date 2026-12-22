module

public import PaperLib.Dynamics.Amenable.BanachDensity
public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Dynamics.Ergodic.AddCircleAdd

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.GroupTheory.Amenable.Int

/-!
# Ornstein–Weiss Measurable Castle Covering and the `(c, ε)`-Property

This module establishes atomlessness from essential freeness of infinite group actions on
countably separated spaces, Ornstein–Weiss measurable Følner castle covering up to arbitrarily small
measure remainder, and the `(c, ε)`-property for essentially free probability-preserving actions of
infinite countable discrete amenable groups, together with positive and negative sharpness
witnesses.

## Main declarations

- `MeasureTheory.isAtomless_of_nullSingletonClass`, `MulAction.IsEssentiallyFree.of_isCancelSMul`,
  `MulAction.IsEssentiallyFree.nullSingletonClass`, `MulAction.IsEssentiallyFree.isAtomless`.
- `MeasureTheory.IsFolnerInvariantSet`, `MeasureTheory.isFolnerInvariantSet_def`,
  `MeasureTheory.isFolnerInvariantSet_iff`, `MeasureTheory.IsFolnerInvariantSet.measurableSet`,
  `MeasureTheory.IsFolnerInvariantSet.of_subset`, `MeasureTheory.IsFolnerInvariantSet.mono_const`.
- `MeasureTheory.exists_disjoint_folnerCastle_measureReal_gt`,
  `MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`,
  `MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq_of_isCancelSMul`.
- `AddCircle.sqrtTwoRotationHom`, `AddCircle.sqrtTwoRotationHom_def`,
  `AddCircle.sqrtTwoRotationHom_apply`, `AddCircle.sqrtTwoMulAction`,
  `AddCircle.sqrtTwoMulAction_def`, `AddCircle.sqrtTwoMulAction_ofAdd_smul`,
  `AddCircle.isCancelSMul_sqrtTwoMulAction`, `AddCircle.smulInvariantMeasure_sqrtTwoMulAction`,
  `AddCircle.ergodicSMul_sqrtTwoMulAction`,
  `AddCircle.exists_isFolnerInvariantSet_sqrtTwoMulAction`,
  `MeasureTheory.not_exists_isFolnerInvariantSet_zmod_two`,
  `MeasureTheory.not_exists_isFolnerInvariantSet_trivial_dirac`.

## References

* Valery V. Ryzhikov, *Slow convergence of ergodic averages for actions of amenable groups*,
  arXiv:2505.16987 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology symmDiff

/-! ### 1. Atomlessness from singleton vanishing and essential freeness -/

namespace MeasureTheory

/-- Every finite measure on a countably separated measurable space that vanishes on singletons is
atomless. -/
theorem isAtomless_of_nullSingletonClass {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] (μ : Measure X) [IsFiniteMeasure μ]
    [NullSingletonClass μ] : IsAtomless μ :=
  isAtomless_iff_forall_not_isAtom.mpr fun A ↦ Measure.not_isAtom_of_nullSingletonClass A

end MeasureTheory

namespace MulAction

/-- Every strictly free group action (`[IsCancelSMul G X]`) is essentially free with respect to any
measure on `X`. -/
theorem IsEssentiallyFree.of_isCancelSMul {G X : Type*} [Group G] [MeasurableSpace X]
    [MulAction G X] [IsCancelSMul G X] (μ : Measure X) :
    MulAction.IsEssentiallyFree G X μ := by
  rw [isEssentiallyFree_iff]
  have hemp : ({x : X | stabilizer G x = ⊥}ᶜ : Set X) = ∅ := by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not,
      Subgroup.eq_bot_iff_forall, mem_stabilizer_iff]
    exact fun _ hgx ↦ IsCancelSMul.eq_one_of_smul hgx
  rw [hemp, measure_empty]

/-- Every essentially free finite-measure-preserving action of an infinite group on a measurable
space with measurable singletons vanishes on singletons. -/
theorem IsEssentiallyFree.nullSingletonClass {G X : Type*} [Group G] [Infinite G]
    [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction.IsEssentiallyFree G X μ] : NullSingletonClass μ where
  measure_singleton x := by
    by_cases hstab : stabilizer G x = ⊥
    · by_contra hx0
      have hpos : 0 < μ.real {x} := ENNReal.toReal_pos hx0 (measure_ne_top μ {x})
      obtain ⟨n, hn⟩ := exists_nat_gt (μ.real Set.univ / μ.real {x})
      obtain ⟨S, hScard⟩ := Infinite.exists_subset_card_eq G n
      have hinj : Function.Injective (fun g : G ↦ g • x) := fun g₁ g₂ heq ↦ by
        have hfix : (g₂⁻¹ * g₁) • x = x := by dsimp at heq; rw [mul_smul, heq, inv_smul_smul]
        exact (eq_of_inv_mul_eq_one
          (Subgroup.mem_bot.mp (hstab ▸ mem_stabilizer_iff.mpr hfix))).symm
      have hdisj : (S : Set G).PairwiseDisjoint (fun g ↦ g • ({x} : Set X)) :=
        fun _ _ _ _ hne ↦ by
          simp only [smul_set_singleton, disjoint_singleton]; exact fun heq ↦ hne (hinj heq)
      have hunion_eq : μ.real (⋃ g ∈ S, g • ({x} : Set X)) = (n : ℝ) * μ.real {x} := by
        rw [measureReal_biUnion_finset hdisj (fun g _ ↦ (measurableSet_singleton x).const_smul g)
          (fun _ _ ↦ measure_ne_top μ _)]
        have hterm : ∀ g ∈ S, μ.real (g • ({x} : Set X)) = μ.real {x} := fun _ _ ↦ by
          simp only [measureReal_def, measure_smul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard]
      have hle := measureReal_mono (subset_univ (⋃ g ∈ S, g • ({x} : Set X))) (measure_ne_top μ _)
      linarith [(div_lt_iff₀ hpos).mp hn]
    · exact measure_mono_null
        (singleton_subset_iff.mpr (hstab : x ∈ ({y : X | stabilizer G y = ⊥}ᶜ : Set X)))
        IsEssentiallyFree.measure_compl_stabilizer_eq_zero

/-- Every essentially free finite-measure-preserving action of an infinite group on a countably
separated measurable space forces atomlessness of the measure. -/
theorem IsEssentiallyFree.isAtomless {G X : Type*} [Group G] [Infinite G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X] {μ : Measure X} [IsFiniteMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction.IsEssentiallyFree G X μ] : IsAtomless μ := by
  have := MeasurableSpace.measurableSingletonClass_of_countablySeparated (α := X)
  have := IsEssentiallyFree.nullSingletonClass (G := G) (μ := μ)
  exact MeasureTheory.isAtomless_of_nullSingletonClass μ

end MulAction

/-! ### 2. Measurable `(F, c)`-invariant sets -/

namespace MeasureTheory

/-- A subset `V ⊆ X` is measurably `(F, c)`-invariant with respect to `m` if `V` is measurable and
`c * m.real V < m.real (⋂ g ∈ F, g • V)`. -/
def IsFolnerInvariantSet {G X : Type*} [SMul G X] [MeasurableSpace X]
    (m : Measure X) (F : Finset G) (c : ℝ) (V : Set X) : Prop :=
  MeasurableSet V ∧ c * m.real V < m.real (⋂ g ∈ F, g • V)

/-- Definitional unfolding of `MeasureTheory.IsFolnerInvariantSet`. -/
theorem isFolnerInvariantSet_def {G X : Type*} [SMul G X] [MeasurableSpace X]
    (m : Measure X) (F : Finset G) (c : ℝ) (V : Set X) :
    IsFolnerInvariantSet m F c V =
      (MeasurableSet V ∧ c * m.real V < m.real (⋂ g ∈ F, g • V)) := rfl

/-- Logical equivalence characterization of `MeasureTheory.IsFolnerInvariantSet`. -/
theorem isFolnerInvariantSet_iff {G X : Type*} [SMul G X] [MeasurableSpace X]
    {m : Measure X} {F : Finset G} {c : ℝ} {V : Set X} :
    IsFolnerInvariantSet m F c V ↔
      MeasurableSet V ∧ c * m.real V < m.real (⋂ g ∈ F, g • V) := Iff.rfl

/-- Every `(F, c)`-invariant subset is measurable. -/
theorem IsFolnerInvariantSet.measurableSet {G X : Type*} [SMul G X] [MeasurableSpace X]
    {m : Measure X} {F : Finset G} {c : ℝ} {V : Set X}
    (h : IsFolnerInvariantSet m F c V) : MeasurableSet V := h.1

/-- Measurable `(F, c)`-invariance is antitone in the finite test set `F` for any finite measure
`m`. -/
theorem IsFolnerInvariantSet.of_subset {G X : Type*} [SMul G X] [MeasurableSpace X]
    {m : Measure X} [IsFiniteMeasure m] {F₁ F₂ : Finset G} {c : ℝ} {V : Set X}
    (hsub : F₁ ⊆ F₂) (h : IsFolnerInvariantSet m F₂ c V) :
    IsFolnerInvariantSet m F₁ c V :=
  ⟨h.1, h.2.trans_le (measureReal_mono (biInter_subset_biInter_left hsub) (measure_ne_top m _))⟩

/-- Measurable `(F, c)`-invariance is antitone in the constant `c`. -/
theorem IsFolnerInvariantSet.mono_const {G X : Type*} [SMul G X] [MeasurableSpace X]
    {m : Measure X} {F : Finset G} {c₁ c₂ : ℝ} {V : Set X}
    (hc : c₁ ≤ c₂) (h : IsFolnerInvariantSet m F c₂ V) :
    IsFolnerInvariantSet m F c₁ V :=
  ⟨h.1, (mul_le_mul_of_nonneg_right hc measureReal_nonneg).trans_lt h.2⟩

/-! ### 3. Ornstein–Weiss measurable castle covering and the `(c, ε)`-property -/

section FreeLocus

variable {G X : Type*} [Group G] [MulAction G X]

variable (G X) in
private def freeLocus : Set X := {x : X | MulAction.stabilizer G x = ⊥}

private lemma smul_mem_freeLocus_iff (g : G) (x : X) :
    g • x ∈ freeLocus G X ↔ x ∈ freeLocus G X := by
  have hfwd : ∀ (h : G) (y : X), y ∈ freeLocus G X → h • y ∈ freeLocus G X := fun h y hy ↦ by
    simp only [freeLocus, mem_ofPred_eq, Subgroup.eq_bot_iff_forall,
      MulAction.mem_stabilizer_iff] at hy ⊢
    intro k hk
    have h1 : h⁻¹ * k * h = 1 := hy (h⁻¹ * k * h) (by rw [mul_smul, mul_smul, hk, inv_smul_smul])
    calc k = h * (h⁻¹ * k * h) * h⁻¹ := by group
      _ = 1 := by rw [h1]; group
  exact ⟨fun hgx ↦ inv_smul_smul g x ▸ hfwd g⁻¹ (g • x) hgx, hfwd g x⟩

private lemma eq_of_smul_eq_smul_of_mem_freeLocus {x : X} (hx : x ∈ freeLocus G X)
    {g₁ g₂ : G} (heq : g₁ • x = g₂ • x) : g₁ = g₂ := by
  have hfix : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, heq, inv_smul_smul]
  exact (eq_of_inv_mul_eq_one
    (Subgroup.mem_bot.mp (hx ▸ MulAction.mem_stabilizer_iff.mpr hfix))).symm

private lemma measurableSet_freeLocus [Countable G] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [MeasurableConstSMul G X] :
    MeasurableSet (freeLocus G X) := by
  obtain ⟨φ, hφ_meas, hφ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  have hfix_meas (g : G) : MeasurableSet (MulAction.fixedBy X g) := by
    have heq : MulAction.fixedBy X g = ⋂ k : ℕ,
        (({x : X | φ (g • x) k = true} ∩ {x : X | φ x k = true}) ∪
          ({x : X | φ (g • x) k = false} ∩ {x : X | φ x k = false})) := by
      ext x
      simp only [MulAction.mem_fixedBy, mem_iInter, mem_union, mem_inter_iff, mem_ofPred_eq]
      rw [← hφ_inj.eq_iff, funext_iff]
      exact forall_congr' fun k ↦ by cases φ (g • x) k <;> cases φ x k <;> simp
    rw [heq]; refine MeasurableSet.iInter fun k ↦ ?_
    have hg_k : Measurable (fun x : X ↦ φ (g • x) k) :=
      (measurable_pi_apply k).comp (hφ_meas.comp (measurable_const_smul g))
    have hid_k : Measurable (fun x : X ↦ φ x k) := (measurable_pi_apply k).comp hφ_meas
    exact ((hg_k (measurableSet_singleton true)).inter (hid_k (measurableSet_singleton true))).union
      ((hg_k (measurableSet_singleton false)).inter (hid_k (measurableSet_singleton false)))
  have hcompl : (freeLocus G X)ᶜ = ⋃ g ∈ {g : G | g ≠ 1}, MulAction.fixedBy X g := by
    ext x
    simp only [freeLocus, mem_compl_iff, mem_ofPred_eq, Subgroup.eq_bot_iff_forall, not_forall,
      MulAction.mem_stabilizer_iff, mem_iUnion, MulAction.mem_fixedBy, exists_prop]
    exact exists_congr fun _ ↦ and_comm
  rw [← compl_compl (freeLocus G X), hcompl]
  exact (MeasurableSet.biUnion (to_countable _) fun g _ ↦ hfix_meas g).compl

private lemma exists_disjointifying_cover [Countable G] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [MeasurableConstSMul G X] (T : Finset G) :
    ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n)) ∧ (∀ n, C n ⊆ freeLocus G X) ∧
      (⋃ n, C n) = freeLocus G X ∧ (∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • C n)) := by
  classical
  obtain ⟨φ, hφ_meas, hφ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let π (L : ℕ) (x : X) : Fin L → Bool := fun j ↦ φ x j.val
  have hmeas_eq (L : ℕ) (g : G) (u : Fin L → Bool) : MeasurableSet {x : X | π L (g • x) = u} := by
    rw [show {x : X | π L (g • x) = u} = ⋂ j : Fin L, {x : X | φ (g • x) j.val = u j} by
      ext x; simp [π, funext_iff]]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_pi_apply j.val).comp (hφ_meas.comp (measurable_const_smul g)))
        (measurableSet_singleton (u j))
  let A (L : ℕ) (u : Fin L → Bool) : Set X :=
    freeLocus G X ∩ {x : X | π L x = u} ∩
      ⋂ t₁ ∈ T, ⋂ t₂ ∈ T.erase t₁, {x : X | π L ((t₁⁻¹ * t₂) • x) = u}ᶜ
  have hA_meas (L : ℕ) (u : Fin L → Bool) : MeasurableSet (A L u) :=
    (measurableSet_freeLocus.inter (by simpa [one_smul] using hmeas_eq L 1 u)).inter
      (MeasurableSet.biInter T.countable_toSet fun t₁ _ ↦
        MeasurableSet.biInter (T.erase t₁).countable_toSet fun _ _ ↦ (hmeas_eq L _ u).compl)
  have hA_sub (L : ℕ) (u : Fin L → Bool) : A L u ⊆ freeLocus G X :=
    inter_subset_left.trans inter_subset_left
  have hA_disj (L : ℕ) (u : Fin L → Bool) :
      (T : Set G).PairwiseDisjoint (fun t ↦ t • A L u) := by
    intro t₁ ht₁ t₂ ht₂ hne
    refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    rcases hz₁ with ⟨x₁, hx₁, rfl⟩; rcases hz₂ with ⟨x₂, hx₂, hzx⟩
    have hx₁_eq : x₁ = (t₁⁻¹ * t₂) • x₂ := by
      dsimp at hzx ⊢; rw [mul_smul, hzx, inv_smul_smul]
    have hu_eq : π L ((t₁⁻¹ * t₂) • x₂) = u := hx₁_eq ▸ hx₁.1.2
    exact mem_iInter₂.mp (mem_iInter₂.mp hx₂.2 t₁ ht₁) t₂
      (Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩) hu_eq
  have hA_cov : (⋃ p : Σ L : ℕ, Fin L → Bool, A p.1 p.2) = freeLocus G X := by
    refine Subset.antisymm (iUnion_subset fun p ↦ hA_sub p.1 p.2) fun x hx ↦ ?_
    let P : Finset (G × G) := (T ×ˢ T).filter (fun p ↦ p.1 ≠ p.2)
    have hex : ∀ p ∈ P, ∃ k : ℕ, φ ((p.1⁻¹ * p.2) • x) k ≠ φ x k := fun p hp ↦ by
      have hmul_ne : p.1⁻¹ * p.2 ≠ 1 := fun h ↦ (Finset.mem_filter.mp hp).2 (inv_mul_eq_one.mp h)
      have hφ_ne : φ ((p.1⁻¹ * p.2) • x) ≠ φ x := hφ_inj.ne fun h ↦
        hmul_ne (eq_of_smul_eq_smul_of_mem_freeLocus hx (h.trans (one_smul G x).symm))
      by_contra hall; push Not at hall; exact hφ_ne (funext hall)
    let kOf (p : G × G) : ℕ :=
      if h : ∃ k : ℕ, φ ((p.1⁻¹ * p.2) • x) k ≠ φ x k then Classical.choose h else 0
    let L : ℕ := P.sup kOf + 1
    refine mem_iUnion.mpr ⟨⟨L, π L x⟩, ⟨⟨hx, rfl⟩,
      mem_iInter₂.mpr fun t₁ ht₁ ↦ mem_iInter₂.mpr fun t₂ ht₂ ↦ ?_⟩⟩
    have hpP : (t₁, t₂) ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ht₁, Finset.mem_of_mem_erase ht₂⟩, (Finset.mem_erase.mp ht₂).1.symm⟩
    have hex_t := hex (t₁, t₂) hpP
    have hk_spec : φ ((t₁⁻¹ * t₂) • x) (kOf (t₁, t₂)) ≠ φ x (kOf (t₁, t₂)) := by
      rw [show kOf (t₁, t₂) = Classical.choose hex_t by simp only [kOf, hex_t, ↓reduceDIte]]
      exact Classical.choose_spec hex_t
    exact fun heq ↦ hk_spec (congrFun heq ⟨kOf (t₁, t₂), Nat.lt_succ_of_le (Finset.le_sup hpP)⟩)
  have : Nonempty (Σ L : ℕ, Fin L → Bool) := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ L : ℕ, Fin L → Bool)
  exact ⟨fun n ↦ A (e n).1 (e n).2, fun _ ↦ hA_meas _ _, fun _ ↦ hA_sub _ _,
    (he.iUnion_comp (fun p : Σ L : ℕ, Fin L → Bool ↦ A p.1 p.2)).trans hA_cov,
    fun _ ↦ hA_disj _ _⟩

private lemma measureReal_biUnion_smul_eq [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X m] {S : Finset G} {B : Set X}
    (hB : MeasurableSet B) (hd : (S : Set G).PairwiseDisjoint (fun s ↦ s • B)) :
    m.real (⋃ s ∈ S, s • B) = (S.card : ℝ) * m.real B := by
  rw [measureReal_biUnion_finset hd (fun s _ ↦ hB.const_smul s) (fun _ _ ↦ measure_ne_top m _)]
  have hsm : ∀ s ∈ S, m.real (s • B) = m.real B := fun _ _ ↦ by
    simp only [measureReal_def, measure_smul]
  rw [Finset.sum_congr rfl hsm, Finset.sum_const, nsmul_eq_mul]

end FreeLocus

section HitPieces

variable {G X : Type*} [SMul G X] [DecidableEq G]

private def hitPiece (A E : Set X) (T S' : Finset G) : Set X :=
  A ∩ (⋂ t ∈ S', (t • ·) ⁻¹' E) ∩ (⋂ t ∈ T, if t ∈ S' then Set.univ else ((t • ·) ⁻¹' E)ᶜ)

private lemma mem_hitPiece_iff {A E : Set X} {T S' : Finset G} (hST : S' ⊆ T) {x : X} :
    x ∈ hitPiece A E T S' ↔ x ∈ A ∧ ∀ t ∈ T, (t • x ∈ E ↔ t ∈ S') := by
  simp only [hitPiece, mem_inter_iff, mem_iInter, mem_preimage]
  refine ⟨fun ⟨⟨hxA, hx1⟩, hx2⟩ ↦ ⟨hxA, fun t htT ↦ ?_⟩, fun ⟨hxA, hiff⟩ ↦ ⟨⟨hxA, ?_⟩, ?_⟩⟩
  · by_cases htS : t ∈ S'
    · exact iff_of_true (hx1 t htS) htS
    · exact iff_of_false (by simpa [htS] using hx2 t htT) htS
  · exact fun t htS ↦ (hiff t (hST htS)).mpr htS
  · intro t htT; by_cases htS : t ∈ S'
    · simp [htS]
    · simp only [htS, ↓reduceIte, mem_compl_iff, mem_preimage]
      exact fun hE ↦ htS ((hiff t htT).mp hE)

private lemma measurableSet_hitPiece [MeasurableSpace X] [MeasurableConstSMul G X]
    {A E : Set X} (hA : MeasurableSet A) (hE : MeasurableSet E) (T S' : Finset G) :
    MeasurableSet (hitPiece A E T S') :=
  (hA.inter (MeasurableSet.biInter S'.countable_toSet fun t _ ↦
    hE.preimage (measurable_const_smul t))).inter
    (MeasurableSet.biInter T.countable_toSet fun t _ ↦ by
      by_cases ht : t ∈ S'
      · simp [ht]
      · simp only [ht, ↓reduceIte]; exact (hE.preimage (measurable_const_smul t)).compl)

private lemma pairwiseDisjoint_hitPiece (A E : Set X) (T : Finset G) :
    (T.powerset : Set (Finset G)).PairwiseDisjoint (hitPiece A E T) :=
  fun S₁ hS₁ S₂ hS₂ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne <| by
    have h₁ := (mem_hitPiece_iff (Finset.mem_powerset.mp hS₁)).mp hx₁
    have h₂ := (mem_hitPiece_iff (Finset.mem_powerset.mp hS₂)).mp hx₂
    ext t
    exact ⟨fun ht ↦ (h₂.2 t (Finset.mem_powerset.mp hS₁ ht)).mp
        ((h₁.2 t (Finset.mem_powerset.mp hS₁ ht)).mpr ht),
      fun ht ↦ (h₁.2 t (Finset.mem_powerset.mp hS₂ ht)).mp
        ((h₂.2 t (Finset.mem_powerset.mp hS₂ ht)).mpr ht)⟩

private lemma biUnion_hitPiece (A E : Set X) (T : Finset G) :
    (⋃ S' ∈ T.powerset, hitPiece A E T S') = A := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left.trans inter_subset_left) ?_
  intro x hxA; classical
  let S' : Finset G := T.filter (fun t ↦ t • x ∈ E)
  exact mem_iUnion₂.mpr ⟨S', Finset.mem_powerset.mpr (Finset.filter_subset _ T),
    (mem_hitPiece_iff (Finset.filter_subset _ T)).mpr ⟨hxA, fun t ht ↦ by simp [ht]⟩⟩

private lemma measureReal_eq_sum_hitPiece [MeasurableSpace X] [MeasurableConstSMul G X]
    (m : Measure X) [IsFiniteMeasure m] {A E : Set X} (hA : MeasurableSet A)
    (hE : MeasurableSet E) (T : Finset G) :
    m.real A = ∑ S' ∈ T.powerset, m.real (hitPiece A E T S') := by
  conv_lhs => rw [← biUnion_hitPiece A E T]
  exact measureReal_biUnion_finset (pairwiseDisjoint_hitPiece A E T)
    (fun S' _ ↦ measurableSet_hitPiece hA hE T S') (fun _ _ ↦ measure_ne_top m _)

private lemma sum_measureReal_preimage_smul [MeasurableSpace X] [MeasurableConstSMul G X]
    (m : Measure X) [IsFiniteMeasure m] {A E : Set X} (hA : MeasurableSet A)
    (hE : MeasurableSet E) (T : Finset G) :
    (∑ t ∈ T, m.real (A ∩ (t • ·) ⁻¹' E)) =
      ∑ S' ∈ T.powerset, (S'.card : ℝ) * m.real (hitPiece A E T S') := by
  have hpart (t : G) (ht : t ∈ T) :
      A ∩ (t • ·) ⁻¹' E = ⋃ S' ∈ T.powerset.filter (t ∈ ·), hitPiece A E T S' := by
    refine Subset.antisymm (fun x ⟨hxA, htx⟩ ↦ ?_) (iUnion₂_subset fun S' hS' x hx ↦ ?_)
    · classical
      let S' : Finset G := T.filter (fun u ↦ u • x ∈ E)
      exact mem_iUnion₂.mpr ⟨S', Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ T), Finset.mem_filter.mpr ⟨ht, htx⟩⟩,
        (mem_hitPiece_iff (Finset.filter_subset _ T)).mpr ⟨hxA, fun u hu ↦ by simp [hu]⟩⟩
    · rcases Finset.mem_filter.mp hS' with ⟨hSP, htS⟩
      have hxh := (mem_hitPiece_iff (Finset.mem_powerset.mp hSP)).mp hx
      exact ⟨hxh.1, (hxh.2 t ht).mpr htS⟩
  have hterm (t : G) (ht : t ∈ T) :
      m.real (A ∩ (t • ·) ⁻¹' E) =
        ∑ S' ∈ T.powerset, if t ∈ S' then m.real (hitPiece A E T S') else 0 := by
    rw [hpart t ht, measureReal_biUnion_finset
      ((pairwiseDisjoint_hitPiece A E T).subset (Finset.filter_subset _ _))
      (fun S' _ ↦ measurableSet_hitPiece hA hE T S')
      (fun _ _ ↦ measure_ne_top m _), Finset.sum_filter]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S' hS' ↦ ?_
  have hST : S' ⊆ T := Finset.mem_powerset.mp hS'
  have hfil : T.filter (· ∈ S') = S' := by
    ext t; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun ht ↦ hST ht
  rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul]

private def countGeSet (A E : Set X) (T : Finset G) (c : ℝ) : Set X :=
  ⋃ S' ∈ T.powerset.filter (fun S' ↦ c ≤ (S'.card : ℝ)), hitPiece A E T S'

private lemma measurableSet_countGeSet [MeasurableSpace X] [MeasurableConstSMul G X]
    {A E : Set X} (hA : MeasurableSet A) (hE : MeasurableSet E) (T : Finset G) (c : ℝ) :
    MeasurableSet (countGeSet A E T c) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) fun S' _ ↦ measurableSet_hitPiece hA hE T S'

private lemma countGeSet_subset (A E : Set X) (T : Finset G) (c : ℝ) :
    countGeSet A E T c ⊆ A :=
  iUnion₂_subset fun _ _ ↦ inter_subset_left.trans inter_subset_left

private lemma countGeSet_mono_set (A : Set X) {E₁ E₂ : Set X} (hE : E₁ ⊆ E₂)
    (T : Finset G) (c : ℝ) : countGeSet A E₁ T c ⊆ countGeSet A E₂ T c := by
  intro x hx
  rcases mem_iUnion₂.mp hx with ⟨S₁, hS₁, hx₁⟩
  rcases Finset.mem_filter.mp hS₁ with ⟨hS₁P, hc₁⟩
  have hS₁T : S₁ ⊆ T := Finset.mem_powerset.mp hS₁P
  have hx₁_iff := (mem_hitPiece_iff hS₁T).mp hx₁; classical
  let S₂ : Finset G := T.filter (fun t ↦ t • x ∈ E₂)
  have hsub12 : S₁ ⊆ S₂ := fun t ht ↦
    Finset.mem_filter.mpr ⟨hS₁T ht, hE ((hx₁_iff.2 t (hS₁T ht)).mpr ht)⟩
  exact mem_iUnion₂.mpr ⟨S₂, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ T),
      hc₁.trans (by exact_mod_cast Finset.card_le_card hsub12)⟩,
    (mem_hitPiece_iff (Finset.filter_subset _ T)).mpr ⟨hx₁_iff.1, fun t ht ↦ by simp [ht]⟩⟩

private lemma mul_measureReal_le_sum_of_subset_countGeSet [MeasurableSpace X]
    [MeasurableConstSMul G X] (m : Measure X) [IsFiniteMeasure m] {A A₀ E : Set X}
    (hA : MeasurableSet A) (hE : MeasurableSet E) (T : Finset G) {c : ℝ}
    (hsub : A ⊆ countGeSet A₀ E T c) :
    c * m.real A ≤ ∑ t ∈ T, m.real (A ∩ (t • ·) ⁻¹' E) := by
  rw [measureReal_eq_sum_hitPiece m hA hE T, Finset.mul_sum,
    sum_measureReal_preimage_smul m hA hE T]
  refine Finset.sum_le_sum fun S' hS' ↦ ?_
  by_cases hc : c ≤ (S'.card : ℝ)
  · exact mul_le_mul_of_nonneg_right hc measureReal_nonneg
  · have hemp : hitPiece A E T S' = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx_iff := (mem_hitPiece_iff (Finset.mem_powerset.mp hS')).mp hx
      rcases mem_iUnion₂.mp (hsub hx_iff.1) with ⟨S₁, hS₁, hx₁⟩
      rcases Finset.mem_filter.mp hS₁ with ⟨hS₁P, hc₁⟩
      have hx₁_iff := (mem_hitPiece_iff (Finset.mem_powerset.mp hS₁P)).mp hx₁
      have heq : S₁ = S' := by
        ext t
        exact ⟨fun ht ↦ (hx_iff.2 t (Finset.mem_powerset.mp hS₁P ht)).mp
            ((hx₁_iff.2 t (Finset.mem_powerset.mp hS₁P ht)).mpr ht),
          fun ht ↦ (hx₁_iff.2 t (Finset.mem_powerset.mp hS' ht)).mp
            ((hx_iff.2 t (Finset.mem_powerset.mp hS' ht)).mpr ht)⟩
      exact hc (heq ▸ hc₁)
    simp [hemp]

private lemma sum_le_mul_measureReal_of_disjoint_countGeSet [MeasurableSpace X]
    [MeasurableConstSMul G X] (m : Measure X) [IsFiniteMeasure m] {A A₀ E : Set X}
    (hA : MeasurableSet A) (hE : MeasurableSet E) (hsub₀ : A ⊆ A₀) (T : Finset G) {c : ℝ}
    (hdisj : Disjoint A (countGeSet A₀ E T c)) :
    (∑ t ∈ T, m.real (A ∩ (t • ·) ⁻¹' E)) ≤ c * m.real A := by
  rw [measureReal_eq_sum_hitPiece m hA hE T, Finset.mul_sum,
    sum_measureReal_preimage_smul m hA hE T]
  refine Finset.sum_le_sum fun S' hS' ↦ ?_
  by_cases hc : c ≤ (S'.card : ℝ)
  · have hemp : hitPiece A E T S' = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; intro hx
      have hx_iff := (mem_hitPiece_iff (Finset.mem_powerset.mp hS')).mp hx
      exact Set.disjoint_left.mp hdisj hx_iff.1 (mem_iUnion₂.mpr
        ⟨S', Finset.mem_filter.mpr ⟨hS', hc⟩,
          (mem_hitPiece_iff (Finset.mem_powerset.mp hS')).mpr ⟨hsub₀ hx_iff.1, hx_iff.2⟩⟩)
    simp [hemp]
  · exact mul_le_mul_of_nonneg_right (le_of_not_ge hc) measureReal_nonneg

end HitPieces

section CastleOps

private structure Castle (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (F : Finset G) (δ : ℝ) where
  numTowers : ℕ
  shape : Fin numTowers → Finset G
  base : Fin numTowers → Set X
  isFolner : ∀ i, Group.IsFolnerInvariant F δ (shape i)
  measurableBase : ∀ i, MeasurableSet (base i)
  disjointLevels : ∀ i, ((shape i : Set G)).PairwiseDisjoint (fun s ↦ s • base i)
  disjointTowers : Pairwise (fun i j ↦
    Disjoint (⋃ s ∈ shape i, s • base i) (⋃ s ∈ shape j, s • base j))

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

private def Castle.support {F : Finset G} {δ : ℝ} (C : Castle G X F δ) : Set X :=
  ⋃ i : Fin C.numTowers, ⋃ s ∈ C.shape i, s • C.base i

private lemma Castle.measurableSet_support [MeasurableConstSMul G X] {F : Finset G} {δ : ℝ}
    (C : Castle G X F δ) : MeasurableSet C.support :=
  MeasurableSet.iUnion fun i ↦ MeasurableSet.biUnion (C.shape i).countable_toSet fun s _ ↦
    (C.measurableBase i).const_smul s

variable (G X) in
private def Castle.empty (F : Finset G) (δ : ℝ) : Castle G X F δ :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

variable (G X) in
private lemma Castle.support_empty (F : Finset G) (δ : ℝ) :
    (Castle.empty G X F δ).support = ∅ := by ext x; simp [Castle.support, Castle.empty]

private def Castle.cons {F : Finset G} {δ : ℝ} (S₀ : Finset G) (B₀ : Set X) (C : Castle G X F δ)
    (hFol : Group.IsFolnerInvariant F δ S₀) (hMeas : MeasurableSet B₀)
    (hLvl : (S₀ : Set G).PairwiseDisjoint (fun s ↦ s • B₀))
    (hDisj : Disjoint (⋃ s ∈ S₀, s • B₀) C.support) : Castle G X F δ :=
  ⟨C.numTowers + 1, Fin.cases S₀ C.shape, Fin.cases B₀ C.base, Fin.cases hFol C.isFolner,
    Fin.cases hMeas C.measurableBase, Fin.cases hLvl C.disjointLevels, by
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact (hij rfl).elim
      · simpa using hDisj.mono_right (subset_iUnion (fun k ↦ ⋃ s ∈ C.shape k, s • C.base k) j')
      · simpa using
          (hDisj.mono_right (subset_iUnion (fun k ↦ ⋃ s ∈ C.shape k, s • C.base k) i')).symm
      · simpa using C.disjointTowers (fun heq ↦ hij (congrArg Fin.succ heq))⟩

private lemma Castle.support_cons {F : Finset G} {δ : ℝ} (S₀ : Finset G) (B₀ : Set X)
    (C : Castle G X F δ) (hFol : Group.IsFolnerInvariant F δ S₀) (hMeas : MeasurableSet B₀)
    (hLvl : (S₀ : Set G).PairwiseDisjoint (fun s ↦ s • B₀))
    (hDisj : Disjoint (⋃ s ∈ S₀, s • B₀) C.support) :
    (Castle.cons S₀ B₀ C hFol hMeas hLvl hDisj).support = (⋃ s ∈ S₀, s • B₀) ∪ C.support := by
  ext x; simp only [Castle.support, Castle.cons, mem_iUnion, mem_union]
  exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ Or.inl (by simpa using h0))
      (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) i hi,
    fun h ↦ h.elim (fun h0 ↦ ⟨0, by simpa using h0⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, by simpa using hj⟩⟩

private lemma Castle.exists_ofFinset {α : Type*} {F : Finset G} {δ : ℝ} (I : Finset α)
    (S : α → Finset G) (B : α → Set X) (hFol : ∀ a ∈ I, Group.IsFolnerInvariant F δ (S a))
    (hMeas : ∀ a ∈ I, MeasurableSet (B a))
    (hLvl : ∀ a ∈ I, (S a : Set G).PairwiseDisjoint (fun s ↦ s • B a))
    (hDisj : (I : Set α).PairwiseDisjoint (fun a ↦ ⋃ s ∈ S a, s • B a)) :
    ∃ C : Castle G X F δ, C.support = ⋃ a ∈ I, ⋃ s ∈ S a, s • B a := by
  classical
  induction I using Finset.cons_induction with
  | empty => exact ⟨Castle.empty G X F δ, by simp [Castle.support_empty]⟩
  | cons a J haJ ih =>
      obtain ⟨CJ, hCJ⟩ := ih (fun b hb ↦ hFol b (Finset.mem_cons_of_mem hb))
        (fun b hb ↦ hMeas b (Finset.mem_cons_of_mem hb))
        (fun b hb ↦ hLvl b (Finset.mem_cons_of_mem hb))
        (hDisj.subset fun _ hb ↦ Finset.mem_cons_of_mem hb)
      have hDisj_a : Disjoint (⋃ s ∈ S a, s • B a) CJ.support := by
        rw [hCJ, Set.disjoint_iUnion₂_right]
        exact fun b hb ↦ hDisj (Finset.mem_cons_self a J) (Finset.mem_cons_of_mem hb)
          (fun heq ↦ haJ (heq ▸ hb))
      exact ⟨Castle.cons (S a) (B a) CJ (hFol a (Finset.mem_cons_self a J))
        (hMeas a (Finset.mem_cons_self a J)) (hLvl a (Finset.mem_cons_self a J)) hDisj_a,
        by rw [Castle.support_cons, hCJ, Finset.cons_eq_insert, Finset.set_biUnion_insert]⟩

private lemma Castle.exists_append {F : Finset G} {δ : ℝ} :
    ∀ (r : ℕ) (C₁ C₂ : Castle G X F δ), C₁.numTowers = r → Disjoint C₁.support C₂.support →
      ∃ C : Castle G X F δ, C.support = C₁.support ∪ C₂.support := by
  intro r; induction r with
  | zero =>
      rintro ⟨n, _, _, _, _, _, _⟩ C₂ hn _
      cases hn
      exact ⟨C₂, by simp [Castle.support]⟩
  | succ r ih =>
      rintro ⟨n, S₁, B₁, hF₁, hM₁, hL₁, hD₁⟩ C₂ hn hDisj
      cases hn
      let tail : Castle G X F δ := ⟨r, fun i ↦ S₁ i.succ, fun i ↦ B₁ i.succ, fun i ↦ hF₁ i.succ,
        fun i ↦ hM₁ i.succ, fun i ↦ hL₁ i.succ,
        fun _ _ hij ↦ hD₁ (fun heq ↦ hij (Fin.succ_inj.mp heq))⟩
      have hsupp : (Castle.mk (r + 1) S₁ B₁ hF₁ hM₁ hL₁ hD₁).support =
          (⋃ s ∈ S₁ 0, s • B₁ 0) ∪ tail.support := by
        ext x; simp only [Castle.support, tail, mem_iUnion, mem_union]
        exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi,
          fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
      obtain ⟨C_rec, hC_rec⟩ := ih tail C₂ rfl (hDisj.mono_left (hsupp ▸ subset_union_right))
      have h0_rec : Disjoint (⋃ s ∈ S₁ 0, s • B₁ 0) C_rec.support := by
        rw [hC_rec]
        exact (Set.disjoint_iUnion_right.mpr fun j ↦ hD₁ (Fin.succ_ne_zero j).symm).union_right
          (hDisj.mono_left (hsupp ▸ subset_union_left))
      exact ⟨Castle.cons (S₁ 0) (B₁ 0) C_rec (hF₁ 0) (hM₁ 0) (hL₁ 0) h0_rec,
        by rw [Castle.support_cons, hC_rec, hsupp, union_assoc]⟩

private def Castle.trim [MeasurableConstSMul G X] {F : Finset G} {δ : ℝ}
    (C : Castle G X F δ) (W : Set X) (hW : MeasurableSet W) : Castle G X F δ where
  numTowers := C.numTowers
  shape := C.shape
  base i := C.base i \ ⋃ s ∈ C.shape i, s⁻¹ • W
  isFolner := C.isFolner
  measurableBase i := (C.measurableBase i).diff
    (MeasurableSet.biUnion (C.shape i).countable_toSet fun s _ ↦ hW.const_smul s⁻¹)
  disjointLevels i _ hs₁ _ hs₂ hne :=
    (C.disjointLevels i hs₁ hs₂ hne).mono (smul_set_mono sdiff_subset) (smul_set_mono sdiff_subset)
  disjointTowers _ _ hij := (C.disjointTowers hij).mono
    (iUnion₂_mono fun _ _ ↦ smul_set_mono sdiff_subset)
    (iUnion₂_mono fun _ _ ↦ smul_set_mono sdiff_subset)

private lemma Castle.disjoint_trim_support [MeasurableConstSMul G X] {F : Finset G} {δ : ℝ}
    (C : Castle G X F δ) (W : Set X) (hW : MeasurableSet W) :
    Disjoint (C.trim W hW).support W := by
  refine Set.disjoint_left.mpr fun z hz hzW ↦ ?_
  rcases mem_iUnion.mp hz with ⟨i, hzi⟩; rcases mem_iUnion₂.mp hzi with ⟨s, hs, y, hy, rfl⟩
  exact hy.2 (mem_iUnion₂.mpr ⟨s, hs, s • y, hzW, inv_smul_smul s y⟩)

end CastleOps

section CastleOverwriteStep

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
  [MeasurableSpace.CountablySeparated X] (m : Measure X) [IsProbabilityMeasure m]
  [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X m]

private lemma exists_vSeq_truncation [MulAction.IsEssentiallyFree G X m]
    {F₁ T : Finset G} {δ η₀ θ : ℝ}
    (hη0 : 0 < η₀) (hη_half : η₀ ≤ 1 / 2) (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2)
    (hT_F1 : Group.IsFolnerInvariant F₁ θ T)
    (hKS : ∀ {T S' : Finset G}, Group.IsFolnerInvariant F₁ θ T → S' ⊆ T →
      (1 - θ) * (T.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant F₁ δ S')
    {R : Set X} (hR_meas : MeasurableSet R) (hR_ge : η₀ ≤ m.real R) :
    ∃ (M : ℕ) (B_seq : ℕ → Set X) (W_castle : Castle G X F₁ δ),
      MeasurableSet W_castle.support ∧
      W_castle.support = (⋃ n ∈ Finset.range M, ⋃ t ∈ T, t • B_seq n) ∧
      (T.card : ℝ) * (∑ n ∈ Finset.range M, m.real (B_seq n)) ≤ 2 ∧
      θ * η₀ ^ 2 / 16 < m.real (W_castle.support ∩ R) := by
  classical
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT_F1.nonempty.card_pos
  have huniv_one : m.real (Set.univ : Set X) = 1 := by simp [measureReal_def]
  obtain ⟨C_cov, hC_meas, _, hC_union, hC_disj⟩ :=
    exists_disjointifying_cover (G := G) (X := X) T
  let bOf (n : ℕ) (V : Set X) : Set X :=
    countGeSet (countGeSet (C_cov n) (R \ V) T ((η₀ / 2) * (T.card : ℝ)))
      Vᶜ T ((1 - θ) * (T.card : ℝ))
  let V_seq : ℕ → Set X := fun n ↦ Nat.rec ∅ (fun k Vk ↦ Vk ∪ ⋃ t ∈ T, t • bOf k Vk) n
  have hV_succ (n : ℕ) : V_seq (n + 1) = V_seq n ∪ ⋃ t ∈ T, t • bOf n (V_seq n) := rfl
  let B_seq (n : ℕ) : Set X := bOf n (V_seq n)
  have hVB_meas : ∀ n, MeasurableSet (V_seq n) ∧ MeasurableSet (B_seq n) := fun n ↦ by
    induction n with
    | zero =>
        have hV0 : MeasurableSet (V_seq 0) := MeasurableSet.empty
        exact ⟨hV0, measurableSet_countGeSet
          (measurableSet_countGeSet (hC_meas 0) (hR_meas.diff hV0) T _) hV0.compl T _⟩
    | succ k ih =>
        have hVk1 : MeasurableSet (V_seq (k + 1)) :=
          ih.1.union (MeasurableSet.biUnion T.countable_toSet fun t _ ↦ ih.2.const_smul t)
        exact ⟨hVk1, measurableSet_countGeSet
          (measurableSet_countGeSet (hC_meas (k + 1)) (hR_meas.diff hVk1) T _) hVk1.compl T _⟩
  have hV_meas (n : ℕ) : MeasurableSet (V_seq n) := (hVB_meas n).1
  have hB_meas (n : ℕ) : MeasurableSet (B_seq n) := (hVB_meas n).2
  have hB_sub_cov (n : ℕ) : B_seq n ⊆ C_cov n :=
    (countGeSet_subset _ _ _ _).trans (countGeSet_subset _ _ _ _)
  have hV_mono : Monotone V_seq := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  let W_step (n : ℕ) : Set X := V_seq (n + 1) \ V_seq n
  let adm : Finset (Finset G) :=
    T.powerset.filter (fun S' ↦ (1 - θ) * (T.card : ℝ) ≤ (S'.card : ℝ))
  have hstep : ∀ n : ℕ, (∃ Cs : Castle G X F₁ δ, Cs.support = W_step n) ∧
      (1 / 2 : ℝ) * (T.card : ℝ) * m.real (B_seq n) ≤ m.real (W_step n) ∧
      (η₀ / 2) * m.real (W_step n) ≤ m.real (W_step n ∩ R) := fun n ↦ by
    let piece (S' : Finset G) : Set X :=
      hitPiece (countGeSet (C_cov n) (R \ V_seq n) T ((η₀ / 2) * (T.card : ℝ))) (V_seq n)ᶜ T S'
    have hpiece_sub (S' : Finset G) : piece S' ⊆ C_cov n :=
      (inter_subset_left.trans inter_subset_left).trans (countGeSet_subset _ _ _ _)
    have hpiece_meas : ∀ S' ∈ adm, MeasurableSet (piece S') := fun S' _ ↦
      measurableSet_hitPiece
        (measurableSet_countGeSet (hC_meas n) (hR_meas.diff (hV_meas n)) T _)
        (hV_meas n).compl T S'
    have hpiece_fol : ∀ S' ∈ adm, Group.IsFolnerInvariant F₁ δ S' := fun S' hS' ↦
      hKS hT_F1 (Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1) (Finset.mem_filter.mp hS').2
    have hpiece_lvl : ∀ S' ∈ adm, (S' : Set G).PairwiseDisjoint (fun t ↦ t • piece S') :=
      fun S' hS' t₁ ht₁ t₂ ht₂ hne ↦ by
        have hST : S' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
        exact (hC_disj n (hST ht₁) (hST ht₂) hne).mono
          (smul_set_mono (hpiece_sub S')) (smul_set_mono (hpiece_sub S'))
    have hpiece_disj : (adm : Set (Finset G)).PairwiseDisjoint
        (fun S' ↦ ⋃ t ∈ S', t • piece S') := fun S₁ hS₁ S₂ hS₂ hne ↦ by
      have hS₁T : S₁ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hS₂T : S₂ ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      refine Set.disjoint_iUnion₂_left.mpr fun t₁ ht₁ ↦
        Set.disjoint_iUnion₂_right.mpr fun t₂ ht₂ ↦ ?_
      by_cases ht_eq : t₁ = t₂
      · subst ht_eq; refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
        rcases hz₁ with ⟨x₁, hx₁, rfl⟩; rcases hz₂ with ⟨x₂, hx₂, hzx⟩
        have hx_eq : x₁ = x₂ := smul_left_cancel t₁ hzx.symm
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_hitPiece _ _ T (Finset.mem_filter.mp hS₁).1
            (Finset.mem_filter.mp hS₂).1 hne) hx₁ (hx_eq ▸ hx₂)
      · exact (hC_disj n (hS₁T ht₁) (hS₂T ht₂) ht_eq).mono
          (smul_set_mono (hpiece_sub S₁)) (smul_set_mono (hpiece_sub S₂))
    have hW_eq : (⋃ S' ∈ adm, ⋃ t ∈ S', t • piece S') = W_step n := by
      ext z; simp only [mem_iUnion, W_step, hV_succ n, Set.mem_sdiff, mem_union]; refine ⟨?_, ?_⟩
      · rintro ⟨S', hS', t, htS', x, hx, rfl⟩
        have hST : S' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
        exact ⟨Or.inr ⟨t, hST htS', x, mem_iUnion₂.mpr ⟨S', hS', hx⟩, rfl⟩,
          ((mem_hitPiece_iff hST).mp hx).2 t (hST htS') |>.mpr htS'⟩
      · rintro ⟨hV | ⟨t, htT, x, hxB, rfl⟩, hnotV⟩
        · exact (hnotV hV).elim
        · rcases mem_iUnion₂.mp hxB with ⟨S', hS', hxP⟩
          have hST : S' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
          exact ⟨S', hS', t, ((mem_hitPiece_iff hST).mp hxP).2 t htT |>.mp hnotV, x, hxP, rfl⟩
    obtain ⟨Cs, hCs⟩ := Castle.exists_ofFinset adm id piece hpiece_fol hpiece_meas hpiece_lvl
      hpiece_disj
    have hB_sum : m.real (B_seq n) = ∑ S' ∈ adm, m.real (piece S') :=
      measureReal_biUnion_finset
        ((pairwiseDisjoint_hitPiece _ _ T).subset (Finset.filter_subset _ _)) hpiece_meas
        (fun _ _ ↦ measure_ne_top m _)
    have hW_sum : m.real (W_step n) = ∑ S' ∈ adm, (S'.card : ℝ) * m.real (piece S') := by
      rw [← hW_eq, measureReal_biUnion_finset hpiece_disj
        (fun S' hS' ↦ MeasurableSet.biUnion S'.countable_toSet fun t _ ↦
          (hpiece_meas S' hS').const_smul t)
        (fun _ _ ↦ measure_ne_top m _)]
      exact Finset.sum_congr rfl fun S' hS' ↦
        measureReal_biUnion_smul_eq m (hpiece_meas S' hS') (hpiece_lvl S' hS')
    have hhalf_B : (1 / 2 : ℝ) * (T.card : ℝ) * m.real (B_seq n) ≤ m.real (W_step n) := by
      rw [hB_sum, Finset.mul_sum, hW_sum]
      refine Finset.sum_le_sum fun S' hS' ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      exact (mul_le_mul_of_nonneg_right (by linarith) hT_pos.le).trans (Finset.mem_filter.mp hS').2
    have hW_sub_TB : W_step n ⊆ ⋃ t ∈ T, t • B_seq n := fun _ hz ↦ hz.1.resolve_left hz.2
    have hW_le_TB : m.real (W_step n) ≤ (T.card : ℝ) * m.real (B_seq n) := by
      refine (measureReal_mono hW_sub_TB (measure_ne_top m _)).trans ?_
      refine (measureReal_biUnion_finset_le T (fun t ↦ t • B_seq n)).trans_eq ?_
      have hsm : ∀ t ∈ T, m.real (t • B_seq n) = m.real (B_seq n) := fun _ _ ↦ by
        simp only [measureReal_def, measure_smul]
      rw [Finset.sum_congr rfl hsm, Finset.sum_const, nsmul_eq_mul]
    have hWR_eq : W_step n ∩ R = ⋃ t ∈ T, t • (B_seq n ∩ (t • ·) ⁻¹' (R \ V_seq n)) := by
      ext z
      simp only [W_step, hV_succ n, mem_inter_iff, Set.mem_sdiff, mem_union, mem_iUnion,
        mem_smul_set, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hV | ⟨t, htT, x, hxB, rfl⟩, hnotV⟩, hzR⟩
        · exact (hnotV hV).elim
        · exact ⟨t, htT, x, ⟨hxB, hzR, hnotV⟩, rfl⟩
      · rintro ⟨t, htT, x, ⟨hxB, htxR, hnotV⟩, rfl⟩
        exact ⟨⟨Or.inr ⟨t, htT, x, hxB, rfl⟩, hnotV⟩, htxR⟩
    have hWR_disj : (T : Set G).PairwiseDisjoint
        (fun t ↦ t • (B_seq n ∩ (t • ·) ⁻¹' (R \ V_seq n))) :=
      fun _ ht₁ _ ht₂ hne ↦ (hC_disj n ht₁ ht₂ hne).mono
        (smul_set_mono (inter_subset_left.trans (hB_sub_cov n)))
        (smul_set_mono (inter_subset_left.trans (hB_sub_cov n)))
    have hWR_sum : m.real (W_step n ∩ R) =
        ∑ t ∈ T, m.real (B_seq n ∩ (t • ·) ⁻¹' (R \ V_seq n)) := by
      rw [hWR_eq, measureReal_biUnion_finset hWR_disj
        (fun t _ ↦ ((hB_meas n).inter ((hR_meas.diff (hV_meas n)).preimage
          (measurable_const_smul t))).const_smul t)
        (fun _ _ ↦ measure_ne_top m _)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [measureReal_def, measure_smul]
    have hlow := mul_measureReal_le_sum_of_subset_countGeSet m (hB_meas n)
      (hR_meas.diff (hV_meas n)) T (countGeSet_subset _ _ _ _)
    refine ⟨⟨Cs, hCs.trans hW_eq⟩, hhalf_B, ?_⟩
    calc (η₀ / 2) * m.real (W_step n)
        ≤ (η₀ / 2) * ((T.card : ℝ) * m.real (B_seq n)) :=
          mul_le_mul_of_nonneg_left hW_le_TB (by positivity)
      _ = (η₀ / 2) * (T.card : ℝ) * m.real (B_seq n) := by ring
      _ ≤ m.real (W_step n ∩ R) := hWR_sum ▸ hlow
  have hV_step_union (n : ℕ) : V_seq (n + 1) = V_seq n ∪ W_step n := by
    ext x; simp only [W_step, hV_succ n, mem_union, Set.mem_sdiff]; tauto
  have hpref : ∀ M : ℕ, ∃ Cp : Castle G X F₁ δ, Cp.support = V_seq M := fun M ↦ by
    induction M with
    | zero => exact ⟨Castle.empty G X F₁ δ, Castle.support_empty G X F₁ δ⟩
    | succ n ih =>
        obtain ⟨Cp, hCp⟩ := ih; obtain ⟨Cs, hCs⟩ := (hstep n).1
        obtain ⟨C_app, hC_app⟩ := Castle.exists_append Cp.numTowers Cp Cs rfl
          (by rw [hCp, hCs]; exact disjoint_sdiff_self_right)
        exact ⟨C_app, hC_app.trans (by rw [hCp, hCs, ← hV_step_union])⟩
  let V_inf : Set X := ⋃ n : ℕ, V_seq n
  have hV_inf_meas : MeasurableSet V_inf := MeasurableSet.iUnion hV_meas
  have hV_inf_R_ge : (η₀ / 2) * m.real V_inf ≤ m.real (V_inf ∩ R) := by
    have hVM : ∀ M : ℕ, (η₀ / 2) * m.real (V_seq M) ≤ m.real (V_seq M ∩ R) := fun M ↦ by
      induction M with
      | zero => simp [V_seq]
      | succ k ih =>
          have hW_m : MeasurableSet (W_step k) := (hV_meas (k + 1)).diff (hV_meas k)
          have h1 : m.real (V_seq (k + 1)) = m.real (V_seq k) + m.real (W_step k) := by
            rw [hV_step_union k]; exact measureReal_union disjoint_sdiff_self_right hW_m
              (measure_ne_top m _) (measure_ne_top m _)
          have h2 : m.real (V_seq (k + 1) ∩ R) =
              m.real (V_seq k ∩ R) + m.real (W_step k ∩ R) := by
            rw [hV_step_union k, union_inter_distrib_right]
            exact measureReal_union
              (disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left)
              (hW_m.inter hR_meas) (measure_ne_top m _) (measure_ne_top m _)
          rw [h1, mul_add, h2]; linarith [(hstep k).2.2]
    refine le_of_tendsto' (((ENNReal.tendsto_toReal (measure_ne_top m V_inf)).comp
      (tendsto_measure_iUnion_atTop hV_mono)).const_mul (η₀ / 2)) fun M ↦ (hVM M).trans ?_
    exact measureReal_mono (inter_subset_inter_left R (subset_iUnion V_seq M)) (measure_ne_top m _)
  let X₀ : Set X := freeLocus G X
  have hX₀_meas : MeasurableSet X₀ := measurableSet_freeLocus
  let A_good : Set X := countGeSet X₀ V_infᶜ T ((1 - θ) * (T.card : ℝ))
  have hA_good_meas : MeasurableSet A_good :=
    measurableSet_countGeSet hX₀_meas hV_inf_meas.compl T _
  let A₁ : Set X := X₀ \ A_good
  have hA₁_meas : MeasurableSet A₁ := hX₀_meas.diff hA_good_meas
  have hA_good_disj : Disjoint A_good (countGeSet X₀ (R \ V_inf) T ((η₀ / 2) * (T.card : ℝ))) := by
    refine Set.disjoint_left.mpr fun x hx_good hx_R ↦ ?_
    have hx_free : x ∈ freeLocus G X := countGeSet_subset _ _ _ _ hx_good
    rw [← hC_union] at hx_free; obtain ⟨n, hxCn⟩ := mem_iUnion.mp hx_free
    have hx_R_n : x ∈ countGeSet (C_cov n) (R \ V_seq n) T ((η₀ / 2) * (T.card : ℝ)) := by
      have hx_R' := countGeSet_mono_set X₀
        (sdiff_subset_sdiff Subset.rfl (subset_iUnion V_seq n)) T _ hx_R
      rcases mem_iUnion₂.mp hx_R' with ⟨S', hS', hxP⟩
      have hST : S' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
      exact mem_iUnion₂.mpr ⟨S', hS',
        (mem_hitPiece_iff hST).mpr ⟨hxCn, ((mem_hitPiece_iff hST).mp hxP).2⟩⟩
    have hxB : x ∈ B_seq n := by
      have hx_g' := countGeSet_mono_set X₀ (compl_subset_compl.mpr (subset_iUnion V_seq n)) T _
        hx_good
      rcases mem_iUnion₂.mp hx_g' with ⟨S', hS', hxP⟩
      have hST : S' ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
      exact mem_iUnion₂.mpr ⟨S', hS',
        (mem_hitPiece_iff hST).mpr ⟨hx_R_n, ((mem_hitPiece_iff hST).mp hxP).2⟩⟩
    rcases mem_iUnion₂.mp hx_good with ⟨S', hS', hxP⟩
    rcases Finset.mem_filter.mp hS' with ⟨hSP, hScard⟩
    have hST : S' ⊆ T := Finset.mem_powerset.mp hSP
    have hS'_emp : S' = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]; intro htS'
      exact (((mem_hitPiece_iff hST).mp hxP).2 t (hST htS') |>.mpr htS')
        (subset_iUnion V_seq (n + 1) (Or.inr (mem_iUnion₂.mpr ⟨t, hST htS', x, hxB, rfl⟩)))
    rw [hS'_emp, Finset.card_empty, Nat.cast_zero] at hScard
    linarith [mul_pos (by linarith : 0 < 1 - θ) hT_pos]
  have hA₁_bound : θ * m.real A₁ ≤ m.real V_inf := by
    have hsub_V : A₁ ⊆ countGeSet X₀ V_inf T (θ * (T.card : ℝ)) := by
      rintro x ⟨hxX₀, hx_not⟩
      rcases mem_iUnion₂.mp ((biUnion_hitPiece X₀ V_infᶜ T).symm ▸ hxX₀) with ⟨S₁, hS₁P, hx₁⟩
      have hS₁T : S₁ ⊆ T := Finset.mem_powerset.mp hS₁P
      have hS₁_lt : (S₁.card : ℝ) < (1 - θ) * (T.card : ℝ) := by
        by_contra hge; push Not at hge
        exact hx_not (mem_iUnion₂.mpr ⟨S₁, Finset.mem_filter.mpr ⟨hS₁P, hge⟩, hx₁⟩)
      have hadd : ((T \ S₁).card : ℝ) + (S₁.card : ℝ) = (T.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hS₁T
      refine mem_iUnion₂.mpr ⟨T \ S₁, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, by linarith⟩,
        (mem_hitPiece_iff Finset.sdiff_subset).mpr ⟨hxX₀, fun t htT ↦ ?_⟩⟩
      simp only [Finset.mem_sdiff, htT, true_and, ← ((mem_hitPiece_iff hS₁T).mp hx₁).2 t htT,
        mem_compl_iff, not_not]
    have hlow := mul_measureReal_le_sum_of_subset_countGeSet m hA₁_meas hV_inf_meas T hsub_V
    have hupp : (∑ t ∈ T, m.real (A₁ ∩ (t • ·) ⁻¹' V_inf)) ≤ (T.card : ℝ) * m.real V_inf := by
      refine (Finset.sum_le_sum fun t _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      have hpre : m.real ((t • ·) ⁻¹' V_inf) = m.real V_inf := by
        simp only [measureReal_def, measure_preimage_smul]
      exact (measureReal_mono inter_subset_right (measure_ne_top m _)).trans_eq hpre
    nlinarith [hlow.trans hupp]
  have hRV_bound : m.real (R \ V_inf) ≤ m.real A₁ + η₀ / 2 := by
    let E₀ : Set X := R \ V_inf
    have hE₀_meas : MeasurableSet E₀ := hR_meas.diff hV_inf_meas
    have hX₀_hit (t : G) : m.real (X₀ ∩ (t • ·) ⁻¹' E₀) = m.real E₀ := by
      have himg : t • (X₀ ∩ (t • ·) ⁻¹' E₀) = X₀ ∩ E₀ := by
        ext y; simp only [mem_smul_set, mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨x, ⟨hx₀, htx⟩, hxy⟩ ↦ ⟨hxy ▸ (smul_mem_freeLocus_iff t x).mpr hx₀, hxy ▸ htx⟩,
          fun ⟨hy₀, hyE⟩ ↦ ⟨t⁻¹ • y, ⟨(smul_mem_freeLocus_iff t⁻¹ y).mpr hy₀,
            by simpa [smul_inv_smul] using hyE⟩, smul_inv_smul t y⟩⟩
      have hsm : m.real (X₀ ∩ (t • ·) ⁻¹' E₀) = m.real (X₀ ∩ E₀) := by
        rw [← himg]; simp only [measureReal_def, measure_smul]
      have hsub_compl : E₀ \ (X₀ ∩ E₀) ⊆ X₀ᶜ := fun _ hy hx₀ ↦ hy.2 ⟨hx₀, hy.1⟩
      have hdiff0 : m.real (E₀ \ (X₀ ∩ E₀)) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top m _)).mpr
          (measure_mono_null hsub_compl
            MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero)
      have hsd := measureReal_sdiff (inter_subset_right : X₀ ∩ E₀ ⊆ E₀)
        (hX₀_meas.inter hE₀_meas) (measure_ne_top m _)
      linarith
    have hsplit_t (t : G) : m.real (X₀ ∩ (t • ·) ⁻¹' E₀) =
        m.real (A₁ ∩ (t • ·) ⁻¹' E₀) + m.real (A_good ∩ (t • ·) ⁻¹' E₀) := by
      rw [← sdiff_union_of_subset (countGeSet_subset X₀ V_infᶜ T ((1 - θ) * (T.card : ℝ))),
        union_inter_distrib_right]
      exact measureReal_union
        (disjoint_sdiff_self_left.mono inter_subset_left inter_subset_left)
        (hA_good_meas.inter (hE₀_meas.preimage (measurable_const_smul t)))
        (measure_ne_top m _) (measure_ne_top m _)
    have hsum_A₁ : (∑ t ∈ T, m.real (A₁ ∩ (t • ·) ⁻¹' E₀)) ≤ (T.card : ℝ) * m.real A₁ :=
      (Finset.sum_le_sum fun _ _ ↦
        measureReal_mono inter_subset_left (measure_ne_top m _)).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsum_Ag : (∑ t ∈ T, m.real (A_good ∩ (t • ·) ⁻¹' E₀)) ≤ (η₀ / 2) * (T.card : ℝ) := by
      refine (sum_le_mul_measureReal_of_disjoint_countGeSet m hA_good_meas hE₀_meas
        (countGeSet_subset _ _ _ _) T hA_good_disj).trans ?_
      exact mul_le_of_le_one_right (by positivity)
        ((measureReal_mono (subset_univ _) (measure_ne_top m _)).trans_eq huniv_one)
    have hlhs : (∑ t ∈ T, m.real (X₀ ∩ (t • ·) ⁻¹' E₀)) = (T.card : ℝ) * m.real E₀ := by
      rw [Finset.sum_congr rfl fun t _ ↦ hX₀_hit t, Finset.sum_const, nsmul_eq_mul]
    have hcomb : (T.card : ℝ) * m.real E₀ ≤
        (T.card : ℝ) * m.real A₁ + (η₀ / 2) * (T.card : ℝ) := by
      rw [← hlhs, Finset.sum_congr rfl fun t _ ↦ hsplit_t t, Finset.sum_add_distrib]
      exact add_le_add hsum_A₁ hsum_Ag
    nlinarith
  have hV_inf_R_gt : θ * η₀ ^ 2 / 16 < m.real (V_inf ∩ R) := by
    have hR_split : m.real R = m.real (R \ V_inf) + m.real (V_inf ∩ R) := by
      have hun : R = (R \ V_inf) ∪ (V_inf ∩ R) := by
        ext x; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
      conv_lhs => rw [hun]
      exact measureReal_union (disjoint_sdiff_self_left.mono_right inter_subset_left)
        (hV_inf_meas.inter hR_meas) (measure_ne_top m _) (measure_ne_top m _)
    have hA₁_div : m.real A₁ ≤ m.real V_inf / θ := (le_div_iff₀ hθ0).mpr (by linarith)
    have hV_div : m.real V_inf ≤ (2 / η₀) * m.real (V_inf ∩ R) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη0]; linarith
    have hθ_η : 0 < θ * η₀ := mul_pos hθ0 hη0
    have hhalf_le : η₀ / 2 ≤ (1 + 2 / (θ * η₀)) * m.real (V_inf ∩ R) := by
      have h1 : m.real V_inf / θ ≤ (2 / (θ * η₀)) * m.real (V_inf ∩ R) :=
        (div_le_div_of_nonneg_right hV_div hθ0.le).trans_eq (by ring)
      linarith
    have hVR_pos : 0 < m.real (V_inf ∩ R) := by
      by_contra hle0
      have h0 : m.real (V_inf ∩ R) = 0 := le_antisymm (not_lt.mp hle0) measureReal_nonneg
      rw [h0, mul_zero] at hhalf_le; linarith
    have hfac : 1 + 2 / (θ * η₀) < 4 / (θ * η₀) := by
      have h1_lt : 1 < 2 / (θ * η₀) := (lt_div_iff₀ hθ_η).mpr (by nlinarith)
      linarith [show (4 : ℝ) / (θ * η₀) = 2 / (θ * η₀) + 2 / (θ * η₀) by ring]
    have hmul := mul_lt_mul_of_pos_left
      (hhalf_le.trans_lt (mul_lt_mul_of_pos_right hfac hVR_pos)) (by positivity : 0 < θ * η₀ / 4)
    have hrhs_eq : (θ * η₀ / 4) * ((4 / (θ * η₀)) * m.real (V_inf ∩ R)) = m.real (V_inf ∩ R) := by
      field_simp [hθ_η.ne']
    linarith [show θ * η₀ ^ 2 / 16 < (θ * η₀ / 4) * (η₀ / 2) by nlinarith]
  have htend_VR : Tendsto (fun M ↦ m.real (V_seq M ∩ R)) atTop (𝓝 (m.real (V_inf ∩ R))) := by
    have hun_VR : V_inf ∩ R = ⋃ M, V_seq M ∩ R := iUnion_inter R V_seq
    rw [hun_VR]
    exact (ENNReal.tendsto_toReal (measure_ne_top m _)).comp
      (tendsto_measure_iUnion_atTop fun _ _ hab ↦ inter_subset_inter_left R (hV_mono hab))
  obtain ⟨M, hM_gt⟩ := (htend_VR.eventually (Ioi_mem_nhds hV_inf_R_gt)).exists
  obtain ⟨W_castle, hW_supp⟩ := hpref M
  have hW_biU_all : ∀ k : ℕ, V_seq k = ⋃ n ∈ Finset.range k, ⋃ t ∈ T, t • B_seq n := fun k ↦ by
    induction k with
    | zero => simp [V_seq]
    | succ k ih =>
        rw [hV_succ k, show bOf k (V_seq k) = B_seq k from rfl, ih, Finset.range_add_one,
          Finset.set_biUnion_insert, union_comm]
  have hsum_B_le : (T.card : ℝ) * (∑ n ∈ Finset.range M, m.real (B_seq n)) ≤ 2 := by
    have hge_all : ∀ k : ℕ,
        (1 / 2 : ℝ) * (T.card : ℝ) * (∑ n ∈ Finset.range k, m.real (B_seq n)) ≤
          m.real (V_seq k) := fun k ↦ by
      induction k with
      | zero => simp [V_seq]
      | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, hV_step_union k,
            measureReal_union disjoint_sdiff_self_right ((hV_meas (k + 1)).diff (hV_meas k))
              (measure_ne_top m _) (measure_ne_top m _)]
          linarith [(hstep k).2.1]
    have hle1 : m.real (V_seq M) ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top m _)).trans_eq huniv_one
    linarith [hge_all M]
  exact ⟨M, B_seq, W_castle, hW_supp.symm ▸ hV_meas M, hW_supp.trans (hW_biU_all M), hsum_B_le,
    hW_supp.symm ▸ hM_gt⟩

private lemma exists_castle_step [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MulAction.IsEssentiallyFree G X m] (F₁ : Finset G) {δ η₀ θ : ℝ}
    (hη0 : 0 < η₀) (hη_half : η₀ ≤ 1 / 2) (hθ0 : 0 < θ) (hθ_half : θ < 1 / 2)
    (hKS : ∀ {T S' : Finset G}, Group.IsFolnerInvariant F₁ θ T → S' ⊆ T →
      (1 - θ) * (T.card : ℝ) ≤ (S'.card : ℝ) → Group.IsFolnerInvariant F₁ δ S')
    (C : Castle G X F₁ δ) (hR_ge : η₀ ≤ m.real (Set.univ \ C.support)) :
    ∃ C' : Castle G X F₁ δ, m.real C.support + θ * η₀ ^ 2 / 32 < m.real C'.support := by
  classical
  let R : Set X := Set.univ \ C.support
  have hR_meas : MeasurableSet R := MeasurableSet.univ.diff C.measurableSet_support
  let K : Finset G := insert 1 (Finset.univ.biUnion C.shape)
  let H₀ : Finset G := Finset.image₂ (· * ·) K (K.image (·⁻¹))
  let Δ : ℝ := θ * η₀ ^ 2 / 32
  have hΔ_pos : 0 < Δ := by positivity
  let α : ℝ := min θ (Δ / (2 * ((H₀.card : ℝ) + 1)))
  obtain ⟨T, hT_fol⟩ := Group.Amenable.exists_isFolnerInvariant
    (F₁ ∪ insert 1 (H₀.image (·⁻¹))) (lt_min hθ0 (by positivity) : 0 < α)
  have hT_F1 : Group.IsFolnerInvariant F₁ θ T :=
    (hT_fol.of_subset Finset.subset_union_left).mono_eps (min_le_left _ _)
  have hT_sdiff : ∀ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ) < α * (T.card : ℝ) := fun h hh ↦ by
    have hlt := (hT_fol.of_subset Finset.subset_union_right).ncard_sdiff_lt
      (Finset.mem_insert_self 1 _) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (·⁻¹) hh))
    rwa [← Finset.coe_smul_finset, ← Finset.coe_sdiff, Set.ncard_coe_finset] at hlt
  obtain ⟨M, B_seq, W_castle, hW_meas, hW_biU, hsum_B_le, hM_gt⟩ :=
    exists_vSeq_truncation m hη0 hη_half hθ0 hθ_half hT_F1 hKS hR_meas hR_ge
  let W : Set X := W_castle.support
  let C_trim : Castle G X F₁ δ := C.trim W hW_meas
  let delBase (i : Fin C.numTowers) : Set X := C.base i ∩ ⋃ s₀ ∈ C.shape i, s₀⁻¹ • W
  let U_del : Set X := ⋃ i : Fin C.numTowers, ⋃ s ∈ C.shape i, s • delBase i
  have hdel_sub : U_del \ W ⊆
      ⋃ h ∈ H₀, ⋃ t ∈ T \ (h⁻¹ • T), ⋃ n ∈ Finset.range M, (h * t) • B_seq n := by
    rintro z ⟨hz_del, hz_notW⟩
    rcases mem_iUnion.mp hz_del with ⟨i, hzi⟩
    rcases mem_iUnion₂.mp hzi with ⟨s, hs, y, ⟨_, hyW⟩, rfl⟩
    rcases mem_iUnion₂.mp hyW with ⟨s₀, hs₀, w, hwW, hsw⟩
    have hs₀y : s₀ • y = w := by rw [← hsw, smul_inv_smul]
    dsimp only [W] at hwW; rw [hW_biU] at hwW
    rcases mem_iUnion₂.mp hwW with ⟨n, hnM, hw_n⟩
    rcases mem_iUnion₂.mp hw_n with ⟨t, htT, x, hxB, htx⟩
    have htx' : t • x = w := htx
    have hy_eq : y = (s₀⁻¹ * t) • x := by rw [mul_smul, htx', ← hs₀y, inv_smul_smul]
    let h : G := s * s₀⁻¹
    have hhH₀ : h ∈ H₀ := Finset.mem_image₂.mpr
      ⟨s, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩),
        s₀⁻¹, Finset.mem_image_of_mem (·⁻¹)
          (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs₀⟩)), rfl⟩
    have hsy : s • y = (h * t) • x := by rw [hy_eq, ← mul_smul, ← mul_assoc]
    have ht_not : t ∉ h⁻¹ • T := fun ht_mem ↦ by
      rcases Finset.mem_smul_finset.mp ht_mem with ⟨u, huT, hhu⟩
      have hhu' : h⁻¹ * u = t := hhu
      have hht : h * t = u := by calc h * t = h * (h⁻¹ * u) := by rw [hhu']
        _ = u := by group
      have hinW : s • y ∈ W := by
        dsimp only [W]; rw [hsy, hht, hW_biU]
        exact mem_iUnion₂.mpr ⟨n, hnM, mem_iUnion₂.mpr ⟨u, huT, x, hxB, rfl⟩⟩
      exact hz_notW hinW
    exact mem_iUnion₂.mpr ⟨h, hhH₀, mem_iUnion₂.mpr
      ⟨t, Finset.mem_sdiff.mpr ⟨htT, ht_not⟩, mem_iUnion₂.mpr ⟨n, hnM, x, hxB, hsy.symm⟩⟩⟩
  have hdel_lt : m.real (U_del \ W) < Δ := by
    have hle1 : m.real (U_del \ W) ≤
        ∑ h ∈ H₀, ∑ t ∈ T \ (h⁻¹ • T), ∑ n ∈ Finset.range M, m.real ((h * t) • B_seq n) :=
      (measureReal_mono hdel_sub (measure_ne_top m _)).trans
        ((measureReal_biUnion_finset_le H₀ _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            measureReal_biUnion_finset_le _ _)))
    have hsm_eq :
        (∑ h ∈ H₀, ∑ t ∈ T \ (h⁻¹ • T), ∑ n ∈ Finset.range M, m.real ((h * t) • B_seq n)) =
          (∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ)) * (∑ n ∈ Finset.range M, m.real (B_seq n)) := by
      have hinner (g : G) : (∑ n ∈ Finset.range M, m.real (g • B_seq n)) =
          ∑ n ∈ Finset.range M, m.real (B_seq n) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [measureReal_def, measure_smul]
      simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    have hsum_h : (∑ h ∈ H₀, ((T \ (h⁻¹ • T)).card : ℝ)) ≤ (H₀.card : ℝ) * (α * (T.card : ℝ)) :=
      (Finset.sum_le_sum fun h hh ↦ (hT_sdiff h hh).le).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hprod_le : m.real (U_del \ W) ≤ 2 * (H₀.card : ℝ) * α := by
      calc m.real (U_del \ W)
          ≤ ((H₀.card : ℝ) * (α * (T.card : ℝ))) * (∑ n ∈ Finset.range M, m.real (B_seq n)) :=
            (hle1.trans_eq hsm_eq).trans (mul_le_mul_of_nonneg_right hsum_h
              (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
        _ = (H₀.card : ℝ) * α * ((T.card : ℝ) * ∑ n ∈ Finset.range M, m.real (B_seq n)) := by ring
        _ ≤ (H₀.card : ℝ) * α * 2 := mul_le_mul_of_nonneg_left hsum_B_le (by positivity)
        _ = 2 * (H₀.card : ℝ) * α := by ring
    have hden_pos : 0 < 2 * ((H₀.card : ℝ) + 1) := by positivity
    refine hprod_le.trans_lt ?_
    calc 2 * (H₀.card : ℝ) * α
        ≤ 2 * (H₀.card : ℝ) * (Δ / (2 * ((H₀.card : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ < 2 * ((H₀.card : ℝ) + 1) * (Δ / (2 * ((H₀.card : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hΔ_pos hden_pos)
      _ = Δ := by field_simp [hden_pos.ne']
  obtain ⟨C', hC'_supp⟩ := Castle.exists_append C_trim.numTowers C_trim W_castle rfl
    (C.disjoint_trim_support W hW_meas)
  refine ⟨C', ?_⟩
  have hU_split : C.support = C_trim.support ∪ U_del := by
    ext z; simp only [Castle.support, C_trim, Castle.trim, U_del, delBase, mem_union]
    refine ⟨fun hz ↦ ?_, ?_⟩
    · rcases mem_iUnion.mp hz with ⟨i, hzi⟩; rcases mem_iUnion₂.mp hzi with ⟨s, hs, y, hyB, rfl⟩
      by_cases hyW : y ∈ ⋃ s₀ ∈ C.shape i, s₀⁻¹ • W
      · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨s, hs, y, ⟨hyB, hyW⟩, rfl⟩⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨s, hs, y, ⟨hyB, hyW⟩, rfl⟩⟩)
    · rintro (hz | hz) <;>
      · rcases mem_iUnion.mp hz with ⟨i, hzi⟩
        rcases mem_iUnion₂.mp hzi with ⟨s, hs, y, ⟨hyB, _⟩, rfl⟩
        exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨s, hs, y, hyB, rfl⟩⟩
  have hcov_UW : C.support ∪ W = C'.support ∪ (U_del \ W) := by
    rw [hC'_supp, hU_split]; ext z; simp only [mem_union, Set.mem_sdiff]; tauto
  have hUW_eq : m.real (C.support ∪ W) = m.real C.support + m.real (W ∩ R) := by
    rw [show C.support ∪ W = C.support ∪ (W ∩ R) by
      ext z; simp only [R, mem_union, mem_inter_iff, Set.mem_sdiff, mem_univ, true_and]; tauto]
    exact measureReal_union (disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2 h1)
      (hW_meas.inter hR_meas) (measure_ne_top m _) (measure_ne_top m _)
  have hUW_le : m.real (C.support ∪ W) ≤ m.real C'.support + m.real (U_del \ W) := by
    rw [hcov_UW]; exact measureReal_union_le _ _
  have h2Δ : 2 * Δ < m.real (W ∩ R) := by dsimp [Δ, W]; linarith [hM_gt]
  dsimp only [Δ] at hdel_lt h2Δ; linarith

end CastleOverwriteStep

/-- **Ornstein–Weiss measurable castle covering**: for any essentially free probability-preserving
action of a countable discrete amenable group `G` on a countably separated probability space
`(X, m)`, any finite subset `F : Finset G`, and any tolerances `δ > 0` and `η > 0`, there exists a
finite measurable `(F, δ)`-invariant castle of pairwise disjoint towers covering `(X, m)` up to
measure strictly greater than `1 - η`. -/
theorem exists_disjoint_folnerCastle_measureReal_gt
    {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X m]
    [MulAction.IsEssentiallyFree G X m]
    (F : Finset G) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (r : ℕ) (S : Fin r → Finset G) (B : Fin r → Set X),
      (∀ i, Group.IsFolnerInvariant F δ (S i)) ∧
      (∀ i, MeasurableSet (B i)) ∧
      (∀ i, ((S i : Set G)).PairwiseDisjoint (fun s ↦ s • B i)) ∧
      Pairwise (fun i j ↦ Disjoint (⋃ s ∈ S i, s • B i) (⋃ s ∈ S j, s • B j)) ∧
      1 - η < m.real (⋃ i : Fin r, ⋃ s ∈ S i, s • B i) := by
  let η₀ : ℝ := min η (1 / 2)
  have hη0 : 0 < η₀ := lt_min hη (by norm_num)
  have hη_half : η₀ ≤ 1 / 2 := min_le_right _ _
  let F₁ : Finset G := by classical exact insert 1 F
  obtain ⟨θ, hθ0, hθ_half, hKS⟩ := Group.exists_isFolnerInvariant_of_subset_card_ge F₁ hδ
  let Δ : ℝ := θ * η₀ ^ 2 / 32
  have hΔ_pos : 0 < Δ := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / Δ)
  have hiter : ∀ k : ℕ,
      (∃ C : Castle G X F₁ δ, m.real (Set.univ \ C.support) < η₀) ∨
      (∃ C : Castle G X F₁ δ, (k : ℝ) * Δ ≤ m.real C.support) := fun k ↦ by
    induction k with
    | zero => exact Or.inr ⟨Castle.empty G X F₁ δ, by simp [Castle.support_empty]⟩
    | succ k ih =>
        rcases ih with hdone | ⟨C, hC_ge⟩
        · exact Or.inl hdone
        · by_cases hrem : m.real (Set.univ \ C.support) < η₀
          · exact Or.inl ⟨C, hrem⟩
          · obtain ⟨C', hC'⟩ := exists_castle_step m F₁ hη0 hη_half hθ0 hθ_half hKS C
              (not_lt.mp hrem)
            have hC'_Δ : m.real C.support + Δ < m.real C'.support := hC'
            exact Or.inr ⟨C', by push_cast; linarith⟩
  rcases hiter N with ⟨C, hrem⟩ | ⟨C, hC_ge⟩
  · refine ⟨C.numTowers, C.shape, C.base, fun i ↦ ?_, C.measurableBase, C.disjointLevels,
      C.disjointTowers, ?_⟩
    · have hsub : F ⊆ F₁ := by dsimp [F₁]; classical exact Finset.subset_insert 1 F
      exact (C.isFolner i).of_subset hsub
    · change 1 - η < m.real C.support
      have hsdiff := measureReal_sdiff (subset_univ C.support) C.measurableSet_support
        (measure_ne_top m _)
      have huniv : m.real Set.univ = 1 := by simp [measureReal_def]
      linarith [min_le_left η (1 / 2)]
  · exfalso
    have huniv : m.real Set.univ = 1 := by simp [measureReal_def]
    have hle1 : m.real C.support ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top m _)).trans_eq huniv
    linarith [(div_lt_iff₀ hΔ_pos).mp hN_gt]

private lemma exists_subset_castle_measureReal_eq {G X : Type*} [Group G] [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] [IsAtomless m] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X m] :
    ∀ (r : ℕ) (S : Fin r → Finset G) (B : Fin r → Set X),
      (∀ j, MeasurableSet (B j)) →
      (∀ j, ((S j : Set G)).PairwiseDisjoint (fun s ↦ s • B j)) →
      Pairwise (fun i j ↦ Disjoint (⋃ s ∈ S i, s • B i) (⋃ s ∈ S j, s • B j)) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ m.real (⋃ j : Fin r, ⋃ s ∈ S j, s • B j) →
      ∃ B' : Fin r → Set X, (∀ j, MeasurableSet (B' j)) ∧ (∀ j, B' j ⊆ B j) ∧
        m.real (⋃ j : Fin r, ⋃ s ∈ S j, s • B' j) = ε := by
  intro r; induction r with
  | zero =>
      intro S B _ _ _ ε hε0 hε_le
      have hε_eq : ε = 0 := le_antisymm (hε_le.trans_eq (by simp)) hε0
      exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp [hε_eq]⟩
  | succ r ih =>
      intro S B hB_meas hB_disj hCastle_disj ε hε0 hε_le
      let U₀ : Set X := ⋃ s ∈ S 0, s • B 0
      let U_tail : Set X := ⋃ j : Fin r, ⋃ s ∈ S j.succ, s • B j.succ
      have hUtail_meas : MeasurableSet U_tail := MeasurableSet.iUnion fun j ↦
        MeasurableSet.biUnion (S j.succ).countable_toSet fun s _ ↦ (hB_meas j.succ).const_smul s
      have hun_split : (⋃ j : Fin (r + 1), ⋃ s ∈ S j, s • B j) = U₀ ∪ U_tail := by
        ext x; simp only [U₀, U_tail, mem_iUnion, mem_union]
        exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi,
          fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
      have hdisj_0_tail : Disjoint U₀ U_tail :=
        Set.disjoint_iUnion_right.mpr fun j ↦ hCastle_disj (Fin.succ_ne_zero j).symm
      have htot_eq : m.real (⋃ j : Fin (r + 1), ⋃ s ∈ S j, s • B j) =
          m.real U₀ + m.real U_tail := by
        rw [hun_split]
        exact measureReal_union hdisj_0_tail hUtail_meas (measure_ne_top m _) (measure_ne_top m _)
      have hU₀_eq : m.real U₀ = ((S 0).card : ℝ) * m.real (B 0) :=
        measureReal_biUnion_smul_eq m (hB_meas 0) (hB_disj 0)
      rcases le_or_gt ε (m.real U₀) with hle0 | hgt0
      · by_cases hS0 : (S 0).card = 0
        · have hε_zero : ε = 0 := le_antisymm (hle0.trans_eq (by simp [hU₀_eq, hS0])) hε0
          exact ⟨fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, fun _ ↦ empty_subset _,
            by simp [hε_zero]⟩
        · have hS0_pos : (0 : ℝ) < ((S 0).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)
          have hdiv_le : ε / ((S 0).card : ℝ) ≤ m.real (B 0) :=
            (div_le_iff₀ hS0_pos).mpr (by rw [mul_comm]; linarith)
          have hofReal_le : ENNReal.ofReal (ε / ((S 0).card : ℝ)) ≤ m (B 0) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top m (B 0))]
            exact ENNReal.ofReal_le_ofReal hdiv_le
          obtain ⟨B₀', hB₀'_meas, hB₀'_sub, hB₀'_eq⟩ :=
            IsAtomless.exists_subset_measure_eq (hB_meas 0) hofReal_le
          have hB₀'_real : m.real B₀' = ε / ((S 0).card : ℝ) := by
            rw [measureReal_def, hB₀'_eq, ENNReal.toReal_ofReal (div_nonneg hε0 hS0_pos.le)]
          let B' : Fin (r + 1) → Set X := Fin.cases B₀' (fun _ ↦ ∅)
          refine ⟨B', Fin.cases hB₀'_meas (fun _ ↦ MeasurableSet.empty),
            Fin.cases hB₀'_sub (fun _ ↦ empty_subset _), ?_⟩
          have hun' : (⋃ j : Fin (r + 1), ⋃ s ∈ S j, s • B' j) = ⋃ s ∈ S 0, s • B₀' := by
            ext x; simp only [B', mem_iUnion]
            exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ by simpa using h0)
                (fun _ hj ↦ by simp at hj) i hi,
              fun h0 ↦ ⟨0, by simpa using h0⟩⟩
          rw [hun', measureReal_biUnion_smul_eq m hB₀'_meas
            ((hB_disj 0).mono fun _ ↦ smul_set_mono hB₀'_sub), hB₀'_real]
          field_simp [hS0_pos.ne']
      · obtain ⟨B_tail', hBt_meas, hBt_sub, hBt_eq⟩ := ih
          (fun j ↦ S j.succ) (fun j ↦ B j.succ) (fun j ↦ hB_meas j.succ)
          (fun j ↦ hB_disj j.succ)
          (fun _ _ hij ↦ hCastle_disj (fun heq ↦ hij (Fin.succ_inj.mp heq)))
          (sub_nonneg.mpr hgt0.le) (by linarith)
        let B' : Fin (r + 1) → Set X := Fin.cases (B 0) B_tail'
        refine ⟨B', Fin.cases (hB_meas 0) hBt_meas, Fin.cases Subset.rfl hBt_sub, ?_⟩
        have hun' : (⋃ j : Fin (r + 1), ⋃ s ∈ S j, s • B' j) =
            U₀ ∪ ⋃ j : Fin r, ⋃ s ∈ S j.succ, s • B_tail' j := by
          ext x; simp only [B', U₀, mem_iUnion, mem_union]
          exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun h0 ↦ Or.inl (by simpa using h0))
              (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) i hi,
            fun h ↦ h.elim (fun h0 ↦ ⟨0, by simpa using h0⟩)
              fun ⟨j, hj⟩ ↦ ⟨j.succ, by simpa using hj⟩⟩
        rw [hun', measureReal_union
          (hdisj_0_tail.mono_right (iUnion_mono fun j ↦ iUnion₂_mono fun _ _ ↦
            smul_set_mono (hBt_sub j)))
          (MeasurableSet.iUnion fun j ↦ MeasurableSet.biUnion (S j.succ).countable_toSet
            fun s _ ↦ (hBt_meas j).const_smul s)
          (measure_ne_top m _) (measure_ne_top m _), hBt_eq]; ring

/-- **The `(c, ε)`-property for essentially free actions of discrete amenable groups**: for any
essentially free probability-preserving action of an infinite countable discrete amenable group `G`
on a countably separated probability space `(X, m)`, every finite subset `F : Finset G`, and every
`c, ε ∈ (0, 1)`, there exists a measurable `(F, c)`-invariant subset `V ⊆ X` with `m.real V = ε`. -/
theorem exists_isFolnerInvariantSet_measureReal_eq
    {G X : Type*} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X m]
    [MulAction.IsEssentiallyFree G X m]
    (F : Finset G) {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Set X, MeasureTheory.IsFolnerInvariantSet m F c V ∧ m.real V = ε := by
  have : IsAtomless m := MulAction.IsEssentiallyFree.isAtomless (G := G)
  classical
  rcases F.eq_empty_or_nonempty with rfl | _
  · have hle : ENNReal.ofReal ε ≤ m Set.univ := by
      rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hε1.le
    obtain ⟨V, hV_meas, _, hV_eq⟩ := IsAtomless.exists_subset_measure_eq MeasurableSet.univ hle
    have hV_real : m.real V = ε := by rw [measureReal_def, hV_eq, ENNReal.toReal_ofReal hε0.le]
    refine ⟨V, ⟨hV_meas, ?_⟩, hV_real⟩
    rw [show m.real (⋂ g ∈ (∅ : Finset G), g • V) = 1 by simp [measureReal_def], hV_real]
    nlinarith
  · let F₁ : Finset G := insert 1 F
    have hF₁ : F₁.Nonempty := Finset.insert_nonempty 1 F
    let δ : ℝ := (1 - c) / 2
    obtain ⟨r, S, B, hS_fol, hB_meas, hB_disj, hCastle_disj, hcov⟩ :=
      exists_disjoint_folnerCastle_measureReal_gt m F₁ (δ := δ) (η := (1 - ε) / 2)
        (by dsimp [δ]; linarith) (by linarith)
    obtain ⟨B', hB'_meas, hB'_sub, hV_eq⟩ :=
      exists_subset_castle_measureReal_eq m r S B hB_meas hB_disj hCastle_disj hε0.le (by linarith)
    let V : Set X := ⋃ j : Fin r, ⋃ s ∈ S j, s • B' j
    have hV_meas : MeasurableSet V := MeasurableSet.iUnion fun j ↦
      MeasurableSet.biUnion (S j).countable_toSet fun s _ ↦ (hB'_meas j).const_smul s
    refine ⟨V, ⟨hV_meas, ?_⟩, hV_eq⟩
    let I (j : Fin r) : Finset G := F₁.inf' hF₁ (fun g ↦ g • S j)
    have hI_sub_S (j : Fin r) : I j ⊆ S j := fun _ ht ↦ by
      simpa using (Finset.mem_inf' hF₁).mp ht 1 (Finset.mem_insert_self 1 F)
    have hI_sub_inter : (⋃ j : Fin r, ⋃ t ∈ I j, t • B' j) ⊆ ⋂ g ∈ F, g • V := by
      refine iUnion_subset fun j ↦ iUnion₂_subset fun t ht ↦ subset_iInter₂ fun g hg ↦ ?_
      rcases Finset.mem_smul_finset.mp ((Finset.mem_inf' hF₁).mp ht g
        (Finset.mem_insert_of_mem hg)) with ⟨s, hs, hgs⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨s • x, mem_iUnion.mpr ⟨j, mem_iUnion₂.mpr ⟨s, hs, x, hx, rfl⟩⟩, ?_⟩
      change g • (s • x) = t • x; rw [← mul_smul, show g * s = t from hgs]
    have hV_sum : m.real V = ∑ j : Fin r, ((S j).card : ℝ) * m.real (B' j) := by
      rw [measureReal_iUnion_fintype
        (fun _ _ hij ↦ (hCastle_disj hij).mono (iUnion₂_mono fun _ _ ↦ smul_set_mono (hB'_sub _))
          (iUnion₂_mono fun _ _ ↦ smul_set_mono (hB'_sub _)))
        (fun j ↦ MeasurableSet.biUnion (S j).countable_toSet fun s _ ↦ (hB'_meas j).const_smul s)
        (fun _ ↦ measure_ne_top m _)]
      exact Finset.sum_congr rfl fun j _ ↦ measureReal_biUnion_smul_eq m (hB'_meas j)
        ((hB_disj j).mono fun _ ↦ smul_set_mono (hB'_sub j))
    have hI_sum : m.real (⋃ j : Fin r, ⋃ t ∈ I j, t • B' j) =
        ∑ j : Fin r, ((I j).card : ℝ) * m.real (B' j) := by
      have hsub_j (k : Fin r) : (⋃ t ∈ I k, t • B' k) ⊆ ⋃ s ∈ S k, s • B k := fun _ hz ↦ by
        rcases mem_iUnion₂.mp hz with ⟨t, ht, hx⟩
        exact mem_iUnion₂.mpr ⟨t, hI_sub_S k ht, smul_set_mono (hB'_sub k) hx⟩
      rw [measureReal_iUnion_fintype (fun _ _ hij ↦ (hCastle_disj hij).mono (hsub_j _) (hsub_j _))
        (fun j ↦ MeasurableSet.biUnion (I j).countable_toSet fun t _ ↦ (hB'_meas j).const_smul t)
        (fun _ ↦ measure_ne_top m _)]
      exact Finset.sum_congr rfl fun j _ ↦ measureReal_biUnion_smul_eq m (hB'_meas j)
        (((hB_disj j).subset (hI_sub_S j)).mono fun _ ↦ smul_set_mono (hB'_sub j))
    have hsum_ge : (1 - δ) * m.real V ≤ m.real (⋂ g ∈ F, g • V) :=
      calc (1 - δ) * m.real V
          = ∑ j : Fin r, (1 - δ) * ((S j).card : ℝ) * m.real (B' j) := by
              rw [hV_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ j : Fin r, ((I j).card : ℝ) * m.real (B' j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              ((Group.isFolnerInvariant_iff_card_inf'.mp (hS_fol j)).2 hF₁).le measureReal_nonneg
        _ = m.real (⋃ j : Fin r, ⋃ t ∈ I j, t • B' j) := hI_sum.symm
        _ ≤ m.real (⋂ g ∈ F, g • V) := measureReal_mono hI_sub_inter (measure_ne_top m _)
    exact (mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) (hV_eq ▸ hε0)).trans_le hsum_ge

/-- Specialization of `MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq` to strictly free
actions (`[IsCancelSMul G X]`). -/
theorem exists_isFolnerInvariantSet_measureReal_eq_of_isCancelSMul
    {G X : Type*} [Group G] [Countable G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    (m : Measure X) [IsProbabilityMeasure m] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X m] [IsCancelSMul G X]
    (F : Finset G) {c ε : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ V : Set X, MeasureTheory.IsFolnerInvariantSet m F c V ∧ m.real V = ε := by
  have : MulAction.IsEssentiallyFree G X m := MulAction.IsEssentiallyFree.of_isCancelSMul m
  exact exists_isFolnerInvariantSet_measureReal_eq m F hc0 hc1 hε0 hε1

end MeasureTheory

/-! ### 4. Concrete positive and negative sharpness witnesses -/

namespace AddCircle

section IrrationalRotationWitness

/-- Group homomorphism `Multiplicative ℤ →* Multiplicative (AddCircle (1 : ℝ))` sending
`ofAdd n` to `ofAdd ((n * √2 : ℝ) : AddCircle 1)`. -/
noncomputable def sqrtTwoRotationHom :
    Multiplicative ℤ →* Multiplicative (AddCircle (1 : ℝ)) where
  toFun g := Multiplicative.ofAdd
    ((((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, Int.cast_add, add_mul, QuotientAddGroup.mk_add, ofAdd_add]

/-- Underlying function formula for `AddCircle.sqrtTwoRotationHom`. -/
theorem sqrtTwoRotationHom_def (g : Multiplicative ℤ) :
    sqrtTwoRotationHom g = Multiplicative.ofAdd
      ((((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Evaluation of `AddCircle.sqrtTwoRotationHom` on `Multiplicative.ofAdd n`. -/
@[simp, grind =]
theorem sqrtTwoRotationHom_apply (n : ℤ) :
    sqrtTwoRotationHom (Multiplicative.ofAdd n) =
      Multiplicative.ofAdd ((((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))) := rfl

/-- Irrational rotation `MulAction (Multiplicative ℤ) (AddCircle (1 : ℝ))` defined by
`ofAdd n • x = ((n * √2 : ℝ) : AddCircle 1) + x`. -/
@[instance_reducible]
noncomputable def sqrtTwoMulAction : MulAction (Multiplicative ℤ) (AddCircle (1 : ℝ)) :=
  MulAction.compHom (AddCircle (1 : ℝ)) sqrtTwoRotationHom

attribute [local instance] sqrtTwoMulAction

/-- Definitional formula for `AddCircle.sqrtTwoMulAction`. -/
theorem sqrtTwoMulAction_def :
    sqrtTwoMulAction = MulAction.compHom (AddCircle (1 : ℝ)) sqrtTwoRotationHom := rfl

/-- Evaluation of `AddCircle.sqrtTwoMulAction` on `Multiplicative.ofAdd n`. -/
@[simp, grind =]
theorem sqrtTwoMulAction_ofAdd_smul (n : ℤ) (x : AddCircle (1 : ℝ)) :
    Multiplicative.ofAdd n • x = (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + x := rfl

private lemma int_eq_zero_of_coe_mul_sqrt_two_eq_zero {n : ℤ}
    (h : (((n : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) = 0) : n = 0 := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
  rw [zsmul_one] at hk; by_contra hn
  have hn_real : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  refine irrational_sqrt_two ⟨(k : ℚ) / (n : ℚ), ?_⟩
  push_cast; field_simp [hn_real]; linarith

/-- The irrational rotation action of `Multiplicative ℤ` by `√2` on `AddCircle (1 : ℝ)` is strictly
free (`IsCancelSMul`). -/
theorem isCancelSMul_sqrtTwoMulAction :
    IsCancelSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) where
  right_cancel' a b x hab := by
    have hfix : (b⁻¹ * a) • x = x := by rw [mul_smul, hab, inv_smul_smul]
    have hadd : ((((Multiplicative.toAdd (b⁻¹ * a) : ℤ) : ℝ) * Real.sqrt 2 : ℝ) :
        AddCircle (1 : ℝ)) + x = x := hfix
    have h0 := int_eq_zero_of_coe_mul_sqrt_two_eq_zero
      ((add_sub_cancel_right _ x).symm.trans ((congrArg (· - x) hadd).trans (sub_self x)))
    exact (inv_mul_eq_one.mp (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))).symm

/-- The irrational rotation action of `Multiplicative ℤ` by `√2` on `(AddCircle (1 : ℝ), volume)`
preserves Haar probability measure. -/
theorem smulInvariantMeasure_sqrtTwoMulAction :
    SMulInvariantMeasure (Multiplicative ℤ) (AddCircle (1 : ℝ)) volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  exact ⟨fun g s _ ↦ measure_preimage_add volume
    ((((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) s⟩

/-- The irrational rotation action of `Multiplicative ℤ` by `√2` on `(AddCircle (1 : ℝ), volume)`
is ergodic (`ErgodicSMul`). -/
theorem ergodicSMul_sqrtTwoMulAction :
    ErgodicSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) volume := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have := smulInvariantMeasure_sqrtTwoMulAction
  let α₀ : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have hord : addOrderOf α₀ = 0 := by
    by_contra hne
    have hcoe : ((((addOrderOf α₀ : ℤ) : ℝ) * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      simp [α₀]
    have := int_eq_zero_of_coe_mul_sqrt_two_eq_zero hcoe; omega
  have herg : Ergodic (α₀ + ·) volume := (AddCircle.ergodic_add_left (p := (1 : ℝ))).mpr hord
  exact ⟨fun hs hinv ↦ herg.quasiErgodic.aeconst_set hs.nullMeasurableSet
    (by simpa [α₀, sqrtTwoMulAction_ofAdd_smul] using hinv (Multiplicative.ofAdd 1))⟩

private lemma countablySeparated_unitAddCircle :
    MeasurableSpace.CountablySeparated (AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.measurableEquivIco (1 : ℝ) 0
  let f : AddCircle (1 : ℝ) → ℝ := fun x ↦ (e x).val
  have hf_meas : Measurable f := measurable_subtypeVal.comp e.measurable
  refine ⟨⟨Set.range (fun q : ℚ ↦ f ⁻¹' Set.Iio (q : ℝ)), Set.countable_range _,
    fun _ ⟨_, hq⟩ ↦ hq ▸ hf_meas measurableSet_Iio, fun x _ y _ hsep ↦
      Subtype.val_injective.comp e.injective ?_⟩⟩
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · obtain ⟨q, hfq, hqx⟩ := exists_rat_btwn hlt
    exact (not_lt_of_ge hqx.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mpr hfq)
  · obtain ⟨q, hfq, hqy⟩ := exists_rat_btwn hlt
    exact (not_lt_of_ge hqy.le) ((hsep (f ⁻¹' Set.Iio (q : ℝ)) ⟨q, rfl⟩).mp hfq)

private lemma measurableConstSMul_sqrtTwoMulAction :
    MeasurableConstSMul (Multiplicative ℤ) (AddCircle (1 : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨fun g ↦ ?_⟩
  let r : ℝ := ((Multiplicative.toAdd g : ℤ) : ℝ) * Real.sqrt 2
  change Measurable ((r : AddCircle (1 : ℝ)) + ·)
  refine QuotientAddGroup.measurable_from_quotient.mpr ?_
  have heq : (((r : AddCircle (1 : ℝ)) + ·) ∘ ((↑) : ℝ → AddCircle (1 : ℝ))) =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ (r + ·) := by ext x; simp [QuotientAddGroup.mk_add]
  rw [heq]; exact AddCircle.measurable_mk'.comp (measurable_const_add r)

/-- Concrete positive non-vacuity witness on `(AddCircle (1 : ℝ), volume)`: under the strictly free
ergodic irrational rotation action of `Multiplicative ℤ` by `√2`, for every finite subset
`F : Finset (Multiplicative ℤ)` there exists a measurable `(F, 1 / 2)`-invariant subset
`V ⊆ AddCircle (1 : ℝ)` of measure `1 / 3`. -/
theorem exists_isFolnerInvariantSet_sqrtTwoMulAction (F : Finset (Multiplicative ℤ)) :
    ∃ V : Set (AddCircle (1 : ℝ)),
      MeasureTheory.IsFolnerInvariantSet (G := Multiplicative ℤ) volume F (1 / 2) V ∧
        (volume : Measure (AddCircle (1 : ℝ))).real V = 1 / 3 := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) := ⟨by simp⟩
  have := countablySeparated_unitAddCircle; have := isCancelSMul_sqrtTwoMulAction
  have := measurableConstSMul_sqrtTwoMulAction; have := smulInvariantMeasure_sqrtTwoMulAction
  exact MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq_of_isCancelSMul
    (G := Multiplicative ℤ) (volume : Measure (AddCircle (1 : ℝ))) F
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end IrrationalRotationWitness
end AddCircle

namespace MeasureTheory

/-- **Finite-group sharpness witness**: for the finite group `Multiplicative (ZMod 2)` acting freely
by left translation on `ZMod 2` equipped with the uniform probability measure
`m = (1 / 2) • Measure.count`, no subset `V ⊆ ZMod 2` of measure `1 / 2` is
`(Finset.univ, 1 / 2)`-invariant, showing `[Infinite G]` cannot be dropped from
`MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`. -/
theorem not_exists_isFolnerInvariantSet_zmod_two :
    let m : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))
    ¬ ∃ V : Set (ZMod 2),
      IsFolnerInvariantSet m (Finset.univ : Finset (Multiplicative (ZMod 2))) (1 / 2) V ∧
        m.real V = 1 / 2 := by
  dsimp only; let m : Measure (ZMod 2) := (2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (ZMod 2))
  rintro ⟨V, hV_fol, hV_half⟩
  have hV_ne_univ : V ≠ Set.univ := by
    intro h_univ; subst h_univ
    have hun_eq : (Set.univ : Set (ZMod 2)) = {0} ∪ {1} := by
      ext x; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]; revert x; decide
    have hcnt : (Measure.count : Measure (ZMod 2)) Set.univ = 2 := by
      rw [hun_eq, measure_union (by simp) (measurableSet_singleton 1),
        Measure.count_singleton, Measure.count_singleton]; norm_num
    have hm1 : m.real Set.univ = 1 := by simp [m, measureReal_def, hcnt, ENNReal.inv_mul_cancel]
    linarith
  have hnot_all : ¬ ∀ x : ZMod 2, x ∈ V := fun hall ↦ hV_ne_univ (eq_univ_of_forall hall)
  push Not at hnot_all; obtain ⟨x₀, hx₀⟩ := hnot_all
  have hemp : (⋂ g ∈ (Finset.univ : Finset (Multiplicative (ZMod 2))), g • V) = ∅ := by
    ext y; simp only [mem_iInter, Finset.mem_univ, forall_true_left, mem_empty_iff_false, iff_false]
    intro hy; rcases hy (Multiplicative.ofAdd (y - x₀)) with ⟨z, hzV, hgz⟩
    have hzx : z = x₀ := by
      calc z = (y - x₀) + z - (y - x₀) := by ring
        _ = x₀ := by rw [show (y - x₀) + z = y from hgz]; ring
    exact hx₀ (hzx ▸ hzV)
  have hlt := hV_fol.2; rw [hemp, hV_half] at hlt
  simp only [measureReal_empty] at hlt; norm_num at hlt

/-- **Non-freeness sharpness witness**: for `Multiplicative ℤ` acting trivially (`g • x = x`) on
`(Bool, Measure.dirac true)`, no subset `V ⊆ Bool` satisfies `(Measure.dirac true).real V = 1 / 2`,
showing `[MulAction.IsEssentiallyFree G X m]` cannot be dropped from
`MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`. -/
theorem not_exists_isFolnerInvariantSet_trivial_dirac
    (F : Finset (Multiplicative ℤ)) (c : ℝ) :
    let _ : MulAction (Multiplicative ℤ) Bool :=
      MulAction.compHom Bool (1 : Multiplicative ℤ →* Equiv.Perm Bool)
    ¬ ∃ V : Set Bool,
      IsFolnerInvariantSet (Measure.dirac true) F c V ∧
        (Measure.dirac true).real V = 1 / 2 := by
  dsimp only; let _ : MulAction (Multiplicative ℤ) Bool :=
    MulAction.compHom Bool (1 : Multiplicative ℤ →* Equiv.Perm Bool)
  rintro ⟨V, hV_fol, hV_half⟩; by_cases ht : true ∈ V
  · linarith [show (Measure.dirac true).real V = 1 by
      simp [measureReal_def, Measure.dirac_apply' true hV_fol.1, ht]]
  · linarith [show (Measure.dirac true).real V = 0 by
      simp [measureReal_def, Measure.dirac_apply' true hV_fol.1, ht]]

end MeasureTheory
