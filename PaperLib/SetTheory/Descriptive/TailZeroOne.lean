module

public import PaperLib.SetTheory.Descriptive.UniversalProjective
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.CantorBendixson
public import TauCeti.SetTheory.Descriptive.EZero

import PaperLib.Topology.Baire.Pettis
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Maps.Proper.Basic

/-! # Tail Sets, Oxtoby 0-1 Laws, $\boldsymbol{\Pi}^1_1$-Complete Trees, and Mazur Filtrations

1. **Oxtoby 0-1 laws & ideal dichotomies**: `Descriptive.IsTailSet`, `Descriptive.fairCoinMeasure`,
   `Descriptive.measure_zero_or_one_of_isTailSet`,
   `Descriptive.isMeagre_or_mem_residual_of_isTailSet`,
   `Descriptive.measure_eq_zero_of_isIdeal_of_isTailSet`,
   `Descriptive.isMeagre_of_isIdeal_of_isTailSet`.
2. **$\boldsymbol{\Pi}^1_1$-completeness**: `Descriptive.isProjectivePiComplete_wellFoundedTreeSet`,
   `Descriptive.isProjectivePiComplete_noInfiniteChainBool` (`Descriptive.natListToBoolList`).
3. **Mazur filtration & CB rank**: `Descriptive.mazur_exists_closed_hereditary_filtration`,
   `Descriptive.FinsetFamily.lexRank_residual_lt`.
4. **Witnesses**: `Descriptive.witness_finiteSupportSet`,
   `Descriptive.witness_not_isTailSet_cylinder`, `Descriptive.witness_wellFoundedTreeSet`,
   `Descriptive.witness_noInfiniteChainBool`, `Descriptive.witness_finsetFamily_lexRank_drop`.

## References

* Piotr Borodulin-Nadzieja, Barnabás Farkas, Sebastian Jachimek, Anna Pelczar-Barwacz, *The zoo
  of combinatorial Banach spaces*, arXiv:2404.01733 (2024) (source licensed under CC BY 4.0).
-/
@[expose] public section
namespace Descriptive

open PaperLib.Descriptive
/-! ### 1. Tail Sets, Fair Coin Measure, and Oxtoby 0-1 Laws -/
section TailSets
open Function Set

/-- A subset `S : Set (α → Bool)` is a **tail set** if membership in `S` is invariant under
changing finitely many coordinates. -/
def IsTailSet {α : Type*} (S : Set (α → Bool)) : Prop :=
  ∀ x y : α → Bool, {i : α | x i ≠ y i}.Finite → (x ∈ S ↔ y ∈ S)
lemma isTailSet_def {α : Type*} (S : Set (α → Bool)) :
    IsTailSet S = (∀ x y : α → Bool, {i : α | x i ≠ y i}.Finite → (x ∈ S ↔ y ∈ S)) := rfl
@[grind =] lemma isTailSet_iff {α : Type*} {S : Set (α → Bool)} :
    IsTailSet S ↔ ∀ x y : α → Bool, {i : α | x i ≠ y i}.Finite → (x ∈ S ↔ y ∈ S) := Iff.rfl
@[simp, grind .] lemma isTailSet_empty (α : Type*) : IsTailSet (∅ : Set (α → Bool)) := by
  simp [isTailSet_iff]
@[simp, grind .] lemma isTailSet_univ (α : Type*) : IsTailSet (univ : Set (α → Bool)) := by
  simp [isTailSet_iff]
lemma IsTailSet.compl {α : Type*} {S : Set (α → Bool)} (hS : IsTailSet S) : IsTailSet Sᶜ :=
  fun x y hfin ↦ not_congr (hS x y hfin)
@[simp, grind =] lemma isTailSet_compl_iff {α : Type*} {S : Set (α → Bool)} :
    IsTailSet Sᶜ ↔ IsTailSet S := ⟨fun h ↦ compl_compl S ▸ h.compl, IsTailSet.compl⟩
lemma IsTailSet.union {α : Type*} {S T : Set (α → Bool)} (hS : IsTailSet S) (hT : IsTailSet T) :
    IsTailSet (S ∪ T) := fun x y hfin ↦ or_congr (hS x y hfin) (hT x y hfin)
lemma IsTailSet.inter {α : Type*} {S T : Set (α → Bool)} (hS : IsTailSet S) (hT : IsTailSet T) :
    IsTailSet (S ∩ T) := fun x y hfin ↦ and_congr (hS x y hfin) (hT x y hfin)
lemma IsTailSet.sdiff {α : Type*} {S T : Set (α → Bool)} (hS : IsTailSet S) (hT : IsTailSet T) :
    IsTailSet (S \ T) := hS.inter hT.compl
lemma IsTailSet.iUnion {α : Type*} {ι : Sort*} {S : ι → Set (α → Bool)}
    (hS : ∀ i, IsTailSet (S i)) : IsTailSet (⋃ i, S i) := fun x y hfin ↦ by
  simp only [mem_iUnion]; exact exists_congr fun i ↦ hS i x y hfin
lemma IsTailSet.iInter {α : Type*} {ι : Sort*} {S : ι → Set (α → Bool)}
    (hS : ∀ i, IsTailSet (S i)) : IsTailSet (⋂ i, S i) := fun x y hfin ↦ by
  simp only [mem_iInter]; exact forall_congr' fun i ↦ hS i x y hfin
private lemma piCongrLeft_bool_apply {α β : Type*} (e : α ≃ β) (x : α → Bool) (j : β) :
    Equiv.piCongrLeft (fun _ ↦ Bool) e x j = x (e.symm j) := by
  simpa using Equiv.piCongrLeft_apply_apply (P := fun _ ↦ Bool) e x (e.symm j)
private lemma finite_diff_comp_equiv_iff {α β : Type*} (e : α ≃ β) (x y : α → Bool) :
    {j : β | (x ∘ e.symm) j ≠ (y ∘ e.symm) j}.Finite ↔ {i : α | x i ≠ y i}.Finite := by
  rw [show {j : β | (x ∘ e.symm) j ≠ (y ∘ e.symm) j} = e '' {i : α | x i ≠ y i} by
    ext j; simp only [mem_ofPred_eq, comp_apply, mem_image]
    exact ⟨fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩,
      fun ⟨i, hi, hij⟩ ↦ by rwa [← hij, e.symm_apply_apply]⟩]
  exact finite_image_iff e.injective.injOn
/-- Pulling back a tail set along `x ↦ x ∘ e.symm` preserves and reflects `IsTailSet`. -/
theorem isTailSet_preimage_comp_equiv_iff {α β : Type*} (e : α ≃ β) {S : Set (β → Bool)} :
    IsTailSet ((fun x : α → Bool ↦ x ∘ e.symm) ⁻¹' S) ↔ IsTailSet S := by
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ h (x ∘ e.symm) (y ∘ e.symm)
    ((finite_diff_comp_equiv_iff e x y).mpr hxy)⟩
  simpa [comp_assoc] using h (u ∘ e) (v ∘ e) <| by
    rwa [← finite_diff_comp_equiv_iff e (u ∘ e) (v ∘ e),
      show (u ∘ e) ∘ e.symm = u by ext; simp, show (v ∘ e) ∘ e.symm = v by ext; simp]
theorem isTailSet_preimage_piCongrLeft_homeomorph_iff {α β : Type*} (e : α ≃ β)
    {S : Set (β → Bool)} :
    IsTailSet (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e ⁻¹' S) ↔ IsTailSet S := by
  rw [show (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e : (α → Bool) → (β → Bool)) =
    fun x ↦ x ∘ e.symm from funext fun x ↦ funext fun j ↦ piCongrLeft_bool_apply e x j]
  exact isTailSet_preimage_comp_equiv_iff e
theorem isTailSet_preimage_piCongrLeft_iff {α β : Type*} (e : α ≃ β) {S : Set (β → Bool)} :
    IsTailSet (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e ⁻¹' S) ↔ IsTailSet S := by
  rw [show (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e : (α → Bool) → (β → Bool)) =
    fun x ↦ x ∘ e.symm from funext fun x ↦ funext fun j ↦ piCongrLeft_bool_apply e x j]
  exact isTailSet_preimage_comp_equiv_iff e
private lemma setOf_ne_eq_symmDiff {α : Type*} (x y : α → Bool) :
    {i : α | x i ≠ y i} = symmDiff {i : α | x i = true} {i : α | y i = true} := by
  ext i; cases hx : x i <;> cases hy : y i <;> simp [mem_symmDiff, hx, hy]
/-- Characterization of `IsTailSet` on `Set α` via `Finite (symmDiff A B)`. -/
theorem isTailSet_preimage_setOf_eq_true_iff {α : Type*} (ℱ : Set (Set α)) :
    IsTailSet ((fun x : α → Bool ↦ {i : α | x i = true}) ⁻¹' ℱ) ↔
      ∀ A B : Set α, (symmDiff A B).Finite → (A ∈ ℱ ↔ B ∈ ℱ) := by
  classical
  refine ⟨fun h A B hfin ↦ ?_, fun h x y hfin ↦ ?_⟩
  · let x : α → Bool := fun i ↦ decide (i ∈ A); let y : α → Bool := fun i ↦ decide (i ∈ B)
    have hx : {i : α | x i = true} = A := by ext i; simp [x]
    have hy : {i : α | y i = true} = B := by ext i; simp [y]
    simpa [hx, hy] using h x y (by rw [setOf_ne_eq_symmDiff, hx, hy]; exact hfin)
  · rw [setOf_ne_eq_symmDiff] at hfin; exact h {i : α | x i = true} {i : α | y i = true} hfin
/-- Characterization of `IsTailSet S` via finite symmetric differences of `{i | x i = true}`. -/
theorem isTailSet_iff_forall_symmDiff_finite {α : Type*} {S : Set (α → Bool)} :
    IsTailSet S ↔ ∀ x y : α → Bool,
      (symmDiff {i : α | x i = true} {i : α | y i = true}).Finite → (x ∈ S ↔ y ∈ S) :=
  ⟨fun h x y hfin ↦ h x y (setOf_ne_eq_symmDiff x y ▸ hfin),
    fun h x y hfin ↦ h x y (setOf_ne_eq_symmDiff x y ▸ hfin)⟩
/-- Equivalence between `IsTailSet` on `ℕ → Bool` and invariance under `TauCeti.eZero`. -/
theorem isTailSet_iff_eZero {S : Set (ℕ → Bool)} :
    IsTailSet S ↔ ∀ x y : ℕ → Bool, TauCeti.eZero x y → (x ∈ S ↔ y ∈ S) :=
  ⟨fun h x y hxy ↦ h x y (TauCeti.eZero_iff_finite.mp hxy),
    fun h x y hxy ↦ h x y (TauCeti.eZero_iff_finite.mpr hxy)⟩
/-- Equivalence between `IsTailSet` on `ℕ → Bool` and quotient saturation under `TauCeti.eZero`. -/
theorem isTailSet_iff_eZero_invariant {S : Set (ℕ → Bool)} :
    IsTailSet S ↔ Quotient.mk TauCeti.eZero ⁻¹' (Quotient.mk TauCeti.eZero '' S) = S := by
  rw [isTailSet_iff_eZero]
  refine ⟨fun h ↦ Subset.antisymm (fun y ⟨x, hx, heq⟩ ↦ (h x y (Quotient.exact heq)).mp hx)
    (subset_preimage_image _ _), fun h x y hxy ↦ ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩⟩
  · rw [← h]; exact ⟨x, hx, Quotient.sound hxy⟩
  · rw [← h]; exact ⟨y, hy, (Quotient.sound hxy).symm⟩
/-- Every hereditary `||`-closed family `H : Set (α → Bool)` containing all finitely supported
functions is a tail set. -/
theorem isTailSet_of_ideal {α : Type*} {H : Set (α → Bool)}
    (hher : ∀ x y : α → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : α → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (hfin : ∀ x : α → Bool, {i : α | x i = true}.Finite → x ∈ H) : IsTailSet H := by
  classical
  have hstep : ∀ x y : α → Bool, {i : α | x i ≠ y i}.Finite → x ∈ H → y ∈ H := fun x y hd hx ↦ by
    let d : α → Bool := fun i ↦ decide (x i ≠ y i)
    refine hher y (fun i ↦ x i || d i) (fun i hy ↦ by cases hx_i : x i <;> simp [d, hx_i, hy])
      (hunion x d hx (hfin d (by simpa [d] using hd)))
  exact fun x y hdiff ↦ ⟨hstep x y hdiff, hstep y x (by simpa [ne_comm] using hdiff)⟩
end TailSets
section FairCoinMeasure
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The uniform Bernoulli `(1/2, 1/2)` probability measure on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
lemma fairBoolMeasure_def :
    fairBoolMeasure = bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := rfl
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  rw [fairBoolMeasure_def]; infer_instance
private lemma symm_half_nnreal :
    unitInterval.toNNReal (unitInterval.symm ⟨(1 : ℝ) / 2, by norm_num⟩) =
      unitInterval.toNNReal ⟨(1 : ℝ) / 2, by norm_num⟩ := by
  apply NNReal.eq; simp [unitInterval.coe_symm_eq, unitInterval.toNNReal]; norm_num
private lemma toNNReal_half_coe :
    ((unitInterval.toNNReal ⟨(1 : ℝ) / 2, by norm_num⟩ : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  have h1 : unitInterval.toNNReal ⟨(1 : ℝ) / 2, by norm_num⟩ = (2 : ℝ≥0)⁻¹ := by
    apply NNReal.eq; change (1 : ℝ) / 2 = ((2 : ℝ≥0)⁻¹ : ℝ); norm_num
  rw [h1, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, one_div]
@[simp, grind =] lemma fairBoolMeasure_singleton (b : Bool) :
    fairBoolMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  rw [fairBoolMeasure_def]; cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      symm_half_nnreal, toNNReal_half_coe]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      toNNReal_half_coe]
lemma fairBoolMeasure_map_not : fairBoolMeasure.map Bool.not = fairBoolMeasure := by
  rw [fairBoolMeasure_def, map_bernoulliMeasure]; simp only [Bool.not_true, Bool.not_false]
  ext s hs; by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · simp [ht, hf]
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ hs hf ht,
      bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) symm_half_nnreal
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ hs hf ht,
      bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) symm_half_nnreal.symm
  · simp [ht, hf]
lemma fairBoolMeasure_map_xor (b : Bool) : fairBoolMeasure.map (xor b) = fairBoolMeasure := by
  cases b
  · rw [show xor false = (id : Bool → Bool) from funext fun x ↦ by cases x <;> rfl]; simp
  · rw [show xor true = Bool.not from funext fun x ↦ by cases x <;> rfl, fairBoolMeasure_map_not]
/-- The fair coin product probability measure on `α → Bool`. -/
noncomputable def fairCoinMeasureOn (α : Type*) : Measure (α → Bool) :=
  Measure.infinitePi (fun _ : α ↦ fairBoolMeasure)
lemma fairCoinMeasureOn_def (α : Type*) :
    fairCoinMeasureOn α = Measure.infinitePi (fun _ : α ↦ fairBoolMeasure) := rfl
instance instIsProbabilityMeasureFairCoinMeasureOn (α : Type*) :
    IsProbabilityMeasure (fairCoinMeasureOn α) := by rw [fairCoinMeasureOn_def]; infer_instance
/-- The canonical fair coin probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) := fairCoinMeasureOn ℕ
lemma fairCoinMeasure_def :
    fairCoinMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure) := rfl
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]; infer_instance
/-- Coordinatewise `xor` along any `p : α → Bool` preserves `fairCoinMeasureOn α`. -/
theorem fairCoinMeasureOn_map_xor (α : Type*) (p : α → Bool) :
    (fairCoinMeasureOn α).map (fun x i ↦ xor (p i) (x i)) = fairCoinMeasureOn α := by
  rw [fairCoinMeasureOn_def, Measure.infinitePi_map_pi _ (fun _ ↦ Measurable.of_discrete),
    show (fun i ↦ fairBoolMeasure.map (xor (p i))) = fun _ ↦ fairBoolMeasure from
      funext fun i ↦ fairBoolMeasure_map_xor (p i)]
/-- Preimage under coordinatewise `xor` preserves `fairCoinMeasureOn α` for every set `S`. -/
theorem fairCoinMeasureOn_preimage_xor (α : Type*) (p : α → Bool) (S : Set (α → Bool)) :
    fairCoinMeasureOn α ((fun x i ↦ xor (p i) (x i)) ⁻¹' S) = fairCoinMeasureOn α S := by
  let f : (α → Bool) → (α → Bool) := fun x i ↦ xor (p i) (x i)
  have hinv : Function.Involutive f := fun x ↦ funext fun i ↦ by
    dsimp only [f]; cases p i <;> cases x i <;> rfl
  have hf_meas (i : α) : Measurable (fun x : α → Bool ↦ xor (p i) (x i)) :=
    (Measurable.of_discrete : Measurable (xor (p i))).comp (measurable_pi_apply i)
  let e : (α → Bool) ≃ᵐ (α → Bool) :=
    ⟨⟨f, f, hinv, hinv⟩, Measurable.of_eval hf_meas, Measurable.of_eval hf_meas⟩
  have he : e ⁻¹' S = f ⁻¹' S := rfl
  rw [← he, ← e.map_apply S]; exact congrArg (· S) (fairCoinMeasureOn_map_xor α p)
theorem fairCoinMeasureOn_map_compl (α : Type*) :
    (fairCoinMeasureOn α).map (fun x i ↦ !(x i)) = fairCoinMeasureOn α := by
  simpa using fairCoinMeasureOn_map_xor α (fun _ ↦ true)
theorem fairCoinMeasure_map_compl :
    fairCoinMeasure.map (fun x i ↦ !(x i)) = fairCoinMeasure := fairCoinMeasureOn_map_compl ℕ
theorem fairCoinMeasure_map_flipAt (n : ℕ) :
    fairCoinMeasure.map (PiNat.flipAt n) = fairCoinMeasure := by
  rw [show (PiNat.flipAt n : (ℕ → Bool) → (ℕ → Bool)) = fun x i ↦ xor (decide (i = n)) (x i) by
    ext x i; rcases eq_or_ne i n with rfl | hne <;> [simp; simp [hne]]]
  exact fairCoinMeasureOn_map_xor ℕ (fun i ↦ decide (i = n))
theorem fairCoinMeasureOn_map_piCongrLeft {α β : Type*} (e : α ≃ β) :
    (fairCoinMeasureOn α).map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e) =
      fairCoinMeasureOn β := by
  simpa [fairCoinMeasureOn_def] using Measure.infinitePi_map_piCongrLeft (fun _ ↦ fairBoolMeasure) e
theorem iIndepFun_eval_fairCoinMeasureOn (α : Type*) :
    iIndepFun (fun i (x : α → Bool) ↦ x i) (fairCoinMeasureOn α) :=
  iIndepFun_infinitePi (P := fun _ : α ↦ fairBoolMeasure) (X := fun _ b ↦ b) fun _ ↦ measurable_id
theorem iIndepFun_eval_fairCoinMeasure :
    iIndepFun (fun i (x : ℕ → Bool) ↦ x i) fairCoinMeasure := iIndepFun_eval_fairCoinMeasureOn ℕ
theorem fairCoinMeasureOn_pi (α : Type*) (s : Finset α) (t : α → Set Bool) :
    fairCoinMeasureOn α (Set.pi s t) = ∏ i ∈ s, fairBoolMeasure (t i) :=
  Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete
@[simp] theorem fairCoinMeasureOn_pi_singleton (α : Type*) (s : Finset α) (v : α → Bool) :
    fairCoinMeasureOn α (Set.pi s fun i ↦ {v i}) = (1 / 2 : ℝ≥0∞) ^ s.card := by
  rw [fairCoinMeasureOn_pi]; simp
theorem fairCoinMeasureOn_inter_pi_of_disjoint {α : Type*} {s₁ s₂ : Finset α}
    (hdisj : Disjoint s₁ s₂) (t₁ t₂ : α → Set Bool) :
    fairCoinMeasureOn α (Set.pi s₁ t₁ ∩ Set.pi s₂ t₂) =
      fairCoinMeasureOn α (Set.pi s₁ t₁) * fairCoinMeasureOn α (Set.pi s₂ t₂) := by
  classical
  rw [show Set.pi s₁ t₁ ∩ Set.pi s₂ t₂ =
      Set.pi (↑(s₁ ∪ s₂)) (fun i ↦ if i ∈ s₁ then t₁ i else t₂ i) by
    ext x; simp only [mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    refine ⟨fun ⟨h1, h2⟩ i hi ↦ ?_, fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i (Or.inl hi),
      fun i hi ↦ by have hn := Finset.disjoint_right.mp hdisj hi; simpa [hn] using h i (Or.inr hi)⟩⟩
    split_ifs with h1i; exacts [h1 i h1i, h2 i (hi.resolve_left h1i)],
    fairCoinMeasureOn_pi, fairCoinMeasureOn_pi, fairCoinMeasureOn_pi, Finset.prod_union hdisj]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ by simp [hi])
    (Finset.prod_congr rfl fun i hi ↦ by simp [Finset.disjoint_right.mp hdisj hi])
@[simp] theorem fairCoinMeasure_wordCylinder (w : List Bool) :
    fairCoinMeasure (PiNat.wordCylinder w) = (1 / 2 : ℝ≥0∞) ^ w.length := by
  rw [show PiNat.wordCylinder w =
      Set.pi (Finset.range w.length) (fun i ↦ if h : i < w.length then {w[i]} else univ) by
    ext x; simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.coe_range, mem_Iio]
    exact ⟨fun hx i hi ↦ by simp [hi, hx i hi], fun hx i hi ↦ by simpa [hi] using hx i hi⟩,
    fairCoinMeasure, fairCoinMeasureOn_pi, Finset.prod_congr rfl fun i hi ↦
      show fairBoolMeasure (if h : i < w.length then {w[i]} else univ) = (1 / 2 : ℝ≥0∞) by
        simp [Finset.mem_range.mp hi]]
  simp
end FairCoinMeasure
section ZeroOneLaws
open MeasureTheory Set
open scoped ENNReal
private lemma exists_card_mul_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ≥0∞) :
    ∃ i₀ : ι, (Fintype.card ι : ℝ≥0∞) * f i₀ ≤ ∑ i : ι, f i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨i₀, by calc (Fintype.card ι : ℝ≥0∞) * f i₀ = ∑ _i : ι, f i₀ := by simp
    _ ≤ ∑ i : ι, f i := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)⟩
private lemma measure_symmDiff_eq_zero_of_ae_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A S : Set α} (hAS : A =ᵐ[μ] S) : μ (symmDiff A S) = 0 := by
  rw [symmDiff_def]; exact measure_union_null (ae_eq_set.mp hAS).1 (ae_eq_set.mp hAS).2
private lemma nullMeasurableSet_preimage_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} (e : α ≃ᵐ β) {S : Set β}
    (hS : NullMeasurableSet S (μ.map e)) : NullMeasurableSet (e ⁻¹' S) μ := by
  obtain ⟨A, -, hAm, hAS⟩ := hS.exists_measurable_superset_ae_eq
  refine ⟨e ⁻¹' A, hAm.preimage e.measurable, ?_⟩
  have hnull : (μ.map e) (symmDiff A S) = 0 := measure_symmDiff_eq_zero_of_ae_eq hAS
  rw [e.map_apply, preimage_symmDiff, symmDiff_def] at hnull
  exact ae_eq_set.mpr ⟨measure_mono_null subset_union_right hnull,
    measure_mono_null subset_union_left hnull⟩
/-- **Oxtoby's Measure 0-1 Law**: every `fairCoinMeasure`-null-measurable tail set on `ℕ → Bool`
has fair coin measure `0` or `1`. -/
theorem measure_zero_or_one_of_isTailSet {S : Set (ℕ → Bool)}
    (hSm : NullMeasurableSet S fairCoinMeasure) (hSt : IsTailSet S) :
    fairCoinMeasure S = 0 ∨ fairCoinMeasure S = 1 := by
  by_contra hnot; push Not at hnot
  have hadd : fairCoinMeasure S + fairCoinMeasure Sᶜ = 1 := by
    simpa using measure_add_measure_compl₀ hSm
  let ε : ℝ≥0∞ := min (fairCoinMeasure S) (fairCoinMeasure Sᶜ)
  have hε_pos : 0 < ε := lt_min (pos_iff_ne_zero.mpr hnot.1)
    (pos_iff_ne_zero.mpr fun h0 ↦ hnot.2 (by simpa [h0] using hadd))
  obtain ⟨A, -, hAm, hAS⟩ := hSm.exists_measurable_superset_ae_eq
  have hD : ∃ D : Set (Set (ℕ → Bool)), D.Countable ∧
      D ⊆ measurableCylinders (fun _ : ℕ ↦ Bool) ∧ fairCoinMeasure (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (cylinder_univ (∅ : Finset ℕ) ▸ cylinder_mem_measurableCylinders ∅ univ .univ), by simp⟩
  obtain ⟨C, hC_mem, hCA⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hD generateFrom_measurableCylinders.symm hAm hε_pos
  have hCS : fairCoinMeasure (symmDiff C S) < ε := (measure_symmDiff_le C A S).trans_lt
    (by simpa [measure_symmDiff_eq_zero_of_ae_eq hAS] using hCA)
  obtain ⟨N, U, _, hCU⟩ : ∃ N U, MeasurableSet U ∧ C = cylinder (Finset.Iic N) U := by
    have hmem : C ∈ ⋃ (a) (S) (_ : MeasurableSet S), {cylinder (Finset.Iic a) S} :=
      measurableCylinders_nat (X := fun _ : ℕ ↦ Bool) ▸ hC_mem
    simpa [mem_iUnion, exists_prop, mem_singleton_iff] using hmem
  let I : Finset ℕ := Finset.Iic N
  let E : (I → Bool) → Set (ℕ → Bool) := fun v ↦ cylinder I ({v} : Set (I → Bool))
  have hE_meas (v : I → Bool) : MeasurableSet (E v) := (MeasurableSet.singleton v).cylinder
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun v₁ v₂ hne ↦ disjoint_left.mpr
    fun x hx₁ hx₂ ↦ hne (funext fun i ↦ congrFun
      ((mem_singleton_iff.mp ((mem_cylinder I ({v₁} : Set (I → Bool)) x).mp hx₁)).symm.trans
        (mem_singleton_iff.mp ((mem_cylinder I ({v₂} : Set (I → Bool)) x).mp hx₂))) i)
  have hE_univ : (⋃ v : I → Bool, E v) = univ :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨I.restrict x, rfl⟩
  have hsum_CS : ∑ v : I → Bool, fairCoinMeasure (E v ∩ symmDiff C S) =
      fairCoinMeasure (symmDiff C S) := by
    have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC_mem
    have h_eq (v : I → Bool) : fairCoinMeasure (E v ∩ symmDiff C S) =
        fairCoinMeasure (E v ∩ symmDiff C A) :=
      measure_congr (by filter_upwards [hAS] with x hx; simp [mem_symmDiff, hx])
    have h_top : fairCoinMeasure (symmDiff C S) = fairCoinMeasure (symmDiff C A) :=
      measure_congr (by filter_upwards [hAS] with x hx; simp [mem_symmDiff, hx])
    simp_rw [h_eq, h_top]; rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← measure_iUnion (fun i j hij ↦ (hE_disj hij).mono inter_subset_left inter_subset_left)
        (fun v ↦ (hE_meas v).inter (hCm.symmDiff hAm)), ← iUnion_inter, hE_univ, univ_inter]
  obtain ⟨v₀, hv₀⟩ := exists_card_mul_le_sum fun v : I → Bool ↦ fairCoinMeasure (E v ∩ symmDiff C S)
  rw [hsum_CS] at hv₀
  have hflip_eq (v : I → Bool) : fairCoinMeasure (E v ∩ S) = fairCoinMeasure (E v₀ ∩ S) ∧
      fairCoinMeasure (E v \ S) = fairCoinMeasure (E v₀ \ S) := by
    let p : ℕ → Bool := fun i ↦ if h : i ∈ I then xor (v ⟨i, h⟩) (v₀ ⟨i, h⟩) else false
    let φ : (ℕ → Bool) → (ℕ → Bool) := fun x i ↦ xor (p i) (x i)
    have hpre_S : φ ⁻¹' S = S := by
      ext x; refine hSt (φ x) x (I.finite_toSet.subset fun i hi ↦ ?_)
      by_contra hiI; have hi' : i ∉ I := hiI; exact hi (by simp [φ, p, hi'])
    have hpre_E : φ ⁻¹' E v₀ = E v := by
      ext x; simp only [mem_preimage, mem_cylinder, mem_singleton_iff, E]
      refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
      · have hi := congrFun h i
        simp only [Finset.restrict_def, φ, p, i.property, ↓reduceDIte] at hi ⊢
        cases hv : v i <;> cases hv₀ : v₀ i <;> cases hxi : x i.val <;> simp_all
    exact ⟨by rw [fairCoinMeasure, ← fairCoinMeasureOn_preimage_xor ℕ p (E v₀ ∩ S), preimage_inter,
        hpre_E, hpre_S],
      by rw [fairCoinMeasure, ← fairCoinMeasureOn_preimage_xor ℕ p (E v₀ \ S), preimage_sdiff,
        hpre_E, hpre_S]⟩
  have hsum_part (T : Set (ℕ → Bool)) (hTm : NullMeasurableSet T fairCoinMeasure)
      (hTv : ∀ v : I → Bool, fairCoinMeasure (E v ∩ T) = fairCoinMeasure (E v₀ ∩ T)) :
      fairCoinMeasure T = (Fintype.card (I → Bool) : ℝ≥0∞) * fairCoinMeasure (E v₀ ∩ T) := by
    have hcov : T = ⋃ v : I → Bool, E v ∩ T := by rw [← iUnion_inter, hE_univ, univ_inter]
    calc fairCoinMeasure T = fairCoinMeasure (⋃ v : I → Bool, E v ∩ T) := by nth_rw 1 [hcov]
      _ = ∑ v : I → Bool, fairCoinMeasure (E v ∩ T) := by
          rw [measure_iUnion₀
            (fun i j hij ↦ (hE_disj hij).mono inter_subset_left inter_subset_left |>.aedisjoint)
            (fun v ↦ (hE_meas v).nullMeasurableSet.inter hTm), tsum_fintype]
      _ = (Fintype.card (I → Bool) : ℝ≥0∞) * fairCoinMeasure (E v₀ ∩ T) := by simp [hTv]
  have hS_sum := hsum_part S hSm fun v ↦ (hflip_eq v).1
  have hSc_sum : fairCoinMeasure Sᶜ =
      (Fintype.card (I → Bool) : ℝ≥0∞) * fairCoinMeasure (E v₀ \ S) := by
    simpa [sdiff_eq, inter_comm] using hsum_part Sᶜ hSm.compl fun v ↦ by
      simpa [sdiff_eq, inter_comm] using (hflip_eq v).2
  by_cases hv : v₀ ∈ U
  · have hsub : E v₀ \ S ⊆ E v₀ ∩ symmDiff C S := fun x ⟨hxE, hxS⟩ ↦ ⟨hxE, Or.inl ⟨by
      have hr : I.restrict x = v₀ :=
        mem_singleton_iff.mp ((mem_cylinder I ({v₀} : Set (I → Bool)) x).mp hxE)
      rw [hCU, mem_cylinder, hr]; exact hv, hxS⟩⟩
    exact (min_le_right _ _).not_gt ((show fairCoinMeasure Sᶜ ≤ (Fintype.card (I → Bool) : ℝ≥0∞) *
      fairCoinMeasure (E v₀ ∩ symmDiff C S) from by rw [hSc_sum]; gcongr).trans_lt
      (hv₀.trans_lt hCS))
  · have hsub : E v₀ ∩ S ⊆ E v₀ ∩ symmDiff C S := fun x ⟨hxE, hxS⟩ ↦ ⟨hxE, Or.inr ⟨hxS, fun hxC ↦
      hv (by
        have hr : I.restrict x = v₀ :=
          mem_singleton_iff.mp ((mem_cylinder I ({v₀} : Set (I → Bool)) x).mp hxE)
        rw [hCU, mem_cylinder, hr] at hxC; exact hxC)⟩⟩
    exact (min_le_left _ _).not_gt ((show fairCoinMeasure S ≤ (Fintype.card (I → Bool) : ℝ≥0∞) *
      fairCoinMeasure (E v₀ ∩ symmDiff C S) from by rw [hS_sum]; gcongr).trans_lt
      (hv₀.trans_lt hCS))

/-- **Oxtoby's Measure 0-1 Law on countably infinite products**. -/
theorem measure_zero_or_one_of_isTailSet_of_countable {Ω : Type*} [Countable Ω] [Infinite Ω]
    {S : Set (Ω → Bool)} (hSm : NullMeasurableSet S (fairCoinMeasureOn Ω)) (hSt : IsTailSet S) :
    fairCoinMeasureOn Ω S = 0 ∨ fairCoinMeasureOn Ω S = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
  let E : (ℕ → Bool) ≃ᵐ (Ω → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmap : fairCoinMeasure.map E = fairCoinMeasureOn Ω := fairCoinMeasureOn_map_piCongrLeft e
  rw [← hmap, E.map_apply]
  exact measure_zero_or_one_of_isTailSet
    (nullMeasurableSet_preimage_measurableEquiv E (hmap.symm ▸ hSm))
    ((isTailSet_preimage_piCongrLeft_iff e).mpr hSt)
/-- **Oxtoby's Baire Category 0-1 Law**: every Baire-measurable tail set on `ℕ → Bool` is either
meagre or comeagre (`∈ residual (ℕ → Bool)`). -/
theorem isMeagre_or_mem_residual_of_isTailSet {S : Set (ℕ → Bool)}
    (hSb : BaireMeasurableSet S) (hSt : IsTailSet S) :
    IsMeagre S ∨ S ∈ residual (ℕ → Bool) :=
  TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hSb (isTailSet_iff_eZero_invariant.mp hSt)
/-- **Oxtoby's Baire Category 0-1 Law on countably infinite products**. -/
theorem isMeagre_or_mem_residual_of_isTailSet_of_countable {Ω : Type*} [Countable Ω] [Infinite Ω]
    {S : Set (Ω → Bool)} (hSb : BaireMeasurableSet S) (hSt : IsTailSet S) :
    IsMeagre S ∨ S ∈ residual (Ω → Bool) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
  let H : (ℕ → Bool) ≃ₜ (Ω → Bool) := Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e
  rcases isMeagre_or_mem_residual_of_isTailSet (H.baireMeasurableSet_preimage.mpr hSb)
      ((isTailSet_preimage_piCongrLeft_homeomorph_iff e).mpr hSt) with hm | hr
  · exact Or.inl (H.isMeagre_preimage.mp hm)
  · exact Or.inr (H.mem_residual_preimage.mp hr)
private lemma disjoint_preimage_compl_of_proper_ideal {α : Type*} {H : Set (α → Bool)}
    (hproper : H ≠ univ)
    (hher : ∀ x y : α → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : α → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H) :
    Disjoint H ((fun x i ↦ !(x i)) ⁻¹' H) := by
  rw [disjoint_left]; intro x hx hxc
  have htop : (fun _ : α ↦ true) ∈ H := by
    have heq : (fun i : α ↦ x i || !(x i)) = fun _ ↦ true := funext fun i ↦ by cases x i <;> rfl
    exact heq ▸ hunion x (fun i ↦ !(x i)) hx hxc
  exact hproper (eq_univ_of_forall fun z ↦ hher z (fun _ ↦ true) (fun _ _ ↦ rfl) htop)
private lemma preimage_ideal_props {Ω : Type*} (e : ℕ ≃ Ω) {H : Set (Ω → Bool)}
    (hproper : H ≠ univ)
    (hher : ∀ x y : Ω → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : Ω → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H) :
    let E : (ℕ → Bool) ≃ (Ω → Bool) := Equiv.piCongrLeft (fun _ ↦ Bool) e
    E ⁻¹' H ≠ univ ∧
      (∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ E ⁻¹' H → x ∈ E ⁻¹' H) ∧
      (∀ x y : ℕ → Bool, x ∈ E ⁻¹' H → y ∈ E ⁻¹' H → (fun i ↦ x i || y i) ∈ E ⁻¹' H) := by
  let E : (ℕ → Bool) ≃ (Ω → Bool) := Equiv.piCongrLeft (fun _ ↦ Bool) e
  have hE (x : ℕ → Bool) (j : Ω) : E x j = x (e.symm j) := piCongrLeft_bool_apply e x j
  refine ⟨fun hu ↦ ?_,
    fun x y hxy hy ↦ hher _ _ (fun j hj ↦ hE y j ▸ hxy (e.symm j) (hE x j ▸ hj)) hy,
    fun x y hx hy ↦ ?_⟩
  · exact hproper (by rw [← E.image_preimage H, hu, image_univ_of_surjective E.surjective])
  · have heq : E (fun i ↦ x i || y i) = fun j ↦ E x j || E y j := funext fun j ↦ by simp [hE]
    change E (fun i ↦ x i || y i) ∈ H; rw [heq]; exact hunion (E x) (E y) hx hy
/-- **Measure Ideal Dichotomy**: every `fairCoinMeasure`-null-measurable proper ideal tail set
`H : Set (ℕ → Bool)` has fair coin measure `0`. -/
theorem measure_eq_zero_of_isIdeal_of_isTailSet {H : Set (ℕ → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : ℕ → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (htail : IsTailSet H) (hmeas : NullMeasurableSet H fairCoinMeasure) :
    fairCoinMeasure H = 0 := by
  rcases measure_zero_or_one_of_isTailSet hmeas htail with h0 | h1
  · exact h0
  · exfalso
    let f : (ℕ → Bool) → (ℕ → Bool) := fun x i ↦ !(x i)
    have hdisj := disjoint_preimage_compl_of_proper_ideal hproper hher hunion
    have hf_meas : fairCoinMeasure (f ⁻¹' H) = 1 := by
      have heq : f ⁻¹' H = (fun x i ↦ xor true (x i)) ⁻¹' H := by ext x; simp [f]
      rw [heq, fairCoinMeasure, fairCoinMeasureOn_preimage_xor, ← fairCoinMeasure, h1]
    have hcompl : fairCoinMeasure Hᶜ = 0 := by
      have hadd := measure_add_measure_compl₀ hmeas; rw [h1, measure_univ] at hadd
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by simpa using hadd)
    have hle := (measure_mono hdisj.subset_compl_left).trans_eq hcompl
    rw [hf_meas] at hle; exact one_ne_zero (le_antisymm hle zero_le)
/-- **Measure Ideal Dichotomy** (finite-support form). -/
theorem measure_eq_zero_of_isIdeal {H : Set (ℕ → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : ℕ → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (hfin : ∀ x : ℕ → Bool, {i : ℕ | x i = true}.Finite → x ∈ H)
    (hmeas : NullMeasurableSet H fairCoinMeasure) : fairCoinMeasure H = 0 :=
  measure_eq_zero_of_isIdeal_of_isTailSet hproper hher hunion (isTailSet_of_ideal hher hunion hfin)
    hmeas
/-- **Measure Ideal Dichotomy on countably infinite products**. -/
theorem measure_eq_zero_of_isIdeal_of_isTailSet_of_countable {Ω : Type*} [Countable Ω] [Infinite Ω]
    {H : Set (Ω → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : Ω → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : Ω → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (htail : IsTailSet H) (hmeas : NullMeasurableSet H (fairCoinMeasureOn Ω)) :
    fairCoinMeasureOn Ω H = 0 := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
  let E : (ℕ → Bool) ≃ᵐ (Ω → Bool) := MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e
  have hmap : fairCoinMeasure.map E = fairCoinMeasureOn Ω := fairCoinMeasureOn_map_piCongrLeft e
  obtain ⟨hp, hh, hu⟩ := preimage_ideal_props e hproper hher hunion
  have hpre_eq : (E ⁻¹' H) = (Equiv.piCongrLeft (fun _ ↦ Bool) e) ⁻¹' H := rfl
  rw [← hmap, E.map_apply, hpre_eq]
  exact measure_eq_zero_of_isIdeal_of_isTailSet hp hh hu ((isTailSet_preimage_piCongrLeft_iff e).mpr
    htail) (hpre_eq ▸ nullMeasurableSet_preimage_measurableEquiv E (hmap.symm ▸ hmeas))
/-- **Baire Ideal Dichotomy**: every Baire-measurable proper ideal tail set `H : Set (ℕ → Bool)`
is meagre in `ℕ → Bool`. -/
theorem isMeagre_of_isIdeal_of_isTailSet {H : Set (ℕ → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : ℕ → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (htail : IsTailSet H) (hbaire : BaireMeasurableSet H) : IsMeagre H := by
  rcases isMeagre_or_mem_residual_of_isTailSet hbaire htail with hm | hr
  · exact hm
  · exfalso
    let f : (ℕ → Bool) → (ℕ → Bool) := fun x i ↦ !(x i)
    have hinv : Function.Involutive f := fun x ↦ funext fun i ↦ Bool.not_not (x i)
    have hcont : Continuous f :=
      continuous_pi fun i ↦ continuous_of_discreteTopology.comp (continuous_apply i)
    let hflip : (ℕ → Bool) ≃ₜ (ℕ → Bool) := ⟨⟨f, f, hinv, hinv⟩, hcont, hcont⟩
    have hdisj := disjoint_preimage_compl_of_proper_ideal hproper hher hunion
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (by
      simpa [IsMeagre] using
        hdisj.inter_eq ▸ Filter.inter_mem hr (hflip.mem_residual_preimage.mpr hr))
/-- **Baire Ideal Dichotomy** (finite-support form). -/
theorem isMeagre_of_isIdeal {H : Set (ℕ → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : ℕ → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (hfin : ∀ x : ℕ → Bool, {i : ℕ | x i = true}.Finite → x ∈ H)
    (hbaire : BaireMeasurableSet H) : IsMeagre H :=
  isMeagre_of_isIdeal_of_isTailSet hproper hher hunion (isTailSet_of_ideal hher hunion hfin) hbaire

/-- **Baire Ideal Dichotomy on countably infinite products**. -/
theorem isMeagre_of_isIdeal_of_isTailSet_of_countable {Ω : Type*} [Countable Ω] [Infinite Ω]
    {H : Set (Ω → Bool)} (hproper : H ≠ univ)
    (hher : ∀ x y : Ω → Bool, (∀ i, x i = true → y i = true) → y ∈ H → x ∈ H)
    (hunion : ∀ x y : Ω → Bool, x ∈ H → y ∈ H → (fun i ↦ x i || y i) ∈ H)
    (htail : IsTailSet H) (hbaire : BaireMeasurableSet H) : IsMeagre H := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Ω)
  let Hmap : (ℕ → Bool) ≃ₜ (Ω → Bool) := Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) e
  obtain ⟨hp, hh, hu⟩ := preimage_ideal_props e hproper hher hunion
  have hpre_eq : (Hmap ⁻¹' H) = (Equiv.piCongrLeft (fun _ ↦ Bool) e) ⁻¹' H := rfl
  exact Hmap.isMeagre_preimage.mp <| hpre_eq ▸ isMeagre_of_isIdeal_of_isTailSet hp hh hu
    (hpre_eq ▸ (isTailSet_preimage_piCongrLeft_homeomorph_iff e).mpr htail)
    (hpre_eq ▸ Hmap.baireMeasurableSet_preimage.mpr hbaire)
end ZeroOneLaws
/-! ### 2. $\boldsymbol{\Pi}^1_1$-Completeness of Well-Founded Descriptive Trees -/
section WellFoundedTreesAndChains
open Filter Function PiNat Set TopologicalSpace Topology
private lemma continuous_of_finset_eq {ι X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {f : (ι → X) → Bool}
    (hfin : ∃ s : Finset ι, ∀ x y : ι → X, (∀ i ∈ s, x i = y i) → f x = f y) : Continuous f := by
  rw [continuous_discrete_rng]; intro y; rw [isOpen_iff_forall_mem_open]; intro x hx
  obtain ⟨s, hs⟩ := hfin
  refine ⟨⋂ i ∈ s, (fun z : ι → X ↦ z i) ⁻¹' {x i}, fun z hz ↦ ?_,
    s.finite_toSet.isOpen_biInter fun i _ ↦ (isOpen_discrete {x i}).preimage (continuous_apply i),
    by simp⟩
  simp only [mem_iInter, mem_preimage, mem_singleton_iff] at hz
  rw [mem_preimage, mem_singleton_iff, hs z x hz]; exact hx
private lemma isOpen_pi_apply_eq {ι : Type*} (u : ι) (b : Bool) :
    IsOpen {t : ι → Bool | t u = b} := by
  rw [show {t : ι → Bool | t u = b} = (fun t ↦ t u) ⁻¹' {b} by ext; simp]
  exact (isOpen_discrete {b}).preimage (continuous_apply u)
private lemma isClosed_pi_apply_eq {ι : Type*} (u : ι) (b : Bool) :
    IsClosed {t : ι → Bool | t u = b} := by
  rw [show {t : ι → Bool | t u = b} = (fun t ↦ t u) ⁻¹' {b} by ext; simp]
  exact (isClosed_discrete {b}).preimage (continuous_apply u)
/-- Predicate asserting that `t : List ℕ → Bool` is prefix-closed (a descriptive tree). -/
def IsTreeFn (t : List ℕ → Bool) : Prop := ∀ u : List ℕ, ∀ a : ℕ, t (u ++ [a]) = true → t u = true
lemma isTreeFn_def (t : List ℕ → Bool) :
    IsTreeFn t = (∀ u : List ℕ, ∀ a : ℕ, t (u ++ [a]) = true → t u = true) := rfl
@[simp, grind =] lemma isTreeFn_iff {t : List ℕ → Bool} :
    IsTreeFn t ↔ ∀ u : List ℕ, ∀ a : ℕ, t (u ++ [a]) = true → t u = true := Iff.rfl
lemma IsTreeFn.of_append {t : List ℕ → Bool} (ht : IsTreeFn t) {u v : List ℕ}
    (huv : t (u ++ v) = true) : t u = true := by
  induction v using List.reverseRecOn with
  | nil => simpa using huv
  | append_singleton w a ih => rw [← List.append_assoc] at huv; exact ih (ht (u ++ w) a huv)
lemma IsTreeFn.of_prefix {t : List ℕ → Bool} (ht : IsTreeFn t) {u v : List ℕ} (huv : u <+: v)
    (hv : t v = true) : t u = true := by obtain ⟨_, rfl⟩ := huv; exact ht.of_append hv
theorem isClosed_isTreeFn : IsClosed {t : List ℕ → Bool | IsTreeFn t} := by
  rw [show {t : List ℕ → Bool | IsTreeFn t} = ⋂ p : List ℕ × ℕ,
    ({t : List ℕ → Bool | t (p.1 ++ [p.2]) = true}ᶜ ∪ {t : List ℕ → Bool | t p.1 = true}) by
    ext t; simp [IsTreeFn, imp_iff_not_or]]
  exact isClosed_iInter fun p ↦
    (isOpen_pi_apply_eq (p.1 ++ [p.2]) true).isClosed_compl.union (isClosed_pi_apply_eq p.1 true)
/-- The set of well-founded descriptive trees encoded as Boolean indicators `List ℕ → Bool`. -/
def wellFoundedTreeSet : Set (List ℕ → Bool) :=
  {t | IsTreeFn t ∧ ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, t (List.ofFn fun i : Fin n ↦ α i) = true}
lemma wellFoundedTreeSet_def : wellFoundedTreeSet =
    {t | IsTreeFn t ∧ ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, t (List.ofFn fun i : Fin n ↦ α i) = true} := rfl
@[simp, grind =] lemma mem_wellFoundedTreeSet_iff {t : List ℕ → Bool} : t ∈ wellFoundedTreeSet ↔
    IsTreeFn t ∧ ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ, t (List.ofFn fun i : Fin n ↦ α i) = true := Iff.rfl
private lemma isClosed_apply_ofFn_eq_true (n : ℕ) :
    IsClosed {q : (List ℕ → Bool) × (ℕ → ℕ) | q.1 (List.ofFn (fun i : Fin n ↦ q.2 i)) = true} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro ⟨t₀, α₀⟩ hq
  let u₀ : List ℕ := List.ofFn (fun i : Fin n ↦ α₀ i)
  refine ⟨{t : List ℕ → Bool | t u₀ = false} ×ˢ wordCylinder u₀, fun ⟨t, α⟩ ⟨ht, hα⟩ ↦ ?_,
    (isOpen_pi_apply_eq u₀ false).prod (isOpen_wordCylinder u₀),
    ⟨by simpa [Bool.not_eq_true] using hq, mem_wordCylinder_iff.mpr fun i hi ↦ by simp [u₀]⟩⟩
  have hlist : List.ofFn (fun i : Fin n ↦ α i) = u₀ := List.ext_getElem (by simp [u₀])
    fun i hi₁ _ ↦ by
      have hget := mem_wordCylinder_iff.mp hα i (by simpa [u₀] using hi₁)
      dsimp only at hget; rw [List.getElem_ofFn]; simpa [u₀] using hget
  simp only [mem_compl_iff, mem_ofPred_eq, hlist]; exact Bool.eq_false_iff.mp ht
/-- `wellFoundedTreeSet` belongs to $\boldsymbol{\Pi}^1_1(\mathrm{List}\;\mathbb{N} \to
\mathrm{Bool})$. -/
theorem isProjectivePi_one_wellFoundedTreeSet : IsProjectivePi 1 wellFoundedTreeSet := by
  rw [isProjectivePi_iff, show wellFoundedTreeSetᶜ = {t : List ℕ → Bool | ¬ IsTreeFn t} ∪
      {t : List ℕ → Bool | ∃ α : ℕ → ℕ, ∀ n : ℕ, t (List.ofFn (fun i : Fin n ↦ α i)) = true} by
    ext t; simp only [mem_compl_iff, mem_wellFoundedTreeSet_iff, mem_union, mem_ofPred_eq]; tauto]
  refine IsProjectiveSigma.union ?_ ?_
  · rw [show {t : List ℕ → Bool | ¬ IsTreeFn t} = ⋃ p : List ℕ × ℕ,
      {t : List ℕ → Bool | t (p.1 ++ [p.2]) = true ∧ t p.1 = false} by
      ext t; simp only [mem_ofPred_eq, isTreeFn_iff, mem_iUnion, Prod.exists]
      push Not; simp only [Bool.not_eq_true]]
    exact IsProjectiveSigma.iUnion fun p ↦ IsClosed.isProjectiveSigma_one
      ((isClosed_pi_apply_eq (p.1 ++ [p.2]) true).inter (isClosed_pi_apply_eq p.1 false))
  · rw [isProjectiveSigma_one_iff]
    exact ⟨⋂ n, {q : (List ℕ → Bool) × (ℕ → ℕ) | q.1 (List.ofFn (fun i : Fin n ↦ q.2 i)) = true},
      isClosed_iInter isClosed_apply_ofFn_eq_true, by ext t; simp [mem_image, Prod.exists]⟩
private lemma prefix_ofFn_of_le (α : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    List.ofFn (fun i : Fin m ↦ α i) <+: List.ofFn (fun i : Fin n ↦ α i) := by
  have htake : (List.ofFn fun i : Fin n ↦ α i).take m = List.ofFn fun i : Fin m ↦ α i := by
    apply List.ext_getElem <;> simp [hmn]
  rw [← htake]; exact List.take_prefix m _
/-- `wellFoundedTreeSet` is $\boldsymbol{\Pi}^1_1$-hard. -/
theorem isProjectivePiHard_one_wellFoundedTreeSet : IsProjectivePiHard 1 wellFoundedTreeSet := by
  classical
  intro A hA; rw [isProjectivePi_iff, isProjectiveSigma_one_iff] at hA
  obtain ⟨F, hF_closed, hFA⟩ := hA
  let g : (ℕ → ℕ) → (List ℕ → Bool) := fun α s ↦
    decide ((wordCylinder (List.ofFn fun i : Fin s.length ↦ α i) ×ˢ wordCylinder s ∩ F).Nonempty)
  refine ⟨g, continuous_pi fun s ↦
    continuous_of_finset_eq ⟨Finset.range s.length, fun α₁ α₂ h ↦ ?_⟩, ?_⟩
  · have hlist : (List.ofFn fun i : Fin s.length ↦ α₁ i) =
        List.ofFn fun i : Fin s.length ↦ α₂ i :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        rw [List.getElem_ofFn, List.getElem_ofFn]
        exact h i (Finset.mem_range.mpr (by simpa using hi))
    simp [g, hlist]
  · ext α; simp only [mem_preimage, mem_wellFoundedTreeSet_iff]
    have htree : IsTreeFn (g α) := fun u a hua ↦ by
      simp only [g, decide_eq_true_eq] at hua ⊢
      obtain ⟨⟨α', β'⟩, ⟨hα', hβ'⟩, hF'⟩ := hua
      exact ⟨(α', β'), ⟨(prefix_ofFn_of_le α (by simp)).wordCylinder_subset hα',
        (List.prefix_append u [a]).wordCylinder_subset hβ'⟩, hF'⟩
    have hbranch : (∃ β : ℕ → ℕ, ∀ n : ℕ, g α (List.ofFn fun i : Fin n ↦ β i) = true) ↔
        ∃ β : ℕ → ℕ, (α, β) ∈ F := by
      refine ⟨fun ⟨β, hβ⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ⟨β, fun n ↦ ?_⟩⟩
      · have h_ex : ∀ n, ∃ p ∈ F, p.1 ∈ wordCylinder (List.ofFn fun i : Fin n ↦ α i) ∧
            p.2 ∈ wordCylinder (List.ofFn fun i : Fin n ↦ β i) := fun n ↦ by
          have hn := hβ n; simp only [g, List.length_ofFn, decide_eq_true_eq] at hn
          obtain ⟨p, ⟨hp₁, hp₂⟩, hpF⟩ := hn; exact ⟨p, hpF, hp₁, hp₂⟩
        choose p hpF hp₁ hp₂ using h_ex
        have htend {γ : ℕ → ℕ} {q : ℕ → ℕ → ℕ}
            (hq : ∀ n, q n ∈ wordCylinder (List.ofFn fun i : Fin n ↦ γ i)) :
            Tendsto q atTop (𝓝 γ) := tendsto_pi_nhds.mpr fun i ↦
          tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦ by
            have hm := mem_wordCylinder_iff.mp (hq n) i (by simp; omega)
            rw [List.getElem_ofFn] at hm; exact hm
        exact ⟨β, hF_closed.mem_of_tendsto ((htend hp₁).prodMk_nhds (htend hp₂))
          (Eventually.of_forall hpF)⟩
      · simp only [g, List.length_ofFn, decide_eq_true_eq]
        exact ⟨(α, β), ⟨mem_wordCylinder_iff.mpr fun i _ ↦ by simp,
          mem_wordCylinder_iff.mpr fun i _ ↦ by simp⟩, hβ⟩
    have hnot : (α ∈ A) ↔ ¬ ∃ β : ℕ → ℕ, (α, β) ∈ F := by
      have hc : α ∈ Aᶜ ↔ ∃ β : ℕ → ℕ, (α, β) ∈ F := by rw [hFA]; simp [mem_image, Prod.exists]
      simpa using not_congr hc
    rw [hnot, ← hbranch]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨htree, h⟩⟩

/-- **$\boldsymbol{\Pi}^1_1$-completeness of `wellFoundedTreeSet`** on `List ℕ → Bool`. -/
theorem isProjectivePiComplete_wellFoundedTreeSet : IsProjectivePiComplete 1 wellFoundedTreeSet :=
  ⟨isProjectivePi_one_wellFoundedTreeSet, isProjectivePiHard_one_wellFoundedTreeSet⟩
/-- Prefix-preserving unary encoding of `List ℕ` into `List Bool`. -/
def natListToBoolList : List ℕ → List Bool
  | [] => []
  | n :: ns => List.replicate n false ++ [true] ++ natListToBoolList ns
@[simp, grind =] lemma natListToBoolList_nil : natListToBoolList [] = [] := rfl
@[simp, grind =] lemma natListToBoolList_cons (n : ℕ) (ns : List ℕ) :
    natListToBoolList (n :: ns) = List.replicate n false ++ [true] ++ natListToBoolList ns := rfl
@[simp, grind =] lemma natListToBoolList_append (u v : List ℕ) :
    natListToBoolList (u ++ v) = natListToBoolList u ++ natListToBoolList v := by
  induction u with | nil => simp | cons n us ih => simp [ih, List.append_assoc]
private lemma getElem_natListToBoolList_lt {n : ℕ} {ns : List ℕ} {i : ℕ} (hi : i < n)
    (hlen : i < (natListToBoolList (n :: ns)).length) :
    (natListToBoolList (n :: ns))[i] = false := by
  have hi' : i < (List.replicate n false ++ [true]).length := by simp; omega
  have h1 : (natListToBoolList (n :: ns))[i] =
      (List.replicate n false ++ [true] ++ natListToBoolList ns)[i]'(by simpa using hlen) := rfl
  rw [h1, List.getElem_append_left hi', List.getElem_append_left (by simpa using hi),
    List.getElem_replicate]
private lemma getElem_natListToBoolList_self (n : ℕ) (ns : List ℕ) :
    (natListToBoolList (n :: ns))[n]'(by simp) = true := by
  have hlt : n < (List.replicate n false ++ [true]).length := by simp
  have h1 : (natListToBoolList (n :: ns))[n]'(by simp) =
      (List.replicate n false ++ [true] ++ natListToBoolList ns)[n]'(by simp) := rfl
  rw [h1, List.getElem_append_left hlt, List.getElem_append_right (by simp)]; simp
/-- `natListToBoolList` preserves and reflects `<+:`. -/
theorem natListToBoolList_prefix_iff {u v : List ℕ} :
    u <+: v ↔ natListToBoolList u <+: natListToBoolList v := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨natListToBoolList w, by rw [← hw, natListToBoolList_append]⟩, fun h ↦ ?_⟩
  induction u generalizing v with
  | nil => exact List.nil_prefix
  | cons n us ih =>
    cases v with
    | nil => have hlen := h.length_le; simp at hlen
    | cons m vs =>
      have hnm : n = m := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hn : n < (natListToBoolList (n :: us)).length := by simp
          have heq := h.getElem hn
          rw [getElem_natListToBoolList_self n us,
            getElem_natListToBoolList_lt hlt (lt_of_lt_of_le hn h.length_le)] at heq
          simp at heq
        · have hm : m < (natListToBoolList (n :: us)).length := by simp; omega
          have heq := h.getElem hm
          rw [getElem_natListToBoolList_lt hgt hm, getElem_natListToBoolList_self m vs] at heq
          simp at heq
      subst hnm; obtain ⟨w, hw⟩ := h; simp only [natListToBoolList_cons, List.append_assoc] at hw
      exact List.cons_prefix_cons.mpr
        ⟨rfl, ih ⟨w, List.append_cancel_left (List.append_cancel_left hw)⟩⟩
theorem injective_natListToBoolList : Injective natListToBoolList := fun u v huv ↦ by
  have h1 : u <+: v := natListToBoolList_prefix_iff.mpr (huv ▸ List.prefix_refl _)
  have h2 : v <+: u := natListToBoolList_prefix_iff.mpr (huv.symm ▸ List.prefix_refl _)
  exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
private lemma natListToBoolList_ne_replicate_false (u : List ℕ) (k : ℕ) :
    natListToBoolList u ≠ List.replicate (k + 1) false := by
  cases u with
  | nil => simp
  | cons n ns =>
    intro h; have hm : true ∈ natListToBoolList (n :: ns) := by simp
    rw [h] at hm; simp at hm
/-- The set of Boolean indicators `H : List Bool → Bool` admitting no infinite strictly
length-increasing prefix chain on which `H (c n) = true`. -/
def noInfiniteChainBool : Set (List Bool → Bool) :=
  {H : List Bool → Bool | ¬ ∃ c : ℕ → List Bool,
    StrictMono (fun n ↦ (c n).length) ∧ (∀ n, c n <+: c (n + 1)) ∧ (∀ n, H (c n) = true)}
lemma noInfiniteChainBool_def : noInfiniteChainBool = {H : List Bool → Bool | ¬ ∃ c : ℕ → List Bool,
    StrictMono (fun n ↦ (c n).length) ∧ (∀ n, c n <+: c (n + 1)) ∧ (∀ n, H (c n) = true)} := rfl
@[simp, grind =] lemma mem_noInfiniteChainBool_iff {H : List Bool → Bool} :
    H ∈ noInfiniteChainBool ↔ ¬ ∃ c : ℕ → List Bool,
      StrictMono (fun n ↦ (c n).length) ∧ (∀ n, c n <+: c (n + 1)) ∧ (∀ n, H (c n) = true) :=
  Iff.rfl
/-- `noInfiniteChainBool` belongs to $\boldsymbol{\Pi}^1_1(\mathrm{List}\;\mathrm{Bool} \to
\mathrm{Bool})$. -/
theorem isProjectivePi_one_noInfiniteChainBool : IsProjectivePi 1 noInfiniteChainBool := by
  classical
  rw [isProjectivePi_iff, isProjectiveSigma_one_iff]
  obtain ⟨e, he⟩ := exists_surjective_nat (List Bool)
  let F : Set ((List Bool → Bool) × (ℕ → ℕ)) :=
    {q | (∀ n, (e (q.2 n)).length < (e (q.2 (n + 1))).length) ∧
      (∀ n, e (q.2 n) <+: e (q.2 (n + 1))) ∧ (∀ n, q.1 (e (q.2 n)) = true)}
  have hcl_snd (P : List Bool → List Bool → Prop) (n : ℕ) : IsClosed
      {q : (List Bool → Bool) × (ℕ → ℕ) | P (e (q.2 n)) (e (q.2 (n + 1)))} := by
    have hc : Continuous (fun α : ℕ → ℕ ↦ decide (P (e (α n)) (e (α (n + 1))))) :=
      continuous_of_finset_eq (X := ℕ) ⟨{n, n + 1}, fun α₁ α₂ h ↦ by
        simp [h n (by simp), h (n + 1) (by simp)]⟩
    rw [show {q : (List Bool → Bool) × (ℕ → ℕ) | P (e (q.2 n)) (e (q.2 (n + 1)))} =
      (fun q ↦ decide (P (e (q.2 n)) (e (q.2 (n + 1))))) ⁻¹' {true} by ext q; simp]
    exact (isClosed_discrete ({true} : Set Bool)).preimage (hc.comp continuous_snd)
  refine ⟨F, ?_, ?_⟩
  · rw [show F = (⋂ n, {q : (List Bool → Bool) × (ℕ → ℕ) |
        (e (q.2 n)).length < (e (q.2 (n + 1))).length}) ∩
        (⋂ n, {q : (List Bool → Bool) × (ℕ → ℕ) | e (q.2 n) <+: e (q.2 (n + 1))}) ∩
        (⋂ n, {q : (List Bool → Bool) × (ℕ → ℕ) | q.1 (e (q.2 n)) = true}) by
      ext q; simp [F, mem_iInter, and_assoc]]
    refine ((isClosed_iInter (hcl_snd (fun a b ↦ a.length < b.length))).inter
      (isClosed_iInter (hcl_snd (· <+: ·)))).inter (isClosed_iInter fun n ↦ ?_)
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; rintro ⟨H₀, α₀⟩ hq
    have hc : Continuous (fun α : ℕ → ℕ ↦ decide (α n = α₀ n)) :=
      continuous_of_finset_eq (X := ℕ) ⟨{n}, fun α₁ α₂ h ↦ by simp [h n (by simp)]⟩
    have hU2 : IsOpen {α : ℕ → ℕ | α n = α₀ n} := by
      rw [show {α : ℕ → ℕ | α n = α₀ n} = (fun α ↦ decide (α n = α₀ n)) ⁻¹' {true} by ext; simp]
      exact (isOpen_discrete ({true} : Set Bool)).preimage hc
    refine ⟨{H : List Bool → Bool | H (e (α₀ n)) = false} ×ˢ {α : ℕ → ℕ | α n = α₀ n},
      fun ⟨H, α⟩ ⟨hH, hα⟩ ↦ ?_, (isOpen_pi_apply_eq (e (α₀ n)) false).prod hU2,
      ⟨by simpa [Bool.not_eq_true] using hq, rfl⟩⟩
    have hH' : H (e (α₀ n)) = false := hH; have hα' : α n = α₀ n := hα
    simp only [mem_compl_iff, mem_ofPred_eq, hα']; exact Bool.eq_false_iff.mp hH'
  · ext H; simp only [mem_compl_iff, mem_noInfiniteChainBool_iff, not_not, mem_image, Prod.exists,
      exists_and_right, exists_eq_right, F]
    refine ⟨fun ⟨c, hsm, hpref, hH⟩ ↦ ?_, fun ⟨α, hlt, hpref, hH⟩ ↦
      ⟨fun n ↦ e (α n), strictMono_nat_of_lt_succ hlt, hpref, hH⟩⟩
    choose α hα using fun n ↦ he (c n)
    exact ⟨α, fun n ↦ by rw [hα n, hα (n + 1)]; exact hsm (Nat.lt_succ_self n),
      fun n ↦ by rw [hα n, hα (n + 1)]; exact hpref n, fun n ↦ by rw [hα n]; exact hH n⟩
private noncomputable def treeToBoolChain (pairEnum : ℕ → List ℕ × ℕ)
    (t : List ℕ → Bool) (w : List Bool) : Bool := by
  classical
  exact if h₁ : ∃ u : List ℕ, natListToBoolList u = w then t h₁.choose
    else if h₂ : ∃ k : ℕ, List.replicate (k + 1) false = w then
      (List.range (h₂.choose + 1)).any fun m ↦
        t ((pairEnum m).1 ++ [(pairEnum m).2]) && !(t (pairEnum m).1)
    else false
private lemma continuous_treeToBoolChain (pairEnum : ℕ → List ℕ × ℕ) :
    Continuous (treeToBoolChain pairEnum) := by
  classical
  refine continuous_pi fun w ↦ ?_
  by_cases h₁ : ∃ u : List ℕ, natListToBoolList u = w
  · rw [show (fun t ↦ treeToBoolChain pairEnum t w) = fun t ↦ t h₁.choose by
      ext t; simp [treeToBoolChain, h₁]]; exact continuous_apply h₁.choose
  · by_cases h₂ : ∃ k : ℕ, List.replicate (k + 1) false = w
    · rw [show (fun t ↦ treeToBoolChain pairEnum t w) = fun t ↦
          (List.range (h₂.choose + 1)).any fun m ↦
            t ((pairEnum m).1 ++ [(pairEnum m).2]) && !(t (pairEnum m).1) by
        ext t; simp [treeToBoolChain, h₁, h₂]]
      refine continuous_of_finset_eq ⟨(Finset.range (h₂.choose + 1)).image
          (fun m ↦ (pairEnum m).1 ++ [(pairEnum m).2]) ∪
          (Finset.range (h₂.choose + 1)).image (fun m ↦ (pairEnum m).1), fun t₁ t₂ ht ↦ ?_⟩
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true']
      refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
      have hm' := Finset.mem_range.mpr hm
      rw [ht _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm')),
        ht _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm'))]
    · rw [show (fun t ↦ treeToBoolChain pairEnum t w) = fun _ ↦ false by
        ext t; simp [treeToBoolChain, h₁, h₂]]; exact continuous_const
/-- `noInfiniteChainBool` is $\boldsymbol{\Pi}^1_1$-hard. -/
theorem isProjectivePiHard_one_noInfiniteChainBool : IsProjectivePiHard 1 noInfiniteChainBool := by
  classical
  obtain ⟨pairEnum, hpairEnum⟩ := exists_surjective_nat (List ℕ × ℕ)
  let φ := treeToBoolChain pairEnum
  have hφ_nat (t : List ℕ → Bool) (u : List ℕ) : φ t (natListToBoolList u) = t u := by
    have h₁ : ∃ v : List ℕ, natListToBoolList v = natListToBoolList u := ⟨u, rfl⟩
    dsimp only [φ, treeToBoolChain]
    rw [dite_eq_left h₁, injective_natListToBoolList h₁.choose_spec]
  have hφ_rep (t : List ℕ → Bool) (k : ℕ) :
      φ t (List.replicate (k + 1) false) = (List.range (k + 1)).any fun m ↦
        t ((pairEnum m).1 ++ [(pairEnum m).2]) && !(t (pairEnum m).1) := by
    have h₁ : ¬ ∃ u : List ℕ, natListToBoolList u = List.replicate (k + 1) false :=
      fun ⟨u, hu⟩ ↦ natListToBoolList_ne_replicate_false u k hu
    have h₂ : ∃ j : ℕ, List.replicate (j + 1) false = List.replicate (k + 1) false := ⟨k, rfl⟩
    have hch : h₂.choose = k := by
      have hlen := congrArg List.length h₂.choose_spec; simp only [List.length_replicate] at hlen
      omega
    dsimp only [φ, treeToBoolChain]; rw [dite_eq_right h₁, dite_eq_left h₂, hch]
  have hpre : φ ⁻¹' noInfiniteChainBool = wellFoundedTreeSet := by
    ext t; simp only [mem_preimage, mem_noInfiniteChainBool_iff, mem_wellFoundedTreeSet_iff]
    refine ⟨fun hnot ↦ ⟨?_, ?_⟩, fun ⟨htree, hwf⟩ ⟨c, hsm, hpref, hc⟩ ↦ ?_⟩
    · by_contra hnt; simp only [IsTreeFn, not_forall, Bool.not_eq_true] at hnt
      obtain ⟨u, a, hua, hu⟩ := hnt; obtain ⟨m₀, hm₀⟩ := hpairEnum (u, a)
      refine hnot ⟨fun n ↦ List.replicate (m₀ + 1 + n) false,
        strictMono_nat_of_lt_succ fun n ↦ by simp,
        fun n ↦ ⟨[false], by dsimp only; rw [show m₀ + 1 + (n + 1) = (m₀ + 1 + n) + 1 by omega,
          List.replicate_succ']⟩,
        fun n ↦ by
          dsimp only; rw [show m₀ + 1 + n = (m₀ + n) + 1 by omega, hφ_rep, List.any_eq_true]
          exact ⟨m₀, List.mem_range.mpr (by omega), by simp [hm₀, hua, hu]⟩⟩
    · rintro ⟨α, hα⟩
      refine hnot ⟨fun n ↦ natListToBoolList (List.ofFn fun i : Fin n ↦ α i),
        strictMono_nat_of_lt_succ fun n ↦ ?_,
        fun n ↦ natListToBoolList_prefix_iff.mp (prefix_ofFn_of_le α (Nat.le_succ n)),
        fun n ↦ by dsimp only; rw [hφ_nat]; exact hα n⟩
      have hsucc : (List.ofFn fun i : Fin (n + 1) ↦ α i) =
          (List.ofFn fun i : Fin n ↦ α i) ++ [α n] := by
        rw [List.ofFn_succ', List.concat_eq_append]; rfl
      dsimp only; rw [hsucc, natListToBoolList_append, List.length_append]; simp [natListToBoolList]
    · have hnat : ∀ n, ∃ u : List ℕ, c n = natListToBoolList u := fun n ↦ by
        have hcn := hc n; dsimp only [φ, treeToBoolChain] at hcn
        split_ifs at hcn with h₁ h₂
        · exact ⟨h₁.choose, h₁.choose_spec.symm⟩
        · exfalso; rw [List.any_eq_true] at hcn; obtain ⟨m, -, hm⟩ := hcn
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
          have := htree (pairEnum m).1 (pairEnum m).2 hm.1; simp [hm.2] at this
      choose u hu using hnat
      have hu_pref : ∀ n, u n <+: u (n + 1) := fun n ↦
        natListToBoolList_prefix_iff.mpr (hu n ▸ hu (n + 1) ▸ hpref n)
      have hu_lt : ∀ n, (u n).length < (u (n + 1)).length := fun n ↦ by
        have hne : u n ≠ u (n + 1) := fun h ↦ by
          have hlt := hsm (Nat.lt_succ_self n); dsimp only at hlt
          rw [hu n, hu (n + 1), h] at hlt; exact lt_irrefl _ hlt
        exact lt_of_le_of_ne (hu_pref n).length_le fun hlen ↦ hne ((hu_pref n).eq_of_length hlen)
      have hu_len : ∀ n, n ≤ (u n).length := fun n ↦ by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (hu_lt n))
      let α : ℕ → ℕ :=
        fun n ↦ (u (n + 1))[n]'(lt_of_lt_of_le (Nat.lt_succ_self n) (hu_len (n + 1)))
      apply hwf; refine ⟨α, fun n ↦ htree.of_prefix ?_ (by simpa [hu n, hφ_nat] using hc n)⟩
      rw [List.prefix_iff_eq_take]; apply List.ext_getElem (by simp [hu_len n]); intro i hi₁ _
      have hsub : u (i + 1) <+: u n := by
        have hle_m : ∀ {a b : ℕ}, a ≤ b → u a <+: u b := fun {a b} hab ↦ by
          induction hab with
          | refl => exact List.prefix_refl _
          | step _ ih => exact ih.trans (hu_pref _)
        exact hle_m (Nat.succ_le_of_lt (by simpa using hi₁))
      simp only [List.getElem_ofFn, List.getElem_take, α]
      exact hsub.getElem (lt_of_lt_of_le (Nat.lt_succ_self i) (hu_len (i + 1)))
  intro A hA; obtain ⟨g, hg_cont, hg_pre⟩ := isProjectivePiHard_one_wellFoundedTreeSet A hA
  exact ⟨φ ∘ g, (continuous_treeToBoolChain pairEnum).comp hg_cont,
    by rw [preimage_comp, hpre, hg_pre]⟩
/-- **$\boldsymbol{\Pi}^1_1$-completeness of `noInfiniteChainBool`** on `List Bool → Bool`. -/
theorem isProjectivePiComplete_noInfiniteChainBool : IsProjectivePiComplete 1 noInfiniteChainBool :=
  ⟨isProjectivePi_one_noInfiniteChainBool, isProjectivePiHard_one_noInfiniteChainBool⟩
end WellFoundedTreesAndChains
/-! ### 3. Mazur $F_\sigma$-Ideal Filtration & Cantor–Bendixson Lexicographic Rank -/
section MazurFiltration
open Set
/-- **Mazur's closed hereditary filtration theorem**: any $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$)
hereditary `||`-closed subset `I : Set (Ω → Bool)` decomposes as `I = ⋃ n, L n` with each `L n`
closed and hereditary and `x, y ∈ L n → (fun k ↦ x k || y k) ∈ L (n + 1)`. -/
theorem mazur_exists_closed_hereditary_filtration {Ω : Type*} {I : Set (Ω → Bool)}
    (hI : IsBoldfaceSigma0 2 I)
    (hher : ∀ x y : Ω → Bool, (∀ k, x k = true → y k = true) → y ∈ I → x ∈ I)
    (hunion : ∀ x y : Ω → Bool, x ∈ I → y ∈ I → (fun k ↦ x k || y k) ∈ I) :
    ∃ L : ℕ → Set (Ω → Bool), I = ⋃ n, L n ∧ (∀ n, IsClosed (L n)) ∧
      (∀ n x y, (∀ k, x k = true → y k = true) → y ∈ L n → x ∈ L n) ∧
      (∀ n x y, x ∈ L n → y ∈ L n → (fun k ↦ x k || y k) ∈ L (n + 1)) := by
  obtain ⟨F, hF_closed, rfl⟩ := isBoldfaceSigma0_two_iff_exists_isClosed.mp hI
  let R : Set ((Ω → Bool) × (Ω → Bool)) :=
    ⋂ k : Ω, {p : (Ω → Bool) × (Ω → Bool) | p.1 k = true → p.2 k = true}
  have hR_closed : IsClosed R := isClosed_iInter fun k ↦ by
    rw [show {p : (Ω → Bool) × (Ω → Bool) | p.1 k = true → p.2 k = true} =
      ((fun p : (Ω → Bool) × (Ω → Bool) ↦ p.1 k) ⁻¹' {true})ᶜ ∪
      ((fun p : (Ω → Bool) × (Ω → Bool) ↦ p.2 k) ⁻¹' {true}) by ext p; simp [imp_iff_not_or]]
    exact ((isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply k).comp continuous_fst)).isClosed_compl.union
      ((isClosed_discrete ({true} : Set Bool)).preimage ((continuous_apply k).comp continuous_snd))
  let K : ℕ → Set (Ω → Bool) := fun n ↦ Prod.fst '' (R ∩ (univ ×ˢ F n))
  have hK_mem (n : ℕ) (x : Ω → Bool) : x ∈ K n ↔ ∃ y ∈ F n, ∀ k, x k = true → y k = true := by
    simp only [K, R, mem_image, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_prod, mem_univ,
      true_and, Prod.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨y, h1, h2⟩ ↦ ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ ↦ ⟨y, h2, h1⟩⟩
  have hK_closed (n : ℕ) : IsClosed (K n) :=
    isClosedMap_fst_of_compactSpace _ (hR_closed.inter (isClosed_univ.prod (hF_closed n)))
  have hK_her (n : ℕ) : ∀ x y, (∀ k, x k = true → y k = true) → y ∈ K n → x ∈ K n :=
    fun x y hxy hy ↦ let ⟨z, hzF, hyz⟩ := (hK_mem n y).mp hy
      (hK_mem n x).mpr ⟨z, hzF, fun k hk ↦ hyz k (hxy k hk)⟩
  let joinMap : (Ω → Bool) × (Ω → Bool) → (Ω → Bool) := fun p k ↦ p.1 k || p.2 k
  have hjoin_cont : Continuous joinMap := continuous_pi fun k ↦ by
    have hf : Continuous (fun p : Bool × Bool ↦ p.1 || p.2) := continuous_of_discreteTopology
    exact hf.comp (Continuous.prodMk ((continuous_apply k).comp continuous_fst)
      ((continuous_apply k).comp continuous_snd))
  let L : ℕ → Set (Ω → Bool) := Nat.rec (K 0) fun n Ln ↦ K (n + 1) ∪ joinMap '' (Ln ×ˢ Ln)
  have hL_closed : ∀ n, IsClosed (L n) := fun n ↦ by
    induction n with
    | zero => exact hK_closed 0
    | succ n ih =>
      exact (hK_closed (n + 1)).union ((ih.isCompact.prod ih.isCompact).image hjoin_cont).isClosed
  have hL_her : ∀ n x y, (∀ k, x k = true → y k = true) → y ∈ L n → x ∈ L n := fun n ↦ by
    induction n with
    | zero => exact hK_her 0
    | succ n ih =>
      rintro x y hxy (hyK | ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩)
      · exact Or.inl (hK_her (n + 1) x y hxy hyK)
      · refine Or.inr ⟨(fun k ↦ x k && a k, fun k ↦ x k && b k),
          ⟨ih _ a (fun k hk ↦ by simp_all) ha, ih _ b (fun k hk ↦ by simp_all) hb⟩,
          funext fun k ↦ ?_⟩
        have hjoin_k := congrFun hab k; cases hxk : x k
        · simp [joinMap, hxk]
        · have hyk : a k || b k = true := by simpa [joinMap, ← hjoin_k] using hxy k hxk
          cases ha_k : a k <;> cases hb_k : b k <;> simp_all [joinMap]
  have hL_sub : ∀ n, L n ⊆ ⋃ m, F m := fun n ↦ by
    induction n with
    | zero =>
      exact fun x hx ↦ let ⟨y, hyF, hxy⟩ := (hK_mem 0 x).mp hx
        hher x y hxy (mem_iUnion.mpr ⟨0, hyF⟩)
    | succ n ih =>
      rintro z (hzK | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
      · obtain ⟨y, hyF, hzy⟩ := (hK_mem (n + 1) z).mp hzK
        exact hher z y hzy (mem_iUnion.mpr ⟨n + 1, hyF⟩)
      · exact hunion a b (ih ha) (ih hb)
  refine ⟨L, Subset.antisymm (iUnion_subset fun n ↦ ?_) (iUnion_subset hL_sub), hL_closed, hL_her,
    fun n x y hx hy ↦ Or.inr ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
  have hF_sub : F n ⊆ K n := fun x hx ↦ (hK_mem n x).mpr ⟨x, hx, fun _ h ↦ h⟩
  have hKL : K n ⊆ L n := by cases n <;> [exact Subset.rfl; exact subset_union_left]
  exact hF_sub.trans (hKL.trans (subset_iUnion L n))
end MazurFiltration
namespace FinsetFamily
open Filter Ordinal Set TopologicalSpace Topology
open scoped CantorBendixson
universe u
/-- Characteristic map embedding `Finset ℕ` into Cantor space `ℕ → Bool`. -/
def toCantor (s : Finset ℕ) : ℕ → Bool := fun n ↦ decide (n ∈ s)
lemma toCantor_def (s : Finset ℕ) : toCantor s = fun n ↦ decide (n ∈ s) := rfl
@[simp, grind =] lemma toCantor_apply (s : Finset ℕ) (n : ℕ) : toCantor s n = decide (n ∈ s) := rfl
theorem injective_toCantor : Function.Injective toCantor := fun s t hst ↦
  Finset.ext fun n ↦ by simpa using congrFun hst n
@[simp, grind =] lemma toCantor_empty : toCantor ∅ = fun _ ↦ false := rfl
/-- A family `F : Set (Finset ℕ)` is **hereditary** if it is downward closed under `⊆`. -/
def IsHereditary (F : Set (Finset ℕ)) : Prop := ∀ ⦃s t : Finset ℕ⦄, s ⊆ t → t ∈ F → s ∈ F
lemma isHereditary_def (F : Set (Finset ℕ)) :
    IsHereditary F = ∀ ⦃s t : Finset ℕ⦄, s ⊆ t → t ∈ F → s ∈ F := rfl
@[simp, grind =] lemma isHereditary_iff {F : Set (Finset ℕ)} :
    IsHereditary F ↔ ∀ ⦃s t : Finset ℕ⦄, s ⊆ t → t ∈ F → s ∈ F := Iff.rfl
/-- A family `F : Set (Finset ℕ)` is **compact hereditary** if it is hereditary and every
`A : Set ℕ` all of whose finite subsets belong to `F` is finite. -/
def IsCompactHereditary (F : Set (Finset ℕ)) : Prop :=
  IsHereditary F ∧ ∀ A : Set ℕ, (∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → s ∈ F) → A.Finite
lemma isCompactHereditary_def (F : Set (Finset ℕ)) : IsCompactHereditary F =
    (IsHereditary F ∧ ∀ A : Set ℕ, (∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → s ∈ F) → A.Finite) := rfl
@[simp, grind =] lemma isCompactHereditary_iff {F : Set (Finset ℕ)} : IsCompactHereditary F ↔
    IsHereditary F ∧ ∀ A : Set ℕ, (∀ s : Finset ℕ, (s : Set ℕ) ⊆ A → s ∈ F) → A.Finite := Iff.rfl
lemma IsCompactHereditary.mono {F G : Set (Finset ℕ)} (hF : IsCompactHereditary F)
    (hGF : G ⊆ F) (hG : IsHereditary G) : IsCompactHereditary G :=
  ⟨hG, fun _ hA ↦ hF.2 _ fun s hs ↦ hGF (hA s hs)⟩
private lemma exists_fin_bound_nhds_cantor {x : ℕ → Bool} {U : Set (ℕ → Bool)} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ y : ℕ → Bool, (∀ i < N, y i = x i) → y ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU; obtain ⟨I, t, ht, hsub⟩ := hU
  refine ⟨I.sup id + 1, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  rw [hy i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]; exact mem_of_mem_nhds (ht i)
private lemma mem_closure_toCantor_image_iff {F : Set (Finset ℕ)} (hF : IsHereditary F)
    {x : ℕ → Bool} :
    x ∈ closure (toCantor '' F) ↔ ∀ s : Finset ℕ, (s : Set ℕ) ⊆ {n | x n = true} → s ∈ F := by
  refine ⟨fun hx s hs ↦ ?_, fun h ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_⟩
  · let U : Set (ℕ → Bool) := ⋂ n ∈ s, (fun y : ℕ → Bool ↦ y n) ⁻¹' {true}
    have hUo : IsOpen U := s.finite_toSet.isOpen_biInter fun n _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
    obtain ⟨_, hyU, t, htF, rfl⟩ := mem_closure_iff.mp hx U hUo
      (by simp only [U, mem_iInter, mem_preimage, mem_singleton_iff]; exact fun n hn ↦ hs hn)
    exact hF (fun n hn ↦ by simpa using mem_iInter₂.mp hyU n hn) htF
  · obtain ⟨N, hN⟩ := exists_fin_bound_nhds_cantor (hUo.mem_nhds hxU)
    let s : Finset ℕ := (Finset.range N).filter fun n ↦ x n = true
    exact ⟨toCantor s, hN (toCantor s) (fun i hi ↦ by simp [s, hi]),
      mem_image_of_mem toCantor (h s fun n hn ↦ (Finset.mem_filter.mp hn).2)⟩
/-- A family `F : Set (Finset ℕ)` is compact hereditary iff it is hereditary and `toCantor '' F`
is closed in `ℕ → Bool`. -/
theorem isCompactHereditary_iff_isHereditary_and_isClosed_image {F : Set (Finset ℕ)} :
    IsCompactHereditary F ↔ IsHereditary F ∧ IsClosed (toCantor '' F) := by
  classical
  refine ⟨fun hF ↦ ⟨hF.1, closure_subset_iff_isClosed.mp fun x hx ↦ ?_⟩, fun ⟨hher, hcl⟩ ↦
    ⟨hher, fun A hA ↦ ?_⟩⟩
  · have hsub := (mem_closure_toCantor_image_iff hF.1).mp hx
    have hfin := hF.2 {n | x n = true} hsub
    exact ⟨hfin.toFinset, hsub hfin.toFinset (by simp), by ext n; simp⟩
  · let x : ℕ → Bool := fun n ↦ decide (n ∈ A)
    have hxcl : x ∈ closure (toCantor '' F) :=
      (mem_closure_toCantor_image_iff hher).mpr fun s hs ↦ hA s fun n hn ↦ by
        have hmem := hs hn; simp only [mem_ofPred_eq, decide_eq_true_eq, x] at hmem; exact hmem
    obtain ⟨s, -, hxs⟩ := hcl.closure_subset hxcl
    have hAs : A = (s : Set ℕ) := Set.ext fun n ↦ by
      have hn := congrFun hxs n
      simp only [toCantor_apply, decide_eq_decide, x] at hn; exact hn.symm
    exact hAs ▸ s.finite_toSet
lemma IsCompactHereditary.isClosed_image {F : Set (Finset ℕ)} (hF : IsCompactHereditary F) :
    IsClosed (toCantor '' F) := (isCompactHereditary_iff_isHereditary_and_isClosed_image.mp hF).2
/-- The `β`-th Cantor–Bendixson derivative `cbDeriv F β` of `F : Set (Finset ℕ)`. -/
def cbDeriv (F : Set (Finset ℕ)) (β : Ordinal.{0}) : Set (Finset ℕ) :=
  toCantor ⁻¹' (toCantor '' F)ᵈ[β]
lemma cbDeriv_def (F : Set (Finset ℕ)) (β : Ordinal.{0}) :
    cbDeriv F β = toCantor ⁻¹' (toCantor '' F)ᵈ[β] := rfl
@[simp, grind =] lemma cbDeriv_zero (F : Set (Finset ℕ)) : cbDeriv F 0 = F := by
  simp [cbDeriv, injective_toCantor.preimage_image]
lemma cbDeriv_antitone (F : Set (Finset ℕ)) : Antitone (cbDeriv F) :=
  fun _ _ h ↦ preimage_mono (iteratedDerivedSet_antitone _ h)
lemma cbDeriv_subset (F : Set (Finset ℕ)) (β : Ordinal.{0}) : cbDeriv F β ⊆ F := by
  simpa using cbDeriv_antitone F (zero_le : 0 ≤ β)
lemma image_cbDeriv_eq (F : Set (Finset ℕ)) (β : Ordinal.{0}) :
    toCantor '' cbDeriv F β = (toCantor '' F)ᵈ[β] := by
  rw [cbDeriv_def, image_preimage_eq_iff]
  refine (iteratedDerivedSet_antitone (toCantor '' F) (zero_le : 0 ≤ β)).trans ?_
  rw [iteratedDerivedSet_zero]; exact image_subset_range toCantor F
lemma IsCompactHereditary.isClosed_image_cbDeriv {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (β : Ordinal.{0}) : IsClosed (toCantor '' cbDeriv F β) :=
  image_cbDeriv_eq F β ▸ isClosed_iteratedDerivedSet hF.isClosed_image β
lemma IsCompactHereditary.cbDeriv_succ {F : Set (Finset ℕ)} (hF : IsCompactHereditary F)
    (β : Ordinal.{0}) : cbDeriv F (β + 1) = toCantor ⁻¹' derivedSet (toCantor '' cbDeriv F β) := by
  rw [cbDeriv_def, iteratedDerivedSet_succ, ← image_cbDeriv_eq F β,
    (hF.isClosed_image_cbDeriv β).relDerivedSet_eq]
lemma cbDeriv_limit {F : Set (Finset ℕ)} {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    cbDeriv F β = ⋂ γ : Set.Iio β, cbDeriv F γ := by
  simp [cbDeriv_def, iteratedDerivedSet_limit hβ, preimage_iInter]
/-- Combinatorial characterization of accumulation points in `toCantor '' G` for hereditary `G`. -/
theorem mem_derivedSet_toCantor_image_iff {G : Set (Finset ℕ)} (hG : IsHereditary G)
    {s : Finset ℕ} :
    toCantor s ∈ derivedSet (toCantor '' G) ↔ ∀ N : ℕ, ∃ m ≥ N, m ∉ s ∧ insert m s ∈ G := by
  refine ⟨fun hs N ↦ ?_, fun h ↦ ?_⟩
  · let M : ℕ := max N (s.sup id + 1)
    let U : Set (ℕ → Bool) := ⋂ i ∈ Finset.range M, (fun y : ℕ → Bool ↦ y i) ⁻¹' {toCantor s i}
    have hUo : IsOpen U := (Finset.range M).finite_toSet.isOpen_biInter fun i _ ↦
      (isOpen_discrete ({toCantor s i} : Set Bool)).preimage (continuous_apply i)
    obtain ⟨_, ⟨hyU, t, htG, rfl⟩, hy_ne⟩ := accPt_iff_nhds.mp hs U (hUo.mem_nhds (by simp [U]))
    have hagree : ∀ i < M, i ∈ t ↔ i ∈ s := fun i hi ↦ by
      simpa using mem_iInter₂.mp hyU i (Finset.mem_range.mpr hi)
    have hst : s ⊆ t := fun i his ↦
      (hagree i (lt_of_le_of_lt (Finset.le_sup (f := id) his) (by omega))).mpr his
    obtain ⟨m, hmt, hms⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hst, fun h ↦ hy_ne (congrArg toCantor h.symm)⟩)
    have hm_ge : M ≤ m := by by_contra hlt; exact hms ((hagree m (Nat.lt_of_not_ge hlt)).mp hmt)
    exact ⟨m, le_trans (le_max_left _ _) hm_ge, hms,
      hG (Finset.insert_subset_iff.mpr ⟨hmt, hst⟩) htG⟩
  · rw [mem_derivedSet, accPt_iff_nhds]; intro U hU
    obtain ⟨N, hN⟩ := exists_fin_bound_nhds_cantor hU
    obtain ⟨m, _, hms, hmG⟩ := h (max N (s.sup id + 1))
    exact ⟨toCantor (insert m s), ⟨hN _ (fun i hi ↦ by simp [show i ≠ m by omega]),
      mem_image_of_mem toCantor hmG⟩, fun heq ↦
        hms (by simpa using congrArg (fun f : ℕ → Bool ↦ f m) heq)⟩
/-- Every Cantor–Bendixson derivative `cbDeriv F β` of a compact hereditary family is hereditary. -/
theorem IsCompactHereditary.isHereditary_cbDeriv {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (β : Ordinal.{0}) : IsHereditary (cbDeriv F β) := by
  induction β using Ordinal.limitRecOn with
  | zero => simpa using hF.1
  | add_one β ih =>
    intro s t hst ht
    rw [hF.cbDeriv_succ β, mem_preimage, mem_derivedSet_toCantor_image_iff ih] at ht ⊢
    intro N; obtain ⟨m, hmN, hmt, hm_mem⟩ := ht (max N (t.sup id + 1))
    exact ⟨m, le_trans (le_max_left _ _) hmN, fun h ↦ hmt (hst h),
      ih (Finset.insert_subset_insert m hst) hm_mem⟩
  | limit β hβ ih =>
    intro s t hst ht; rw [cbDeriv_limit hβ, mem_iInter] at ht ⊢; exact fun γ ↦ ih γ γ.property hst
        (ht γ)
/-- Combinatorial characterization of `cbDeriv F (β + 1)` for compact hereditary `F`. -/
theorem IsCompactHereditary.mem_cbDeriv_succ_iff {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (β : Ordinal.{0}) {s : Finset ℕ} :
    s ∈ cbDeriv F (β + 1) ↔ ∀ N : ℕ, ∃ m ≥ N, m ∉ s ∧ insert m s ∈ cbDeriv F β := by
  rw [hF.cbDeriv_succ β, mem_preimage,
    mem_derivedSet_toCantor_image_iff (hF.isHereditary_cbDeriv β)]
private lemma exists_isolated_of_isCompact_countable_cantor {K : Set (ℕ → Bool)}
    (hK : IsCompact K) (hne : K.Nonempty) (hcnt : K.Countable) : ∃ x ∈ K, x ∉ derivedSet K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  have : Countable K := hcnt.to_subtype
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  by_contra hno; push Not at hno
  have hdense : ∀ x : K, Dense ({x}ᶜ : Set K) := fun ⟨x, hx⟩ ↦ by
    rw [dense_iff_closure_eq, eq_univ_iff_forall]; rintro ⟨y, hy⟩
    rcases eq_or_ne y x with rfl | hne_xy
    · rw [mem_closure_iff]; intro U hUo hyU; obtain ⟨V, hVo, hUV⟩ := isOpen_induced_iff.mp hUo
      have hyV : y ∈ V := by
        have : (⟨y, hy⟩ : K) ∈ ((↑) : K → ℕ → Bool) ⁻¹' V := hUV.symm ▸ hyU; exact this
      obtain ⟨z, ⟨hzV, hzK⟩, hzy⟩ := accPt_iff_nhds.mp (hno y hy) V (hVo.mem_nhds hyV)
      exact ⟨⟨z, hzK⟩, hUV ▸ (show (⟨z, hzK⟩ : K) ∈ ((↑) : K → ℕ → Bool) ⁻¹' V from hzV),
        fun heq ↦ hzy (congrArg Subtype.val heq)⟩
    · exact subset_closure fun heq ↦ hne_xy (congrArg Subtype.val (mem_singleton_iff.mp heq))
  have hinter := dense_iInter_of_isOpen (fun x ↦ isClosed_singleton.isOpen_compl) hdense
  rw [show (⋂ x : K, ({x}ᶜ : Set K)) = ∅ by ext x; simp,
    dense_iff_closure_eq, closure_empty] at hinter
  obtain ⟨x⟩ := (inferInstance : Nonempty K); have hx := mem_univ x; rw [← hinter] at hx; exact hx
/-- Every nonempty compact hereditary family `F : Set (Finset ℕ)` has a unique last nonempty
Cantor–Bendixson derivative `α : Ordinal.{0}`. -/
theorem IsCompactHereditary.existsUnique_lastNonemptyDeriv {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) :
    ∃! α : Ordinal.{0}, (cbDeriv F α).Nonempty ∧ cbDeriv F (α + 1) = ∅ := by
  let S_empty : Set Ordinal.{0} := {β | cbDeriv F β = ∅}
  have hS_ne : S_empty.Nonempty := by
    obtain ⟨γ, hγ⟩ := iteratedDerivedSet_mem_fixedPoints (toCantor '' F)
    refine ⟨γ, ?_⟩; by_contra hne_γ
    have hK_ne : ((toCantor '' F)ᵈ[γ]).Nonempty :=
      image_cbDeriv_eq F γ ▸ (ne_empty_iff_nonempty.mp hne_γ).image toCantor
    obtain ⟨x, hxK, hx_nacc⟩ := exists_isolated_of_isCompact_countable_cantor
      (image_cbDeriv_eq F γ ▸ (hF.isClosed_image_cbDeriv γ).isCompact) hK_ne
      (image_cbDeriv_eq F γ ▸ (Set.to_countable _).image toCantor)
    have hfix : relDerivedSet ((toCantor '' F)ᵈ[γ]) = (toCantor '' F)ᵈ[γ] :=
      Function.mem_fixedPoints_iff.mp hγ
    rw [(isClosed_iteratedDerivedSet hF.isClosed_image γ).relDerivedSet_eq] at hfix
    exact hx_nacc (hfix.symm ▸ hxK)
  let β₀ : Ordinal.{0} := sInf S_empty
  have hβ₀_mem : β₀ ∈ S_empty := csInf_mem hS_ne
  have hβ₀_pos : 0 < β₀ := pos_iff_ne_zero.mpr fun h0 ↦
    hne.ne_empty (by simpa [S_empty, cbDeriv_zero] using (h0 ▸ hβ₀_mem : 0 ∈ S_empty))
  have hnot_lim : ¬ Order.IsSuccLimit β₀ := fun hlim ↦ by
    have hnonempty : Nonempty (Set.Iio β₀) := ⟨⟨0, Set.mem_Iio.mpr hβ₀_pos⟩⟩
    have h_ne_lt : ∀ δ : Set.Iio β₀, ((toCantor '' F)ᵈ[δ.val]).Nonempty := fun δ ↦
      image_cbDeriv_eq F δ.val ▸ (ne_empty_iff_nonempty.mp fun h ↦
        (Set.mem_Iio.mp δ.property).not_ge (csInf_le (OrderBot.bddBelow S_empty) h)).image toCantor
    have hdir : Directed (· ⊇ ·) (fun δ : Set.Iio β₀ ↦ (toCantor '' F)ᵈ[δ.val]) := fun δ₁ δ₂ ↦
      ⟨⟨max δ₁.val δ₂.val, Set.mem_Iio.mpr (max_lt (Set.mem_Iio.mp δ₁.property)
          (Set.mem_Iio.mp δ₂.property))⟩,
        iteratedDerivedSet_antitone _ le_sup_left,
        iteratedDerivedSet_antitone _ le_sup_right⟩
    have hne_iInter := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun δ : Set.Iio β₀ ↦ (toCantor '' F)ᵈ[δ.val]) hdir h_ne_lt
      (fun δ ↦ (isClosed_iteratedDerivedSet hF.isClosed_image δ.val).isCompact)
      (fun δ ↦ isClosed_iteratedDerivedSet hF.isClosed_image δ.val)
    have h_eq : (⋂ δ : Set.Iio β₀, (toCantor '' F)ᵈ[δ.val]) = (toCantor '' F)ᵈ[β₀] := by
      simp [iteratedDerivedSet_limit hlim]
    rw [h_eq, ← image_cbDeriv_eq, hβ₀_mem, image_empty] at hne_iInter
    exact not_nonempty_empty hne_iInter
  obtain ⟨α, hα⟩ := (Ordinal.zero_or_succ_or_isSuccLimit β₀).resolve_left hβ₀_pos.ne'
    |>.resolve_right hnot_lim
  have hα_succ : β₀ = α + 1 := by simpa [Order.succ_eq_add_one] using hα.symm
  have hα_ne : (cbDeriv F α).Nonempty := ne_empty_iff_nonempty.mp fun h ↦
    (lt_of_lt_of_eq (Order.lt_succ α) hα_succ.symm).not_ge (csInf_le (OrderBot.bddBelow S_empty) h)
  refine ⟨α, ⟨hα_ne, hα_succ ▸ hβ₀_mem⟩, fun γ ⟨hγ_ne, hγ_empty⟩ ↦ ?_⟩
  rcases lt_trichotomy γ α with hlt | rfl | hgt
  · exact absurd (subset_empty_iff.mp ((cbDeriv_antitone F (Order.succ_le_iff.mpr hlt)).trans
      (hγ_empty ▸ Subset.rfl))) hα_ne.ne_empty
  · rfl
  · exact absurd (subset_empty_iff.mp ((cbDeriv_antitone F (Order.succ_le_iff.mpr hgt)).trans
      ((hα_succ ▸ hβ₀_mem) ▸ Subset.rfl))) hγ_ne.ne_empty
/-- The Cantor–Bendixson ordinal rank `cbRank F` of `F : Set (Finset ℕ)`. -/
noncomputable def cbRank (F : Set (Finset ℕ)) : Ordinal.{0} := by
  classical
  exact if h : ∃ α : Ordinal.{0}, (cbDeriv F α).Nonempty ∧ cbDeriv F (α + 1) = ∅
    then h.choose else 0
lemma cbRank_def (F : Set (Finset ℕ)) :
    cbRank F = (let _ := Classical.propDecidable;
      if h : ∃ α : Ordinal.{0}, (cbDeriv F α).Nonempty ∧ cbDeriv F (α + 1) = ∅
      then h.choose else 0) := rfl
private lemma cbRank_spec {F : Set (Finset ℕ)} (hF : IsCompactHereditary F) (hne : F.Nonempty) :
    (cbDeriv F (cbRank F)).Nonempty ∧ cbDeriv F (cbRank F + 1) = ∅ := by
  classical
  have hex : ∃ α : Ordinal.{0}, (cbDeriv F α).Nonempty ∧ cbDeriv F (α + 1) = ∅ :=
    let ⟨α, hα, _⟩ := hF.existsUnique_lastNonemptyDeriv hne; ⟨α, hα⟩
  simpa [cbRank, hex] using hex.choose_spec
lemma IsCompactHereditary.nonempty_cbDeriv_cbRank {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) : (cbDeriv F (cbRank F)).Nonempty :=
  (cbRank_spec hF hne).1
lemma IsCompactHereditary.cbDeriv_cbRank_add_one {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) : cbDeriv F (cbRank F + 1) = ∅ :=
  (cbRank_spec hF hne).2
theorem IsCompactHereditary.cbRank_eq_of_lastNonempty {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) {α : Ordinal.{0}}
    (hα_ne : (cbDeriv F α).Nonempty) (hα_empty : cbDeriv F (α + 1) = ∅) : cbRank F = α := by
  obtain ⟨_, -, huniq⟩ := hF.existsUnique_lastNonemptyDeriv hne
  exact (huniq _ (cbRank_spec hF hne)).trans (huniq α ⟨hα_ne, hα_empty⟩).symm
/-- At the last nonempty derivative `cbRank F`, `∅ ∈ cbDeriv F (cbRank F)`. -/
theorem IsCompactHereditary.empty_mem_cbDeriv_cbRank {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) : ∅ ∈ cbDeriv F (cbRank F) :=
  let ⟨s, hs⟩ := hF.nonempty_cbDeriv_cbRank hne
  hF.isHereditary_cbDeriv (cbRank F) (Finset.empty_subset s) hs
/-- The last nonempty derivative `cbDeriv F (cbRank F)` is finite. -/
theorem IsCompactHereditary.finite_cbDeriv_cbRank {F : Set (Finset ℕ)}
    (hF : IsCompactHereditary F) (hne : F.Nonempty) : (cbDeriv F (cbRank F)).Finite := by
  classical
  let L : Set (ℕ → Bool) := toCantor '' cbDeriv F (cbRank F)
  have hL_der : derivedSet L = ∅ := by
    have hsub := hF.cbDeriv_succ (cbRank F); rw [hF.cbDeriv_cbRank_add_one hne] at hsub
    have hdisj : Disjoint (derivedSet L) (range toCantor) := disjoint_left.mpr fun _ hx ⟨s, hs⟩ ↦ by
      have hmem : s ∈ toCantor ⁻¹' derivedSet L := by simpa [hs] using hx
      rw [← hsub] at hmem; exact hmem
    exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ Set.disjoint_left.mp hdisj hx
      (image_subset_range _ _ ((isClosed_iff_derivedSet_subset L).mp
        (hF.isClosed_image_cbDeriv (cbRank F)) hx))
  have hiso : ∀ x : L, ∃ U : Set (ℕ → Bool), IsOpen U ∧ x.val ∈ U ∧ U ∩ L ⊆ {x.val} :=
      fun ⟨x, _⟩ ↦ by
    have hnacc : ¬ AccPt x (𝓟 L) := by change x ∉ derivedSet L; rw [hL_der]; exact notMem_empty x
    rw [accPt_iff_nhds] at hnacc; push Not at hnacc
    obtain ⟨V, hV, hV_sub⟩ := hnacc; obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hV
    exact ⟨U, hUo, hxU, fun y ⟨hyU, hyL⟩ ↦ by by_contra hyx; exact hyx (hV_sub y ⟨hUV hyU, hyL⟩)⟩
  choose U hUo hxU hU_sub using hiso
  obtain ⟨t, ht⟩ := (hF.isClosed_image_cbDeriv (cbRank F)).isCompact.elim_finite_subcover
    (fun x : L ↦ U x) (fun x ↦ hUo x) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hL_sub : L ⊆ (t.image Subtype.val : Set (ℕ → Bool)) := fun y hyL ↦ by
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht hyL)
    rw [mem_singleton_iff.mp (hU_sub x ⟨hyU, hyL⟩)]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxt)
  exact ((Finset.finite_toSet _).subset hL_sub).of_finite_image injective_toCantor.injOn
/-- The lexicographic Cantor–Bendixson rank `(cbRank F, |cbDeriv F (cbRank F)|)`. -/
noncomputable def lexRank (F : Set (Finset ℕ)) : Ordinal.{0} ×ₗ ℕ :=
  toLex (cbRank F, (cbDeriv F (cbRank F)).ncard)
lemma lexRank_def (F : Set (Finset ℕ)) :
    lexRank F = toLex (cbRank F, (cbDeriv F (cbRank F)).ncard) := rfl
lemma lexRank_lt_iff {F G : Set (Finset ℕ)} : lexRank G < lexRank F ↔ cbRank G < cbRank F ∨
    (cbRank G = cbRank F ∧ (cbDeriv G (cbRank G)).ncard < (cbDeriv F (cbRank F)).ncard) :=
  Prod.Lex.toLex_lt_toLex
private lemma iteratedDerivedSet_union_of_isClosed {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (β : Ordinal.{u}) :
    (A ∪ B)ᵈ[β] = Aᵈ[β] ∪ Bᵈ[β] := by
  induction β using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ,
      iteratedDerivedSet_succ,
      (isClosed_iteratedDerivedSet (hA.union hB) β).relDerivedSet_eq,
      (isClosed_iteratedDerivedSet hA β).relDerivedSet_eq,
      (isClosed_iteratedDerivedSet hB β).relDerivedSet_eq, ih, derivedSet_union]
  | limit β hβ ih =>
    rw [iteratedDerivedSet_limit hβ, iteratedDerivedSet_limit hβ,
      iteratedDerivedSet_limit hβ]
    ext x; simp only [mem_iInter, mem_union]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hnot; push Not at hnot; obtain ⟨⟨γ₁, hγ₁, hx₁⟩, ⟨γ₂, hγ₂, hx₂⟩⟩ := hnot
      rcases (ih (max γ₁ γ₂) (max_lt hγ₁ hγ₂)).subset
          (hx _ (Set.mem_Iio.mpr (max_lt hγ₁ hγ₂))) with hxA | hxB
      · exact hx₁ (iteratedDerivedSet_antitone A le_sup_left hxA)
      · exact hx₂ (iteratedDerivedSet_antitone B le_sup_right hxB)
    · rintro (hA_x | hB_x) γ hγ
      · exact (ih γ hγ).superset (Or.inl (hA_x γ hγ))
      · exact (ih γ hγ).superset (Or.inr (hB_x γ hγ))
private lemma iteratedDerivedSet_biUnion_finset_of_isClosed {X : Type u} {ι : Type*}
    [TopologicalSpace X] (s : Finset ι) {K : ι → Set X} (hK : ∀ i ∈ s, IsClosed (K i))
    (β : Ordinal.{u}) : (⋃ i ∈ s, K i)ᵈ[β] = ⋃ i ∈ s, (K i)ᵈ[β] := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 := iteratedDerivedSet_antitone (∅ : Set X) (zero_le : 0 ≤ β)
    rw [iteratedDerivedSet_zero] at h0; simpa using subset_empty_iff.mp h0
  | insert a s ha ih =>
    have hKa := hK a (Finset.mem_insert_self a s)
    have hKs : IsClosed (⋃ x ∈ s, K x) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert,
      iteratedDerivedSet_union_of_isClosed hKa hKs β,
      ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi)]
private lemma iteratedDerivedSet_image_subset_of_injOn {X : Type u} [TopologicalSpace X]
    {Z A B : Set X} (hAZ : A ⊆ Z) (hA : IsClosed A) (hB : IsClosed B)
    {f : X → X} (hf_cont : Continuous f) (hf_inj : InjOn f Z) (hAB : f '' A ⊆ B)
    (β : Ordinal.{u}) : f '' Aᵈ[β] ⊆ Bᵈ[β] := by
  induction β using Ordinal.limitRecOn with
  | zero => simpa using hAB
  | add_one β ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_succ,
      (isClosed_iteratedDerivedSet hB β).relDerivedSet_eq]
    rw [iteratedDerivedSet_succ,
      (isClosed_iteratedDerivedSet hA β).relDerivedSet_eq] at hx
    have hxA : x ∈ Aᵈ[β] :=
      (isClosed_iff_derivedSet_subset _).mp (isClosed_iteratedDerivedSet hA β) hx
    have hxA0 : x ∈ A := by
      simpa using iteratedDerivedSet_antitone A (zero_le : 0 ≤ β) hxA
    rw [mem_derivedSet, accPt_iff_nhds]; intro U hU
    obtain ⟨y, ⟨hyU, hyA⟩, hy_ne⟩ :=
      (accPt_iff_nhds.mp hx) (f ⁻¹' U) (hf_cont.continuousAt.preimage_mem_nhds hU)
    have hyA0 : y ∈ A := by
      simpa using iteratedDerivedSet_antitone A (zero_le : 0 ≤ β) hyA
    exact ⟨f y, ⟨hyU, ih (mem_image_of_mem f hyA)⟩,
      fun heq ↦ hy_ne (hf_inj (hAZ hyA0) (hAZ hxA0) heq)⟩
  | limit β hβ ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_limit hβ] at hx ⊢; simp only [mem_iInter] at hx ⊢
    exact fun γ hγ ↦ ih γ hγ (mem_image_of_mem f (hx γ hγ))
/-- **Cantor–Bendixson Lexicographic Rank Drop**: for any compact hereditary family
`F : Set (Finset ℕ)`, `M : ℕ`, and nonempty `S0 := {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M}`,
the residual family `⋃ S ∈ S0, {T ∈ F | (∀ k ∈ T, M ≤ k) ∧ S ∪ T ∈ F}` is compact hereditary,
nonempty, and has strictly smaller `lexRank` than `F`. -/
theorem lexRank_residual_lt {F : Set (Finset ℕ)} (hF : IsCompactHereditary F)
    {M : ℕ} (hS0 : {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M}.Nonempty) :
    let S0 : Set (Finset ℕ) := {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M}
    let G : Set (Finset ℕ) := ⋃ S ∈ S0, {T ∈ F | (∀ k ∈ T, M ≤ k) ∧ S ∪ T ∈ F}
    IsCompactHereditary G ∧ G.Nonempty ∧ lexRank G < lexRank F := by
  classical
  let S0 : Set (Finset ℕ) := {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < M}
  let Gs : Finset ℕ → Set (Finset ℕ) := fun S ↦ {T ∈ F | (∀ k ∈ T, M ≤ k) ∧ S ∪ T ∈ F}
  let G : Set (Finset ℕ) := ⋃ S ∈ S0, Gs S
  have hS0_fin : S0.Finite := ((Finset.range M).powerset.finite_toSet).subset fun S hS ↦ by
    simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, Finset.mem_range]
    exact hS.2.2
  have hGs_her (S : Finset ℕ) : IsHereditary (Gs S) := fun T₁ T₂ hT ⟨hT₂F, hT₂M, hST₂⟩ ↦
    ⟨hF.1 hT hT₂F, fun k hk ↦ hT₂M k (hT hk), hF.1 (Finset.union_subset_union_right hT) hST₂⟩
  have hG_ch : IsCompactHereditary G := hF.mono (iUnion₂_subset fun _ _ _ hT ↦ hT.1)
    fun T₁ T₂ hT hT₂ ↦ let ⟨S, hS, hT₂S⟩ := mem_iUnion₂.mp hT₂
      mem_iUnion₂.mpr ⟨S, hS, hGs_her S hT hT₂S⟩
  have hF_ne : F.Nonempty := let ⟨S, hS⟩ := hS0; ⟨S, hS.1⟩
  have hG_ne : G.Nonempty := let ⟨S, hS⟩ := hS0
    ⟨∅, mem_iUnion₂.mpr ⟨S, hS, hF.1 (Finset.empty_subset S) hS.1,
      fun _ hk ↦ by simp at hk, by simp [hS.1]⟩⟩
  have hGs_ch (S : Finset ℕ) : IsCompactHereditary (Gs S) := hF.mono (fun _ hT ↦ hT.1) (hGs_her S)
  have hcb_union (β : Ordinal.{0}) : cbDeriv G β = ⋃ S ∈ S0, cbDeriv (Gs S) β := by
    have himg : toCantor '' G = ⋃ S ∈ hS0_fin.toFinset, toCantor '' Gs S := by
      ext x; simp only [G, Gs, mem_image, mem_iUnion, exists_prop, hS0_fin.mem_toFinset]; grind
    rw [cbDeriv_def, himg, iteratedDerivedSet_biUnion_finset_of_isClosed hS0_fin.toFinset
      (fun S _ ↦ (hGs_ch S).isClosed_image) β]
    ext T; simp [cbDeriv_def, hS0_fin.mem_toFinset]
  have hcb_shift (S : Finset ℕ) (hS : S ∈ S0) (β : Ordinal.{0}) :
      ∀ T ∈ cbDeriv (Gs S) β, S ∪ T ∈ cbDeriv F β := by
    let Z : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ k < M, x k = false}
    let emb : (ℕ → Bool) → (ℕ → Bool) := fun x k ↦ if k < M then decide (k ∈ S) else x k
    have hemb_cont : Continuous emb := continuous_pi fun k ↦ by
      by_cases hk : k < M
      · simp only [emb, hk, ↓reduceIte]; exact continuous_const
      · simp only [emb, hk, ↓reduceIte]; exact continuous_apply k
    have hemb_inj : InjOn emb Z := fun x₁ hx₁ x₂ hx₂ h ↦ funext fun k ↦ by
      by_cases hk : k < M
      · exact (hx₁ k hk).trans (hx₂ k hk).symm
      · simpa [emb, hk] using congrFun h k
    have hGsZ : toCantor '' Gs S ⊆ Z := by
      rintro _ ⟨T, hT, rfl⟩ k hk
      have hkT : k ∉ T := fun hkT ↦ (not_le_of_gt hk) (hT.2.1 k hkT); simp [hkT]
    have hemb_tc (T : Finset ℕ) (hTM : ∀ k ∈ T, M ≤ k) :
        emb (toCantor T) = toCantor (S ∪ T) := funext fun k ↦ by
      by_cases hk : k < M
      · have hkT : k ∉ T := fun hkT ↦ (not_le_of_gt hk) (hTM k hkT); simp [emb, hk, hkT]
      · have hkS : k ∉ S := fun hkS ↦ hk (hS.2.2 k hkS); simp [emb, hk, hkS]
    have hGs_sub : emb '' (toCantor '' Gs S) ⊆ toCantor '' F := by
      rintro _ ⟨_, ⟨T, hT, rfl⟩, rfl⟩; exact ⟨S ∪ T, hT.2.2, (hemb_tc T hT.2.1).symm⟩
    have himg_sub := iteratedDerivedSet_image_subset_of_injOn hGsZ (hGs_ch S).isClosed_image
      hF.isClosed_image hemb_cont hemb_inj hGs_sub β
    intro T hT
    simpa [cbDeriv_def, hemb_tc T (cbDeriv_subset (Gs S) β hT).2.1] using
      himg_sub ⟨toCantor T, hT, rfl⟩
  have hG_empty_succ : cbDeriv G (cbRank F + 1) = ∅ := by
    rw [hcb_union (cbRank F + 1), eq_empty_iff_forall_notMem]
    intro T hT; rcases mem_iUnion₂.mp hT with ⟨S, hS, hTS⟩
    have := hcb_shift S hS (cbRank F + 1) T hTS; rwa [hF.cbDeriv_cbRank_add_one hF_ne] at this
  have hrank_le : cbRank G ≤ cbRank F := by
    by_contra hlt; rw [not_le] at hlt
    exact (hG_ch.nonempty_cbDeriv_cbRank hG_ne).ne_empty (subset_empty_iff.mp
      ((cbDeriv_antitone G (Order.succ_le_iff.mpr hlt)).trans (hG_empty_succ ▸ Subset.rfl)))
  have hchoose (T : Finset ℕ) (hT : T ∈ cbDeriv G (cbRank F)) :
      ∃ S ∈ S0, T ∈ cbDeriv (Gs S) (cbRank F) := by simpa [hcb_union] using hT
  let pickS : Finset ℕ → Finset ℕ := fun T ↦
    if h : T ∈ cbDeriv G (cbRank F) then (hchoose T h).choose else ∅
  let ψ : Finset ℕ → Finset ℕ := fun T ↦ pickS T ∪ T
  have hmaps : ∀ T ∈ cbDeriv G (cbRank F), ψ T ∈ cbDeriv F (cbRank F) \ {∅} := fun T hT ↦ by
    have hS : pickS T ∈ S0 := by simpa [pickS, hT] using (hchoose T hT).choose_spec.1
    have hTS : T ∈ cbDeriv (Gs (pickS T)) (cbRank F) := by
      simpa [pickS, hT] using (hchoose T hT).choose_spec.2
    exact ⟨hcb_shift (pickS T) hS (cbRank F) T hTS, fun h0 ↦
      let ⟨k, hk⟩ := hS.2.1; Finset.notMem_empty k (h0 ▸ Finset.mem_union_left T hk)⟩
  have hfilt {T : Finset ℕ} (hT : T ∈ cbDeriv G (cbRank F)) : (ψ T).filter (M ≤ ·) = T := by
    have hS : pickS T ∈ S0 := by simpa [pickS, hT] using (hchoose T hT).choose_spec.1
    have hTM := (cbDeriv_subset (Gs (pickS T)) (cbRank F)
      (by simpa [pickS, hT] using (hchoose T hT).choose_spec.2)).2.1
    exact Finset.ext fun k ↦ by
      simp only [ψ, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hk, hkM⟩ ↦ hk.elim (fun h1 ↦ absurd (hS.2.2 k h1) (not_lt.mpr hkM)) id,
        fun hk ↦ ⟨Or.inr hk, hTM k hk⟩⟩
  have hinj : InjOn ψ (cbDeriv G (cbRank F)) := fun T₁ hT₁ T₂ hT₂ hψ ↦ by
    rw [← hfilt hT₁, ← hfilt hT₂, hψ]
  exact ⟨hG_ch, hG_ne, lexRank_lt_iff.mpr <| hrank_le.lt_or_eq.imp id fun heq ↦ ⟨heq, by
    rw [heq]
    exact (Set.ncard_le_ncard_of_injOn ψ hmaps hinj (hF.finite_cbDeriv_cbRank hF_ne).sdiff).trans_lt
      (Set.ncard_sdiff_singleton_lt_of_mem (hF.empty_mem_cbDeriv_cbRank hF_ne)
        (hF.finite_cbDeriv_cbRank hF_ne))⟩⟩
end FinsetFamily
/-! ### 4. Concrete Witnesses -/
section Witnesses
open MeasureTheory Set
/-- The tail ideal of finitely supported sequences `{x : ℕ → Bool | {i | x i = true}.Finite}`. -/
def finiteSupportSet : Set (ℕ → Bool) := {x : ℕ → Bool | {i : ℕ | x i = true}.Finite}
lemma finiteSupportSet_def :
    finiteSupportSet = {x : ℕ → Bool | {i : ℕ | x i = true}.Finite} := rfl
@[simp, grind =] lemma mem_finiteSupportSet_iff {x : ℕ → Bool} :
    x ∈ finiteSupportSet ↔ {i : ℕ | x i = true}.Finite := Iff.rfl
/-- `finiteSupportSet` is a proper Borel ideal tail set with `fairCoinMeasure = 0` and meagre. -/
theorem witness_finiteSupportSet :
    IsTailSet finiteSupportSet ∧ finiteSupportSet ≠ univ ∧
      fairCoinMeasure finiteSupportSet = 0 ∧ IsMeagre finiteSupportSet := by
  have hher : ∀ x y : ℕ → Bool, (∀ i, x i = true → y i = true) →
      y ∈ finiteSupportSet → x ∈ finiteSupportSet := fun _ _ hxy hy ↦ hy.subset fun i hi ↦ hxy i hi
  have hunion : ∀ x y : ℕ → Bool, x ∈ finiteSupportSet → y ∈ finiteSupportSet →
      (fun i ↦ x i || y i) ∈ finiteSupportSet := fun x y hx hy ↦ (hx.union hy).subset fun i hi ↦ by
    cases hxi : x i <;> cases hyi : y i <;> simp_all
  have htail := isTailSet_of_ideal hher hunion fun _ hfin ↦ hfin
  have hproper : finiteSupportSet ≠ univ := fun h ↦ by
    have : (fun _ : ℕ ↦ true) ∈ finiteSupportSet := h ▸ mem_univ _
    simp [finiteSupportSet, Set.infinite_univ] at this
  have hcnt : finiteSupportSet.Countable := by
    refine (Set.countable_range fun s : Finset ℕ ↦ fun n ↦ decide (n ∈ s)).mono ?_
    intro x hx; refine ⟨hx.toFinset, funext fun n ↦ ?_⟩
    cases hxn : x n <;> simp [hx.mem_toFinset, hxn]
  exact ⟨htail, hproper, measure_eq_zero_of_isIdeal_of_isTailSet hproper hher hunion htail
    hcnt.measurableSet.nullMeasurableSet, isMeagre_of_isIdeal_of_isTailSet hproper hher hunion htail
    hcnt.measurableSet.baireMeasurableSet⟩
/-- Sharpness witness: `{x : ℕ → Bool | x 0 = false}` is not a tail set, has measure `1 / 2`,
and is neither meagre nor comeagre. -/
theorem witness_not_isTailSet_cylinder :
    let C : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = false}
    ¬ IsTailSet C ∧ fairCoinMeasure C = (1 / 2 : ENNReal) ∧
      ¬ IsMeagre C ∧ C ∉ residual (ℕ → Bool) := by
  let C : Set (ℕ → Bool) := {x : ℕ → Bool | x 0 = false}
  have hnt : ¬ IsTailSet C := fun h ↦ by
    have hfin : {i : ℕ | (fun _ : ℕ ↦ false) i ≠ decide (i = 0)}.Finite :=
      (Set.finite_singleton 0).subset fun i hi ↦ by simpa using hi
    simpa [C] using (h (fun _ ↦ false) (fun i ↦ decide (i = 0)) hfin).mp rfl
  have hmeas : fairCoinMeasure C = (1 / 2 : ENNReal) := by
    rw [show C = PiNat.wordCylinder [false] by ext x; simp [C, PiNat.mem_wordCylinder_iff],
      fairCoinMeasure_wordCylinder]; simp
  have hc_open : IsOpen Cᶜ := by
    rw [show Cᶜ = {x : ℕ → Bool | x 0 = true} by ext x; simp [C]]; exact isOpen_pi_apply_eq 0 true
  exact ⟨hnt, hmeas, not_isMeagre_of_isOpen (isOpen_pi_apply_eq 0 false) ⟨fun _ ↦ false, rfl⟩,
    fun hr ↦ not_isMeagre_of_isOpen hc_open ⟨fun _ ↦ true, by simp [C]⟩
      (by simpa [IsMeagre] using hr)⟩
/-- `wellFoundedTreeSet` is nonempty and is neither $\boldsymbol{\Sigma}^1_1$ nor
$\boldsymbol{\Delta}^1_1$. -/
theorem witness_wellFoundedTreeSet :
    wellFoundedTreeSet.Nonempty ∧
      (fun u : List ℕ ↦ decide (u = [] ∨ u = [0])) ∈ wellFoundedTreeSet ∧
      (fun _ : List ℕ ↦ true) ∉ wellFoundedTreeSet ∧
      ¬ IsProjectiveSigma 1 wellFoundedTreeSet ∧ ¬ IsProjectiveDelta 1 wellFoundedTreeSet := by
  let t₀ : List ℕ → Bool := fun u ↦ decide (u = [] ∨ u = [0])
  have ht₀ : t₀ ∈ wellFoundedTreeSet := ⟨fun u a hua ↦ by
    simp only [t₀, decide_eq_true_eq] at hua ⊢
    rcases hua with hnil | hsing; · exfalso; simp at hnil
    · cases u with | nil => exact Or.inl rfl | cons b bs => cases bs <;> simp at hsing,
    fun ⟨α, hα⟩ ↦ by
      rcases (by simpa [t₀] using hα 2 : List.ofFn (fun i : Fin 2 ↦ α i) = [] ∨
          List.ofFn (fun i : Fin 2 ↦ α i) = [0]) with h0 | h1 <;>
        (have := congrArg List.length ‹_›; simp at this)⟩
  exact ⟨⟨t₀, ht₀⟩, ht₀, fun h ↦ h.2 ⟨fun _ ↦ 0, fun _ ↦ rfl⟩,
    isProjectivePiComplete_wellFoundedTreeSet.not_isProjectiveSigma,
    isProjectivePiComplete_wellFoundedTreeSet.not_isProjectiveDelta⟩
/-- `noInfiniteChainBool` is nonempty and is not $\boldsymbol{\Sigma}^1_1$. -/
theorem witness_noInfiniteChainBool :
    noInfiniteChainBool.Nonempty ∧ (fun _ : List Bool ↦ false) ∈ noInfiniteChainBool ∧
      (fun _ : List Bool ↦ true) ∉ noInfiniteChainBool ∧
      ¬ IsProjectiveSigma 1 noInfiniteChainBool := by
  have hmem : (fun _ : List Bool ↦ false) ∈ noInfiniteChainBool := by
    rintro ⟨c, -, -, hc⟩; simpa using hc 0
  have hnot : (fun _ : List Bool ↦ true) ∉ noInfiniteChainBool := fun h ↦ h
    ⟨fun n ↦ List.replicate n false, fun m n hmn ↦ by simpa using hmn,
      fun n ↦ ⟨[false], by dsimp only; rw [List.replicate_succ']⟩, fun _ ↦ rfl⟩
  exact ⟨⟨_, hmem⟩, hmem, hnot, isProjectivePiComplete_noInfiniteChainBool.not_isProjectiveSigma⟩
/-- Concrete Cantor–Bendixson lexicographic rank drop witness on `{s : Finset ℕ | s.card ≤ 1}`. -/
theorem witness_finsetFamily_lexRank_drop :
    let F : Set (Finset ℕ) := {s : Finset ℕ | s.card ≤ 1}
    FinsetFamily.IsCompactHereditary F ∧ FinsetFamily.lexRank F = toLex (1, 1) ∧
      ∃ (S0 : Set (Finset ℕ)), S0 = {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < 1} ∧ S0.Nonempty ∧
        FinsetFamily.lexRank (⋃ S ∈ S0, {T ∈ F | (∀ k ∈ T, 1 ≤ k) ∧ S ∪ T ∈ F}) <
          FinsetFamily.lexRank F := by
  let F : Set (Finset ℕ) := {s : Finset ℕ | s.card ≤ 1}
  have hF_ch : FinsetFamily.IsCompactHereditary F :=
    ⟨fun s t hst ht ↦ (Finset.card_le_card hst).trans ht, fun A hA ↦ by
      by_contra hinf; obtain ⟨a, haA⟩ := Set.Infinite.nonempty hinf
      obtain ⟨b, hbA, hba⟩ := (Set.Infinite.sdiff hinf (Set.finite_singleton a)).nonempty
      have hcard := hA {a, b} fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair (Ne.symm (by simpa using hba))
      simp only [F, mem_ofPred_eq, h2] at hcard; omega⟩
  have hcb1 : FinsetFamily.cbDeriv F 1 = ({∅} : Set (Finset ℕ)) := by
    rw [show (1 : Ordinal.{0}) = 0 + 1 by simp]; ext s
    rw [hF_ch.mem_cbDeriv_succ_iff 0, FinsetFamily.cbDeriv_zero]; simp only [mem_singleton_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl N; exact ⟨N, le_rfl, Finset.notMem_empty N, by simp [F]⟩⟩
    by_contra hne; obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hne
    obtain ⟨m, _, hms, hmF⟩ := h (a + 1)
    have := Finset.card_insert_of_notMem hms; have := Finset.card_pos.mpr ⟨a, ha⟩
    simp only [F, mem_ofPred_eq] at hmF; omega
  have hcb2 : FinsetFamily.cbDeriv F (1 + 1) = ∅ := by
    ext s; rw [hF_ch.mem_cbDeriv_succ_iff 1, hcb1]
    simp only [mem_singleton_iff, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, fun ⟨m, _, _, hmem⟩ ↦ (Finset.insert_nonempty m s).ne_empty hmem⟩
  have hrank : FinsetFamily.cbRank F = 1 :=
    hF_ch.cbRank_eq_of_lastNonempty ⟨∅, by simp [F]⟩ ⟨∅, by simp [hcb1]⟩ hcb2
  have hS0_ne : ({S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < 1} : Set (Finset ℕ)).Nonempty :=
    ⟨{0}, by simp [F], ⟨0, Finset.mem_singleton_self 0⟩, fun k hk ↦ by simp_all⟩
  exact ⟨hF_ch, by rw [FinsetFamily.lexRank_def, hrank, hcb1, Set.ncard_singleton],
    {S ∈ F | S.Nonempty ∧ ∀ k ∈ S, k < 1}, rfl, hS0_ne,
    (FinsetFamily.lexRank_residual_lt hF_ch hS0_ne).2.2⟩
end Witnesses
end Descriptive
