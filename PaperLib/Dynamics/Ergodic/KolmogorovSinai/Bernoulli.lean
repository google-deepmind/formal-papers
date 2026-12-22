module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Kolmogorov–Sinai Entropy of One-Sided Bernoulli Shifts and Separation Witnesses

Kolmogorov–Sinai entropy computation for finite-alphabet one-sided Bernoulli shifts on `ℕ → A`
under `Measure.infinitePi`, non-conjugacy obstructions distinguishing the uniform `2`-shift and
`3`-shift (and periodic systems), and `[Nontrivial]` non-vacuity and separation witnesses for
metric entropy and one-sided generators.

## Main declarations
- `MeasureTheory.measurePreserving_shift_infinitePi`: shift invariance of infinite product
  measures `Measure.infinitePi (fun _ : ℕ ↦ p)`.
- `MeasureTheory.kolmogorovSinaiEntropy_shift_infinitePi`,
  `MeasureTheory.kolmogorovSinaiEntropy_shift_infinitePi_uniformOn`,
  `MeasureTheory.kolmogorovSinaiEntropy_shift_bool_uniform`,
  `MeasureTheory.kolmogorovSinaiEntropy_shift_fin_three_uniform`: Shannon entropy formula for
  one-sided Bernoulli shifts.
- `MeasureTheory.not_exists_semiconj_shift_bool_of_iterate_eq_id`,
  `MeasureTheory.not_exists_semiconj_shift_bool_shift_fin_three`: entropy non-conjugacy
  obstructions.
- `MeasureTheory.exists_nontrivial_kolmogorovSinaiEntropy_pos`,
  `MeasureTheory.exists_nontrivial_ne_id_kolmogorovSinaiEntropy_eq_zero`,
  `MeasureTheory.exists_nontrivial_isOneSidedGenerator_and_not`: `[Nontrivial]` witnesses.

## References

* Matias Alvarado, Nicolás Arévalo-Hurtado, *The Lyapunov spectrum for Schneider map on
  $p\mathbb{Z}_p$*, arXiv:2601.05915 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter Finset Function
open scoped ENNReal MeasureTheory Topology

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

namespace Finpartition

private lemma preimage_ofFibers {X Y κ : Type*} [Finite κ] (g : Y → κ) (f : X → Y) :
    (ofFibers g).preimage f = ofFibers (g ∘ f) := by
  ext B; simp only [mem_parts_preimage_iff, mem_ofFibers_parts, Function.comp_apply]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, ⟨f x, rfl⟩, h ▸ rfl⟩⟩
  rintro ⟨hB, -, ⟨y, rfl⟩, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp [show g (f x) = g y by simpa using hx]⟩

private lemma ofFibers_inf {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] (g₁ : X → κ₁) (g₂ : X → κ₂) :
    ofFibers g₁ ⊓ ofFibers g₂ = ofFibers fun x ↦ (g₁ x, g₂ x) := by
  ext C; simp only [parts_inf, mem_erase, Set.bot_eq_empty, Finset.mem_image, mem_product,
    Prod.exists, mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, _, _,
    ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, by rw [← h]; ext z; simp [Prod.ext_iff]⟩⟩
  rintro ⟨hC, -, -, ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ := Set.ne_empty_iff_nonempty.mp hC
  exact ⟨x, by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx₁ hx₂; ext; simp [hx₁, hx₂]⟩

private lemma ofFibers_comp_injective {X κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {e : κ₁ → κ₂}
    (he : Function.Injective e) (g : X → κ₁) : ofFibers (e ∘ g) = ofFibers g := by
  ext s; simp only [mem_ofFibers_parts, Function.comp_apply]; refine exists_congr fun x ↦ ?_
  rw [show (e ∘ g) ⁻¹' {e (g x)} = g ⁻¹' {g x} by ext; simp [he.eq_iff]]

end Finpartition

namespace MeasureTheory
section BernoulliShift
open ProbabilityTheory TauCeti.Probability
/-- The one-sided left shift `TauCeti.Probability.shift A` on `ℕ → A` preserves
`Measure.infinitePi (fun _ : ℕ ↦ p)` for any probability measure `p` on `A`. -/
theorem measurePreserving_shift_infinitePi {A : Type*} [MeasurableSpace A]
    (p : Measure A) [IsProbabilityMeasure p] :
    MeasurePreserving (shift A) (Measure.infinitePi fun _ : ℕ ↦ p)
      (Measure.infinitePi fun _ : ℕ ↦ p) where
  measurable := measurable_shift
  map_eq := by rw [show shift A = fun ω i ↦ ω (i + 1) from funext fun ω ↦ funext (shift_apply ω)]
               exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ Nat.succ.inj h

private lemma partitionEntropy_ofFibers {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) : partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  have hparts : (Finpartition.ofFibers g).parts = (univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ := by
    ext B; simp only [Finpartition.mem_ofFibers_parts, mem_erase, Finset.mem_image,
      mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
    exact ⟨x, by simpa using hx ▸ rfl⟩
  rw [partitionEntropy_def, hparts]; exact sum_erase_empty_image univ (fun w : κ ↦ g ⁻¹' {w})
    (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g) _ (by simp)

private lemma sum_negMulLog_prod_fin {A : Type*} [Fintype A] {f : A → ℝ}
    (hf : ∑ a : A, f a = 1) (n : ℕ) : ∑ w : Fin n → A, Real.negMulLog (∏ i : Fin n, f (w i)) =
      (n : ℝ) * ∑ a : A, Real.negMulLog (f a) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ A), Fintype.sum_prod_type]
    have hstep (a : A) (u : Fin n → A) :
        Real.negMulLog (∏ i : Fin (n + 1), f (Fin.consEquiv (fun _ ↦ A) (a, u) i)) =
          (∏ i : Fin n, f (u i)) * Real.negMulLog (f a) +
            f a * Real.negMulLog (∏ i : Fin n, f (u i)) := by
      rw [show (∏ i : Fin (n + 1), f ((Fin.consEquiv fun _ ↦ A) (a, u) i)) =
          f a * ∏ i : Fin n, f (u i) by
        rw [← Fin.prod_cons]; exact prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i]
      exact Real.negMulLog_mul _ _
    have hp1 : ∑ u : Fin n → A, ∏ i : Fin n, f (u i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : A) ↦ f a)]; simp [hf]
    simp_rw [hstep, sum_add_distrib, ← sum_mul, hp1, one_mul, ← mul_sum, ← sum_mul, hf, one_mul,
      ih, Nat.cast_add, Nat.cast_one]; ring

private lemma dynamicalRefinement_coordZero_shift {A : Type*} [Finite A] [Nonempty A] (n : ℕ) :
    (Finpartition.ofFibers (fun ω : ℕ → A ↦ ω 0)).dynamicalRefinement (shift A) n =
      Finpartition.ofFibers (prefixProj A n) := by induction n with
  | zero =>
    have huniv : (Set.univ : Set (ℕ → A)) ≠ ⊥ :=
      Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ Classical.arbitrary A, Set.mem_univ _⟩
    ext B; rw [Finpartition.dynamicalRefinement_zero, Finpartition.parts_top huniv,
      mem_singleton, Finpartition.mem_ofFibers_parts]
    have h0 (ω₁ ω₂ : ℕ → A) : prefixProj A 0 ω₁ = prefixProj A 0 ω₂ := funext fun i ↦ i.elim0
    exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ Classical.arbitrary A,
        Set.eq_univ_of_forall fun ω ↦ h0 ω (fun _ ↦ Classical.arbitrary A)⟩,
      fun ⟨ω₀, h⟩ ↦ h.symm.trans (Set.eq_univ_of_forall fun ω ↦ h0 ω ω₀)⟩
  | succ n ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_ofFibers,
      Finpartition.ofFibers_inf, show prefixProj A (n + 1) =
        (Fin.consEquiv fun _ : Fin (n + 1) ↦ A) ∘ fun ω : ℕ → A ↦ (ω 0, prefixProj A n (shift A ω))
        from funext fun ω ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i]
    exact (Finpartition.ofFibers_comp_injective
      (Fin.consEquiv fun _ : Fin (n + 1) ↦ A).injective _).symm

private lemma generateFrom_coordZero_shift {A : Type*} [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] : (MeasurableSpace.pi : MeasurableSpace (ℕ → A)) =
      MeasurableSpace.generateFrom (⋃ j : ℕ, (((Finpartition.ofFibers fun ω : ℕ → A ↦ ω 0).preimage
        ((shift A)^[j])).parts : Set (Set (ℕ → A)))) := by
  have hPj (j : ℕ) : (Finpartition.ofFibers fun ω : ℕ → A ↦ ω 0).preimage ((shift A)^[j]) =
      Finpartition.ofFibers fun ω : ℕ → A ↦ ω j := by
    rw [Finpartition.preimage_ofFibers]; congr 1; funext ω; simp
  refine le_antisymm (iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_)
    (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
  · rw [← hS, show (fun ω : ℕ → A ↦ ω j) ⁻¹' S = ⋃ a ∈ S, (fun ω : ℕ → A ↦ ω j) ⁻¹' {a} by
      ext; simp]; refine (Set.toFinite S).measurableSet_biUnion fun a _ ↦
      MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
    rw [hPj j, mem_coe, Finpartition.mem_ofFibers_parts]; exact ⟨fun _ ↦ a, rfl⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
    exact Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply j) (hPj j ▸ hj)

/-- Kolmogorov–Sinai entropy of the one-sided Bernoulli shift on `ℕ → A` with finite alphabet `A`
and single-coordinate probability law `p`: `h_{p^ℕ}(σ) = ∑_{a : A} -p({a}) log p({a})`. -/
theorem kolmogorovSinaiEntropy_shift_infinitePi {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (p : Measure A) [IsProbabilityMeasure p] :
    kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ : ℕ ↦ p) =
      ENNReal.ofReal (∑ a : A, Real.negMulLog (p.real {a})) := by
  have hmp := measurePreserving_shift_infinitePi p
  rw [hmp.kolmogorovSinaiEntropy_eq_of_generateFrom_eq generateFrom_coordZero_shift]; congr 1
  have hcyl (n : ℕ) (w : Fin n → A) :
      (Measure.infinitePi fun _ : ℕ ↦ p).real (prefixProj A n ⁻¹' {w}) =
        ∏ i : Fin n, p.real {w i} := by
    have hpre : prefixProj A n ⁻¹' {w} =
        (range n : Set ℕ).pi fun j ↦ if h : j < n then {w ⟨j, h⟩} else Set.univ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, mem_coe, mem_range]
      exact ⟨fun hw j hj ↦ by
          rw [dite_eq_left hj, Set.mem_singleton_iff]; exact congrFun hw ⟨j, hj⟩,
        fun hw ↦ funext fun i ↦ by
          have hi := hw i.val i.isLt; rwa [dite_eq_left i.isLt, Set.mem_singleton_iff] at hi⟩
    rw [Measure.real, hpre, Measure.infinitePi_pi (fun _ : ℕ ↦ p)
      (fun _ _ ↦ MeasurableSet.of_discrete), ← Fin.prod_univ_eq_prod_range,
      prod_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt], ENNReal.toReal_prod]; rfl
  have hp1 : ∑ a : A, p.real {a} = 1 := by
    rw [sum_measureReal_singleton, coe_univ, Measure.real, measure_univ, ENNReal.toReal_one]
  refine tendsto_nhds_unique (hmp.tendsto_partitionEntropy_div
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0))
    (tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  dsimp only; rw [dynamicalRefinement_coordZero_shift, partitionEntropy_ofFibers]; simp_rw [hcyl n]
  rw [sum_negMulLog_prod_fin hp1 n, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Entropy of the one-sided Bernoulli shift on `ℕ → A` with uniform symbol law (`log |A|`). -/
theorem kolmogorovSinaiEntropy_shift_infinitePi_uniformOn {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    kolmogorovSinaiEntropy (shift A) (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set A)) =
      ENNReal.ofReal (Real.log (Fintype.card A)) := by
  rw [kolmogorovSinaiEntropy_shift_infinitePi]; congr 1
  have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (a : A) : (uniformOn (Set.univ : Set A)).real {a} = (Fintype.card A : ℝ)⁻¹ := by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton a, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, sum_const, card_univ,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- The uniform coin-flip Bernoulli shift on `ℕ → Bool` has Kolmogorov–Sinai entropy `log 2`. -/
theorem kolmogorovSinaiEntropy_shift_bool_uniform : kolmogorovSinaiEntropy (shift Bool)
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) = .ofReal (Real.log 2) := by
  simpa using kolmogorovSinaiEntropy_shift_infinitePi_uniformOn (A := Bool)

/-- The uniform coin-flip Bernoulli shift on `ℕ → Bool` has strictly positive entropy. -/
theorem kolmogorovSinaiEntropy_shift_bool_uniform_pos : 0 < kolmogorovSinaiEntropy (shift Bool)
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) :=
  kolmogorovSinaiEntropy_shift_bool_uniform ▸ ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)

/-- The uniform `3`-symbol Bernoulli shift on `ℕ → Fin 3` has Kolmogorov–Sinai entropy `log 3`. -/
theorem kolmogorovSinaiEntropy_shift_fin_three_uniform : kolmogorovSinaiEntropy (shift (Fin 3))
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 3))) = .ofReal (Real.log 3) := by
  simpa using kolmogorovSinaiEntropy_shift_infinitePi_uniformOn (A := Fin 3)

/-- The uniform coin-flip Bernoulli shift on `ℕ → Bool` is not measurably conjugate to any periodic
measure-preserving probability transformation. -/
theorem not_exists_semiconj_shift_bool_of_iterate_eq_id {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : MeasurePreserving S ν ν)
    {p : ℕ} (hp : 1 ≤ p) (hSp : S^[p] = id) : ¬ ∃ e : (ℕ → Bool) ≃ᵐ Y,
      MeasurePreserving e (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) ν ∧
      Function.Semiconj e (shift Bool) S := fun ⟨_, he, hconj⟩ ↦ by
  have heq := (measurePreserving_shift_infinitePi
    (uniformOn (Set.univ : Set Bool))).kolmogorovSinaiEntropy_congr_equiv hS he hconj
  rw [hS.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id hp hSp] at heq
  exact kolmogorovSinaiEntropy_shift_bool_uniform_pos.ne' heq

/-- The uniform `2`-shift (`Bool`) and `3`-shift (`Fin 3`) are not measurably conjugate. -/
theorem not_exists_semiconj_shift_bool_shift_fin_three : ¬ ∃ e : (ℕ → Bool) ≃ᵐ (ℕ → Fin 3),
    MeasurePreserving e (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin 3))) ∧
    Function.Semiconj e (shift Bool) (shift (Fin 3)) := fun ⟨_, he, hconj⟩ ↦ by
  have heq := (measurePreserving_shift_infinitePi
    (uniformOn (Set.univ : Set Bool))).kolmogorovSinaiEntropy_congr_equiv
    (measurePreserving_shift_infinitePi (uniformOn (Set.univ : Set (Fin 3)))) he hconj
  rw [kolmogorovSinaiEntropy_shift_bool_uniform, kolmogorovSinaiEntropy_shift_fin_three_uniform]
    at heq; exact (Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)).ne
    ((ENNReal.ofReal_eq_ofReal_iff (Real.log_pos one_lt_two).le
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le).mp heq)

/-- Non-vacuity witness: a nontrivial probability space with strictly positive finite entropy. -/
theorem exists_nontrivial_kolmogorovSinaiEntropy_pos : ∃ (X : Type) (_ : MeasurableSpace X)
    (_ : Nontrivial X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : X → X),
    MeasurePreserving T μ μ ∧ 0 < kolmogorovSinaiEntropy T μ ∧ kolmogorovSinaiEntropy T μ < ⊤ :=
  ⟨ℕ → Bool, inferInstance, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩,
    _, inferInstance, shift Bool, measurePreserving_shift_infinitePi _,
    kolmogorovSinaiEntropy_shift_bool_uniform_pos,
    kolmogorovSinaiEntropy_shift_bool_uniform ▸ ENNReal.ofReal_lt_top⟩

/-- Non-vacuity witness: a nontrivial probability space with a non-identity zero-entropy map. -/
theorem exists_nontrivial_ne_id_kolmogorovSinaiEntropy_eq_zero : ∃ (X : Type)
    (_ : MeasurableSpace X) (_ : Nontrivial X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
    (T : X → X), T ≠ id ∧ MeasurePreserving T μ μ ∧ kolmogorovSinaiEntropy T μ = 0 := by
  let μB : Measure Bool := uniformOn (Set.univ : Set Bool)
  have hmp : MeasurePreserving Bool.not μB μB :=
    { measurable := measurable_of_finite Bool.not, map_eq := Measure.ext_of_singleton fun b ↦ by
        rw [Measure.map_apply (measurable_of_finite Bool.not) MeasurableSet.of_discrete,
          show Bool.not ⁻¹' {b} = {!b} by ext x; cases x <;> cases b <;> simp,
          uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton] }
  exact ⟨Bool, inferInstance, inferInstance, μB, inferInstance, Bool.not,
    fun h ↦ Bool.false_ne_true.symm (congrFun h false), hmp,
    hmp.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id (p := 2) (by omega)
      (funext fun b ↦ by cases b <;> rfl)⟩

/-- Non-vacuity and non-tautology witness on a nontrivial space for `IsOneSidedGenerator`. -/
theorem exists_nontrivial_isOneSidedGenerator_and_not : ∃ (X : Type) (_ : MeasurableSpace X)
    (_ : Nontrivial X) (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : X → X),
    MeasurePreserving T μ μ ∧
    (∃ P : Finpartition _, (∀ A ∈ P.parts, MeasurableSet A) ∧ IsOneSidedGenerator T μ P) ∧
    (∃ Q : Finpartition _, (∀ A ∈ Q.parts, MeasurableSet A) ∧ ¬ IsOneSidedGenerator T μ Q) := by
  let μ₂ := Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)
  have htop : ∀ A ∈ (⊤ : Finpartition (Set.univ : Set (ℕ → Bool))).parts, MeasurableSet A :=
    fun _ hA ↦ mem_singleton.mp (Finpartition.parts_top_subset _ hA) ▸ MeasurableSet.univ
  refine ⟨ℕ → Bool, inferInstance, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩, μ₂, inferInstance, shift Bool,
    measurePreserving_shift_infinitePi _, ⟨Finpartition.ofFibers fun ω : ℕ → Bool ↦ ω 0,
      fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0),
      IsOneSidedGenerator.of_generateFrom_eq generateFrom_coordZero_shift⟩, ⟨⊤, htop, fun hg ↦ ?_⟩⟩
  have hmp := measurePreserving_shift_infinitePi (uniformOn (Set.univ : Set Bool))
  exact kolmogorovSinaiEntropy_shift_bool_uniform_pos.ne'
    ((hmp.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator htop hg).trans (ENNReal.ofReal_eq_zero.2
      ((hmp.dynamicalPartitionEntropy_le_partitionEntropy htop).trans_eq partitionEntropy_top)))
end BernoulliShift
end MeasureTheory
