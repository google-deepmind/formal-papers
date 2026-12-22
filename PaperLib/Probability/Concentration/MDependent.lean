module

public import PaperLib.Probability.Concentration.HansonWright.Basic
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Tail

/-!
# `m₀`-Dependent Concentration Inequalities for Sub-Gaussian and Sub-Gamma Sums

This module develops finite-dimensional `m₀`-dependence and permutation-invariant `m₀`-dependence
for coordinate families `X : Fin d → Ω → α` on probability spaces, together with non-asymptotic
concentration inequalities obtained by partitioning coordinates into `m₀ + 1` mutually independent
residue classes modulo `m₀ + 1`:

1. **`m₀`-dependence and permutation `m₀`-dependence**:
   `ProbabilityTheory.IsMDependent` (block independence of finite index sets separated by distance
   `> m₀`) and `ProbabilityTheory.IsPermMDependent` (`∃ σ : Equiv.Perm (Fin d), IsMDependent P m₀
   (X ∘ σ)`), with monotonicity, a.e. congruence, coordinatewise measurable postcomposition,
   independent product closure (`IsMDependent.prod_of_indep`), `(m₀ + 1)`-spaced mutual
   independence (`IsMDependent.iIndepFun_of_spaced`), and residue-class mutual independence
   (`IsMDependent.iIndepFun_mod`).
2. **Weighted sub-Gaussian and two-sided sub-gamma concentration**:
   - MGF bounds `IsMDependent.hasSubgaussianMGF_sum_mul` and
     `IsPermMDependent.hasSubgaussianMGF_sum_mul` with variance proxy `(m₀ + 1) * c * ∑ q, ‖w q‖₊²`
     and two-sided tails `measureReal_abs_sum_mul_ge_le`.
   - Two-sided sub-gamma MGF stability `IsMDependent.hasTwoSidedSubGammaMGF_sum` and
     `IsPermMDependent.hasTwoSidedSubGammaMGF_sum` with parameters
     `((m₀ + 1) * d * v, (m₀ + 1) * b)` via `ENNReal.lintegral_prod_norm_pow_le`, yielding
     Bernstein / sub-gamma tails `measureReal_abs_sum_ge_le_of_subGamma`.
3. **Squared-distance concentration for `m₀`-dependent sub-Gaussian vectors**:
   `IsPermMDependent.measureReal_abs_sum_sq_sub_ge_le` and the dimension-free rate corollary
   `exists_pos_rate_abs_sum_sq_sub_ge_le`, reusing
   `ProbabilityTheory.hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF`.
4. **Nontrivial witnesses**: `exists_nontrivial_isMDependent_witness`,
   `exists_nontrivial_movingSum_isMDependent_one_not_zero_witness`, and
   `exists_nontrivial_not_isPermMDependent_zero_witness`.

## Main declarations

* `ProbabilityTheory.IsMDependent`, `ProbabilityTheory.IsPermMDependent`,
  `ProbabilityTheory.IsMDependent.prod_of_indep`,
  `ProbabilityTheory.IsMDependent.iIndepFun_of_spaced`,
  `ProbabilityTheory.IsMDependent.iIndepFun_mod`
* `ProbabilityTheory.IsMDependent.hasSubgaussianMGF_sum_mul`,
  `ProbabilityTheory.IsPermMDependent.hasSubgaussianMGF_sum_mul`,
  `ProbabilityTheory.IsMDependent.measureReal_abs_sum_mul_ge_le`,
  `ProbabilityTheory.IsPermMDependent.measureReal_abs_sum_mul_ge_le`
* `ProbabilityTheory.IsMDependent.hasTwoSidedSubGammaMGF_sum`,
  `ProbabilityTheory.IsPermMDependent.hasTwoSidedSubGammaMGF_sum`,
  `ProbabilityTheory.IsMDependent.measureReal_abs_sum_ge_le_of_subGamma`,
  `ProbabilityTheory.IsPermMDependent.measureReal_abs_sum_ge_le_of_subGamma`
* `ProbabilityTheory.IsPermMDependent.measureReal_abs_sum_sq_sub_ge_le`,
  `ProbabilityTheory.exists_pos_rate_abs_sum_sq_sub_ge_le`
* `ProbabilityTheory.exists_nontrivial_isMDependent_witness`,
  `ProbabilityTheory.exists_nontrivial_movingSum_isMDependent_one_not_zero_witness`,
  `ProbabilityTheory.exists_nontrivial_not_isPermMDependent_zero_witness`

## References

* Rui-Ray Zhang, *When Janson meets McDiarmid: Bounded difference inequalities under
  graph-dependence*, arXiv:2110.05374 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. `m₀`-Dependence and Permutation `m₀`-Dependence -/

section Definitions

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A finite family `X : Fin d → Ω → α` is `m₀`-dependent under `P` if any two index subsets
`A, B ⊆ Fin d` pairwise separated by more than `m₀` yield independent coordinate tuples. -/
def IsMDependent (P : Measure Ω) (m₀ : ℕ) {d : ℕ} (X : Fin d → Ω → α) : Prop :=
  ∀ A B : Finset (Fin d),
    (∀ i ∈ A, ∀ j ∈ B, m₀ < ((i : ℤ) - (j : ℤ)).natAbs) →
      IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (j : B) ↦ X j.val ω) P

/-- Definitional unfolding of `ProbabilityTheory.IsMDependent`. -/
lemma isMDependent_def (P : Measure Ω) (m₀ : ℕ) {d : ℕ} (X : Fin d → Ω → α) :
    IsMDependent P m₀ X =
      ∀ A B : Finset (Fin d),
        (∀ i ∈ A, ∀ j ∈ B, m₀ < ((i : ℤ) - (j : ℤ)).natAbs) →
          IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (j : B) ↦ X j.val ω) P := by rfl

/-- Characterization of `ProbabilityTheory.IsMDependent`. -/
@[simp, grind =]
lemma isMDependent_iff {P : Measure Ω} {m₀ d : ℕ} {X : Fin d → Ω → α} :
    IsMDependent P m₀ X ↔
      ∀ A B : Finset (Fin d),
        (∀ i ∈ A, ∀ j ∈ B, m₀ < ((i : ℤ) - (j : ℤ)).natAbs) →
          IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (j : B) ↦ X j.val ω) P := by rfl

/-- A finite family `X : Fin d → Ω → α` is permutation `m₀`-dependent under `P` if there exists
`σ : Equiv.Perm (Fin d)` such that `X ∘ σ` is `m₀`-dependent under `P`. -/
def IsPermMDependent (P : Measure Ω) (m₀ : ℕ) {d : ℕ} (X : Fin d → Ω → α) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), IsMDependent P m₀ (X ∘ σ)

/-- Definitional unfolding of `ProbabilityTheory.IsPermMDependent`. -/
lemma isPermMDependent_def (P : Measure Ω) (m₀ : ℕ) {d : ℕ} (X : Fin d → Ω → α) :
    IsPermMDependent P m₀ X = ∃ σ : Equiv.Perm (Fin d), IsMDependent P m₀ (X ∘ σ) := by rfl

/-- Characterization of `ProbabilityTheory.IsPermMDependent`. -/
@[simp, grind =]
lemma isPermMDependent_iff {P : Measure Ω} {m₀ d : ℕ} {X : Fin d → Ω → α} :
    IsPermMDependent P m₀ X ↔ ∃ σ : Equiv.Perm (Fin d), IsMDependent P m₀ (X ∘ σ) := by rfl

end Definitions

/-! ### 2. Structural Calculus and Residue-Class Independence -/

section Structural

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
variable {P : Measure Ω} {m₀ m₁ d : ℕ} {X Y : Fin d → Ω → α}

/-- Any two separated finite blocks of an `m₀`-dependent family have independent tuple maps. -/
theorem IsMDependent.indepFun_finset (h : IsMDependent P m₀ X) {A B : Finset (Fin d)}
    (hsep : ∀ i ∈ A, ∀ j ∈ B, m₀ < ((i : ℤ) - (j : ℤ)).natAbs) :
    IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (j : B) ↦ X j.val ω) P :=
  (isMDependent_iff.mp h) A B hsep

/-- Coordinates separated by more than `m₀` in an `m₀`-dependent family are independent. -/
theorem IsMDependent.indepFun (h : IsMDependent P m₀ X) {i j : Fin d}
    (hij : m₀ < ((i : ℤ) - (j : ℤ)).natAbs) : IndepFun (X i) (X j) P := by
  have hsep : ∀ a ∈ ({i} : Finset (Fin d)), ∀ b ∈ ({j} : Finset (Fin d)),
      m₀ < ((a : ℤ) - (b : ℤ)).natAbs := fun a ha b hb ↦ by
    rw [Finset.mem_singleton] at ha hb; rwa [ha, hb]
  exact (h.indepFun_finset hsep).comp
    (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
    (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)

/-- Monotonicity of `IsMDependent` in the dependence range `m₀`. -/
theorem IsMDependent.mono (h : IsMDependent P m₀ X) (hle : m₀ ≤ m₁) : IsMDependent P m₁ X :=
  isMDependent_iff.mpr fun _ _ hsep ↦
    h.indepFun_finset fun i hi j hj ↦ lt_of_le_of_lt hle (hsep i hi j hj)

/-- Almost-everywhere coordinatewise congruence for `IsMDependent`. -/
theorem IsMDependent.congr (h : IsMDependent P m₀ X) (hXY : ∀ i, X i =ᵐ[P] Y i) :
    IsMDependent P m₀ Y :=
  isMDependent_iff.mpr fun _ _ hsep ↦ (h.indepFun_finset hsep).congr
    ((ae_all_iff.mpr hXY).mono fun _ hω ↦ funext fun i ↦ hω i.val)
    ((ae_all_iff.mpr hXY).mono fun _ hω ↦ funext fun j ↦ hω j.val)

/-- Coordinatewise measurable postcomposition preserves `IsMDependent`. -/
theorem IsMDependent.comp (h : IsMDependent P m₀ X) {f : Fin d → α → β}
    (hf : ∀ i, Measurable (f i)) : IsMDependent P m₀ (fun i ω ↦ f i (X i ω)) :=
  isMDependent_iff.mpr fun A B hsep ↦ (h.indepFun_finset hsep).comp
    (show Measurable (fun (g : A → α) (i : A) ↦ f i.val (g i)) from
      Measurable.of_eval fun i ↦ (hf i.val).comp (measurable_pi_apply i))
    (show Measurable (fun (g : B → α) (j : B) ↦ f j.val (g j)) from
      Measurable.of_eval fun j ↦ (hf j.val).comp (measurable_pi_apply j))

/-- Any mutually independent family of a.e.-measurable random variables is `0`-dependent. -/
theorem IsMDependent.of_iIndepFun (hind : iIndepFun X P)
    (hX : ∀ i, AEMeasurable (X i) P) : IsMDependent P 0 X :=
  isMDependent_iff.mpr fun A B hsep ↦ hind.indepFun_finset₀ A B
    (Finset.disjoint_left.mpr fun i hiA hiB ↦ by have := hsep i hiA i hiB; simp at this) hX

private lemma map_swapMiddle_prod {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (μ₂ : Measure α₂) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun p : (α₁ × α₂) × (β₁ × β₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let f : (α₁ × α₂) × (β₁ × β₂) → (α₁ × β₁) × (α₂ × β₂) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hf : Measurable f :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  symm
  refine Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod
    isPiSystem_prod isPiSystem_prod
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, Set.univ_prod_univ⟩,
      fun _ ↦ measure_lt_top _ _, Set.iUnion_const _⟩
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, Set.univ_prod_univ⟩,
      fun _ ↦ measure_lt_top _ _, Set.iUnion_const _⟩ ?_
  rintro _ ⟨s1, hs1, s2, hs2, rfl⟩ _ ⟨t1, ht1, t2, ht2, rfl⟩
  have hpre : f ⁻¹' ((s1 ×ˢ s2) ×ˢ (t1 ×ˢ t2)) = (s1 ×ˢ t1) ×ˢ (s2 ×ˢ t2) := by
    ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [f, and_assoc, and_left_comm]
  rw [Measure.map_apply hf ((hs1.prod hs2).prod (ht1.prod ht2)), hpre,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  ring

/-- Pairing two independent `m₀`-dependent families with aligned indices yields an `m₀`-dependent
product family `i ↦ (X i, Y i)`. -/
theorem IsMDependent.prod_of_indep [IsProbabilityMeasure P] {Y : Fin d → Ω → β}
    (hX : IsMDependent P m₀ X) (hY : IsMDependent P m₀ Y)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P) :
    IsMDependent P m₀ (fun i ω ↦ (X i ω, Y i ω)) := isMDependent_iff.mpr fun A B hsep ↦ by
  let XA : Ω → A → α := fun ω i ↦ X i.val ω
  let XB : Ω → B → α := fun ω j ↦ X j.val ω
  let YA : Ω → A → β := fun ω i ↦ Y i.val ω
  let YB : Ω → B → β := fun ω j ↦ Y j.val ω
  have hmXA : AEMeasurable XA P := AEMeasurable.of_eval fun i ↦ hX_meas i.val
  have hmXB : AEMeasurable XB P := AEMeasurable.of_eval fun j ↦ hX_meas j.val
  have hmYA : AEMeasurable YA P := AEMeasurable.of_eval fun i ↦ hY_meas i.val
  have hmYB : AEMeasurable YB P := AEMeasurable.of_eval fun j ↦ hY_meas j.val
  have hX_Y : IndepFun (fun ω ↦ (XA ω, XB ω)) (fun ω ↦ (YA ω, YB ω)) P :=
    hXY.comp
      ((Measurable.of_eval fun i : A ↦ measurable_pi_apply i.val).prodMk
        (Measurable.of_eval fun j : B ↦ measurable_pi_apply j.val))
      ((Measurable.of_eval fun i : A ↦ measurable_pi_apply i.val).prodMk
        (Measurable.of_eval fun j : B ↦ measurable_pi_apply j.val))
  have hpair : IndepFun (fun ω ↦ (XA ω, YA ω)) (fun ω ↦ (XB ω, YB ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hmXA.prodMk hmYA) (hmXB.prodMk hmYB)]
    have hmap_joint : P.map (fun ω ↦ ((XA ω, XB ω), (YA ω, YB ω))) =
        ((P.map XA).prod (P.map XB)).prod ((P.map YA).prod (P.map YB)) := by
      rw [hX_Y.map_prod_eq_prod_map_map (hmXA.prodMk hmXB) (hmYA.prodMk hmYB),
        (hX.indepFun_finset hsep).map_prod_eq_prod_map_map hmXA hmXB,
        (hY.indepFun_finset hsep).map_prod_eq_prod_map_map hmYA hmYB]
    have hswap : Measurable (fun p : ((A → α) × (B → α)) × ((A → β) × (B → β)) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2))) :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    have hmap1 : P.map (fun ω ↦ ((XA ω, YA ω), (XB ω, YB ω))) =
        (((P.map XA).prod (P.map XB)).prod ((P.map YA).prod (P.map YB))).map
          (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) := by
      rw [← hmap_joint, AEMeasurable.map_map_of_aemeasurable hswap.aemeasurable
        ((hmXA.prodMk hmXB).prodMk (hmYA.prodMk hmYB))]; rfl
    have : IsProbabilityMeasure (P.map XA) := (Measure.isProbabilityMeasure_map_iff hmXA).mpr ‹_›
    have : IsProbabilityMeasure (P.map XB) := (Measure.isProbabilityMeasure_map_iff hmXB).mpr ‹_›
    have : IsProbabilityMeasure (P.map YA) := (Measure.isProbabilityMeasure_map_iff hmYA).mpr ‹_›
    have : IsProbabilityMeasure (P.map YB) := (Measure.isProbabilityMeasure_map_iff hmYB).mpr ‹_›
    rw [hmap1, (hX_Y.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map hmXA hmYA,
      (hX_Y.comp measurable_snd measurable_snd).map_prod_eq_prod_map_map hmXB hmYB]
    exact map_swapMiddle_prod (P.map XA) (P.map XB) (P.map YA) (P.map YB)
  exact hpair.comp
    (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    (Measurable.of_eval fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))

private lemma measure_biInter_preimage_of_spaced [IsProbabilityMeasure P]
    (h : IsMDependent P m₀ X) {S : Finset (Fin d)}
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → m₀ < ((i : ℤ) - (j : ℤ)).natAbs)
    {sets : Fin d → Set α} (hsets : ∀ i ∈ S, MeasurableSet (sets i)) :
    P (⋂ i ∈ S, X i ⁻¹' sets i) = ∏ i ∈ S, P (X i ⁻¹' sets i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i₀ T hi₀ ih =>
    have hT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → m₀ < ((i : ℤ) - (j : ℤ)).natAbs := fun i hi j hj hij ↦
      hS i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hsep : ∀ a ∈ ({i₀} : Finset (Fin d)), ∀ b ∈ T, m₀ < ((a : ℤ) - (b : ℤ)).natAbs := by
      intro a ha b hb; rw [Finset.mem_singleton] at ha; rw [ha]
      exact hS i₀ (Finset.mem_insert_self i₀ T) b (Finset.mem_insert_of_mem hb)
        (fun h_eq ↦ hi₀ (h_eq ▸ hb))
    have hind : IndepFun (X i₀) (fun ω (t : T) ↦ X t.val ω) P :=
      (h.indepFun_finset hsep).comp
        (measurable_pi_apply (⟨i₀, Finset.mem_singleton_self i₀⟩ : ({i₀} : Finset (Fin d))))
        measurable_id
    have hpre : (fun ω (t : T) ↦ X t.val ω) ⁻¹' (Set.univ.pi fun t : T ↦ sets t.val) =
        ⋂ i ∈ T, X i ⁻¹' sets i := by ext ω; simp
    have hinter : (⋂ i ∈ insert i₀ T, X i ⁻¹' sets i) =
        X i₀ ⁻¹' sets i₀ ∩ ⋂ i ∈ T, X i ⁻¹' sets i := by ext ω; simp
    rw [hinter, Finset.prod_insert hi₀, ← hpre,
      hind.measure_inter_preimage_eq_mul _ _ (hsets i₀ (Finset.mem_insert_self i₀ T))
        (MeasurableSet.univ_pi fun t ↦ hsets t.val (Finset.mem_insert_of_mem t.property)),
      hpre, ih hT (fun i hi ↦ hsets i (Finset.mem_insert_of_mem hi))]

/-- On a probability space, any `(m₀ + 1)`-spaced subset of an `m₀`-dependent family is mutually
independent (`iIndepFun`). -/
theorem IsMDependent.iIndepFun_of_spaced [IsProbabilityMeasure P] (h : IsMDependent P m₀ X)
    {S : Finset (Fin d)}
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → m₀ < ((i : ℤ) - (j : ℤ)).natAbs) :
    iIndepFun (fun i : S ↦ X i.val) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro T sets hsets
  let T' : Finset (Fin d) := T.map ⟨Subtype.val, Subtype.val_injective⟩
  let sets' : Fin d → Set α := fun i ↦ if hi : i ∈ S then sets ⟨i, hi⟩ else Set.univ
  have hsets'_coe : ∀ x : S, sets' x.val = sets x := fun x ↦ by simp [sets', x.property]
  have hT'_sub : T' ⊆ S := fun i hi ↦ by
    rcases Finset.mem_map.mp hi with ⟨x, _, rfl⟩; exact x.property
  have hsets' : ∀ i ∈ T', MeasurableSet (sets' i) := fun i hi ↦ by
    rcases Finset.mem_map.mp hi with ⟨x, hx, rfl⟩
    change MeasurableSet (sets' x.val); rw [hsets'_coe x]; exact hsets x hx
  have hinter : (⋂ x ∈ T, X x.val ⁻¹' sets x) = ⋂ i ∈ T', X i ⁻¹' sets' i := by
    ext ω; simp only [Set.mem_iInter, Finset.mem_map, T', Function.Embedding.coeFn_mk]
    refine ⟨?_, fun hω x hx ↦ by simpa only [hsets'_coe x] using hω x.val ⟨x, hx, rfl⟩⟩
    rintro hω _ ⟨x, hx, rfl⟩; rw [hsets'_coe x]; exact hω x hx
  have hprod : (∏ x ∈ T, P (X x.val ⁻¹' sets x)) = ∏ i ∈ T', P (X i ⁻¹' sets' i) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun x _ ↦ by
      change _ = P (X x.val ⁻¹' sets' x.val); rw [hsets'_coe x]
  rw [hinter, hprod]
  exact measure_biInter_preimage_of_spaced h
    (fun i hi j hj hij ↦ hS i (hT'_sub hi) j (hT'_sub hj) hij) hsets'

/-- Residue-class mutual independence: in an `m₀`-dependent family on a probability space, for
every residue `r : Fin (m₀ + 1)`, the subfamily of coordinates with `k.1 % (m₀ + 1) = r.1` is
mutually independent (`iIndepFun`). -/
theorem IsMDependent.iIndepFun_mod [IsProbabilityMeasure P] (h : IsMDependent P m₀ X)
    (r : Fin (m₀ + 1)) :
    iIndepFun (fun i : Finset.univ.filter (fun k : Fin d ↦ k.val % (m₀ + 1) =
        r.val) ↦ X i.val) P := by
  refine h.iIndepFun_of_spaced fun i hi j hj hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hdiv_i := Nat.div_add_mod i.val (m₀ + 1)
  have hdiv_j := Nat.div_add_mod j.val (m₀ + 1)
  have hq_ne : i.val / (m₀ + 1) ≠ j.val / (m₀ + 1) := fun hq ↦ hij <| Fin.ext <| by
    rw [← hdiv_i, ← hdiv_j, hq, hi, hj]
  rcases lt_or_gt_of_ne hq_ne with hlt | hgt
  · have : i.val + (m₀ + 1) ≤ j.val := by nlinarith
    omega
  · have : j.val + (m₀ + 1) ≤ i.val := by nlinarith
    omega

/-- Every `m₀`-dependent family is permutation `m₀`-dependent (via the identity permutation). -/
theorem IsMDependent.isPermMDependent (h : IsMDependent P m₀ X) : IsPermMDependent P m₀ X :=
  ⟨Equiv.refl (Fin d), by simpa [Function.comp_def] using h⟩

/-- Any mutually independent family of a.e.-measurable variables is permutation `0`-dependent. -/
theorem IsPermMDependent.of_iIndepFun (hind : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) :
    IsPermMDependent P 0 X := (IsMDependent.of_iIndepFun hind hX).isPermMDependent

/-- Monotonicity of `IsPermMDependent` in the dependence range `m₀`. -/
theorem IsPermMDependent.mono (h : IsPermMDependent P m₀ X) (hle : m₀ ≤ m₁) :
    IsPermMDependent P m₁ X := h.imp fun _ hσ ↦ hσ.mono hle

/-- Almost-everywhere coordinatewise congruence for `IsPermMDependent`. -/
theorem IsPermMDependent.congr (h : IsPermMDependent P m₀ X) (hXY : ∀ i, X i =ᵐ[P] Y i) :
    IsPermMDependent P m₀ Y := h.imp fun σ hσ ↦ hσ.congr fun i ↦ hXY (σ i)

/-- Coordinatewise measurable postcomposition preserves `IsPermMDependent`. -/
theorem IsPermMDependent.comp (h : IsPermMDependent P m₀ X) {f : Fin d → α → β}
    (hf : ∀ i, Measurable (f i)) : IsPermMDependent P m₀ (fun i ω ↦ f i (X i ω)) :=
  h.imp fun σ hσ ↦ hσ.comp (f := fun i ↦ f (σ i)) fun i ↦ hf (σ i)

/-- Reindexing by any permutation preserves `IsPermMDependent`. -/
theorem IsPermMDependent.comp_perm (h : IsPermMDependent P m₀ X) (τ : Equiv.Perm (Fin d)) :
    IsPermMDependent P m₀ (X ∘ τ) := by
  rcases h with ⟨σ, hσ⟩
  exact ⟨σ.trans τ.symm, by
    rwa [show (X ∘ τ) ∘ (σ.trans τ.symm) = X ∘ σ by funext i; simp [Function.comp_def]]⟩

end Structural

/-! ### 3. Concentration Inequalities for `m₀`-Dependent Sub-Gaussian and Sub-Gamma Sums -/

section Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m₀ d : ℕ}

private lemma sum_eq_sum_mod {M : Type*} [AddCommMonoid M] (m₀ d : ℕ) (f : Fin d → M) :
    ∑ q : Fin d, f q =
      ∑ r : Fin (m₀ + 1),
        ∑ i : Finset.univ.filter (fun k : Fin d ↦ k.val % (m₀ + 1) = r.val), f i.val := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : Fin d ↦
    (⟨k.val % (m₀ + 1), Nat.mod_lt _ (Nat.succ_pos m₀)⟩ : Fin (m₀ + 1)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show Finset.univ.filter (fun k : Fin d ↦ (⟨k.val % (m₀ + 1),
      Nat.mod_lt _ (Nat.succ_pos m₀)⟩ : Fin (m₀ + 1)) = r) =
      Finset.univ.filter (fun k : Fin d ↦ k.val % (m₀ + 1) = r.val) by ext k; simp [Fin.ext_iff],
    Finset.sum_coe_sort]

private lemma sum_card_mod (m₀ d : ℕ) :
    ∑ r : Fin (m₀ + 1), (Finset.univ.filter (fun k : Fin d ↦ k.val % (m₀ + 1) = r.val)).card =
        d := by
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_coe] using
    (sum_eq_sum_mod m₀ d fun _ : Fin d ↦ (1 : ℕ)).symm

private lemma hasSubgaussianMGF_finset_sum_sqrt {ι : Type*} [Fintype ι] {S : ι → Ω → ℝ}
    {v : ι → ℝ≥0} [IsProbabilityMeasure P] (hS : ∀ r : ι, HasSubgaussianMGF (S r) (v r) P) :
    HasSubgaussianMGF (fun ω ↦ ∑ r : ι, S r ω) ((∑ r : ι, (v r).sqrt) ^ 2) P := by
  classical
  suffices ∀ s : Finset ι,
      HasSubgaussianMGF (fun ω ↦ ∑ r ∈ s, S r ω) ((∑ r ∈ s, (v r).sqrt) ^ 2) P from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hadd := (hS a).add ih
    rw [NNReal.sqrt_sq, ← Finset.sum_insert (f := fun r ↦ (v r).sqrt) ha] at hadd
    exact hadd.congr (.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

private lemma hasSubgaussianMGF_mono {Z : Ω → ℝ} {c₁ c₂ : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c₁ P) (hle : c₁ ≤ c₂) : HasSubgaussianMGF Z c₂ P where
  integrable_exp_mul := hZ.integrable_exp_mul
  mgf_le t := (hZ.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have : (c₁ : ℝ) ≤ (c₂ : ℝ) := hle; gcongr

private lemma hasSubgaussianMGF_measureReal_abs_ge_le {Z : Ω → ℝ} {c : ℝ≥0}
    (hZ : HasSubgaussianMGF Z c P) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r ≤ |Z ω|} ≤ 2 * Real.exp (-r ^ 2 / (2 * (c : ℝ))) :=
  TauCeti.measureReal_le_abs_le_add.trans
    ((add_le_add (hZ.measure_ge_le hr) (hZ.neg.measure_ge_le hr)).trans_eq (by ring))

private lemma measureReal_abs_add_ge_le_half [IsFiniteMeasure P] (X Y : Ω → ℝ) (ε : ℝ) :
    P.real {ω | ε ≤ |X ω + Y ω|} ≤
      P.real {ω | ε / 2 ≤ |X ω|} + P.real {ω | ε / 2 ≤ |Y ω|} := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  rw [Set.mem_ofPred_eq] at hω
  have htri := hω.trans (abs_add_le (X ω) (Y ω))
  by_cases hX : ε / 2 ≤ |X ω|
  · exact Or.inl hX
  · push Not at hX; exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith)

/-- **Sub-Gaussian MGF bound for weighted `m₀`-dependent sums**: if `X : Fin d → Ω → ℝ` is
`m₀`-dependent under `P` with uniform sub-Gaussian parameter `c`, then for any weights
`w : Fin d → ℝ`, the weighted sum `∑ q, w q * X q` is sub-Gaussian with variance proxy
`(m₀ + 1) * c * ∑ q, ‖w q‖₊ ^ 2`. -/
theorem IsMDependent.hasSubgaussianMGF_sum_mul [IsProbabilityMeasure P] {X : Fin d → Ω → ℝ}
    {c : ℝ≥0} (h : IsMDependent P m₀ X) (hX : ∀ q, HasSubgaussianMGF (X q) c P) (w : Fin d → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ q : Fin d, w q * X q ω)
      (((m₀ + 1 : ℕ) : ℝ≥0) * c * ∑ q : Fin d, ‖w q‖₊ ^ 2) P := by
  let cls (r : Fin (m₀ + 1)) : Finset (Fin d) :=
    Finset.univ.filter fun k : Fin d ↦ k.val % (m₀ + 1) = r.val
  let S (r : Fin (m₀ + 1)) (ω : Ω) : ℝ := ∑ i : cls r, w i.val * X i.val ω
  let v (r : Fin (m₀ + 1)) : ℝ≥0 := ∑ i : cls r, ‖w i.val‖₊ ^ 2 * c
  have hS : ∀ r : Fin (m₀ + 1), HasSubgaussianMGF (S r) (v r) P := fun r ↦ by
    have hind : iIndepFun (fun i : cls r ↦ fun ω ↦ w i.val * X i.val ω) P :=
      (h.iIndepFun_mod r).comp (fun i x ↦ w i.val * x) fun i ↦ measurable_const.mul measurable_id
    refine HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun i _ ↦ ?_
    have hmul := (hX i.val).const_mul (w i.val)
    have hpar : (⟨w i.val ^ 2, sq_nonneg (w i.val)⟩ : ℝ≥0) = ‖w i.val‖₊ ^ 2 := by
      ext; exact (sq_abs (w i.val)).symm
    rwa [hpar] at hmul
  have hsum_sg := hasSubgaussianMGF_finset_sum_sqrt hS
  have hrew : (fun ω ↦ ∑ r : Fin (m₀ + 1), S r ω) = fun ω ↦ ∑ q : Fin d, w q * X q ω := by
    funext ω; exact (sum_eq_sum_mod m₀ d fun q ↦ w q * X q ω).symm
  rw [hrew] at hsum_sg
  have hcs : ((∑ r : Fin (m₀ + 1), (v r).sqrt) ^ 2) ≤
      ((m₀ + 1 : ℕ) : ℝ≥0) * c * ∑ q : Fin d, ‖w q‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    have hsq : (∑ r : Fin (m₀ + 1), ((v r).sqrt : ℝ)) ^ 2 ≤
        ((m₀ + 1 : ℕ) : ℝ) * ∑ r : Fin (m₀ + 1), ((v r).sqrt : ℝ) ^ 2 := by
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin (m₀ + 1))))
        (f := fun _ ↦ (1 : ℝ)) (g := fun r ↦ ((v r).sqrt : ℝ))
      simpa [Finset.sum_const, Fintype.card_fin] using hcs'
    have hsq_eq : ∑ r : Fin (m₀ + 1), ((v r).sqrt : ℝ) ^ 2 = ∑ r : Fin (m₀ + 1), (v r : ℝ) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [← NNReal.coe_pow, NNReal.sq_sqrt]
    rw [hsq_eq] at hsq
    have hv_sum : (∑ r : Fin (m₀ + 1), (v r : ℝ)) = (c : ℝ) * ∑ q : Fin d, (‖w q‖₊ : ℝ) ^ 2 := by
      simp only [v, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow]
      rw [← sum_eq_sum_mod m₀ d fun q ↦ (‖w q‖₊ : ℝ) ^ 2 * (c : ℝ), ← Finset.sum_mul, mul_comm]
    rw [NNReal.coe_pow, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_sum]
    refine hsq.trans_eq ?_
    rw [hv_sum]; simp only [NNReal.coe_pow]; ring
  exact hasSubgaussianMGF_mono hsum_sg hcs

/-- **Sub-Gaussian MGF bound for weighted permutation `m₀`-dependent sums**: if `X : Fin d → Ω → ℝ`
satisfies `IsPermMDependent P m₀ X` with uniform sub-Gaussian parameter `c`, then for any weights
`w : Fin d → ℝ`, `∑ q, w q * X q` is sub-Gaussian with proxy `(m₀ + 1) * c * ∑ q, ‖w q‖₊ ^ 2`. -/
theorem IsPermMDependent.hasSubgaussianMGF_sum_mul [IsProbabilityMeasure P] {X : Fin d → Ω → ℝ}
    {c : ℝ≥0} (h : IsPermMDependent P m₀ X) (hX : ∀ q, HasSubgaussianMGF (X q) c P)
    (w : Fin d → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ q : Fin d, w q * X q ω)
      (((m₀ + 1 : ℕ) : ℝ≥0) * c * ∑ q : Fin d, ‖w q‖₊ ^ 2) P := by
  rcases h with ⟨σ, hσ⟩
  have h1 := hσ.hasSubgaussianMGF_sum_mul (fun q ↦ hX (σ q)) (fun q ↦ w (σ q))
  rw [Equiv.sum_comp σ fun q ↦ ‖w q‖₊ ^ 2] at h1
  exact h1.congr (.of_forall fun ω ↦ Equiv.sum_comp σ fun q ↦ w q * X q ω)

/-- **Two-sided sub-Gaussian tail bound for weighted `m₀`-dependent sums**: for `t ≥ 0`,
`P(|∑ q, w q * X q| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * (m₀ + 1) * c * ∑ q, w q ^ 2))`. -/
theorem IsMDependent.measureReal_abs_sum_mul_ge_le [IsProbabilityMeasure P] {X : Fin d → Ω → ℝ}
    {c : ℝ≥0} (h : IsMDependent P m₀ X) (hX : ∀ q, HasSubgaussianMGF (X q) c P) (w : Fin d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ q : Fin d, w q * X q ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * ∑ q : Fin d, w q ^ 2)) := by
  refine (hasSubgaussianMGF_measureReal_abs_ge_le (h.hasSubgaussianMGF_sum_mul hX w) ht).trans_eq ?_
  congr 2
  have hsum : ((∑ q : Fin d, ‖w q‖₊ ^ 2 : ℝ≥0) : ℝ) = ∑ q : Fin d, w q ^ 2 := by
    simp [Real.norm_eq_abs]
  rw [NNReal.coe_mul, NNReal.coe_mul, hsum, NNReal.coe_natCast]; ring

/-- **Two-sided sub-Gaussian tail bound for weighted permutation `m₀`-dependent sums**: for `t ≥ 0`,
`P(|∑ q, w q * X q| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * (m₀ + 1) * c * ∑ q, w q ^ 2))`. -/
theorem IsPermMDependent.measureReal_abs_sum_mul_ge_le [IsProbabilityMeasure P]
    {X : Fin d → Ω → ℝ} {c : ℝ≥0} (h : IsPermMDependent P m₀ X)
    (hX : ∀ q, HasSubgaussianMGF (X q) c P) (w : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ q : Fin d, w q * X q ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * ∑ q : Fin d, w q ^ 2)) := by
  rcases h with ⟨σ, hσ⟩
  have h1 := hσ.measureReal_abs_sum_mul_ge_le (fun q ↦ hX (σ q)) (fun q ↦ w (σ q)) ht
  have hset : {ω | t ≤ |∑ q : Fin d, w (σ q) * (X ∘ σ) q ω|} =
      {ω | t ≤ |∑ q : Fin d, w q * X q ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, Function.comp_apply, Equiv.sum_comp σ fun q ↦ w q * X q ω]
  rwa [hset, Equiv.sum_comp σ fun q ↦ w q ^ 2] at h1

private lemma hasSubGammaMGF_sum_of_isMDependent [IsProbabilityMeasure P]
    {Y : Fin d → Ω → ℝ} {v b : ℝ≥0} (h : IsMDependent P m₀ Y)
    (hY : ∀ q, HasSubGammaMGF (Y q) v b P) :
    HasSubGammaMGF (fun ω ↦ ∑ q : Fin d, Y q ω)
      (((m₀ + 1 : ℕ) : ℝ≥0) * (d : ℝ≥0) * v) (((m₀ + 1 : ℕ) : ℝ≥0) * b) P := by
  let cls (r : Fin (m₀ + 1)) : Finset (Fin d) :=
    Finset.univ.filter fun k : Fin d ↦ k.val % (m₀ + 1) = r.val
  let S (r : Fin (m₀ + 1)) (ω : Ω) : ℝ := ∑ i : cls r, Y i.val ω
  have hm_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m₀)
  have hS_sg (r : Fin (m₀ + 1)) : HasSubGammaMGF (S r) (((cls r).card : ℝ≥0) * v) b P := by
    have hsum := HasSubGammaMGF.sum_of_iIndepFun (h.iIndepFun_mod r) (v := fun _ ↦ v)
      (c := fun _ ↦ b) (s := Finset.univ) fun i _ ↦ hY i.val
    refine (hsum.mono le_rfl (Finset.sup_le fun _ _ ↦ le_rfl)).mono ?_ le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; exact le_rfl
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ q : Fin d, Y q ω) P := by
    have hrew : (fun ω ↦ ∑ q : Fin d, Y q ω) = ∑ r : Fin (m₀ + 1), S r := by
      funext ω; rw [Finset.sum_apply]; exact sum_eq_sum_mod m₀ d fun q ↦ Y q ω
    rw [hrew]; exact Finset.aemeasurable_sum Finset.univ fun r _ ↦ (hS_sg r).aemeasurable
  have hholder (t : ℝ) (ht : 0 ≤ t)
      (hbt : ((((m₀ + 1 : ℕ) : ℝ≥0) * b : ℝ≥0) : ℝ) * t < 1) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ q : Fin d, Y q ω)) ∂P ≤
        ENNReal.ofReal (Real.exp
          ((((((m₀ + 1 : ℕ) : ℝ≥0) * (d : ℝ≥0) * v : ℝ≥0) : ℝ) * t ^ 2) /
            (2 * (1 - ((((m₀ + 1 : ℕ) : ℝ≥0) * b : ℝ≥0) : ℝ) * t)))) := by
    have hbt' : (b : ℝ) * (((m₀ + 1 : ℕ) : ℝ) * t) < 1 := by
      rw [NNReal.coe_mul, NNReal.coe_natCast] at hbt; linarith
    let p : ℝ := ((m₀ + 1 : ℕ) : ℝ)⁻¹
    have hp_nonneg : 0 ≤ p := by dsimp [p]; positivity
    have hp_sum : ∑ _r : Fin (m₀ + 1), p = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hm_pos.ne'
    let f : Fin (m₀ + 1) → Ω → ℝ≥0∞ :=
      fun r ω ↦ ENNReal.ofReal (Real.exp ((((m₀ + 1 : ℕ) : ℝ) * t) * S r ω))
    have hf_meas : ∀ r ∈ (Finset.univ : Finset (Fin (m₀ + 1))), AEMeasurable (f r) P := fun r _ ↦
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((hS_sg r).aemeasurable.const_mul _)).ennreal_ofReal
    have hpt (ω : Ω) :
        ENNReal.ofReal (Real.exp (t * ∑ q : Fin d, Y q ω)) = ∏ r : Fin (m₀ + 1), (f r ω) ^ p := by
      have hprod_real : Real.exp (t * ∑ q : Fin d, Y q ω) =
          ∏ r : Fin (m₀ + 1), (Real.exp ((((m₀ + 1 : ℕ) : ℝ) * t) * S r ω)) ^ p := by
        rw [sum_eq_sum_mod m₀ d fun q ↦ Y q ω, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [← Real.exp_mul]; congr 1; dsimp [S, cls, p]; field_simp [hm_pos.ne']
      rw [hprod_real,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _]
      exact Finset.prod_congr rfl fun r _ ↦
        (ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp_nonneg).symm
    let B (r : Fin (m₀ + 1)) : ℝ :=
      (((((cls r).card : ℝ≥0) * v : ℝ≥0) : ℝ) * (((m₀ + 1 : ℕ) : ℝ) * t) ^ 2) /
        (2 * (1 - (b : ℝ) * (((m₀ + 1 : ℕ) : ℝ) * t)))
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ q : Fin d, Y q ω)) ∂P
        = ∫⁻ ω, ∏ r : Fin (m₀ + 1), (f r ω) ^ p ∂P := lintegral_congr hpt
      _ ≤ ∏ r : Fin (m₀ + 1), (∫⁻ ω, f r ω ∂P) ^ p :=
          ENNReal.lintegral_prod_norm_pow_le Finset.univ hf_meas hp_sum fun _ _ ↦ hp_nonneg
      _ ≤ ∏ r : Fin (m₀ + 1), (ENNReal.ofReal (Real.exp (B r))) ^ p := by
          refine Finset.prod_le_prod fun r _ ↦ ENNReal.rpow_le_rpow ?_ hp_nonneg
          have hint_r := (hS_sg r).integrable_exp_mul (mul_nonneg hm_pos.le ht) hbt'
          rw [← ofReal_integral_eq_lintegral_ofReal hint_r (.of_forall fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal ((hS_sg r).mgf_le (mul_nonneg hm_pos.le ht) hbt')
      _ = ENNReal.ofReal (Real.exp
            ((((((m₀ + 1 : ℕ) : ℝ≥0) * (d : ℝ≥0) * v : ℝ≥0) : ℝ) * t ^ 2) /
              (2 * (1 - ((((m₀ + 1 : ℕ) : ℝ≥0) * b : ℝ≥0) : ℝ) * t)))) := by
          have h1 : ∏ r : Fin (m₀ + 1), (ENNReal.ofReal (Real.exp (B r))) ^ p =
              ENNReal.ofReal (∏ r : Fin (m₀ + 1), (Real.exp (B r)) ^ p) := by
            rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (Real.exp_nonneg _) _]
            exact Finset.prod_congr rfl fun r _ ↦
              ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp_nonneg
          rw [h1]; congr 1; simp_rw [← Real.exp_mul, ← Real.exp_sum]; congr 1
          have hcard_sum : ∑ r : Fin (m₀ + 1), ((cls r).card : ℝ) = (d : ℝ) := by
            exact_mod_cast sum_card_mod m₀ d
          have hpull : ∑ r : Fin (m₀ + 1), B r * p =
              (∑ r : Fin (m₀ + 1), ((cls r).card : ℝ)) *
                (((v : ℝ) * (((m₀ + 1 : ℕ) : ℝ) * t) ^ 2) /
                  (2 * (1 - (b : ℝ) * (((m₀ + 1 : ℕ) : ℝ) * t))) * p) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ ?_; dsimp [B]; push_cast; ring
          rw [hpull, hcard_sum]; dsimp [p]; push_cast; field_simp [hm_pos.ne']
  rw [hasSubGammaMGF_iff]
  have hint_exp (t : ℝ) (ht : 0 ≤ t)
      (hbt : ((((m₀ + 1 : ℕ) : ℝ≥0) * b : ℝ≥0) : ℝ) * t < 1) :
      Integrable (fun ω ↦ Real.exp (t * ∑ q : Fin d, Y q ω)) P :=
    ⟨(Real.continuous_exp.measurable.comp_aemeasurable
      (hsum_meas.const_mul t)).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact (hholder t ht hbt).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint_exp, fun t ht hbt ↦ ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal (hint_exp t ht hbt)
    (.of_forall fun _ ↦ (Real.exp_pos _).le)
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp (hof.trans_le (hholder t ht hbt))

/-- **Two-sided sub-gamma MGF stability for `m₀`-dependent sums**: if `Y : Fin d → Ω → ℝ` is
`m₀`-dependent under `P` and each `Y q` satisfies `HasTwoSidedSubGammaMGF (Y q) v b P`, then
`∑ q, Y q` satisfies `HasTwoSidedSubGammaMGF` with parameters `((m₀ + 1) * d * v, (m₀ + 1) * b)`. -/
theorem IsMDependent.hasTwoSidedSubGammaMGF_sum [IsProbabilityMeasure P]
    {Y : Fin d → Ω → ℝ} {v b : ℝ≥0} (h : IsMDependent P m₀ Y)
    (hY : ∀ q, HasTwoSidedSubGammaMGF (Y q) v b P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ q : Fin d, Y q ω)
      (((m₀ + 1 : ℕ) : ℝ≥0) * (d : ℝ≥0) * v) (((m₀ + 1 : ℕ) : ℝ≥0) * b) P :=
  hasTwoSidedSubGammaMGF_iff.mpr
    ⟨hasSubGammaMGF_sum_of_isMDependent h fun q ↦ (hY q).right,
      (hasSubGammaMGF_sum_of_isMDependent (h.comp (f := fun _ x ↦ -x) fun _ ↦ measurable_neg)
        fun q ↦ (hY q).neg_right).congr (.of_forall fun ω ↦ by simp [Finset.sum_neg_distrib])⟩

/-- **Two-sided sub-gamma MGF stability for permutation `m₀`-dependent sums**: if
`Y : Fin d → Ω → ℝ` satisfies `IsPermMDependent P m₀ Y` and each `Y q` satisfies
`HasTwoSidedSubGammaMGF (Y q) v b P`, then `∑ q, Y q` satisfies `HasTwoSidedSubGammaMGF` with
parameters `((m₀ + 1) * d * v, (m₀ + 1) * b)`. -/
theorem IsPermMDependent.hasTwoSidedSubGammaMGF_sum [IsProbabilityMeasure P]
    {Y : Fin d → Ω → ℝ} {v b : ℝ≥0} (h : IsPermMDependent P m₀ Y)
    (hY : ∀ q, HasTwoSidedSubGammaMGF (Y q) v b P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ∑ q : Fin d, Y q ω)
      (((m₀ + 1 : ℕ) : ℝ≥0) * (d : ℝ≥0) * v) (((m₀ + 1 : ℕ) : ℝ≥0) * b) P := by
  rcases h with ⟨σ, hσ⟩
  exact (hσ.hasTwoSidedSubGammaMGF_sum fun q ↦ hY (σ q)).congr
    (.of_forall fun ω ↦ Equiv.sum_comp σ fun q ↦ Y q ω)

/-- **Two-sided Bernstein / sub-gamma tail bound for `m₀`-dependent sums**: for all `t ≥ 0`,
`P(|∑ q, Y q| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * (m₀ + 1) * (d * v + b * t)))`. -/
theorem IsMDependent.measureReal_abs_sum_ge_le_of_subGamma [IsProbabilityMeasure P]
    {Y : Fin d → Ω → ℝ} {v b : ℝ≥0} (h : IsMDependent P m₀ Y)
    (hY : ∀ q, HasTwoSidedSubGammaMGF (Y q) v b P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ q : Fin d, Y q ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((m₀ + 1 : ℕ) : ℝ) * ((d : ℝ) * (v : ℝ) + (b : ℝ) * t))) := by
  refine ((h.hasTwoSidedSubGammaMGF_sum hY).measureReal_abs_ge_le ht).trans_eq ?_
  congr 2; push_cast; ring

/-- **Two-sided Bernstein / sub-gamma tail bound for permutation `m₀`-dependent sums**: for `t ≥ 0`,
`P(|∑ q, Y q| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * (m₀ + 1) * (d * v + b * t)))`. -/
theorem IsPermMDependent.measureReal_abs_sum_ge_le_of_subGamma [IsProbabilityMeasure P]
    {Y : Fin d → Ω → ℝ} {v b : ℝ≥0} (h : IsPermMDependent P m₀ Y)
    (hY : ∀ q, HasTwoSidedSubGammaMGF (Y q) v b P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |∑ q : Fin d, Y q ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((m₀ + 1 : ℕ) : ℝ) * ((d : ℝ) * (v : ℝ) + (b : ℝ) * t))) := by
  refine ((h.hasTwoSidedSubGammaMGF_sum hY).measureReal_abs_ge_le ht).trans_eq ?_
  congr 2; push_cast; ring

/-- **Squared-distance concentration for permutation `m₀`-dependent sub-Gaussian vectors**: if
`ξ : Fin d → Ω → ℝ` satisfies `IsPermMDependent P m₀ ξ` with uniform sub-Gaussian parameter `c`,
`δ : Fin d → ℝ` satisfies `∑ q, δ q ^ 2 ≤ M * d`, `1 ≤ d`, and `0 < ε`, then
`P(|d⁻¹ ∑ q, ((δ q + ξ q) ^ 2 - E[(δ q + ξ q) ^ 2])| ≥ ε)` is bounded by the sum of the squared
sub-gamma tail and the linear sub-Gaussian tail. -/
theorem IsPermMDependent.measureReal_abs_sum_sq_sub_ge_le [IsProbabilityMeasure P]
    {ξ : Fin d → Ω → ℝ} {c : ℝ≥0} (hξ_dep : IsPermMDependent P m₀ ξ)
    (hξ : ∀ q, HasSubgaussianMGF (ξ q) c P) (δ : Fin d → ℝ) {M ε : ℝ}
    (hδ : ∑ q : Fin d, δ q ^ 2 ≤ M * (d : ℝ)) (hd : 1 ≤ d) (hε : 0 < ε) :
    P.real {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
        ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} ≤
      2 * Real.exp (-(ε ^ 2 * (d : ℝ)) /
          (8 * ((m₀ + 1 : ℕ) : ℝ) * (256 * (c : ℝ) ^ 2 + 2 * (c : ℝ) * ε))) +
        2 * Real.exp (-(ε ^ 2 * (d : ℝ)) / (32 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * M)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m₀)
  have hdecomp (ω : Ω) :
      (d : ℝ)⁻¹ * ∑ q : Fin d, ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P) =
        (d : ℝ)⁻¹ * ∑ q : Fin d, (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) +
          (d : ℝ)⁻¹ * ∑ q : Fin d, (2 * δ q) * ξ q ω := by
    have hterm (q : Fin d) :
        (δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P =
          (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) + (2 * δ q) * ξ q ω := by
      have hexp : (fun ω' ↦ (δ q + ξ q ω') ^ 2) =
          fun ω' ↦ (δ q ^ 2 + (2 * δ q) * ξ q ω') + ξ q ω' ^ 2 := by funext ω'; ring
      have hint1 : Integrable (fun ω' ↦ δ q ^ 2 + (2 * δ q) * ξ q ω') P :=
        (integrable_const (δ q ^ 2)).add (((hξ q).integrable).const_mul (2 * δ q))
      have hint_eq : ∫ ω', (δ q + ξ q ω') ^ 2 ∂P = δ q ^ 2 + ∫ ω', ξ q ω' ^ 2 ∂P := by
        rw [hexp, integral_add hint1 ((hξ q).memLp 2).integrable_sq,
          integral_add (integrable_const (δ q ^ 2)) (((hξ q).integrable).const_mul (2 * δ q)),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          (hξ q).hasTwoSidedSubGammaMGF.integral_eq_zero, mul_zero, add_zero]
      rw [hint_eq]; ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_add]
  have hscale (f : Ω → ℝ) :
      {ω | ε / 2 ≤ |(d : ℝ)⁻¹ * f ω|} = {ω | (ε * (d : ℝ)) / 2 ≤ |f ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
    rw [inv_mul_eq_div, le_div_iff₀ hd_pos]; constructor <;> intro h <;> linarith
  have hsplit :
      P.real {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
          ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} ≤
        P.real {ω | (ε * (d : ℝ)) / 2 ≤ |∑ q : Fin d, (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P)|} +
          P.real {ω | (ε * (d : ℝ)) / 2 ≤ |∑ q : Fin d, (2 * δ q) * ξ q ω|} := by
    rw [← hscale, ← hscale, show {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
        ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} =
        {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d, (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) +
          (d : ℝ)⁻¹ * ∑ q : Fin d, (2 * δ q) * ξ q ω|} by
      ext ω; simp only [Set.mem_ofPred_eq, hdecomp ω]]
    exact measureReal_abs_add_ge_le_half _ _ ε
  have hsq_bound :
      P.real {ω | (ε * (d : ℝ)) / 2 ≤ |∑ q : Fin d, (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P)|} ≤
        2 * Real.exp (-(ε ^ 2 * (d : ℝ)) /
          (8 * ((m₀ + 1 : ℕ) : ℝ) * (256 * (c : ℝ) ^ 2 + 2 * (c : ℝ) * ε))) := by
    have hdep_sq : IsPermMDependent P m₀ (fun q ω ↦ ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) :=
      hξ_dep.comp (f := fun q x ↦ x ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) fun _ ↦
        (measurable_id.pow_const 2).sub measurable_const
    refine (hdep_sq.measureReal_abs_sum_ge_le_of_subGamma
      (fun q ↦ hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hξ q))
      (t := (ε * (d : ℝ)) / 2) (by positivity)).trans_eq ?_
    congr 2; push_cast
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
      field_simp [hd_pos.ne', hm_pos.ne']; ring
  have hlin_bound :
      P.real {ω | (ε * (d : ℝ)) / 2 ≤ |∑ q : Fin d, (2 * δ q) * ξ q ω|} ≤
        2 * Real.exp (-(ε ^ 2 * (d : ℝ)) / (32 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * M)) := by
    have htail := hξ_dep.measureReal_abs_sum_mul_ge_le hξ (fun q ↦ 2 * δ q)
      (t := (ε * (d : ℝ)) / 2) (by positivity)
    have hsum_w : ∑ q : Fin d, (2 * δ q) ^ 2 = 4 * ∑ q : Fin d, δ q ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]; norm_num
    rw [hsum_w] at htail
    rcases eq_or_ne ((c : ℝ) * ∑ q : Fin d, δ q ^ 2) 0 with hzero | hpos_ne
    · have hvar0 : (((m₀ + 1 : ℕ) : ℝ≥0) * c * ∑ q : Fin d, ‖2 * δ q‖₊ ^ 2) = 0 := by
        ext
        have hsum_nn : ((∑ q : Fin d, ‖2 * δ q‖₊ ^ 2 : ℝ≥0) : ℝ) = 4 * ∑ q : Fin d, δ q ^ 2 := by
          simpa only [NNReal.coe_sum, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
            using hsum_w
        rw [NNReal.coe_mul, NNReal.coe_mul, hsum_nn, NNReal.coe_natCast, NNReal.coe_zero]; nlinarith
      have hsg0 := hξ_dep.hasSubgaussianMGF_sum_mul hξ (fun q ↦ 2 * δ q)
      rw [hvar0] at hsg0
      have hsub : {ω | (ε * (d : ℝ)) / 2 ≤ |∑ q : Fin d, (2 * δ q) * ξ q ω|} ⊆
          {ω | ∑ q : Fin d, (2 * δ q) * ξ q ω ≠ 0} := fun ω hω h0 ↦ by
        rw [Set.mem_ofPred_eq, h0, abs_zero] at hω
        linarith [show 0 < (ε * (d : ℝ)) / 2 by positivity]
      rw [measureReal_def, measure_mono_null hsub
        (ae_iff.mp hsg0.ae_eq_zero_of_hasSubgaussianMGF_zero), ENNReal.toReal_zero]; positivity
    · have hsum_pos : 0 < (c : ℝ) * ∑ q : Fin d, δ q ^ 2 :=
        lt_of_le_of_ne (mul_nonneg c.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Ne.symm hpos_ne)
      have hc_pos : 0 < (c : ℝ) := pos_of_mul_pos_left hsum_pos
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hδ_pos : 0 < ∑ q : Fin d, δ q ^ 2 := pos_of_mul_pos_right hsum_pos c.coe_nonneg
      have hM_pos : 0 < M := pos_of_mul_pos_left (hδ_pos.trans_le hδ) hd_pos.le
      refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      rw [neg_div, neg_div, neg_le_neg_iff,
        show (ε * (d : ℝ) / 2) ^ 2 = ε ^ 2 * (d : ℝ) ^ 2 / 4 by ring, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hδ
        (show 0 ≤ 32 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * (ε ^ 2 * (d : ℝ)) by positivity)
      linarith
  exact hsplit.trans (add_le_add hsq_bound hlin_bound)

/-- **Dimension-free exponential rate corollary**: under the hypotheses of
`IsPermMDependent.measureReal_abs_sum_sq_sub_ge_le`, there exists `r > 0` depending only on
`(m₀, c, M, ε)` such that `P(|d⁻¹ ∑ q, ((δ q + ξ q) ^ 2 - E[(δ q + ξ q) ^ 2])| ≥ ε) ≤ 4 exp(-r d)`.
-/
theorem exists_pos_rate_abs_sum_sq_sub_ge_le (m₀ : ℕ) (c : ℝ≥0) {M ε : ℝ} (hM : 0 ≤ M)
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 1 ≤ d → ∀ {ξ : Fin d → Ω → ℝ}, IsPermMDependent P m₀ ξ →
      (∀ q, HasSubgaussianMGF (ξ q) c P) → ∀ δ : Fin d → ℝ,
      ∑ q : Fin d, δ q ^ 2 ≤ M * (d : ℝ) →
        P.real {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
          ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} ≤
        4 * Real.exp (-r * (d : ℝ)) := by
  let D₁ : ℝ := 8 * ((m₀ + 1 : ℕ) : ℝ) * (256 * (c : ℝ) ^ 2 + 2 * (c : ℝ) * ε)
  let D₂ : ℝ := 32 * ((m₀ + 1 : ℕ) : ℝ) * (c : ℝ) * M
  let D : ℝ := max (max D₁ D₂) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD₁_le : D₁ ≤ D := (le_max_left D₁ D₂).trans (le_max_left _ 1)
  have hD₂_le : D₂ ≤ D := (le_max_right D₁ D₂).trans (le_max_left _ 1)
  refine ⟨ε ^ 2 / D, by positivity, fun {Ω} _ {P} _ {d} hd {ξ} hξ_dep hξ δ hδ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_mono {A : ℝ} (hA_pos : 0 < A) (hA_le : A ≤ D) :
      Real.exp (-(ε ^ 2 * (d : ℝ)) / A) ≤ Real.exp (-(ε ^ 2 / D) * (d : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [show -(ε ^ 2 / D) * (d : ℝ) = -(ε ^ 2 * (d : ℝ)) / D by ring, neg_div, neg_div,
      neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) hA_pos hA_le
  rcases eq_or_ne c 0 with rfl | hc0
  · have hξ0 : ∀ q, ∀ᵐ ω ∂P, ξ q ω = 0 := fun q ↦ (hξ q).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hint_eq (q : Fin d) : ∫ ω', (δ q + ξ q ω') ^ 2 ∂P = δ q ^ 2 := by
      rw [integral_congr_ae ((hξ0 q).mono fun ω hω ↦ show (δ q + ξ q ω) ^ 2 = δ q ^ 2 by simp [hω]),
        integral_const, probReal_univ, one_smul]
    have hzero : P {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
        ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (ae_all_iff.mpr hξ0))
      intro hq; rw [Set.mem_ofPred_eq] at hω
      have hsum0 : ∑ q : Fin d, ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [hq q, add_zero, hint_eq q, sub_self]
      rw [hsum0, mul_zero, abs_zero] at hω; linarith
    rw [measureReal_def, hzero, ENNReal.toReal_zero]; positivity
  · have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hδ0 : ∀ q, δ q = 0 := fun q ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (le_antisymm (by simpa using hδ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) q
          (Finset.mem_univ q))
      have hset : {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
          ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|} =
          {ω | (ε * (d : ℝ)) ≤ |∑ q : Fin d, (ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P)|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hδ0, zero_add, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
        rw [inv_mul_eq_div, le_div_iff₀ hd_pos]
      rw [hset]
      have hdep_sq : IsPermMDependent P m₀ (fun q ω ↦ ξ q ω ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) :=
        hξ_dep.comp (f := fun q x ↦ x ^ 2 - ∫ ω', ξ q ω' ^ 2 ∂P) fun _ ↦
          (measurable_id.pow_const 2).sub measurable_const
      have htail := hdep_sq.measureReal_abs_sum_ge_le_of_subGamma
        (fun q ↦ hasTwoSidedSubGammaMGF_sq_sub_integral_of_hasSubgaussianMGF (hξ q))
        (t := ε * (d : ℝ)) (by positivity)
      have hexp_le :
          Real.exp (-(ε * (d : ℝ)) ^ 2 /
            (2 * ((m₀ + 1 : ℕ) : ℝ) * ((d : ℝ) * ((256 * c ^ 2 : ℝ≥0) : ℝ) +
              ((4 * c : ℝ≥0) : ℝ) * (ε * (d : ℝ))))) ≤
            Real.exp (-(ε ^ 2 / D) * (d : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hden : 2 * ((m₀ + 1 : ℕ) : ℝ) *
            ((d : ℝ) * ((256 * c ^ 2 : ℝ≥0) : ℝ) + ((4 * c : ℝ≥0) : ℝ) * (ε * (d : ℝ))) ≤
              (d : ℝ) * D₁ := by
          dsimp [D₁]; push_cast
          nlinarith [show 0 ≤ ((m₀ + 1 : ℕ) : ℝ) * (d : ℝ) * (256 * (c : ℝ) ^ 2) by positivity,
            show 0 ≤ ((m₀ + 1 : ℕ) : ℝ) * (d : ℝ) * ((c : ℝ) * ε) by positivity]
        have hden_pos : 0 < 2 * ((m₀ + 1 : ℕ) : ℝ) *
            ((d : ℝ) * ((256 * c ^ 2 : ℝ≥0) : ℝ) + ((4 * c : ℝ≥0) : ℝ) * (ε * (d : ℝ))) := by
          push_cast; positivity
        rw [show -(ε ^ 2 / D) * (d : ℝ) = -(ε * (d : ℝ)) ^ 2 / ((d : ℝ) * D) by
            field_simp [hd_pos.ne'], neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos
          (hden.trans (mul_le_mul_of_nonneg_left hD₁_le hd_pos.le))
      have h2 := htail.trans (mul_le_mul_of_nonneg_left hexp_le zero_le_two)
      linarith [Real.exp_pos (-(ε ^ 2 / D) * d)]
    · have hD₂_pos : 0 < D₂ := by dsimp [D₂]; positivity
      calc P.real {ω | ε ≤ |(d : ℝ)⁻¹ * ∑ q : Fin d,
              ((δ q + ξ q ω) ^ 2 - ∫ ω', (δ q + ξ q ω') ^ 2 ∂P)|}
          ≤ 2 * Real.exp (-(ε ^ 2 * (d : ℝ)) / D₁) + 2 * Real.exp (-(ε ^ 2 * (d : ℝ)) / D₂) :=
            hξ_dep.measureReal_abs_sum_sq_sub_ge_le hξ δ hδ hd hε
        _ ≤ 2 * Real.exp (-(ε ^ 2 / D) * (d : ℝ)) + 2 * Real.exp (-(ε ^ 2 / D) * (d : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left (hexp_mono hD₁_pos hD₁_le) zero_le_two)
              (mul_le_mul_of_nonneg_left (hexp_mono hD₂_pos hD₂_le) zero_le_two)
        _ = 4 * Real.exp (-(ε ^ 2 / D) * (d : ℝ)) := by ring

end Concentration

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive nontrivial witness**: on `Fin 2 → Bool` with independent fair Bernoulli coordinates,
the Rademacher projections `X_i(ω) = if ω i then 1 else -1` satisfy `IsMDependent P 0 X`,
`IsPermMDependent P 0 X`, and `∀ i, HasSubgaussianMGF (X i) 1 P`. -/
theorem exists_nontrivial_isMDependent_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 2 → Ω → ℝ),
      IsMDependent P 0 X ∧ IsPermMDependent P 0 X ∧ ∀ i, HasSubgaussianMGF (X i) 1 P := by
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ μ
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ φ (ω i)
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hind : iIndepFun X P :=
    (iIndepFun_pi (μ := fun _ : Fin 2 ↦ μ) (X := fun _ b ↦ b)
      fun _ ↦ measurable_id.aemeasurable).comp (fun _ ↦ φ) fun _ ↦ hφ_meas
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦
    (hφ_meas.comp (measurable_pi_apply i)).aemeasurable
  have hmdep : IsMDependent P 0 X := IsMDependent.of_iIndepFun hind hX_meas
  have hsg : ∀ i, HasSubgaussianMGF (X i) 1 P := fun i ↦ by
    have hae : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1 := .of_forall fun ω ↦ by
      change φ (ω i) ∈ Set.Icc (-1 : ℝ) 1; cases ω i <;> simp [φ]
    have hmean : ∫ ω, X i ω ∂P = 0 := by
      change ∫ ω, φ (ω i) ∂P = 0
      rw [← integral_map (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ) i).map_eq,
        show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
          from rfl, integral_add_measure
            ((integrable_dirac (by simp)).smul_measure (by norm_num))
            ((integrable_dirac (by simp)).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      simp [φ]
    have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hX_meas i) hae hmean
    rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 by ext; push_cast; norm_num] at hsub
  exact ⟨Fin 2 → Bool, inferInstance, inferInstance, P, inferInstance, X, hmdep,
    hmdep.isPermMDependent, hsg⟩

/-- **Separating nontrivial witness (`1`-dependent but not `0`-dependent)**: on `Fin 3 → Bool`
with independent fair Bernoulli coordinates and Rademacher projections
`R i ω = if ω i then 1 else -1`, the moving-sum family `(R 0, R 0 + R 1, R 1 + R 2)` satisfies
`IsMDependent P 1 X` yet fails `IsMDependent P 0 X`. -/
theorem exists_nontrivial_movingSum_isMDependent_one_not_zero_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 3 → Ω → ℝ),
      IsMDependent P 1 X ∧ ¬ IsMDependent P 0 X := by
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure (Fin 3 → Bool) := Measure.pi fun _ : Fin 3 ↦ μ
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ_meas : Measurable φ := measurable_of_countable φ
  let R : Fin 3 → (Fin 3 → Bool) → ℝ := fun i ω ↦ φ (ω i)
  let X : Fin 3 → (Fin 3 → Bool) → ℝ
    | 0, ω => R 0 ω
    | 1, ω => R 0 ω + R 1 ω
    | 2, ω => R 1 ω + R 2 ω
  have hind_coord : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → Bool) ↦ ω i) P :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ μ) (X := fun _ b ↦ b)
      fun _ ↦ measurable_id.aemeasurable
  have h02 : IndepFun (fun ω (i : ({0} : Finset (Fin 3))) ↦ X i.val ω)
      (fun ω (j : ({2} : Finset (Fin 3))) ↦ X j.val ω) P := by
    have hind_blk := hind_coord.indepFun_finset₀ ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
      (by decide) fun i ↦ (measurable_pi_apply i).aemeasurable
    let f₁ : (({0} : Finset (Fin 3)) → Bool) → (({0} : Finset (Fin 3)) → ℝ) :=
      fun g _ ↦ φ (g ⟨0, by decide⟩)
    let f₂ : (({1, 2} : Finset (Fin 3)) → Bool) → (({2} : Finset (Fin 3)) → ℝ) :=
      fun g _ ↦ φ (g ⟨1, by decide⟩) + φ (g ⟨2, by decide⟩)
    have hf₁ : Measurable f₁ := Measurable.of_eval fun _ ↦ hφ_meas.comp (measurable_pi_apply _)
    have hf₂ : Measurable f₂ := Measurable.of_eval fun _ ↦
      (hφ_meas.comp (measurable_pi_apply _)).add (hφ_meas.comp (measurable_pi_apply _))
    exact (hind_blk.comp hf₁ hf₂).congr
      (.of_forall fun ω ↦ funext fun ⟨i, hi⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hi; rfl)
      (.of_forall fun ω ↦ funext fun ⟨j, hj⟩ ↦ by obtain rfl := Finset.mem_singleton.mp hj; rfl)
  have h1 : IsMDependent P 1 X := isMDependent_iff.mpr fun A B hsep ↦ by
    by_cases hA : A = ∅
    · subst hA
      exact (indepFun_const_left (fun _ : (∅ : Finset (Fin 3)) ↦ (0 : ℝ)) _).congr
        (.of_forall fun _ ↦ funext fun i ↦ (Finset.notMem_empty i.val i.property).elim) .rfl
    by_cases hB : B = ∅
    · subst hB
      exact (indepFun_const_right _ (fun _ : (∅ : Finset (Fin 3)) ↦ (0 : ℝ))).congr
        .rfl (.of_forall fun _ ↦ funext fun j ↦ (Finset.notMem_empty j.val j.property).elim)
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.mp hA
    obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp hB
    have hcases : (A = {0} ∧ B = {2}) ∨ (A = {2} ∧ B = {0}) := by
      have hab := hsep a ha b hb
      fin_cases a <;> fin_cases b <;> simp at hab
      · refine Or.inl ⟨Finset.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by
            rwa [Finset.mem_singleton.mp hi]⟩,
          Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ by rwa [Finset.mem_singleton.mp hj]⟩⟩
        · have h := hsep i hi 2 hb; fin_cases i <;> simp at h ⊢
        · have h := hsep 0 ha j hj; fin_cases j <;> simp at h ⊢
      · refine Or.inr ⟨Finset.ext fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ by
            rwa [Finset.mem_singleton.mp hi]⟩,
          Finset.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ by rwa [Finset.mem_singleton.mp hj]⟩⟩
        · have h := hsep i hi 0 hb; fin_cases i <;> simp at h ⊢
        · have h := hsep 2 ha j hj; fin_cases j <;> simp at h ⊢
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h02
    · exact h02.symm
  have hnot0 : ¬ IsMDependent P 0 X := fun h0 ↦ by
    have hmul := (h0.indepFun (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide))
      |>.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({2} : Set ℝ)
        (measurableSet_singleton 1) (measurableSet_singleton 2)
    have hpre0 : X 0 ⁻¹' ({1} : Set ℝ) =
        Set.univ.pi ![({true} : Set Bool), Set.univ, Set.univ] := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      refine ⟨fun hω i ↦ ?_, fun hω ↦ by have h0' : ω 0 = true := hω 0; simp [X, R, φ, h0']⟩
      fin_cases i
      · change ω 0 = true; cases h : ω 0 <;> first | rfl | norm_num [X, R, φ, h] at hω
      · exact Set.mem_univ _
      · exact Set.mem_univ _
    have hpre1 : X 1 ⁻¹' ({2} : Set ℝ) =
        Set.univ.pi ![({true} : Set Bool), ({true} : Set Bool), Set.univ] := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      refine ⟨fun hω i ↦ ?_, fun hω ↦ by
        have h0' : ω 0 = true := hω 0; have h1' : ω 1 = true := hω 1
        norm_num [X, R, φ, h0', h1']⟩
      fin_cases i
      · change ω 0 = true
        cases h0' : ω 0 <;> cases h1' : ω 1 <;> first | rfl | norm_num [X, R, φ, h0', h1'] at hω
      · change ω 1 = true
        cases h0' : ω 0 <;> cases h1' : ω 1 <;> first | rfl | norm_num [X, R, φ, h0', h1'] at hω
      · exact Set.mem_univ _
    have hinter : X 0 ⁻¹' ({1} : Set ℝ) ∩ X 1 ⁻¹' ({2} : Set ℝ) =
        Set.univ.pi ![({true} : Set Bool), ({true} : Set Bool), Set.univ] := by
      rw [hpre0, hpre1]
      refine Set.inter_eq_right.mpr fun ω hω i _ ↦ ?_
      fin_cases i
      · exact hω 0 (Set.mem_univ _)
      · exact Set.mem_univ _
      · exact Set.mem_univ _
    have hμ_true : μ {true} = (1 / 2 : ℝ≥0∞) := by
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac true +
        (1 / 2 : ℝ≥0∞) • Measure.dirac false) {true} = _
      simp [Measure.dirac_apply' _ (measurableSet_singleton true)]
    rw [hinter, hpre0, hpre1, Measure.pi_pi, Measure.pi_pi,
      Fin.prod_univ_three, Fin.prod_univ_three] at hmul
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, measure_univ,
      hμ_true, mul_one] at hmul
    have hreal := congrArg ENNReal.toReal hmul
    norm_num at hreal
  exact ⟨Fin 3 → Bool, inferInstance, inferInstance, P, inferInstance, X, h1, hnot0⟩

/-- **Negative nontrivial witness**: two identical fair Rademacher copies on `Bool` satisfy
`IsMDependent P 1 X` yet fail both `IsMDependent P 0 X` and `IsPermMDependent P 0 X`. -/
theorem exists_nontrivial_not_isPermMDependent_zero_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin 2 → Ω → ℝ),
      IsMDependent P 1 X ∧ ¬ IsMDependent P 0 X ∧ ¬ IsPermMDependent P 0 X := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by simp [P, ENNReal.inv_two_add_inv_two]⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → Bool → ℝ := fun _ b ↦ f b
  have h1 : IsMDependent P 1 X := isMDependent_iff.mpr fun A B hsep ↦ by
    by_cases hA : A.Nonempty
    · obtain ⟨i, hi⟩ := hA
      have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        have := hsep i hi j hj; omega
      subst hB
      rw [show (fun ω (j : (∅ : Finset (Fin 2))) ↦ X j.val ω) = fun _ _ ↦ (0 : ℝ) by
        funext ω j; exact False.elim (Finset.notMem_empty j.val j.property)]
      exact indepFun_const_right _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hA; subst hA
      rw [show (fun ω (i : (∅ : Finset (Fin 2))) ↦ X i.val ω) = fun _ _ ↦ (0 : ℝ) by
        funext ω i; exact False.elim (Finset.notMem_empty i.val i.property)]
      exact indepFun_const_left _ _
  have hnot_perm : ¬ IsPermMDependent P 0 X := by
    rintro ⟨σ, hσ⟩
    have hind : IndepFun (X (σ 0)) (X (σ 1)) P :=
      hσ.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
    have hmul := hind.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hpre : ∀ k : Fin 2, X k ⁻¹' ({1} : Set ℝ) = {true} := fun _ ↦ by
      ext b; cases b <;> norm_num [X, f]
    simp only [hpre, Set.inter_self] at hmul
    have hmeas_true : P {true} = (1 / 2 : ℝ≥0∞) := by
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) {true} = _
      simp [Measure.dirac_apply' _ (measurableSet_singleton true)]
    rw [hmeas_true] at hmul
    have hreal := congrArg ENNReal.toReal hmul; norm_num at hreal
  exact ⟨Bool, inferInstance, inferInstance, P, hP, X, h1,
    fun h0 ↦ hnot_perm h0.isPermMDependent, hnot_perm⟩

end Witnesses

end ProbabilityTheory
