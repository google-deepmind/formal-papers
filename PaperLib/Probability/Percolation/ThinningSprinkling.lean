module

public import PaperLib.Probability.Percolation.CorrelationInequality

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Independence.InfinitePi

/-!
# Thinning, Sprinkling, Monotone Coupling FKG, and Bernoulli Lower-Tail Bounds

Building on `PaperLib.Probability.Percolation.CorrelationInequality`, this module develops the
independent thinning and sprinkling constructions for Bernoulli product measures, positive
correlation (Harris–FKG) on product spaces and monotone couplings, coordinate splitting of monotone
couplings, and Bernoulli lower-tail estimates used in percolation renormalization:

1. **Thinning and sprinkling probabilities on `unitInterval`**: canonical parameters
   `ProbabilityTheory.thinningProb` ($q / p$) and `ProbabilityTheory.sprinklingProb`
   ($(p - q) / (1 - q)$) clamped into $[0, 1]$ with exact algebraic identities on their domains.
2. **Coordinatewise thinning and sprinkling maps**: measurable order-preserving maps
   `ProbabilityTheory.thinningMap` ($(x, y) \mapsto (x \wedge y, x)$) and
   `ProbabilityTheory.sprinklingMap` ($(x, y) \mapsto (x, x \vee y)$) on
   $(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$, together with exact pushforward
   identifications with `ProbabilityTheory.bernoulliMonotoneCoupling`.
3. **Product-space Harris–FKG, monotone coupling FKG, and coordinate splitting**: transport of
   countable Harris–FKG to product spaces `(bernoulliProdMeasure p).prod (bernoulliProdMeasure r)`
   and to `bernoulliMonotoneCoupling q p`, the measure-preserving coordinate splitting equivalence
   `ProbabilityTheory.splitSetCouplingEquiv` along arbitrary $S \subseteq \iota$, and exact
   all-false / all-true finite-set probabilities under `bernoulliHomMeasure`.
4. **Bernoulli lower-tail Chernoff bound**: quadratic multiplicative Chernoff lower-tail bound for
   open-coordinate counts under `bernoulliHomMeasure`, together with a concrete nontrivial witness
   on `Fin 2`.

## Main declarations

- `ProbabilityTheory.thinningProb`, `ProbabilityTheory.sprinklingProb`: thinning and sprinkling
  probabilities on `unitInterval`.
- `ProbabilityTheory.thinningMap`, `ProbabilityTheory.sprinklingMap`: coordinatewise thinning and
  sprinkling maps on `(ι → Bool) × (ι → Bool)`.
- `ProbabilityTheory.map_thinningMap_bernoulliProdMeasure`,
  `ProbabilityTheory.map_thinningMap_bernoulliHomMeasure`,
  `ProbabilityTheory.map_sprinklingMap_bernoulliProdMeasure`,
  `ProbabilityTheory.map_sprinklingMap_bernoulliHomMeasure`: exact pushforward identifications with
  `ProbabilityTheory.bernoulliMonotoneCoupling`.
- `ProbabilityTheory.bernoulliProdMeasure_prod_real_mul_le_inter_of_isUpperSet`,
  `ProbabilityTheory.bernoulliMonotoneCoupling_real_mul_le_inter_of_isUpperSet`: product-space and
  monotone-coupling Harris–FKG inequalities.
- `ProbabilityTheory.splitSetCouplingEquiv`,
  `ProbabilityTheory.measurePreserving_splitSetCouplingEquiv`: coordinate splitting of
  `ProbabilityTheory.bernoulliMonotoneCoupling`.
- `ProbabilityTheory.bernoulliHomMeasure_real_forall_false`,
  `ProbabilityTheory.bernoulliHomMeasure_real_card_true_le_exp`,
  `ProbabilityTheory.exists_nontrivial_thinningSprinkling_witness`: finite-set probabilities,
  lower-tail Chernoff bound, and sharpness witness.

## References

* Sahar Diskin, Lyuben Lichev, Ritvik Ramanan Radhakrishnan, Benny Sudakov, Laury Verhoeven,
  *Anchored isoperimetry in percolation*, arXiv:2610.38941 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal

/-! ### Thinning and sprinkling probabilities on `unitInterval` -/

section ThinningSprinklingProb

/-- Independent thinning probability $q / p \in [0, 1]$ clamped to `unitInterval`, realizing
$\mathrm{Ber}(q)$ by independently retaining each open coordinate of $\mathrm{Ber}(p)$. -/
noncomputable def thinningProb (q p : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((q : ℝ) / (p : ℝ))

/-- Definitional expansion of `thinningProb`. -/
theorem thinningProb_def (q p : unitInterval) :
    thinningProb q p = Set.projIcc 0 1 zero_le_one ((q : ℝ) / (p : ℝ)) := rfl

/-- When $q \le p$ and $p > 0$, the real value of `thinningProb q p` equals $q / p$. -/
theorem coe_thinningProb {q p : unitInterval} (hqp : q ≤ p) (hp : 0 < (p : ℝ)) :
    (thinningProb q p : ℝ) = (q : ℝ) / (p : ℝ) := by
  have hmem : (q : ℝ) / (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg q.property.1 hp.le, (div_le_one hp).mpr hqp⟩
  rw [thinningProb_def, Set.coe_projIcc]
  exact Set.projIcc_of_mem zero_le_one hmem |> congrArg Subtype.val

/-- Multiplicative thinning identity $p \cdot \mathrm{thinningProb}(q, p) = q$ for $q \le p$
with $p > 0$. -/
theorem mul_thinningProb {q p : unitInterval} (hqp : q ≤ p) (hp : 0 < (p : ℝ)) :
    (p : ℝ) * (thinningProb q p : ℝ) = (q : ℝ) := by
  rw [coe_thinningProb hqp hp, mul_div_cancel₀ _ hp.ne']

/-- Complementary thinning probability $1 - \mathrm{thinningProb}(q, p) = (p - q) / p$ for
$q \le p$ with $p > 0$. -/
theorem one_sub_thinningProb {q p : unitInterval} (hqp : q ≤ p) (hp : 0 < (p : ℝ)) :
    1 - (thinningProb q p : ℝ) = ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by
  rw [coe_thinningProb hqp hp, one_sub_div hp.ne']

/-- Thinning to density $0$ always has parameter $0$. -/
@[simp, grind =]
theorem thinningProb_zero_left (p : unitInterval) : thinningProb 0 p = 0 := by
  ext
  simp [thinningProb_def]

/-- Thinning from density $1$ to $q$ has parameter $q$. -/
@[simp, grind =]
theorem thinningProb_one_right (q : unitInterval) : thinningProb q 1 = q := by
  ext
  rw [coe_thinningProb (unitInterval.le_one q) (by simp)]
  simp

/-- Thinning a positive density $p$ to itself requires retention probability $1$. -/
theorem thinningProb_self {p : unitInterval} (hp : 0 < (p : ℝ)) : thinningProb p p = 1 := by
  ext
  rw [coe_thinningProb le_rfl hp, div_self hp.ne']
  rfl

/-- If $0 < q \le p$, then `thinningProb q p` is strictly positive. -/
theorem thinningProb_pos {q p : unitInterval} (hq : 0 < (q : ℝ)) (hqp : q ≤ p) :
    0 < (thinningProb q p : ℝ) := by
  have hp : 0 < (p : ℝ) := lt_of_lt_of_le hq hqp
  rw [coe_thinningProb hqp hp]
  exact div_pos hq hp

/-- Independent sprinkling probability $(p - q) / (1 - q) \in [0, 1]$ clamped to `unitInterval`,
realizing $\mathrm{Ber}(p)$ by taking the coordinatewise union of $\mathrm{Ber}(q)$ with an
independent Bernoulli field. -/
noncomputable def sprinklingProb (q p : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((p : ℝ) - (q : ℝ)) / (1 - (q : ℝ)))

/-- Definitional expansion of `sprinklingProb`. -/
theorem sprinklingProb_def (q p : unitInterval) :
    sprinklingProb q p = Set.projIcc 0 1 zero_le_one (((p : ℝ) - (q : ℝ)) / (1 - (q : ℝ))) := rfl

/-- When $q \le p$ and $q < 1$, the real value of `sprinklingProb q p` equals
$(p - q) / (1 - q)$. -/
theorem coe_sprinklingProb {q p : unitInterval} (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    (sprinklingProb q p : ℝ) = ((p : ℝ) - (q : ℝ)) / (1 - (q : ℝ)) := by
  have h1q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq
  have hmem : ((p : ℝ) - (q : ℝ)) / (1 - (q : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hqp) h1q.le,
      (div_le_one h1q).mpr (sub_le_sub_right p.property.2 (q : ℝ))⟩
  rw [sprinklingProb_def, Set.coe_projIcc]
  exact Set.projIcc_of_mem zero_le_one hmem |> congrArg Subtype.val

/-- Sprinkling identity $q + (1 - q) \cdot \mathrm{sprinklingProb}(q, p) = p$ for $q \le p$
with $q < 1$. -/
theorem add_one_sub_mul_sprinklingProb {q p : unitInterval} (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    (q : ℝ) + (1 - (q : ℝ)) * (sprinklingProb q p : ℝ) = (p : ℝ) := by
  have h1q : (1 - (q : ℝ)) ≠ 0 := (sub_pos.mpr hq).ne'
  rw [coe_sprinklingProb hqp hq, mul_div_cancel₀ _ h1q]
  ring

/-- Complementary sprinkling probability $1 - \mathrm{sprinklingProb}(q, p) = (1 - p) / (1 - q)$
for $q \le p$ with $q < 1$. -/
theorem one_sub_sprinklingProb {q p : unitInterval} (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    1 - (sprinklingProb q p : ℝ) = (1 - (p : ℝ)) / (1 - (q : ℝ)) := by
  have h1q : (1 - (q : ℝ)) ≠ 0 := (sub_pos.mpr hq).ne'
  rw [coe_sprinklingProb hqp hq, one_sub_div h1q]
  ring

/-- Sprinkling a density $p$ to itself requires density $0$. -/
@[simp, grind =]
theorem sprinklingProb_self (p : unitInterval) : sprinklingProb p p = 0 := by
  ext
  simp [sprinklingProb_def]

/-- Sprinkling from density $0$ to $p$ requires density $p$. -/
@[simp, grind =]
theorem sprinklingProb_zero_left (p : unitInterval) : sprinklingProb 0 p = p := by
  ext
  rw [coe_sprinklingProb (unitInterval.nonneg p) (by simp)]
  simp

/-- Sprinkling from $q < 1$ to density $1$ requires sprinkling probability $1$. -/
theorem sprinklingProb_one_right {q : unitInterval} (hq : (q : ℝ) < 1) :
    sprinklingProb q 1 = 1 := by
  ext
  rw [coe_sprinklingProb (unitInterval.le_one q) hq]
  have h1q : (1 - (q : ℝ)) ≠ 0 := (sub_pos.mpr hq).ne'
  simpa using div_self h1q

/-- Whenever $q < p$, the sprinkling probability `sprinklingProb q p` is strictly positive. -/
theorem sprinklingProb_pos {q p : unitInterval} (hqp : q < p) :
    0 < (sprinklingProb q p : ℝ) := by
  have hq : (q : ℝ) < 1 := lt_of_lt_of_le hqp p.property.2
  rw [coe_sprinklingProb hqp.le hq]
  exact div_pos (sub_pos.mpr hqp) (sub_pos.mpr hq)

end ThinningSprinklingProb

/-! ### Coordinatewise thinning and sprinkling maps -/

section ThinningSprinklingMaps

/-- Coordinatewise independent thinning map on
$(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$ sending
$(\omega, \tau)$ to $(\omega \wedge \tau, \omega)$. -/
def thinningMap {ι : Type*} (z : (ι → Bool) × (ι → Bool)) : (ι → Bool) × (ι → Bool) :=
  (fun i ↦ z.1 i && z.2 i, z.1)

/-- Definitional expansion of `thinningMap`. -/
theorem thinningMap_def {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    thinningMap z = (fun i ↦ z.1 i && z.2 i, z.1) := rfl

/-- First component of `thinningMap z`. -/
@[simp, grind =]
theorem thinningMap_fst {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (thinningMap z).1 = fun i ↦ z.1 i && z.2 i := rfl

/-- Second component of `thinningMap z`. -/
@[simp, grind =]
theorem thinningMap_snd {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (thinningMap z).2 = z.1 := rfl

/-- Coordinatewise thinning is measurable with respect to the product $\sigma$-algebra. -/
theorem measurable_thinningMap {ι : Type*} : Measurable (thinningMap (ι := ι)) :=
  (Measurable.of_eval fun i ↦
    (measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).prodMk measurable_fst

/-- Coordinatewise thinning is order-preserving in the product order. -/
theorem thinningMap_mono {ι : Type*} : Monotone (thinningMap (ι := ι)) := by
  intro z z' hzz'
  refine ⟨fun i ↦ ?_, hzz'.1⟩
  have h1 := hzz'.1 i
  have h2 := hzz'.2 i
  cases hz1 : z.1 i <;> cases hz2 : z.2 i <;> cases hz1' : z'.1 i <;> cases hz2' : z'.2 i <;>
    simp_all

/-- The thinned configuration `(thinningMap z).1` is always pointwise dominated by
`(thinningMap z).2`. -/
theorem thinningMap_fst_le_snd {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (thinningMap z).1 ≤ (thinningMap z).2 := by
  intro i
  cases h1 : z.1 i <;> cases h2 : z.2 i <;> simp [h1, h2]

/-- Coordinatewise independent sprinkling map on
$(\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$ sending
$(\omega, \tau)$ to $(\omega, \omega \vee \tau)$. -/
def sprinklingMap {ι : Type*} (z : (ι → Bool) × (ι → Bool)) : (ι → Bool) × (ι → Bool) :=
  (z.1, fun i ↦ z.1 i || z.2 i)

/-- Definitional expansion of `sprinklingMap`. -/
theorem sprinklingMap_def {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    sprinklingMap z = (z.1, fun i ↦ z.1 i || z.2 i) := rfl

/-- First component of `sprinklingMap z`. -/
@[simp, grind =]
theorem sprinklingMap_fst {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (sprinklingMap z).1 = z.1 := rfl

/-- Second component of `sprinklingMap z`. -/
@[simp, grind =]
theorem sprinklingMap_snd {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (sprinklingMap z).2 = fun i ↦ z.1 i || z.2 i := rfl

/-- Coordinatewise sprinkling is measurable with respect to the product $\sigma$-algebra. -/
theorem measurable_sprinklingMap {ι : Type*} : Measurable (sprinklingMap (ι := ι)) :=
  measurable_fst.prodMk (Measurable.of_eval fun i ↦
    (measurable_of_countable (fun b : Bool × Bool ↦ b.1 || b.2)).comp
      (f := fun z : (ι → Bool) × (ι → Bool) ↦ (z.1 i, z.2 i))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))

/-- Coordinatewise sprinkling is order-preserving in the product order. -/
theorem sprinklingMap_mono {ι : Type*} : Monotone (sprinklingMap (ι := ι)) := by
  intro z z' hzz'
  refine ⟨hzz'.1, fun i ↦ ?_⟩
  have h1 := hzz'.1 i
  have h2 := hzz'.2 i
  cases hz1 : z.1 i <;> cases hz2 : z.2 i <;> cases hz1' : z'.1 i <;> cases hz2' : z'.2 i <;>
    simp_all

/-- The base configuration `(sprinklingMap z).1` is always pointwise dominated by the sprinkled
configuration `(sprinklingMap z).2`. -/
theorem sprinklingMap_fst_le_snd {ι : Type*} (z : (ι → Bool) × (ι → Bool)) :
    (sprinklingMap z).1 ≤ (sprinklingMap z).2 := by
  intro i
  cases h1 : z.1 i <;> cases h2 : z.2 i <;> simp [h1, h2]

end ThinningSprinklingMaps

/-! ### Exact pushforward identifications with `bernoulliMonotoneCoupling` -/

section CouplingIdentifications

private def sumConfigEquiv (ι : Type*) : (ι ⊕ ι → Bool) ≃ᵐ (ι → Bool) × (ι → Bool) where
  toFun ω := (fun i ↦ ω (Sum.inl i), fun i ↦ ω (Sum.inr i))
  invFun z := Sum.elim z.1 z.2
  left_inv ω := by ext x; cases x <;> rfl
  right_inv _ := rfl
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i))
  measurable_invFun := Measurable.of_eval fun x ↦ by
    cases x with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd

private lemma sumConfigEquiv_mono {ι : Type*} : Monotone (sumConfigEquiv ι) :=
  fun _ _ h ↦ ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr i)⟩

private lemma map_sumConfigEquiv_infinitePi {ι : Type*} (μ ν : ι → Measure Bool)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] [hν : ∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi (Sum.elim μ ν)).map (sumConfigEquiv ι) =
      (Measure.infinitePi μ).prod (Measure.infinitePi ν) := by
  have hprob : ∀ x : ι ⊕ ι, IsProbabilityMeasure (Sum.elim μ ν x) := fun x ↦ by
    cases x with
    | inl i => exact hμ i
    | inr i => exact hν i
  have hdisj : Disjoint (Set.range (Sum.inl : ι → ι ⊕ ι)) (Set.range (Sum.inr : ι → ι ⊕ ι)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    cases h
  change (Measure.infinitePi (Sum.elim μ ν)).map
      (fun ω ↦ (fun i ↦ ω (Sum.inl i), fun i ↦ ω (Sum.inr i))) =
    (Measure.infinitePi μ).prod (Measure.infinitePi ν)
  rw [TauCeti.Probability.infinitePi_map_pair_comp (Sum.elim μ ν) Sum.inr_injective hdisj,
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective]
  rfl

private lemma measurable_unzipBool {ι : Type*} :
    Measurable (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) :=
  (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private lemma map_pairBool_infinitePi (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun b : Bool ↦ if b then ν else μ)).map
        (fun f : Bool → Bool ↦ (f false, f true)) =
      μ.prod ν := by
  have hprob : ∀ b : Bool, IsProbabilityMeasure (if b then ν else μ) := fun b ↦ by
    cases b <;> infer_instance
  have hm : Measurable (fun f : Bool → Bool ↦ (f false, f true)) :=
    (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun f : Bool → Bool ↦ (f false, f true)) ⁻¹' (s ×ˢ t) =
      ((Finset.univ : Finset Bool) : Set Bool).pi (fun b ↦ if b then t else s) := by
    ext f
    simp [and_comm]
  rw [hpre, Measure.infinitePi_pi _ (fun b _ ↦ by cases b <;> assumption), Fintype.prod_bool]
  simp [mul_comm]

private lemma prod_infinitePi_eq_map_unzipBool {ι : Type*} (μ ν : ι → Measure Bool)
    [hμ : ∀ i, IsProbabilityMeasure (μ i)] [hν : ∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.infinitePi μ).prod (Measure.infinitePi ν) =
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i)).map
        (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) := by
  have hprobSum : ∀ x : ι ⊕ ι, IsProbabilityMeasure (Sum.elim μ ν x) := fun x ↦ by
    cases x with
    | inl i => exact hμ i
    | inr i => exact hν i
  let eProd : (ι × Bool) ≃ (ι ⊕ ι) :=
    { toFun := fun p ↦ if p.2 then Sum.inr p.1 else Sum.inl p.1
      invFun := Sum.elim (fun i ↦ (i, false)) (fun i ↦ (i, true))
      left_inv := fun ⟨i, b⟩ ↦ by cases b <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }
  let μ₂ : ι → Bool → Measure Bool := fun i b ↦ if b then ν i else μ i
  have hprob₂ : ∀ i b, IsProbabilityMeasure (μ₂ i b) := fun i b ↦ by
    cases b <;> dsimp only [μ₂] <;> infer_instance
  have hsum_eq : Measure.infinitePi (Sum.elim μ ν) =
      (Measure.infinitePi fun p : ι × Bool ↦ μ₂ p.1 p.2).map
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eProd) := by
    have hreidx := Measure.infinitePi_map_piCongrLeft (Sum.elim μ ν) eProd
    rw [← hreidx]
    congr 2 with ⟨i, b⟩
    cases b <;> rfl
  have hcurry := Measure.infinitePi_map_curry μ₂
  have hpair_meas : Measurable (fun g : ι → Bool → Bool ↦ fun i ↦ (g i false, g i true)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply false).comp (measurable_pi_apply i)).prodMk
        ((measurable_pi_apply true).comp (measurable_pi_apply i))
  have hpair_eq :
      (Measure.infinitePi fun i ↦ Measure.infinitePi (μ₂ i)).map
          (fun g : ι → Bool → Bool ↦ fun i ↦ (g i false, g i true)) =
        Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
    rw [Measure.infinitePi_map_pi _ (f := fun _ (f : Bool → Bool) ↦ (f false, f true))
      (fun _ ↦ (measurable_pi_apply false).prodMk (measurable_pi_apply true))]
    congr 1
    funext i
    exact map_pairBool_infinitePi (μ i) (ν i)
  rw [← map_sumConfigEquiv_infinitePi μ ν, hsum_eq,
    Measure.map_map (sumConfigEquiv ι).measurable (MeasurableEquiv.measurable _),
    ← hpair_eq, ← hcurry,
    Measure.map_map measurable_unzipBool hpair_meas,
    Measure.map_map (measurable_unzipBool.comp hpair_meas) (MeasurableEquiv.measurable _)]
  congr 1

private lemma ext_measure_bool_prod {μ ν : Measure (Bool × Bool)}
    (h : ∀ a b : Bool, μ {(a, b)} = ν {(a, b)}) : μ = ν := by
  classical
  ext s _
  have hs : s = ⋃ p ∈ s.toFinset, ({p} : Set (Bool × Bool)) := by ext p; simp
  rw [hs, measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
    (fun p _ ↦ measurableSet_singleton p),
    measure_biUnion_finset (fun p _ q _ hpq ↦ Set.disjoint_singleton.mpr hpq)
    (fun p _ ↦ measurableSet_singleton p)]
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ h a b

private lemma bernoulliPairCoupling_true_true (a b : unitInterval) :
    bernoulliPairCoupling a b {(true, true)} = (toNNReal a : ℝ≥0∞) := by
  simp [bernoulliPairCoupling_def]

private lemma bernoulliPairCoupling_false_true (a b : unitInterval) :
    bernoulliPairCoupling a b {(false, true)} = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) := by
  simp [bernoulliPairCoupling_def]

private lemma bernoulliPairCoupling_false_false (a b : unitInterval) :
    bernoulliPairCoupling a b {(false, false)} = (toNNReal (σ b) : ℝ≥0∞) := by
  simp [bernoulliPairCoupling_def]

private lemma map_thinningPair_bernoulliMeasure {p r q : unitInterval}
    (h : (p : ℝ) * (r : ℝ) = (q : ℝ)) :
    ((bernoulliMeasure true false p).prod (bernoulliMeasure true false r)).map
        (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) =
      bernoulliPairCoupling q p := by
  have hm : Measurable (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) := measurable_of_countable _
  have hber_t : ∀ u : unitInterval, bernoulliMeasure true false u {true} = (toNNReal u : ℝ≥0∞) :=
    fun u ↦ bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true) rfl (by simp)
  have hber_f : ∀ u : unitInterval,
      bernoulliMeasure true false u {false} = (toNNReal (σ u) : ℝ≥0∞) :=
    fun u ↦ bernoulliMeasure_apply_of_notMem_of_mem u (measurableSet_singleton false) (by simp) rfl
  refine ext_measure_bool_prod fun a b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton (a, b))]
  cases a <;> cases b
  · have hpre : (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) ⁻¹' {(false, false)} =
        ({false} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_f p, measure_univ, mul_one,
      bernoulliPairCoupling_false_false]
  · have hpre : (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) ⁻¹' {(false, true)} =
        ({true} : Set Bool) ×ˢ ({false} : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_t p, hber_f r, bernoulliPairCoupling_false_true,
      ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_toNNReal, coe_symm_eq,
      ← ENNReal.ofReal_mul p.property.1]
    congr 1
    linarith
  · have hpre : (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) ⁻¹' {(true, false)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, measure_empty, bernoulliPairCoupling_true_false]
  · have hpre : (fun b : Bool × Bool ↦ (b.1 && b.2, b.1)) ⁻¹' {(true, true)} =
        ({true} : Set Bool) ×ˢ ({true} : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_t p, hber_t r, bernoulliPairCoupling_true_true,
      ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
      coe_toNNReal, coe_toNNReal, coe_toNNReal, ← ENNReal.ofReal_mul p.property.1, h]

private lemma map_sprinklingPair_bernoulliMeasure {q s p : unitInterval}
    (h : (q : ℝ) + (1 - (q : ℝ)) * (s : ℝ) = (p : ℝ)) :
    ((bernoulliMeasure true false q).prod (bernoulliMeasure true false s)).map
        (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) =
      bernoulliPairCoupling q p := by
  have hm : Measurable (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) := measurable_of_countable _
  have hber_t : ∀ u : unitInterval, bernoulliMeasure true false u {true} = (toNNReal u : ℝ≥0∞) :=
    fun u ↦ bernoulliMeasure_apply_of_mem_of_notMem u (measurableSet_singleton true) rfl (by simp)
  have hber_f : ∀ u : unitInterval,
      bernoulliMeasure true false u {false} = (toNNReal (σ u) : ℝ≥0∞) :=
    fun u ↦ bernoulliMeasure_apply_of_notMem_of_mem u (measurableSet_singleton false) (by simp) rfl
  refine ext_measure_bool_prod fun a b ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton (a, b))]
  cases a <;> cases b
  · have hpre : (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) ⁻¹' {(false, false)} =
        ({false} : Set Bool) ×ˢ ({false} : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_f q, hber_f s, bernoulliPairCoupling_false_false,
      ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq,
      coe_toNNReal, coe_toNNReal, coe_toNNReal, coe_symm_eq, coe_symm_eq, coe_symm_eq,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr q.property.2)]
    congr 1
    linarith
  · have hpre : (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) ⁻¹' {(false, true)} =
        ({false} : Set Bool) ×ˢ ({true} : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_f q, hber_t s, bernoulliPairCoupling_false_true,
      ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_toNNReal, coe_symm_eq,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr q.property.2)]
    congr 1
    linarith
  · have hpre : (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) ⁻¹' {(true, false)} = ∅ := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, measure_empty, bernoulliPairCoupling_true_false]
  · have hpre : (fun b : Bool × Bool ↦ (b.1, b.1 || b.2)) ⁻¹' {(true, true)} =
        ({true} : Set Bool) ×ˢ (Set.univ : Set Bool) := by
      ext ⟨x, y⟩; cases x <;> cases y <;> simp
    rw [hpre, Measure.prod_prod, hber_t q, measure_univ, mul_one,
      bernoulliPairCoupling_true_true]

/-- **Thinning pushforward identification**: whenever $p_i r_i = q_i$ coordinatewise, pushing the
independent product `bernoulliProdMeasure p × bernoulliProdMeasure r` forward by `thinningMap`
yields `bernoulliMonotoneCoupling q p`. -/
theorem map_thinningMap_bernoulliProdMeasure {ι : Type*} {p r q : ι → unitInterval}
    (h : ∀ i, (p i : ℝ) * (r i : ℝ) = (q i : ℝ)) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).map thinningMap =
      bernoulliMonotoneCoupling q p := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliMonotoneCoupling_def,
    prod_infinitePi_eq_map_unzipBool, Measure.map_map measurable_thinningMap measurable_unzipBool]
  have hcomp :
      thinningMap ∘ (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
        (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) ∘
          (fun z : ι → Bool × Bool ↦ fun i ↦ ((z i).1 && (z i).2, (z i).1)) := rfl
  have hm_pi : Measurable (fun z : ι → Bool × Bool ↦ fun i ↦ ((z i).1 && (z i).2, (z i).1)) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable (fun b : Bool × Bool ↦ (b.1 && b.2, b.1))).comp
        (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map measurable_unzipBool hm_pi,
    Measure.infinitePi_map_pi _ (f := fun _ (b : Bool × Bool) ↦ (b.1 && b.2, b.1))
      (fun _ ↦ measurable_of_countable _)]
  congr 2
  funext i
  exact map_thinningPair_bernoulliMeasure (h i)

/-- **Homogeneous thinning pushforward identification**: for $q \le p$ with $p > 0$, pushing
`(bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι (thinningProb q p))` forward by
`thinningMap` yields `bernoulliMonotoneCoupling (fun _ ↦ q) (fun _ ↦ p)`. -/
theorem map_thinningMap_bernoulliHomMeasure {ι : Type*} {q p : unitInterval}
    (hqp : q ≤ p) (hp : 0 < (p : ℝ)) :
    ((bernoulliHomMeasure ι p).prod (bernoulliHomMeasure ι (thinningProb q p))).map thinningMap =
      bernoulliMonotoneCoupling (fun _ : ι ↦ q) (fun _ : ι ↦ p) :=
  map_thinningMap_bernoulliProdMeasure fun _ ↦ mul_thinningProb hqp hp

/-- **Sprinkling pushforward identification**: whenever $q_i + (1 - q_i) s_i = p_i$ coordinatewise,
pushing the independent product `bernoulliProdMeasure q × bernoulliProdMeasure s` forward by
`sprinklingMap` yields `bernoulliMonotoneCoupling q p`. -/
theorem map_sprinklingMap_bernoulliProdMeasure {ι : Type*} {q s p : ι → unitInterval}
    (h : ∀ i, (q i : ℝ) + (1 - (q i : ℝ)) * (s i : ℝ) = (p i : ℝ)) :
    ((bernoulliProdMeasure q).prod (bernoulliProdMeasure s)).map sprinklingMap =
      bernoulliMonotoneCoupling q p := by
  rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliMonotoneCoupling_def,
    prod_infinitePi_eq_map_unzipBool, Measure.map_map measurable_sprinklingMap measurable_unzipBool]
  have hcomp :
      sprinklingMap ∘ (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
        (fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) ∘
          (fun z : ι → Bool × Bool ↦ fun i ↦ ((z i).1, (z i).1 || (z i).2)) := rfl
  have hm_pi : Measurable (fun z : ι → Bool × Bool ↦ fun i ↦ ((z i).1, (z i).1 || (z i).2)) :=
    Measurable.of_eval fun i ↦
      (measurable_of_countable (fun b : Bool × Bool ↦ (b.1, b.1 || b.2))).comp
        (measurable_pi_apply i)
  rw [hcomp, ← Measure.map_map measurable_unzipBool hm_pi,
    Measure.infinitePi_map_pi _ (f := fun _ (b : Bool × Bool) ↦ (b.1, b.1 || b.2))
      (fun _ ↦ measurable_of_countable _)]
  congr 2
  funext i
  exact map_sprinklingPair_bernoulliMeasure (h i)

/-- **Homogeneous sprinkling pushforward identification**: for $q \le p$ with $q < 1$, pushing
`(bernoulliHomMeasure ι q).prod (bernoulliHomMeasure ι (sprinklingProb q p))` forward by
`sprinklingMap` yields `bernoulliMonotoneCoupling (fun _ ↦ q) (fun _ ↦ p)`. -/
theorem map_sprinklingMap_bernoulliHomMeasure {ι : Type*} {q p : unitInterval}
    (hqp : q ≤ p) (hq : (q : ℝ) < 1) :
    ((bernoulliHomMeasure ι q).prod (bernoulliHomMeasure ι (sprinklingProb q p))).map
        sprinklingMap =
      bernoulliMonotoneCoupling (fun _ : ι ↦ q) (fun _ : ι ↦ p) :=
  map_sprinklingMap_bernoulliProdMeasure fun _ ↦ add_one_sub_mul_sprinklingProb hqp hq

/-- Coordinatewise thinning of `bernoulliProdMeasure p` by an independent `bernoulliProdMeasure r`
has first marginal `bernoulliProdMeasure q` whenever $p_i r_i = q_i$. -/
theorem map_fst_thinningMap_bernoulliProdMeasure {ι : Type*} {p r q : ι → unitInterval}
    (h : ∀ i, (p i : ℝ) * (r i : ℝ) = (q i : ℝ)) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).map
        (fun z ↦ fun i ↦ z.1 i && z.2 i) =
      bernoulliProdMeasure q := by
  have hqp : q ≤ p := fun i ↦ by
    change (q i : ℝ) ≤ (p i : ℝ)
    rw [← h i]
    exact mul_le_of_le_one_right (p i).property.1 (r i).property.2
  have hcomp : (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ z.1 i && z.2 i) =
      Prod.fst ∘ thinningMap := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_thinningMap,
    map_thinningMap_bernoulliProdMeasure h, map_fst_bernoulliMonotoneCoupling hqp]

/-- Coordinatewise sprinkling of `bernoulliProdMeasure q` by an independent `bernoulliProdMeasure s`
has second marginal `bernoulliProdMeasure p` whenever $q_i + (1 - q_i) s_i = p_i$. -/
theorem map_snd_sprinklingMap_bernoulliProdMeasure {ι : Type*} {q s p : ι → unitInterval}
    (h : ∀ i, (q i : ℝ) + (1 - (q i : ℝ)) * (s i : ℝ) = (p i : ℝ)) :
    ((bernoulliProdMeasure q).prod (bernoulliProdMeasure s)).map
        (fun z ↦ fun i ↦ z.1 i || z.2 i) =
      bernoulliProdMeasure p := by
  have hqp : q ≤ p := fun i ↦ by
    change (q i : ℝ) ≤ (p i : ℝ)
    rw [← h i]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (q i).property.2) (s i).property.1)
  have hcomp : (fun z : (ι → Bool) × (ι → Bool) ↦ fun i ↦ z.1 i || z.2 i) =
      Prod.snd ∘ sprinklingMap := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_sprinklingMap,
    map_sprinklingMap_bernoulliProdMeasure h, map_snd_bernoulliMonotoneCoupling hqp]

end CouplingIdentifications

/-! ### Product-space Harris–FKG, monotone-coupling FKG, and coordinate splitting -/

section ProductFKGAndSplitting

/-- **Product-space Harris–FKG inequality** (`ℝ`-valued): over any countable index set $\iota$,
measurable upper-set events $A, B \subseteq (\iota \to \mathrm{Bool}) \times (\iota \to
\mathrm{Bool})$ are positively correlated under
`(bernoulliProdMeasure p).prod (bernoulliProdMeasure r)`. -/
theorem bernoulliProdMeasure_prod_real_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (p r : ι → unitInterval) {A B : Set ((ι → Bool) × (ι → Bool))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAu : IsUpperSet A) (hBu : IsUpperSet B) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).real A *
        ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).real B ≤
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).real (A ∩ B) := by
  have hmap : (bernoulliProdMeasure (Sum.elim p r)).map (sumConfigEquiv ι) =
      (bernoulliProdMeasure p).prod (bernoulliProdMeasure r) := by
    rw [bernoulliProdMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    have helim : (fun x : ι ⊕ ι ↦ bernoulliMeasure true false (Sum.elim p r x)) =
        Sum.elim (fun i ↦ bernoulliMeasure true false (p i))
          (fun i ↦ bernoulliMeasure true false (r i)) := by
      ext x; cases x <;> rfl
    rw [helim, map_sumConfigEquiv_infinitePi]
  have hreal : ∀ S : Set ((ι → Bool) × (ι → Bool)), MeasurableSet S →
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).real S =
        (bernoulliProdMeasure (Sum.elim p r)).real (sumConfigEquiv ι ⁻¹' S) := fun S hS ↦ by
    rw [← hmap, map_measureReal_apply (sumConfigEquiv ι).measurable hS]
  rw [hreal A hA, hreal B hB, hreal (A ∩ B) (hA.inter hB), Set.preimage_inter]
  exact bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (Sum.elim p r)
    (hAu.preimage sumConfigEquiv_mono) (hBu.preimage sumConfigEquiv_mono)
    (hA.preimage (sumConfigEquiv ι).measurable) (hB.preimage (sumConfigEquiv ι).measurable)

/-- **Product-space Harris–FKG inequality** (`ℝ≥0∞`-valued) for measurable upper-set events over a
countable index set. -/
theorem bernoulliProdMeasure_prod_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    (p r : ι → unitInterval) {A B : Set ((ι → Bool) × (ι → Bool))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAu : IsUpperSet A) (hBu : IsUpperSet B) :
    ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)) A *
        ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)) B ≤
      ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)) (A ∩ B) := by
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact bernoulliProdMeasure_prod_real_mul_le_inter_of_isUpperSet p r hA hB hAu hBu

/-- **Monotone-coupling Harris–FKG inequality** (`ℝ`-valued): over any countable index set $\iota$
and ordered parameter profiles $q \le p$, measurable upper-set events
$A, B \subseteq (\iota \to \mathrm{Bool}) \times (\iota \to \mathrm{Bool})$ are positively
correlated under `bernoulliMonotoneCoupling q p`. -/
theorem bernoulliMonotoneCoupling_real_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    {q p : ι → unitInterval} (hqp : q ≤ p) {A B : Set ((ι → Bool) × (ι → Bool))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAu : IsUpperSet A) (hBu : IsUpperSet B) :
    (bernoulliMonotoneCoupling q p).real A * (bernoulliMonotoneCoupling q p).real B ≤
      (bernoulliMonotoneCoupling q p).real (A ∩ B) := by
  classical
  let r : ι → unitInterval := fun i ↦ if (p i : ℝ) = 0 then 0 else thinningProb (q i) (p i)
  have hr : ∀ i, (p i : ℝ) * (r i : ℝ) = (q i : ℝ) := fun i ↦ by
    dsimp only [r]
    by_cases hp0 : (p i : ℝ) = 0
    · have hq0 : (q i : ℝ) = 0 := le_antisymm (hp0 ▸ hqp i) (q i).property.1
      simp [hp0, hq0]
    · have hp_pos : 0 < (p i : ℝ) := lt_of_le_of_ne (p i).property.1 (Ne.symm hp0)
      simp only [hp0, ↓reduceIte]
      exact mul_thinningProb (hqp i) hp_pos
  have hmap := map_thinningMap_bernoulliProdMeasure hr
  have hreal : ∀ S : Set ((ι → Bool) × (ι → Bool)), MeasurableSet S →
      (bernoulliMonotoneCoupling q p).real S =
        ((bernoulliProdMeasure p).prod (bernoulliProdMeasure r)).real (thinningMap ⁻¹' S) :=
    fun S hS ↦ by
      rw [← hmap, map_measureReal_apply measurable_thinningMap hS]
  rw [hreal A hA, hreal B hB, hreal (A ∩ B) (hA.inter hB), Set.preimage_inter]
  exact bernoulliProdMeasure_prod_real_mul_le_inter_of_isUpperSet p r
    (hA.preimage measurable_thinningMap) (hB.preimage measurable_thinningMap)
    (hAu.preimage thinningMap_mono) (hBu.preimage thinningMap_mono)

/-- **Monotone-coupling Harris–FKG inequality** (`ℝ≥0∞`-valued) for measurable upper-set events over
a countable index set. -/
theorem bernoulliMonotoneCoupling_mul_le_inter_of_isUpperSet {ι : Type*} [Countable ι]
    {q p : ι → unitInterval} (hqp : q ≤ p) {A B : Set ((ι → Bool) × (ι → Bool))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAu : IsUpperSet A) (hBu : IsUpperSet B) :
    bernoulliMonotoneCoupling q p A * bernoulliMonotoneCoupling q p B ≤
      bernoulliMonotoneCoupling q p (A ∩ B) := by
  have hprob := isProbabilityMeasure_bernoulliMonotoneCoupling hqp
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _), ENNReal.toReal_mul]
  exact bernoulliMonotoneCoupling_real_mul_le_inter_of_isUpperSet hqp hA hB hAu hBu

/-- Canonical measurable isomorphism splitting coupled configurations on $\iota$ into coupled
restrictions on $S \subseteq \iota$ and its complement $S^c$. -/
noncomputable def splitSetCouplingEquiv {ι : Type*} (S : Set ι) :
    ((ι → Bool) × (ι → Bool)) ≃ᵐ
      ((S → Bool) × (S → Bool)) × (((Sᶜ : Set ι) → Bool) × ((Sᶜ : Set ι) → Bool)) where
  toFun z :=
    (((splitSetMeasurableEquiv S z.1).1, (splitSetMeasurableEquiv S z.2).1),
      ((splitSetMeasurableEquiv S z.1).2, (splitSetMeasurableEquiv S z.2).2))
  invFun w :=
    ((splitSetMeasurableEquiv S).symm (w.1.1, w.2.1),
      (splitSetMeasurableEquiv S).symm (w.1.2, w.2.2))
  left_inv z := Prod.ext ((splitSetMeasurableEquiv S).symm_apply_apply z.1)
    ((splitSetMeasurableEquiv S).symm_apply_apply z.2)
  right_inv w := by
    rcases w with ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩
    ext ⟨i, hi⟩ <;> simp
  measurable_toFun :=
    (((measurable_fst.comp (splitSetMeasurableEquiv S).measurable).comp measurable_fst).prodMk
      ((measurable_fst.comp (splitSetMeasurableEquiv S).measurable).comp measurable_snd)).prodMk
      (((measurable_snd.comp (splitSetMeasurableEquiv S).measurable).comp measurable_fst).prodMk
        ((measurable_snd.comp (splitSetMeasurableEquiv S).measurable).comp measurable_snd))
  measurable_invFun :=
    ((splitSetMeasurableEquiv S).symm.measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((splitSetMeasurableEquiv S).symm.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))

/-- Definitional expansion of `splitSetCouplingEquiv` on coupled configurations. -/
theorem splitSetCouplingEquiv_def {ι : Type*} (S : Set ι) (z : (ι → Bool) × (ι → Bool)) :
    splitSetCouplingEquiv S z =
      (((splitSetMeasurableEquiv S z.1).1, (splitSetMeasurableEquiv S z.2).1),
        ((splitSetMeasurableEquiv S z.1).2, (splitSetMeasurableEquiv S z.2).2)) := rfl

/-- Explicit evaluation of `splitSetCouplingEquiv S` in terms of domain restrictions. -/
@[simp, grind =]
theorem splitSetCouplingEquiv_apply {ι : Type*} (S : Set ι) (z : (ι → Bool) × (ι → Bool)) :
    splitSetCouplingEquiv S z =
      ((S.domRestrict z.1, S.domRestrict z.2),
        ((Sᶜ : Set ι).domRestrict z.1, (Sᶜ : Set ι).domRestrict z.2)) := rfl

/-- Explicit evaluation of `(splitSetCouplingEquiv S).symm` via `splitSetMeasurableEquiv`. -/
@[simp, grind =]
theorem splitSetCouplingEquiv_symm_apply {ι : Type*} (S : Set ι)
    (w : ((S → Bool) × (S → Bool)) × (((Sᶜ : Set ι) → Bool) × ((Sᶜ : Set ι) → Bool))) :
    (splitSetCouplingEquiv S).symm w =
      ((splitSetMeasurableEquiv S).symm (w.1.1, w.2.1),
        (splitSetMeasurableEquiv S).symm (w.1.2, w.2.2)) := rfl

/-- The coordinate-splitting isomorphism `splitSetCouplingEquiv S` is measure-preserving from
`bernoulliMonotoneCoupling q p` onto the product of the restricted monotone couplings on $S$ and
$S^c$. -/
theorem measurePreserving_splitSetCouplingEquiv {ι : Type*} (S : Set ι)
    {q p : ι → unitInterval} (hqp : q ≤ p) :
    MeasurePreserving (splitSetCouplingEquiv S) (bernoulliMonotoneCoupling q p)
      ((bernoulliMonotoneCoupling (q ∘ Subtype.val) (p ∘ Subtype.val)).prod
        (bernoulliMonotoneCoupling (q ∘ Subtype.val) (p ∘ Subtype.val))) := by
  have hprob : ∀ i, IsProbabilityMeasure (bernoulliPairCoupling (q i) (p i)) :=
    fun i ↦ isProbabilityMeasure_bernoulliPairCoupling (hqp i)
  have hprobS : ∀ i : S,
      IsProbabilityMeasure (bernoulliPairCoupling ((q ∘ Subtype.val) i) ((p ∘ Subtype.val) i)) :=
    fun i ↦ hprob i.val
  have hprobSc : ∀ i : (Sᶜ : Set ι),
      IsProbabilityMeasure (bernoulliPairCoupling ((q ∘ Subtype.val) i) ((p ∘ Subtype.val) i)) :=
    fun i ↦ hprob i.val
  refine ⟨(splitSetCouplingEquiv S).measurable, ?_⟩
  rw [bernoulliMonotoneCoupling_def, bernoulliMonotoneCoupling_def, bernoulliMonotoneCoupling_def,
    Measure.map_map (splitSetCouplingEquiv S).measurable measurable_unzipBool]
  let f : (ι → Bool × Bool) → (S → Bool × Bool) × ((Sᶜ : Set ι) → Bool × Bool) :=
    fun z ↦ (S.domRestrict z, (Sᶜ : Set ι).domRestrict z)
  let g : (S → Bool × Bool) × ((Sᶜ : Set ι) → Bool × Bool) →
      ((S → Bool) × (S → Bool)) × (((Sᶜ : Set ι) → Bool) × ((Sᶜ : Set ι) → Bool)) :=
    Prod.map (fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2))
      (fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2))
  have hf : Measurable f := (Set.measurable_restrict S).prodMk (Set.measurable_restrict Sᶜ)
  have hg : Measurable g := measurable_unzipBool.prodMap measurable_unzipBool
  have hcomp : (splitSetCouplingEquiv S ∘
      fun z : ι → Bool × Bool ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) = g ∘ f := rfl
  rw [hcomp, ← Measure.map_map hg hf,
    TauCeti.Probability.infinitePi_map_pair_domRestrict _ disjoint_compl_right,
    Measure.map_prod_map _ _ measurable_unzipBool measurable_unzipBool]
  rfl

/-- Exact real probability that all coordinates in a finite set $F \subseteq \iota$ are closed
(`false`) under `bernoulliHomMeasure ι r`. -/
theorem bernoulliHomMeasure_real_forall_false {ι : Type*} (r : unitInterval) (F : Finset ι) :
    (bernoulliHomMeasure ι r).real {τ | ∀ i ∈ F, τ i = false} = (1 - (r : ℝ)) ^ F.card := by
  have hset : {τ : ι → Bool | ∀ i ∈ F, τ i = false} =
      (F : Set ι).pi (fun _ ↦ ({false} : Set Bool)) := by
    ext τ; simp
  rw [hset, measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton false), ENNReal.toReal_prod]
  have hcoord : ∀ i ∈ F, (bernoulliMeasure true false r {false}).toReal = 1 - (r : ℝ) :=
    fun _ _ ↦ by
      rw [bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton false) (by simp) rfl]
      simp
  rw [Finset.prod_congr rfl hcoord, Finset.prod_const]

/-- Exact real probability that all coordinates in a finite set $F \subseteq \iota$ are open
(`true`) under `bernoulliHomMeasure ι r`. -/
theorem bernoulliHomMeasure_real_forall_true {ι : Type*} (r : unitInterval) (F : Finset ι) :
    (bernoulliHomMeasure ι r).real {τ | ∀ i ∈ F, τ i = true} = (r : ℝ) ^ F.card := by
  have hset : {τ : ι → Bool | ∀ i ∈ F, τ i = true} =
      (F : Set ι).pi (fun _ ↦ ({true} : Set Bool)) := by
    ext τ; simp
  rw [hset, measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton true), ENNReal.toReal_prod]
  have hcoord : ∀ i ∈ F, (bernoulliMeasure true false r {true}).toReal = (r : ℝ) := fun _ _ ↦ by
    rw [bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton true) rfl (by simp)]
    simp
  rw [Finset.prod_congr rfl hcoord, Finset.prod_const]

end ProductFKGAndSplitting

/-! ### Bernoulli lower-tail Chernoff bound -/

section LowerTail

/-- **Bernoulli lower-tail multiplicative Chernoff bound**: for any homogeneous Bernoulli product
measure `bernoulliHomMeasure ι θ`, any finite subset $s \subseteq \iota$, and any $\delta \ge 0$,
$\mathbb{P}_\theta(|\{i \in s \mid \omega_i = \mathrm{true}\}| \le (1 - \delta) |s| \theta) \le
\exp(-|s| \theta \delta^2 / 2)$. -/
theorem bernoulliHomMeasure_real_card_true_le_exp {ι : Type*} (θ : unitInterval) (s : Finset ι)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (bernoulliHomMeasure ι θ).real
        {ω | ((s.filter fun i ↦ ω i = true).card : ℝ) ≤ (1 - δ) * ((s.card : ℝ) * (θ : ℝ))} ≤
      Real.exp (-((s.card : ℝ) * (θ : ℝ)) * δ ^ 2 / 2) := by
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  let X : ι → (ι → Bool) → ℝ := fun i ω ↦ ind (ω i)
  have hIndep : iIndepFun X (bernoulliHomMeasure ι θ) := by
    rw [bernoulliHomMeasure_def]
    simpa [X, Function.comp_def] using
      (iIndepFun_eval_bernoulliProdMeasure (fun _ : ι ↦ θ)).comp
        (fun _ ↦ ind) (fun _ ↦ measurable_of_countable _)
  have hX : ∀ i ∈ s, AEMeasurable (X i) (bernoulliHomMeasure ι θ) := fun i _ ↦
    ((measurable_of_countable ind).comp (measurable_pi_apply i)).aemeasurable
  have h01 : ∀ i ∈ s, ∀ᵐ ω ∂bernoulliHomMeasure ι θ, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦
    ae_of_all _ fun ω ↦ by cases h : ω i <;> simp [X, ind, h]
  have hint : ∀ i : ι, (bernoulliHomMeasure ι θ)[X i] = (θ : ℝ) := fun i ↦ by
    have hmap : (bernoulliHomMeasure ι θ).map (fun ω : ι → Bool ↦ ω i) =
        bernoulliMeasure true false θ := map_eval_bernoulliProdMeasure (fun _ ↦ θ) i
    calc
      (bernoulliHomMeasure ι θ)[X i]
        = ∫ b, ind b ∂((bernoulliHomMeasure ι θ).map (fun ω : ι → Bool ↦ ω i)) := by
          dsimp only [X]
          exact (integral_map (measurable_pi_apply i).aemeasurable
            (measurable_of_countable ind).stronglyMeasurable.aestronglyMeasurable).symm
      _ = ∫ b, ind b ∂bernoulliMeasure true false θ := by rw [hmap]
      _ = (θ : ℝ) := by rw [integral_bernoulliMeasure]; simp [ind]
  have hsum_int : (∑ i ∈ s, (bernoulliHomMeasure ι θ)[X i]) = (s.card : ℝ) * (θ : ℝ) := by
    simp [hint]
  have hsum_eq : ∀ ω : ι → Bool,
      (∑ i ∈ s, X i ω) = ((s.filter fun i ↦ ω i = true).card : ℝ) := fun ω ↦ by
    simp [X, ind, Finset.sum_boole]
  have hchernoff := hIndep.measureReal_sum_le_one_sub_mul_le_exp hX h01 hδ
  simpa only [hsum_eq, hsum_int] using hchernoff

end LowerTail

/-! ### Nontrivial sharpness witness on `Fin 2` -/

section NonVacuityWitnesses

/-- Concrete nontrivial witness on `Fin 2`: for densities $q = 1/4 < p = 1/2$, the thinning and
sprinkling probabilities evaluate exactly to $1/2$ and $1/3$, and the measurable increasing events
$\{z \mid z.1(0) = \mathrm{true}\}$ and $\{z \mid z.2(0) = \mathrm{true}\}$ exhibit strict positive
correlation under `bernoulliMonotoneCoupling`. -/
theorem exists_nontrivial_thinningSprinkling_witness :
    ∃ (q p : unitInterval) (A B : Set ((Fin 2 → Bool) × (Fin 2 → Bool))),
      q < p ∧
      (thinningProb q p : ℝ) = 1 / 2 ∧
      (sprinklingProb q p : ℝ) = 1 / 3 ∧
      MeasurableSet A ∧ MeasurableSet B ∧ IsUpperSet A ∧ IsUpperSet B ∧
      (bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)).real A *
          (bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)).real B <
        (bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)).real (A ∩ B) := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A : Set ((Fin 2 → Bool) × (Fin 2 → Bool)) := {z | z.1 0 = true}
  let B : Set ((Fin 2 → Bool) × (Fin 2 → Bool)) := {z | z.2 0 = true}
  have hqp : q < p := by
    change (q : ℝ) < (p : ℝ)
    norm_num [q, p]
  have hp : 0 < (p : ℝ) := by norm_num [p]
  have hq : (q : ℝ) < 1 := by norm_num [q]
  have hq_le_p : (fun _ : Fin 2 ↦ q) ≤ (fun _ : Fin 2 ↦ p) := fun _ ↦ hqp.le
  have hmeas0 : MeasurableSet {ω : Fin 2 → Bool | ω 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hA_meas : MeasurableSet A := hmeas0.preimage measurable_fst
  have hB_meas : MeasurableSet B := hmeas0.preimage measurable_snd
  refine ⟨q, p, A, B, hqp, ?_, ?_, hA_meas, hB_meas, ?_, ?_, ?_⟩
  · rw [coe_thinningProb hqp.le hp]; norm_num [q, p]
  · rw [coe_sprinklingProb hqp.le hq]; norm_num [q, p]
  · intro z z' hle hz
    exact Bool.eq_true_of_true_le (hz ▸ hle.1 0)
  · intro z z' hle hz
    exact Bool.eq_true_of_true_le (hz ▸ hle.2 0)
  · have hA_eq :
        (bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)).real A = 1 / 4 := by
      have hpre : A = Prod.fst ⁻¹' {ω : Fin 2 → Bool | ω 0 = true} := rfl
      rw [hpre, ← map_measureReal_apply measurable_fst hmeas0,
        map_fst_bernoulliMonotoneCoupling hq_le_p, bernoulliProdMeasure_real_eval_true]
    have hB_eq :
        (bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)).real B = 1 / 2 := by
      have hpre : B = Prod.snd ⁻¹' {ω : Fin 2 → Bool | ω 0 = true} := rfl
      rw [hpre, ← map_measureReal_apply measurable_snd hmeas0,
        map_snd_bernoulliMonotoneCoupling hq_le_p, bernoulliProdMeasure_real_eval_true]
    have hAB_ae : (A ∩ B : Set ((Fin 2 → Bool) × (Fin 2 → Bool))) =ᵐ[
        bernoulliMonotoneCoupling (fun _ : Fin 2 ↦ q) (fun _ : Fin 2 ↦ p)] A := by
      filter_upwards [ae_le_bernoulliMonotoneCoupling hq_le_p] with z hz
      exact ⟨fun h ↦ h.1, fun h1 ↦ ⟨h1, Bool.eq_true_of_true_le (h1 ▸ hz 0)⟩⟩
    rw [measureReal_congr hAB_ae, hA_eq, hB_eq]
    norm_num

end NonVacuityWitnesses

end ProbabilityTheory
