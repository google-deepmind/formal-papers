module

public import PaperLib.Probability.Independence.PositiveAssociation
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Moments
import TauCeti.Data.Finset.Powerset

/-!
# Negative Association, Negative Orthant Inequalities, and Multivariate Hypergeometric Laws

This module develops the Joag-Dev–Proschan (1983) theory of negatively associated random families
(`ProbabilityTheory.IsNegAssociated`), negative orthant sub-multiplicativity for upper and lower
events, negative association and marginal orthant bounds for multivariate hypergeometric laws
(`TauCeti.Probability.multivariateHypergeometricMeasure`), and non-degenerate witnesses.

## Main declarations

* `ProbabilityTheory.IsNegAssociated`, `ProbabilityTheory.isNegAssociated_iff`,
  `ProbabilityTheory.IsNegAssociated.covariance_comp_disjoint_nonpos`,
  `ProbabilityTheory.IsNegAssociated.covariance_comp_nonpos`,
  `ProbabilityTheory.IsNegAssociated.covariance_nonpos`,
  `ProbabilityTheory.IsNegAssociated.variance_finsetSum_le_sum_variance`.
* `ProbabilityTheory.IsNegAssociated.comp_disjoint_monotone`,
  `ProbabilityTheory.IsNegAssociated.comp_disjoint_antitone`,
  `Sum.instPreorderElim`, `Sum.instMeasurableSpaceElim`,
  `ProbabilityTheory.IsNegAssociated.prod`,
  `ProbabilityTheory.IndepFun.isNegAssociated_sumElim`,
  `ProbabilityTheory.iIndepFun.isNegAssociated`.
* `ProbabilityTheory.IsNegAssociated.measureReal_iInter_upperSet_le_prod`,
  `ProbabilityTheory.IsNegAssociated.measureReal_iInter_lowerSet_le_prod`,
  `ProbabilityTheory.IsNegAssociated.measureReal_iInter_ge_le_prod`,
  `ProbabilityTheory.IsNegAssociated.measureReal_iInter_gt_le_prod`,
  `ProbabilityTheory.IsNegAssociated.measureReal_iInter_le_le_prod`,
  `ProbabilityTheory.IsNegAssociated.measureReal_iInter_lt_le_prod`.
* `ProbabilityTheory.isNegAssociated_multivariateHypergeometricMeasure`,
  `ProbabilityTheory.isNegAssociated_cast_multivariateHypergeometricMeasure`,
  `multivariateHypergeometricMeasure_real_iInter_le_le_prod_hypergeometricMeasure`,
  `multivariateHypergeometricMeasure_real_iInter_lt_le_prod_hypergeometricMeasure`,
  `multivariateHypergeometricMeasure_real_iInter_ge_le_prod_hypergeometricMeasure`,
  `multivariateHypergeometricMeasure_real_iInter_gt_le_prod_hypergeometricMeasure`,
  `ProbabilityTheory.exists_isNegAssociated`,
  `ProbabilityTheory.exists_not_isNegAssociated`.

## References

* Partha S. Dey, Jaya M. Manthripragada, *Limit Theorems for the Complete Feedback Card Guessing
  Game*, arXiv:2610.17479 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Negatively associated random families, pairwise covariance, and variance subadditivity -/

section NegativeAssociationCore

variable {Ω ι : Type*} {α : ι → Type*} [MeasurableSpace Ω] [∀ i, Preorder (α i)]
  [∀ i, MeasurableSpace (α i)]

/-- An indexed family `X : ∀ i, Ω → α i` of preordered random elements is **negatively associated**
under `P` (in the sense of Joag-Dev and Proschan) if for all disjoint finite index subsets
`A, B : Finset ι` and all coordinatewise nondecreasing measurable functions
`f : ((i : A) → α i.1) → ℝ` and `g : ((i : B) → α i.1) → ℝ` with square-integrable compositions,
their covariance is nonpositive. -/
def IsNegAssociated (X : ∀ i, Ω → α i) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ ⦃A B : Finset ι⦄, Disjoint A B →
    ∀ ⦃f : ((i : A) → α i.val) → ℝ⦄ ⦃g : ((i : B) → α i.val) → ℝ⦄,
      Monotone f → Monotone g → Measurable f → Measurable g →
      MemLp (fun ω ↦ f (fun i ↦ X i.val ω)) 2 P →
      MemLp (fun ω ↦ g (fun i ↦ X i.val ω)) 2 P →
      cov[fun ω ↦ f (fun i ↦ X i.val ω), fun ω ↦ g (fun i ↦ X i.val ω); P] ≤ 0

/-- Definitional equality for `ProbabilityTheory.IsNegAssociated`. -/
theorem isNegAssociated_def (X : ∀ i, Ω → α i) (P : Measure Ω) :
    IsNegAssociated X P =
      ∀ ⦃A B : Finset ι⦄, Disjoint A B →
        ∀ ⦃f : ((i : A) → α i.val) → ℝ⦄ ⦃g : ((i : B) → α i.val) → ℝ⦄,
          Monotone f → Monotone g → Measurable f → Measurable g →
          MemLp (fun ω ↦ f (fun i ↦ X i.val ω)) 2 P →
          MemLp (fun ω ↦ g (fun i ↦ X i.val ω)) 2 P →
          cov[fun ω ↦ f (fun i ↦ X i.val ω), fun ω ↦ g (fun i ↦ X i.val ω); P] ≤ 0 := by rfl

/-- Characterization of `ProbabilityTheory.IsNegAssociated`. -/
@[grind =]
theorem isNegAssociated_iff {X : ∀ i, Ω → α i} {P : Measure Ω} :
    IsNegAssociated X P ↔
      ∀ ⦃A B : Finset ι⦄, Disjoint A B →
        ∀ ⦃f : ((i : A) → α i.val) → ℝ⦄ ⦃g : ((i : B) → α i.val) → ℝ⦄,
          Monotone f → Monotone g → Measurable f → Measurable g →
          MemLp (fun ω ↦ f (fun i ↦ X i.val ω)) 2 P →
          MemLp (fun ω ↦ g (fun i ↦ X i.val ω)) 2 P →
          cov[fun ω ↦ f (fun i ↦ X i.val ω), fun ω ↦ g (fun i ↦ X i.val ω); P] ≤ 0 := by rfl

/-- Elimination rule for `ProbabilityTheory.IsNegAssociated` on disjoint finite index subsets. -/
theorem IsNegAssociated.covariance_comp_disjoint_nonpos {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) {A B : Finset ι} (hAB : Disjoint A B)
    {f : ((i : A) → α i.val) → ℝ} {g : ((i : B) → α i.val) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp (fun ω ↦ f (fun i ↦ X i.val ω)) 2 P)
    (hg2 : MemLp (fun ω ↦ g (fun i ↦ X i.val ω)) 2 P) :
    cov[fun ω ↦ f (fun i ↦ X i.val ω), fun ω ↦ g (fun i ↦ X i.val ω); P] ≤ 0 :=
  hX hAB hf hg hfm hgm hf2 hg2

/-- Distinct coordinates `i ≠ j` of a negatively associated family composed with monotone
measurable scalar test functions `f : α i → ℝ` and `g : α j → ℝ` have nonpositive covariance. -/
theorem IsNegAssociated.covariance_comp_nonpos {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) {i j : ι} (hij : i ≠ j)
    {f : α i → ℝ} {g : α j → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf2 : MemLp (fun ω ↦ f (X i ω)) 2 P) (hg2 : MemLp (fun ω ↦ g (X j ω)) 2 P) :
    cov[fun ω ↦ f (X i ω), fun ω ↦ g (X j ω); P] ≤ 0 := by
  let ui : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  let vj : ({j} : Finset ι) := ⟨j, Finset.mem_singleton_self j⟩
  exact hX.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton.mpr hij)
    (f := fun x ↦ f (x ui)) (g := fun y ↦ g (y vj))
    (fun _ _ hxy ↦ hf (hxy ui)) (fun _ _ hxy ↦ hg (hxy vj))
    (hfm.comp (measurable_pi_apply ui)) (hgm.comp (measurable_pi_apply vj)) hf2 hg2

end NegativeAssociationCore

section RealNegativeAssociationCore

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Distinct square-integrable coordinates `X i, X j ∈ L^2(P)` (`i ≠ j`) of a real-valued
negatively associated family satisfy `cov[X i, X j; P] ≤ 0` . -/
theorem IsNegAssociated.covariance_nonpos {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsNegAssociated X P) {i j : ι} (hij : i ≠ j)
    (hi : MemLp (X i) 2 P) (hj : MemLp (X j) 2 P) :
    cov[X i, X j; P] ≤ 0 :=
  hX.covariance_comp_nonpos hij monotone_id monotone_id measurable_id measurable_id hi hj

/-- **Variance subadditivity for negatively associated families**: on a finite measure space
`(Ω, P)` , for any `s : Finset ι` with `X i ∈ L^2(P)` (`i ∈ s`),
`Var[∑ i ∈ s, X i; P] ≤ ∑ i ∈ s, Var[X i; P]` . -/
theorem IsNegAssociated.variance_finsetSum_le_sum_variance {P : Measure Ω} [IsFiniteMeasure P]
    {X : ι → Ω → ℝ} (hX : IsNegAssociated X P) {s : Finset ι} (h2 : ∀ i ∈ s, MemLp (X i) 2 P) :
    Var[fun ω ↦ ∑ i ∈ s, X i ω; P] ≤ ∑ i ∈ s, Var[X i; P] := by
  classical
  rw [variance_fun_sum' h2]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.add_sum_erase s _ hi, covariance_self (h2 i hi).aemeasurable]
  linarith [Finset.sum_nonpos fun j hj ↦ hX.covariance_nonpos (Finset.ne_of_mem_erase hj).symm
    (h2 i hi) (h2 j (Finset.mem_of_mem_erase hj))]

end RealNegativeAssociationCore

/-! ### Closure properties (Joag-Dev and Proschan 1983) -/

section ClosureProperties

variable {Ω Ω' ι κ : Type*} {α : ι → Type*} {β : κ → Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ k, Preorder (β k)] [∀ k, MeasurableSpace (β k)]

/-- Every family of preordered random elements is negatively associated under the zero measure. -/
@[simp]
theorem isNegAssociated_zero_measure (X : ∀ i, Ω → α i) :
    IsNegAssociated X (0 : Measure Ω) := fun _ _ _ _ _ _ _ _ _ _ _ ↦ by simp

/-- Injective reindexing preserves negative association. -/
theorem IsNegAssociated.reindex {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) {σ : κ → ι} (hσ : Injective σ) :
    IsNegAssociated (fun k ↦ X (σ k)) P := by
  classical
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  let emb : κ ↪ ι := ⟨σ, hσ⟩
  let uS (S : Finset κ) (k : S) : S.map emb := ⟨σ k.val, Finset.mem_map_of_mem emb k.property⟩
  exact hX ((Finset.disjoint_map emb).mpr hAB)
    (hf.comp fun _ _ hxy k ↦ hxy (uS A k)) (hg.comp fun _ _ hxy k ↦ hxy (uS B k))
    (hfm.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (uS A k)))
    (hgm.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (uS B k))) hf2 hg2

/-- Negative association is preserved under coordinatewise `P` -almost everywhere equality. -/
theorem IsNegAssociated.congr {X Y : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) (hXY : ∀ i, X i =ᵐ[P] Y i) : IsNegAssociated Y P := by
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  have hf_ae : (fun ω ↦ f (fun i ↦ X i.val ω)) =ᵐ[P] fun ω ↦ f (fun i ↦ Y i.val ω) :=
    (ae_all_iff.mpr fun i : A ↦ hXY i.val).mono fun _ hω ↦ congrArg f (funext hω)
  have hg_ae : (fun ω ↦ g (fun j ↦ X j.val ω)) =ᵐ[P] fun ω ↦ g (fun j ↦ Y j.val ω) :=
    (ae_all_iff.mpr fun j : B ↦ hXY j.val).mono fun _ hω ↦ congrArg g (funext hω)
  have hcov : cov[fun ω ↦ f (fun i ↦ X i.val ω), fun ω ↦ g (fun j ↦ X j.val ω); P] =
      cov[fun ω ↦ f (fun i ↦ Y i.val ω), fun ω ↦ g (fun j ↦ Y j.val ω); P] := by
    refine integral_congr_ae ?_; filter_upwards [hf_ae, hg_ae] with _ hωf hωg
    rw [hωf, hωg, integral_congr_ae hf_ae, integral_congr_ae hg_ae]
  rw [← hcov]
  exact hX hAB hf hg hfm hgm (hf2.ae_eq hf_ae.symm) (hg2.ae_eq hg_ae.symm)

/-- Coordinatewise `P` -almost everywhere equal families have equivalent negative association. -/
theorem isNegAssociated_congr {X Y : ∀ i, Ω → α i} {P : Measure Ω} (hXY : ∀ i, X i =ᵐ[P] Y i) :
    IsNegAssociated X P ↔ IsNegAssociated Y P :=
  ⟨fun h ↦ h.congr hXY, fun h ↦ h.congr fun i ↦ (hXY i).symm⟩

/-- Negative association transfers across equality of finite-dimensional marginal pushforward laws
of almost everywhere measurable families. -/
theorem IsNegAssociated.of_map_eq {X : ∀ i, Ω → α i} {Y : ∀ i, Ω' → α i}
    {P : Measure Ω} {P' : Measure Ω'} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P')
    (h_map : ∀ S : Finset ι,
      Measure.map (fun ω (i : S) ↦ X i.val ω) P = Measure.map (fun ω' (i : S) ↦ Y i.val ω') P') :
    IsNegAssociated Y P' := by
  classical
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  let U : Finset ι := A ∪ B
  have hΦX : AEMeasurable (fun ω (u : U) ↦ X u.val ω) P :=
      aemeasurable_pi_iff.mpr fun u ↦ hX_meas u.val
  have hΦY : AEMeasurable (fun ω' (u : U) ↦ Y u.val ω') P' :=
    aemeasurable_pi_iff.mpr fun u ↦ hY_meas u.val
  let rA : ((u : U) → α u.val) → ((i : A) → α i.val) :=
      fun z i ↦ z ⟨i.val, Finset.mem_union_left B i.property⟩
  let rB : ((u : U) → α u.val) → ((j : B) → α j.val) :=
      fun z j ↦ z ⟨j.val, Finset.mem_union_right A j.property⟩
  have hrA : Measurable rA := measurable_pi_iff.mpr fun i ↦
    measurable_pi_apply (⟨i.val, Finset.mem_union_left B i.property⟩ : U)
  have hrB : Measurable rB := measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (⟨j.val, Finset.mem_union_right A j.property⟩ : U)
  have hfX2 := (memLp_map_measure_iff (hfm.comp hrA).aestronglyMeasurable hΦX).mp
    ((h_map U).symm ▸ (memLp_map_measure_iff (hfm.comp hrA).aestronglyMeasurable hΦY).mpr hf2)
  have hgX2 := (memLp_map_measure_iff (hgm.comp hrB).aestronglyMeasurable hΦX).mp
    ((h_map U).symm ▸ (memLp_map_measure_iff (hgm.comp hrB).aestronglyMeasurable hΦY).mpr hg2)
  have h_cov := hX hAB hf hg hfm hgm hfX2 hgX2
  change cov[fun ω ↦ (f ∘ rA) (fun u ↦ X u.val ω), fun ω ↦ (g ∘ rB) (fun u ↦ X u.val ω); P] ≤
      0 at h_cov
  rwa [← covariance_map_fun (hfm.comp hrA).aestronglyMeasurable
      (hgm.comp hrB).aestronglyMeasurable hΦX,
    h_map U, covariance_map_fun (hfm.comp hrA).aestronglyMeasurable
      (hgm.comp hrB).aestronglyMeasurable hΦY] at h_cov

/-- Equivalence of negative association under identical finite-dimensional marginal pushforward
laws. -/
theorem isNegAssociated_iff_of_map_eq {X : ∀ i, Ω → α i} {Y : ∀ i, Ω' → α i}
    {P : Measure Ω} {P' : Measure Ω'}
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ i, AEMeasurable (Y i) P')
    (h_map : ∀ S : Finset ι,
      Measure.map (fun ω (i : S) ↦ X i.val ω) P = Measure.map (fun ω' (i : S) ↦ Y i.val ω') P') :
    IsNegAssociated X P ↔ IsNegAssociated Y P' :=
  ⟨fun h ↦ h.of_map_eq hX_meas hY_meas h_map,
    fun h ↦ h.of_map_eq hY_meas hX_meas fun S ↦ (h_map S).symm⟩

/-- **Disjoint block monotone aggregation (Joag-Dev and Proschan)**: applying coordinatewise
nondecreasing measurable maps `h k : ((i : S k) → α i.1) → β k` on pairwise disjoint finite blocks
`S : κ → Finset ι` preserves negative association. -/
theorem IsNegAssociated.comp_disjoint_monotone {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) {S : κ → Finset ι} (hS : Pairwise (Disjoint on S))
    (h : ∀ k, ((i : S k) → α i.val) → β k)
    (hh_mono : ∀ k, Monotone (h k)) (hh_meas : ∀ k, Measurable (h k)) :
    IsNegAssociated (fun k ω ↦ h k (fun i ↦ X i.val ω)) P := by
  classical
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  have hAB' : Disjoint (A.biUnion S) (B.biUnion S) := by
    rw [Finset.disjoint_biUnion_left]; intro a ha
    rw [Finset.disjoint_biUnion_right]; intro b hb
    exact hS fun hab ↦ Finset.disjoint_left.mp hAB ha (hab ▸ hb)
  let inS (T : Finset κ) (t : T) (i : S t.val) : T.biUnion S :=
    ⟨i.val, Finset.mem_biUnion.mpr ⟨t.val, t.property, i.property⟩⟩
  exact hX hAB'
    (hf.comp fun _ _ hxy a ↦ hh_mono a.val fun i ↦ hxy (inS A a i))
    (hg.comp fun _ _ hxy b ↦ hh_mono b.val fun i ↦ hxy (inS B b i))
    (hfm.comp (measurable_pi_iff.mpr fun a ↦
      (hh_meas a.val).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (inS A a i))))
    (hgm.comp (measurable_pi_iff.mpr fun b ↦
      (hh_meas b.val).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (inS B b i))))
    hf2 hg2

private lemma IsNegAssociated.toDual {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) :
    IsNegAssociated (α := fun i ↦ (α i)ᵒᵈ) (fun i ω ↦ OrderDual.toDual (X i ω)) P := by
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  have hcov := hX hAB (f := fun x ↦ -f (fun i ↦ OrderDual.toDual (x i)))
    (g := fun y ↦ -g (fun j ↦ OrderDual.toDual (y j)))
    (fun _ _ hxy ↦ neg_le_neg (hf fun i ↦ hxy i)) (fun _ _ hxy ↦ neg_le_neg (hg fun j ↦ hxy j))
    hfm.neg hgm.neg hf2.neg hg2.neg
  change cov[-(fun ω ↦ f (fun i ↦ OrderDual.toDual (X i.val ω))),
      -(fun ω ↦ g (fun j ↦ OrderDual.toDual (X j.val ω))); P] ≤ 0 at hcov
  rwa [covariance_neg_left, covariance_neg_right, neg_neg] at hcov

/-- **Disjoint block antitone aggregation**: applying coordinatewise nonincreasing measurable maps
`h k : ((i : S k) → α i.1) → β k` on pairwise disjoint finite blocks `S : κ → Finset ι` preserves
negative association. -/
theorem IsNegAssociated.comp_disjoint_antitone {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) {S : κ → Finset ι} (hS : Pairwise (Disjoint on S))
    (h : ∀ k, ((i : S k) → α i.val) → β k)
    (hh_anti : ∀ k, Antitone (h k)) (hh_meas : ∀ k, Measurable (h k)) :
    IsNegAssociated (fun k ω ↦ h k (fun i ↦ X i.val ω)) P :=
  hX.toDual.comp_disjoint_monotone hS (fun k x ↦ h k (fun i ↦ OrderDual.ofDual (x i)))
    (fun k _ _ hxy ↦ hh_anti k fun i ↦ hxy i) hh_meas

/-- Postcomposing each coordinate `X i` with a monotone measurable map `φ i : α i → γ i` preserves
negative association. -/
theorem IsNegAssociated.comp_monotone_coord {γ : ι → Type*} [∀ i, Preorder (γ i)]
    [∀ i, MeasurableSpace (γ i)] {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) (φ : ∀ i, α i → γ i)
    (hφ_mono : ∀ i, Monotone (φ i)) (hφ_meas : ∀ i, Measurable (φ i)) :
    IsNegAssociated (fun i ω ↦ φ i (X i ω)) P := by
  classical
  let pt (i : ι) : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
  exact hX.comp_disjoint_monotone (S := fun i ↦ {i})
    (fun _ _ hij ↦ Finset.disjoint_singleton.mpr hij) (fun i x ↦ φ i (x (pt i)))
    (fun i _ _ hxy ↦ hφ_mono i (hxy (pt i)))
    (fun i ↦ (hφ_meas i).comp (measurable_pi_apply (pt i)))

/-- Postcomposing each coordinate `X i` with an antitone measurable map `φ i : α i → γ i` preserves
negative association. -/
theorem IsNegAssociated.comp_antitone_coord {γ : ι → Type*} [∀ i, Preorder (γ i)]
    [∀ i, MeasurableSpace (γ i)] {X : ∀ i, Ω → α i} {P : Measure Ω}
    (hX : IsNegAssociated X P) (φ : ∀ i, α i → γ i)
    (hφ_anti : ∀ i, Antitone (φ i)) (hφ_meas : ∀ i, Measurable (φ i)) :
    IsNegAssociated (fun i ω ↦ φ i (X i ω)) P :=
  hX.toDual.comp_monotone_coord (fun i x ↦ φ i (OrderDual.ofDual x))
    (fun i _ _ hxy ↦ hφ_anti i hxy) hφ_meas

/-- Negative association is invariant under reindexing by an equivalence `e : κ ≃ ι` . -/
theorem _root_.Equiv.isNegAssociated_iff (e : κ ≃ ι) {X : ∀ i, Ω → α i} {P : Measure Ω} :
    IsNegAssociated (fun k ↦ X (e k)) P ↔ IsNegAssociated X P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e.injective⟩
  have hc {i j : ι} (hij : i = j) :
      Monotone (fun x : α i ↦ cast (congrArg α hij) x) ∧
        Measurable (fun x : α i ↦ cast (congrArg α hij) x) ∧
        ∀ ω, cast (congrArg α hij) (X i ω) = X j ω := by
    subst hij; exact ⟨monotone_id, measurable_id, fun _ ↦ rfl⟩
  exact ((h.reindex e.symm.injective).comp_monotone_coord
    (fun i x ↦ cast (congrArg α (e.apply_symm_apply i)) x)
    (fun i ↦ (hc (e.apply_symm_apply i)).1) (fun i ↦ (hc (e.apply_symm_apply i)).2.1)).congr
    fun i ↦ Eventually.of_forall (hc (e.apply_symm_apply i)).2.2

end ClosureProperties

section RealClosureProperties

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Sums over pairwise disjoint finite index subsets preserve negative association of real-valued
random families. -/
theorem IsNegAssociated.finsetSum_disjoint {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsNegAssociated X P) {S : κ → Finset ι} (hS : Pairwise (Disjoint on S)) :
    IsNegAssociated (fun k ω ↦ ∑ i ∈ S k, X i ω) P :=
  (hX.comp_disjoint_monotone hS (fun k (x : (i : S k) → ℝ) ↦ ∑ i : S k, x i)
    (fun _ _ _ hxy ↦ Finset.sum_le_sum fun i _ ↦ hxy i)
    (fun _ ↦ Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)).congr
    fun k ↦ Eventually.of_forall fun ω ↦ Finset.sum_attach (S k) (fun i ↦ X i ω)

/-- Coordinatewise negation preserves negative association. -/
theorem IsNegAssociated.neg {X : ι → Ω → ℝ} {P : Measure Ω} (hX : IsNegAssociated X P) :
    IsNegAssociated (fun i ω ↦ -X i ω) P :=
  hX.comp_antitone_coord (fun _ x ↦ -x) (fun _ _ _ hxy ↦ neg_le_neg hxy) (fun _ ↦ measurable_id.neg)

/-- Coordinatewise negation equivalence for `ProbabilityTheory.IsNegAssociated` . -/
theorem isNegAssociated_neg_iff {X : ι → Ω → ℝ} {P : Measure Ω} :
    IsNegAssociated (fun i ω ↦ -X i ω) P ↔ IsNegAssociated X P :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- Right translation by deterministic constants preserves negative association. -/
theorem IsNegAssociated.add_const {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsNegAssociated X P) (c : ι → ℝ) : IsNegAssociated (fun i ω ↦ X i ω + c i) P :=
  hX.comp_monotone_coord (fun i x ↦ x + c i)
    (fun i _ _ hxy ↦ add_le_add_left hxy (c i)) (fun i ↦ measurable_id.add_const (c i))

/-- Coordinatewise scaling by nonnegative constants preserves negative association. -/
theorem IsNegAssociated.const_mul_of_nonneg {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsNegAssociated X P) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsNegAssociated (fun i ω ↦ c i * X i ω) P :=
  hX.comp_monotone_coord (fun i x ↦ c i * x)
    (fun i _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (hc i)) (fun i ↦ measurable_id.const_mul (c i))

/-- Scaling all coordinates by any uniform real constant `c` preserves negative association. -/
theorem IsNegAssociated.const_mul {X : ι → Ω → ℝ} {P : Measure Ω}
    (hX : IsNegAssociated X P) (c : ℝ) : IsNegAssociated (fun i ω ↦ c * X i ω) P := by
  rcases le_total 0 c with hc | hc
  · exact hX.const_mul_of_nonneg fun _ ↦ hc
  · convert hX.neg.const_mul_of_nonneg (fun _ : ι ↦ neg_nonneg.mpr hc) using 1; ext; ring

end RealClosureProperties

/-! ### Product total covariance and independent-union closure for negative association -/

section ProductAndIndependence

universe uα

variable {Ω Ω₁ Ω₂ ι κ : Type*} {α : ι → Type uα} {β : κ → Type uα}
  [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  [∀ i, Preorder (α i)] [∀ i, MeasurableSpace (α i)]
  [∀ k, Preorder (β k)] [∀ k, MeasurableSpace (β k)]

private def clampNatNA (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma continuous_clampNatNA (n : ℕ) : Continuous (clampNatNA n) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma monotone_clampNatNA (n : ℕ) : Monotone (clampNatNA n) :=
  monotone_const.max (monotone_const.min monotone_id)

private lemma abs_clampNatNA_le_nat (n : ℕ) (x : ℝ) : |clampNatNA n x| ≤ n := by
  dsimp [clampNatNA]; rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

private lemma abs_clampNatNA_le_abs (n : ℕ) (x : ℝ) : |clampNatNA n x| ≤ |x| := by
  dsimp [clampNatNA]; rw [abs_le]; have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨(le_min (by linarith [abs_nonneg x]) (neg_abs_le x)).trans (le_max_right _ _),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ x).trans (le_abs_self x))⟩

private lemma tendsto_clampNatNA (x : ℝ) : Tendsto (fun n : ℕ ↦ clampNatNA n x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ ?_
  have h : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hn)
  dsimp [clampNatNA]
  rw [min_eq_right ((le_abs_self x).trans h), max_eq_right (by linarith [neg_abs_le x])]

private lemma memLp_clampNatNA {μ : Measure Ω} {F : Ω → ℝ} (hF : MemLp F 2 μ) (n : ℕ) :
    MemLp (fun ω ↦ clampNatNA n (F ω)) 2 μ :=
  hF.mono ((continuous_clampNatNA n).comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_clampNatNA_le_abs n (F ω))

private lemma tendsto_covariance_clampNatNA {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) :
    Tendsto (fun n : ℕ ↦ cov[fun ω ↦ clampNatNA n (F ω), fun ω ↦ clampNatNA n (G ω); μ])
      atTop (𝓝 cov[F, G; μ]) := by
  have h1 {H : Ω → ℝ} (hH : Integrable H μ) :
      Tendsto (fun n : ℕ ↦ ∫ ω, clampNatNA n (H ω) ∂μ) atTop (𝓝 (∫ ω, H ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |H ω|)
      (fun n ↦ (continuous_clampNatNA n).comp_aestronglyMeasurable hH.aestronglyMeasurable) hH.norm
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_clampNatNA_le_abs n (H ω))
      (Eventually.of_forall fun ω ↦ tendsto_clampNatNA (H ω))
  have hFG : Tendsto (fun n : ℕ ↦ ∫ ω, clampNatNA n (F ω) * clampNatNA n (G ω) ∂μ)
      atTop (𝓝 (∫ ω, F ω * G ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |F ω| * |G ω|)
      (fun n ↦ (memLp_clampNatNA hF n).aestronglyMeasurable.mul
        (memLp_clampNatNA hG n).aestronglyMeasurable)
      (hF.norm.integrable_mul hG.norm)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_clampNatNA_le_abs n (F ω)) (abs_clampNatNA_le_abs n (G ω))
          (abs_nonneg _) (abs_nonneg _))
      (Eventually.of_forall fun ω ↦ (tendsto_clampNatNA (F ω)).mul (tendsto_clampNatNA (G ω)))
  rw [covariance_eq_sub hF hG]
  exact (hFG.sub ((h1 (hF.integrable one_le_two)).mul (h1 (hG.integrable one_le_two)))).congr
    fun n ↦ (covariance_eq_sub (memLp_clampNatNA hF n) (memLp_clampNatNA hG n)).symm

private lemma covariance_prod_nonpos_of_isNegAssociated_of_bdd {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ∀ i, Ω₁ → α i} {Y : ∀ k, Ω₂ → β k}
    (hX : IsNegAssociated X μ) (hY : IsNegAssociated Y ν)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hY_meas : ∀ k, Measurable (Y k))
    {A₁ A₂ : Finset ι} {B₁ B₂ : Finset κ} (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂)
    {f : ((i : A₁) → α i.val) × ((k : B₁) → β k.val) → ℝ}
    {g : ((i : A₂) → α i.val) × ((k : B₂) → β k.val) → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hfm : Measurable f) (hgm : Measurable g)
    {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (hg_bdd : ∀ z, |g z| ≤ M) :
    cov[fun p : Ω₁ × Ω₂ ↦ f (fun i ↦ X i.val p.1, fun k ↦ Y k.val p.2),
        fun p : Ω₁ × Ω₂ ↦ g (fun i ↦ X i.val p.1, fun k ↦ Y k.val p.2); μ.prod ν] ≤ 0 := by
  let ΦX₁ : Ω₁ → (i : A₁) → α i.val := fun ω₁ i ↦ X i.val ω₁
  let ΦX₂ : Ω₁ → (i : A₂) → α i.val := fun ω₁ i ↦ X i.val ω₁
  let ΦY₁ : Ω₂ → (k : B₁) → β k.val := fun ω₂ k ↦ Y k.val ω₂
  let ΦY₂ : Ω₂ → (k : B₂) → β k.val := fun ω₂ k ↦ Y k.val ω₂
  have hΦY₁ : Measurable ΦY₁ := measurable_pi_iff.mpr fun k : B₁ ↦ hY_meas k.val
  have hΦY₂ : Measurable ΦY₂ := measurable_pi_iff.mpr fun k : B₂ ↦ hY_meas k.val
  have hΦ₁ : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (ΦX₁ p.1, ΦY₁ p.2)) (μ.prod ν) :=
    ((aemeasurable_pi_iff.mpr fun i : A₁ ↦ hX_meas i.val).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk
      (hΦY₁.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hΦ₂ : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ (ΦX₂ p.1, ΦY₂ p.2)) (μ.prod ν) :=
    ((aemeasurable_pi_iff.mpr fun i : A₂ ↦ hX_meas i.val).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk
      (hΦY₂.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h_sec₁ (x) : MemLp (fun ω₂ ↦ f (x, ΦY₁ ω₂)) 2 ν :=
    MemLp.of_bound (hfm.comp (measurable_const.prodMk hΦY₁)).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
  have h_sec₂ (x) : MemLp (fun ω₂ ↦ g (x, ΦY₂ ω₂)) 2 ν :=
    MemLp.of_bound (hgm.comp (measurable_const.prodMk hΦY₂)).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bdd _)
  have hF2 : MemLp (fun p : Ω₁ × Ω₂ ↦ f (ΦX₁ p.1, ΦY₁ p.2)) 2 (μ.prod ν) :=
    MemLp.of_bound (hfm.comp_aemeasurable hΦ₁).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
  have hG2 : MemLp (fun p : Ω₁ × Ω₂ ↦ g (ΦX₂ p.1, ΦY₂ p.2)) 2 (μ.prod ν) :=
    MemLp.of_bound (hgm.comp_aemeasurable hΦ₂).aestronglyMeasurable M
      (Eventually.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hg_bdd _)
  rw [covariance_prod_eq_add hF2 hG2]
  have h_t1 : ∫ ω₁, cov[fun ω₂ ↦ f (ΦX₁ ω₁, ΦY₁ ω₂), fun ω₂ ↦ g (ΦX₂ ω₁, ΦY₂ ω₂); ν] ∂μ ≤ 0 := by
    have hnn : 0 ≤ ∫ ω₁,
        -cov[fun ω₂ ↦ f (ΦX₁ ω₁, ΦY₁ ω₂), fun ω₂ ↦ g (ΦX₂ ω₁, ΦY₂ ω₂); ν] ∂μ :=
      integral_nonneg fun ω₁ ↦ neg_nonneg.mpr <|
        hY.covariance_comp_disjoint_nonpos hB
          (f := fun y ↦ f (ΦX₁ ω₁, y)) (g := fun y ↦ g (ΦX₂ ω₁, y))
          (fun _ _ hy ↦ hf ⟨le_rfl, hy⟩) (fun _ _ hy ↦ hg ⟨le_rfl, hy⟩)
          (hfm.comp (measurable_const.prodMk measurable_id))
          (hgm.comp (measurable_const.prodMk measurable_id))
          (h_sec₁ (ΦX₁ ω₁)) (h_sec₂ (ΦX₂ ω₁))
    rw [integral_neg] at hnn; linarith
  have h_t2 : cov[fun ω₁ ↦ ∫ ω₂, f (ΦX₁ ω₁, ΦY₁ ω₂) ∂ν,
      fun ω₁ ↦ ∫ ω₂, g (ΦX₂ ω₁, ΦY₂ ω₂) ∂ν; μ] ≤ 0 :=
    hX.covariance_comp_disjoint_nonpos hA
      (f := fun x ↦ ∫ ω₂, f (x, ΦY₁ ω₂) ∂ν) (g := fun x ↦ ∫ ω₂, g (x, ΦY₂ ω₂) ∂ν)
      (fun x₁ x₂ hx ↦ integral_mono ((h_sec₁ x₁).integrable one_le_two)
        ((h_sec₁ x₂).integrable one_le_two) fun _ ↦ hf ⟨hx, le_rfl⟩)
      (fun x₁ x₂ hx ↦ integral_mono ((h_sec₂ x₁).integrable one_le_two)
        ((h_sec₂ x₂).integrable one_le_two) fun _ ↦ hg ⟨hx, le_rfl⟩)
      ((hfm.comp (measurable_fst.prodMk
        (hΦY₁.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      ((hgm.comp (measurable_fst.prodMk
        (hΦY₂.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      (memLp_two_integral_prod_left hF2) (memLp_two_integral_prod_left hG2)
  exact add_nonpos h_t1 h_t2

/-- Coordinatewise `Preorder` on a `Sum.elim` family of preordered types. -/
instance _root_.Sum.instPreorderElim {ι₁ ι₂ : Type*} (γ₁ : ι₁ → Type uα) (γ₂ : ι₂ → Type uα)
    [h₁ : ∀ i, Preorder (γ₁ i)] [h₂ : ∀ k, Preorder (γ₂ k)] :
    ∀ s : ι₁ ⊕ ι₂, Preorder (Sum.elim γ₁ γ₂ s) :=
  Sum.rec h₁ h₂

/-- Coordinatewise `MeasurableSpace` on a `Sum.elim` family of measurable spaces. -/
instance _root_.Sum.instMeasurableSpaceElim {ι₁ ι₂ : Type*} (γ₁ : ι₁ → Type uα) (γ₂ : ι₂ → Type uα)
    [h₁ : ∀ i, MeasurableSpace (γ₁ i)] [h₂ : ∀ k, MeasurableSpace (γ₂ k)] :
    ∀ s : ι₁ ⊕ ι₂, MeasurableSpace (Sum.elim γ₁ γ₂ s) :=
  Sum.rec h₁ h₂

private def sumGlue (A : Finset (ι ⊕ κ)) :
    ((i : A.preimage Sum.inl Sum.inl_injective.injOn) → α i.val) ×
    ((k : A.preimage Sum.inr Sum.inr_injective.injOn) → β k.val) →
    ((u : A) → Sum.elim α β u.val) :=
  fun z u ↦ match u with
    | ⟨Sum.inl i, hu⟩ => z.1 ⟨i, Finset.mem_preimage.mpr hu⟩
    | ⟨Sum.inr k, hu⟩ => z.2 ⟨k, Finset.mem_preimage.mpr hu⟩

omit [∀ i, MeasurableSpace (α i)] [∀ k, MeasurableSpace (β k)] in
private lemma monotone_sumGlue (A : Finset (ι ⊕ κ)) : Monotone (sumGlue (α := α) (β := β) A) := by
  rintro z₁ z₂ hz ⟨i | k, hu⟩
  · exact hz.1 ⟨i, Finset.mem_preimage.mpr hu⟩
  · exact hz.2 ⟨k, Finset.mem_preimage.mpr hu⟩

omit [∀ i, Preorder (α i)] [∀ k, Preorder (β k)] in
private lemma measurable_sumGlue (A : Finset (ι ⊕ κ)) :
    Measurable (sumGlue (α := α) (β := β) A) := by
  refine measurable_pi_iff.mpr ?_
  rintro ⟨i | k, hu⟩
  · exact (measurable_pi_apply (⟨i, Finset.mem_preimage.mpr hu⟩ :
      A.preimage Sum.inl Sum.inl_injective.injOn)).comp measurable_fst
  · exact (measurable_pi_apply (⟨k, Finset.mem_preimage.mpr hu⟩ :
      A.preimage Sum.inr Sum.inr_injective.injOn)).comp measurable_snd

/-- **Product-space closure of negative association**: lifting negatively associated almost
everywhere measurable families `X` on `(Ω₁, μ)` and `Y` on `(Ω₂, ν)` to `Ω₁ × Ω₂` yields a
negatively associated family on `(Ω₁ × Ω₂, μ.prod ν)` . -/
theorem IsNegAssociated.prod {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : ∀ i, Ω₁ → α i} {Y : ∀ k, Ω₂ → β k}
    (hX : IsNegAssociated X μ) (hY : IsNegAssociated Y ν)
    (hX_meas : ∀ i, AEMeasurable (X i) μ) (hY_meas : ∀ k, AEMeasurable (Y k) ν) :
    IsNegAssociated (α := Sum.elim α β)
      (Sum.rec (fun i (p : Ω₁ × Ω₂) ↦ X i p.1) (fun k (p : Ω₁ × Ω₂) ↦ Y k p.2))
      (μ.prod ν) := by
  classical
  let Ym : ∀ k, Ω₂ → β k := fun k ↦ (hY_meas k).mk (Y k)
  suffices h_prod : IsNegAssociated (α := Sum.elim α β)
      (Sum.rec (fun i (p : Ω₁ × Ω₂) ↦ X i p.1) (fun k (p : Ω₁ × Ω₂) ↦ Ym k p.2)) (μ.prod ν) by
    refine h_prod.congr ?_; rintro (i | k)
    · exact Eventually.of_forall fun _ ↦ rfl
    · exact Measure.quasiMeasurePreserving_snd.ae_eq_comp (hY_meas k).ae_eq_mk.symm
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  have hA : Disjoint (A.preimage Sum.inl Sum.inl_injective.injOn)
      (B.preimage Sum.inl Sum.inl_injective.injOn) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Finset.disjoint_left.mp hAB (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
  have hB : Disjoint (A.preimage Sum.inr Sum.inr_injective.injOn)
      (B.preimage Sum.inr Sum.inr_injective.injOn) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      Finset.disjoint_left.mp hAB (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
  have h_eq (S : Finset (ι ⊕ κ)) (p : Ω₁ × Ω₂) :
      sumGlue S (fun i ↦ X i.val p.1, fun k ↦ Ym k.val p.2) =
        fun u : S ↦ Sum.rec (fun i (q : Ω₁ × Ω₂) ↦ X i q.1)
          (fun k (q : Ω₁ × Ω₂) ↦ Ym k q.2) u.val p := by
    ext u; rcases u with ⟨i | k, hu⟩ <;> rfl
  simp_rw [← h_eq A] at hf2 ⊢; simp_rw [← h_eq B] at hg2 ⊢
  exact le_of_tendsto (tendsto_covariance_clampNatNA hf2 hg2)
    (Eventually.of_forall fun n ↦ covariance_prod_nonpos_of_isNegAssociated_of_bdd
      hX (hY.congr fun k ↦ (hY_meas k).ae_eq_mk) hX_meas (fun k ↦ (hY_meas k).measurable_mk) hA hB
      ((monotone_clampNatNA n).comp (hf.comp (monotone_sumGlue A)))
      ((monotone_clampNatNA n).comp (hg.comp (monotone_sumGlue B)))
      ((continuous_clampNatNA n).measurable.comp (hfm.comp (measurable_sumGlue A)))
      ((continuous_clampNatNA n).measurable.comp (hgm.comp (measurable_sumGlue B)))
      (fun z ↦ abs_clampNatNA_le_nat n (f (sumGlue A z)))
      (fun z ↦ abs_clampNatNA_le_nat n (g (sumGlue B z))))

/-- **Independent-union closure of negative association**: if negatively associated almost
everywhere measurable families `X : ∀ i, Ω → α i` and `Y : ∀ k, Ω → β k` on `(Ω, P)` are
independent as processes, then their disjoint union on `ι ⊕ κ` is negatively associated under
`P` . -/
theorem IndepFun.isNegAssociated_sumElim {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ i, Ω → α i} {Y : ∀ k, Ω → β k}
    (h_indep : IndepFun (fun ω i ↦ X i ω) (fun ω k ↦ Y k ω) P)
    (hX : IsNegAssociated X P) (hY : IsNegAssociated Y P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hY_meas : ∀ k, AEMeasurable (Y k) P) :
    IsNegAssociated (α := Sum.elim α β) (Sum.rec X Y) P := by
  classical
  intro A B hAB f g hf hg hfm hgm hf2 hg2
  let S₁ : Finset ι := (A ∪ B).preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset κ := (A ∪ B).preimage Sum.inr Sum.inr_injective.injOn
  let Φ₁ : Ω → (u : S₁) → α u.val := fun ω u ↦ X u.val ω
  let Φ₂ : Ω → (v : S₂) → β v.val := fun ω v ↦ Y v.val ω
  have hΦ₁ : AEMeasurable Φ₁ P := aemeasurable_pi_iff.mpr fun u : S₁ ↦ hX_meas u.val
  have hΦ₂ : AEMeasurable Φ₂ P := aemeasurable_pi_iff.mpr fun v : S₂ ↦ hY_meas v.val
  let μ₁ := P.map Φ₁; let μ₂ := P.map Φ₂
  have : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hΦ₁ .univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hΦ₂ .univ, Set.preimage_univ, measure_univ]⟩
  have h_mp : P.map (fun ω ↦ (Φ₁ ω, Φ₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hΦ₁ hΦ₂).mp <|
      h_indep.comp (measurable_pi_iff.mpr fun u : S₁ ↦ measurable_pi_apply u.val)
        (measurable_pi_iff.mpr fun v : S₂ ↦ measurable_pi_apply v.val)
  have hX₁ : IsNegAssociated (fun (u : S₁) (x : (v : S₁) → α v.val) ↦ x u) μ₁ :=
    (hX.reindex Subtype.val_injective).of_map_eq
      (fun u ↦ (measurable_pi_apply u).comp_aemeasurable hΦ₁)
      (fun u ↦ (measurable_pi_apply u).aemeasurable) fun T ↦
        ((measurable_pi_iff.mpr fun t : T ↦
          measurable_pi_apply t.val).aemeasurable.map_map_of_aemeasurable hΦ₁).symm
  have hY₂ : IsNegAssociated (fun (v : S₂) (y : (w : S₂) → β w.val) ↦ y v) μ₂ :=
    (hY.reindex Subtype.val_injective).of_map_eq
      (fun v ↦ (measurable_pi_apply v).comp_aemeasurable hΦ₂)
      (fun v ↦ (measurable_pi_apply v).aemeasurable) fun T ↦
        ((measurable_pi_iff.mpr fun t : T ↦
          measurable_pi_apply t.val).aemeasurable.map_map_of_aemeasurable hΦ₂).symm
  let Zprod : ∀ s : S₁ ⊕ S₂, (((u : S₁) → α u.val) × ((v : S₂) → β v.val)) →
      Sum.elim (fun u : S₁ ↦ α u.val) (fun v : S₂ ↦ β v.val) s :=
    Sum.rec (fun u p ↦ p.1 u) (fun v p ↦ p.2 v)
  let ZP : ∀ s : S₁ ⊕ S₂, Ω → Sum.elim (fun u : S₁ ↦ α u.val) (fun v : S₂ ↦ β v.val) s :=
    Sum.rec (fun u ↦ X u.val) (fun v ↦ Y v.val)
  have hZP : IsNegAssociated ZP P := by
    refine (hX₁.prod hY₂ (fun u ↦ (measurable_pi_apply u).aemeasurable)
      (fun v ↦ (measurable_pi_apply v).aemeasurable)).of_map_eq
      (Sum.rec (fun u ↦ ((measurable_pi_apply u).comp measurable_fst).aemeasurable)
        (fun v ↦ ((measurable_pi_apply v).comp measurable_snd).aemeasurable))
      (Sum.rec (fun u ↦ hX_meas u.val) (fun v ↦ hY_meas v.val)) fun T ↦ ?_
    have hr : Measurable (fun p (t : T) ↦ Zprod t.val p) := measurable_pi_iff.mpr <| by
      rintro ⟨u | v, _⟩
      · exact (measurable_pi_apply u).comp measurable_fst
      · exact (measurable_pi_apply v).comp measurable_snd
    rw [← h_mp, hr.aemeasurable.map_map_of_aemeasurable (hΦ₁.prodMk hΦ₂)]
    congr 1; ext ω t; rcases t with ⟨u | v, _⟩ <;> rfl
  let emb : ↥(A ∪ B) ↪ S₁ ⊕ S₂ :=
    ⟨fun ⟨x, hx⟩ ↦ match x with
      | Sum.inl i => Sum.inl ⟨i, Finset.mem_preimage.mpr hx⟩
      | Sum.inr k => Sum.inr ⟨k, Finset.mem_preimage.mpr hx⟩,
     by rintro ⟨i₁ | k₁, _⟩ ⟨i₂ | k₂, _⟩ h <;> first | contradiction |
       (injection h with hs; injection hs with h'; subst h'; rfl)⟩
  have hZU : IsNegAssociated (α := fun u : ↥(A ∪ B) ↦ Sum.elim α β u.val)
      (fun u ↦ Sum.rec X Y u.val) P := by
    refine ((hZP.reindex emb.injective).comp_monotone_coord
      (fun u x ↦ cast (by rcases u with ⟨i | k, _⟩ <;> rfl) x)
      (fun u _ _ h ↦ by rcases u with ⟨i | k, _⟩ <;> exact h)
      (fun u ↦ by rcases u with ⟨i | k, _⟩ <;> exact measurable_id)).congr fun u ↦
      Eventually.of_forall fun _ ↦ by rcases u with ⟨i | k, _⟩ <;> rfl
  let inU (S : Finset (ι ⊕ κ)) (hS : S ⊆ A ∪ B) : ↥S ↪ ↥(A ∪ B) :=
    ⟨fun u ↦ ⟨u.val, hS u.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have h_disj : Disjoint (A.attach.map (inU A Finset.subset_union_left))
      (B.attach.map (inU B Finset.subset_union_right)) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨u, _, rfl⟩; rcases Finset.mem_map.mp h₂ with ⟨v, _, hv⟩
    exact Finset.disjoint_left.mp hAB u.property ((Subtype.mk.inj hv : v.val = u.val) ▸ v.property)
  exact hZU h_disj
    (hf.comp fun _ _ h u ↦ h ⟨inU A Finset.subset_union_left u,
      Finset.mem_map_of_mem _ (Finset.mem_attach A u)⟩)
    (hg.comp fun _ _ h v ↦ h ⟨inU B Finset.subset_union_right v,
      Finset.mem_map_of_mem _ (Finset.mem_attach B v)⟩)
    (hfm.comp (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply _))
    (hgm.comp (measurable_pi_iff.mpr fun v ↦ measurable_pi_apply _)) hf2 hg2

/-- Every family indexed by a subsingleton type `ι` on a probability space `(Ω, P)` is negatively
associated. -/
theorem isNegAssociated_of_subsingleton {P : Measure Ω} [IsProbabilityMeasure P]
    [Subsingleton ι] (X : ∀ i, Ω → α i) : IsNegAssociated X P := by
  intro A B hAB f g _ _ _ _ _ _
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have hc : (fun ω ↦ f (fun u : (∅ : Finset ι) ↦ X u.val ω)) =
        fun _ ↦ f (fun u ↦ (Finset.notMem_empty u.val u.property).elim) :=
      funext fun _ ↦ congrArg f (funext fun u ↦ (Finset.notMem_empty u.val u.property).elim)
    rw [hc]; simp
  · rcases B.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · have hc : (fun ω ↦ g (fun v : (∅ : Finset ι) ↦ X v.val ω)) =
          fun _ ↦ g (fun v ↦ (Finset.notMem_empty v.val v.property).elim) :=
        funext fun _ ↦ congrArg g (funext fun v ↦ (Finset.notMem_empty v.val v.property).elim)
      rw [hc]; simp
    · exact (Finset.disjoint_left.mp hAB hi (Subsingleton.elim j i ▸ hj)).elim

/-- Every deterministic family `fun i _ ↦ c i` on a probability space `(Ω, P)` is negatively
associated. -/
theorem isNegAssociated_const {P : Measure Ω} [IsProbabilityMeasure P] (c : ∀ i, α i) :
    IsNegAssociated (fun i (_ : Ω) ↦ c i) P := by
  intro _ _ _ f g _ _ _ _ _ _
  change cov[fun _ : Ω ↦ f (fun i ↦ c i.val), fun _ : Ω ↦ g (fun j ↦ c j.val); P] ≤ 0
  simp

/-- Every mutually independent family `X : ∀ i, Ω → α i` of `P` -almost everywhere measurable
preordered random elements is negatively associated under `P` . -/
theorem iIndepFun.isNegAssociated {P : Measure Ω}
    {X : ∀ i, Ω → α i} (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P) :
    IsNegAssociated X P := by
  intro A B hAB f g _ _ hfm hgm hf2 hg2
  have h_ind_AB : IndepFun (fun ω (i : A) ↦ X i.val ω) (fun ω (j : B) ↦ X j.val ω) P :=
    h_indep.indepFun_finset₀ A B hAB hX_meas
  exact le_of_eq ((h_ind_AB.comp hfm hgm).covariance_eq_zero hf2 hg2)

end ProductAndIndependence

/-! ### Negative orthant sub-multiplicativity for upper and lower sets -/

section NegativeOrthant

variable {Ω ι : Type*} {α : ι → Type*} [MeasurableSpace Ω] [∀ i, Preorder (α i)]
  [∀ i, MeasurableSpace (α i)]

private lemma monotone_indicator_upperSet {β : Type*} [Preorder β] {U : Set β}
    (hU : IsUpperSet U) : Monotone (U.indicator (fun _ : β ↦ (1 : ℝ))) := fun x y hxy ↦ by
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU hxy hx)]
  · by_cases hy : y ∈ U <;> simp [hx, hy]

/-- **Upper negative orthant sub-multiplicativity**: for a negatively associated family `X` on a
probability space `(Ω, P)` with `AEMeasurable` coordinates, the probability of a finite
intersection of measurable upper-set events is bounded above by the product of their marginal
probabilities. -/
theorem IsNegAssociated.measureReal_iInter_upperSet_le_prod {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι)
    {U : ∀ i, Set (α i)} (hU_upper : ∀ i ∈ s, IsUpperSet (U i))
    (hU_meas : ∀ i ∈ s, MeasurableSet (U i)) :
    P.real (⋂ i ∈ s, {ω | X i ω ∈ U i}) ≤ ∏ i ∈ s, P.real {ω | X i ω ∈ U i} := by
  classical
  let Y : ∀ i, Ω → α i := fun i ↦ (hX_meas i).mk (X i)
  have hXY (i : ι) : ({ω | X i ω ∈ U i} : Set Ω) =ᵐ[P] {ω | Y i ω ∈ U i} :=
    (hX_meas i).ae_eq_mk.mono fun _ hω ↦ by simp [Y, hω]
  rw [measureReal_congr (show (⋂ i ∈ s, {ω | X i ω ∈ U i}) =ᵐ[P] ⋂ i ∈ s, {ω | Y i ω ∈ U i} from
      EventuallyEqSet.biInter s.finite_toSet fun i _ ↦ hXY i),
    Finset.prod_congr rfl fun i _ ↦ measureReal_congr (hXY i)]
  have hY : IsNegAssociated Y P := hX.congr fun i ↦ (hX_meas i).ae_eq_mk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hUa_u := hU_upper a (Finset.mem_insert_self a t)
    have hUa_m := hU_meas a (Finset.mem_insert_self a t)
    have hUt_u : ∀ i ∈ t, IsUpperSet (U i) := fun i hi ↦ hU_upper i (Finset.mem_insert_of_mem hi)
    have hUt_m : ∀ i ∈ t, MeasurableSet (U i) := fun i hi ↦ hU_meas i (Finset.mem_insert_of_mem hi)
    let Ea : Set Ω := {ω | Y a ω ∈ U a}
    let Et : Set Ω := ⋂ i ∈ t, {ω | Y i ω ∈ U i}
    have hEa_m : MeasurableSet Ea := (hX_meas a).measurable_mk hUa_m
    have hEt_m : MeasurableSet Et :=
      MeasurableSet.biInter t.countable_toSet fun i hi ↦ (hX_meas i).measurable_mk (hUt_m i hi)
    let pt : ({a} : Finset ι) := ⟨a, Finset.mem_singleton_self a⟩
    let f : ((u : ({a} : Finset ι)) → α u.val) → ℝ := fun x ↦ (U a).indicator (fun _ ↦ 1) (x pt)
    let g : ((v : t) → α v.val) → ℝ := fun y ↦ ∏ v : t, (U v.val).indicator (fun _ ↦ 1) (y v)
    have hf_eq : (fun ω ↦ f (fun u ↦ Y u.val ω)) = Ea.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : Y a ω ∈ U a <;> simp [f, Ea, pt, hω]
    have hg_eq : (fun ω ↦ g (fun v ↦ Y v.val ω)) = Et.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ∀ i ∈ t, Y i ω ∈ U i
      · rw [Set.indicator_of_mem (by simpa [Et] using hω)]
        exact Finset.prod_eq_one fun v _ ↦ Set.indicator_of_mem (hω v.val v.property) _
      · rw [Set.indicator_of_notMem (by simpa [Et] using hω)]
        push Not at hω; rcases hω with ⟨i, hit, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hit⟩ : t)) (Set.indicator_of_notMem hi _)
    have hmem {E : Set Ω} (hEm : MeasurableSet E) : MemLp (E.indicator (fun _ : Ω ↦ (1 : ℝ))) 2 P :=
      MemLp.of_bound ((measurable_const.indicator hEm).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω])
    have hf2 : MemLp (fun ω ↦ f (fun u ↦ Y u.val ω)) 2 P := hf_eq ▸ hmem hEa_m
    have hg2 : MemLp (fun ω ↦ g (fun v ↦ Y v.val ω)) 2 P := hg_eq ▸ hmem hEt_m
    have hcov := hY.covariance_comp_disjoint_nonpos (Finset.disjoint_singleton_left.mpr hat)
      (fun _ _ hxy ↦ monotone_indicator_upperSet hUa_u (hxy pt))
      (fun x _ hxy ↦ Finset.prod_le_prod₀
        (fun v _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (x v))
        (fun v _ ↦ monotone_indicator_upperSet (hUt_u v.val v.property) (hxy v)))
      ((measurable_const.indicator hUa_m).comp (measurable_pi_apply pt))
      (Finset.measurable_prod Finset.univ fun v _ ↦
        (measurable_const.indicator (hUt_m v.val v.property)).comp (measurable_pi_apply v)) hf2 hg2
    rw [covariance_eq_sub hf2 hg2, hf_eq, hg_eq] at hcov
    have hmul : (fun ω ↦ Ea.indicator (fun _ : Ω ↦ (1 : ℝ)) ω *
        Et.indicator (fun _ : Ω ↦ (1 : ℝ)) ω) = (Ea ∩ Et).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ Ea <;> by_cases h2 : ω ∈ Et <;> simp [h1, h2]
    simp only [Pi.mul_apply, hmul, integral_indicator_const _ hEa_m,
      integral_indicator_const _ hEt_m, integral_indicator_const _ (hEa_m.inter hEt_m),
      smul_eq_mul, mul_one] at hcov
    have h_inter : (⋂ i ∈ insert a t, {ω | Y i ω ∈ U i}) = Ea ∩ Et := by ext ω; simp [Ea, Et]
    rw [h_inter, Finset.prod_insert hat]
    exact (sub_nonpos.mp hcov).trans
      (mul_le_mul_of_nonneg_left (ih hUt_u hUt_m) measureReal_nonneg)

/-- **Lower negative orthant sub-multiplicativity**: for a negatively associated family `X` on a
probability space `(Ω, P)` with `AEMeasurable` coordinates, the probability of a finite
intersection of measurable lower-set events is bounded above by the product of their marginal
probabilities. -/
theorem IsNegAssociated.measureReal_iInter_lowerSet_le_prod {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι)
    {L : ∀ i, Set (α i)} (hL_lower : ∀ i ∈ s, IsLowerSet (L i))
    (hL_meas : ∀ i ∈ s, MeasurableSet (L i)) :
    P.real (⋂ i ∈ s, {ω | X i ω ∈ L i}) ≤ ∏ i ∈ s, P.real {ω | X i ω ∈ L i} :=
  hX.toDual.measureReal_iInter_upperSet_le_prod hX_meas s
    (U := fun i ↦ OrderDual.ofDual ⁻¹' L i) (fun i hi ↦ hL_lower i hi) (fun i hi ↦ hL_meas i hi)

/-- Upper closed-orthant inequality `P(∀ i ∈ s, t i ≤ X i) ≤ ∏ i ∈ s, P(t i ≤ X i)` for a
negatively associated family valued in spaces with closed upper rays `[ClosedIciTopology (α i)]`
and `[OpensMeasurableSpace (α i)]` . -/
theorem IsNegAssociated.measureReal_iInter_ge_le_prod [∀ i, TopologicalSpace (α i)]
    [∀ i, OpensMeasurableSpace (α i)] [∀ i, ClosedIciTopology (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (t : ∀ i, α i) :
    P.real (⋂ i ∈ s, {ω | t i ≤ X i ω}) ≤ ∏ i ∈ s, P.real {ω | t i ≤ X i ω} :=
  hX.measureReal_iInter_upperSet_le_prod hX_meas s (U := fun i ↦ Set.Ici (t i))
    (fun i _ ↦ IsUpperSet.Ici (t i)) (fun _ _ ↦ measurableSet_Ici)

/-- Lower closed-orthant inequality `P(∀ i ∈ s, X i ≤ t i) ≤ ∏ i ∈ s, P(X i ≤ t i)` for a
negatively associated family valued in spaces with closed lower rays `[ClosedIicTopology (α i)]`
and `[OpensMeasurableSpace (α i)]` . -/
theorem IsNegAssociated.measureReal_iInter_le_le_prod [∀ i, TopologicalSpace (α i)]
    [∀ i, OpensMeasurableSpace (α i)] [∀ i, ClosedIicTopology (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (t : ∀ i, α i) :
    P.real (⋂ i ∈ s, {ω | X i ω ≤ t i}) ≤ ∏ i ∈ s, P.real {ω | X i ω ≤ t i} :=
  hX.measureReal_iInter_lowerSet_le_prod hX_meas s (L := fun i ↦ Set.Iic (t i))
    (fun i _ ↦ IsLowerSet.Iic (t i)) (fun _ _ ↦ measurableSet_Iic)

end NegativeOrthant

section LinearOrderNegativeOrthant

variable {Ω ι : Type*} {α : ι → Type*} [MeasurableSpace Ω] [∀ i, LinearOrder (α i)]
  [∀ i, TopologicalSpace (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, OpensMeasurableSpace (α i)]

/-- Strict upper-orthant inequality `P(∀ i ∈ s, t i < X i) ≤ ∏ i ∈ s, P(t i < X i)` for a
negatively associated family valued in linearly ordered spaces with `[ClosedIicTopology (α i)]` . -/
theorem IsNegAssociated.measureReal_iInter_gt_le_prod [∀ i, ClosedIicTopology (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (t : ∀ i, α i) :
    P.real (⋂ i ∈ s, {ω | t i < X i ω}) ≤ ∏ i ∈ s, P.real {ω | t i < X i ω} :=
  hX.measureReal_iInter_upperSet_le_prod hX_meas s (U := fun i ↦ Set.Ioi (t i))
    (fun i _ ↦ IsUpperSet.Ioi (t i)) (fun _ _ ↦ measurableSet_Ioi)

/-- Strict lower-orthant inequality `P(∀ i ∈ s, X i < t i) ≤ ∏ i ∈ s, P(X i < t i)` for a
negatively associated family valued in linearly ordered spaces with `[ClosedIciTopology (α i)]` . -/
theorem IsNegAssociated.measureReal_iInter_lt_le_prod [∀ i, ClosedIciTopology (α i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ∀ i, Ω → α i} (hX : IsNegAssociated X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (s : Finset ι) (t : ∀ i, α i) :
    P.real (⋂ i ∈ s, {ω | X i ω < t i}) ≤ ∏ i ∈ s, P.real {ω | X i ω < t i} :=
  hX.measureReal_iInter_lowerSet_le_prod hX_meas s (L := fun i ↦ Set.Iio (t i))
    (fun i _ ↦ IsLowerSet.Iio (t i)) (fun _ _ ↦ measurableSet_Iio)

end LinearOrderNegativeOrthant

/-! ### Negative association and orthant bounds for multivariate hypergeometric laws -/

section MultivariateHypergeometric

open TauCeti.Probability

private def subsetIndicator {κ : Type*} [DecidableEq κ] (T : Finset κ) : κ → ℕ :=
  fun u ↦ if u ∈ T then 1 else 0

private lemma subsetIndicator_mono {κ : Type*} [DecidableEq κ] {S T : Finset κ} (hST : S ⊆ T) :
    subsetIndicator S ≤ subsetIndicator T := fun u ↦ by
  dsimp [subsetIndicator]; split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 (hST h1)).elim;
    exact Nat.zero_le 1; exact le_rfl]

private noncomputable def binAvg {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (h : ((u : S) → ℕ) → ℝ) (m : ℕ) : ℝ :=
  if m ≤ S.card then
    (S.card.choose m : ℝ)⁻¹ * ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val)
  else if m = 0 then h (fun _ ↦ 0) else h (fun _ ↦ 1)

private lemma binAvg_one {κ : Type*} [DecidableEq κ] (S : Finset κ) (m : ℕ) :
    binAvg S (fun _ ↦ (1 : ℝ)) m = 1 := by
  dsimp [binAvg]; split_ifs with hm
  · have hc : (S.card.choose m : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hm
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, inv_mul_cancel₀ hc]
  · rfl
  · rfl

private lemma binAvg_le_succ {κ : Type*} [DecidableEq κ] {S : Finset κ}
    {h : ((u : S) → ℕ) → ℝ} (hh : Monotone h) {m : ℕ} (hm : m + 1 ≤ S.card) :
    binAvg S h m ≤ binAvg S h (m + 1) := by
  have hm0 : m ≤ S.card := Nat.le_of_succ_le hm
  simp only [binAvg, hm0, hm, ↓reduceIte]
  have hcm : (0 : ℝ) < (S.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm0
  have hcm1 : (0 : ℝ) < (S.card.choose (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h_id : ((S.card - m : ℕ) : ℝ) * (S.card.choose m : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (S.card.choose (m + 1) : ℝ) := by
    have := Nat.choose_succ_right_eq S.card m
    exact_mod_cast (by linarith : (S.card - m) * S.card.choose m = (m + 1) * S.card.choose (m + 1))
  have h_sum : ((S.card -
      m : ℕ) : ℝ) * ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val) ≤
      ((m + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator U u.val) := by
    have hL : ((S.card - m : ℕ) : ℝ) * ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val) =
        ∑ p ∈ (S.powersetCard m).sigma (fun T ↦ S \ T), h (fun u ↦ subsetIndicator p.1 u.val) := by
      rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
      change _ = ∑ _ ∈ S \ T, h (fun u ↦ subsetIndicator T u.val)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr hTS, hTc]
    have hR : ((m + 1 : ℕ) : ℝ) * ∑ U ∈ S.powersetCard (m +
        1), h (fun u ↦ subsetIndicator U u.val) =
        ∑ q ∈ (S.powersetCard (m + 1)).sigma id, h (fun u ↦ subsetIndicator q.1 u.val) := by
      rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun U hU ↦ ?_
      change _ = ∑ _ ∈ U, h (fun u ↦ subsetIndicator U u.val)
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hU).2]
    have hbij : ∑ p ∈ (S.powersetCard m).sigma (fun T ↦ S \ T),
          h (fun u ↦ subsetIndicator (insert p.2 p.1) u.val) =
        ∑ q ∈ (S.powersetCard (m + 1)).sigma id, h (fun u ↦ subsetIndicator q.1 u.val) :=
      Finset.sum_nbij' (fun p ↦ ⟨insert p.2 p.1, p.2⟩) (fun q ↦ ⟨q.1.erase q.2, q.2⟩)
        (fun p hp ↦ by
          rcases Finset.mem_sigma.mp hp with ⟨hT, hu⟩
          rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
          rcases Finset.mem_sdiff.mp hu with ⟨huS, huT⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset huS hTS, by rw [Finset.card_insert_of_notMem huT, hTc]⟩,
            Finset.mem_insert_self _ _⟩)
        (fun q hq ↦ by
          rcases Finset.mem_sigma.mp hq with ⟨hU, hu⟩
          rcases Finset.mem_powersetCard.mp hU with ⟨hUS, hUc⟩
          have hu' : q.2 ∈ q.1 := hu
          exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨(Finset.erase_subset _ _).trans hUS, by rw [Finset.card_erase_of_mem hu', hUc]; omega⟩,
            Finset.mem_sdiff.mpr ⟨hUS hu', Finset.notMem_erase _ _⟩⟩)
        (fun p hp ↦ Sigma.ext
          (Finset.erase_insert (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hp).2).2) (heq_of_eq rfl))
        (fun q hq ↦ Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hq).2) (heq_of_eq rfl))
        (fun _ _ ↦ rfl)
    rw [hL, hR, ← hbij]
    exact Finset.sum_le_sum fun p _ ↦
      hh fun u ↦ subsetIndicator_mono (Finset.subset_insert p.2 p.1) u.val
  have hrem : (0 : ℝ) < ((S.card - m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  rw [inv_mul_le_iff₀ hcm, ← mul_assoc, mul_comm (S.card.choose m : ℝ), mul_assoc,
    le_inv_mul_iff₀ hcm1]
  have h_scaled : ((S.card - m : ℕ) : ℝ) *
      ((S.card.choose (m + 1) : ℝ) * ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val)) ≤
      ((S.card - m : ℕ) : ℝ) * ((S.card.choose m : ℝ) *
        ∑ T ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator T u.val)) := by
    calc ((S.card - m : ℕ) : ℝ) * ((S.card.choose (m + 1) : ℝ) *
            ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val))
        = (S.card.choose (m + 1) : ℝ) * (((S.card - m : ℕ) : ℝ) *
            ∑ T ∈ S.powersetCard m, h (fun u ↦ subsetIndicator T u.val)) := by ring
      _ ≤ (S.card.choose (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) *
            ∑ U ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator U u.val)) :=
          mul_le_mul_of_nonneg_left h_sum hcm1.le
      _ = (((m + 1 : ℕ) : ℝ) * (S.card.choose (m + 1) : ℝ)) *
            ∑ U ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator U u.val) := by ring
      _ = (((S.card - m : ℕ) : ℝ) * (S.card.choose m : ℝ)) *
            ∑ U ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator U u.val) := by rw [← h_id]
      _ = ((S.card - m : ℕ) : ℝ) * ((S.card.choose m : ℝ) *
            ∑ U ∈ S.powersetCard (m + 1), h (fun u ↦ subsetIndicator U u.val)) := by ring
  exact le_of_mul_le_mul_left h_scaled hrem

private lemma binAvg_monotone {κ : Type*} [DecidableEq κ] {S : Finset κ}
    {h : ((u : S) → ℕ) → ℝ} (hh : Monotone h) : Monotone (binAvg S h) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  by_cases hm : m + 1 ≤ S.card
  · exact binAvg_le_succ hh hm
  · by_cases hm0 : m ≤ S.card
    · obtain rfl : m = S.card := by omega
      have hnot : ¬ S.card + 1 ≤ S.card := by omega
      simp only [binAvg, le_rfl, hnot, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.choose_self, Nat.cast_one, inv_one, one_mul, Finset.powersetCard_self,
        Finset.sum_singleton]
      exact hh fun u ↦ by simp [subsetIndicator, u.property]
    · have h2 : m ≠ 0 := by omega
      simp [binAvg, hm0, hm, h2]

private lemma integral_multivariateHypergeometric_ones {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (F : (κ → ℕ) → ℝ) :
    ∫ k, F k ∂multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n =
      ((Fintype.card κ).choose n : ℝ)⁻¹ *
        ∑ T ∈ Finset.univ.powersetCard n, F (subsetIndicator T) := by
  rw [integral_multivariateHypergeometricMeasure]
  have hfilt : ∑ k ∈ Finset.piAntidiag Finset.univ n,
        (multivariateHypergeometricWeight (fun _ : κ ↦ 1) k).toReal • F k =
      ∑ k ∈ (Finset.piAntidiag Finset.univ n).filter (fun k ↦ ∀ u, k u ≤ 1),
        ((Fintype.card κ).choose n : ℝ)⁻¹ * F k := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [smul_eq_mul, multivariateHypergeometricWeight_toReal, Finset.sum_const, smul_eq_mul,
      mul_one, Finset.card_univ, (Finset.mem_piAntidiag.mp hk).1]
    split_ifs with hle
    · rw [Finset.prod_eq_one fun u _ ↦ by have := hle u; interval_cases (k u) <;> simp, one_div]
    · push Not at hle; rcases hle with ⟨u, hu⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [Nat.choose_eq_zero_of_lt hu]),
        zero_div, zero_mul]
  convert hfilt.trans ?_; rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k ↦ Finset.univ.filter fun u ↦ k u = 1) subsetIndicator
    (fun k hk ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rcases Finset.mem_filter.mp hk with ⟨hpi, hle⟩
      rw [Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_congr rfl (g := k) fun u _ ↦ by have := hle u; interval_cases (k u) <;> simp,
        (Finset.mem_piAntidiag.mp hpi).1]⟩)
    (fun T hT ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_piAntidiag.mpr ⟨by
          have : ∑ u : κ, subsetIndicator T u = T.card := by simp [subsetIndicator]
          rw [this, (Finset.mem_powersetCard.mp hT).2],
        fun u _ ↦ Finset.mem_univ u⟩, fun u ↦ by dsimp [subsetIndicator]; split_ifs <;> omega⟩)
    (fun k hk ↦ by
      ext u; have := (Finset.mem_filter.mp hk).2 u; dsimp [subsetIndicator]
      interval_cases hku : k u <;> simp [hku])
    (fun _ _ ↦ by ext u; simp [subsetIndicator])
    (fun k hk ↦ by
      congr 2; ext u; have := (Finset.mem_filter.mp hk).2 u; dsimp [subsetIndicator]
      interval_cases hku : k u <;> simp [hku])

private lemma sum_powersetCard_split {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset κ) (n : ℕ)
    (H₁ : ((u : A) → ℕ) → ℝ) (H₂ : ((w : (Aᶜ : Finset κ)) → ℕ) → ℝ) :
    ∑ T ∈ Finset.univ.powersetCard n,
      H₁ (fun u : A ↦ subsetIndicator T u.val) *
        H₂ (fun w : (Aᶜ : Finset κ) ↦ subsetIndicator T w.val) =
    ∑ r ∈ Finset.range (n + 1),
      (∑ T₁ ∈ A.powersetCard r, H₁ (fun u ↦ subsetIndicator T₁ u.val)) *
      (∑ T₂ ∈ (Aᶜ : Finset κ).powersetCard (n - r), H₂ (fun w ↦ subsetIndicator T₂ w.val)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset κ ↦ (T ∩ A).card)
    (t := Finset.range (n + 1)) (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp hT).2.le)))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun T ↦ (T ∩ A, T \ A)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨⟨_, hun⟩, hut⟩ := (Finset.mem_filter.mp hT).imp_left Finset.mem_powersetCard.mp
    have hadd := Finset.card_sdiff_add_card_inter T A
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hut⟩,
      Finset.mem_powersetCard.mpr
        ⟨fun _ hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, by dsimp only; omega⟩⟩
  · rintro ⟨a, b⟩ hp
    obtain ⟨⟨haA, har⟩, ⟨hbC, hbn⟩⟩ :=
      (Finset.mem_product.mp hp).imp Finset.mem_powersetCard.mp Finset.mem_powersetCard.mp
    have hbt : Disjoint b A :=
      Finset.disjoint_left.mpr fun _ hbx hxA ↦ Finset.mem_compl.mp (hbC hbx) hxA
    have hinter : (a ∪ b) ∩ A = a := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]
      grind [Finset.disjoint_left.mp hbt]
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint (hbt.symm.mono_left haA), har, hbn, Nat.add_sub_of_le hrn]
    · rw [hinter, har]
  · intro T _; simpa only [Finset.union_comm] using Finset.sdiff_union_inter T A
  · rintro ⟨a, b⟩ hp
    obtain ⟨⟨haA, _⟩, ⟨hbC, _⟩⟩ :=
      (Finset.mem_product.mp hp).imp Finset.mem_powersetCard.mp Finset.mem_powersetCard.mp
    have hbt : Disjoint b A :=
      Finset.disjoint_left.mpr fun _ hbx hxA ↦ Finset.mem_compl.mp (hbC hbx) hxA
    apply Prod.ext <;> ext x <;>
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] <;>
      grind [Finset.disjoint_left.mp hbt]
  · intro T _; dsimp only; congr 1
    · congr 1; ext u; simp [subsetIndicator, u.property]
    · congr 1; ext w; simp [subsetIndicator, Finset.mem_compl.mp w.property]

private lemma sum_powersetCard_eq_choose_mul_binAvg {κ : Type*} [DecidableEq κ] (S : Finset κ)
    (H : ((u : S) → ℕ) → ℝ) (m : ℕ) :
    ∑ T ∈ S.powersetCard m, H (fun u ↦ subsetIndicator T u.val) =
      (S.card.choose m : ℝ) * binAvg S H m := by
  by_cases hm : m ≤ S.card
  · have hc : (S.card.choose m : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hm
    simp only [binAvg, hm, ↓reduceIte]; field_simp [hc]
  · rw [Finset.powersetCard_eq_empty.mpr (lt_of_not_ge hm), Finset.sum_empty]
    have hz : (S.card.choose m : ℝ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)
    rw [hz, zero_mul]

private lemma integral_mul_ones_eq_binAvg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset κ) (n : ℕ)
    (H₁ : ((u : A) → ℕ) → ℝ) (H₂ : ((w : (Aᶜ : Finset κ)) → ℕ) → ℝ) :
    ∫ k, H₁ (fun u ↦ k u.val) * H₂ (fun w ↦ k w.val)
        ∂multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n =
      ∫ k, binAvg A H₁ (∑ u ∈ A, k u) * binAvg Aᶜ H₂ (n - ∑ u ∈ A, k u)
        ∂multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n := by
  rw [integral_multivariateHypergeometric_ones n, integral_multivariateHypergeometric_ones n]
  congr 1
  have hR (T : Finset κ) : ∑ u ∈ A, subsetIndicator T u = (T ∩ A).card := by
    simp [subsetIndicator, Finset.inter_comm]
  rw [sum_powersetCard_split A n H₁ H₂]; simp_rw [hR]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset κ ↦ (T ∩ A).card)
    (t := Finset.range (n + 1)) (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp hT).2.le)))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hconst : ∑ T ∈ (Finset.univ.powersetCard n).filter (fun T ↦ (T ∩ A).card = r),
      binAvg A H₁ (T ∩ A).card * binAvg Aᶜ H₂ (n - (T ∩ A).card) =
      (((Finset.univ.powersetCard n).filter (fun T ↦ (T ∩ A).card = r)).card : ℝ) *
        (binAvg A H₁ r * binAvg Aᶜ H₂ (n - r)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]
  have hsdiff : (Finset.univ : Finset κ) \ A = Aᶜ := by ext; simp
  rw [hconst, Finset.card_filter_powersetCard_card_inter Finset.univ A hrn, Finset.univ_inter,
    hsdiff, Nat.cast_mul, sum_powersetCard_eq_choose_mul_binAvg A H₁ r,
    sum_powersetCard_eq_choose_mul_binAvg Aᶜ H₂ (n - r)]
  ring

private lemma isNegAssociated_multivariateHypergeometric_ones {κ : Type*} [Fintype κ] (n : ℕ) :
    IsNegAssociated (fun u (k : κ → ℕ) ↦ k u)
      (multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n) := by
  classical
  by_cases hn : n ≤ Fintype.card κ
  swap
  · rw [multivariateHypergeometricMeasure_eq_zero_of_lt (by simpa using lt_of_not_ge hn)]
    exact isNegAssociated_zero_measure _
  let μ := multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_multivariateHypergeometricMeasure (fun _ : κ ↦ 1) (by simpa using hn)
  intro A B hAB f g hf hg _ _ _ _
  have hBA : B ⊆ Aᶜ := Finset.subset_compl_iff_disjoint_left.mpr hAB
  let F : (κ → ℕ) → ℝ := fun k ↦ f (fun u : A ↦ k u.val)
  let G : (κ → ℕ) → ℝ := fun k ↦ g (fun v : B ↦ k v.val)
  let gC : ((w : (Aᶜ : Finset κ)) → ℕ) → ℝ := fun y ↦ g (fun v : B ↦ y ⟨v.val, hBA v.property⟩)
  let φ : ℕ → ℝ := binAvg A f
  let ψ : ℕ → ℝ := fun r ↦ binAvg Aᶜ gC (n - r)
  let R : (κ → ℕ) → ℕ := fun k ↦ ∑ u ∈ A, k u
  have hmem (H : (κ → ℕ) → ℝ) : MemLp H 2 μ :=
    (memLp_two_iff_integrable_sq .of_discrete).mpr (integrable_multivariateHypergeometricMeasure ..)
  change cov[F, G; μ] ≤ 0
  have hcov_eq : cov[F, G; μ] = cov[fun k ↦ φ (R k), fun k ↦ ψ (R k); μ] := by
    rw [covariance_eq_sub (hmem F) (hmem G), covariance_eq_sub (hmem _) (hmem _)]
    simp only [Pi.mul_apply,
      show ∫ k, F k * G k ∂μ = ∫ k, φ (R k) * ψ (R k) ∂μ from integral_mul_ones_eq_binAvg A n f gC,
      show ∫ k, F k ∂μ = ∫ k, φ (R k) ∂μ by
        simpa [F, φ, R, binAvg_one] using integral_mul_ones_eq_binAvg A n f (fun _ ↦ (1 : ℝ)),
      show ∫ k, G k ∂μ = ∫ k, ψ (R k) ∂μ by
        simpa [G, gC, ψ, R, binAvg_one] using integral_mul_ones_eq_binAvg A n (fun _ ↦ (1 : ℝ)) gC]
  rw [hcov_eq, covariance_comm]
  exact covariance_comp_nonpos_of_antitone_monotone R
    (fun _ _ hab ↦ binAvg_monotone (fun _ _ hxy ↦ hg fun v ↦ hxy ⟨v.val, hBA v.property⟩)
      (Nat.sub_le_sub_left hab n)) (binAvg_monotone hf) (hmem _) (hmem _)

/-- **Negative association of the multivariate hypergeometric distribution**: for any finite
category index type `ι` , category capacities `K : ι → ℕ` , and sample size `n : ℕ` , the count
coordinates `k ↦ k i` are negatively associated under
`TauCeti.Probability.multivariateHypergeometricMeasure K n` (including the degenerate zero-measure
regime `∑ i, K i < n` ). -/
theorem isNegAssociated_multivariateHypergeometricMeasure {ι : Type*} [Fintype ι]
    (K : ι → ℕ) (n : ℕ) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ k i) (multivariateHypergeometricMeasure K n) := by
  classical
  let κ := Σ i : ι, Fin (K i)
  let μ₁ := multivariateHypergeometricMeasure (fun _ : κ ↦ 1) n
  let S : ι → Finset κ := fun i ↦ Finset.univ.filter fun u : κ ↦ u.1 = i
  have hS : Pairwise (Disjoint on S) := fun i j hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦
    hij ((Finset.mem_filter.mp hui).2.symm.trans (Finset.mem_filter.mp huj).2)
  have h_agg : IsNegAssociated (fun i (k : κ → ℕ) ↦ ∑ u ∈ S i, k u) μ₁ :=
    ((isNegAssociated_multivariateHypergeometric_ones (κ := κ) n).comp_disjoint_monotone hS
      (fun i (x : (u : S i) → ℕ) ↦ ∑ u : S i, x u)
      (fun _ _ _ hxy ↦ Finset.sum_le_sum fun u _ ↦ hxy u) (fun _ ↦ Measurable.of_discrete)).congr
      fun i ↦ Eventually.of_forall fun k ↦ Finset.sum_attach (S i) (fun u ↦ k u)
  have hmap_K : FunOnFinite.map (M := ℕ) (Sigma.fst : κ → ι) (fun _ : κ ↦ 1) = K := by
    ext i; rw [FunOnFinite.map_apply_apply]
    have hbij : (Finset.univ.filter fun u : κ ↦ u.1 = i).card =
        (Finset.univ : Finset (Fin (K i))).card :=
      (Finset.card_nbij (fun j : Fin (K i) ↦ (⟨i, j⟩ : κ))
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        (fun ⟨i', j⟩ hu ↦ by
          have h1 : i' = i := (Finset.mem_filter.mp hu).2; subst h1
          exact ⟨j, Finset.mem_univ _, rfl⟩)).symm
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using hbij
  have hlaw : μ₁.map (FunOnFinite.map (M := ℕ) (Sigma.fst : κ → ι)) =
      multivariateHypergeometricMeasure K n := by
    rw [map_funOnFinite_map_multivariateHypergeometricMeasure, hmap_K]
  refine h_agg.of_map_eq (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun T ↦ ?_
  rw [← hlaw, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext k t; exact (FunOnFinite.map_apply_apply (f := (Sigma.fst : κ → ι)) k t.val).symm

/-- Real-cast coordinates `k ↦ (k i : ℝ)` are negatively associated under
`TauCeti.Probability.multivariateHypergeometricMeasure K n` . -/
theorem isNegAssociated_cast_multivariateHypergeometricMeasure {ι : Type*} [Fintype ι]
    (K : ι → ℕ) (n : ℕ) :
    IsNegAssociated (fun i (k : ι → ℕ) ↦ (k i : ℝ)) (multivariateHypergeometricMeasure K n) :=
  (isNegAssociated_multivariateHypergeometricMeasure K n).comp_monotone_coord
    (fun _ m ↦ (m : ℝ)) (fun _ _ _ h ↦ Nat.cast_le.mpr h) (fun _ ↦ Measurable.of_discrete)

private lemma multivariateHypergeometricMeasure_real_preimage_eq {ι : Type*} [Fintype ι]
    (K : ι → ℕ) (n : ℕ) (i : ι) (E : Set ℕ) :
    (multivariateHypergeometricMeasure K n).real {k : ι → ℕ | k i ∈ E} =
      (hypergeometricMeasure (∑ j, K j) (K i) n).real E := by
  rw [← map_eval_multivariateHypergeometricMeasure K n i,
    map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete]; rfl

/-- Lower closed-orthant product bound for multivariate hypergeometric counts in terms of scalar
hypergeometric marginals. -/
theorem multivariateHypergeometricMeasure_real_iInter_le_le_prod_hypergeometricMeasure
    {ι : Type*} [Fintype ι] {K : ι → ℕ} {n : ℕ} (hn : n ≤ ∑ j, K j) (s : Finset ι) (t : ι → ℕ) :
    (multivariateHypergeometricMeasure K n).real (⋂ i ∈ s, {k : ι → ℕ | k i ≤ t i}) ≤
      ∏ i ∈ s, (hypergeometricMeasure (∑ j, K j) (K i) n).real {m | m ≤ t i} := by
  have := isProbabilityMeasure_multivariateHypergeometricMeasure K hn
  exact ((isNegAssociated_multivariateHypergeometricMeasure K n).measureReal_iInter_le_le_prod
    (fun _ ↦ Measurable.of_discrete.aemeasurable) s t).trans_eq <| Finset.prod_congr rfl fun i _ ↦
      multivariateHypergeometricMeasure_real_preimage_eq K n i {m | m ≤ t i}

/-- Strict lower-orthant product bound for multivariate hypergeometric counts in terms of scalar
hypergeometric marginals. -/
theorem multivariateHypergeometricMeasure_real_iInter_lt_le_prod_hypergeometricMeasure
    {ι : Type*} [Fintype ι] {K : ι → ℕ} {n : ℕ} (hn : n ≤ ∑ j, K j) (s : Finset ι) (t : ι → ℕ) :
    (multivariateHypergeometricMeasure K n).real (⋂ i ∈ s, {k : ι → ℕ | k i < t i}) ≤
      ∏ i ∈ s, (hypergeometricMeasure (∑ j, K j) (K i) n).real {m | m < t i} := by
  have := isProbabilityMeasure_multivariateHypergeometricMeasure K hn
  exact ((isNegAssociated_multivariateHypergeometricMeasure K n).measureReal_iInter_lt_le_prod
    (fun _ ↦ Measurable.of_discrete.aemeasurable) s t).trans_eq <| Finset.prod_congr rfl fun i _ ↦
      multivariateHypergeometricMeasure_real_preimage_eq K n i {m | m < t i}

/-- Upper closed-orthant product bound for multivariate hypergeometric counts in terms of scalar
hypergeometric marginals. -/
theorem multivariateHypergeometricMeasure_real_iInter_ge_le_prod_hypergeometricMeasure
    {ι : Type*} [Fintype ι] {K : ι → ℕ} {n : ℕ} (hn : n ≤ ∑ j, K j) (s : Finset ι) (t : ι → ℕ) :
    (multivariateHypergeometricMeasure K n).real (⋂ i ∈ s, {k : ι → ℕ | t i ≤ k i}) ≤
      ∏ i ∈ s, (hypergeometricMeasure (∑ j, K j) (K i) n).real {m | t i ≤ m} := by
  have := isProbabilityMeasure_multivariateHypergeometricMeasure K hn
  exact ((isNegAssociated_multivariateHypergeometricMeasure K n).measureReal_iInter_ge_le_prod
    (fun _ ↦ Measurable.of_discrete.aemeasurable) s t).trans_eq <| Finset.prod_congr rfl fun i _ ↦
      multivariateHypergeometricMeasure_real_preimage_eq K n i {m | t i ≤ m}

/-- Strict upper-orthant product bound for multivariate hypergeometric counts in terms of scalar
hypergeometric marginals. -/
theorem multivariateHypergeometricMeasure_real_iInter_gt_le_prod_hypergeometricMeasure
    {ι : Type*} [Fintype ι] {K : ι → ℕ} {n : ℕ} (hn : n ≤ ∑ j, K j) (s : Finset ι) (t : ι → ℕ) :
    (multivariateHypergeometricMeasure K n).real (⋂ i ∈ s, {k : ι → ℕ | t i < k i}) ≤
      ∏ i ∈ s, (hypergeometricMeasure (∑ j, K j) (K i) n).real {m | t i < m} := by
  have := isProbabilityMeasure_multivariateHypergeometricMeasure K hn
  exact ((isNegAssociated_multivariateHypergeometricMeasure K n).measureReal_iInter_gt_le_prod
    (fun _ ↦ Measurable.of_discrete.aemeasurable) s t).trans_eq <| Finset.prod_congr rfl fun i _ ↦
      multivariateHypergeometricMeasure_real_preimage_eq K n i {m | t i < m}

end MultivariateHypergeometric

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

open TauCeti.Probability

/-- Non-vacuity witness for `ProbabilityTheory.IsNegAssociated`: on the nontrivial binary
multivariate hypergeometric probability space
`multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) 1` , the cast coordinate family is
negatively associated with strictly negative off-diagonal covariance `-1 / 4 < 0` . -/
theorem exists_isNegAssociated {ι : Type*} [Nontrivial ι] :
    ∃ (X : ι → (Fin 2 → ℕ) → ℝ),
      (∃ i j : ι, i ≠ j ∧
        cov[X i, X j; multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) 1] < 0) ∧
      IsNegAssociated X (multivariateHypergeometricMeasure (fun _ : Fin 2 ↦ 1) 1) := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let X : ι → (Fin 2 → ℕ) → ℝ := fun i k ↦
    if i = i₀ then (k 0 : ℝ) else if i = i₁ then (k 1 : ℝ) else 0
  refine ⟨X, ⟨i₀, i₁, hne, ?_⟩, ?_⟩
  · have hcov := covariance_cast_apply_multivariateHypergeometricMeasure
      (K := fun _ : Fin 2 ↦ 1) (n := 1) (by decide) 0 1
    have hX0 : X i₀ = fun k : Fin 2 → ℕ ↦ (k 0 : ℝ) := by ext; simp [X]
    have hX1 : X i₁ = fun k : Fin 2 → ℕ ↦ (k 1 : ℝ) := by ext; simp [X, hne.symm]
    rw [hX0, hX1, hcov]; norm_num [Fin.sum_univ_two]
  · let S : ι → Finset (Fin 2) := fun i ↦ if i = i₀ then {0} else if i = i₁ then {1} else ∅
    have hS : Pairwise (Disjoint on S) := fun i j hij ↦ by
      change Disjoint (S i) (S j); dsimp [S]
      by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;> by_cases hj0 : j = i₀ <;>
        by_cases hj1 : j = i₁ <;> subst_vars <;> simp_all
    refine ((isNegAssociated_cast_multivariateHypergeometricMeasure
      (fun _ : Fin 2 ↦ 1) 1).finsetSum_disjoint hS).congr fun i ↦ Eventually.of_forall fun k ↦ ?_
    dsimp [X, S]; split_ifs <;> simp

/-- Non-tautology witness for `ProbabilityTheory.IsNegAssociated`: over any `[Nontrivial ι]` ,
the replicated identity family `fun _ x ↦ x` on `(ℝ, rademacherMeasure)` has strictly positive
variance and fails negative association. -/
theorem exists_not_isNegAssociated {ι : Type*} [Nontrivial ι] :
    ∃ X : ι → ℝ → ℝ,
      (∀ i : ι, 0 < Var[X i; rademacherMeasure]) ∧
      ¬ IsNegAssociated X rademacherMeasure := by
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  refine ⟨fun _ x ↦ x, fun _ ↦ ?_, fun hNA ↦ ?_⟩
  · change 0 < Var[id; rademacherMeasure]; rw [variance_id_rademacherMeasure]; norm_num
  · have hmem : MemLp (id : ℝ → ℝ) 2 rademacherMeasure :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_rademacherMeasure _)
    have hcov : cov[id, id; rademacherMeasure] ≤ 0 := hNA.covariance_nonpos hne hmem hmem
    rw [covariance_self measurable_id.aemeasurable, variance_id_rademacherMeasure] at hcov
    norm_num at hcov

end Witnesses

end ProbabilityTheory
