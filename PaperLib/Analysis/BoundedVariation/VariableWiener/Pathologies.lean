module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Norm
public import PaperLib.Analysis.BoundedVariation.VariableWiener.TaggedBV
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Instances.CantorSet
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Pathologies and Embeddings of Variable-Exponent Wiener Spaces

Comparison between Castillo–Merentes–Rafeiro tagged variable-exponent bounded variation and
`WBVSpace`, strictness of the tagged embedding for bounded exponents, and unbounded-exponent
counterexamples to one-sided limits and countable discontinuity loci.

## Main declarations

- `VariableWiener.instFactAeOneLeOfAllOneLe`: derives almost-everywhere lower exponent bounds
  on `Set.Icc a b` from pointwise lower bounds on `Set.Icc a b`.
- `VariableWiener.wbvNorm_le_taggedLuxemburg`: Luxemburg norm comparison
  `wbvNorm p f a b ≤ taggedLuxemburg p f a b` for measurable bounded exponents `p ≥ 1`.
- `VariableWiener.TaggedBVSpace.toWBVCLM`, `VariableWiener.TaggedBVSpace.toWBVCLM_apply`,
  `VariableWiener.TaggedBVSpace.norm_toWBVCLM_le`,
  `VariableWiener.TaggedBVSpace.norm_toWBVCLM_opNorm_le`,
  `VariableWiener.TaggedBVSpace.toWBVCLM_injective`: contractive injective continuous linear
  embedding `TaggedBVSpace a b p →L[ℝ] WBVSpace a b p`.
- `VariableWiener.exists_bounded_wbv_not_mem_taggedBV`: strictness of the tagged embedding
  even when `1 ≤ p ≤ 4`.
- `VariableWiener.exists_unbounded_wbv_not_tendsto_right`: failure of right-hand limits at `a`
  for an essentially unbounded exponent `p ≥ 1`.
- `VariableWiener.exists_unbounded_wbv_continuum_discontinuities`: Cantor-type witness in
  `WBVSpace` with continuum-many discontinuities for an essentially unbounded exponent `p ≥ 1`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

namespace VariableWiener

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Topology

/-! ### Continuous Embedding of Tagged Bounded Variation into `WBVSpace` -/

/-- Pointwise lower bound `1 ≤ p` on `Set.Icc a b` yields the almost-everywhere lower bound
`1 ≤ᵐ p` on `Set.Icc a b`. -/
instance instFactAeOneLeOfAllOneLe {a b : ℝ} {p : ℝ → ℝ}
    [hp : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    Fact (∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :=
  ⟨ae_restrict_of_forall_mem measurableSet_Icc hp.out⟩

/-- Luxemburg gauge comparison `wbvNorm p f a b ≤ taggedLuxemburg p f a b` for measurable
bounded exponents `p ≥ 1` on `[a, b]` (`a < b`). -/
theorem wbvNorm_le_taggedLuxemburg {p f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : Measurable p) (hp1 : ∀ x ∈ Set.Icc a b, 1 ≤ p x)
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val))
    (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1) :
    wbvNorm p f a b ≤ taggedLuxemburg p f a b := by
  refine le_csInf hf ?_
  rintro r ⟨hr, hmod⟩
  exact wbvNorm_le_of_eVarWBV_le hr ((eVarWBV_le_eTaggedVar hab hp hp1 hp_bdd _).trans hmod)

namespace TaggedBVSpace

/-- Contractive injective continuous linear embedding `TaggedBVSpace a b p →L[ℝ] WBVSpace a b p`
for measurable bounded exponents `p ≥ 1` on `[a, b]` (`a < b`). -/
noncomputable def toWBVCLM {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [hp : Fact (Measurable p)] [hp_ge : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val)) :
    TaggedBVSpace a b p →L[ℝ] WBVSpace a b p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.toFun, f.map_left', by
        rcases f.mem' with ⟨r, hr, hmod⟩
        exact ⟨r, hr, (eVarWBV_le_eTaggedVar hab hp.out hp_ge.out hp_bdd _).trans hmod⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul, WBVSpace.norm_def, TaggedBVSpace.norm_def]
      exact wbvNorm_le_taggedLuxemburg hab hp.out hp_ge.out hp_bdd f.mem')

/-- Pointwise evaluation of `toWBVCLM hab hp_bdd f` agrees with `f`. -/
@[simp, grind =]
theorem toWBVCLM_apply {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val))
    (f : TaggedBVSpace a b p) (x : Set.Icc a b) :
    toWBVCLM hab hp_bdd f x = f x := rfl

/-- Norm contraction `‖toWBVCLM hab hp_bdd f‖ ≤ ‖f‖`. -/
theorem norm_toWBVCLM_le {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [hp : Fact (Measurable p)] [hp_ge : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val))
    (f : TaggedBVSpace a b p) :
    ‖toWBVCLM hab hp_bdd f‖ ≤ ‖f‖ := by
  rw [WBVSpace.norm_def, TaggedBVSpace.norm_def]
  exact wbvNorm_le_taggedLuxemburg hab hp.out hp_ge.out hp_bdd f.mem'

/-- Operator norm bound `‖toWBVCLM hab hp_bdd‖ ≤ 1`. -/
theorem norm_toWBVCLM_opNorm_le {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val)) :
    ‖toWBVCLM (a := a) (b := b) (p := p) hab hp_bdd‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa using norm_toWBVCLM_le hab hp_bdd f

/-- Injectivity of the continuous embedding `toWBVCLM hab hp_bdd`. -/
theorem toWBVCLM_injective {a b : ℝ} {p : ℝ → ℝ} (hab : a < b)
    [Fact (Measurable p)] [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val)) :
    Function.Injective (toWBVCLM (a := a) (b := b) (p := p) hab hp_bdd) :=
  fun _ _ h ↦ by ext x; exact DFunLike.congr_fun h x

end TaggedBVSpace

/-! ### Shared Partition and Harmonic-Mean Helpers -/

private noncomputable def harmSeq (a b : ℝ) (n : ℕ) : ℝ :=
  a + (b - a) / ((n : ℝ) + 1)

private lemma harmSeq_strictAnti {a b : ℝ} (hab : a < b) : StrictAnti (harmSeq a b) := by
  intro m n h
  dsimp [harmSeq]
  have hden : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ h
  exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr hab) (by positivity) hden) a

private lemma harmSeq_mem_Ioc {a b : ℝ} (hab : a < b) (n : ℕ) : harmSeq a b n ∈ Ioc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨lt_add_of_pos_right a (div_pos hba (by positivity)), ?_⟩
  have hdiv : (b - a) / ((n : ℝ) + 1) ≤ b - a :=
    div_le_self hba.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  change a + (b - a) / ((n : ℝ) + 1) ≤ b; linarith

private lemma harmSeq_tendsto (a b : ℝ) : Tendsto (harmSeq a b) atTop (𝓝 a) := by
  change Tendsto (fun n : ℕ ↦ a + (b - a) / ((n : ℝ) + 1)) atTop (𝓝 a)
  simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := b - a)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))

private lemma harmonicMeanExp_congr_ae_Ioo {p₁ p₂ : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo c d)), p₁ x = p₂ x) :
    harmonicMeanExp p₁ c d = harmonicMeanExp p₂ c d := by
  rw [harmonicMeanExp_def, harmonicMeanExp_def]
  have hp' : ∀ᵐ x ∂(volume.restrict (Ι c d)), (p₁ x)⁻¹ = (p₂ x)⁻¹ := by
    rw [uIoc_of_le hcd.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hp.mono fun x hx ↦ by rw [hx]
  rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hp')]

private lemma le_harmonicMeanExp_of_forall_Ioo {c d m : ℝ} (hcd : c < d) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ x, 1 ≤ p x) (hmp : ∀ x ∈ Ioo c d, m ≤ p x) :
    m ≤ harmonicMeanExp p c d := by
  refine le_harmonicMeanExp_of_ae_le le_rfl hcd le_rfl hp (ae_of_all _ hp1) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_of_forall_mem measurableSet_Ioo hmp

private lemma pairwiseDisjoint_Ioo_partition {a b : ℝ} (P : Partition a b) :
    (Set.univ : Set (Fin P.n)).PairwiseDisjoint fun k ↦ Ioo (P.left k) (P.right k) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : P.right k₁ ≤ P.left k₂ := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    exact hle.not_gt (hx₂.1.trans hx₁.2)
  · have hle : P.right k₂ ≤ P.left k₁ := P.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
    exact hle.not_gt (hx₁.1.trans hx₂.2)

private lemma card_filter_mem_Ico_le_one {ι : Type*} (S : Finset ι)
    (u v : ι → ℝ) (hdisj : (S : Set ι).PairwiseDisjoint fun s ↦ Ioo (u s) (v s)) (x : ℝ) :
    (S.filter fun s ↦ u s ≤ x ∧ x < v s).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Finset.mem_filter] at hs₁ hs₂; by_contra hne
  have hmin : x < min (v s₁) (v s₂) := lt_min hs₁.2.2 hs₂.2.2
  let y : ℝ := (x + min (v s₁) (v s₂)) / 2
  have hy₁ : y ∈ Ioo (u s₁) (v s₁) :=
    ⟨by dsimp [y]; linarith [hs₁.2.1], by dsimp [y]; linarith [min_le_left (v s₁) (v s₂)]⟩
  have hy₂ : y ∈ Ioo (u s₂) (v s₂) :=
    ⟨by dsimp [y]; linarith [hs₂.2.1], by dsimp [y]; linarith [min_le_right (v s₁) (v s₂)]⟩
  exact disjoint_left.mp (hdisj hs₁.1 hs₂.1 hne) hy₁ hy₂

private lemma card_filter_mem_Ioc_le_one {ι : Type*} (S : Finset ι)
    (u v : ι → ℝ) (hdisj : (S : Set ι).PairwiseDisjoint fun s ↦ Ioo (u s) (v s)) (x : ℝ) :
    (S.filter fun s ↦ u s < x ∧ x ≤ v s).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun s₁ hs₁ s₂ hs₂ ↦ ?_
  rw [Finset.mem_filter] at hs₁ hs₂; by_contra hne
  have hmax : max (u s₁) (u s₂) < x := max_lt hs₁.2.1 hs₂.2.1
  let y : ℝ := (max (u s₁) (u s₂) + x) / 2
  have hy₁ : y ∈ Ioo (u s₁) (v s₁) :=
    ⟨by dsimp [y]; linarith [le_max_left (u s₁) (u s₂)], by dsimp [y]; linarith [hs₁.2.2]⟩
  have hy₂ : y ∈ Ioo (u s₂) (v s₂) :=
    ⟨by dsimp [y]; linarith [le_max_right (u s₁) (u s₂)], by dsimp [y]; linarith [hs₂.2.2]⟩
  exact disjoint_left.mp (hdisj hs₁.1 hs₂.1 hne) hy₁ hy₂

/-! ### Strictness of the Tagged Embedding for Bounded Exponents -/

private def toLeftTagged {a b : ℝ} (P : Partition a b) : TaggedPartition a b :=
  ⟨P.n, P.hn, P.pts, P.strictMono, P.left_eq, P.right_eq, P.left,
    fun k ↦ ⟨le_rfl, (P.left_lt_right k).le⟩⟩

private lemma exists_partition_cell_of_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (ha : a ∈ S) (hb : b ∈ S) (hS : ∀ x ∈ S, x ∈ Icc a b) {u v : ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u < v) (hbetween : ∀ z ∈ S, ¬ (u < z ∧ z < v)) :
    ∃ k : Fin (Partition.ofFinset hab S ha hb hS).n,
      (Partition.ofFinset hab S ha hb hS).left k = u ∧
      (Partition.ofFinset hab S ha hb hS).right k = v := by
  let P := Partition.ofFinset hab S ha hb hS
  obtain ⟨j₁, hj₁⟩ := (Partition.mem_range_ofFinset hab S ha hb hS).mpr hu
  obtain ⟨j₂, hj₂⟩ := (Partition.mem_range_ofFinset hab S ha hb hS).mpr hv
  have hj12 : j₁ < j₂ := P.strictMono.lt_iff_lt.mp (by rw [hj₁, hj₂]; exact huv)
  have hj_eq : j₂.val = j₁.val + 1 := by
    by_contra hne
    have hj₂lt : j₂.val < P.n + 1 := j₂.isLt
    let j₀ : Fin (P.n + 1) := ⟨j₁.val + 1, by omega⟩
    refine hbetween (P.pts j₀) ((Partition.mem_range_ofFinset hab S ha hb hS).mp ⟨j₀, rfl⟩)
      ⟨?_, ?_⟩
    · rw [← hj₁]; exact P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j₁.val))
    · rw [← hj₂]; exact P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne hj12 (Ne.symm hne)))
  refine ⟨⟨j₁.val, by omega⟩, hj₁, ?_⟩
  change P.pts ⟨j₁.val + 1, _⟩ = v; convert hj₂ using 2; exact Fin.ext hj_eq.symm

private lemma rpow_four_sub_le_add {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (u v : ℝ) :
    |f v - f u| ^ (4 : ℝ) ≤ (f u) ^ 4 + (f v) ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases le_total (f u) (f v) with huv | hvu
  · have habs : |f v - f u| ≤ f v := by rw [abs_of_nonneg (sub_nonneg.mpr huv)]; linarith [hf u]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 4).trans (le_add_of_nonneg_left (by positivity))
  · have habs : |f v - f u| ≤ f u := by rw [abs_of_nonpos (sub_nonpos.mpr hvu)]; linarith [hf v]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 4).trans (le_add_of_nonneg_right (by positivity))

private lemma sum_pow_four_le_tsum {a b : ℝ} (f : ℝ → ℝ)
    (hf0 : ∀ x ∉ Set.range (harmSeq a b), f x = 0)
    (hfseq : ∀ n : ℕ, f (harmSeq a b n) = Real.sqrt (1 / ((n : ℝ) + 1)))
    {ι : Type*} [Fintype ι] (φ : ι → ℝ) (hφ : Function.Injective φ) :
    (∑ k : ι, ENNReal.ofReal ((f (φ k)) ^ 4)) ≤
      ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  classical
  let S : Finset ι := Finset.univ.filter fun k ↦ φ k ∈ Set.range (harmSeq a b)
  choose ν hν using fun k (hk : k ∈ S) ↦ (Finset.mem_filter.mp hk).2
  have hν_inj : ∀ k₁ (hk₁ : k₁ ∈ S) k₂ (hk₂ : k₂ ∈ S), ν k₁ hk₁ = ν k₂ hk₂ → k₁ = k₂ :=
    fun k₁ hk₁ k₂ hk₂ heq ↦ hφ ((hν k₁ hk₁).symm.trans (by rw [heq, hν k₂ hk₂]))
  have hzero : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ φ k ∈ Set.range (harmSeq a b)),
      ENNReal.ofReal ((f (φ k)) ^ 4)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hf0 _ (Finset.mem_filter.mp hk).2]; simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ φ k ∈ Set.range (harmSeq a b)),
    hzero, add_zero]
  have hterm : ∀ k (hk : k ∈ S), ENNReal.ofReal ((f (φ k)) ^ 4) =
      ENNReal.ofReal (1 / ((ν k hk : ℝ) + 1) ^ 2) := fun k hk ↦ by
    rw [← hν k hk, hfseq]
    have hsq : (Real.sqrt (1 / ((ν k hk : ℝ) + 1))) ^ 4 = 1 / ((ν k hk : ℝ) + 1) ^ 2 := by
      calc (Real.sqrt (1 / ((ν k hk : ℝ) + 1))) ^ 4
          = ((Real.sqrt (1 / ((ν k hk : ℝ) + 1))) ^ 2) ^ 2 := by ring
        _ = (1 / ((ν k hk : ℝ) + 1)) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 1 / ((ν k hk : ℝ) + 1) ^ 2 := one_div_pow _ 2
    rw [hsq]
  calc (∑ k ∈ S, ENNReal.ofReal ((f (φ k)) ^ 4))
      = ∑ k : S, ENNReal.ofReal (1 / ((ν k.val k.property : ℝ) + 1) ^ 2) := by
        rw [← Finset.sum_coe_sort S]; exact Finset.sum_congr rfl fun k _ ↦ hterm k.val k.property
    _ = ∑ n ∈ Finset.univ.image (fun k : S ↦ ν k.val k.property),
          ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_image]
        exact fun k₁ _ k₂ _ heq ↦ Subtype.ext (hν_inj k₁.val k₁.property k₂.val k₂.property heq)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) :=
        sum_le_tsum _

private lemma eTaggedVar_le_of_div {p : ℝ → ℝ} {a b M r : ℝ} (hr : 0 < r)
    (hp0 : ∀ x ∈ Icc a b, 0 ≤ p x) (hpM : ∀ x ∈ Icc a b, p x ≤ M) (f : ℝ → ℝ) :
    eTaggedVar p f a b ≤
      ENNReal.ofReal ((max r 1) ^ M) * eTaggedVar p (fun x ↦ f x / r) a b := by
  rw [eTaggedVar_le_iff]; intro P
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) ≤
      ENNReal.ofReal ((max r 1) ^ M) *
        ENNReal.ofReal (|f (P.right k) / r - f (P.left k) / r| ^ p (P.tag k)) := fun k ↦ by
    have htag := P.tag_mem_Icc k
    have hrpow : r ^ p (P.tag k) ≤ (max r 1) ^ M :=
      (Real.rpow_le_rpow hr.le (le_max_left r 1) (hp0 _ htag)).trans
        (Real.rpow_le_rpow_of_exponent_le (le_max_right r 1) (hpM _ htag))
    have hsub : |f (P.right k) - f (P.left k)| =
        r * |f (P.right k) / r - f (P.left k) / r| := by
      calc |f (P.right k) - f (P.left k)|
          = |r * (f (P.right k) / r - f (P.left k) / r)| := by
            rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne']
        _ = r * |f (P.right k) / r - f (P.left k) / r| := by
            rw [abs_mul, abs_of_pos hr]
    rw [hsub, Real.mul_rpow hr.le (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hrpow (by positivity))
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.mul_sum]; exact mul_le_mul_right (sum_le_eTaggedVar p (fun x ↦ f x / r) P) _

/-- Strictness of the embedding `TaggedBVSpace a b p ↪ WBVSpace a b p` for bounded exponents:
for every `a < b`, there exist a measurable exponent `1 ≤ p ≤ 4` and a function `f` vanishing
at `a` and outside `[a, b]` with `HasFiniteVarWBV p f a b` yet `¬ HasFiniteTaggedVar p f a b`
(and no representative in `TaggedBVSpace a b p`). -/
theorem exists_bounded_wbv_not_mem_taggedBV {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ,
      Measurable p ∧
      (∀ x, 1 ≤ p x ∧ p x ≤ 4) ∧
      f a = 0 ∧
      (∀ x ∉ Set.Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧
      ¬ HasFiniteTaggedVar p f a b ∧
      ¬ ∃ g : TaggedBVSpace a b p, ∀ x : Set.Icc a b, g x = f x.val := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let A : Set ℝ := Set.range (harmSeq a b)
  let p : ℝ → ℝ := fun x ↦ if x ∈ A then 2 else 4
  let f : ℝ → ℝ := fun x ↦ if x ∈ A then Real.sqrt ((x - a) / (b - a)) else 0
  have hp_meas : Measurable p :=
    Measurable.ite (Set.countable_range _).measurableSet measurable_const measurable_const
  have hp_bounds : ∀ x, 1 ≤ p x ∧ p x ≤ 4 := fun x ↦ by dsimp [p]; split_ifs <;> norm_num
  have hfa : f a = 0 := ite_eq_right fun ⟨n, hn⟩ ↦ (harmSeq_mem_Ioc hab n).1.ne hn.symm
  have hf_out : ∀ x ∉ Icc a b, f x = 0 := fun x hx ↦
    ite_eq_right fun ⟨n, hn⟩ ↦ hx (hn ▸ Ioc_subset_Icc_self (harmSeq_mem_Ioc hab n))
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by
    dsimp [f]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]
  have hf_seq : ∀ n : ℕ, f (harmSeq a b n) = Real.sqrt (1 / ((n : ℝ) + 1)) := fun n ↦ by
    dsimp [f]
    rw [ite_eq_left ⟨n, rfl⟩, harmSeq, add_sub_cancel_left, div_div, mul_comm ((n : ℝ) + 1),
      ← div_div, div_self hba.ne']
  have hp_ae : p =ᵐ[volume] fun _ ↦ (4 : ℝ) := by
    change volume {x | ¬ p x = 4} = 0
    exact measure_mono_null
      (fun x hx ↦ by_contra fun hxA ↦ hx (by dsimp [p]; exact ite_eq_right hxA))
      ((Set.countable_range _).measure_zero volume)
  have hmean4 : ∀ {c d : ℝ}, c < d → harmonicMeanExp p c d = 4 := fun hcd ↦ by
    rw [harmonicMeanExp_congr_ae_Ioo hcd (ae_restrict_of_ae hp_ae),
      harmonicMeanExp_const (by norm_num) hcd]
  have hfin_wbv : HasFiniteVarWBV p f a b := by
    rw [hasFiniteVarWBV_iff_lt_top]
    have hle : eVarWBV p f a b ≤ 2 * ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
      rw [eVarWBV_le_iff]; intro P
      refine (Finset.sum_le_sum (g := fun k ↦ ENNReal.ofReal (f (P.left k) ^ 4) +
          ENNReal.ofReal (f (P.right k) ^ 4)) fun k _ ↦ ?_).trans ?_
      · rw [hmean4 (P.left_lt_right k)]
        exact (ENNReal.ofReal_le_ofReal (rpow_four_sub_le_add hf_nonneg _ _)).trans_eq
          (ENNReal.ofReal_add (by positivity) (by positivity))
      · rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add
          (sum_pow_four_le_tsum f (fun _ hx ↦ ite_eq_right hx) hf_seq P.left
            (P.strictMono.injective.comp (Fin.castSucc_injective _)))
          (sum_pow_four_le_tsum f (fun _ hx ↦ ite_eq_right hx) hf_seq P.right
            (P.strictMono.injective.comp (Fin.succ_injective _)))
    have hsum_real : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      simpa using (_root_.summable_nat_add_iff 1).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hnot_tag : ¬ HasFiniteTaggedVar p f a b := by
    intro hfin; rw [hasFiniteTaggedVar_iff] at hfin
    let u : ℕ → ℝ := fun k ↦ a + (b - a) / (k : ℝ)
    let v : ℕ → ℝ := fun k ↦ a + (b - a) * (2 * (k : ℝ) - 1) / (2 * (k : ℝ) * ((k : ℝ) - 1))
    have hdiff_mid : ∀ k : ℕ, 2 ≤ k →
        v k - u k = (b - a) / (2 * (k : ℝ) * ((k : ℝ) - 1)) ∧
        u (k - 1) - v k = (b - a) / (2 * (k : ℝ) * ((k : ℝ) - 1)) := fun k hk ↦ by
      have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      refine ⟨by dsimp [u, v]; field_simp [hk0, hkm1_ne]; ring,
        by dsimp [u, v]; rw [hkm1]; field_simp [hk0, hkm1_ne]; ring⟩
    have huv_lt : ∀ k : ℕ, 2 ≤ k → u k < v k := fun k hk ↦ by
      have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have hpos : 0 < (b - a) / (2 * (k : ℝ) * ((k : ℝ) - 1)) := by positivity
      linarith [(hdiff_mid k hk).1]
    have hvu_lt : ∀ k : ℕ, 2 ≤ k → v k < u (k - 1) := fun k hk ↦ by
      have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have hpos : 0 < (b - a) / (2 * (k : ℝ) * ((k : ℝ) - 1)) := by positivity
      linarith [(hdiff_mid k hk).2]
    have hu_anti : AntitoneOn u (Ici 1) := fun j hj k hk hjk ↦
      add_le_add_right (div_le_div_of_nonneg_left hba.le
        (by exact_mod_cast Nat.succ_le_iff.mp hj) (by exact_mod_cast hjk)) a
    have hu_seq : ∀ k : ℕ, 1 ≤ k → u k = harmSeq a b (k - 1) := fun k hk ↦ by
      dsimp [u, harmSeq]; rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
    have hv_not_mem : ∀ k : ℕ, 2 ≤ k → v k ∉ A := by
      rintro k hk ⟨m, hm⟩
      have hm1 : m < k - 1 := (harmSeq_strictAnti hab).lt_iff_gt.mp
        (by rw [← hu_seq k (by omega), hm]; exact huv_lt k hk)
      have hlt_prev : v k < harmSeq a b (k - 2) := by
        convert hvu_lt k hk using 1
        rw [hu_seq (k - 1) (by omega)]
        congr 1
      have hm2 : k - 2 < m := (harmSeq_strictAnti hab).lt_iff_gt.mp (by rw [hm]; exact hlt_prev)
      omega
    have hsum_bound : ∀ M : ℕ, 2 ≤ M →
        (∑ k ∈ Finset.Icc 2 M, ENNReal.ofReal (1 / (k : ℝ))) ≤ eTaggedVar p f a b := by
      intro M hM
      let K := Finset.Icc 2 M
      let S : Finset ℝ := insert a (insert b (K.image u ∪ K.image v))
      have haS : a ∈ S := Finset.mem_insert_self a _
      have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      have hu1 : u 1 = b := by dsimp [u]; simp
      have hv_lt_b : ∀ k, 2 ≤ k → v k < b := fun k hk ↦ by
        have h1 : (1 : ℕ) ∈ Ici 1 := Set.mem_Ici.mpr le_rfl
        have hk1 : k - 1 ∈ Ici 1 := Set.mem_Ici.mpr (by omega)
        linarith [hvu_lt k hk, hu_anti h1 hk1 (by omega : 1 ≤ k - 1), hu1]
      have hS_icc : ∀ x ∈ S, x ∈ Icc a b := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨le_rfl, hab.le⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨hab.le, le_rfl⟩
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
              rw [hu_seq k (by rw [Finset.mem_Icc] at hk; omega)]
              exact Ioc_subset_Icc_self (harmSeq_mem_Ioc hab _)
            · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
              rw [Finset.mem_Icc] at hk
              exact ⟨((harmSeq_mem_Ioc hab (k - 1)).1.trans
                ((hu_seq k (by omega)).symm ▸ huv_lt k hk.1)).le, (hv_lt_b k hk.1).le⟩
      let P := Partition.ofFinset hab S haS hbS hS_icc
      let PT := toLeftTagged P
      have hcell : ∀ k ∈ K, ∃ i : Fin P.n, P.left i = u k ∧ P.right i = v k := by
        intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        refine exists_partition_cell_of_finset hab S haS hbS hS_icc
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_image_of_mem u hk))))
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem v hk))))
          (huv_lt k hk2) ?_
        rintro z hz ⟨huz, hzv⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · linarith [(hu_seq k (by omega)).symm ▸ (harmSeq_mem_Ioc hab (k - 1)).1]
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · linarith [hv_lt_b k hk2]
          · rcases Finset.mem_union.mp hz with hz | hz
            · rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
              rw [Finset.mem_Icc] at hj
              rcases le_or_gt k j with hkj | hjk
              · linarith [hu_anti (by simp; omega) (by simp; omega) hkj]
              · linarith [hvu_lt k hk2, hu_anti (by simp; omega) (by simp; omega)
                  (by omega : j ≤ k - 1)]
            · rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
              rw [Finset.mem_Icc] at hj
              rcases le_or_gt k j with hkj | hjk
              · rcases eq_or_lt_of_le hkj with rfl | hkj'
                · linarith
                · linarith [huv_lt k hk2, hvu_lt j hj.1,
                    hu_anti (by simp; omega) (by simp; omega) (by omega : k ≤ j - 1)]
              · linarith [hvu_lt k hk2, huv_lt j hj.1,
                  hu_anti (by simp; omega) (by simp; omega) (by omega : j ≤ k - 1)]
      choose ι hιL hιR using hcell
      have hι_inj : ∀ k₁ (hk₁ : k₁ ∈ K) k₂ (hk₂ : k₂ ∈ K), ι k₁ hk₁ = ι k₂ hk₂ → k₁ = k₂ := by
        intro k₁ hk₁ k₂ hk₂ heq
        have hu_eq : u k₁ = u k₂ := (hιL k₁ hk₁).symm.trans (by rw [heq, hιL k₂ hk₂])
        rw [hu_seq k₁ (by rw [Finset.mem_Icc] at hk₁; omega),
          hu_seq k₂ (by rw [Finset.mem_Icc] at hk₂; omega)] at hu_eq
        have hsub := (harmSeq_strictAnti hab).injective hu_eq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      have hterm_k : ∀ k (hk : k ∈ K), ENNReal.ofReal (1 / (k : ℝ)) =
          ENNReal.ofReal (|f (PT.right (ι k hk)) - f (PT.left (ι k hk))| ^
            p (PT.tag (ι k hk))) := fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hL : PT.left (ι k hk) = u k := hιL k hk
        have hR : PT.right (ι k hk) = v k := hιR k hk
        have hT : PT.tag (ι k hk) = u k := hιL k hk
        rw [hL, hR, hT]
        have hp2 : p (u k) = 2 := ite_eq_left ⟨k - 1, (hu_seq k (by omega)).symm⟩
        have hfv : f (v k) = 0 := ite_eq_right (hv_not_mem k hk2)
        have hfu : f (u k) = Real.sqrt (1 / (k : ℝ)) := by
          rw [hu_seq k (by omega), hf_seq]
          have hsub1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
          rw [hsub1]
        rw [hp2, hfu, hfv, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by positivity)]
      calc (∑ k ∈ K, ENNReal.ofReal (1 / (k : ℝ)))
          = ∑ k : K, ENNReal.ofReal (1 / (k.val : ℝ)) := by rw [← Finset.sum_coe_sort K]
        _ = ∑ k : K, ENNReal.ofReal (|f (PT.right (ι k.val k.property)) -
            f (PT.left (ι k.val k.property))| ^
              p (PT.tag (ι k.val k.property))) :=
                  Finset.sum_congr rfl fun k _ ↦ hterm_k k.val k.property
        _ = ∑ i ∈ Finset.univ.image (fun k : K ↦ ι k.val k.property),
              ENNReal.ofReal (|f (PT.right i) - f (PT.left i)| ^ p (PT.tag i)) := by
            rw [Finset.sum_image]
            exact fun k₁ _ k₂ _ heq ↦ Subtype.ext (hι_inj k₁.val k₁.property k₂.val k₂.property heq)
        _ ≤ ∑ i : Fin PT.n,
              ENNReal.ofReal (|f (PT.right i) - f (PT.left i)| ^ p (PT.tag i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ zero_le
        _ ≤ eTaggedVar p f a b := sum_le_eTaggedVar p f PT
    have hbdd_real : ∀ M : ℕ, (∑ n ∈ Finset.range M, (1 / ((n : ℝ) + 1))) ≤
        1 + (eTaggedVar p f a b).toReal := by
      intro M
      rcases lt_or_ge M 2 with hM | hM
      · interval_cases M <;> linarith [ENNReal.toReal_nonneg (a := eTaggedVar p f a b)]
      · have hle := hsum_bound M hM
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
          ENNReal.ofReal_le_iff_le_toReal hfin] at hle
        have hrange : ∀ N : ℕ, 2 ≤ N → (∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1))) =
            1 + ∑ k ∈ Finset.Icc 2 N, (1 / (k : ℝ)) := fun N hN ↦ by
          induction N, hN using Nat.le_induction with
          | base => simp [Finset.sum_range_succ]; norm_num
          | succ N hN ih =>
            have hIcc : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
              ext x; simp; omega
            rw [Finset.sum_range_succ, hIcc, Finset.sum_insert (by simp), ih]; push_cast; ring
        linarith [hrange M hM]
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop)
      (2 + (eTaggedVar p f a b).toReal)
    linarith [hbdd_real M, hM M le_rfl]
  refine ⟨p, f, hp_meas, hp_bounds, hfa, hf_out, hfin_wbv, hnot_tag, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨r, hr, hmod⟩ := g.mem'
  have hext : extendZero a b g.toFun = f := by
    ext x; by_cases hx : x ∈ Icc a b
    · rw [extendZero_of_mem _ hx, hg ⟨x, hx⟩]
    · rw [extendZero_of_notMem _ hx, hf_out x hx]
  rw [hext] at hmod
  exact hnot_tag (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.one_ne_top)
    ((eTaggedVar_le_of_div hr (fun x _ ↦ zero_le_one.trans (hp_bounds x).1)
      (fun x _ ↦ (hp_bounds x).2) f).trans (mul_le_mul_right hmod _)))

/-! ### Failure of One-Sided Limits for Unbounded Exponents -/

/-- For every `a < b`, there exist a measurable exponent `p ≥ 1` that is essentially unbounded on
`[a, b]` and a function `f` vanishing at `a` and outside `[a, b]` with `HasFiniteVarWBV p f a b`
such that `f` admits no right-hand limit at `a`. -/
theorem exists_unbounded_wbv_not_tendsto_right {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ,
      Measurable p ∧
      (∀ x, 1 ≤ p x) ∧
      (¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), p x ≤ M) ∧
      f a = 0 ∧
      (∀ x ∉ Set.Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧
      ¬ ∃ R : ℝ, Filter.Tendsto f (𝓝[>] a) (𝓝 R) := by
  classical
  have hba : 0 < b - a := sub_pos.mpr hab
  let A : Set ℝ := Set.range (harmSeq a b)
  let f : ℝ → ℝ := fun x ↦ if x ∈ A then 1 / 2 else 0
  let p : ℝ → ℝ := fun x ↦
    if x ∈ Ioo a b then (Nat.floor ((b - a) / (x - a)) : ℝ) + 1 else 1
  have hp_meas : Measurable p :=
    Measurable.ite measurableSet_Ioo
      ((measurable_from_nat.comp
        (Measurable.nat_floor (measurable_const.div (measurable_id.sub measurable_const)))).add
        measurable_const)
      measurable_const
  have hp_ge1 : ∀ x, 1 ≤ p x := fun x ↦ by
    dsimp [p]; split_ifs
    · linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor ((b - a) / (x - a)))]
    · exact le_rfl
  have hp_unbdd : ¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    let J : Set ℝ := Ioo (harmSeq a b (n + 1)) (harmSeq a b n)
    have hJ_sub : J ⊆ Icc a b := fun _ hx ↦
      ⟨(harmSeq_mem_Ioc hab (n + 1)).1.le.trans hx.1.le, hx.2.le.trans (harmSeq_mem_Ioc hab n).2⟩
    have hJ_gt : ∀ x ∈ J, M < p x := fun x hx ↦ by
      have hx_ioo : x ∈ Ioo a b :=
        ⟨(harmSeq_mem_Ioc hab (n + 1)).1.trans hx.1, hx.2.trans_le (harmSeq_mem_Ioc hab n).2⟩
      have hxa_lt : x - a < (b - a) / ((n : ℝ) + 1) := by
        have := hx.2; dsimp [harmSeq] at this; linarith
      have hdiv_gt : (n : ℝ) + 1 < (b - a) / (x - a) :=
        (lt_div_iff₀ (sub_pos.mpr hx_ioo.1)).mpr
          (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hxa_lt)
      have hfl : ((n + 1 : ℕ) : ℝ) ≤ (Nat.floor ((b - a) / (x - a)) : ℝ) := by
        exact_mod_cast Nat.le_floor (by exact_mod_cast hdiv_gt.le)
      have hpx : (n : ℝ) + 2 ≤ p x := by
        dsimp [p]; rw [ite_eq_left hx_ioo]; push_cast at hfl ⊢; linarith
      linarith
    have hM0 : (volume.restrict (Icc a b)) {x | ¬ p x ≤ M} = 0 := hM
    have hnull : volume.restrict (Icc a b) J = 0 :=
      measure_mono_null (fun x hx ↦ not_le_of_gt (hJ_gt x hx)) hM0
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hJ_sub,
      Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
    exact (harmSeq_strictAnti hab (Nat.lt_succ_self n)).not_ge hnull
  have hfa : f a = 0 := ite_eq_right fun ⟨n, hn⟩ ↦ (harmSeq_mem_Ioc hab n).1.ne hn.symm
  have hf_out : ∀ x ∉ Icc a b, f x = 0 := fun x hx ↦
    ite_eq_right fun ⟨n, hn⟩ ↦ hx (hn ▸ Ioc_subset_Icc_self (harmSeq_mem_Ioc hab n))
  have hfin : HasFiniteVarWBV p f a b := by
    rw [hasFiniteVarWBV_iff_lt_top]
    have hle2 : eVarWBV p f a b ≤ 2 := by
      rw [eVarWBV_le_iff]; intro P
      let S : Finset (Fin P.n) := Finset.univ.filter fun k ↦ f (P.right k) ≠ f (P.left k)
      have hzero_compl : (∑ k ∈ Finset.univ.filter (fun k ↦ ¬ f (P.right k) ≠ f (P.left k)),
          ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
            harmonicMeanExp p (P.left k) (P.right k))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have heq : f (P.right k) = f (P.left k) := not_ne_iff.mp (Finset.mem_filter.mp hk).2
          have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
            (P.mem_Icc_right k).2 hp_meas (ae_of_all _ hp_ge1)
          rw [heq, sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hq).ne',
            ENNReal.ofReal_zero]
      have hsplit : (∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
          harmonicMeanExp p (P.left k) (P.right k))) =
          ∑ k ∈ S, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
            harmonicMeanExp p (P.left k) (P.right k)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k ↦ f (P.right k) ≠ f (P.left k)), hzero_compl, add_zero]
      have hex_idx : ∀ k : Fin P.n, ∃ n : ℕ, harmSeq a b (n + 1) < P.right k := fun k ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp (harmSeq_tendsto a b)).2
          (P.right k) ((P.mem_Icc_left k).1.trans_lt (P.left_lt_right k)))
        exact ⟨N, hN (N + 1) (Nat.le_succ N)⟩
      let μ : Fin P.n → ℕ := fun k ↦ Nat.find (hex_idx k)
      have hμ_lt : ∀ k : Fin P.n, harmSeq a b (μ k + 1) < P.right k :=
        fun k ↦ Nat.find_spec (hex_idx k)
      have hμ_le : ∀ k : Fin P.n, P.right k ≤ harmSeq a b (μ k) := fun k ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le (μ k)) with hk0 | hkpos
        · rw [← hk0]; dsimp [harmSeq]; simpa using (P.mem_Icc_right k).2
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
          rw [hj]; exact not_lt.mp (Nat.find_min (hex_idx k) (show j < μ k by omega))
      have hterm_k : ∀ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
          harmonicMeanExp p (P.left k) (P.right k)) ≤ (1 / 2 : ℝ≥0∞) ^ (μ k + 1) := fun k ↦ by
        have hq_ge : (μ k : ℝ) + 1 ≤ harmonicMeanExp p (P.left k) (P.right k) := by
          refine le_harmonicMeanExp_of_forall_Ioo (P.left_lt_right k) hp_meas hp_ge1 fun t ht ↦ ?_
          have ht_ioo : t ∈ Ioo a b :=
            ⟨(P.mem_Icc_left k).1.trans_lt ht.1, ht.2.trans_le (P.mem_Icc_right k).2⟩
          have hta_lt : t - a < (b - a) / ((μ k : ℝ) + 1) := by
            have h1 := ht.2.trans_le (hμ_le k); dsimp [harmSeq] at h1; linarith
          have hdiv_gt : (μ k : ℝ) + 1 < (b - a) / (t - a) :=
            (lt_div_iff₀ (sub_pos.mpr ht_ioo.1)).mpr
              (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity :
                (0 : ℝ) < (μ k : ℝ) + 1)).mp hta_lt)
          have hfl : ((μ k + 1 : ℕ) : ℝ) ≤ (Nat.floor ((b - a) / (t - a)) : ℝ) := by
            exact_mod_cast Nat.le_floor (by exact_mod_cast hdiv_gt.le)
          dsimp [p]; rw [ite_eq_left ht_ioo]; push_cast at hfl ⊢; linarith
        have habs_le : |f (P.right k) - f (P.left k)| ≤ 1 / 2 := by
          dsimp [f]; split_ifs <;> norm_num
        have hrpow : |f (P.right k) - f (P.left k)| ^
            harmonicMeanExp p (P.left k) (P.right k) ≤ (1 / 2 : ℝ) ^ ((μ k + 1 : ℕ) : ℝ) :=
          (Real.rpow_le_rpow (abs_nonneg _) habs_le
            (zero_lt_one.trans_le (one_le_harmonicMeanExp le_rfl (P.left_lt_right k) le_rfl
              hp_meas (ae_restrict_of_forall_mem measurableSet_Icc fun x _ ↦ hp_ge1 x))).le).trans
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
              (by push_cast; exact hq_ge))
        refine (ENNReal.ofReal_le_ofReal hrpow).trans_eq ?_
        rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hcard_m : ∀ m : ℕ, (S.filter fun k ↦ μ k = m).card ≤ 2 := fun m ↦ by
        have hinjR : Function.Injective P.right :=
          P.strictMono.injective.comp (Fin.succ_injective _)
        have h1 : (Finset.univ.filter fun k : Fin P.n ↦ P.right k = harmSeq a b m).card ≤ 1 :=
          Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦
            hinjR ((Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm)
        have h2 := card_filter_mem_Ico_le_one Finset.univ P.left P.right
          (by simpa using pairwiseDisjoint_Ioo_partition P) (harmSeq a b (m + 1))
        refine (Finset.card_le_card (t :=
          (Finset.univ.filter fun k : Fin P.n ↦ P.right k = harmSeq a b m) ∪
          (Finset.univ.filter fun k : Fin P.n ↦
            P.left k ≤ harmSeq a b (m + 1) ∧ harmSeq a b (m + 1) < P.right k))
          fun k hk ↦ ?_).trans ((Finset.card_union_le _ _).trans (by omega))
        obtain ⟨hkS, rfl⟩ := Finset.mem_filter.mp hk
        have hne : f (P.right k) ≠ f (P.left k) := (Finset.mem_filter.mp hkS).2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases eq_or_lt_of_le (hμ_le k) with heq | hlt
        · exact Or.inl ⟨Finset.mem_univ _, heq⟩
        · refine Or.inr ⟨Finset.mem_univ _, ?_, hμ_lt k⟩
          by_contra hnot; push Not at hnot
          have hL_not : P.left k ∉ A := by
            rintro ⟨j, hj⟩
            rcases le_or_gt j (μ k) with hjm | hmj
            · have hle := (harmSeq_strictAnti hab).antitone hjm
              rw [hj] at hle
              exact hlt.not_ge (hle.trans (P.left_lt_right k).le)
            · have hle := (harmSeq_strictAnti hab).antitone (Nat.succ_le_of_lt hmj)
              rw [hj, Nat.succ_eq_add_one] at hle
              exact hle.not_gt hnot
          have hR_not : P.right k ∉ A := by
            rintro ⟨j, hj⟩
            rcases le_or_gt j (μ k) with hjm | hmj
            · have hle := (harmSeq_strictAnti hab).antitone hjm
              rw [hj] at hle
              exact hlt.not_ge hle
            · have hle := (harmSeq_strictAnti hab).antitone (Nat.succ_le_of_lt hmj)
              rw [hj, Nat.succ_eq_add_one] at hle
              exact hle.not_gt (hnot.trans (P.left_lt_right k))
          dsimp [f] at hne
          exact hne (by rw [ite_eq_right hR_not, ite_eq_right hL_not])
      let M : ℕ := (S.sup μ) + 1
      have hS_biUnion : S = (Finset.range M).biUnion (fun m ↦ S.filter fun k ↦ μ k = m) := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨μ k, Nat.lt_succ_of_le (Finset.le_sup hk), hk, rfl⟩,
          fun ⟨_, _, hk, _⟩ ↦ hk⟩
      have hdisj_fib : (Finset.range M : Set ℕ).PairwiseDisjoint
          (fun m ↦ S.filter fun k ↦ μ k = m) := fun _ _ _ _ hne ↦
        Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦
          hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
      rw [hsplit, hS_biUnion, Finset.sum_biUnion hdisj_fib]
      calc (∑ m ∈ Finset.range M, ∑ k ∈ S.filter (fun k ↦ μ k = m),
              ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
                harmonicMeanExp p (P.left k) (P.right k)))
          ≤ ∑ m ∈ Finset.range M, ∑ _k ∈ S.filter (fun k ↦ μ k = m),
              (1 / 2 : ℝ≥0∞) ^ (m + 1) := Finset.sum_le_sum fun m _ ↦
            Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2 ▸ hterm_k k
        _ = ∑ m ∈ Finset.range M,
              ((S.filter fun k ↦ μ k = m).card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (m + 1) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range M, 2 * (1 / 2 : ℝ≥0∞) ^ (m + 1) :=
            Finset.sum_le_sum fun m _ ↦ by gcongr; exact_mod_cast hcard_m m
        _ ≤ ∑' m : ℕ, 2 * (1 / 2 : ℝ≥0∞) ^ (m + 1) :=
            sum_le_tsum _
        _ = 2 := by
            rw [ENNReal.tsum_mul_left]; simp_rw [pow_succ']
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
              show (1 - 1 / 2 : ℝ≥0∞) = 1 / 2 from by norm_num,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    exact hle2.trans_lt (by norm_num)
  refine ⟨p, f, hp_meas, hp_ge1, hp_unbdd, hfa, hf_out, hfin, ?_⟩
  rintro ⟨R, hR⟩
  have hu_tend : Tendsto (harmSeq a b) atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨harmSeq_tendsto a b,
      Eventually.of_forall fun n ↦ (harmSeq_mem_Ioc hab n).1⟩
  have hR1 : R = 1 / 2 := tendsto_nhds_unique (hR.comp hu_tend)
    (tendsto_const_nhds.congr fun n ↦ (ite_eq_left ⟨n, rfl⟩ : f (harmSeq a b n) = 1 / 2).symm)
  let w : ℕ → ℝ := fun n ↦ a + (b - a) / ((n : ℝ) + 3 / 2)
  have hw_tend : Tendsto w atTop (𝓝[>] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
      lt_add_of_pos_right a (div_pos hba (by positivity))⟩
    simpa only [w, add_zero] using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := b - a)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 / 2 : ℝ)))))
  have hw_not_mem : ∀ n : ℕ, w n ∉ A := by
    rintro n ⟨m, hm⟩; dsimp [w, harmSeq] at hm
    have hdiv : (b - a) / ((m : ℝ) + 1) = (b - a) / ((n : ℝ) + 3 / 2) := by linarith
    have hcross : (b - a) * ((n : ℝ) + 3 / 2) = (b - a) * ((m : ℝ) + 1) :=
      (div_eq_div_iff (by positivity) (by positivity)).mp hdiv
    have hden : (n : ℝ) + 3 / 2 = (m : ℝ) + 1 := mul_left_cancel₀ hba.ne' hcross
    have hnat : 2 * m + 2 = 2 * n + 3 := by
      have h2 : ((2 * m + 2 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_injective h2
    omega
  have hR0 : R = 0 := tendsto_nhds_unique (hR.comp hw_tend)
    (tendsto_const_nhds.congr fun n ↦ (ite_eq_right (hw_not_mem n) : f (w n) = 0).symm)
  exact absurd (hR1.symm.trans hR0) (by norm_num)

/-! ### Continuum Discontinuity Locus for Unbounded Exponents -/

private noncomputable def cantorNZ : Set ℝ := cantorSet \ {0}

private noncomputable def cantorStepFun (x : ℝ) : ℝ :=
  @ite ℝ (x ∈ cantorNZ) (Classical.propDecidable _) (1 / 2) 0

private lemma cantorStepFun_zero : cantorStepFun 0 = 0 := ite_eq_right fun h ↦ h.2 rfl

private lemma cantorStepFun_of_notMem_Icc {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) :
    cantorStepFun x = 0 := ite_eq_right fun hxC ↦ hx (cantorSet_subset_unitInterval hxC.1)

private lemma abs_cantorStepFun_sub_le (x y : ℝ) : |cantorStepFun y - cantorStepFun x| ≤ 1 / 2 := by
  dsimp [cantorStepFun]
  by_cases hy : y ∈ cantorNZ <;> by_cases hx : x ∈ cantorNZ <;> simp [hy, hx]

private lemma notMem_preCantorSet_one_of_Ioo {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    x ∉ preCantorSet 1 := by
  rw [preCantorSet_succ, preCantorSet_zero]
  rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma cantorStepFun_eq_zero_of_Ioo {x : ℝ} (hx : x ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    cantorStepFun x = 0 :=
  ite_eq_right fun hxC ↦ notMem_preCantorSet_one_of_Ioo hx (Set.mem_iInter.mp hxC.1 1)

private lemma mem_preCantorSet_succ_mul_three {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3)) (n : ℕ) :
    x ∈ preCantorSet (n + 1) ↔ 3 * x ∈ preCantorSet n := by
  rw [preCantorSet_succ]
  refine ⟨?_, fun h ↦ Or.inl ⟨3 * x, h, by ring⟩⟩
  rintro (⟨y, _, hyx⟩ | ⟨y, hy, _⟩)
  · rwa [show 3 * x = y by linarith]
  · linarith [(preCantorSet_subset_unitInterval hy).1, hx.2]

private lemma mem_cantorSet_mul_three {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3)) :
    x ∈ cantorSet ↔ 3 * x ∈ cantorSet := by
  simp only [cantorSet, Set.mem_iInter]
  exact ⟨fun h n ↦ (mem_preCantorSet_succ_mul_three hx n).mp (h (n + 1)), fun h n ↦ by
    cases n with
    | zero => exact ⟨hx.1, hx.2.trans (by norm_num)⟩
    | succ n => exact (mem_preCantorSet_succ_mul_three hx n).mpr (h n)⟩

private lemma cantorStepFun_mul_three {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3)) :
    cantorStepFun (3 * x) = cantorStepFun x := by
  have hiff : 3 * x ∈ cantorNZ ↔ x ∈ cantorNZ := by
    simp only [cantorNZ, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [mem_cantorSet_mul_three hx]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, fun h0 ↦ h2 (by linarith)⟩
  dsimp [cantorStepFun]
  by_cases h : x ∈ cantorNZ
  · simp [hiff.mpr h, h]
  · simp [mt hiff.mp h, h]

private lemma mem_preCantorSet_succ_mul_three_sub_two {x : ℝ}
    (hx : x ∈ Icc (2 / 3 : ℝ) 1) (n : ℕ) :
    x ∈ preCantorSet (n + 1) ↔ 3 * x - 2 ∈ preCantorSet n := by
  rw [preCantorSet_succ]
  refine ⟨?_, fun h ↦ Or.inr ⟨3 * x - 2, h, by ring⟩⟩
  rintro (⟨y, hy, _⟩ | ⟨y, _, hyx⟩)
  · linarith [(preCantorSet_subset_unitInterval hy).2, hx.1]
  · rwa [show 3 * x - 2 = y by linarith]

private lemma mem_cantorSet_mul_three_sub_two {x : ℝ} (hx : x ∈ Icc (2 / 3 : ℝ) 1) :
    x ∈ cantorSet ↔ 3 * x - 2 ∈ cantorSet := by
  simp only [cantorSet, Set.mem_iInter]
  exact ⟨fun h n ↦ (mem_preCantorSet_succ_mul_three_sub_two hx n).mp (h (n + 1)), fun h n ↦ by
    cases n with
    | zero => exact ⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx.1, hx.2⟩
    | succ n => exact (mem_preCantorSet_succ_mul_three_sub_two hx n).mpr (h n)⟩

private lemma cantorStepFun_mul_three_sub_two {x : ℝ} (hx : x ∈ Ioc (2 / 3 : ℝ) 1) :
    cantorStepFun (3 * x - 2) = cantorStepFun x := by
  have hiff : 3 * x - 2 ∈ cantorNZ ↔ x ∈ cantorNZ := by
    simp only [cantorNZ, Set.mem_sdiff, Set.mem_singleton_iff]
    rw [mem_cantorSet_mul_three_sub_two (Ioc_subset_Icc_self hx)]
    exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, by linarith [hx.1]⟩, fun ⟨h1, _⟩ ↦ ⟨h1, by linarith [hx.1]⟩⟩
  dsimp [cantorStepFun]
  by_cases h : x ∈ cantorNZ
  · simp [hiff.mpr h, h]
  · simp [mt hiff.mp h, h]

private lemma exists_notMem_preCantorSet {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet) :
    ∃ n : ℕ, x ∉ preCantorSet n := not_forall.mp (Set.mem_iInter.not.mp hx.2)

private noncomputable def cantorExp (x : ℝ) : ℝ :=
  @dite ℝ (x ∈ Icc (0 : ℝ) 1 \ cantorSet) (Classical.propDecidable _)
    (fun hx ↦ 2 * (@Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) : ℝ))
    (fun _ ↦ 1)

private lemma natFind_pos_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet) :
    0 < @Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) := by
  by_contra h0
  have h0' : @Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) = 0 :=
    Nat.eq_zero_of_not_pos h0
  have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_notMem_preCantorSet hx)
  rw [h0', preCantorSet_zero] at hspec; exact hspec hx.1

private lemma one_le_cantorExp (x : ℝ) : 1 ≤ cantorExp x := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet
  · rw [cantorExp, dite_eq_left hx]
    have : (1 : ℝ) ≤ (@Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) : ℝ) := by
      exact_mod_cast natFind_pos_of_mem hx
    linarith
  · rw [cantorExp, dite_eq_right hx]

private lemma two_le_cantorExp_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet) :
    2 ≤ cantorExp x := by
  rw [cantorExp, dite_eq_left hx]
  have : (1 : ℝ) ≤ (@Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) : ℝ) := by
    exact_mod_cast natFind_pos_of_mem hx
  linarith

private lemma measurable_cantorExp : Measurable cantorExp := by
  classical
  let U : ℕ → Set ℝ := fun n ↦ preCantorSet n \ preCantorSet (n + 1)
  have hU_meas : ∀ n, MeasurableSet (U n) := fun n ↦
    (isClosed_preCantorSet n).measurableSet.diff (isClosed_preCantorSet (n + 1)).measurableSet
  have hU_disj : Pairwise (fun m n ↦ Disjoint (U m) (U n)) := by
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact disjoint_left.mpr fun _ hxm hxn ↦
        hxm.2 (preCantorSet_antitone (Nat.succ_le_of_lt hlt) hxn.1)
    · exact absurd rfl hmn
    · exact disjoint_left.mpr fun _ hxm hxn ↦
        hxn.2 (preCantorSet_antitone (Nat.succ_le_of_lt hgt) hxm.1)
  let P : ℕ → ℝ → ℝ := fun N x ↦ (if x ∈ Icc (0 : ℝ) 1 \ cantorSet then 0 else 1) +
    ∑ n ∈ Finset.range N, if x ∈ U n then 2 * ((n : ℝ) + 1) else 0
  have hP_meas : ∀ N, Measurable (P N) := fun N ↦
    (Measurable.ite (measurableSet_Icc.diff isClosed_cantorSet.measurableSet)
      measurable_const measurable_const).add
      (Finset.measurable_sum _ fun n _ ↦
        Measurable.ite (hU_meas n) measurable_const measurable_const)
  refine measurable_of_tendsto_metrizable hP_meas (tendsto_pi_nhds.mpr fun x ↦
    tendsto_const_nhds.congr' ?_)
  by_cases hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet
  · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (natFind_pos_of_mem hx).ne'
    have hxk : x ∈ U k := ⟨by
      cases k with
      | zero => exact hx.1
      | succ k' =>
        by_contra hnot
        exact @Nat.find_min _ (Classical.decPred _)
          (exists_notMem_preCantorSet hx) (k' + 1) (by rw [hk_eq]; omega) hnot,
      by
        have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_notMem_preCantorSet hx)
        rw [hk_eq] at hspec
        exact hspec⟩
    refine eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
    dsimp [P]
    rw [ite_eq_left hx, zero_add, Finset.sum_eq_single k
      (fun _ _ hnk ↦ ite_eq_right fun hxn ↦ disjoint_left.mp (hU_disj hnk) hxn hxk)
      (fun hk_not ↦ absurd (Finset.mem_range.mpr hN) hk_not),
      ite_eq_left hxk, cantorExp, dite_eq_left hx, hk_eq]
    push_cast; ring
  · refine Eventually.of_forall fun N ↦ ?_
    dsimp [P]
    rw [ite_eq_right hx, Finset.sum_eq_zero fun n _ ↦ ite_eq_right fun hxn ↦
      hx ⟨preCantorSet_subset_unitInterval hxn.1, fun hxC ↦
        hxn.2 (Set.mem_iInter.mp hxC (n + 1))⟩, add_zero, cantorExp, dite_eq_right hx]

private lemma cantorExp_shift {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1 \ cantorSet) (hy : y ∈ Icc (0 : ℝ) 1 \ cantorSet)
    (hstep : ∀ n : ℕ, x ∈ preCantorSet (n + 1) ↔ y ∈ preCantorSet n) :
    cantorExp x = cantorExp y + 2 := by
  have hfind : @Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx) =
      @Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hy) + 1 := by
    have hy_spec := @Nat.find_spec _ (Classical.decPred _) (exists_notMem_preCantorSet hy)
    convert (Nat.find_eq_iff (exists_notMem_preCantorSet hx)).mpr ?_
    refine ⟨by rw [hstep]; exact hy_spec,
      fun j hj hnot ↦ ?_⟩
    cases j with
    | zero => exact hnot hx.1
    | succ j =>
      exact @Nat.find_min _ (Classical.decPred _) (exists_notMem_preCantorSet hy)
        j (Nat.succ_lt_succ_iff.mp hj) (fun hyj ↦ hnot ((hstep j).mpr hyj))
  rw [cantorExp, dite_eq_left hx, cantorExp, dite_eq_left hy, hfind]; push_cast; ring

private lemma cantorExp_mul_three {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 3) \ cantorSet) :
    cantorExp x = cantorExp (3 * x) + 2 :=
  cantorExp_shift ⟨⟨hx.1.1, hx.1.2.trans (by norm_num)⟩, hx.2⟩
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      fun h ↦ hx.2 ((mem_cantorSet_mul_three hx.1).mpr h)⟩
    (mem_preCantorSet_succ_mul_three hx.1)

private lemma cantorExp_mul_three_sub_two {x : ℝ} (hx : x ∈ Icc (2 / 3 : ℝ) 1 \ cantorSet) :
    cantorExp x = cantorExp (3 * x - 2) + 2 :=
  cantorExp_shift ⟨⟨(by norm_num : (0 : ℝ) ≤ 2 / 3).trans hx.1.1, hx.1.2⟩, hx.2⟩
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      fun h ↦ hx.2 ((mem_cantorSet_mul_three_sub_two hx.1).mpr h)⟩
    (mem_preCantorSet_succ_mul_three_sub_two hx.1)

private lemma cantorExp_eq_on_dyadic_Ioo (m : ℕ) :
    ∀ x ∈ Ioo ((1 / 3 : ℝ) / 3 ^ m) ((2 / 3 : ℝ) / 3 ^ m),
      cantorExp x = 2 * ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    intro x hx; simp only [pow_zero, div_one] at hx
    have hx_icc : x ∈ Icc (0 : ℝ) 1 \ cantorSet :=
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
        fun h ↦ notMem_preCantorSet_one_of_Ioo hx (Set.mem_iInter.mp h 1)⟩
    have hfind : @Nat.find _ (Classical.decPred _) (exists_notMem_preCantorSet hx_icc) = 1 := by
      convert (Nat.find_eq_iff (exists_notMem_preCantorSet hx_icc)).mpr ?_
      exact ⟨notMem_preCantorSet_one_of_Ioo hx, fun j hj hnot ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        exact hnot hx_icc.1⟩
    rw [cantorExp, dite_eq_left hx_icc, hfind]; norm_num
  | succ m ih =>
    intro x hx
    have hpow : (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m := by ring
    have h3x : 3 * x ∈ Ioo ((1 / 3 : ℝ) / 3 ^ m) ((2 / 3 : ℝ) / 3 ^ m) := by
      rw [hpow] at hx
      exact ⟨by calc (1 / 3 : ℝ) / 3 ^ m = 3 * ((1 / 3 : ℝ) / (3 * 3 ^ m)) := by ring
          _ < 3 * x := by linarith [hx.1],
        by calc 3 * x < 3 * ((2 / 3 : ℝ) / (3 * 3 ^ m)) := by linarith [hx.2]
          _ = (2 / 3 : ℝ) / 3 ^ m := by ring⟩
    have hx_third : x ∈ Icc (0 : ℝ) (1 / 3) := by
      refine ⟨by linarith [hx.1, show (0 : ℝ) ≤ (1 / 3 : ℝ) / 3 ^ (m + 1) by positivity], ?_⟩
      have h3pow : (3 : ℝ) ≤ 3 ^ (m + 1) := by
        rw [hpow]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := m)]
      have hdiv : (2 / 3 : ℝ) / 3 ^ (m + 1) ≤ (2 / 3) / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3pow
      linarith [hx.2]
    have h3x_not : 3 * x ∉ cantorSet := fun hC ↦ by
      have h1 : cantorExp (3 * x) = 1 := by
        rw [cantorExp, dite_eq_right (fun h ↦ h.2 hC)]
      have h2 := ih (3 * x) h3x
      rw [h1] at h2
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [cantorExp_mul_three ⟨hx_third, fun h ↦ h3x_not ((mem_cantorSet_mul_three hx_third).mp h)⟩,
      ih (3 * x) h3x]; push_cast; ring

private lemma harmonicMeanExp_add_two_le {q : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hq_meas : Measurable q) (hq1 : ∀ x ∈ Icc u v, 1 ≤ q x) :
    harmonicMeanExp q u v + 2 ≤ harmonicMeanExp (fun x ↦ q x + 2) u v := by
  have hq1_ae : ∀ᵐ x ∂(volume.restrict (Icc u v)), 1 ≤ q x :=
    ae_restrict_of_forall_mem measurableSet_Icc hq1
  have hq2_ae : ∀ᵐ x ∂(volume.restrict (Icc u v)), 1 ≤ q x + 2 :=
    hq1_ae.mono fun x hx ↦ by linarith
  set H : ℝ := harmonicMeanExp q u v
  have hH1 : 1 ≤ H := one_le_harmonicMeanExp le_rfl huv le_rfl hq_meas hq1_ae
  have hH2_pos : 0 < H + 2 := by linarith
  have hvu : 0 < v - u := sub_pos.mpr huv
  have hq_int : IntervalIntegrable (fun x ↦ (q x)⁻¹) volume u v :=
    intervalIntegrable_inv_of_ae_one_le le_rfl huv.le le_rfl hq_meas hq1_ae
  have hq2_int : IntervalIntegrable (fun x ↦ (q x + 2)⁻¹) volume u v :=
    intervalIntegrable_inv_of_ae_one_le le_rfl huv.le le_rfl (hq_meas.add measurable_const) hq2_ae
  let α : ℝ := (H / (H + 2)) ^ 2
  let rhs : ℝ → ℝ := fun x ↦ (H + 2)⁻¹ + α * ((q x)⁻¹ - H⁻¹)
  have hint_le : (∫ x in u..v, (q x + 2)⁻¹) ≤ (v - u) * (H + 2)⁻¹ := by
    refine (intervalIntegral.integral_mono_on huv.le hq2_int
      ((intervalIntegrable_const (c := (H + 2)⁻¹)).add
        ((hq_int.sub (intervalIntegrable_const (c := H⁻¹))).const_mul α))
      fun x hx ↦ ?_).trans_eq ?_
    · have hqx : 0 < q x := zero_lt_one.trans_le (hq1 x hx)
      rw [← sub_nonneg, show rhs x - (q x + 2)⁻¹ =
        2 * (H - q x) ^ 2 / (q x * (q x + 2) * (H + 2) ^ 2) from by
          dsimp [rhs, α]; field_simp; ring]
      positivity
    · rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (H + 2)⁻¹))
          ((hq_int.sub (intervalIntegrable_const (c := H⁻¹))).const_mul α),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hq_int (intervalIntegrable_const (c := H⁻¹)),
        intervalIntegral.integral_const, smul_eq_mul]
      have hinv : H⁻¹ = (v - u)⁻¹ * ∫ x in u..v, (q x)⁻¹ := by
        dsimp [H]; rw [inv_inv]
      rw [hinv, ← mul_assoc, mul_inv_cancel₀ hvu.ne', one_mul, sub_self, mul_zero, add_zero]
  have hpos_avg : 0 < (v - u)⁻¹ * ∫ x in u..v, (q x + 2)⁻¹ := by
    have h1 := one_le_harmonicMeanExp le_rfl huv le_rfl (hq_meas.add measurable_const) hq2_ae
    rw [harmonicMeanExp_def] at h1; exact inv_pos.mp (zero_lt_one.trans_le h1)
  rw [harmonicMeanExp_def]
  refine (le_inv_comm₀ hpos_avg hH2_pos).mp ?_
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvu.le)).trans_eq
    (inv_mul_cancel_left₀ hvu.ne' (H + 2)⁻¹)

private lemma harmonicMeanExp_cantorExp_affine {u v c : ℝ} (huv : u < v)
    (hae : ∀ᵐ x ∂(volume.restrict (Ioo u v)), cantorExp x = cantorExp (3 * x + c) + 2) :
    harmonicMeanExp cantorExp (3 * u + c) (3 * v + c) + 2 ≤ harmonicMeanExp cantorExp u v := by
  rw [harmonicMeanExp_congr_ae_Ioo huv hae]
  have hscale : harmonicMeanExp cantorExp (3 * u + c) (3 * v + c) =
      harmonicMeanExp (fun x ↦ cantorExp (3 * x + c)) u v := by
    rw [harmonicMeanExp_def, harmonicMeanExp_def, intervalIntegral.integral_comp_mul_add
      (fun y ↦ (cantorExp y)⁻¹) (by norm_num : (3 : ℝ) ≠ 0) c, smul_eq_mul]
    congr 1
    have hvu : v - u ≠ 0 := (sub_pos.mpr huv).ne'
    have h3vu : 3 * v + c - (3 * u + c) = 3 * (v - u) := by ring
    rw [h3vu]
    field_simp [hvu]
  rw [hscale]
  exact harmonicMeanExp_add_two_le huv (measurable_cantorExp.comp (by fun_prop))
    (fun x _ ↦ one_le_cantorExp _)

private lemma rpow_le_quarter_rpow {a q₁ q₂ : ℝ} (ha0 : 0 ≤ a) (ha12 : a ≤ 1 / 2)
    (hq1 : 1 ≤ q₁) (hq12 : q₁ + 2 ≤ q₂) :
    a ^ q₂ ≤ (1 / 4) * a ^ q₁ := by
  refine (Real.rpow_le_rpow_of_exponent_ge' ha0 (ha12.trans (by norm_num))
    (by linarith) hq12).trans ?_
  rcases eq_or_lt_of_le ha0 with rfl | hapos
  · rw [Real.zero_rpow (by linarith : q₁ + 2 ≠ 0), Real.zero_rpow (by linarith : q₁ ≠ 0), mul_zero]
  · rw [Real.rpow_add hapos q₁ 2, mul_comm (1 / 4)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha0 q₁)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_left₀ ha0 ha12 2).trans (by norm_num)

private lemma cantorStepFun_term_le_quarter {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    |cantorStepFun v - cantorStepFun u| ^ harmonicMeanExp cantorExp u v ≤ 1 / 4 := by
  have hae2 : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), 2 ≤ cantorExp x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_iff.mpr (by simp [TauCeti.volume_cantorSet] :
      volume {x | ¬ (x ∉ cantorSet)} = 0)] with x hxC hxIcc
    exact two_le_cantorExp_of_mem ⟨hxIcc, hxC⟩
  have h2 : 2 ≤ harmonicMeanExp cantorExp u v :=
    le_harmonicMeanExp_of_ae_le hu huv hv measurable_cantorExp (ae_of_all _ one_le_cantorExp) hae2
  exact ((Real.rpow_le_rpow (abs_nonneg _) (abs_cantorStepFun_sub_le u v) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2)).trans (by norm_num)

private lemma cantorStepFun_disjoint_sum_le (N : ℕ) {ι : Type*}
    (S : Finset ι) (u v : ι → ℝ)
    (hdisj : (S : Set ι).PairwiseDisjoint fun s ↦ Ioo (u s) (v s))
    (hsub : ∀ s ∈ S, 0 ≤ u s ∧ u s < v s ∧ v s ≤ 1)
    (hN : ∀ s ∈ S, (Ioo (u s) (v s) ∩ (Icc (0 : ℝ) 1 \ preCantorSet N)).Nonempty)
    (hne : ∀ s ∈ S, cantorStepFun (v s) ≠ cantorStepFun (u s)) :
    (∑ s ∈ S, |cantorStepFun (v s) - cantorStepFun (u s)| ^
      harmonicMeanExp cantorExp (u s) (v s)) ≤
      (3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N) := by
  classical
  induction N generalizing ι S u v with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ by
      obtain ⟨x, _, hx⟩ := hN s hs; rw [preCantorSet_zero] at hx; exact hx.2 hx.1
    subst hS; simp
  | succ N ih =>
    let term : ℝ → ℝ → ℝ := fun x y ↦
      |cantorStepFun y - cantorStepFun x| ^ harmonicMeanExp cantorExp x y
    let P_mid : ι → Prop := fun s ↦ (Ioo (u s) (v s) ∩ Ioo (1 / 3 : ℝ) (2 / 3)).Nonempty
    let S_mid := S.filter P_mid
    let S_rem := S.filter fun s ↦ ¬ P_mid s
    let S_twoThirds := S_rem.filter fun s ↦ u s = 2 / 3
    let S_rem2 := S_rem.filter fun s ↦ u s ≠ 2 / 3
    let S_left := S_rem2.filter fun s ↦ v s ≤ 1 / 3
    let S_right := S_rem2.filter fun s ↦ ¬ (v s ≤ 1 / 3)
    have hsplit : (∑ s ∈ S, term (u s) (v s)) =
        (∑ s ∈ S_mid, term (u s) (v s)) + (∑ s ∈ S_twoThirds, term (u s) (v s)) +
        (∑ s ∈ S_left, term (u s) (v s)) + (∑ s ∈ S_right, term (u s) (v s)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S P_mid,
        ← Finset.sum_filter_add_sum_filter_not S_rem (fun s ↦ u s = 2 / 3),
        ← Finset.sum_filter_add_sum_filter_not S_rem2 (fun s ↦ v s ≤ 1 / 3)]
      ring
    have hmid_card : S_mid.card ≤ 2 := by
      have hsub_mid : S_mid ⊆
          (S.filter fun s ↦ u s ≤ 1 / 3 ∧ 1 / 3 < v s) ∪
          (S.filter fun s ↦ u s < 2 / 3 ∧ 2 / 3 ≤ v s) := by
        intro s hs
        obtain ⟨hsS, z, ⟨huz, hzv⟩, hz13, hz23⟩ := Finset.mem_filter.mp hs
        by_cases hu13 : u s ≤ 1 / 3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hu13, hz13.trans hzv⟩)
        · by_cases hv23 : 2 / 3 ≤ v s
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsS, huz.trans hz23, hv23⟩)
          · push Not at hu13 hv23
            exact absurd (by
              rw [cantorStepFun_eq_zero_of_Ioo ⟨hu13, (hsub s hsS).2.1.trans hv23⟩,
                cantorStepFun_eq_zero_of_Ioo ⟨hu13.trans (hsub s hsS).2.1, hv23⟩]) (hne s hsS)
      refine (Finset.card_le_card hsub_mid).trans ((Finset.card_union_le _ _).trans ?_)
      linarith [card_filter_mem_Ico_le_one S u v hdisj (1 / 3),
        card_filter_mem_Ioc_le_one S u v hdisj (2 / 3)]
    have hmid_sum : (∑ s ∈ S_mid, term (u s) (v s)) ≤ 1 / 2 := by
      calc (∑ s ∈ S_mid, term (u s) (v s))
          ≤ ∑ _s ∈ S_mid, (1 / 4 : ℝ) := Finset.sum_le_sum fun s hs ↦ by
            have hsS := (Finset.mem_filter.mp hs).1
            exact cantorStepFun_term_le_quarter (hsub s hsS).1 (hsub s hsS).2.1 (hsub s hsS).2.2
        _ = (S_mid.card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 4) := by gcongr; exact_mod_cast hmid_card
        _ = 1 / 2 := by norm_num
    have htwoThirds_card : S_twoThirds.card ≤ 1 := by
      refine (Finset.card_le_card (t := S.filter fun s ↦ u s ≤ 2 / 3 ∧ 2 / 3 < v s)
        fun s hs ↦ ?_).trans (card_filter_mem_Ico_le_one S u v hdisj (2 / 3))
      obtain ⟨hs', hu_eq⟩ := Finset.mem_filter.mp hs
      have hsS := (Finset.mem_filter.mp hs').1
      rw [Finset.mem_filter]
      exact ⟨hsS, hu_eq.le, hu_eq ▸ (hsub s hsS).2.1⟩
    have htwoThirds_sum : (∑ s ∈ S_twoThirds, term (u s) (v s)) ≤ 1 / 4 := by
      calc (∑ s ∈ S_twoThirds, term (u s) (v s))
          ≤ ∑ _s ∈ S_twoThirds, (1 / 4 : ℝ) := Finset.sum_le_sum fun s hs ↦ by
            have hsS := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
            exact cantorStepFun_term_le_quarter (hsub s hsS).1 (hsub s hsS).2.1 (hsub s hsS).2.2
        _ = (S_twoThirds.card : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (1 / 4) := by gcongr; exact_mod_cast htwoThirds_card
        _ = 1 / 4 := by norm_num
    have hrescaled_sum : ∀ (S' : Finset ι) (c : ℝ),
        (∀ s ∈ S', s ∈ S) →
        (∀ s ∈ S', 0 ≤ 3 * u s + c ∧ 3 * u s + c < 3 * v s + c ∧ 3 * v s + c ≤ 1) →
        (∀ s ∈ S', (Ioo (3 * u s + c) (3 * v s + c) ∩ (Icc (0 : ℝ) 1 \ preCantorSet N)).Nonempty) →
        (∀ s ∈ S', cantorStepFun (3 * u s + c) = cantorStepFun (u s) ∧
          cantorStepFun (3 * v s + c) = cantorStepFun (v s)) →
        (∀ s ∈ S', harmonicMeanExp cantorExp (3 * u s + c) (3 * v s + c) + 2 ≤
          harmonicMeanExp cantorExp (u s) (v s)) →
        (∑ s ∈ S', term (u s) (v s)) ≤ (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) := by
      intro S' c hS' hsub' hN' hf' hm'
      have hih := ih S' (fun s ↦ 3 * u s + c) (fun s ↦ 3 * v s + c)
        (fun s₁ hs₁ s₂ hs₂ hne' ↦ by
          rw [Function.onFun, disjoint_left]
          rintro y ⟨hy1a, hy1b⟩ ⟨hy2a, hy2b⟩
          have h1a : u s₁ < (y - c) / 3 :=
            (lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
          have h1b : (y - c) / 3 < v s₁ :=
            (div_lt_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
          have h2a : u s₂ < (y - c) / 3 :=
            (lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
          have h2b : (y - c) / 3 < v s₂ :=
            (div_lt_iff₀' (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
          exact disjoint_left.mp (hdisj (hS' s₁ hs₁) (hS' s₂ hs₂) hne') ⟨h1a, h1b⟩ ⟨h2a, h2b⟩)
        hsub' hN' (fun s hs ↦ by
          rw [(hf' s hs).2, (hf' s hs).1]; exact hne s (hS' s hs))
      calc (∑ s ∈ S', term (u s) (v s))
          ≤ ∑ s ∈ S', (1 / 4 : ℝ) * term (3 * u s + c) (3 * v s + c) :=
            Finset.sum_le_sum fun s hs ↦ by
              dsimp [term]
              rw [← (hf' s hs).2, ← (hf' s hs).1]
              exact rpow_le_quarter_rpow (abs_nonneg _) (abs_cantorStepFun_sub_le _ _)
                (one_le_harmonicMeanExp le_rfl (hsub' s hs).2.1 le_rfl measurable_cantorExp
                  (ae_of_all _ one_le_cantorExp)) (hm' s hs)
        _ = (1 / 4 : ℝ) * ∑ s ∈ S', term (3 * u s + c) (3 * v s + c) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) := by gcongr
    have hae_notC : ∀ᵐ x ∂volume, x ∉ cantorSet :=
      ae_iff.mpr (by simp [TauCeti.volume_cantorSet])
    have hS_left_sub : ∀ s ∈ S_left, s ∈ S ∧ v s ≤ 1 / 3 := fun s hs ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hs
      exact ⟨hs.1.1.1, hs.2⟩
    have hleft_sum : (∑ s ∈ S_left, term (u s) (v s)) ≤
        (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) := by
      refine hrescaled_sum S_left 0 (fun s hs ↦ (hS_left_sub s hs).1)
        (fun s hs ↦ by
          obtain ⟨hsS, hv13⟩ := hS_left_sub s hs
          exact ⟨by linarith [(hsub s hsS).1], by linarith [(hsub s hsS).2.1], by linarith⟩)
        (fun s hs ↦ by
          obtain ⟨hsS, hv13⟩ := hS_left_sub s hs
          obtain ⟨x, ⟨hux, hxv⟩, _, hxN⟩ := hN s hsS
          refine ⟨3 * x + 0, ⟨by linarith, by linarith⟩,
            ⟨by linarith [(hsub s hsS).1], by linarith⟩, ?_⟩
          rw [add_zero, ← mem_preCantorSet_succ_mul_three
            ⟨(hsub s hsS).1.trans hux.le, hxv.le.trans hv13⟩]
          exact hxN)
        (fun s hs ↦ by
          obtain ⟨hsS, hv13⟩ := hS_left_sub s hs
          simp only [add_zero]
          exact ⟨cantorStepFun_mul_three ⟨(hsub s hsS).1, (hsub s hsS).2.1.le.trans hv13⟩,
            cantorStepFun_mul_three ⟨(hsub s hsS).1.trans (hsub s hsS).2.1.le, hv13⟩⟩)
        (fun s hs ↦ by
          obtain ⟨hsS, hv13⟩ := hS_left_sub s hs
          obtain ⟨hu0, huv, _⟩ := hsub s hsS
          refine harmonicMeanExp_cantorExp_affine huv ?_
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [hae_notC] with x hxC hxIoo
          rw [add_zero]
          exact cantorExp_mul_three ⟨⟨hu0.trans hxIoo.1.le, hxIoo.2.le.trans hv13⟩, hxC⟩)
    have hS_right_sub : ∀ s ∈ S_right, s ∈ S ∧ 2 / 3 < u s := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hs
      obtain ⟨⟨⟨hsS, hnot_mid⟩, hu_ne⟩, hv_gt⟩ := hs
      refine ⟨hsS, ?_⟩
      by_contra hle
      have hu_lt : u s < 2 / 3 := lt_of_le_of_ne (not_lt.mp hle) hu_ne
      have hv_lt : 1 / 3 < v s := not_le.mp hv_gt
      have hmax_lt_min : max (u s) (1 / 3) < min (v s) (2 / 3) :=
        max_lt (lt_min (hsub s hsS).2.1 hu_lt) (lt_min hv_lt (by norm_num))
      let z : ℝ := (max (u s) (1 / 3) + min (v s) (2 / 3)) / 2
      have hz_gt : max (u s) (1 / 3) < z := by dsimp [z]; linarith
      have hz_lt : z < min (v s) (2 / 3) := by dsimp [z]; linarith
      exact hnot_mid ⟨z, ⟨(le_max_left _ _).trans_lt hz_gt, hz_lt.trans_le (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans_lt hz_gt, hz_lt.trans_le (min_le_right _ _)⟩⟩
    have hright_sum : (∑ s ∈ S_right, term (u s) (v s)) ≤
        (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) := by
      refine hrescaled_sum S_right (-2) (fun s hs ↦ (hS_right_sub s hs).1)
        (fun s hs ↦ by
          obtain ⟨hsS, hu23⟩ := hS_right_sub s hs
          exact ⟨by linarith, by linarith [(hsub s hsS).2.1], by linarith [(hsub s hsS).2.2]⟩)
        (fun s hs ↦ by
          obtain ⟨hsS, hu23⟩ := hS_right_sub s hs
          obtain ⟨x, ⟨hux, hxv⟩, _, hxN⟩ := hN s hsS
          refine ⟨3 * x + -2, ⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith [(hsub s hsS).2.2]⟩, ?_⟩
          rw [← sub_eq_add_neg, ← mem_preCantorSet_succ_mul_three_sub_two
            ⟨(hu23.trans hux).le, hxv.le.trans (hsub s hsS).2.2⟩]
          exact hxN)
        (fun s hs ↦ by
          obtain ⟨hsS, hu23⟩ := hS_right_sub s hs
          simp_rw [← sub_eq_add_neg]
          exact ⟨cantorStepFun_mul_three_sub_two
              ⟨hu23, (hsub s hsS).2.1.le.trans (hsub s hsS).2.2⟩,
            cantorStepFun_mul_three_sub_two
              ⟨hu23.trans (hsub s hsS).2.1, (hsub s hsS).2.2⟩⟩)
        (fun s hs ↦ by
          obtain ⟨hsS, hu23⟩ := hS_right_sub s hs
          obtain ⟨_, huv, hv1⟩ := hsub s hsS
          refine harmonicMeanExp_cantorExp_affine huv ?_
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [hae_notC] with x hxC hxIoo
          rw [← sub_eq_add_neg]
          exact cantorExp_mul_three_sub_two ⟨⟨hu23.le.trans hxIoo.1.le, hxIoo.2.le.trans hv1⟩,
            hxC⟩)
    rw [hsplit]
    calc (∑ s ∈ S_mid, term (u s) (v s)) + (∑ s ∈ S_twoThirds, term (u s) (v s)) +
          (∑ s ∈ S_left, term (u s) (v s)) + (∑ s ∈ S_right, term (u s) (v s))
        ≤ 1 / 2 + 1 / 4 + (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) +
          (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ N)) := by gcongr
      _ = (3 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (N + 1)) := by ring

private lemma eVarWBV_cantorStepFun_le_two : eVarWBV cantorExp cantorStepFun 0 1 ≤ 2 := by
  rw [eVarWBV_le_iff]; intro P
  let S : Finset (Fin P.n) :=
    Finset.univ.filter fun k ↦ cantorStepFun (P.right k) ≠ cantorStepFun (P.left k)
  have hsplit : (∑ k : Fin P.n, ENNReal.ofReal (|cantorStepFun (P.right k) -
      cantorStepFun (P.left k)| ^ harmonicMeanExp cantorExp (P.left k) (P.right k))) =
      ∑ k ∈ S, ENNReal.ofReal (|cantorStepFun (P.right k) -
        cantorStepFun (P.left k)| ^ harmonicMeanExp cantorExp (P.left k) (P.right k)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k ↦ cantorStepFun (P.right k) ≠ cantorStepFun (P.left k))]
    have hzero : (∑ k ∈ Finset.univ.filter
        (fun k ↦ ¬ cantorStepFun (P.right k) ≠ cantorStepFun (P.left k)),
        ENNReal.ofReal (|cantorStepFun (P.right k) - cantorStepFun (P.left k)| ^
          harmonicMeanExp cantorExp (P.left k) (P.right k))) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have heq : cantorStepFun (P.right k) = cantorStepFun (P.left k) :=
          not_not.mp (Finset.mem_filter.mp hk).2
        have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
          (P.mem_Icc_right k).2 measurable_cantorExp (ae_of_all _ one_le_cantorExp)
        rw [heq, sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hq).ne',
          ENNReal.ofReal_zero]
    rw [hzero, add_zero]
  have hex_N : ∀ k : Fin P.n, ∃ n : ℕ,
      (Ioo (P.left k) (P.right k) ∩ (Icc (0 : ℝ) 1 \ preCantorSet n)).Nonempty := fun k ↦ by
    have hnot_sub : ¬ (Ioo (P.left k) (P.right k) ⊆ cantorSet) := fun hsub ↦ by
      have hvol : volume (Ioo (P.left k) (P.right k)) = 0 :=
        measure_mono_null hsub TauCeti.volume_cantorSet
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
      exact (P.left_lt_right k).not_ge hvol
    obtain ⟨x, hxIoo, hxC⟩ := Set.not_subset.mp hnot_sub
    have hx01 : x ∈ Icc (0 : ℝ) 1 :=
      ⟨(P.mem_Icc_left k).1.trans hxIoo.1.le, hxIoo.2.le.trans (P.mem_Icc_right k).2⟩
    obtain ⟨n, hn⟩ := exists_notMem_preCantorSet ⟨hx01, hxC⟩
    exact ⟨n, x, hxIoo, hx01, hn⟩
  choose ν hν using hex_N
  let N : ℕ := Finset.univ.sup ν
  have hreal_sum : (∑ k ∈ S, |cantorStepFun (P.right k) - cantorStepFun (P.left k)| ^
      harmonicMeanExp cantorExp (P.left k) (P.right k)) ≤ 2 := by
    refine (cantorStepFun_disjoint_sum_le N S P.left P.right
      ((pairwiseDisjoint_Ioo_partition P).subset (Set.subset_univ _))
      (fun k _ ↦ ⟨(P.mem_Icc_left k).1, P.left_lt_right k, (P.mem_Icc_right k).2⟩)
      (fun k _ ↦ by
        obtain ⟨x, hxIoo, hx01, hxn⟩ := hν k
        exact ⟨x, hxIoo, hx01, fun hxN ↦
          hxn (preCantorSet_antitone (Finset.le_sup (Finset.mem_univ k)) hxN)⟩)
      (fun k hk ↦ (Finset.mem_filter.mp hk).2)).trans ?_
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ N by positivity]
  rw [hsplit, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  exact (ENNReal.ofReal_le_ofReal hreal_sum).trans_eq (ENNReal.ofReal_ofNat 2)

private lemma card_not_continuousWithinAt_cantorStepFun :
    Cardinal.mk {x : Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt cantorStepFun (Icc 0 1) x} =
      Cardinal.continuum := by
  let D : Type := {x : Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt cantorStepFun (Icc 0 1) x}
  have hle : Cardinal.mk D ≤ Cardinal.continuum := by
    rw [← Cardinal.mk_real]
    exact Cardinal.mk_le_of_injective (f := fun z : D ↦ z.val.val) fun x y h ↦
      Subtype.ext (Subtype.ext h)
  have hdisc : ∀ x ∈ cantorNZ, ¬ ContinuousWithinAt cantorStepFun (Icc 0 1) x := by
    intro x hx hcont
    have hx01 : x ∈ Icc (0 : ℝ) 1 := cantorSet_subset_unitInterval hx.1
    have hx_pos : 0 < x := lt_of_le_of_ne hx01.1 (Ne.symm hx.2)
    have hex_y : ∀ n : ℕ, ∃ y ∈ Ioo (max 0 (x - 1 / ((n : ℝ) + 1))) x, y ∉ cantorSet := by
      intro n
      have hlt : max 0 (x - 1 / ((n : ℝ) + 1)) < x := max_lt hx_pos (sub_lt_self x (by positivity))
      by_contra hnot
      have hvol : volume (Ioo (max 0 (x - 1 / ((n : ℝ) + 1))) x) = 0 :=
        measure_mono_null (fun y hy ↦ by_contra fun hyC ↦ hnot ⟨y, hy, hyC⟩)
          TauCeti.volume_cantorSet
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
      exact hlt.not_ge hvol
    choose y hyIoo hyC using hex_y
    have hy_tend : Tendsto y atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (hyIoo n).1.le) (fun n ↦ (hyIoo n).2.le)
      have hsub_tend : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hdiv
      simpa only [max_eq_right hx01.1] using (tendsto_const_nhds (x := (0 : ℝ))).max hsub_tend
    have hy_within : Tendsto y atTop (𝓝[Icc 0 1] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hy_tend, Eventually.of_forall fun n ↦
        ⟨(le_max_left _ _).trans (hyIoo n).1.le, (hyIoo n).2.le.trans hx01.2⟩⟩
    have h1 : Tendsto (cantorStepFun ∘ y) atTop (𝓝 (1 / 2 : ℝ)) := by
      have hfx : cantorStepFun x = 1 / 2 := ite_eq_left hx
      rw [← hfx]; exact hcont.tendsto.comp hy_within
    have h0 : Tendsto (cantorStepFun ∘ y) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr fun n ↦
        (ite_eq_right fun (h : y n ∈ cantorNZ) ↦ absurd h.1 (hyC n)).symm
    exact absurd (tendsto_nhds_unique h0 h1) (by norm_num)
  have hge_nz : Cardinal.continuum ≤ Cardinal.mk cantorNZ := by
    have hcantor_card : Cardinal.mk cantorSet = Cardinal.continuum := by
      rw [Cardinal.mk_congr cantorSetEquivNatToBool, Cardinal.mk_arrow, Cardinal.mk_bool,
        Cardinal.mk_nat]
      simp
    have hsub_ins : cantorSet ⊆ insert (0 : ℝ) cantorNZ := fun x hx ↦ by
      by_cases h0 : x = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hx, h0⟩
    have hle_add : Cardinal.continuum ≤ Cardinal.mk cantorNZ + 1 := by
      rw [← hcantor_card]
      exact (Cardinal.mk_le_mk_of_subset hsub_ins).trans Cardinal.mk_insert_le
    have hinf : Cardinal.aleph0 ≤ Cardinal.mk cantorNZ := by
      by_contra hlt
      exact (lt_of_le_of_lt hle_add (Cardinal.add_lt_aleph0 (not_le.mp hlt)
        Cardinal.one_lt_aleph0)).not_ge Cardinal.aleph0_le_continuum
    rwa [Cardinal.add_one_of_aleph0_le hinf] at hle_add
  have hge : Cardinal.continuum ≤ Cardinal.mk D :=
    hge_nz.trans (Cardinal.mk_le_of_injective (f := fun x : cantorNZ ↦
      (⟨⟨x.val, cantorSet_subset_unitInterval x.property.1⟩, hdisc x.val x.property⟩ : D))
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : D ↦ z.val.val) h))
  exact le_antisymm hle hge

/-- For every `a < b`, there exist a measurable exponent `p ≥ 1` that is essentially unbounded on
`[a, b]` and a function `f` vanishing at `a` and outside `[a, b]` with `HasFiniteVarWBV p f a b`
whose relative discontinuity locus on `Set.Icc a b` has cardinality `Cardinal.continuum`. -/
theorem exists_unbounded_wbv_continuum_discontinuities {a b : ℝ} (hab : a < b) :
    ∃ p f : ℝ → ℝ,
      Measurable p ∧
      (∀ x, 1 ≤ p x) ∧
      (¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), p x ≤ M) ∧
      f a = 0 ∧
      (∀ x ∉ Set.Icc a b, f x = 0) ∧
      HasFiniteVarWBV p f a b ∧
      Cardinal.mk {x : Set.Icc a b | ¬ ContinuousWithinAt f (Set.Icc a b) x} =
        Cardinal.continuum := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun x ↦ (x - a) / (b - a)
  let ψ : ℝ → ℝ := fun y ↦ a + (b - a) * y
  have hψφ : ∀ x, ψ (φ x) = x := fun x ↦ by dsimp [φ, ψ]; field_simp; ring
  have hφψ : ∀ y, φ (ψ y) = y := fun y ↦ by dsimp [φ, ψ]; field_simp; ring
  have hφ_icc : ∀ x, x ∈ Icc a b ↔ φ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    dsimp [φ]; rw [mem_Icc, mem_Icc, le_div_iff₀ hba, div_le_one hba]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  let p : ℝ → ℝ := fun x ↦ cantorExp (φ x)
  let f : ℝ → ℝ := fun x ↦ cantorStepFun (φ x)
  have hp_meas : Measurable p := measurable_cantorExp.comp (by fun_prop)
  have hp_ge1 : ∀ x, 1 ≤ p x := fun x ↦ one_le_cantorExp (φ x)
  have hp_unbdd : ¬ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M := by
    rintro ⟨M, hM⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (M / 2)
    let J₀ : Set ℝ := Ioo ((1 / 3 : ℝ) / 3 ^ m) ((2 / 3 : ℝ) / 3 ^ m)
    let J : Set ℝ := Ioo (ψ ((1 / 3 : ℝ) / 3 ^ m)) (ψ ((2 / 3 : ℝ) / 3 ^ m))
    have hJ₀_sub : J₀ ⊆ Icc (0 : ℝ) 1 := fun y hy ↦ by
      have hpow1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      have hdiv1 : (2 / 3 : ℝ) / 3 ^ m ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < 3 ^ m)).mpr (by linarith)
      exact ⟨by linarith [hy.1, show (0 : ℝ) ≤ (1 / 3 : ℝ) / 3 ^ m by positivity],
        hy.2.le.trans hdiv1⟩
    have hJ_mem : ∀ x ∈ J, φ x ∈ J₀ := fun x hx ↦ by
      dsimp [J, ψ] at hx
      refine ⟨?_, ?_⟩
      · have : a + (b - a) * ((1 / 3 : ℝ) / 3 ^ m) < a + (b - a) * φ x := by
          simpa [ψ, hψφ] using hx.1
        nlinarith
      · have : a + (b - a) * φ x < a + (b - a) * ((2 / 3 : ℝ) / 3 ^ m) := by
          simpa [ψ, hψφ] using hx.2
        nlinarith
    have hJ_sub : J ⊆ Icc a b := fun x hx ↦ (hφ_icc x).mpr (hJ₀_sub (hJ_mem x hx))
    have hsub_not : J ⊆ {x | ¬ (x ∈ Icc a b → p x ≤ M)} := fun x hx h ↦ by
      have hpx : p x = 2 * ((m : ℝ) + 1) := cantorExp_eq_on_dyadic_Ioo m (φ x) (hJ_mem x hx)
      linarith [h (hJ_sub hx)]
    have hnull : volume J = 0 :=
      measure_mono_null hsub_not (ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hM))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hnull
    have hlt : ψ ((1 / 3 : ℝ) / 3 ^ m) < ψ ((2 / 3 : ℝ) / 3 ^ m) := by
      dsimp [ψ]
      have : (1 / 3 : ℝ) / 3 ^ m < (2 / 3 : ℝ) / 3 ^ m :=
        div_lt_div_of_pos_right (by norm_num) (by positivity)
      nlinarith
    exact hlt.not_ge hnull
  have hfa : f a = 0 := by dsimp [f, φ]; rw [sub_self, zero_div]; exact cantorStepFun_zero
  have hf_out : ∀ x ∉ Icc a b, f x = 0 := fun x hx ↦
    cantorStepFun_of_notMem_Icc (mt (hφ_icc x).mpr hx)
  have hfin : HasFiniteVarWBV p f a b := by
    rw [hasFiniteVarWBV_iff_lt_top]
    have hle : eVarWBV p f a b ≤ eVarWBV cantorExp cantorStepFun 0 1 := by
      rw [eVarWBV_le_iff]; intro P
      let P₀ : Partition 0 1 :=
        { n := P.n, hn := P.hn, pts := fun i ↦ φ (P.pts i)
          strictMono := fun i j hij ↦ by
            dsimp [φ]; exact div_lt_div_of_pos_right (sub_lt_sub_right (P.strictMono hij) a) hba
          left_eq := by dsimp [φ]; rw [P.left_eq, sub_self, zero_div]
          right_eq := by dsimp [φ]; rw [P.right_eq, div_self hba.ne'] }
      have hmean_eq : ∀ k : Fin P.n,
          harmonicMeanExp p (P.left k) (P.right k) =
          harmonicMeanExp cantorExp (P₀.left k) (P₀.right k) := fun k ↦ by
        rw [harmonicMeanExp_def, harmonicMeanExp_def]
        have hL0 : P₀.left k = φ (P.left k) := rfl
        have hR0 : P₀.right k = φ (P.right k) := rfl
        rw [hL0, hR0]
        have hint : (∫ x in P.left k..P.right k, (p x)⁻¹) =
            (b - a) * ∫ y in φ (P.left k)..φ (P.right k), (cantorExp y)⁻¹ := by
          have hfun : (fun x ↦ (p x)⁻¹) =
              fun x ↦ (cantorExp ((b - a)⁻¹ * x - a / (b - a)))⁻¹ := by
            ext x; dsimp [p, φ]; congr 2; field_simp
          have hboundL : (b - a)⁻¹ * P.left k - a / (b - a) = φ (P.left k) := by
            dsimp [φ]; field_simp
          have hboundR : (b - a)⁻¹ * P.right k - a / (b - a) = φ (P.right k) := by
            dsimp [φ]; field_simp
          rw [hfun, intervalIntegral.integral_comp_mul_sub (fun y ↦ (cantorExp y)⁻¹)
            (inv_ne_zero hba.ne') (a / (b - a)), inv_inv, smul_eq_mul, hboundL, hboundR]
        rw [hint]; congr 1; dsimp [φ]; field_simp; ring
      calc (∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
              harmonicMeanExp p (P.left k) (P.right k)))
          = ∑ k : Fin P₀.n, ENNReal.ofReal (|cantorStepFun (P₀.right k) -
              cantorStepFun (P₀.left k)| ^
              harmonicMeanExp cantorExp (P₀.left k) (P₀.right k)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hmean_eq k]; rfl
        _ ≤ eVarWBV cantorExp cantorStepFun 0 1 := sum_le_eVarWBV cantorExp cantorStepFun P₀
    exact (hle.trans eVarWBV_cantorStepFun_le_two).trans_lt (by norm_num)
  have hcard : Cardinal.mk {x : Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} =
      Cardinal.continuum := by
    let e : ℝ ≃ₜ ℝ :=
      { toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    have hcont_iff : ∀ x : Icc a b,
        ContinuousWithinAt f (Icc a b) x.val ↔
        ContinuousWithinAt cantorStepFun (Icc 0 1) (φ x.val) := by
      intro x
      refine ⟨fun hx ↦ ?_, fun hy ↦
        hy.comp e.continuous.continuousWithinAt (fun z hz ↦ (hφ_icc z).mp hz)⟩
      have hx' : ContinuousWithinAt f (Icc a b) (e.symm (φ x.val)) := by simpa [e, hψφ] using hx
      have hcomp : ContinuousWithinAt (f ∘ e.symm) (Icc 0 1) (φ x.val) :=
        hx'.comp e.symm.continuous.continuousWithinAt
          (fun y hy ↦ (hφ_icc (e.symm y)).mpr (by simpa [e, hφψ] using hy))
      refine hcomp.congr (fun y _ ↦ ?_) ?_ <;> · dsimp [f, e]; rw [hφψ]
    let equivD : {x : Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} ≃
        {y : Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt cantorStepFun (Icc 0 1) y} :=
      { toFun := fun x ↦ ⟨⟨φ x.val.val, (hφ_icc x.val.val).mp x.val.property⟩, mt
          (hcont_iff x.val).mpr x.property⟩
        invFun := fun y ↦ ⟨⟨ψ y.val.val, (hφ_icc (ψ y.val.val)).mpr
            (by simp [hφψ, y.val.property])⟩,
          fun h ↦ y.property (by simpa [hφψ] using (hcont_iff _).mp h)⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (hψφ x.val.val))
        right_inv := fun y ↦ Subtype.ext (Subtype.ext (hφψ y.val.val)) }
    rw [Cardinal.mk_congr equivD, card_not_continuousWithinAt_cantorStepFun]
  exact ⟨p, f, hp_meas, hp_ge1, hp_unbdd, hfa, hf_out, hfin, hcard⟩

end

end VariableWiener
