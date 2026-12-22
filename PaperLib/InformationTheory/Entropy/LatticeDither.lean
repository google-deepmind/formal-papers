module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import TauCeti.Probability.Renewal.Lattice.Basic

/-!
# Real-Line Lattice Laws, Countable Discrete Convolution, and Uniform Dithering

Real-line lattice probability laws, maximal lattice spans, arithmetic subgroup generation, Bézout
adjacent-atom block sums, countable discrete Shannon entropy invariance, conditioning, convolution
monotonicity, and the uniform-dithering Massey–Bobkov–Rioul lattice entropy bound.

## Main declarations
- `HasLatticeSpan`, `HasMaximalLatticeSpan`, `IsRealLatticeLaw`, `uniformCenteredMeasure`.
- `HasMaximalLatticeSpan.map_sum_range_iid`, `shannonEntropy_le_shannonEntropy_conv`,
  `sum_mul_shannonEntropy_cond_le`, `diffEntropy_conv_uniformCenteredMeasure`,
  `toReal_shannonEntropy_add_log_le`, `toReal_shannonEntropy_add_log_lt`.

## References

* Lampros Gavalakis, Ioannis Kontoyiannis, *Entropy and the Discrete Central Limit Theorem*,
  arXiv:2106.00514 (2021) (source licensed under CC0 1.0).
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory
section RealLatticeLaws
variable {μ ν : Measure ℝ} {a h h' : ℝ}
/-- A measure `μ` on `ℝ` has *lattice span* `h` if `0 < h` and `μ` concentrates on `a + ℤ h`. -/
def HasLatticeSpan (μ : Measure ℝ) (h : ℝ) : Prop :=
  0 < h ∧ ∃ a : ℝ, ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)

lemma hasLatticeSpan_def (μ : Measure ℝ) (h : ℝ) : HasLatticeSpan μ h =
    (0 < h ∧ ∃ a : ℝ, ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) := rfl

@[simp, grind =] theorem hasLatticeSpan_iff : HasLatticeSpan μ h ↔
    0 < h ∧ ∃ a : ℝ, ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h) := Iff.rfl

/-- `μ` has *maximal lattice span* `h` if `h` is greatest in `{h' : ℝ | HasLatticeSpan μ h'}`. -/
def HasMaximalLatticeSpan (μ : Measure ℝ) (h : ℝ) : Prop := IsGreatest {h' | HasLatticeSpan μ h'} h

lemma hasMaximalLatticeSpan_def (μ : Measure ℝ) (h : ℝ) :
    HasMaximalLatticeSpan μ h = IsGreatest {h' : ℝ | HasLatticeSpan μ h'} h := rfl

@[simp, grind =] theorem hasMaximalLatticeSpan_iff :
    HasMaximalLatticeSpan μ h ↔ HasLatticeSpan μ h ∧ ∀ h' : ℝ, HasLatticeSpan μ h' → h' ≤ h :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hh' ↦ h₂ hh'⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ hh' ↦ h₂ _ hh'⟩⟩

/-- A Borel measure `μ` on `ℝ` is a *real lattice law* if it admits some positive lattice span. -/
def IsRealLatticeLaw (μ : Measure ℝ) : Prop := ∃ h : ℝ, HasLatticeSpan μ h

lemma isRealLatticeLaw_def (μ : Measure ℝ) : IsRealLatticeLaw μ = ∃ h, HasLatticeSpan μ h := rfl

@[simp, grind =] theorem isRealLatticeLaw_iff : IsRealLatticeLaw μ ↔ ∃ h, HasLatticeSpan μ h :=
  Iff.rfl

/-- Every lattice span is strictly positive. -/
theorem HasLatticeSpan.pos (hμ : HasLatticeSpan μ h) : 0 < h := hμ.1

/-- Any measure with a lattice span is a real lattice law. -/
theorem HasLatticeSpan.isRealLatticeLaw (hμ : HasLatticeSpan μ h) : IsRealLatticeLaw μ := ⟨h, hμ⟩

/-- A maximal lattice span is a lattice span. -/
theorem HasMaximalLatticeSpan.hasLatticeSpan (hm : HasMaximalLatticeSpan μ h) :
    HasLatticeSpan μ h := hm.1

/-- Every maximal lattice span is strictly positive. -/
theorem HasMaximalLatticeSpan.pos (hm : HasMaximalLatticeSpan μ h) : 0 < h := hm.1.1

/-- A maximal lattice span dominates every lattice span of `μ`. -/
theorem HasMaximalLatticeSpan.le_of_hasLatticeSpan (hm : HasMaximalLatticeSpan μ h)
    (hh' : HasLatticeSpan μ h') : h' ≤ h := hm.2 hh'

/-- Any measure admitting a maximal lattice span is a real lattice law. -/
theorem HasMaximalLatticeSpan.isRealLatticeLaw (hm : HasMaximalLatticeSpan μ h) :
    IsRealLatticeLaw μ := ⟨h, hm.1⟩

private lemma isClosed_range_add_intCast_mul (a : ℝ) (hh : h ≠ 0) :
    IsClosed (Set.range fun k : ℤ ↦ a + (k : ℝ) * h) := by
  rw [show (Set.range fun k : ℤ ↦ a + (k : ℝ) * h) = ((Homeomorph.mulRight₀ h hh).trans
    (Homeomorph.addLeft a)) '' Set.range ((↑) : ℤ → ℝ) by ext x; simp [add_comm a]]
  exact (((Homeomorph.mulRight₀ h hh).trans (Homeomorph.addLeft a)).isClosedMap) _
    Real.isClosed_range_intCast

/-- **Topological support characterization** of `HasLatticeSpan`. -/
theorem hasLatticeSpan_iff_support_subset : HasLatticeSpan μ h ↔
    0 < h ∧ ∃ a : ℝ, μ.support ⊆ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h) :=
  ⟨fun ⟨hh, a, hae⟩ ↦ ⟨hh, a, Measure.support_subset_of_isClosed
      (isClosed_range_add_intCast_mul a hh.ne') hae⟩, fun ⟨hh, a, hsub⟩ ↦ ⟨hh, a,
      ae_iff.2 (measure_mono_null (Set.compl_subset_compl.2 hsub) Measure.support_mem_ae)⟩⟩

private lemma mem_range_of_ae_mem_of_singleton_ne_zero {S : Set ℝ} {x₀ : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ S) (hx₀ : μ {x₀} ≠ 0) : x₀ ∈ S := by
  by_contra hnot; exact hx₀ (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae))

/-- **Coset anchor independence**: if `μ` concentrates on `a + ℤ h` and `μ {x₀} ≠ 0`, then
`a + ℤ h = x₀ + ℤ h`. -/
theorem range_lattice_eq_of_measure_singleton_ne_zero {x₀ : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) (hx₀ : μ {x₀} ≠ 0) :
    Set.range (fun k : ℤ ↦ a + (k : ℝ) * h) = Set.range (fun k : ℤ ↦ x₀ + (k : ℝ) * h) := by
  obtain ⟨k₀, rfl⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae hx₀; ext y
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k - k₀, by rw [← hk]; push_cast; ring⟩,
    fun ⟨k, hk⟩ ↦ ⟨k₀ + k, by rw [← hk]; push_cast; ring⟩⟩

private lemma injective_lattice_map (a : ℝ) (hh : h ≠ 0) :
    Function.Injective (fun k : ℤ ↦ a + (k : ℝ) * h) := fun _ _ heq ↦
  Int.cast_injective (mul_right_cancel₀ hh (add_left_cancel heq))

private lemma measure_eq_sum_dirac_of_ae_mem_range_injective {ι : Type*} [Countable ι]
    {x : ι → ℝ} (hinj : Function.Injective x) (hae : ∀ᵐ z ∂μ, z ∈ Set.range x) :
    μ = Measure.sum (fun i : ι ↦ μ {x i} • Measure.dirac (x i)) := by
  set S : Set ℝ := Set.range x; have hcompl : μ Sᶜ = 0 := ae_iff.1 hae
  ext E hE; rw [Measure.sum_apply _ hE]; conv_lhs => rw [← Set.inter_union_compl E S]
  rw [measure_union (disjoint_compl_right.mono Set.inter_subset_right Set.inter_subset_right)
    (hE.inter (Set.countable_range x).measurableSet.compl),
    measure_mono_null Set.inter_subset_right hcompl, add_zero,
    show E ∩ S = ⋃ i : ι, E ∩ {x i} by ext z; simp [S, eq_comm],
    measure_iUnion (f := fun i : ι ↦ E ∩ {x i}) (fun i₁ i₂ hne ↦ Set.disjoint_left.2
      fun z ⟨_, hz₁⟩ ⟨_, hz₂⟩ ↦ hinj.ne hne (hz₁.symm.trans hz₂))
      (fun i ↦ hE.inter (measurableSet_singleton (x i)))]
  exact tsum_congr fun i ↦ by by_cases hxi : x i ∈ E <;> simp [Measure.dirac_apply' _ hE, hxi]

/-- **Pure-point decomposition** of a measure concentrated on `a + ℤ h` (`h ≠ 0`). -/
theorem measure_eq_sum_dirac_of_ae_mem_range_lattice (hh : h ≠ 0)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    μ = Measure.sum (fun k : ℤ ↦ μ {a + (k : ℝ) * h} • Measure.dirac (a + (k : ℝ) * h)) :=
  measure_eq_sum_dirac_of_ae_mem_range_injective (injective_lattice_map a hh) hae

private lemma hasSum_toReal_of_tsum_eq {ι : Type*} {f : ι → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ i, f i ≠ ⊤)
    (hc : c ≠ ⊤) (heq : (∑' i, f i) = c) : HasSum (fun i ↦ (f i).toReal) c.toReal :=
  (show (∑' i, (f i).toReal) = c.toReal by rw [← ENNReal.tsum_toReal_eq hf, heq]) ▸
    ENNReal.hasSum_toReal (heq ▸ hc)

/-- For `[IsProbabilityMeasure μ]` on `a + ℤ h` (`h ≠ 0`), atom probabilities sum to `1`. -/
theorem hasSum_measureReal_lattice_eq_one [IsProbabilityMeasure μ] (hh : h ≠ 0)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    HasSum (fun k : ℤ ↦ μ.real {a + (k : ℝ) * h}) 1 := by
  have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ)
    (measure_eq_sum_dirac_of_ae_mem_range_lattice hh hae)
  simp only [measure_univ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at hu
  simpa only [Measure.real, ENNReal.toReal_one] using
    hasSum_toReal_of_tsum_eq (fun _ ↦ measure_ne_top μ _) ENNReal.one_ne_top hu.symm

/-- For `[IsProbabilityMeasure μ]` on `a + ℤ h` (`h ≠ 0`), `∑' k : ℤ, μ.real {a + k * h} = 1`. -/
theorem tsum_measureReal_lattice_eq_one [IsProbabilityMeasure μ] (hh : h ≠ 0)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    (∑' k : ℤ, μ.real {a + (k : ℝ) * h}) = 1 := (hasSum_measureReal_lattice_eq_one hh hae).tsum_eq

private lemma hasLatticeSpan_of_forall_atom (hlat : IsRealLatticeLaw μ) (hh : 0 < h) (a : ℝ)
    (hatom : ∀ x : ℝ, μ {x} ≠ 0 → x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    HasLatticeSpan μ h := by
  obtain ⟨_, _, _, hae₀⟩ := hlat
  set S := Set.range _; have hS : S.Countable := Set.countable_range _
  set L := Set.range (fun k : ℤ ↦ a + (k : ℝ) * h); refine ⟨hh, a, ?_⟩
  have hdiff_null : μ (S \ L) = 0 := by
    rw [show S \ L = ⋃ x ∈ S \ L, ({x} : Set ℝ) by ext y; simp,
      measure_biUnion_null_iff (hS.mono Set.sdiff_subset)]
    exact fun x hx ↦ by_contra fun hx0 ↦ hx.2 (hatom x hx0)
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (ae_iff.1 hae₀) hdiff_null)
  by_cases hxS : x ∈ S <;> [exact Or.inr ⟨hxS, hx⟩; exact Or.inl hxS]

/-- **Bridge from half-line renewal lattice spans (`TauCeti`)** to `HasLatticeSpan`. -/
theorem HasLatticeSpan.of_isLatticeSpan {μ₀ : Measure ℝ≥0} {a₀ : ℝ≥0} (h₀ : μ₀.IsLatticeSpan a₀) :
    HasLatticeSpan (μ₀.map (fun x : ℝ≥0 ↦ (x : ℝ))) (a₀ : ℝ) := by
  refine ⟨NNReal.coe_pos.2 h₀.pos, 0, (ae_map_iff
    (p := (· ∈ Set.range fun k : ℤ ↦ (0 : ℝ) + (k : ℝ) * (a₀ : ℝ))) (by fun_prop)
    (Set.countable_range _).measurableSet).2 ?_⟩
  filter_upwards [h₀.ae_mem_range] with x ⟨n, hn⟩; exact ⟨(n : ℤ), by rw [← hn]; simp⟩

/-- **Bridge from half-line lattice measures (`TauCeti`)** to `IsRealLatticeLaw`. -/
theorem IsRealLatticeLaw.of_isLattice {μ₀ : Measure ℝ≥0} (h₀ : μ₀.IsLattice) :
    IsRealLatticeLaw (μ₀.map (fun x : ℝ≥0 ↦ (x : ℝ))) :=
  let ⟨a₀, ha₀⟩ := Measure.isLattice_iff.1 h₀; ⟨(a₀ : ℝ), HasLatticeSpan.of_isLatticeSpan ha₀⟩

/-- Maximal lattice spans are unique whenever they exist. -/
theorem HasMaximalLatticeSpan.unique (h1 : HasMaximalLatticeSpan μ h)
    (h2 : HasMaximalLatticeSpan μ h') : h = h' := IsGreatest.unique h1 h2

private lemma hasLatticeSpan_dirac (c : ℝ) (hh : 0 < h) : HasLatticeSpan (Measure.dirac c) h :=
  ⟨hh, c, by rw [ae_dirac_eq]; exact ⟨0, by simp⟩⟩

/-- Every Dirac measure `δ_c` on `ℝ` is a real lattice law. -/
theorem isRealLatticeLaw_dirac (c : ℝ) : IsRealLatticeLaw (Measure.dirac c) :=
  ⟨1, hasLatticeSpan_dirac c zero_lt_one⟩

/-- No Dirac measure `δ_c` on `ℝ` admits a maximal lattice span. -/
theorem not_hasMaximalLatticeSpan_dirac (c h : ℝ) : ¬ HasMaximalLatticeSpan (Measure.dirac c) h :=
  fun hm ↦ by linarith [hm.le_of_hasLatticeSpan (hasLatticeSpan_dirac c (mul_pos two_pos hm.pos)),
    hm.pos]

/-- A measure admitting a maximal lattice span cannot equal any Dirac point mass. -/
theorem HasMaximalLatticeSpan.ne_dirac (hm : HasMaximalLatticeSpan μ h) (c : ℝ) :
    μ ≠ Measure.dirac c := by rintro rfl; exact not_hasMaximalLatticeSpan_dirac c h hm

/-- Square-integrable probability laws with maximal lattice span have positive variance. -/
theorem HasMaximalLatticeSpan.variance_pos [IsProbabilityMeasure μ] (hm : HasMaximalLatticeSpan μ h)
    (h2 : MemLp id 2 μ) : 0 < Var[id; μ] := (variance_nonneg id μ).eq_or_lt.elim (fun h0 ↦
  (hm.ne_dirac _ (InformationTheory.eq_dirac_of_variance_id_eq_zero h2 h0.symm)).elim) id

private lemma not_isRealLatticeLaw_of_nullSingletonClass (μ : Measure ℝ) [NullSingletonClass μ]
    [NeZero μ] : ¬ IsRealLatticeLaw μ := fun ⟨h, _, a, hae⟩ ↦
  NeZero.ne μ <| Measure.measure_univ_eq_zero.1 <| by
    rw [← Set.union_compl_self (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)]
    exact measure_union_null ((Set.countable_range _).measure_zero μ) (ae_iff.1 hae)

/-- For `v ≠ 0`, `gaussianReal m v` is not a real lattice law. -/
theorem not_isRealLatticeLaw_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ IsRealLatticeLaw (gaussianReal m v) :=
  have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  not_isRealLatticeLaw_of_nullSingletonClass (gaussianReal m v)

/-- Symmetric Bernoulli law `(2⁻¹) • δ_0 + (2⁻¹) • δ_1` has maximal lattice span `1`. -/
theorem hasMaximalLatticeSpan_twoPoint_zero_one :
    HasMaximalLatticeSpan ((2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1) 1 := by
  set μ₀ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hspan1 : HasLatticeSpan μ₀ 1 := by
    refine ⟨zero_lt_one, 0, ?_⟩; set S := Set.range (fun k : ℤ ↦ (0 : ℝ) + (k : ℝ) * 1)
    have h0S : (0 : ℝ) ∈ S := ⟨0, by simp⟩; have h1S : (1 : ℝ) ∈ S := ⟨1, by simp⟩
    rw [ae_iff]; change μ₀ Sᶜ = 0; simp [μ₀, h0S, h1S]
  refine ⟨hspan1, fun h' ⟨hh'_pos, a, hae⟩ ↦ ?_⟩
  have h2ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
  obtain ⟨k₀, hk₀⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae (by simp [μ₀, h2ne] : μ₀ {0} ≠ 0)
  obtain ⟨k₁, hk₁⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae (by simp [μ₀, h2ne] : μ₀ {1} ≠ 0)
  have hdiff : ((k₁ - k₀ : ℤ) : ℝ) * h' = 1 := by push_cast; linarith
  have hk_pos : (0 : ℤ) < k₁ - k₀ := by
    exact_mod_cast pos_of_mul_pos_left (hdiff ▸ zero_lt_one) hh'_pos.le
  nlinarith [(by exact_mod_cast (by omega : (1 : ℤ) ≤ k₁ - k₀) : (1 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ))]

private lemma hasLatticeSpan_map_affine {c : ℝ} (hc : c ≠ 0) (d : ℝ) (hμ : HasLatticeSpan μ h) :
    HasLatticeSpan (μ.map (fun x ↦ c * x + d)) (|c| * h) := by
  obtain ⟨hh, a, hae⟩ := hμ; refine ⟨mul_pos (abs_pos.2 hc) hh, c * a + d, ?_⟩
  set L := Set.range (fun k : ℤ ↦ (c * a + d) + (k : ℝ) * (|c| * h))
  rw [ae_map_iff (p := (· ∈ L)) (by fun_prop) (Set.countable_range _).measurableSet]
  filter_upwards [hae] with x ⟨k, hk⟩; rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · exact ⟨-k, by rw [← hk, abs_of_neg hc_neg]; push_cast; ring⟩
  · exact ⟨k, by rw [← hk, abs_of_pos hc_pos]; ring⟩

/-- **Affine equivariance of `HasLatticeSpan`** for `c ≠ 0` and `d : ℝ`. -/
theorem hasLatticeSpan_map_affine_iff {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    HasLatticeSpan (μ.map (fun x ↦ c * x + d)) (|c| * h) ↔ HasLatticeSpan μ h := by
  refine ⟨fun hmap ↦ ?_, hasLatticeSpan_map_affine hc d⟩
  have hinv := hasLatticeSpan_map_affine (inv_ne_zero hc) (-c⁻¹ * d) hmap
  rwa [Measure.map_map (by fun_prop) (by fun_prop),
    show ((fun y ↦ c⁻¹ * y + -c⁻¹ * d) ∘ fun x ↦ c * x + d) = id by
      ext x; dsimp; field_simp [hc]; ring,
    Measure.map_id, abs_inv, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hc), one_mul] at hinv

/-- **Affine equivariance of `HasMaximalLatticeSpan`** for `c ≠ 0` and `d : ℝ`. -/
theorem hasMaximalLatticeSpan_map_affine_iff {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    HasMaximalLatticeSpan (μ.map (fun x ↦ c * x + d)) (|c| * h) ↔ HasMaximalLatticeSpan μ h := by
  have hc_pos : 0 < |c| := abs_pos.2 hc
  simp only [hasMaximalLatticeSpan_iff, hasLatticeSpan_map_affine_iff hc d]
  refine and_congr_right fun _ ↦ ⟨fun hmax h' hh' ↦
    le_of_mul_le_mul_left (hmax (|c| * h') ((hasLatticeSpan_map_affine_iff hc d).2 hh')) hc_pos,
    fun hmax h'' hh'' ↦ ?_⟩
  rw [show h'' = |c| * (|c|⁻¹ * h'') by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]]
    at hh'' ⊢
  exact mul_le_mul_of_nonneg_left (hmax _ ((hasLatticeSpan_map_affine_iff hc d).1 hh'')) hc_pos.le

/-- **Convolution closure**: if `μ` and `ν` share lattice span `h`, so does `μ ∗ ν`. -/
theorem HasLatticeSpan.conv [SFinite ν] (hμ : HasLatticeSpan μ h) (hν : HasLatticeSpan ν h) :
    HasLatticeSpan (μ ∗ ν) h := by
  obtain ⟨hh, a, ha⟩ := hμ; obtain ⟨_, b, hb⟩ := hν; refine ⟨hh, a + b, ?_⟩
  set L := Set.range (fun k : ℤ ↦ (a + b) + (k : ℝ) * h)
  have hL_meas : MeasurableSet Lᶜ := (Set.countable_range _).measurableSet.compl
  rw [ae_iff]; change (μ ∗ ν) Lᶜ = 0; rw [← lintegral_indicator_one hL_meas,
    Measure.lintegral_conv (f := Lᶜ.indicator 1) (measurable_one.indicator hL_meas)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ha] with x ⟨k₁, hk₁⟩
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hb] with y ⟨k₂, hk₂⟩
  simp [show x + y ∈ L from ⟨k₁ + k₂, by rw [← hk₁, ← hk₂]; push_cast; ring⟩]

private lemma exists_atom_of_ae_mem_countable [IsProbabilityMeasure μ] {S : Set ℝ}
    (hS : S.Countable) (hae : ∀ᵐ x ∂μ, x ∈ S) : ∃ x₀ ∈ S, μ {x₀} ≠ 0 := by
  by_contra! hall; have hS0 : μ S = 0 := by
    rw [show S = ⋃ x ∈ S, ({x} : Set ℝ) by ext y; simp, measure_biUnion_null_iff hS]; exact hall
  exact one_ne_zero (measure_univ.symm.trans <| by
    rw [← Set.union_compl_self S]; exact measure_union_null hS0 (ae_iff.1 hae))

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩

private lemma measure_sum_range_eq_ne_zero_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (m : ℕ) {z : ℕ → ℝ} (hz : ∀ i ∈ Finset.range m, (P.map (X 0)) {z i} ≠ 0) :
    P {ω | ∑ i ∈ Finset.range m, X i ω = ∑ i ∈ Finset.range m, z i} ≠ 0 := by
  have hinter_meas : P (⋂ i ∈ Finset.range m, X i ⁻¹' {z i}) =
      ∏ i ∈ Finset.range m, (P.map (X 0)) {z i} := by
    rw [hindep.measure_inter_preimage_eq_mul (Finset.range m)
      (fun i _ ↦ measurableSet_singleton (z i))]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← (hident i).map_eq,
        Measure.map_apply_of_aemeasurable (hident i).aemeasurable_fst (measurableSet_singleton _)]
  refine fun h0 ↦ Finset.prod_ne_zero_iff.2 hz (hinter_meas ▸ measure_mono_null (fun ω hω ↦ ?_) h0)
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hω
  exact Finset.sum_congr rfl hω

/-- **Maximal lattice span invariance under i.i.d. partial sums** for `n ≥ 1`. -/
theorem HasMaximalLatticeSpan.map_sum_range_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    HasMaximalLatticeSpan (P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)) h := by
  set μ₀ := P.map (X 0); have hX_aem := fun i ↦ (hident i).aemeasurable_fst
  have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ hX_aem i
  have _ : IsProbabilityMeasure μ₀ := isProb_map (hX_aem 0)
  obtain ⟨hh, a, hae⟩ := hm.hasLatticeSpan
  refine ⟨⟨hh, (n : ℝ) * a, ?_⟩, fun h' ⟨hh'_pos, b, hb_ae⟩ ↦ ?_⟩
  · set L_a := Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, X i ω ∈ L_a := by
      rw [eventually_all_finset]; intro i _; exact (ae_map_iff (p := (· ∈ L_a)) (hX_aem i)
        (Set.countable_range _).measurableSet).1 ((hident i).map_eq.symm ▸ hae)
    set L_n := Set.range (fun k : ℤ ↦ (n : ℝ) * a + (k : ℝ) * h)
    rw [ae_map_iff (p := (· ∈ L_n)) hS_aem (Set.countable_range _).measurableSet]
    filter_upwards [hall] with ω hω; choose k hk using fun i : Finset.range n ↦ hω i.val i.property
    refine ⟨∑ i : Finset.range n, k i, ?_⟩
    rw [← Finset.sum_coe_sort (Finset.range n), Finset.sum_congr rfl fun i _ ↦ (hk i).symm,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]; push_cast; ring
  · obtain ⟨x₀, -, hx₀⟩ := exists_atom_of_ae_mem_countable (Set.countable_range _) hae
    have hSn_atom (x : ℝ) (hx : μ₀ {x} ≠ 0) :
        (P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)) {x + ((n - 1 : ℕ) : ℝ) * x₀} ≠ 0 := by
      let z : ℕ → ℝ := fun i ↦ if i = 0 then x else x₀
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [Measure.map_apply_of_aemeasurable hS_aem (measurableSet_singleton _),
        show x + ((m + 1 - 1 : ℕ) : ℝ) * x₀ = ∑ i ∈ Finset.range (m + 1), z i by
          rw [Finset.sum_range_succ']; simp [z, add_comm]]
      exact measure_sum_range_eq_ne_zero_of_iid hindep hident (m + 1) fun i _ ↦ by
        by_cases hi : i = 0 <;> [simpa [z, hi] using hx; simpa [z, hi] using hx₀]
    obtain ⟨k₀, hk₀⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hb_ae (hSn_atom x₀ hx₀)
    refine hm.le_of_hasLatticeSpan (hasLatticeSpan_of_forall_atom hm.isRealLatticeLaw hh'_pos x₀
      fun x hx ↦ ?_)
    obtain ⟨k, hk⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hb_ae (hSn_atom x hx)
    exact ⟨k - k₀, by push_cast; linarith⟩

/-- **Arithmetic `ℤ`-subgroup characterization of unit maximal span**: differences of atom indices
of a probability law concentrated on `a + ℤ` with maximal span `1` generate `ℤ`. -/
theorem addSubgroupClosure_atom_diff_eq_top_of_hasMaximalLatticeSpan_one [IsProbabilityMeasure μ]
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) (hm : HasMaximalLatticeSpan μ 1) :
    AddSubgroup.closure
      {d : ℤ | ∃ k₁ k₂ : ℤ, μ {a + (k₁ : ℝ)} ≠ 0 ∧ μ {a + (k₂ : ℝ)} ≠ 0 ∧ d = k₁ - k₂} = ⊤ := by
  set H : AddSubgroup ℤ := AddSubgroup.closure
    {d : ℤ | ∃ k₁ k₂ : ℤ, μ {a + (k₁ : ℝ)} ≠ 0 ∧ μ {a + (k₂ : ℝ)} ≠ 0 ∧ d = k₁ - k₂}
  obtain ⟨i, hi₀⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one H
  rw [zsmul_one] at hi₀; set g : ℕ := i.natAbs
  have hi : AddSubgroup.zmultiples (g : ℤ) = H := (Int.zmultiples_natAbs i).trans hi₀
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  obtain ⟨x₀, ⟨k₀, rfl⟩, hk₀⟩ := exists_atom_of_ae_mem_countable (Set.countable_range _) hae1
  simp only [mul_one] at hk₀; have hg_ne_zero : g ≠ 0 := fun hg0 ↦ by
    have hH_bot : H = ⊥ := by simpa [hg0] using hi.symm
    have h0_ne : ∀ k : ℤ, k ≠ k₀ → μ {a + (k : ℝ)} = 0 := fun k hne ↦ by
      by_contra hkne; have hd : k - k₀ ∈ H := AddSubgroup.subset_closure ⟨k, k₀, hkne, hk₀, rfl⟩
      rw [hH_bot, AddSubgroup.mem_bot, sub_eq_zero] at hd; exact hne hd
    have hdecomp := measure_eq_sum_dirac_of_ae_mem_range_lattice one_ne_zero hae1
    have hμk₀ : μ {a + (k₀ : ℝ)} = 1 := by
      have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hdecomp
      simp only [mul_one, measure_univ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _)] at hu
      rwa [tsum_eq_single k₀ fun k hk ↦ h0_ne k hk, eq_comm] at hu
    refine hm.ne_dirac (a + (k₀ : ℝ)) ( Measure.ext fun E hE ↦ ?_)
    rw [hdecomp, Measure.sum_apply _ hE, tsum_eq_single k₀ fun k hk ↦ by
      simp [mul_one, h0_ne k hk], mul_one, smul_apply, hμk₀, one_smul]
  have hg_lt_two : ¬ 2 ≤ g := fun hg2 ↦ by
    refine not_le_of_gt (by exact_mod_cast (by omega : 1 < g) : (1 : ℝ) < (g : ℝ))
      (hm.le_of_hasLatticeSpan (hasLatticeSpan_of_forall_atom hm.isRealLatticeLaw
        (by exact_mod_cast (by omega : 0 < g)) (a + (k₀ : ℝ)) fun x hx ↦ ?_))
    obtain ⟨k, rfl⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae hx
    have hd : k - k₀ ∈ AddSubgroup.zmultiples (g : ℤ) := by
      rw [hi]; exact AddSubgroup.subset_closure ⟨k, k₀, by simpa using hx, hk₀, rfl⟩
    obtain ⟨m, hm_eq⟩ := Int.mem_zmultiples_iff.1 hd
    exact ⟨m, by rw [show k = k₀ + m * (g : ℤ) by linarith]; push_cast; ring⟩
  rw [← hi, show g = 1 by omega, Nat.cast_one, Int.zmultiples_one]

/-- **Bézout block-sum adjacent-atom theorem**: for i.i.d. `X` with law `μ` on `a + ℤ` of maximal
span `1`, some partial sum `∑_{i < m} X_i` (`m ≥ 1`) charges `m * a + K` and `m * a + K + 1`. -/
theorem exists_iid_sum_adjacent_pos_of_hasMaximalLatticeSpan_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) (hm : HasMaximalLatticeSpan μ 1)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : P.map (X 0) = μ) : ∃ m ≥ 1, ∃ K : ℤ,
      0 < P.real {ω | ∑ i ∈ Finset.range m, X i ω = (m : ℝ) * a + (K : ℝ)} ∧
      0 < P.real {ω | ∑ i ∈ Finset.range m, X i ω = (m : ℝ) * a + ((K : ℝ) + 1)} := by
  have _ : IsProbabilityMeasure μ := hlaw ▸ isProb_map (hident 0).aemeasurable_fst
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  obtain ⟨x₀, ⟨k₀, rfl⟩, hk₀⟩ := exists_atom_of_ae_mem_countable (Set.countable_range _) hae1
  simp only [mul_one] at hk₀; let S : AddSubgroup ℤ :=
    { carrier := {z : ℤ | ∃ (m : ℕ) (u v : ℕ → ℤ), 1 ≤ m ∧
        (∀ i ∈ Finset.range m, μ {a + (u i : ℝ)} ≠ 0 ∧ μ {a + (v i : ℝ)} ≠ 0) ∧
        z = ∑ i ∈ Finset.range m, (u i - v i)}
      zero_mem' := ⟨1, fun _ ↦ k₀, fun _ ↦ k₀, le_rfl, fun _ _ ↦ ⟨hk₀, hk₀⟩, by simp⟩
      add_mem' := fun ⟨m₁, u₁, v₁, hm₁, h₁, ez₁⟩ ⟨m₂, u₂, v₂, _, h₂, ez₂⟩ ↦
        ⟨m₁ + m₂, fun i ↦ if i < m₁ then u₁ i else u₂ (i - m₁),
          fun i ↦ if i < m₁ then v₁ i else v₂ (i - m₁), by omega, fun i hi ↦ by
            rw [Finset.mem_range] at hi; by_cases hlt : i < m₁ <;>
              [simpa [hlt] using h₁ i (Finset.mem_range.2 hlt);
               simpa [hlt] using h₂ (i - m₁) (Finset.mem_range.2 (by omega))],
          by rw [ez₁, ez₂, Finset.sum_range_add]; congr 1
             · exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.1 hi]
             · exact Finset.sum_congr rfl fun i _ ↦ by simp [show ¬ m₁ + i < m₁ by omega]⟩
      neg_mem' := fun ⟨m, u, v, hm_ge, h_uv, ez⟩ ↦ ⟨m, v, u, hm_ge, fun i hi ↦ (h_uv i hi).symm,
        by rw [ez, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩ }
  have htop_le : (⊤ : AddSubgroup ℤ) ≤ S := by
    rw [← addSubgroupClosure_atom_diff_eq_top_of_hasMaximalLatticeSpan_one hae hm,
      AddSubgroup.closure_le]; rintro d ⟨k₁, k₂, hk₁, hk₂, rfl⟩
    exact ⟨1, fun _ ↦ k₁, fun _ ↦ k₂, le_rfl, fun _ _ ↦ ⟨hk₁, hk₂⟩, by simp⟩
  obtain ⟨m, u, v, hm_ge, huv, h1⟩ := htop_le (AddSubgroup.mem_top (1 : ℤ))
  set K : ℤ := ∑ i ∈ Finset.range m, v i
  have hsum_cast (w : ℕ → ℤ) : ∑ i ∈ Finset.range m, (a + (w i : ℝ)) =
      (m : ℝ) * a + ((∑ i ∈ Finset.range m, w i : ℤ) : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Int.cast_sum]
  refine ⟨m, hm_ge, K, ENNReal.toReal_pos ((hsum_cast v) ▸ measure_sum_range_eq_ne_zero_of_iid
    hindep hident m (z := fun i ↦ a + (v i : ℝ)) (fun i hi ↦ hlaw.symm ▸ (huv i hi).2))
    (measure_ne_top P _), ENNReal.toReal_pos ((show ∑ i ∈ Finset.range m, (a + (u i : ℝ)) =
      (m : ℝ) * a + ((K : ℝ) + 1) by rw [hsum_cast u, show ∑ i ∈ Finset.range m, u i = K + 1 by
        rw [Finset.sum_sub_distrib] at h1; linarith]; push_cast; ring) ▸
      measure_sum_range_eq_ne_zero_of_iid hindep hident m (z := fun i ↦ a + (u i : ℝ))
        (fun i hi ↦ hlaw.symm ▸ (huv i hi).1)) (measure_ne_top P _)⟩
end RealLatticeLaws
end ProbabilityTheory

namespace InformationTheory
section CountableEntropyCalculus
variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
/-- **Injective pushforward invariance of discrete Shannon entropy** for any measure `μ`. -/
theorem shannonEntropy_map_of_injective [MeasurableSingletonClass β] (μ : Measure α) {f : α → β}
    (hf : Measurable f) (hinj : Function.Injective f) :
    shannonEntropy (μ.map f) = shannonEntropy μ := by
  rw [shannonEntropy_def, shannonEntropy_def]
  have hpre (x : α) : (μ.map f).real {f x} = μ.real {x} := by
    rw [Measure.real, Measure.real, Measure.map_apply hf (measurableSet_singleton (f x)),
      show f ⁻¹' ({f x} : Set β) = {x} by ext x'; simp [hinj.eq_iff]]
  have hsupp : Function.support (fun y : β ↦ ENNReal.ofReal (Real.negMulLog ((μ.map f).real {y})))
      ⊆ Set.range f := fun y hy ↦ by
    by_contra hnot; have hempty : f ⁻¹' ({y} : Set β) = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hfx ↦ hnot ⟨x, hfx⟩
    exact hy (by simp [Measure.real, Measure.map_apply hf (measurableSet_singleton y), hempty])
  exact (hinj.tsum_eq hsupp).symm.trans (tsum_congr fun x ↦ by rw [hpre x])

/-- **Injective post-processing invariance of random-variable Shannon entropy**. -/
theorem shannonEntropyRV_comp_of_injective [MeasurableSingletonClass β] {P : Measure Ω}
    {U : Ω → α} (hU : AEMeasurable U P) {f : α → β} (hf : Measurable f)
    (hinj : Function.Injective f) : shannonEntropyRV (f ∘ U) P = shannonEntropyRV U P := by
  rw [shannonEntropyRV_def, shannonEntropyRV_def,
    ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hU,
    shannonEntropy_map_of_injective (P.map U) hf hinj]

/-- **Affine invariance of discrete Shannon entropy on `ℝ`** for `c ≠ 0`. -/
theorem shannonEntropy_map_affine (μ : Measure ℝ) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    shannonEntropy (μ.map (fun x : ℝ ↦ c * x + d)) = shannonEntropy μ :=
  shannonEntropy_map_of_injective μ (by fun_prop) fun _ _ h ↦
    mul_left_cancel₀ hc (add_right_cancel h)

private lemma sum_ofReal_mul_negMulLog_le {ι : Type*} (F : Finset ι) {p q : ι → ℝ} {s : ℝ}
    (hp_nn : ∀ i ∈ F, 0 ≤ p i) (hq0 : ∀ i ∈ F, 0 ≤ q i) (hq1 : ∀ i ∈ F, q i ≤ 1)
    (hPF_le1 : ∑ i ∈ F, p i ≤ 1) (hSF_le_s : ∑ i ∈ F, p i * q i ≤ s)
    (hdiff_le : ∑ i ∈ F, p i - ∑ i ∈ F, p i * q i ≤ 1 - s) :
    ∑ i ∈ F, ENNReal.ofReal (p i) * ENNReal.ofReal (Real.negMulLog (q i)) ≤
      ENNReal.ofReal (Real.negMulLog s) := by
  rw [← Finset.sum_congr rfl fun i hi ↦ ENNReal.ofReal_mul (hp_nn i hi),
    ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
      mul_nonneg (hp_nn i hi) (Real.negMulLog_nonneg (hq0 i hi) (hq1 i hi))]
  refine ENNReal.ofReal_le_ofReal ?_; set P_F := ∑ i ∈ F, p i; set S_F := ∑ i ∈ F, p i * q i
  have hSF_nn : 0 ≤ S_F := Finset.sum_nonneg fun i hi ↦ mul_nonneg (hp_nn i hi) (hq0 i hi)
  have hSF_le_PF : S_F ≤ P_F := Finset.sum_le_sum fun i hi ↦ by nlinarith [hp_nn i hi, hq1 i hi]
  rcases (Finset.sum_nonneg hp_nn).eq_or_lt with hPF0 | hPF_pos
  · rw [Finset.sum_eq_zero fun i hi ↦ by
      simp [(Finset.sum_eq_zero_iff_of_nonneg hp_nn).1 hPF0.symm i hi]]
    exact Real.negMulLog_nonneg (hSF_nn.trans hSF_le_s) (by linarith)
  · rcases (sub_nonneg.2 hPF_le1).eq_or_lt with hPF1 | h1PF_pos
    · simpa only [smul_eq_mul, show s = S_F by linarith] using Real.concaveOn_negMulLog.le_map_sum
        hp_nn (by linarith : P_F = 1) (fun i hi ↦ Set.mem_Ici.2 (hq0 i hi))
    · set q_F := S_F / P_F; set q_R := (s - S_F) / (1 - P_F)
      have hconc_F := Real.concaveOn_negMulLog.le_map_sum
        (fun i hi ↦ div_nonneg (hp_nn i hi) hPF_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hPF_pos.ne')
        (fun i hi ↦ Set.mem_Ici.2 (hq0 i hi))
      rw [show ∑ i ∈ F, (p i / P_F) • q i = q_F by
        simp only [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div]; rfl] at hconc_F
      have hmul := mul_le_mul_of_nonneg_left hconc_F hPF_pos.le; rw [Finset.mul_sum] at hmul
      have hF_le : ∑ i ∈ F, p i * Real.negMulLog (q i) ≤ P_F * Real.negMulLog q_F :=
        le_trans (le_of_eq <| Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_eq_mul]; field_simp [hPF_pos.ne']) hmul
      have hqR_nn : 0 ≤ q_R := div_nonneg (sub_nonneg.2 hSF_le_s) h1PF_pos.le
      have hconc2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (div_nonneg hSF_nn hPF_pos.le))
        (Set.mem_Ici.2 hqR_nn) hPF_pos.le h1PF_pos.le (by ring)
      rw [show P_F • q_F + (1 - P_F) • q_R = s by
        simp only [smul_eq_mul]; rw [mul_div_cancel₀ _ hPF_pos.ne', mul_div_cancel₀ _ h1PF_pos.ne']
        ring] at hconc2; simp only [smul_eq_mul] at hconc2
      linarith [mul_nonneg h1PF_pos.le
        (Real.negMulLog_nonneg hqR_nn ((div_le_one h1PF_pos).2 (by linarith)))]

/-- **Finite-event conditioning inequality** for discrete Shannon entropy in `ℝ≥0∞`. -/
theorem sum_mul_shannonEntropy_cond_le [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α} (hX : Measurable X) {W : Ω → β}
    (hW : Measurable W) (S : Finset β) : ∑ w ∈ S, ENNReal.ofReal (P.real {ω | W ω = w}) *
      shannonEntropy ((P[|{ω | W ω = w}]).map X) ≤ shannonEntropy (P.map X) := by
  set p : β → ℝ := fun w ↦ P.real {ω | W ω = w}
  set q : β → α → ℝ := fun w x ↦ ((P[|{ω | W ω = w}]).map X).real {x}
  have hfw_meas (w : β) : MeasurableSet {ω | W ω = w} := hW (measurableSet_singleton w)
  have hcond_le1 (w : β) (x : α) : ((P[|{ω | W ω = w}]).map X) {x} ≤ 1 := by
    rw [Measure.map_apply hX (measurableSet_singleton x), cond_apply (hfw_meas w)]
    by_cases hw0 : P {ω | W ω = w} = 0
    · rw [measure_mono_null Set.inter_subset_left hw0, mul_zero]; exact zero_le_one
    · exact (mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) bot_le).trans_eq
        (ENNReal.inv_mul_cancel hw0 (measure_ne_top P _))
  set U : Set Ω := ⋃ w ∈ S, {ω | W ω = w}; have hPS_eq : ∑ w ∈ S, p w = P.real U := by
    have hdisj_S : Set.PairwiseDisjoint (↑S) (fun w : β ↦ {ω | W ω = w}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have htr := congrArg ENNReal.toReal
      (measure_biUnion_finset (μ := P) hdisj_S fun w _ ↦ hfw_meas w).symm
    rwa [ENNReal.toReal_sum fun w _ ↦ measure_ne_top P _] at htr
  rw [show (∑ w ∈ S, ENNReal.ofReal (p w) * shannonEntropy ((P[|{ω | W ω = w}]).map X)) =
    ∑' x : α, ∑ w ∈ S, ENNReal.ofReal (p w) * ENNReal.ofReal (Real.negMulLog (q w x)) by
      simp_rw [shannonEntropy_def, ← ENNReal.tsum_mul_left]
      exact (Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable).symm, shannonEntropy_def]
  refine tsum_le_tsum fun x ↦ ?_
  have hAX_meas : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hSF_eq : ∑ w ∈ S, p w * q w x = P.real (U ∩ X ⁻¹' {x}) := by
    have hdisj_inter : Set.PairwiseDisjoint (↑S) (fun w : β ↦ {ω | W ω = w} ∩ X ⁻¹' {x}) :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
    have htr := congrArg ENNReal.toReal (show P (U ∩ X ⁻¹' {x}) =
        ∑ w ∈ S, P ({ω | W ω = w} ∩ X ⁻¹' {x}) by
      rw [show U ∩ X ⁻¹' {x} = ⋃ w ∈ S, {ω | W ω = w} ∩ X ⁻¹' {x} by ext ω; simp [U],
        measure_biUnion_finset (μ := P) hdisj_inter fun w _ ↦ (hfw_meas w).inter hAX_meas]).symm
    rw [ENNReal.toReal_sum fun w _ ↦ measure_ne_top P _] at htr
    exact (Finset.sum_congr rfl fun w _ ↦ by
      simp only [p, q, Measure.real, ← ENNReal.toReal_mul,
        Measure.map_apply hX (measurableSet_singleton x), mul_comm (P _),
        cond_mul_eq_inter (hfw_meas w)]).trans htr
  have hmap_x : (P.map X).real {x} = P.real (X ⁻¹' {x}) := by
    rw [Measure.real, Measure.map_apply hX (measurableSet_singleton x), Measure.real]
  refine sum_ofReal_mul_negMulLog_le S (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ measureReal_nonneg)
    (fun w _ ↦ ENNReal.toReal_mono ENNReal.one_ne_top (hcond_le1 w x)) (by rw [hPS_eq]; simp)
    (by rw [hSF_eq, hmap_x]; exact measureReal_mono Set.inter_subset_right) ?_
  rw [hPS_eq, hSF_eq, hmap_x]
  have htr := congrArg ENNReal.toReal (measure_union_add_inter U hAX_meas (μ := P))
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
    ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at htr
  have hunion_le : P.real (U ∪ X ⁻¹' {x}) ≤ 1 := by simp
  simp only [Measure.real] at hunion_le ⊢; linarith

/-- **Real-valued finite-event conditioning inequality** when `shannonEntropy (P.map X) ≠ ⊤`. -/
theorem sum_mul_toReal_shannonEntropy_cond_le [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → α}
    (hX : Measurable X) {W : Ω → β} (hW : Measurable W) (hfin : shannonEntropy (P.map X) ≠ ⊤)
    (S : Finset β) : ∑ w ∈ S, P.real {ω | W ω = w} *
      (shannonEntropy ((P[|{ω | W ω = w}]).map X)).toReal ≤ (shannonEntropy (P.map X)).toReal := by
  have hineq := sum_mul_shannonEntropy_cond_le P hX hW S
  have hsum_lt := lt_of_le_of_lt hineq hfin.lt_top; have htr := ENNReal.toReal_mono hfin hineq
  rw [ENNReal.toReal_sum fun w hw ↦
    (lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ bot_le) hw) hsum_lt).ne] at htr
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ ↦ ?_)) htr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg]

private lemma tsum_ofReal_mul_negMulLog_le {ι : Type*} {p q : ι → ℝ} {s : ℝ}
    (hp_nn : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hs : HasSum (fun i ↦ p i * q i) s) :
    (∑' i : ι, ENNReal.ofReal (p i) * ENNReal.ofReal (Real.negMulLog (q i))) ≤
      ENNReal.ofReal (Real.negMulLog s) := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun F ↦ sum_ofReal_mul_negMulLog_le F (fun i _ ↦ hp_nn i) (fun i _ ↦ hq0 i)
    (fun i _ ↦ hq1 i) (sum_le_hasSum F (fun i _ ↦ hp_nn i) hp1)
    (sum_le_hasSum F (fun i _ ↦ mul_nonneg (hp_nn i) (hq0 i)) hs)
    (by rw [← Finset.sum_sub_distrib]
        exact sum_le_hasSum F (fun i _ ↦ by nlinarith [hp_nn i, hq1 i]) (hp1.sub hs))

/-- **Countable discrete convolution monotonicity**: if `ν` concentrates on a countable set,
`shannonEntropy μ ≤ shannonEntropy (μ ∗ ν)`. -/
theorem shannonEntropy_le_shannonEntropy_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hν : ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ y ∂ν, y ∈ S) :
    shannonEntropy μ ≤ shannonEntropy (μ ∗ ν) := by
  obtain ⟨S, hS_cnt, hS_ae⟩ := hν; have _ : Countable S := hS_cnt.to_subtype
  have hν_decomp : ν = Measure.sum (fun y : S ↦ ν {y.val} • Measure.dirac y.val) :=
    ProbabilityTheory.measure_eq_sum_dirac_of_ae_mem_range_injective Subtype.val_injective
      (by simpa using hS_ae)
  have hp1 : HasSum (fun y : S ↦ ν.real {y.val}) 1 := by
    have hu := congrArg (fun ρ : Measure ℝ ↦ ρ Set.univ) hν_decomp
    simp only [measure_univ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at hu
    simpa only [Measure.real, ENNReal.toReal_one] using
      ProbabilityTheory.hasSum_toReal_of_tsum_eq (fun _ ↦ measure_ne_top ν _) ENNReal.one_ne_top
        hu.symm
  have hconv_real (z : ℝ) : HasSum (fun y : S ↦ ν.real {y.val} * μ.real {z - y.val})
      ((μ ∗ ν).real {z}) := by
    have hconv_z : (μ ∗ ν) {z} = ∑' y : S, ν {y.val} * μ {z - y.val} := by
      rw [Measure.conv_comm μ ν, ← lintegral_indicator_one (measurableSet_singleton z),
        Measure.lintegral_conv (f := ({z} : Set ℝ).indicator 1)
          (measurable_one.indicator (measurableSet_singleton z))]
      conv_lhs => rw [hν_decomp]
      rw [lintegral_sum_measure]; refine tsum_congr fun y ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac]; congr 1
      rw [← lintegral_indicator_one (measurableSet_singleton (z - y.val))]
      refine lintegral_congr fun x ↦ ?_; by_cases hx : y.val + x = z
      · simp [show x = z - y.val by linarith]
      · simp [hx, show x ≠ z - y.val from fun h ↦ hx (by linarith)]
    exact (ProbabilityTheory.hasSum_toReal_of_tsum_eq
      (fun _ ↦ ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top μ _))
      (measure_ne_top (μ ∗ ν) {z}) hconv_z.symm).congr_fun fun _ ↦ by
        simp [Measure.real, ENNReal.toReal_mul]
  calc shannonEntropy μ
      = ∑' y : S, ENNReal.ofReal (ν.real {y.val}) *
          (∑' z : ℝ, ENNReal.ofReal (Real.negMulLog (μ.real {z - y.val}))) := by
        conv_lhs => rw [← one_mul (shannonEntropy μ), ← ENNReal.ofReal_one, ← hp1.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hp1.summable,
          ← ENNReal.tsum_mul_right]
        refine tsum_congr fun y ↦ congrArg _ ?_; rw [shannonEntropy_def]
        exact ((Equiv.subRight y.val).tsum_eq
          (fun x ↦ ENNReal.ofReal (Real.negMulLog (μ.real {x})))).symm
    _ = ∑' z : ℝ, ∑' y : S, ENNReal.ofReal (ν.real {y.val}) *
          ENNReal.ofReal (Real.negMulLog (μ.real {z - y.val})) := by
        simp_rw [← ENNReal.tsum_mul_left]; exact tsum_comm
    _ ≤ shannonEntropy (μ ∗ ν) := tsum_le_tsum fun z ↦
        tsum_ofReal_mul_negMulLog_le (fun _ ↦ measureReal_nonneg) hp1
          (fun _ ↦ measureReal_nonneg) (fun _ ↦ by simp) (hconv_real z)

/-- Convolution with any real lattice law `ν` cannot decrease discrete Shannon entropy. -/
theorem shannonEntropy_le_shannonEntropy_conv_of_isRealLatticeLaw {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : IsRealLatticeLaw ν) :
    shannonEntropy μ ≤ shannonEntropy (μ ∗ ν) :=
  let ⟨_, _, _, hae⟩ := hν; shannonEntropy_le_shannonEntropy_conv ⟨_, Set.countable_range _, hae⟩

/-- **Random-variable discrete convolution monotonicity** under independence and countable range. -/
theorem shannonEntropyRV_le_shannonEntropyRV_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hindep : IndepFun X Y P)
    (hcnt : ∃ S : Set ℝ, S.Countable ∧ ∀ᵐ y ∂(P.map Y), y ∈ S) :
    shannonEntropyRV X P ≤ shannonEntropyRV (fun ω ↦ X ω + Y ω) P := by
  have _ := ProbabilityTheory.isProb_map hX; have _ := ProbabilityTheory.isProb_map hY
  have hmap_add : P.map (fun ω ↦ X ω + Y ω) = (P.map X) ∗ (P.map Y) := by
    rw [Measure.conv, ← (indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hindep,
      AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hY)]; rfl
  rw [shannonEntropyRV_def, shannonEntropyRV_def, hmap_add]
  exact shannonEntropy_le_shannonEntropy_conv hcnt

/-- **Random-variable discrete convolution monotonicity** when `IsRealLatticeLaw (P.map Y)`. -/
theorem shannonEntropyRV_le_shannonEntropyRV_add_of_isRealLatticeLaw {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hindep : IndepFun X Y P) (hlat : IsRealLatticeLaw (P.map Y)) :
    shannonEntropyRV X P ≤ shannonEntropyRV (fun ω ↦ X ω + Y ω) P :=
  let ⟨_, _, _, hae⟩ := hlat
  shannonEntropyRV_le_shannonEntropyRV_add hX hY hindep ⟨_, Set.countable_range _, hae⟩
end CountableEntropyCalculus
end InformationTheory

namespace ProbabilityTheory
section UniformCenteredDither
/-- Centered uniform probability measure on `(-δ / 2, δ / 2)` for `0 < δ` (`δ_0` for `δ ≤ 0`). -/
def uniformCenteredMeasure (δ : ℝ) : Measure ℝ :=
  if 0 < δ then (ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Ioo (-δ / 2) (δ / 2))
  else Measure.dirac 0

lemma uniformCenteredMeasure_def (δ : ℝ) : uniformCenteredMeasure δ =
    if 0 < δ then (ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Ioo (-δ / 2) (δ / 2))
    else Measure.dirac 0 := rfl

theorem uniformCenteredMeasure_of_pos {δ : ℝ} (hδ : 0 < δ) :
    uniformCenteredMeasure δ = (ENNReal.ofReal δ)⁻¹ • volume.restrict (Set.Ioo (-δ / 2) (δ / 2)) :=
  by simp only [uniformCenteredMeasure_def, hδ, ↓reduceIte]

@[simp, grind =] theorem uniformCenteredMeasure_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    uniformCenteredMeasure δ = Measure.dirac 0 := by
  simp only [uniformCenteredMeasure_def, not_lt.2 hδ, ↓reduceIte]

@[grind =] theorem uniformCenteredMeasure_zero :
    uniformCenteredMeasure 0 = Measure.dirac 0 := uniformCenteredMeasure_of_nonpos le_rfl

/-- `uniformCenteredMeasure δ` is a probability measure on `ℝ` for every `δ : ℝ`. -/
instance isProbabilityMeasure_uniformCenteredMeasure (δ : ℝ) :
    IsProbabilityMeasure (uniformCenteredMeasure δ) := by
  by_cases hδ : 0 < δ
  · refine ⟨?_⟩; rw [uniformCenteredMeasure_of_pos hδ, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo,
      show δ / 2 - -δ / 2 = δ by ring,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hδ).ne' ENNReal.ofReal_ne_top]
  · rw [uniformCenteredMeasure_of_nonpos (not_lt.1 hδ)]; infer_instance

/-- `uniformCenteredMeasure δ` is square-integrable (`MemLp id 2`) for every `δ : ℝ`. -/
theorem memLp_id_two_uniformCenteredMeasure (δ : ℝ) : MemLp id 2 (uniformCenteredMeasure δ) := by
  refine MemLp.of_bound aestronglyMeasurable_id (max (δ / 2) 0) ?_
  by_cases hδ : 0 < δ
  · rw [ae_iff, uniformCenteredMeasure_of_pos hδ, smul_apply, ae_iff.1
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [id_eq, Real.norm_eq_abs]
        exact (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans (le_max_left _ _)),
      smul_zero]
  · rw [uniformCenteredMeasure_of_nonpos (not_lt.1 hδ), ae_dirac_eq]; simp

/-- `uniformCenteredMeasure δ` has mean `0` for every `δ : ℝ`. -/
@[simp] theorem integral_id_uniformCenteredMeasure (δ : ℝ) :
    ∫ x, x ∂uniformCenteredMeasure δ = 0 := by
  by_cases hδ : 0 < δ
  · rw [uniformCenteredMeasure_of_pos hδ, integral_smul_measure, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
        (f' := fun x : ℝ ↦ x) (fun x _ ↦ by convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring)
        (continuous_id.intervalIntegrable (-δ / 2) (δ / 2)),
      show (δ / 2) ^ 2 / 2 - (-δ / 2) ^ 2 / 2 = 0 by ring, smul_zero]
  · rw [uniformCenteredMeasure_of_nonpos (not_lt.1 hδ), integral_dirac]

/-- For `0 < δ`, `uniformCenteredMeasure δ` has variance `δ ^ 2 / 12`. -/
theorem variance_id_uniformCenteredMeasure {δ : ℝ} (hδ : 0 < δ) :
    Var[id; uniformCenteredMeasure δ] = δ ^ 2 / 12 := by
  rw [variance_eq_integral (memLp_id_two_uniformCenteredMeasure δ).aemeasurable]
  simp only [id_eq, integral_id_uniformCenteredMeasure, sub_zero]
  rw [uniformCenteredMeasure_of_pos hδ, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hδ.le, smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 3 / 3)
      (f' := fun x : ℝ ↦ x ^ 2)
      (fun x _ ↦ by convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring)
      ((continuous_pow 2).intervalIntegrable (-δ / 2) (δ / 2))]; field_simp [hδ.ne']; ring

/-- Linear scaling: `(uniformCenteredMeasure δ).map (c * ·) = uniformCenteredMeasure (|c| * δ)`. -/
theorem uniformCenteredMeasure_map_const_mul (c δ : ℝ) :
    (uniformCenteredMeasure δ).map (fun x : ℝ ↦ c * x) = uniformCenteredMeasure (|c| * δ) := by
  rcases eq_or_ne c 0 with rfl | hc; · simp [Measure.map_const]
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [uniformCenteredMeasure_of_nonpos hδ,
      uniformCenteredMeasure_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg c) hδ),
      Measure.map_dirac' (by fun_prop), mul_zero]
  rw [uniformCenteredMeasure_of_pos hδ, uniformCenteredMeasure_of_pos (mul_pos (abs_pos.2 hc) hδ)]
  ext E hE
  rw [Measure.map_apply (by fun_prop) hE, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.restrict_apply (hE.preimage (by fun_prop)), Measure.restrict_apply hE,
    show (fun x : ℝ ↦ c * x) ⁻¹' E ∩ Set.Ioo (-δ / 2) (δ / 2) =
      (fun x : ℝ ↦ c * x) ⁻¹' (E ∩ Set.Ioo (-(|c| * δ) / 2) ((|c| * δ) / 2)) by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      refine and_congr_right fun _ ↦ ?_
      rcases lt_or_gt_of_ne hc with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;>
        exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩,
    ← Measure.map_apply (by fun_prop) (hE.inter measurableSet_Ioo),
    Real.map_volume_mul_left hc, smul_apply, smul_eq_mul, abs_inv, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos (abs_pos.2 hc), ENNReal.ofReal_mul (abs_nonneg c),
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (abs_pos.2 hc)).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm (ENNReal.ofReal δ)⁻¹]
end UniformCenteredDither
end ProbabilityTheory

namespace InformationTheory
section UniformDitherBridgeAndMassey
variable {μ : Measure ℝ} {a δ : ℝ}
/-- For `0 < δ`, the open dither cells `(a + k * δ - δ / 2, a + k * δ + δ / 2)` are disjoint. -/
theorem pairwiseDisjoint_latticeDitherIoo (a : ℝ) (hδ : 0 < δ) : Set.PairwiseDisjoint
    Set.univ (fun k : ℤ ↦ Set.Ioo (a + (k : ℝ) * δ - δ / 2) (a + (k : ℝ) * δ + δ / 2)) := by
  intro k₁ _ k₂ _ hne; refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    nlinarith [hy₁.2, hy₂.1, mul_le_mul_of_nonneg_right hle hδ.le]
  · have hle : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
    nlinarith [hy₂.2, hy₁.1, mul_le_mul_of_nonneg_right hle hδ.le]

private lemma cellIndicatorSum_spec (a : ℝ) (hδ : 0 < δ) {c : ℤ → ℝ} (hc : ∀ k, 0 ≤ c k) :
    let I : ℤ → Set ℝ := fun k ↦ Set.Ioo (a + (k : ℝ) * δ - δ / 2) (a + (k : ℝ) * δ + δ / 2)
    let F : ℝ → ℝ := fun y ↦ ∑' k : ℤ, (I k).indicator (fun _ ↦ c k) y
    (∀ y k₀, y ∈ I k₀ → F y = c k₀) ∧ (∀ y, (∀ k, y ∉ I k) → F y = 0) ∧ (∀ y, 0 ≤ F y) ∧
    (∀ y, ENNReal.ofReal (F y) = ∑' k : ℤ, (I k).indicator (fun _ ↦ ENNReal.ofReal (c k)) y) ∧
    Measurable F ∧ Measurable (fun y ↦ ENNReal.ofReal (F y)) := by
  intro I F; have hdisj := pairwiseDisjoint_latticeDitherIoo a hδ
  have hother {y : ℝ} {k₀ : ℤ} (hk₀ : y ∈ I k₀) (k : ℤ) (hne : k ≠ k₀) : y ∉ I k := fun hyk ↦
    Set.disjoint_left.1 (hdisj (Set.mem_univ k) (Set.mem_univ k₀) hne) hyk hk₀
  have hsingle (y : ℝ) (k₀ : ℤ) (hk₀ : y ∈ I k₀) : F y = c k₀ := by
    dsimp only [F]
    rw [tsum_eq_single k₀ fun k hne ↦ by simp [hother hk₀ k hne], Set.indicator_of_mem hk₀]
  have hzero (y : ℝ) (hall : ∀ k, y ∉ I k) : F y = 0 := by simp [F, hall]
  have hnn (y : ℝ) : 0 ≤ F y := by
    by_cases hex : ∃ k₀, y ∈ I k₀ <;>
      [exact hex.elim fun k₀ hk₀ ↦ (hsingle y k₀ hk₀).symm ▸ hc k₀;
       (push Not at hex; simp [hzero y hex])]
  have hofReal (y : ℝ) : ENNReal.ofReal (F y) =
      ∑' k : ℤ, (I k).indicator (fun _ ↦ ENNReal.ofReal (c k)) y := by
    by_cases hex : ∃ k₀ : ℤ, y ∈ I k₀
    · obtain ⟨k₀, hk₀⟩ := hex; rw [hsingle y k₀ hk₀, tsum_eq_single k₀ fun k hne ↦ by
        simp [hother hk₀ k hne], Set.indicator_of_mem hk₀]
    · push Not at hex; rw [hzero y hex, ENNReal.ofReal_zero]
      exact ((tsum_congr fun k ↦ Set.indicator_of_notMem (hex k) _).trans tsum_zero).symm
  have hm_enn : Measurable (fun y ↦ ENNReal.ofReal (F y)) := by
    simp_rw [hofReal]; exact Measurable.tsum fun _ ↦ measurable_const.indicator measurableSet_Ioo
  refine ⟨hsingle, hzero, hnn, hofReal, ?_, hm_enn⟩
  rw [show F = fun y ↦ (ENNReal.ofReal (F y)).toReal from
    funext fun y ↦ (ENNReal.toReal_ofReal (hnn y)).symm]; exact hm_enn.ennreal_toReal

/-- **Lebesgue density representation of `μ ∗ uniformCenteredMeasure δ`** for `μ` on `a + ℤ δ`. -/
theorem conv_uniformCenteredMeasure_eq_withDensity [IsFiniteMeasure μ] (hδ : 0 < δ)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * δ)) :
    μ ∗ uniformCenteredMeasure δ = (volume : Measure ℝ).withDensity (fun y ↦ ENNReal.ofReal
      (∑' k : ℤ, (Set.Ioo (a + (k : ℝ) * δ - δ / 2) (a + (k : ℝ) * δ + δ / 2)).indicator
        (fun _ ↦ μ.real {a + (k : ℝ) * δ} / δ) y)) := by
  set x : ℤ → ℝ := fun k ↦ a + (k : ℝ) * δ; set I := fun k ↦ Set.Ioo (x k - δ / 2) (x k + δ / 2)
  obtain ⟨-, -, -, hofReal, -, hm_enn⟩ := cellIndicatorSum_spec a hδ
    (c := fun k ↦ μ.real {x k} / δ) (fun _ ↦ div_nonneg measureReal_nonneg hδ.le)
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_conv hφ,
    lintegral_withDensity_eq_lintegral_mul₀ hm_enn.aemeasurable hφ.aemeasurable]
  conv_lhs => rw [measure_eq_sum_dirac_of_ae_mem_range_lattice hδ.ne' hae]
  rw [lintegral_sum_measure, tsum_congr fun k ↦ show
      (∫⁻ z, (∫⁻ u, φ (z + u) ∂uniformCenteredMeasure δ) ∂(μ {x k} • Measure.dirac (x k))) =
        ∫⁻ y, (I k).indicator (fun _ ↦ ENNReal.ofReal (μ.real {x k} / δ)) y * φ y ∂volume by
    rw [lintegral_smul_measure, lintegral_dirac, uniformCenteredMeasure_of_pos hδ,
      lintegral_smul_measure, ← lintegral_indicator measurableSet_Ioo, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, show (∫⁻ u, (Set.Ioo (-δ / 2) (δ / 2)).indicator (fun u ↦ φ (x k + u)) u) =
        ∫⁻ y, (I k).indicator φ y by
        rw [← lintegral_add_left_eq_self ((I k).indicator φ) (x k)]
        refine lintegral_congr fun u ↦ ?_
        have hmem : x k + u ∈ I k ↔ u ∈ Set.Ioo (-δ / 2) (δ / 2) :=
          ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
            fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
        by_cases hu : u ∈ Set.Ioo (-δ / 2) (δ / 2) <;>
          [rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.2 hu)];
           rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.1 hu)]],
      show μ {x k} * (ENNReal.ofReal δ)⁻¹ = ENNReal.ofReal (μ.real {x k} / δ) by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_inv_of_pos hδ],
      ← lintegral_const_mul _ (hφ.indicator measurableSet_Ioo)]
    refine lintegral_congr fun y ↦ ?_; by_cases hy : y ∈ I k <;>
      [rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy];
       rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, zero_mul]],
    ← lintegral_tsum
      (f := fun k y ↦ (I k).indicator (fun _ ↦ ENNReal.ofReal (μ.real {x k} / δ)) y * φ y)
      (fun _ ↦ ((measurable_const.indicator measurableSet_Ioo).mul hφ).aemeasurable)]
  exact lintegral_congr fun y ↦ by
    dsimp only [Pi.mul_apply, I, x] at hofReal ⊢; rw [hofReal y, ENNReal.tsum_mul_right]

/-- Radon–Nikodym derivative of `μ ∗ uniformCenteredMeasure δ` with respect to Lebesgue measure. -/
theorem rnDeriv_conv_uniformCenteredMeasure_ae_eq [IsFiniteMeasure μ] (hδ : 0 < δ)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * δ)) :
    (fun y ↦ ((μ ∗ uniformCenteredMeasure δ).rnDeriv volume y).toReal) =ᵐ[volume] fun y ↦
      ∑' k : ℤ, (Set.Ioo (a + (k : ℝ) * δ - δ / 2) (a + (k : ℝ) * δ + δ / 2)).indicator
        (fun _ ↦ μ.real {a + (k : ℝ) * δ} / δ) y := by
  obtain ⟨-, -, hf_nn, -, -, hm_enn⟩ := cellIndicatorSum_spec a hδ
    (c := fun k ↦ μ.real {a + (k : ℝ) * δ} / δ) (fun _ ↦ div_nonneg measureReal_nonneg hδ.le)
  filter_upwards [conv_uniformCenteredMeasure_eq_withDensity hδ hae ▸
    Measure.rnDeriv_withDensity volume hm_enn] with y hy; rw [hy, ENNReal.toReal_ofReal (hf_nn y)]

/-- **Unconditional extended-real uniform-dithering entropy bridge**: for any probability measure
`μ` with `HasLatticeSpan μ δ`, `diffEntropy (μ ∗ uniformCenteredMeasure δ) = H(μ) + log δ`. -/
theorem diffEntropy_conv_uniformCenteredMeasure_eq_ereal [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) : diffEntropy (μ ∗ uniformCenteredMeasure δ) =
      (shannonEntropy μ : EReal) + (Real.log δ : EReal) := by
  obtain ⟨hδ, a, hae⟩ := hμ; set x : ℤ → ℝ := fun k ↦ a + (k : ℝ) * δ
  set I : ℤ → Set ℝ := fun k ↦ Set.Ioo (x k - δ / 2) (x k + δ / 2); set p := fun k ↦ μ.real {x k}
  have hp_nn : ∀ k, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hp_le1 : ∀ k, p k ≤ 1 := fun k ↦ by simp [p]
  obtain ⟨hf_single, hf_zero, hf_nn, -, hf_meas, -⟩ :=
    cellIndicatorSum_spec a hδ (c := fun k ↦ p k / δ) (fun k ↦ div_nonneg (hp_nn k) hδ.le)
  obtain ⟨hW_single, hW_zero, hW_nn, hW_ofReal, hW_meas, -⟩ :=
    cellIndicatorSum_spec a hδ (c := fun k ↦ Real.negMulLog (p k) / δ)
      (fun k ↦ div_nonneg (Real.negMulLog_nonneg (hp_nn k) (hp_le1 k)) hδ.le)
  set f : ℝ → ℝ := fun y ↦ ∑' k : ℤ, (I k).indicator (fun _ ↦ p k / δ) y
  set W₁_pos : ℝ → ℝ := fun y ↦ ∑' k : ℤ, (I k).indicator (fun _ ↦ Real.negMulLog (p k) / δ) y
  have hwd : μ ∗ uniformCenteredMeasure δ =
      volume.withDensity (fun y ↦ ((f y).toNNReal : ℝ≥0∞)) := by
    rw [conv_uniformCenteredMeasure_eq_withDensity hδ hae]
    exact withDensity_congr_ae (ae_of_all _ fun y ↦ by dsimp [ENNReal.ofReal])
  have hf_int : Integrable f volume := (Measure.integrable_toReal_rnDeriv
    (μ := μ ∗ uniformCenteredMeasure δ)).congr (rnDeriv_conv_uniformCenteredMeasure_ae_eq hδ hae)
  have hf_int_one : ∫ y, f y ∂volume = 1 := by
    rw [← integral_congr_ae (rnDeriv_conv_uniformCenteredMeasure_ae_eq hδ hae),
      Measure.integral_toReal_rnDeriv (hwd ▸ withDensity_absolutelyContinuous _ _), probReal_univ]
  have hsplit : (fun y : ℝ ↦ ((f y).toNNReal : ℝ) * Real.log (f y).toNNReal) =
      fun y : ℝ ↦ -W₁_pos y + (-Real.log δ) * f y := funext fun y ↦ by
    rw [Real.coe_toNNReal (f y) (hf_nn y)]; by_cases hex : ∃ k₀ : ℤ, y ∈ I k₀
    · obtain ⟨k₀, hk₀⟩ := hex; rw [hf_single y k₀ hk₀, hW_single y k₀ hk₀]
      rcases eq_or_ne (p k₀) 0 with hp0 | hp_ne <;>
        [simp [hp0]; (rw [Real.log_div hp_ne hδ.ne', Real.negMulLog]; ring)]
    · push Not at hex; rw [hf_zero y hex, hW_zero y hex]; simp
  have hpot_W₁ : TauCeti.potentialEnergy (fun y ↦ -W₁_pos y) volume =
      -(shannonEntropy μ : EReal) := by
    have hpos0 : (∫⁻ y, ENNReal.ofReal (-W₁_pos y) ∂volume) = 0 :=
      (lintegral_congr fun y ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.2 (hW_nn y))).trans
        lintegral_zero
    rw [TauCeti.potentialEnergy_of_lintegral_ne_top (by rw [hpos0]; exact ENNReal.zero_ne_top),
      hpos0, EReal.coe_ennreal_zero, zero_sub]; congr 2; simp_rw [neg_neg, hW_ofReal]
    rw [lintegral_tsum fun _ ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable,
      tsum_congr fun k ↦ by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const,
          show volume (I k) = ENNReal.ofReal δ by dsimp [I, x]; rw [Real.volume_Ioo]; congr 1; ring,
          ← ENNReal.ofReal_mul (div_nonneg (Real.negMulLog_nonneg (hp_nn k) (hp_le1 k)) hδ.le),
          div_mul_cancel₀ _ hδ.ne'], shannonEntropy_def]
    have hsupp : Function.support (fun z : ℝ ↦ ENNReal.ofReal (Real.negMulLog (μ.real {z}))) ⊆
        Set.range x := fun z hz ↦ by
      by_contra hnot
      have hz0 : μ {z} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae)
      exact hz (by dsimp only; rw [measureReal_def, hz0, ENNReal.toReal_zero, Real.negMulLog_zero,
        ENNReal.ofReal_zero])
    exact (ProbabilityTheory.injective_lattice_map a hδ.ne').tsum_eq hsupp
  rw [diffEntropy_def, relDiffEntropy_def, hwd,
    TauCeti.boltzmannEntropy_withDensity hf_meas.real_toNNReal.aemeasurable, hsplit,
    TauCeti.potentialEnergy_add_of_integrable (V := fun y ↦ -W₁_pos y)
      hW_meas.neg.aestronglyMeasurable (hf_int.const_mul (-Real.log δ)),
    hpot_W₁, integral_const_mul, hf_int_one, mul_one,
    EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)),
    neg_neg, EReal.coe_neg, sub_eq_add_neg, neg_neg]

private lemma memLp_and_moments_conv_uniformCenteredMeasure [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hδ : 0 < δ) : MemLp id 2 (μ ∗ uniformCenteredMeasure δ) ∧
      (∫ z, z ∂(μ ∗ uniformCenteredMeasure δ)) = ∫ x, x ∂μ ∧
      Var[id; μ ∗ uniformCenteredMeasure δ] = Var[id; μ] + δ ^ 2 / 12 := by
  set ν := uniformCenteredMeasure δ; have hν2 := memLp_id_two_uniformCenteredMeasure δ
  have hconv2 : MemLp id 2 (μ ∗ ν) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable).2
      ((h2.comp_measurePreserving measurePreserving_fst).add
        (hν2.comp_measurePreserving measurePreserving_snd))
  have hν_int : Integrable (fun u : ℝ ↦ u) ν := hν2.integrable one_le_two
  refine ⟨hconv2, ?_, ?_⟩
  · rw [integral_conv (f := fun z : ℝ ↦ z) (hconv2.integrable one_le_two)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [integral_add (integrable_const x) hν_int, integral_const, probReal_univ, one_smul,
      integral_id_uniformCenteredMeasure, add_zero]
  · rw [Measure.conv, variance_map measurable_id.aemeasurable measurable_add.aemeasurable,
      Function.id_comp, show (fun p : ℝ × ℝ ↦ p.1 + p.2) = fun p ↦ id p.1 + id p.2 from rfl,
      variance_add_prod h2 hν2, variance_id_uniformCenteredMeasure hδ]

/-- Square-integrable lattice probability laws on `ℝ` have finite discrete Shannon entropy. -/
theorem shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) (h2 : MemLp id 2 μ) : shannonEntropy μ ≠ ⊤ := fun htop ↦ by
  have hne := diffEntropy_ne_top_of_memLp_two
    (memLp_and_moments_conv_uniformCenteredMeasure h2 hμ.pos).1
  rw [diffEntropy_conv_uniformCenteredMeasure_eq_ereal hμ, htop, EReal.coe_ennreal_top,
    EReal.top_add_coe] at hne; exact hne rfl

/-- **Uniform-dithering differential-entropy bridge** under finite second moment. -/
theorem diffEntropy_conv_uniformCenteredMeasure [IsProbabilityMeasure μ] (hμ : HasLatticeSpan μ δ)
    (h2 : MemLp id 2 μ) : diffEntropy (μ ∗ uniformCenteredMeasure δ) =
      (((shannonEntropy μ).toReal + Real.log δ : ℝ) : EReal) := by
  rw [diffEntropy_conv_uniformCenteredMeasure_eq_ereal hμ,
    ← EReal.coe_ennreal_toReal (shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two hμ h2),
    ← EReal.coe_add]

/-- Real-valued form of the uniform-dithering differential-entropy bridge. -/
theorem toReal_diffEntropy_conv_uniformCenteredMeasure [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) (h2 : MemLp id 2 μ) :
    (diffEntropy (μ ∗ uniformCenteredMeasure δ)).toReal = (shannonEntropy μ).toReal + Real.log δ :=
  by rw [diffEntropy_conv_uniformCenteredMeasure hμ h2, EReal.toReal_coe]

private lemma klDiv_conv_uniformCenteredMeasure_aux [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) (h2 : MemLp id 2 μ) :
    klDiv (μ ∗ uniformCenteredMeasure δ)
      (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal) ≠ ⊤ ∧
    (shannonEntropy μ).toReal + Real.log δ =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + δ ^ 2 / 12)) -
        (klDiv (μ ∗ uniformCenteredMeasure δ)
          (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal)).toReal := by
  obtain ⟨hconv2, hmean, hvar⟩ := memLp_and_moments_conv_uniformCenteredMeasure h2 hμ.pos
  have hv_pos : 0 < Var[id; μ ∗ uniformCenteredMeasure δ] := by
    rw [hvar]; have := variance_nonneg id μ; have := hμ.pos; positivity
  have hpyth := diffEntropy_eq_gaussian_sub_klDiv hconv2 hv_pos
  rw [diffEntropy_conv_uniformCenteredMeasure hμ h2, hmean, hvar] at hpyth
  have hne : klDiv (μ ∗ uniformCenteredMeasure δ)
      (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.coe_ennreal_top, EReal.sub_top] at hpyth; exact EReal.coe_ne_bot _ hpyth
  rw [← EReal.coe_ennreal_toReal hne, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hpyth
  exact ⟨hne, hpyth⟩

/-- Finiteness of `klDiv (μ ∗ uniformCenteredMeasure δ)` relative to its moment-matched Gaussian. -/
theorem klDiv_conv_uniformCenteredMeasure_gaussianReal_ne_top [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) (h2 : MemLp id 2 μ) : klDiv (μ ∗ uniformCenteredMeasure δ)
      (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal) ≠ ⊤ :=
  (klDiv_conv_uniformCenteredMeasure_aux hμ h2).1

/-- **Exact Gaussian relative-entropy defect identity for uniform-dithered lattice laws**. -/
theorem toReal_shannonEntropy_add_log_eq_gaussian_sub_klDiv [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ δ) (h2 : MemLp id 2 μ) : (shannonEntropy μ).toReal + Real.log δ =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + δ ^ 2 / 12)) -
        (klDiv (μ ∗ uniformCenteredMeasure δ)
          (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal)).toReal :=
  (klDiv_conv_uniformCenteredMeasure_aux hμ h2).2

/-- **Massey–Bobkov–Rioul lattice entropy bound**: for square-integrable `μ` with span `δ`,
`(shannonEntropy μ).toReal + log δ ≤ 2⁻¹ * log (2 * π * e * (Var[id; μ] + δ ^ 2 / 12))`. -/
theorem toReal_shannonEntropy_add_log_le [IsProbabilityMeasure μ] (hμ : HasLatticeSpan μ δ)
    (h2 : MemLp id 2 μ) : (shannonEntropy μ).toReal + Real.log δ ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + δ ^ 2 / 12)) := by
  rw [toReal_shannonEntropy_add_log_eq_gaussian_sub_klDiv hμ h2]
  linarith [ENNReal.toReal_nonneg (a := klDiv (μ ∗ uniformCenteredMeasure δ)
    (gaussianReal (∫ x, x ∂μ) (Var[id; μ] + δ ^ 2 / 12).toNNReal))]

/-- **Strict Massey–Bobkov–Rioul lattice entropy bound** for square-integrable `μ` with span `δ`. -/
theorem toReal_shannonEntropy_add_log_lt [IsProbabilityMeasure μ] (hμ : HasLatticeSpan μ δ)
    (h2 : MemLp id 2 μ) : (shannonEntropy μ).toReal + Real.log δ <
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + δ ^ 2 / 12)) := by
  refine lt_of_le_of_ne (toReal_shannonEntropy_add_log_le hμ h2) fun heq ↦ ?_
  obtain ⟨hconv2, hmean, hvar⟩ := memLp_and_moments_conv_uniformCenteredMeasure h2 hμ.pos
  set v₀ := Var[id; μ] + δ ^ 2 / 12
  have hv₀_pos : 0 < v₀ := by dsimp [v₀]; have := variance_nonneg id μ; have := hμ.pos; positivity
  have hgauss := (diffEntropy_eq_iff_gaussianReal hconv2 hv₀_pos hvar.le).1
    (by rw [diffEntropy_conv_uniformCenteredMeasure hμ h2, heq])
  rw [hmean] at hgauss; obtain ⟨hδ, a, hae⟩ := hμ
  obtain ⟨hf_single, -, -, -, -, -⟩ := cellIndicatorSum_spec a hδ
    (c := fun j ↦ μ.real {a + (j : ℝ) * δ} / δ) (fun _ ↦ div_nonneg measureReal_nonneg hδ.le)
  set m := ∫ x, x ∂μ; obtain ⟨n, hn⟩ := exists_nat_gt ((m - a + δ) / δ)
  let k : ℤ := (n : ℤ); set xk := a + (k : ℝ) * δ
  have hmk : m + δ ≤ xk := by have := (div_lt_iff₀ hδ).1 hn; dsimp [xk, k]; push_cast; linarith
  let J (u : ℝ) : Set ℝ := Set.Ioo u (u + δ / 4)
  have hvol (u : ℝ) : volume (J u) = ENNReal.ofReal (δ / 4) := by
    dsimp [J]; rw [Real.volume_Ioo]; ring_nf
  have hP_J (u : ℝ) (hsub : J u ⊆ Set.Ioo (xk - δ / 2) (xk + δ / 2)) :
      (μ ∗ uniformCenteredMeasure δ) (J u) =
        ENNReal.ofReal (μ.real {xk} / δ) * ENNReal.ofReal (δ / 4) := by
    rw [conv_uniformCenteredMeasure_eq_withDensity hδ hae, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo (fun y hy ↦
        congrArg ENNReal.ofReal (hf_single y k (hsub hy))), setLIntegral_const, hvol]
  have hPA_eq_PB : gaussianReal m v₀.toNNReal (J (xk - δ / 2)) =
      gaussianReal m v₀.toNNReal (J xk) := by
    rw [← hgauss, hP_J _ (fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩),
      hP_J _ (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  set v : ℝ≥0 := v₀.toNNReal; have hv_ne : v ≠ 0 := (Real.toNNReal_pos.2 hv₀_pos).ne'
  have hv_coe : (v : ℝ) = v₀ := Real.coe_toNNReal v₀ hv₀_pos.le
  have hpdf_anti {y₁ y₂ : ℝ} (h₁ : m ≤ y₁) (h₂ : y₁ ≤ y₂) :
      gaussianPDFReal m v y₂ ≤ gaussianPDFReal m v y₁ := by
    dsimp only [gaussianPDFReal]; rw [hv_coe]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2 * v₀)]; nlinarith
  set c₁ := gaussianPDFReal m v (xk - δ / 4); set c₂ := gaussianPDFReal m v xk
  have hc_lt : c₂ < c₁ := by
    dsimp only [c₁, c₂, gaussianPDFReal]; rw [hv_coe]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_)
      (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
    rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * v₀)]; nlinarith [hmk, hδ]
  have hc₂_pos : 0 < c₂ := gaussianPDFReal_pos m v xk hv_ne
  have hGA : ENNReal.ofReal (c₁ * (δ / 4)) ≤ gaussianReal m v (J (xk - δ / 2)) := by
    rw [ENNReal.ofReal_mul (hc₂_pos.trans hc_lt).le, gaussianReal_apply m hv_ne,
      ← hvol (xk - δ / 2), ← setLIntegral_const]
    exact setLIntegral_mono (measurable_gaussianPDF m v) fun y hy ↦
      ENNReal.ofReal_le_ofReal (hpdf_anti (by linarith [hy.1, hmk]) (by linarith [hy.2]))
  have hGB : gaussianReal m v (J xk) ≤ ENNReal.ofReal (c₂ * (δ / 4)) := by
    rw [ENNReal.ofReal_mul hc₂_pos.le, gaussianReal_apply m hv_ne, ← hvol xk, ← setLIntegral_const]
    exact setLIntegral_mono measurable_const fun y hy ↦
      ENNReal.ofReal_le_ofReal (hpdf_anti (by linarith [hmk]) hy.1.le)
  exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (hc₂_pos.trans hc_lt) (by linarith)) |>.2
    (mul_lt_mul_of_pos_right hc_lt (by linarith))).trans_le (hGA.trans_eq hPA_eq_PB)).not_ge hGB
end UniformDitherBridgeAndMassey
end InformationTheory
end
