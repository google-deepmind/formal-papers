module

public import PaperLib.Analysis.Fourier.TestSpace.Basic
public import PaperLib.Analysis.Fourier.TestSpace.Slice
public import PaperLib.MeasureTheory.Function.MixedLp

import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Separable Interval–Test Density in Mixed-Norm Spaces

On $T \in (0, \infty]$, a finite-dimensional real inner product space $E$ with Lebesgue measure,
and a second-countable Banach space $H$, finite separable open-interval tensor sums
$\sum_{i=1}^n \mathbf{1}_{(a_i, b_i)}(t)\,f_i(x)$ ($0 < a_i < b_i < T$, $f_i \in D$) are dense in
$L^{q,p}(E \times (0, T); H)$ and $L^{q,p}_{\mathrm{loc}}(E \times (0, T); H)$ ($1 \le p, q <
\infty$, measured via `MeasureTheory.eMixedLpNorm (f ∘ Prod.swap) q p volume μ`) whenever
$D \subseteq L^q(E; H)$ is dense, including compactly Fourier-supported Schwartz functions.

## Main declarations

* `MeasureTheory.IooENN`, `MeasureTheory.exists_seq_tendsto_IooENN`: open interval $(0, T)$ and
  monotone bounded-interval exhaustion.
* `MeasureTheory.eMixedLpNorm_swap_eq_eLpNorm_sliceToLp`: identification of
  `MeasureTheory.eMixedLpNorm (f ∘ Prod.swap)` with the Bochner seminorm of
  `MeasureTheory.sliceToLp`.
* `MeasureTheory.separableOpenIntervalSpan`: separable open-interval tensor span $\mathcal{A}(T, D)$
  with algebraic closure, joint measurability, and interior time-support enclosure.
* `MeasureTheory.exists_sum_indicator_Ioo_eLpNorm_sub_lt`: 1D $L^p(0, T)$ open-interval indicator
  sum approximation.
* `MeasureTheory.exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt`,
  `MeasureTheory.exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt_loc`,
  `MeasureTheory.exists_seq_mem_separableOpenIntervalSpan_tendsto_loc`: global, local, and
  sequential $L^{q,p}$ density.
* `MeasureTheory.compactFourierFunSet`,
  `MeasureTheory.mem_separableOpenIntervalSpan_compactFourierFunSet_iff`,
  `MeasureTheory.exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt`,
  `MeasureTheory.exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt_loc`,
  `MeasureTheory.exists_seq_mem_separableOpenIntervalSpan_compactFourier_tendsto_loc`:
  density with compactly Fourier-supported Schwartz spatial profiles.

## References

* Jae-Hwan Choi, Ildoo Kim, *Well-Posedness for Cauchy Problems with Singular Time-Measurable
  Pseudo-Differential Operators in Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces*,
  arXiv:2608.19717 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric MeasureTheory Real Set Topology
open scoped BigOperators ENNReal SchwartzMap symmDiff

namespace MeasureTheory

/-! ### Section 1: Open Time Interval `(0, T)` for Extended-Real Horizon `T : ℝ≥0∞` -/

section IooENN

/-- The open positive time interval `(0, T)` in `ℝ` (`0 < t` and `ENNReal.ofReal t < T`). -/
@[expose]
def IooENN (T : ℝ≥0∞) : Set ℝ := {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T}

/-- Definitional unfolding of `IooENN`. -/
theorem IooENN_def (T : ℝ≥0∞) : IooENN T = {t : ℝ | 0 < t ∧ ENNReal.ofReal t < T} := rfl

@[simp, grind =]
theorem mem_IooENN {T : ℝ≥0∞} {t : ℝ} : t ∈ IooENN T ↔ 0 < t ∧ ENNReal.ofReal t < T := Iff.rfl

@[simp, grind =]
theorem IooENN_zero : IooENN 0 = ∅ := by ext t; simp

/-- At `T = ⊤`, `IooENN ⊤` is the open half-line `(0, ∞)`. -/
@[simp, grind =]
theorem IooENN_top : IooENN ⊤ = Ioi 0 := by ext t; simp [ENNReal.ofReal_lt_top]

/-- At a real endpoint `T₀`, `IooENN (ENNReal.ofReal T₀)` coincides with `Set.Ioo 0 T₀`. -/
@[simp, grind =]
theorem IooENN_ofReal (T₀ : ℝ) : IooENN (ENNReal.ofReal T₀) = Ioo 0 T₀ := by
  ext t; simp only [mem_IooENN, mem_Ioo, and_congr_right_iff]; intro ht
  rcases le_or_gt T₀ 0 with hT₀ | hT₀
  · simp [ENNReal.ofReal_of_nonpos hT₀, not_lt.mpr (hT₀.trans ht.le)]
  · exact ENNReal.ofReal_lt_ofReal_iff hT₀

/-- Monotonicity of `IooENN` with respect to the horizon `T`. -/
theorem IooENN_mono {T₁ T₂ : ℝ≥0∞} (h : T₁ ≤ T₂) : IooENN T₁ ⊆ IooENN T₂ :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans_le h⟩

/-- Any bounded open interval `Ioo 0 T'` with `ENNReal.ofReal T' ≤ T` lies inside `IooENN T`. -/
theorem Ioo_subset_IooENN {T' : ℝ} {T : ℝ≥0∞} (h : ENNReal.ofReal T' ≤ T) :
    Ioo 0 T' ⊆ IooENN T := IooENN_ofReal T' ▸ IooENN_mono h

/-- `IooENN T` is an open subset of `ℝ`. -/
theorem isOpen_IooENN (T : ℝ≥0∞) : IsOpen (IooENN T) :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

/-- `IooENN T` is Borel measurable in `ℝ`. -/
theorem measurableSet_IooENN (T : ℝ≥0∞) : MeasurableSet (IooENN T) :=
  (isOpen_IooENN T).measurableSet

/-- For `0 < T`, there exists `T' > 0` with `ENNReal.ofReal T' < T`. -/
theorem exists_gt_IooENN {T : ℝ≥0∞} (hT : 0 < T) : ∃ T' : ℝ, 0 < T' ∧ ENNReal.ofReal T' < T := by
  rcases eq_or_ne T ⊤ with rfl | hT_top
  · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
  · let T₀ : ℝ := T.toReal
    have hpos : 0 < T₀ := ENNReal.toReal_pos hT.ne' hT_top
    exact ⟨T₀ / 2, half_pos hpos,
      (ENNReal.ofReal_toReal hT_top) ▸ (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (half_lt_self hpos)⟩

/-- Whenever `0 < T`, `IooENN T` admits a monotone exhaustion by bounded open intervals
`Ioo 0 (Tseq k)` with `0 < Tseq k`, `ENNReal.ofReal (Tseq k) < T`, and `ofReal (Tseq k) → T`. -/
theorem exists_seq_tendsto_IooENN {T : ℝ≥0∞} (hT : 0 < T) :
    ∃ Tseq : ℕ → ℝ, Monotone Tseq ∧ (∀ k, 0 < Tseq k ∧ ENNReal.ofReal (Tseq k) < T) ∧
      Tendsto (fun k ↦ ENNReal.ofReal (Tseq k)) atTop (𝓝 T) ∧ IooENN T = ⋃ k, Ioo 0 (Tseq k) := by
  rcases eq_or_ne T ⊤ with rfl | hT_top
  · refine ⟨fun k ↦ (k : ℝ) + 1, fun i j hij ↦ by linarith [(Nat.cast_le (α := ℝ)).mpr hij],
      fun _ ↦ ⟨by positivity, ENNReal.ofReal_lt_top⟩, ?_, ?_⟩
    · rw [show (fun k : ℕ ↦ ENNReal.ofReal ((k : ℝ) + 1)) = fun k : ℕ ↦ (k : ℝ≥0∞) + 1 by
        ext k; simp [ENNReal.ofReal_add]]
      exact ENNReal.tendsto_nat_nhds_top.add_const 1
    · ext t; simp only [IooENN_top, mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun ht ↦ let ⟨k, hk⟩ := exists_nat_gt t; ⟨k, ht, hk.trans (lt_add_one _)⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
  · let T₀ : ℝ := T.toReal
    have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos hT.ne' hT_top
    have hT₀_eq : ENNReal.ofReal T₀ = T := ENNReal.ofReal_toReal hT_top
    let Tseq : ℕ → ℝ := fun k ↦ T₀ * (((k : ℝ) + 1) / ((k : ℝ) + 2))
    have hmono : Monotone Tseq := fun i j hij ↦ mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [(Nat.cast_le (α := ℝ)).mpr hij])) hT₀_pos.le
    have hbnd : ∀ k, 0 < Tseq k ∧ ENNReal.ofReal (Tseq k) < T := fun k ↦
      ⟨mul_pos hT₀_pos (div_pos (by positivity) (by positivity)), hT₀_eq ▸
        (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr
          (mul_lt_of_lt_one_right hT₀_pos ((div_lt_one (by positivity)).mpr (by linarith)))⟩
    have htend_real : Tendsto Tseq atTop (𝓝 T₀) := by
      have heq : Tseq = fun k : ℕ ↦ T₀ * (1 - 1 / ((k : ℝ) + 2)) := by
        ext k; dsimp only [Tseq]; congr 1; field_simp; ring
      have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
          dsimp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
      have hsub : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa [heq] using hsub.const_mul T₀
    refine ⟨Tseq, hmono, hbnd, hT₀_eq ▸ (ENNReal.continuous_ofReal.tendsto T₀).comp htend_real, ?_⟩
    ext t; simp only [mem_IooENN, mem_iUnion, mem_Ioo]
    refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨k, ht0, htk⟩ ↦
      ⟨ht0, ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans htk)).mpr htk).trans (hbnd k).2⟩⟩
    obtain ⟨k, hk⟩ := (htend_real.eventually
      (Ioi_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mp (hT₀_eq.symm ▸ htT)))).exists
    exact ⟨k, ht0, hk⟩
end IooENN

/-! ### Section 2: Mixed-Norm $L^{q,p}$ Slice Identification -/

private lemma ae_memLp_of_eMixedLpNorm_swap_lt_top {E H : Type*} [MeasureSpace E]
    [NormedAddCommGroup H] {q p : ℝ≥0∞} (hq0 : q ≠ 0) (hp0 : p ≠ 0) {μ : Measure ℝ}
    {f : ℝ × E → H} (hfin : eMixedLpNorm (f ∘ Prod.swap) q p volume μ < ⊤) :
    ∀ᵐ t ∂μ, MemLp (fun x : E ↦ f (t, x)) q volume := by
  rw [eMixedLpNorm_swap] at hfin
  exact (TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hfin.ne).mono fun _ ht ↦
    (memLp_iff_eLpNorm_of_ne_zero hq0).mpr ht

section SliceIdentification
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [SecondCountableTopology H]

/-- **Identification of `eMixedLpNorm (f ∘ Prod.swap)` with the Bochner seminorm of `sliceToLp`**
(`1 ≤ q < ∞`). -/
theorem eMixedLpNorm_swap_eq_eLpNorm_sliceToLp {q p : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {μ : Measure ℝ} {f : ℝ × E → H} (hf : AEStronglyMeasurable f (μ.prod volume))
    (hf_mem : ∀ᵐ t ∂μ, MemLp (fun x : E ↦ f (t, x)) q volume) :
    eMixedLpNorm (f ∘ Prod.swap) q p volume μ = eLpNorm (sliceToLp q volume f) p μ := by
  rw [← eLpNorm_eNorm _ (aestronglyMeasurable_sliceToLp hq_top hf hf_mem), eMixedLpNorm_swap]
  exact eLpNorm_congr_ae (hf_mem.mono fun _ ht ↦ by
    dsimp only; rw [Lp.eNorm_def, eLpNorm_sliceToLp ht])
end SliceIdentification

/-! ### Section 3: Separable Open-Interval Tensor Span -/

section SeparableOpenIntervalSpan

/-- **Separable open-interval tensor span** $\mathcal{A}(T, D)$: finite sums
$(t, x) \mapsto \sum_{i=1}^n \mathbf{1}_{(a_i, b_i)}(t)\,f_i(x)$ ($0 < a_i < b_i < T$, $f_i \in D$).
-/
@[expose]
def separableOpenIntervalSpan {E H : Type*} [AddCommMonoid H]
    (T : ℝ≥0∞) (D : Set (E → H)) : Set (ℝ × E → H) :=
  {g | ∃ (n : ℕ) (a b : Fin n → ℝ) (f : Fin n → E → H),
    (∀ i, 0 < a i ∧ a i < b i ∧ ENNReal.ofReal (b i) < T) ∧ (∀ i, f i ∈ D) ∧
    g = fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ f i p.2) p.1}

/-- Definitional unfolding of `separableOpenIntervalSpan`. -/
theorem separableOpenIntervalSpan_def {E H : Type*} [AddCommMonoid H]
    (T : ℝ≥0∞) (D : Set (E → H)) :
    separableOpenIntervalSpan T D = {g | ∃ (n : ℕ) (a b : Fin n → ℝ) (f : Fin n → E → H),
      (∀ i, 0 < a i ∧ a i < b i ∧ ENNReal.ofReal (b i) < T) ∧ (∀ i, f i ∈ D) ∧
      g = fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ f i p.2) p.1} := rfl

/-- Membership characterization for `separableOpenIntervalSpan`. -/
theorem mem_separableOpenIntervalSpan {E H : Type*} [AddCommMonoid H]
    {T : ℝ≥0∞} {D : Set (E → H)} {g : ℝ × E → H} :
    g ∈ separableOpenIntervalSpan T D ↔ ∃ (n : ℕ) (a b : Fin n → ℝ) (f : Fin n → E → H),
      (∀ i, 0 < a i ∧ a i < b i ∧ ENNReal.ofReal (b i) < T) ∧ (∀ i, f i ∈ D) ∧
      g = fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ f i p.2) p.1 := Iff.rfl

/-- The zero function belongs to `separableOpenIntervalSpan T D` via the empty sum (`n = 0`). -/
theorem zero_mem_separableOpenIntervalSpan {E H : Type*} [AddCommMonoid H]
    (T : ℝ≥0∞) (D : Set (E → H)) : (0 : ℝ × E → H) ∈ separableOpenIntervalSpan T D :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by ext; simp⟩

/-- `separableOpenIntervalSpan T D` is closed under addition by concatenating summand lists. -/
theorem add_mem_separableOpenIntervalSpan {E H : Type*} [AddCommMonoid H]
    {T : ℝ≥0∞} {D : Set (E → H)} {g₁ g₂ : ℝ × E → H}
    (hg₁ : g₁ ∈ separableOpenIntervalSpan T D) (hg₂ : g₂ ∈ separableOpenIntervalSpan T D) :
    g₁ + g₂ ∈ separableOpenIntervalSpan T D := by
  rcases hg₁ with ⟨n₁, a₁, b₁, f₁, hab₁, hf₁, rfl⟩; rcases hg₂ with ⟨n₂, a₂, b₂, f₂, hab₂, hf₂, rfl⟩
  refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, Fin.addCases f₁ f₂,
    fun i ↦ i.addCases (fun j ↦ by simpa using hab₁ j) (fun j ↦ by simpa using hab₂ j),
    fun i ↦ i.addCases (fun j ↦ by simpa using hf₁ j) (fun j ↦ by simpa using hf₂ j), ?_⟩
  ext p; rw [Pi.add_apply, Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]

/-- `separableOpenIntervalSpan T D` is closed under `c • ·` when `D` is closed under `c • ·`. -/
theorem smul_mem_separableOpenIntervalSpan {𝕜 E H : Type*} [AddCommMonoid H] [DistribSMul 𝕜 H]
    {T : ℝ≥0∞} {D : Set (E → H)} {c : 𝕜} (hD : ∀ f ∈ D, c • f ∈ D)
    {g : ℝ × E → H} (hg : g ∈ separableOpenIntervalSpan T D) :
    c • g ∈ separableOpenIntervalSpan T D := by
  rcases hg with ⟨n, a, b, f, hab, hf, rfl⟩
  refine ⟨n, a, b, fun i ↦ c • f i, hab, fun i ↦ hD (f i) (hf i), ?_⟩
  ext p; rw [Pi.smul_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p.1 ∈ Ioo (a i) (b i) <;> simp [hp]

/-- Monotonicity of `separableOpenIntervalSpan T D` in the spatial profile set `D`. -/
theorem separableOpenIntervalSpan_mono_domain {E H : Type*} [AddCommMonoid H]
    {T : ℝ≥0∞} {D₁ D₂ : Set (E → H)} (hD : D₁ ⊆ D₂) :
    separableOpenIntervalSpan T D₁ ⊆ separableOpenIntervalSpan T D₂ := by
  rintro _ ⟨n, a, b, f, hab, hf, rfl⟩; exact ⟨n, a, b, f, hab, fun i ↦ hD (hf i), rfl⟩

/-- Monotonicity of `separableOpenIntervalSpan T D` in the time horizon `T`. -/
theorem separableOpenIntervalSpan_mono_time {E H : Type*} [AddCommMonoid H]
    {T₁ T₂ : ℝ≥0∞} (hT : T₁ ≤ T₂) (D : Set (E → H)) :
    separableOpenIntervalSpan T₁ D ⊆ separableOpenIntervalSpan T₂ D := by
  rintro _ ⟨n, a, b, f, hab, hf, rfl⟩
  exact ⟨n, a, b, f, fun i ↦ ⟨(hab i).1, (hab i).2.1, (hab i).2.2.trans_le hT⟩, hf, rfl⟩

/-- Every element of `separableOpenIntervalSpan T D` is jointly `(μ ⊗ volume)`-almost-everywhere
strongly measurable when all profiles in `D` are `volume`-almost-everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_mem_separableOpenIntervalSpan
    {E H : Type*} [MeasureSpace E] [NormedAddCommGroup H] (μ : Measure ℝ) {T : ℝ≥0∞}
    {D : Set (E → H)} (hD : ∀ f ∈ D, AEStronglyMeasurable f volume)
    {g : ℝ × E → H} (hg : g ∈ separableOpenIntervalSpan T D) :
    AEStronglyMeasurable g (μ.prod volume) := by
  rcases hg with ⟨n, a, b, f, _, hf, rfl⟩
  rw [show (fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ f i p.2) p.1) =
      ∑ i : Fin n, (Ioo (a i) (b i) ×ˢ (univ : Set E)).indicator (fun p : ℝ × E ↦ f i p.2) by
    ext ⟨t, x⟩; rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ht : t ∈ Ioo (a i) (b i) <;> simp [ht]]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (hD (f i) (hf i)).comp_snd.indicator (measurableSet_Ioo.prod .univ)

/-- **Uniform interior time-support enclosure**: for `0 < T`, every
`g ∈ separableOpenIntervalSpan T D` vanishes outside some `Ioo a₀ b₀` with `0 < a₀ < b₀` and
`ENNReal.ofReal b₀ < T`, with all summand intervals in `[a₀, b₀]`. -/
theorem exists_time_support_subset_Ioo_of_mem_separableOpenIntervalSpan
    {E H : Type*} [AddCommMonoid H] {T : ℝ≥0∞} (hT : 0 < T)
    {D : Set (E → H)} {g : ℝ × E → H} (hg : g ∈ separableOpenIntervalSpan T D) :
    ∃ a₀ b₀ : ℝ, 0 < a₀ ∧ a₀ < b₀ ∧ ENNReal.ofReal b₀ < T ∧
      (∀ t x, t ∉ Ioo a₀ b₀ → g (t, x) = 0) ∧
      ∃ (n : ℕ) (a b : Fin n → ℝ) (f : Fin n → E → H),
        (∀ i, a₀ ≤ a i ∧ a i < b i ∧ b i ≤ b₀) ∧ (∀ i, f i ∈ D) ∧
        g = fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ f i p.2) p.1 := by
  rcases hg with ⟨n, a, b, f, hab, hf, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨b₀, hb_pos, hb_lt⟩ := exists_gt_IooENN hT
    exact ⟨b₀ / 2, b₀, half_pos hb_pos, half_lt_self hb_pos, hb_lt,
      fun _ _ _ ↦ by simp, 0, a, b, f, fun i ↦ i.elim0, hf, rfl⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let a₀ : ℝ := Finset.univ.inf' hne a; let b₀ : ℝ := Finset.univ.sup' hne b
    have ha_le : ∀ i : Fin n, a₀ ≤ a i := fun i ↦ Finset.inf'_le a (Finset.mem_univ i)
    have hb_le : ∀ i : Fin n, b i ≤ b₀ := fun i ↦ Finset.le_sup' b (Finset.mem_univ i)
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne b
    have hb_lt_T : ENNReal.ofReal b₀ < T := by
      change ENNReal.ofReal (Finset.univ.sup' hne b) < T; rw [himax]; exact (hab imax).2.2
    refine ⟨a₀, b₀, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ (hab i).1,
      (ha_le ⟨0, hn⟩).trans_lt ((hab ⟨0, hn⟩).2.1.trans_le (hb_le ⟨0, hn⟩)), hb_lt_T,
      fun t x ht ↦ Finset.sum_eq_zero fun i _ ↦ ?_,
      n, a, b, f, fun i ↦ ⟨ha_le i, (hab i).2.1, hb_le i⟩, hf, rfl⟩
    refine indicator_of_notMem ?_ (fun _ : ℝ ↦ f i x)
    exact fun hti ↦ ht ⟨(ha_le i).trans_lt hti.1, hti.2.trans_le (hb_le i)⟩
end SeparableOpenIntervalSpan

/-! ### Section 4: One-Dimensional Open-Interval $L^p(0, T)$ Indicator Approximation -/

section IntervalApproximation

private lemma Ioo_sdiff_Icc_eq (a b c d : ℝ) :
    Ioo a b \ Icc c d = Ioo a (min b c) ∪ Ioo (max a d) b := by
  ext t; simp only [Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union, lt_min_iff, max_lt_iff]
  refine ⟨fun ⟨⟨hat, htb⟩, hnot⟩ ↦ (not_and_or.mp hnot).elim
    (fun h ↦ Or.inl ⟨hat, htb, lt_of_not_ge h⟩) (fun h ↦ Or.inr ⟨⟨hat, lt_of_not_ge h⟩, htb⟩), ?_⟩
  rintro (⟨hat, htb, htc⟩ | ⟨⟨hat, hdt⟩, htb⟩)
  · exact ⟨⟨hat, htb⟩, fun ⟨hct, _⟩ ↦ (not_le_of_gt htc) hct⟩
  · exact ⟨⟨hat, htb⟩, fun ⟨_, htd⟩ ↦ (not_le_of_gt hdt) htd⟩

private def listIooUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: L => Ioo p.1 p.2 ∪ listIooUnion L

private lemma mem_listIooUnion {L : List (ℝ × ℝ)} {t : ℝ} :
    t ∈ listIooUnion L ↔ ∃ p ∈ L, t ∈ Ioo p.1 p.2 := by induction L <;> simp [listIooUnion, *]

private lemma measurableSet_listIooUnion (L : List (ℝ × ℝ)) : MeasurableSet (listIooUnion L) := by
  induction L with | nil => exact .empty | cons _ _ ih => exact measurableSet_Ioo.union ih

private def keepIoo (a b : ℝ) : List (ℝ × ℝ) := if a < b then [(a, b)] else []

private lemma mem_keepIoo {a b : ℝ} {q : ℝ × ℝ} : q ∈ keepIoo a b ↔ a < b ∧ q = (a, b) := by
  dsimp only [keepIoo]; split_ifs with h <;> simp [h]

private lemma listIooUnion_keepIoo (a b : ℝ) : listIooUnion (keepIoo a b) = Ioo a b := by
  dsimp only [keepIoo]; split_ifs with h <;> simp [listIooUnion, h, Ioo_eq_empty]

private lemma pairwise_keepIoo (a b : ℝ) :
    (keepIoo a b).Pairwise (fun u v ↦ Disjoint (Ioo u.1 u.2) (Ioo v.1 v.2)) := by
  dsimp only [keepIoo]; split_ifs <;> simp

private def splitDiff (c d : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: L => keepIoo p.1 (min p.2 c) ++ keepIoo (max p.1 d) p.2 ++ splitDiff c d L

private lemma listIooUnion_append (L₁ L₂ : List (ℝ × ℝ)) :
    listIooUnion (L₁ ++ L₂) = listIooUnion L₁ ∪ listIooUnion L₂ := by
  ext t; simp [mem_listIooUnion, or_and_right, exists_or]

private lemma listIooUnion_splitDiff (c d : ℝ) (L : List (ℝ × ℝ)) :
    listIooUnion (splitDiff c d L) = listIooUnion L \ Icc c d := by
  induction L with
  | nil => simp [splitDiff, listIooUnion]
  | cons p L ih =>
    rw [splitDiff, listIooUnion_append, listIooUnion_append, listIooUnion_keepIoo,
      listIooUnion_keepIoo, ih, listIooUnion, Set.union_sdiff_distrib, Ioo_sdiff_Icc_eq]

private lemma mem_splitDiff_sub {c d : ℝ} {L : List (ℝ × ℝ)} {q : ℝ × ℝ}
    (hq : q ∈ splitDiff c d L) : q.1 < q.2 ∧ ∃ p ∈ L, p.1 ≤ q.1 ∧ q.2 ≤ p.2 := by
  induction L with
  | nil => simp [splitDiff] at hq
  | cons p L ih =>
    rw [splitDiff, List.mem_append, List.mem_append, mem_keepIoo, mem_keepIoo] at hq
    rcases hq with (⟨h, rfl⟩ | ⟨h, rfl⟩) | hq3
    · exact ⟨h, p, List.mem_cons_self, le_rfl, min_le_left _ _⟩
    · exact ⟨h, p, List.mem_cons_self, le_max_left _ _, le_rfl⟩
    · obtain ⟨hqq, p', hp', h1, h2⟩ := ih hq3
      exact ⟨hqq, p', List.mem_cons_of_mem _ hp', h1, h2⟩

private lemma pairwise_disjoint_splitDiff {c d : ℝ} (hcd : c ≤ d) {L : List (ℝ × ℝ)}
    (hdisj : L.Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2))) :
    (splitDiff c d L).Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) := by
  induction L with
  | nil => simp [splitDiff]
  | cons p L ih =>
    obtain ⟨hpL, hL⟩ := List.pairwise_cons.mp hdisj
    rw [splitDiff, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨pairwise_keepIoo _ _, pairwise_keepIoo _ _, ?_⟩, ih hL, fun u hu v hv ↦ ?_⟩
    · intro u hu v hv; obtain ⟨_, rfl⟩ := mem_keepIoo.mp hu; obtain ⟨_, rfl⟩ := mem_keepIoo.mp hv
      exact Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
        linarith [ht1.2, min_le_right p.2 c, ht2.1, le_max_right p.1 d]
    · obtain ⟨_, q, hqL, hq1, hq2⟩ := mem_splitDiff_sub hv
      have hsub : Ioo u.1 u.2 ⊆ Ioo p.1 p.2 := by
        rcases List.mem_append.mp hu with hu1 | hu2
        · obtain ⟨_, rfl⟩ := mem_keepIoo.mp hu1; exact Ioo_subset_Ioo le_rfl (min_le_left _ _)
        · obtain ⟨_, rfl⟩ := mem_keepIoo.mp hu2; exact Ioo_subset_Ioo (le_max_left _ _) le_rfl
      exact (hpL q hqL).mono hsub (Ioo_subset_Ioo hq1 hq2)

private def disjointify : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: L => p :: splitDiff p.1 p.2 (disjointify L)

private lemma disjointify_props {T : ℝ≥0∞} {L : List (ℝ × ℝ)}
    (hbnd : ∀ p ∈ L, 0 < p.1 ∧ p.1 < p.2 ∧ ENNReal.ofReal p.2 < T) :
    (∀ q ∈ disjointify L, 0 < q.1 ∧ q.1 < q.2 ∧ ENNReal.ofReal q.2 < T) ∧
      (disjointify L).Pairwise (fun p q ↦ Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2)) ∧
      listIooUnion (disjointify L) ⊆ listIooUnion L ∧
      volume (listIooUnion L \ listIooUnion (disjointify L)) = 0 := by
  induction L with
  | nil => simp [disjointify, listIooUnion]
  | cons p L ih =>
    have hp := hbnd p List.mem_cons_self
    obtain ⟨ih_bnd, ih_disj, ih_sub, ih_vol⟩ :=
      ih (fun q hq ↦ hbnd q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hq; rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · obtain ⟨hqq, r, hr, hr1, hr2⟩ := mem_splitDiff_sub hq
        exact ⟨(ih_bnd r hr).1.trans_le hr1, hqq,
          (ENNReal.ofReal_le_ofReal hr2).trans_lt (ih_bnd r hr).2.2⟩
    · rw [disjointify, List.pairwise_cons]
      refine ⟨fun q hq ↦ Set.disjoint_left.mpr fun t htp htq ↦ ?_,
        pairwise_disjoint_splitDiff hp.2.1.le ih_disj⟩
      have ht_u := mem_listIooUnion.mpr ⟨q, hq, htq⟩
      rw [listIooUnion_splitDiff] at ht_u; exact ht_u.2 ⟨htp.1.le, htp.2.le⟩
    · simp only [disjointify, listIooUnion, listIooUnion_splitDiff]
      exact union_subset_union_right _ (Set.sdiff_subset.trans ih_sub)
    · simp only [disjointify, listIooUnion, listIooUnion_splitDiff]
      have hsub_diff : (Ioo p.1 p.2 ∪ listIooUnion L) \
          (Ioo p.1 p.2 ∪ (listIooUnion (disjointify L) \ Icc p.1 p.2)) ⊆
          (listIooUnion L \ listIooUnion (disjointify L)) ∪ ({p.1, p.2} : Set ℝ) := by
        intro t ⟨ht_in, ht_out⟩; rw [mem_union, not_or] at ht_out
        rcases ht_in with htp | htL
        · exact (ht_out.1 htp).elim
        · by_cases htd : t ∈ listIooUnion (disjointify L)
          · have ht_icc : t ∈ Icc p.1 p.2 := by by_contra hnot; exact ht_out.2 ⟨htd, hnot⟩
            rcases eq_or_lt_of_le ht_icc.1 with rfl | h1
            · exact Or.inr (Or.inl rfl)
            · rcases eq_or_lt_of_le ht_icc.2 with rfl | h2
              · exact Or.inr (Or.inr rfl)
              · exact (ht_out.1 ⟨h1, h2⟩).elim
          · exact Or.inl ⟨htL, htd⟩
      have hpair : volume ({p.1, p.2} : Set ℝ) = 0 :=
        ((finite_singleton p.2).insert p.1).measure_zero volume
      refine le_antisymm (((measure_mono hsub_diff).trans (measure_union_le _ _)).trans ?_) bot_le
      simp [ih_vol, hpair]

private lemma indicator_iUnion_eq_sum_of_pairwise_disjoint {G : Type*} [AddCommMonoid G]
    {m : ℕ} {s : Fin m → Set ℝ} (hdisj : Pairwise (fun i j ↦ Disjoint (s i) (s j))) (v : G) :
    (⋃ j : Fin m, s j).indicator (fun _ : ℝ ↦ v) =
      fun t : ℝ ↦ ∑ j : Fin m, (s j).indicator (fun _ : ℝ ↦ v) t := by
  ext t; by_cases ht : ∃ j : Fin m, t ∈ s j
  · obtain ⟨j₀, hj₀⟩ := ht
    rw [indicator_of_mem (mem_iUnion.mpr ⟨j₀, hj₀⟩) (fun _ : ℝ ↦ v), Finset.sum_eq_single j₀]
    · exact (indicator_of_mem hj₀ (fun _ : ℝ ↦ v)).symm
    · exact fun j _ hj ↦
        indicator_of_notMem (Set.disjoint_left.mp (hdisj hj.symm) hj₀) (fun _ : ℝ ↦ v)
    · exact fun hnot ↦ (hnot (Finset.mem_univ j₀)).elim
  · push Not at ht
    rw [indicator_of_notMem (by simpa [mem_iUnion] using ht) (fun _ : ℝ ↦ v),
      Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (ht j) (fun _ : ℝ ↦ v)]

private lemma exists_measure_sdiff_lt_of_monotone {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_fin : volume s < ⊤) {V : ℕ → Set ℝ} (hV_mono : Monotone V)
    (hV_meas : ∀ n, MeasurableSet (V n)) (hsub : s ⊆ ⋃ n, V n) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ n, volume (s \ V n) < δ := by
  let D : ℕ → Set ℝ := fun n ↦ s \ V n
  have hD_anti : Antitone D := fun i j hij x hx ↦ ⟨hx.1, fun hVi ↦ hx.2 (hV_mono hij hVi)⟩
  have hD_meas : ∀ n, NullMeasurableSet (D n) volume :=
    fun n ↦ (hs_meas.diff (hV_meas n)).nullMeasurableSet
  have hD_inter : (⋂ n, D n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub (mem_iInter.mp ht 0).1)
    exact (mem_iInter.mp ht n).2 hn
  have hD_tendsto : Tendsto (fun n ↦ volume (D n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := (volume : Measure ℝ)), ← hD_inter]
    exact tendsto_measure_iInter_atTop hD_meas hD_anti
      ⟨0, ((measure_mono Set.sdiff_subset).trans_lt hs_fin).ne⟩
  exact (hD_tendsto.eventually (Iio_mem_nhds hδ)).exists

private lemma exists_disjoint_Ioo_symmDiff_lt {T : ℝ≥0∞} (hT : 0 < T)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ IooENN T)
    (hA_fin : volume A < ⊤) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), (∀ j, 0 < a j ∧ a j < b j ∧ ENNReal.ofReal (b j) < T) ∧
      Pairwise (fun i j ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) ∧
      volume (A ∆ (⋃ j : Fin m, Ioo (a j) (b j))) < η := by
  have hmin_pos : 0 < min η 1 := lt_min (pos_iff_ne_zero.mpr hη) zero_lt_one
  have hmin_fin : min η 1 ≠ ⊤ := ((min_le_right η 1).trans_lt ENNReal.one_lt_top).ne
  let η₀ : ℝ := (min η 1).toReal
  have hη₀_pos : 0 < η₀ := ENNReal.toReal_pos hmin_pos.ne' hmin_fin
  let δ : ℝ≥0∞ := ENNReal.ofReal (η₀ / 4)
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  have h3δ_lt : δ + δ + δ < η := by
    rw [show δ + δ + δ = ENNReal.ofReal (3 * (η₀ / 4)) by
      dsimp only [δ]; rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf]
    exact ((ENNReal.ofReal_lt_ofReal_iff hη₀_pos).mpr (by linarith)).trans_le
      ((ENNReal.ofReal_toReal hmin_fin).le.trans (min_le_left η 1))
  obtain ⟨Tseq, hTseq_mono, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  let J : ℕ → Set ℝ := fun k ↦ Ioo (1 / ((k : ℝ) + 1)) (Tseq k)
  have hJ_mono : Monotone J := fun i j hij ↦ Ioo_subset_Ioo
    (one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hij]))
    (hTseq_mono hij)
  have hJ_sub_T : IooENN T ⊆ ⋃ k, J k := fun t ht ↦ by
    obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp (hTseq_union ▸ ht)
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (1 / t)
    have ht_k₁ : 1 / ((k₁ : ℝ) + 1) < t := (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [ht.1, (div_lt_iff₀ ht.1).mp hk₁])
    exact mem_iUnion.mpr ⟨max k₁ k₂, (one_div_le_one_div_of_le (by positivity)
      (by linarith [(Nat.cast_le (α := ℝ)).mpr (le_max_left k₁ k₂)])).trans_lt ht_k₁,
      hk₂.2.trans_le (hTseq_mono (le_max_right _ _))⟩
  obtain ⟨K, hK⟩ := exists_measure_sdiff_lt_of_monotone hA_meas hA_fin hJ_mono
    (fun _ ↦ measurableSet_Ioo) (hA_sub.trans hJ_sub_T) hδ_pos
  let A₁ : Set ℝ := A ∩ J K
  have hA₁_meas : MeasurableSet A₁ := hA_meas.inter measurableSet_Ioo
  have hA₁_fin : volume A₁ < ⊤ := (measure_mono inter_subset_left).trans_lt hA_fin
  have hsymm_AA₁ : volume (A ∆ A₁) < δ := by
    rwa [show A ∆ A₁ = A \ J K by rw [symmDiff_of_ge (inter_subset_left : A₁ ⊆ A)]; ext t
                                  simp only [Set.mem_sdiff, mem_inter_iff]; tauto]
  obtain ⟨U₀, hA₁U₀, hU₀_open, _, hU₀_diff⟩ :=
    hA₁_meas.exists_isOpen_sdiff_lt hA₁_fin.ne hδ_pos.ne'
  let U : Set ℝ := U₀ ∩ J K
  have hU_open : IsOpen U := hU₀_open.inter isOpen_Ioo
  have hA₁U : A₁ ⊆ U := subset_inter hA₁U₀ inter_subset_right
  have hU_fin : volume U < ⊤ := (measure_mono (inter_subset_right : U ⊆ J K)).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hsymm_A₁U : volume (A₁ ∆ U) < δ := by
    have hsub_u : U \ A₁ ⊆ U₀ \ A₁ := fun _ hx ↦ ⟨hx.1.1, hx.2⟩
    rw [symmDiff_of_le hA₁U]; exact (measure_mono hsub_u).trans_lt hU₀_diff
  let Qset : Set (ℚ × ℚ) := {q | q.1 < q.2 ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ q : Qset, Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) := by
    ext t; simp only [mem_iUnion, Subtype.exists]
    refine ⟨fun htU ↦ ?_, fun ⟨_, hq, ht⟩ ↦ hq.2 ht⟩
    obtain ⟨l, u, ⟨hlt, htu⟩, hluU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU_open.mem_nhds htU)
    obtain ⟨q₁, hlq₁, hq₁t⟩ := exists_rat_btwn hlt
    obtain ⟨q₂, htq₂, hq₂u⟩ := exists_rat_btwn htu
    exact ⟨(q₁, q₂), ⟨Rat.cast_lt.mp (hq₁t.trans htq₂),
      (Ioo_subset_Ioo hlq₁.le hq₂u.le).trans hluU⟩, hq₁t, htq₂⟩
  have hL_exists : ∃ L : List (ℝ × ℝ),
      (∀ p ∈ L, 0 < p.1 ∧ p.1 < p.2 ∧ ENNReal.ofReal p.2 < T) ∧
      listIooUnion L ⊆ U ∧ volume (U \ listIooUnion L) < δ := by
    by_cases hQ : Nonempty Qset
    · obtain ⟨e, he_surj⟩ := exists_surjective_nat Qset
      let V : ℕ → Set ℝ := fun n ↦ listIooUnion ((List.range n).map fun k ↦
        (((e k).val.1 : ℝ), ((e k).val.2 : ℝ)))
      have hV_sub : ∀ n, V n ⊆ U := fun n t ht ↦ by
        obtain ⟨_, hp, htp⟩ := mem_listIooUnion.mp ht
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp; exact (e k).property.2 htp
      have hV_mono : Monotone V := fun i j hij t ht ↦ by
        obtain ⟨_, hp, htp⟩ := mem_listIooUnion.mp ht
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        exact mem_listIooUnion.mpr ⟨_, List.mem_map.mpr
          ⟨k, List.mem_range.mpr ((List.mem_range.mp hk).trans_le hij), rfl⟩, htp⟩
      have hU_sub_V : U ⊆ ⋃ n, V n := fun t htU ↦ by
        rw [hU_eq, mem_iUnion] at htU; obtain ⟨q, htq⟩ := htU; obtain ⟨k, rfl⟩ := he_surj q
        exact mem_iUnion.mpr ⟨k + 1, mem_listIooUnion.mpr ⟨((e k).val.1, (e k).val.2),
          List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), rfl⟩, htq⟩⟩
      obtain ⟨N, hN⟩ := exists_measure_sdiff_lt_of_monotone hU_open.measurableSet hU_fin
        hV_mono (fun _ ↦ measurableSet_listIooUnion _) hU_sub_V hδ_pos
      refine ⟨(List.range N).map fun k ↦ (((e k).val.1 : ℝ), ((e k).val.2 : ℝ)),
        fun p hp ↦ ?_, hV_sub N, hN⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      have hp_lt : ((e k).val.1 : ℝ) < ((e k).val.2 : ℝ) := Rat.cast_lt.mpr (e k).property.1
      obtain ⟨h1, h2⟩ := (Ioo_subset_Ioo_iff hp_lt).mp ((e k).property.2.trans inter_subset_right)
      exact ⟨(by positivity : (0 : ℝ) < 1 / ((K : ℝ) + 1)).trans_le h1, hp_lt,
        (ENNReal.ofReal_le_ofReal h2).trans_lt (hTseq_bnd K).2⟩
    · rw [not_nonempty_iff] at hQ; have hU_empty : U = ∅ := by rw [hU_eq]; simp
      exact ⟨[], by simp, by simp [listIooUnion], by simp [hU_empty, listIooUnion, hδ_pos]⟩
  obtain ⟨L, hL_bnd, hL_sub, hL_diff⟩ := hL_exists
  let M : List (ℝ × ℝ) := disjointify L
  obtain ⟨hM_bnd, hM_disj, hM_sub, hM_vol⟩ := disjointify_props hL_bnd
  let a : Fin M.length → ℝ := fun j ↦ (M.get j).1
  let b : Fin M.length → ℝ := fun j ↦ (M.get j).2
  have hW_eq : (⋃ j : Fin M.length, Ioo (a j) (b j)) = listIooUnion M := by
    ext t; simp only [mem_iUnion, mem_listIooUnion, a, b]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨M.get j, M.get_mem j, hj⟩,
      fun ⟨p, hp, htp⟩ ↦ by obtain ⟨j, _, rfl⟩ := List.mem_iff_get.mp hp; exact ⟨j, htp⟩⟩
  refine ⟨M.length, a, b, fun j ↦ hM_bnd (M.get j) (M.get_mem j), fun i j hij ↦
    (lt_or_gt_of_ne hij).elim (fun h ↦ List.pairwise_iff_get.mp hM_disj i j h)
      (fun h ↦ (List.pairwise_iff_get.mp hM_disj j i h).symm), ?_⟩
  rw [hW_eq]
  have hUL : volume (U ∆ listIooUnion L) < δ := by rwa [symmDiff_of_ge hL_sub]
  have hLM : volume (listIooUnion L ∆ listIooUnion M) = 0 := by rwa [symmDiff_of_ge hM_sub]
  refine ((measure_symmDiff_le A A₁ _).trans (add_le_add le_rfl
    ((measure_symmDiff_le A₁ U _).trans (add_le_add le_rfl
      (measure_symmDiff_le U (listIooUnion L) _))))).trans_lt ?_
  rw [hLM, add_zero, ← add_assoc]
  exact (ENNReal.add_lt_add (ENNReal.add_lt_add hsymm_AA₁ hsymm_A₁U) hUL).trans h3δ_lt

private lemma eLpNorm_indicator_sub_indicator_const_le {G : Type*} [NormedAddCommGroup G]
    (p : ℝ≥0∞) {μ : Measure ℝ} (hμ : μ ≤ volume) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (v : G) :
    eLpNorm (s.indicator (fun _ ↦ v) - t.indicator (fun _ ↦ v)) p μ ≤
      ‖v‖ₑ * (volume (s ∆ t)) ^ (1 / p.toReal) := by
  refine (eLpNorm_mono_measure _ hμ).trans ?_
  rw [eLpNorm_indicator_sub_indicator _ hs.nullMeasurableSet ht.nullMeasurableSet]
  exact eLpNorm_indicator_const_le v p (hs.symmDiff ht).nullMeasurableSet

/-- **One-dimensional open-interval $L^p(0, T)$ indicator approximation**: for $T \in (0, \infty]$,
$1 \le p < \infty$, measurable $A \subseteq (0, T)$ with $|A| < \infty$, and $\varepsilon > 0$,
$\mathbf{1}_A$ is approximated within $\varepsilon$ in $L^p(0, T)$ by a finite sum of open-interval
indicators strictly inside $(0, T)$. -/
theorem exists_sum_indicator_Ioo_eLpNorm_sub_lt
    {T : ℝ≥0∞} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ IooENN T)
    (hA_fin : volume A < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a b : Fin m → ℝ), (∀ j, 0 < a j ∧ a j < b j ∧ ENNReal.ofReal (b j) < T) ∧
      eLpNorm (A.indicator (fun _ ↦ (1 : ℝ)) -
        ∑ j : Fin m, (Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ)))
        p (volume.restrict (IooENN T)) < ENNReal.ofReal ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hη_ne : (ENNReal.ofReal ε) ^ p.toReal ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top).ne'
  obtain ⟨m, a, b, hab, hdisj, hvol⟩ :=
    exists_disjoint_Ioo_symmDiff_lt hT hA_meas hA_sub hA_fin hη_ne
  let W : Set ℝ := ⋃ j : Fin m, Ioo (a j) (b j)
  have hW_meas : MeasurableSet W := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  refine ⟨m, a, b, hab, ?_⟩
  rw [show (∑ j : Fin m, (Ioo (a j) (b j)).indicator (fun _ ↦ (1 : ℝ))) =
      W.indicator (fun _ ↦ (1 : ℝ)) by
    ext t; rw [Finset.sum_apply]
    exact (congrFun (indicator_iUnion_eq_sum_of_pairwise_disjoint hdisj (1 : ℝ)) t).symm]
  calc eLpNorm (A.indicator (fun _ ↦ (1 : ℝ)) - W.indicator (fun _ ↦ (1 : ℝ)))
        p (volume.restrict (IooENN T))
      ≤ (volume (A ∆ W)) ^ (1 / p.toReal) := by
        simpa using eLpNorm_indicator_sub_indicator_const_le p Measure.restrict_le_self
          hA_meas hW_meas (1 : ℝ)
    _ < ((ENNReal.ofReal ε) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_lt_rpow hvol (one_div_pos.mpr hr_pos)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]

end IntervalApproximation

/-! ### Section 5: Mixed-Norm $L^{q,p}$ and $L^{q,p}_{\mathrm{loc}}$ Density -/

section MixedDensity

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H]

private lemma memLp_finset_sum_fun {ι : Type*} {q : ℝ≥0∞} (s : Finset ι) (u : ι → E → H)
    (hu : ∀ i ∈ s, MemLp (u i) q volume) : MemLp (fun x : E ↦ ∑ i ∈ s, u i x) q volume := by
  suffices MemLp (∑ i ∈ s, u i) q volume by convert this using 1; ext x; simp
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact (hu j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma memLp_sum_indicator_Ioo {q : ℝ≥0∞} {D : Set (E → H)}
    (hD_mem : ∀ φ ∈ D, MemLp φ q volume) {n : ℕ} (a b : Fin n → ℝ) (φ : Fin n → E → H)
    (hφ : ∀ i, φ i ∈ D) (t : ℝ) :
    MemLp (fun x : E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ φ i x) t) q volume := by
  refine memLp_finset_sum_fun Finset.univ
    (fun i x ↦ (Ioo (a i) (b i)).indicator (fun _ : ℝ ↦ φ i x) t) fun i _ ↦ ?_
  by_cases ht : t ∈ Ioo (a i) (b i)
  · simpa [ht] using hD_mem (φ i) (hφ i)
  · simp [ht]

private lemma memLp_slice_of_mem_separableOpenIntervalSpan {q T : ℝ≥0∞} {D : Set (E → H)}
    (hD_mem : ∀ φ ∈ D, MemLp φ q volume) {g : ℝ × E → H}
    (hg : g ∈ separableOpenIntervalSpan T D) (t : ℝ) : MemLp (fun x : E ↦ g (t, x)) q volume := by
  rcases hg with ⟨n, a, b, φ, _, hφ, rfl⟩; exact memLp_sum_indicator_Ioo hD_mem a b φ hφ t

private lemma sliceToLp_sum_indicator_Ioo {q : ℝ≥0∞} {D : Set (E → H)}
    (hD_mem : ∀ φ ∈ D, MemLp φ q volume) {n : ℕ} (a b : Fin n → ℝ) (φ : Fin n → E → H)
    (hφ : ∀ i, φ i ∈ D) (t : ℝ) :
    sliceToLp q volume
        (fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ φ i p.2) p.1) t =
      ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ (hD_mem (φ i) (hφ i)).toLp (φ i)) t := by
  refine Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp
    (memLp_sum_indicator_Ioo hD_mem a b φ hφ t)).trans ?_)
  have hcoe_sum : ∀ (s : Finset (Fin n)) (u : Fin n → Lp H q (volume : Measure E)),
      (⇑(∑ i ∈ s, u i) : E → H) =ᵐ[volume] fun x ↦ ∑ i ∈ s, u i x := by
    intro s u; classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero H q (volume : Measure E)
    | insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      filter_upwards [Lp.coeFn_add (u j) (∑ i ∈ s, u i), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2]
  have hterm : ∀ i : Fin n, (⇑((Ioo (a i) (b i)).indicator
      (fun _ : ℝ ↦ (hD_mem (φ i) (hφ i)).toLp (φ i)) t) : E → H) =ᵐ[volume]
      fun x : E ↦ (Ioo (a i) (b i)).indicator (fun _ : ℝ ↦ φ i x) t := fun i ↦ by
    by_cases ht : t ∈ Ioo (a i) (b i)
    · rw [indicator_of_mem ht]; exact ((hD_mem (φ i) (hφ i)).coeFn_toLp).mono fun x hx ↦ by
        dsimp only; rw [hx, indicator_of_mem ht]
    · rw [indicator_of_notMem ht]; exact (Lp.coeFn_zero H q (volume : Measure E)).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, indicator_of_notMem ht]
  filter_upwards [ae_all_iff.mpr hterm, hcoe_sum Finset.univ (fun i ↦ (Ioo (a i) (b i)).indicator
    (fun _ ↦ (hD_mem (φ i) (hφ i)).toLp (φ i)) t)] with x hx1 hx2
  rw [hx2]; exact Finset.sum_congr rfl fun i _ ↦ (hx1 i).symm

section SecondCountable
variable [SecondCountableTopology H]

/-- **Global mixed-norm $L^{q,p}$ density**: for $T \in (0, \infty]$ and $1 \le p, q < \infty$, if
$D \subseteq L^q(E; H)$ has dense image in $L^q(E; H)$, then every jointly measurable
$f : \mathbb{R} \times E \to H$ with finite mixed seminorm on $(0, T) \times E$ can be approximated
arbitrarily closely in `eMixedLpNorm` by elements of `separableOpenIntervalSpan T D`. -/
theorem exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt
    {T : ℝ≥0∞} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {D : Set (E → H)} (hD_mem : ∀ φ ∈ D, MemLp φ q volume)
    (hD_dense : Dense {u : Lp H q volume | ∃ (φ : E → H) (hφ : φ ∈ D), (hD_mem φ hφ).toLp φ = u})
    {f : ℝ × E → H} (hf_meas : AEStronglyMeasurable f ((volume.restrict (IooENN T)).prod volume))
    (hf_norm : eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (IooENN T)) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan T D,
      eMixedLpNorm ((f - g) ∘ Prod.swap) q p volume (volume.restrict (IooENN T)) <
        ENNReal.ofReal ε := by
  let μ : Measure ℝ := volume.restrict (IooENN T)
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hf_mem : ∀ᵐ t ∂μ, MemLp (fun x : E ↦ f (t, x)) q volume :=
    ae_memLp_of_eMixedLpNorm_swap_lt_top hq0 hp0 hf_norm
  let F : ℝ → Lp H q volume := sliceToLp q volume f
  have hF_memLp : MemLp F p μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, ← eMixedLpNorm_swap_eq_eLpNorm_sliceToLp hq_top hf_meas
      hf_mem]
    exact hf_norm
  let P : (ℝ → Lp H q volume) → Prop :=
    fun G ↦ ∃ g ∈ separableOpenIntervalSpan T D, ∀ t, G t = sliceToLp q volume g t
  have h1P : ∀ G₁ G₂, P G₁ → P G₂ → P (G₁ + G₂) := by
    rintro G₁ G₂ ⟨g₁, hg₁, hG₁⟩ ⟨g₂, hg₂, hG₂⟩
    refine ⟨g₁ + g₂, add_mem_separableOpenIntervalSpan hg₁ hg₂, fun t ↦ ?_⟩
    have hm1 := memLp_slice_of_mem_separableOpenIntervalSpan hD_mem hg₁ t
    have hm2 := memLp_slice_of_mem_separableOpenIntervalSpan hD_mem hg₂ t
    rw [Pi.add_apply, hG₁ t, hG₂ t]
    exact (Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp (hm1.add hm2)).trans
      (((coeFn_sliceToLp_of_memLp hm1).add (coeFn_sliceToLp_of_memLp hm2)).symm.trans
        (Lp.coeFn_add _ _).symm))).symm
  have h0P : ∀ (c : Lp H q volume) ⦃s : Set ℝ⦄, MeasurableSet s → μ s < ∞ →
      ∀ {δ : ℝ≥0∞}, δ ≠ 0 → ∃ G, eLpNorm (G - s.indicator fun _ ↦ c) p μ ≤ δ ∧ P G := by
    intro c s hs hμs δ hδ
    let δ₀ : ℝ := (min δ 1).toReal / 2
    have hmin_pos : 0 < min δ 1 := lt_min (pos_iff_ne_zero.mpr hδ) zero_lt_one
    have hmin_fin : min δ 1 ≠ ⊤ := ((min_le_right δ 1).trans_lt ENNReal.one_lt_top).ne
    have hδ₀_pos : 0 < δ₀ := half_pos (ENNReal.toReal_pos hmin_pos.ne' hmin_fin)
    let A : Set ℝ := s ∩ IooENN T
    have hA_meas : MeasurableSet A := hs.inter (measurableSet_IooENN T)
    have hA_fin : volume A < ⊤ := by rwa [Measure.restrict_apply hs] at hμs
    have hAp_fin : (volume A) ^ (1 / p.toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hA_fin.ne
    let CA : ℝ := ((volume A) ^ (1 / p.toReal)).toReal + 1
    have hCA_pos : 0 < CA := by positivity
    obtain ⟨_, ⟨φ, hφD, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hD_dense c) (δ₀ / CA) (div_pos hδ₀_pos hCA_pos)
    let u : Lp H q volume := (hD_mem φ hφD).toLp φ
    have hu_sub_c : ‖u - c‖ ≤ δ₀ / CA := by rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le
    have herr₁ : eLpNorm (A.indicator (fun _ ↦ u) - A.indicator (fun _ ↦ c)) p μ ≤
        ENNReal.ofReal δ₀ := by
      rw [show A.indicator (fun _ : ℝ ↦ u) - A.indicator (fun _ : ℝ ↦ c) =
        A.indicator (fun _ : ℝ ↦ u - c) by ext t; by_cases ht : t ∈ A <;> simp [ht]]
      refine ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_indicator_const_le (u - c) p hA_meas.nullMeasurableSet)).trans ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hAp_fin,
        ← div_mul_cancel₀ δ₀ hCA_pos.ne', ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hu_sub_c)
        (ENNReal.ofReal_le_ofReal (by linarith [CA]))
    let Cu : ℝ := ‖u‖ + 1
    have hCu_pos : 0 < Cu := by positivity
    have hη_ne : (ENNReal.ofReal (δ₀ / Cu)) ^ p.toReal ≠ 0 := (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.mpr (div_pos hδ₀_pos hCu_pos)) ENNReal.ofReal_ne_top).ne'
    obtain ⟨m, a, b, hab, hdisj, hvol⟩ :=
      exists_disjoint_Ioo_symmDiff_lt hT hA_meas inter_subset_right hA_fin hη_ne
    let W : Set ℝ := ⋃ j : Fin m, Ioo (a j) (b j)
    have hW_meas : MeasurableSet W := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
    let G : ℝ → Lp H q volume := fun t ↦ ∑ j : Fin m, (Ioo (a j) (b j)).indicator (fun _ ↦ u) t
    let g : ℝ × E → H := fun z ↦ ∑ j : Fin m, (Ioo (a j) (b j)).indicator (fun _ ↦ φ z.2) z.1
    have hG_P : P G := ⟨g, ⟨m, a, b, fun _ ↦ φ, hab, fun _ ↦ hφD, rfl⟩,
      fun t ↦ (sliceToLp_sum_indicator_Ioo hD_mem a b (fun _ ↦ φ) (fun _ ↦ hφD) t).symm⟩
    have herr₂ : eLpNorm (G - A.indicator (fun _ ↦ u)) p μ ≤ ENNReal.ofReal δ₀ := by
      rw [show G = W.indicator (fun _ ↦ u) from
        (indicator_iUnion_eq_sum_of_pairwise_disjoint hdisj u).symm]
      calc eLpNorm (W.indicator (fun _ ↦ u) - A.indicator (fun _ ↦ u)) p μ
          ≤ ‖u‖ₑ * (volume (W ∆ A)) ^ (1 / p.toReal) :=
            eLpNorm_indicator_sub_indicator_const_le p Measure.restrict_le_self hW_meas hA_meas u
        _ ≤ ENNReal.ofReal Cu * ((ENNReal.ofReal (δ₀ / Cu)) ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← ofReal_norm, symmDiff_comm]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [Cu]))
              (ENNReal.rpow_le_rpow hvol.le (by positivity))
        _ = ENNReal.ofReal δ₀ := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one,
              ← ENNReal.ofReal_mul hCu_pos.le, mul_div_cancel₀ _ hCu_pos.ne']
    have hae_As : G - s.indicator (fun _ ↦ c) =ᵐ[μ] G - A.indicator (fun _ ↦ c) := by
      filter_upwards [ae_restrict_mem (measurableSet_IooENN T)] with t ht
      have hiff : t ∈ A ↔ t ∈ s := ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
      by_cases hts : t ∈ s <;> simp [hts, hiff]
    refine ⟨G, ?_, hG_P⟩
    rw [eLpNorm_congr_ae hae_As, show G - A.indicator (fun _ ↦ c) =
      (G - A.indicator (fun _ ↦ u)) + (A.indicator (fun _ ↦ u) - A.indicator (fun _ ↦ c)) by
      ext t; simp]
    refine (eLpNorm_add_le hp1).trans ((add_le_add herr₂ herr₁).trans ?_)
    rw [← ENNReal.ofReal_add hδ₀_pos.le hδ₀_pos.le, add_halves, ENNReal.ofReal_toReal hmin_fin]
    exact min_le_left _ _
  obtain ⟨G, hFG, g, hg_span, hG_eq⟩ := MemLp.induction_dense hp_top P h0P h1P hF_memLp
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  have hg_meas : AEStronglyMeasurable g (μ.prod volume) :=
    aestronglyMeasurable_of_mem_separableOpenIntervalSpan μ
      (fun φ hφ ↦ (hD_mem φ hφ).aestronglyMeasurable) hg_span
  have hfg_mem : ∀ᵐ t ∂μ, MemLp (fun x : E ↦ (f - g) (t, x)) q volume :=
    hf_mem.mono fun t ht ↦ ht.sub (memLp_slice_of_mem_separableOpenIntervalSpan hD_mem hg_span t)
  have hsl_fg : sliceToLp q volume (f - g) =ᵐ[μ] F - G := hf_mem.mono fun t htf ↦ by
    have htg := memLp_slice_of_mem_separableOpenIntervalSpan hD_mem hg_span t
    rw [Pi.sub_apply, hG_eq t]
    exact Lp.ext_iff.mpr ((coeFn_sliceToLp_of_memLp (htf.sub htg)).trans
      (((coeFn_sliceToLp_of_memLp htf).sub (coeFn_sliceToLp_of_memLp htg)).symm.trans
        (Lp.coeFn_sub _ _).symm))
  refine ⟨g, hg_span, ?_⟩
  rw [eMixedLpNorm_swap_eq_eLpNorm_sliceToLp hq_top (hf_meas.sub hg_meas) hfg_mem,
    eLpNorm_congr_ae hsl_fg]
  exact hFG.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

/-- **Local mixed-norm $L^{q,p}_{\mathrm{loc}}$ density**: for $T' > 0$ with
$\mathrm{ofReal}(T') < T$, any jointly measurable $f$ with finite $L^{q,p}$ seminorm on
$(0, T') \times E$ is approximated within $\varepsilon$ by some
$g \in \mathcal{A}(\mathrm{ofReal}(T'), D) \subseteq \mathcal{A}(T, D)$. -/
theorem exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt_loc
    {T : ℝ≥0∞} {T' : ℝ} (hT' : 0 < T') (hT'T : ENNReal.ofReal T' < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {D : Set (E → H)} (hD_mem : ∀ φ ∈ D, MemLp φ q volume)
    (hD_dense : Dense {u : Lp H q volume | ∃ (φ : E → H) (hφ : φ ∈ D), (hD_mem φ hφ).toLp φ = u})
    {f : ℝ × E → H} (hf_meas : AEStronglyMeasurable f ((volume.restrict (Ioo 0 T')).prod volume))
    (hf_norm : eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan (ENNReal.ofReal T') D, g ∈ separableOpenIntervalSpan T D ∧
      eMixedLpNorm ((f - g) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) <
        ENNReal.ofReal ε := by
  rw [← IooENN_ofReal T'] at hf_meas hf_norm
  obtain ⟨g, hg_loc, hg_err⟩ := exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt
    (ENNReal.ofReal_pos.mpr hT') hp_top hq_top hD_mem hD_dense hf_meas hf_norm hε
  rw [IooENN_ofReal T'] at hg_err
  exact ⟨g, hg_loc, separableOpenIntervalSpan_mono_time hT'T.le D hg_loc, hg_err⟩

/-- **Sequential $L^{q,p}_{\mathrm{loc}}$ density**: if $f \in L^{q,p}((0, T') \times E; H)$ for
all $T' > 0$ with $\mathrm{ofReal}(T') < T$, some sequence in $\mathcal{A}(T, D)$ converges to $f$
in $L^{q,p}((0, T') \times E; H)$ simultaneously on every such $(0, T')$. -/
theorem exists_seq_mem_separableOpenIntervalSpan_tendsto_loc
    {T : ℝ≥0∞} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {D : Set (E → H)} (hD_mem : ∀ φ ∈ D, MemLp φ q volume)
    (hD_dense : Dense {u : Lp H q volume | ∃ (φ : E → H) (hφ : φ ∈ D), (hD_mem φ hφ).toLp φ = u})
    {f : ℝ × E → H} (hf_meas : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
      AEStronglyMeasurable f ((volume.restrict (Ioo 0 T')).prod volume))
    (hf_norm : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
      eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) < ⊤) :
    ∃ g : ℕ → ℝ × E → H, (∀ n, g n ∈ separableOpenIntervalSpan T D) ∧
      ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
        Tendsto (fun n ↦
          eMixedLpNorm ((f - g n) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')))
          atTop (𝓝 0) := by
  obtain ⟨Tseq, _, hTseq_bnd, hTseq_tend, _⟩ := exists_seq_tendsto_IooENN hT
  have hstep : ∀ n : ℕ, ∃ gn ∈ separableOpenIntervalSpan T D,
      eMixedLpNorm ((f - gn) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 (Tseq n))) <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    obtain ⟨gn, _, hgn_T, hgn_err⟩ := exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt_loc
      (hTseq_bnd n).1 (hTseq_bnd n).2 hp_top hq_top hD_mem hD_dense
      (hf_meas _ (hTseq_bnd n).1 (hTseq_bnd n).2) (hf_norm _ (hTseq_bnd n).1 (hTseq_bnd n).2)
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
    exact ⟨gn, hgn_T, hgn_err⟩
  choose g hg_mem hg_err using hstep
  refine ⟨g, hg_mem, fun T' _ hT'T ↦ ?_⟩
  have hev : ∀ᶠ n in atTop,
      eMixedLpNorm ((f - g n) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    filter_upwards [hTseq_tend.eventually (Ioi_mem_nhds hT'T)] with n hn
    have hlt : T' < Tseq n := (ENNReal.ofReal_lt_ofReal_iff (hTseq_bnd n).1).mp hn
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hlt.le)
      le_rfl)).trans (hg_err n).le
  have hlim0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (.of_forall fun _ ↦ bot_le) hev
end SecondCountable
end MixedDensity

/-! ### Section 6: Mixed-Norm Density with Compactly Fourier-Supported Spatial Factors -/

section CompactFourierDensity
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (E H) in
/-- Spatial functions `φ : E → H` arising from Schwartz functions in `𝓢(E, H)` with compactly
supported Bochner–Fourier transform. -/
@[expose]
def compactFourierFunSet : Set (E → H) :=
  {φ : E → H | ∃ s : 𝓢(E, H), SchwartzMap.HasCompactFourierSupport s ∧ (s : E → H) = φ}

/-- Definitional unfolding of `compactFourierFunSet`. -/
theorem compactFourierFunSet_def : compactFourierFunSet E H =
    {φ : E → H | ∃ s : 𝓢(E, H), SchwartzMap.HasCompactFourierSupport s ∧ (s : E → H) = φ} := rfl

/-- Membership characterization for `compactFourierFunSet`. -/
theorem mem_compactFourierFunSet {φ : E → H} : φ ∈ compactFourierFunSet E H ↔
    ∃ s : 𝓢(E, H), SchwartzMap.HasCompactFourierSupport s ∧ (s : E → H) = φ := Iff.rfl

/-- Explicit Schwartz representation of `separableOpenIntervalSpan T (compactFourierFunSet E H)`:
every element has `n : ℕ`, `a b : Fin n → ℝ` (`0 < a i < b i < T`), and `φ : Fin n → 𝓢(E, H)` with
`HasCompactFourierSupport (φ i)`. -/
theorem mem_separableOpenIntervalSpan_compactFourierFunSet_iff {T : ℝ≥0∞} {g : ℝ × E → H} :
    g ∈ separableOpenIntervalSpan T (compactFourierFunSet E H) ↔
      ∃ (n : ℕ) (a b : Fin n → ℝ) (φ : Fin n → 𝓢(E, H)),
        (∀ i, 0 < a i ∧ a i < b i ∧ ENNReal.ofReal (b i) < T) ∧
        (∀ i, SchwartzMap.HasCompactFourierSupport (φ i)) ∧
        g = fun p : ℝ × E ↦ ∑ i : Fin n, (Ioo (a i) (b i)).indicator (fun _ ↦ φ i p.2) p.1 := by
  refine ⟨?_, fun ⟨n, a, b, φ, hab, hφ, hg⟩ ↦
    ⟨n, a, b, fun i ↦ (φ i : E → H), hab, fun i ↦ ⟨φ i, hφ i, rfl⟩, hg⟩⟩
  rintro ⟨n, a, b, f, hab, hf, rfl⟩; choose φ hφ_supp hφ_coe using hf
  exact ⟨n, a, b, φ, hab, hφ_supp, by ext p; exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ_coe]⟩

/-- Every function in `compactFourierFunSet E H` belongs to `MemLp · q volume` for all nonzero
`q`. -/
theorem memLp_of_mem_compactFourierFunSet (q : ℝ≥0∞) (hq : q ≠ 0) {φ : E → H}
    (hφ : φ ∈ compactFourierFunSet E H) : MemLp φ q volume := by
  rcases hφ with ⟨s, _, rfl⟩; exact s.memLp q hq volume

variable [CompleteSpace H] [SecondCountableTopology H]

/-- When `H` is complete and `1 ≤ q < ∞`, `compactFourierFunSet E H` has dense image in `Lp H q`. -/
theorem dense_toLp_compactFourierFunSet {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    Dense {u : Lp H q volume | ∃ (φ : E → H) (hφ : φ ∈ compactFourierFunSet E H),
      (memLp_of_mem_compactFourierFunSet q (zero_lt_one.trans_le Fact.out).ne' hφ).toLp φ = u} := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine (SchwartzMap.dense_toLp_compactFourierSubspace (E := E) (H := H) hq_top).mono ?_
  rintro _ ⟨s, hs, rfl⟩; exact ⟨(s : E → H), ⟨s, hs, rfl⟩,
    Lp.ext_iff.mpr ((MemLp.coeFn_toLp _).trans (s.coeFn_toLp (p := q) hq0 volume).symm)⟩

/-- **Global mixed-norm $L^{q,p}$ density with compactly Fourier-supported Schwartz spatial
profiles** ($T \in (0, \infty]$, $1 \le p, q < \infty$). -/
theorem exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt {T : ℝ≥0∞}
    (hT : 0 < T) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {f : ℝ × E → H} (hf_meas : AEStronglyMeasurable f ((volume.restrict (IooENN T)).prod volume))
    (hf_norm : eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (IooENN T)) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan T (compactFourierFunSet E H),
      eMixedLpNorm ((f - g) ∘ Prod.swap) q p volume (volume.restrict (IooENN T)) <
        ENNReal.ofReal ε :=
  exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt hT hp_top hq_top
    (fun _ hφ ↦ memLp_of_mem_compactFourierFunSet q (zero_lt_one.trans_le Fact.out).ne' hφ)
    (dense_toLp_compactFourierFunSet hq_top) hf_meas hf_norm hε

/-- **Local mixed-norm $L^{q,p}_{\mathrm{loc}}$ density with compactly Fourier-supported Schwartz
spatial profiles** ($0 < T'$, $\mathrm{ofReal}(T') < T$, $1 \le p, q < \infty$). -/
theorem exists_mem_separableOpenIntervalSpan_compactFourier_eMixedLpNorm_sub_lt_loc {T : ℝ≥0∞}
    {T' : ℝ} (hT' : 0 < T') (hT'T : ENNReal.ofReal T' < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤)
    {f : ℝ × E → H} (hf_meas : AEStronglyMeasurable f ((volume.restrict (Ioo 0 T')).prod volume))
    (hf_norm : eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ separableOpenIntervalSpan (ENNReal.ofReal T') (compactFourierFunSet E H),
      g ∈ separableOpenIntervalSpan T (compactFourierFunSet E H) ∧
      eMixedLpNorm ((f - g) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) <
        ENNReal.ofReal ε :=
  exists_mem_separableOpenIntervalSpan_eMixedLpNorm_sub_lt_loc hT' hT'T hp_top hq_top
    (fun _ hφ ↦ memLp_of_mem_compactFourierFunSet q (zero_lt_one.trans_le Fact.out).ne' hφ)
    (dense_toLp_compactFourierFunSet hq_top) hf_meas hf_norm hε

/-- **Sequential $L^{q,p}_{\mathrm{loc}}$ density with compactly Fourier-supported Schwartz spatial
profiles** ($T \in (0, \infty]$, $1 \le p, q < \infty$). -/
theorem exists_seq_mem_separableOpenIntervalSpan_compactFourier_tendsto_loc {T : ℝ≥0∞} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) {f : ℝ × E → H}
    (hf_meas : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
      AEStronglyMeasurable f ((volume.restrict (Ioo 0 T')).prod volume))
    (hf_norm : ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
      eMixedLpNorm (f ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')) < ⊤) :
    ∃ g : ℕ → ℝ × E → H, (∀ n, g n ∈ separableOpenIntervalSpan T (compactFourierFunSet E H)) ∧
      ∀ T' : ℝ, 0 < T' → ENNReal.ofReal T' < T →
        Tendsto (fun n ↦
          eMixedLpNorm ((f - g n) ∘ Prod.swap) q p volume (volume.restrict (Ioo 0 T')))
          atTop (𝓝 0) :=
  exists_seq_mem_separableOpenIntervalSpan_tendsto_loc hT hp_top hq_top
    (fun _ hφ ↦ memLp_of_mem_compactFourierFunSet q (zero_lt_one.trans_le Fact.out).ne' hφ)
    (dense_toLp_compactFourierFunSet hq_top) hf_meas hf_norm
end CompactFourierDensity
end MeasureTheory
