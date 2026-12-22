module

public import PaperLib.Probability.ExtremeValue.ExtremalIndex
public import PaperLib.Probability.ExtremeValue.TailEquivalence

/-!
# Phantom Distribution Functions

Phantom distribution functions (O'Brien 1987; Jakubowski 1991, 1993; Doukhan–Jakubowski–Lang 2015)
characterize the asymptotic behavior of partial maxima `M_n = max_{0 ≤ i < n} X_i` for dependent
real-valued sequences even when Leadbetter's extremal index vanishes (`θ = 0`) or the marginal law
falls outside every generalized extreme-value maximum domain of attraction.

## Main declarations

* `ProbabilityTheory.prefixMaxProb`, `ProbabilityTheory.HasPhantomCdf`,
  `ProbabilityTheory.hasPhantomCdf_iff_tendsto_sSup_abs_sub`,
  `ProbabilityTheory.hasExtremalIndex_iff_hasPhantomCdf_rpow`: prefix maximum probability,
  phantom cumulative distribution function predicate, uniform-distance characterization, and
  equivalence with Leadbetter's extremal index for positive `θ`.
* `ProbabilityTheory.HasPhantomCdf.isOBrienRegular_and_isStrictlyTailEquivalent`,
  `ProbabilityTheory.HasPhantomCdf.of_isStrictlyTailEquivalent`,
  `ProbabilityTheory.hasPhantomCdf_iff_of_isOBrienRegular`: equivalence class of O'Brien-regular
  phantom distribution functions under strict tail-equivalence.
* `ProbabilityTheory.SatisfiesCondBInfty`, `ProbabilityTheory.SatisfiesCondBT`,
  `ProbabilityTheory.phantomDiscontCdf`, `ProbabilityTheory.phantomContExp`,
  `ProbabilityTheory.phantomContCdf`: asymptotic factorization conditions and explicit
  discontinuous and continuous O'Brien–Jakubowski phantom distribution function constructions.
* `ProbabilityTheory.tfae_exists_hasPhantomCdf`,
  `ProbabilityTheory.exists_continuous_hasPhantomCdf_iff_exists_isOBrienRegular`,
  `ProbabilityTheory.exists_continuous_hasPhantomCdf_of_condBInfty`,
  `ProbabilityTheory.exists_continuous_hasPhantomCdf_of_forall_condBT`: 5-way characterization of
  sequences admitting a continuous or O'Brien-regular phantom distribution function and its
  corollaries.
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Shared Elementary Helpers -/

private theorem continuous_rpow_const_left {c : ℝ} (hc : 0 < c) :
    Continuous (fun s : ℝ ↦ c ^ s) :=
  continuous_const.rpow continuous_id fun _ ↦ Or.inl hc.ne'

private theorem tendsto_rpow_inv_nat_one {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, rpow_zero] using
    ((continuous_rpow_const_left hc).tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem tendsto_one_of_tendsto_mul_one_sub {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - f n)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 1) := by
  have h0 := hf.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at h0
  have hsub : Tendsto (fun n : ℕ ↦ 1 - f n) atTop (𝓝 0) :=
    h0.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by
      dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

private theorem pow_sub_pow_le_mul_of_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a ≤ b) (n : ℕ) : b ^ n - a ^ n ≤ (n : ℝ) * (b - a) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : b ^ (m + 1) - a ^ (m + 1) = (b - a) * b ^ m + a * (b ^ m - a ^ m) := by
      rw [pow_succ, pow_succ]; ring
    have ht1 := mul_le_of_le_one_right (sub_nonneg.mpr hab) (pow_le_one₀ (n := m) (ha.trans hab) hb)
    have ht2 := (mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_pow_left₀ ha hab m))
      (hab.trans hb)).trans ih
    rw [h1, Nat.cast_succ, add_mul, one_mul]; linarith

private theorem rpow_nat_comm {x θ : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ θ) ^ n = (x ^ n) ^ θ := by
  rw [← rpow_natCast _ n, ← rpow_natCast _ n, ← rpow_mul hx, ← rpow_mul hx, mul_comm]

/-! ### 1. Prefix Maxima Probability and Phantom Distribution Functions -/

section BasicDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Real probability `P.real {ω | ∀ i < n, X i ω ≤ x}` that the first `n` observations are `≤ x`.
-/
def prefixMaxProb (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  P.real {ω | ∀ i < n, X i ω ≤ x}

/-- Definitional unfolding of `ProbabilityTheory.prefixMaxProb`. -/
theorem prefixMaxProb_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) :
    prefixMaxProb X P n x = P.real {ω | ∀ i < n, X i ω ≤ x} := (rfl)

@[simp, grind =]
theorem prefixMaxProb_zero (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (x : ℝ) :
    prefixMaxProb X P 0 x = 1 := by simp [prefixMaxProb_def]

/-- For `n + 1`, `prefixMaxProb X P (n + 1) x` equals `P.real {ω | max_{i ≤ n} X i ω ≤ x}`. -/
theorem prefixMaxProb_succ (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) :
    prefixMaxProb X P (n + 1) x = P.real {ω | (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun i ↦ X i ω) ≤ x} := by
  rw [prefixMaxProb_def]; congr 1; ext ω; simp [Finset.sup'_le_iff]

/-- `prefixMaxProb X P n` is nonnegative. -/
theorem prefixMaxProb_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) :
    0 ≤ prefixMaxProb X P n x := measureReal_nonneg

/-- `prefixMaxProb X P n` is bounded above by `1` on any probability space. -/
theorem prefixMaxProb_le_one (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (x : ℝ) : prefixMaxProb X P n x ≤ 1 := by
  rw [prefixMaxProb_def, ← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _)

/-- `prefixMaxProb X P n` is monotone non-decreasing in the threshold `x`. -/
theorem prefixMaxProb_mono (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    Monotone (prefixMaxProb X P n) := fun _ _ hxy ↦
  measureReal_mono fun _ hω i hi ↦ (hω i hi).trans hxy

/-- `prefixMaxProb X P · x` is antitone in the sample size `n`. -/
theorem prefixMaxProb_antitone_nat (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    Antitone (fun n : ℕ ↦ prefixMaxProb X P n x) := fun _ _ hmn ↦
  measureReal_mono fun _ hω i hi ↦ hω i (hi.trans_le hmn)

/-- A cumulative distribution function `G : ℝ → ℝ` is a *phantom distribution function* for
`X : ℕ → Ω → ℝ` under `P` if `prefixMaxProb X P n (u n) - (G (u n)) ^ n → 0` for every sequence
`u : ℕ → ℝ`. -/
def HasPhantomCdf (X : ℕ → Ω → ℝ) (P : Measure Ω) (G : ℝ → ℝ) : Prop :=
  IsCdf G ∧ ∀ u : ℕ → ℝ,
    Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (u n) - (G (u n)) ^ n) atTop (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.HasPhantomCdf`. -/
theorem hasPhantomCdf_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (G : ℝ → ℝ) :
    HasPhantomCdf X P G = (IsCdf G ∧ ∀ u : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (u n) - (G (u n)) ^ n) atTop (𝓝 0)) := (rfl)

@[simp, grind =]
theorem hasPhantomCdf_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} :
    HasPhantomCdf X P G ↔ IsCdf G ∧ ∀ u : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (u n) - (G (u n)) ^ n) atTop (𝓝 0) := Iff.rfl

private theorem bddAbove_range_abs_prefixMaxProb_sub {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsCdf G) (n : ℕ) :
    BddAbove (range fun x : ℝ ↦ |prefixMaxProb X P n x - (G x) ^ n|) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
  exact abs_le.mpr
    ⟨by linarith [prefixMaxProb_nonneg X P n x, pow_le_one₀ (n := n) (hG.nonneg x) (hG.le_one x)],
     by linarith [prefixMaxProb_le_one X P n x, pow_nonneg (hG.nonneg x) n]⟩

/-- Uniform-distance characterization of `HasPhantomCdf`: `G` is a phantom distribution function
iff `IsCdf G` and `sup_{x ∈ ℝ} |prefixMaxProb X P n x - (G x) ^ n| → 0`. -/
theorem hasPhantomCdf_iff_tendsto_sSup_abs_sub {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} :
    HasPhantomCdf X P G ↔ IsCdf G ∧
      Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |prefixMaxProb X P n x - (G x) ^ n|))
        atTop (𝓝 0) := by
  refine ⟨fun ⟨hG, hu⟩ ↦ ⟨hG, ?_⟩, fun ⟨hG, hsup⟩ ↦ ⟨hG, fun u ↦ ?_⟩⟩
  · have hnn (n : ℕ) : 0 ≤ sSup (range fun x : ℝ ↦ |prefixMaxProb X P n x - (G x) ^ n|) :=
      (abs_nonneg _).trans (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hG n) ⟨0, rfl⟩)
    rw [Metric.tendsto_nhds]; intro ε hε; by_contra hnot
    have hfreq (N : ℕ) : ∃ n ≥ N, ∃ x : ℝ, ε / 2 < |prefixMaxProb X P n x - (G x) ^ n| := by
      obtain ⟨n, hnN, hnd⟩ := (Filter.frequently_atTop.mp (Filter.not_eventually.mp hnot)) N
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n), not_lt] at hnd
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty _)
        (lt_of_lt_of_le (half_lt_self hε) hnd)
      exact ⟨n, hnN, x, hx⟩
    classical
    let u : ℕ → ℝ := fun n ↦
      if h : ∃ x : ℝ, ε / 2 < |prefixMaxProb X P n x - (G x) ^ n| then h.choose else 0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu u) (ε / 2) (half_pos hε)
    obtain ⟨n, hnN, x, hx⟩ := hfreq N
    have hex : ∃ y : ℝ, ε / 2 < |prefixMaxProb X P n y - (G y) ^ n| := ⟨x, hx⟩
    have hbig : ε / 2 < |prefixMaxProb X P n (u n) - (G (u n)) ^ n| := by
      simpa only [u, dite_eq_left hex] using hex.choose_spec
    have hsm := hN n hnN; rw [Real.dist_eq, sub_zero] at hsm; exact hbig.not_gt hsm
  · refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hsup
    rw [Real.norm_eq_abs]; exact le_csSup (bddAbove_range_abs_prefixMaxProb_sub hG n) ⟨u n, rfl⟩

/-- Pólya-type uniform convergence lemma for monotone `[0, 1]`-valued functions against a CDF. -/
private theorem tendsto_sSup_abs_sub_pow_of_grid {f : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hG : IsCdf G)
    (hf_mono : ∀ n, Monotone (f n)) (hf_nonneg : ∀ n x, 0 ≤ f n x) (hf_le : ∀ n x, f n x ≤ 1)
    (hgrid : ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ f n (v n)) atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ ↦ (G (v n)) ^ n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ sSup (range fun x : ℝ ↦ |f n x - (G x) ^ n|)) atTop (𝓝 0) := by
  have hbdd (n : ℕ) : BddAbove (range fun x : ℝ ↦ |f n x - (G x) ^ n|) := by
    refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
    exact abs_le.mpr ⟨by linarith [hf_nonneg n x, pow_le_one₀ (n := n) (hG.nonneg x) (hG.le_one x)],
      by linarith [hf_le n x, pow_nonneg (hG.nonneg x) n]⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : ℕ := max 2 (⌈4 / ε⌉₊ + 1)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK_eps : (1 : ℝ) / K < ε / 4 := by
    have hc : 4 / ε < K := (Nat.le_ceil _).trans_lt
      (by linarith [show (⌈4 / ε⌉₊ : ℝ) + 1 ≤ K by exact_mod_cast le_max_right 2 _])
    rw [div_lt_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 4)]; linarith [(div_lt_iff₀ hε).mp hc]
  let δ : ℝ := (1 : ℝ) / (4 * K)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : 2 * δ < (1 : ℝ) / K := by
    dsimp [δ]; rw [show 2 * (1 / (4 * (K : ℝ))) = 1 / (2 * K) by ring]
    exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  choose v hv using fun k : Fin (K - 1) ↦ hgrid (((k : ℕ) + 1 : ℝ) / K)
    ⟨div_pos (by positivity) hK_pos,
      (div_lt_one hK_pos).mpr (by exact_mod_cast (by omega : (k : ℕ) + 1 < K))⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∀ k : Fin (K - 1),
      |f n (v k n) - ((k : ℕ) + 1 : ℝ) / K| < δ ∧ |(G (v k n)) ^ n - ((k : ℕ) + 1 : ℝ) / K| < δ :=
    Filter.eventually_all.mpr fun k ↦ ((Metric.tendsto_nhds.mp (hv k).1 δ hδ_pos).and
      (Metric.tendsto_nhds.mp (hv k).2 δ hδ_pos)).mono fun _ hn ↦
        by simpa only [Real.dist_eq] using hn
  filter_upwards [hev] with n hn
  have h2K : (2 : ℝ) / K = 1 / K + 1 / K := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans (le_csSup (hbdd n) ⟨0, rfl⟩))]
  refine (csSup_le (range_nonempty _) ?_).trans_lt (by linarith : 2 / (K : ℝ) + 2 * δ < ε)
  rintro _ ⟨x, rfl⟩
  have hlo (k : Fin (K - 1)) (hge : ((k : ℕ) + 1 : ℝ) / K + δ ≤ (G x) ^ n) :
      ((k : ℕ) + 1 : ℝ) / K - δ ≤ f n x := by
    have hvk : v k n ≤ x := le_of_not_gt fun h ↦ by
      linarith [pow_le_pow_left₀ (hG.nonneg x) (hG.monotone h.le) n, (abs_lt.mp (hn k).2).2]
    linarith [hf_mono n hvk, (abs_lt.mp (hn k).1).1]
  have hhi (k : Fin (K - 1)) (hle : (G x) ^ n ≤ ((k : ℕ) + 1 : ℝ) / K - δ) :
      f n x ≤ ((k : ℕ) + 1 : ℝ) / K + δ := by
    have hxv : x ≤ v k n := le_of_not_gt fun h ↦ by
      linarith [pow_le_pow_left₀ (hG.nonneg _) (hG.monotone h.le) n, (abs_lt.mp (hn k).2).1]
    linarith [hf_mono n hxv, (abs_lt.mp (hn k).1).2]
  let j : ℕ := ⌊(K : ℝ) * (G x) ^ n⌋₊
  have hj_le : j ≤ K := Nat.floor_le_of_le (by
    exact_mod_cast mul_le_of_le_one_right hK_pos.le (pow_le_one₀ (hG.nonneg x) (hG.le_one x)))
  have hj_lo : (j : ℝ) / K ≤ (G x) ^ n := (div_le_iff₀ hK_pos).mpr (by
    rw [mul_comm]; exact Nat.floor_le (mul_nonneg hK_pos.le (pow_nonneg (hG.nonneg x) n)))
  have hj_hi : (G x) ^ n < (j : ℝ) / K + 1 / K := by
    rw [← add_div, lt_div_iff₀ hK_pos, mul_comm]; exact Nat.lt_floor_add_one _
  have hf_ge : (G x) ^ n - 2 / (K : ℝ) - δ ≤ f n x := by
    by_cases hj2 : j ≤ 1
    · have : (j : ℝ) / K ≤ 1 / K := div_le_div_of_nonneg_right (by exact_mod_cast hj2) hK_pos.le
      linarith [hf_nonneg n x]
    · have hk : ((⟨j - 2, by omega⟩ : Fin (K - 1)) + 1 : ℝ) / K = (j : ℝ) / K - 1 / K := by
        simp [Nat.cast_sub (by omega : 2 ≤ j)]; ring
      have h1 := hlo ⟨j - 2, by omega⟩ (by rw [hk]; linarith)
      rw [hk] at h1; linarith
  have hf_le' : f n x ≤ (G x) ^ n + 2 / (K : ℝ) + δ := by
    by_cases hjK : K - 2 ≤ j
    · have h1 := div_le_div_of_nonneg_right (by
        have : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by rw [Nat.cast_sub hK2]; norm_num
        linarith [show ((K - 2 : ℕ) : ℝ) ≤ j by exact_mod_cast hjK] : (K : ℝ) - 2 ≤ j) hK_pos.le
      rw [sub_div, div_self hK_pos.ne'] at h1; linarith [hf_le n x]
    · have hk : ((⟨j + 1, by omega⟩ : Fin (K - 1)) + 1 : ℝ) / K = (j : ℝ) / K + 2 / K := by
        simp; ring
      have h1 := hhi ⟨j + 1, by omega⟩ (by rw [hk]; linarith)
      rw [hk] at h1; linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `X` has common marginal law `μ` and admits `x ↦ (cdf μ x) ^ θ` (`θ ∈ (0, 1]`) as a phantom
distribution function, then `X` has Leadbetter's extremal index `θ`. -/
theorem hasExtremalIndex_of_hasPhantomCdf_rpow {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [hP : IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) (hph : HasPhantomCdf X P (fun x ↦ (cdf μ x) ^ θ)) :
    HasExtremalIndex X P μ θ := by
  rw [hasExtremalIndex_iff_forall_lt]
  refine ⟨hP, hlaw, ⟨hθ.1.le, hθ.2⟩, fun τ _ u hu ↦ ?_⟩
  have hpowF : Tendsto (fun n : ℕ ↦ (cdf μ (u n)) ^ n) atTop (𝓝 (exp (-τ))) :=
    (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (u n), cdf_le_one μ (u n)⟩)).mpr
      (hu.congr fun n ↦ by rw [survivalFun_def])
  have hpowG : Tendsto (fun n : ℕ ↦ ((cdf μ (u n)) ^ θ) ^ n) atTop (𝓝 (exp (-θ * τ))) := by
    have hlim := ((continuous_id.rpow_const fun _ ↦ Or.inr hθ.1.le).tendsto (exp (-τ))).comp hpowF
    dsimp only [id_eq] at hlim
    rw [← exp_mul, show -τ * θ = -θ * τ by ring] at hlim
    exact hlim.congr fun n ↦ (rpow_nat_comm (cdf_nonneg μ _) n).symm
  simpa only [prefixMaxProb_def, zero_add, sub_add_cancel] using (hph.2 u).add hpowG

/-- When `cdf μ` is O'Brien regular and `HasExtremalIndex X P μ θ` holds for `θ ∈ (0, 1]`, the
function `x ↦ (cdf μ x) ^ θ` is a phantom distribution function for `X`. -/
theorem hasPhantomCdf_rpow_of_hasExtremalIndex {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {μ : Measure ℝ} {θ : ℝ} (hF : IsOBrienRegular (cdf μ)) (hθ : θ ∈ Ioc (0 : ℝ) 1)
    (hext : HasExtremalIndex X P μ θ) : HasPhantomCdf X P (fun x ↦ (cdf μ x) ^ θ) := by
  obtain ⟨hP, _, _, hlim⟩ := hasExtremalIndex_iff_forall_lt.mp hext
  let _ : IsProbabilityMeasure P := hP
  have hG : IsCdf (fun x ↦ (cdf μ x) ^ θ) := (isCdf_cdf μ).rpow hθ.1
  refine hasPhantomCdf_iff_tendsto_sSup_abs_sub.mpr ⟨hG,
    tendsto_sSup_abs_sub_pow_of_grid hG (prefixMaxProb_mono X P)
      (prefixMaxProb_nonneg X P) (prefixMaxProb_le_one X P) fun γ hγ ↦ ?_⟩
  obtain ⟨v, _, hv⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow
    (isCdf_cdf μ)).mp hF (γ ^ θ⁻¹)
    ⟨rpow_pos_of_pos hγ.1 _, rpow_lt_one hγ.1.le hγ.2 (inv_pos.mpr hθ.1)⟩
  have hτ : 0 < -Real.log γ / θ := div_pos (neg_pos.mpr (Real.log_neg hγ.1 hγ.2)) hθ.1
  have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (v n)) atTop (𝓝 (-Real.log γ / θ)) := by
    have heq : exp (-(-Real.log γ / θ)) = γ ^ θ⁻¹ := by
      rw [show -(-Real.log γ / θ) = Real.log γ * θ⁻¹ by ring, rpow_def_of_pos hγ.1]
    exact ((tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μ (v n), cdf_le_one μ (v n)⟩)).mp
      (heq.symm ▸ hv)).congr fun n ↦ by rw [survivalFun_def]
  have hpowG : Tendsto (fun n : ℕ ↦ ((cdf μ (v n)) ^ θ) ^ n) atTop (𝓝 γ) := by
    have h1 := ((continuous_id.rpow_const fun _ ↦ Or.inr hθ.1.le).tendsto (γ ^ θ⁻¹)).comp hv
    dsimp only [id_eq] at h1
    rw [← rpow_mul hγ.1.le, inv_mul_cancel₀ hθ.1.ne', rpow_one] at h1
    exact h1.congr fun n ↦ (rpow_nat_comm (cdf_nonneg μ _) n).symm
  have hexp : exp (-θ * (-Real.log γ / θ)) = γ := by
    rw [show -θ * (-Real.log γ / θ) = Real.log γ by field_simp [hθ.1.ne'], exp_log hγ.1]
  exact ⟨v, hexp ▸ hlim hτ v hmul, hpowG⟩

/-- For a process with O'Brien-regular common marginal law `μ` and `θ ∈ (0, 1]`, Leadbetter's
extremal index `θ` is equivalent to `x ↦ (cdf μ x) ^ θ` being a phantom distribution function. -/
theorem hasExtremalIndex_iff_hasPhantomCdf_rpow {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} (hlaw : ∀ i : ℕ, HasLaw (X i) μ P)
    (hF : IsOBrienRegular (cdf μ)) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    HasExtremalIndex X P μ θ ↔ HasPhantomCdf X P (fun x ↦ (cdf μ x) ^ θ) :=
  ⟨hasPhantomCdf_rpow_of_hasExtremalIndex hF hθ, hasExtremalIndex_of_hasPhantomCdf_rpow hlaw hθ⟩

end BasicDefs

/-! ### 2. Equivalence Class of Regular Phantom Distribution Functions -/

section EquivalenceClass

variable {Ω : Type*} [MeasurableSpace Ω]

/-- If `X` admits an O'Brien-regular phantom distribution function `G`, then any other phantom
distribution function `H` for `X` is also O'Brien regular and strictly tail-equivalent to `G`. -/
theorem HasPhantomCdf.isOBrienRegular_and_isStrictlyTailEquivalent {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {G H : ℝ → ℝ} (hGreg : IsOBrienRegular G)
    (hG : HasPhantomCdf X P G) (hH : HasPhantomCdf X P H) :
    IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H := by
  have hGc : IsCdf G := (isOBrienRegular_iff.mp hGreg).1
  have hGs := (hasPhantomCdf_iff_tendsto_sSup_abs_sub.mp hG).2
  have hHs := (hasPhantomCdf_iff_tendsto_sSup_abs_sub.mp hH).2
  refine (isStrictlyTailEquivalent_iff_tendsto_sSup_abs_pow_sub hGreg hH.1).mpr ?_
  refine squeeze_zero (fun n ↦ (abs_nonneg _).trans
      (le_csSup (bddAbove_range_abs_pow_sub hGc hH.1 n) ⟨0, rfl⟩)) (fun n ↦ ?_)
    (by simpa using hGs.add hHs)
  refine csSup_le (range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  have htri : |(G x) ^ n - (H x) ^ n| ≤
      |prefixMaxProb X P n x - (G x) ^ n| + |prefixMaxProb X P n x - (H x) ^ n| := by
    rw [show (G x) ^ n - (H x) ^ n =
      -(prefixMaxProb X P n x - (G x) ^ n) + (prefixMaxProb X P n x - (H x) ^ n) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  exact htri.trans (add_le_add
    (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hGc n) ⟨x, rfl⟩)
    (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hH.1 n) ⟨x, rfl⟩))

/-- If `G` is an O'Brien-regular phantom distribution function for `X` and `H` is a CDF strictly
tail-equivalent to `G`, then `H` is also a phantom distribution function for `X`. -/
theorem HasPhantomCdf.of_isStrictlyTailEquivalent {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {G H : ℝ → ℝ} (hGreg : IsOBrienRegular G)
    (hG : HasPhantomCdf X P G) (hH : IsCdf H) (heq : IsStrictlyTailEquivalent G H) :
    HasPhantomCdf X P H := by
  have hGc : IsCdf G := (isOBrienRegular_iff.mp hGreg).1
  refine ⟨hH, fun u ↦ ?_⟩
  have hdiff : Tendsto (fun n : ℕ ↦ (G (u n)) ^ n - (H (u n)) ^ n) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
      rw [Real.norm_eq_abs]; exact le_csSup (bddAbove_range_abs_pow_sub hGc hH n) ⟨u n, rfl⟩)
      (heq.tendsto_sSup_abs_pow_sub hGc hH)
  simpa using (hG.2 u).add hdiff

/-- Under an O'Brien-regular phantom distribution function `G`, a CDF `H` is a phantom
distribution function iff `H` is O'Brien regular and strictly tail-equivalent to `G`. -/
theorem hasPhantomCdf_iff_of_isOBrienRegular {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {G H : ℝ → ℝ} (hGreg : IsOBrienRegular G)
    (hG : HasPhantomCdf X P G) (hH : IsCdf H) :
    HasPhantomCdf X P H ↔ IsOBrienRegular H ∧ IsStrictlyTailEquivalent G H :=
  ⟨fun h ↦ hG.isOBrienRegular_and_isStrictlyTailEquivalent hGreg h,
    fun ⟨_, heq⟩ ↦ hG.of_isStrictlyTailEquivalent hGreg hH heq⟩

end EquivalenceClass

/-! ### 3. Factorization Conditions and Explicit Phantom CDF Constructions -/

section CondBAndConstructions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Condition `B_∞(v_n)` of Jakubowski (1991): uniform asymptotic factorization of prefix maximum
probabilities over all `p, q : ℕ`. -/
def SatisfiesCondBInfty (X : ℕ → Ω → ℝ) (P : Measure Ω) (v : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ,
    |prefixMaxProb X P (p + q) (v n) - prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesCondBInfty`. -/
theorem satisfiesCondBInfty_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (v : ℕ → ℝ) :
    SatisfiesCondBInfty X P v =
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ,
        |prefixMaxProb X P (p + q) (v n) -
          prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε) := (rfl)

@[simp, grind =]
theorem satisfiesCondBInfty_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {v : ℕ → ℝ} :
    SatisfiesCondBInfty X P v ↔
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ,
        |prefixMaxProb X P (p + q) (v n) -
          prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε := Iff.rfl

/-- Condition `B_T(v_n)` of Jakubowski (1991): uniform asymptotic factorization over block sizes
satisfying `p + q ≤ T * n`. -/
def SatisfiesCondBT (X : ℕ → Ω → ℝ) (P : Measure Ω) (v : ℕ → ℝ) (T : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ, (p + q : ℝ) ≤ T * (n : ℝ) →
    |prefixMaxProb X P (p + q) (v n) - prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε

/-- Definitional unfolding of `ProbabilityTheory.SatisfiesCondBT`. -/
theorem satisfiesCondBT_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (v : ℕ → ℝ) (T : ℝ) :
    SatisfiesCondBT X P v T =
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ, (p + q : ℝ) ≤ T * (n : ℝ) →
        |prefixMaxProb X P (p + q) (v n) -
          prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε) := (rfl)

@[simp, grind =]
theorem satisfiesCondBT_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {v : ℕ → ℝ} {T : ℝ} :
    SatisfiesCondBT X P v T ↔
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ p q : ℕ, (p + q : ℝ) ≤ T * (n : ℝ) →
        |prefixMaxProb X P (p + q) (v n) -
          prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n)| < ε := Iff.rfl

/-- Condition `B_∞(v_n)` implies `B_T(v_n)` for every `T : ℝ`. -/
theorem SatisfiesCondBInfty.satisfiesCondBT {X : ℕ → Ω → ℝ} {P : Measure Ω} {v : ℕ → ℝ}
    (h : SatisfiesCondBInfty X P v) (T : ℝ) : SatisfiesCondBT X P v T :=
  fun ε hε ↦ (h ε hε).mono fun _ hn p q _ ↦ hn p q

private theorem tendsto_prefixMaxProb_mul_nat_of_condBT {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → ℝ} {γ : ℝ}
    (hlim : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ))
    (hBT : ∀ T > 0, SatisfiesCondBT X P v T) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ prefixMaxProb X P (k * n) (v n)) atTop (𝓝 (γ ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiff : Tendsto (fun n : ℕ ↦ prefixMaxProb X P (k * n + n) (v n) -
        prefixMaxProb X P (k * n) (v n) * prefixMaxProb X P n (v n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hBT ((k : ℝ) + 1) (by positivity) ε hε] with n hn
      rw [Real.dist_eq, sub_zero]; exact hn (k * n) n (by push_cast; ring_nf; exact le_rfl)
    have hprod := ih.mul hlim; rw [← pow_succ] at hprod
    simpa only [Nat.succ_mul, zero_add, sub_add_cancel] using hdiff.add hprod

/-- If `prefixMaxProb X P n (v n) → γ ∈ (0, 1)` and `B_T(v_n)` holds for every `T > 0`, then
the global factorization condition `B_∞(v_n)` holds. -/
theorem satisfiesCondBInfty_of_forall_satisfiesCondBT {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → ℝ} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ))
    (hBT : ∀ T > 0, SatisfiesCondBT X P v T) : SatisfiesCondBInfty X P v := by
  intro ε hε
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).eventually
    (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  filter_upwards [hBT (2 * (K : ℝ) + 1) (by positivity) ε hε,
    (tendsto_prefixMaxProb_mul_nat_of_condBT hlim hBT K).eventually
      (Iio_mem_nhds (by linarith : γ ^ K < ε / 3))] with n hBn hKn p q
  by_cases hpq : (p + q : ℝ) ≤ (2 * (K : ℝ) + 1) * (n : ℝ)
  · exact hBn p q hpq
  · have hbig : K * n ≤ p ∨ K * n ≤ q := by
      by_contra! hb
      have h1 : (p : ℝ) ≤ (K * n : ℕ) := by exact_mod_cast hb.1.le
      have h2 : (q : ℝ) ≤ (K * n : ℕ) := by exact_mod_cast hb.2.le
      push_cast at h1 h2; exact hpq (by nlinarith)
    have h1 : prefixMaxProb X P (p + q) (v n) < ε / 3 :=
      (prefixMaxProb_antitone_nat X P (v n) (by rcases hbig with h | h <;> omega)).trans_lt hKn
    have h2 : prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n) < ε / 3 := by
      rcases hbig with hp | hq
      · exact (mul_le_of_le_one_right (prefixMaxProb_nonneg X P p (v n))
          (prefixMaxProb_le_one X P q (v n))).trans_lt
          ((prefixMaxProb_antitone_nat X P (v n) hp).trans_lt hKn)
      · exact (mul_le_of_le_one_left (prefixMaxProb_nonneg X P q (v n))
          (prefixMaxProb_le_one X P p (v n))).trans_lt
          ((prefixMaxProb_antitone_nat X P (v n) hq).trans_lt hKn)
    have hprod_nn : 0 ≤ prefixMaxProb X P p (v n) * prefixMaxProb X P q (v n) :=
      mul_nonneg (prefixMaxProb_nonneg X P p (v n)) (prefixMaxProb_nonneg X P q (v n))
    exact abs_lt.mpr ⟨by linarith [prefixMaxProb_nonneg X P (p + q) (v n)], by linarith⟩

/-- Discontinuous O'Brien–Jakubowski phantom CDF associated with `v : ℕ → ℝ` and `γ ∈ (0, 1)`. -/
def phantomDiscontCdf (v : ℕ → ℝ) (γ : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if ∀ n : ℕ, 1 ≤ n → v n ≤ x then 1
    else if ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x then
      sSup {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ y = γ ^ ((n : ℝ)⁻¹)}
    else 0

/-- Definitional unfolding of `ProbabilityTheory.phantomDiscontCdf`. -/
theorem phantomDiscontCdf_def (v : ℕ → ℝ) (γ : ℝ) (x : ℝ) :
    phantomDiscontCdf v γ x =
      @ite ℝ (∀ n : ℕ, 1 ≤ n → v n ≤ x) (Classical.propDecidable _) 1
        (@ite ℝ (∃ n : ℕ, 1 ≤ n ∧ v n ≤ x) (Classical.propDecidable _)
          (sSup {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ y = γ ^ ((n : ℝ)⁻¹)}) 0) := (rfl)

/-- On `x < v 1` for a monotone sequence `v`, `phantomDiscontCdf v γ x = 0`. -/
theorem phantomDiscontCdf_of_lt {v : ℕ → ℝ} (hv : Monotone v) (γ : ℝ) {x : ℝ} (hx : x < v 1) :
    phantomDiscontCdf v γ x = 0 := by
  rw [phantomDiscontCdf_def, ite_eq_right (fun h ↦ hx.not_ge (h 1 le_rfl)),
    ite_eq_right (fun ⟨n, hn, hvn⟩ ↦ hx.not_ge ((hv hn).trans hvn))]

/-- Above all `v n` (`n ≥ 1`), `phantomDiscontCdf v γ x = 1`. -/
theorem phantomDiscontCdf_of_forall_le {v : ℕ → ℝ} (γ : ℝ) {x : ℝ}
    (hx : ∀ n : ℕ, 1 ≤ n → v n ≤ x) : phantomDiscontCdf v γ x = 1 := by
  rw [phantomDiscontCdf_def, ite_eq_left hx]

/-- On an active step `[v n, v (n + 1))` (`1 ≤ n`) of a monotone sequence `v`,
`phantomDiscontCdf v γ x = γ ^ (n : ℝ)⁻¹` whenever `γ ∈ (0, 1)`. -/
theorem phantomDiscontCdf_of_mem_Ico {v : ℕ → ℝ} (hv : Monotone v) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hlo : v n ≤ x) (hhi : x < v (n + 1)) :
    phantomDiscontCdf v γ x = γ ^ ((n : ℝ)⁻¹) := by
  rw [phantomDiscontCdf_def, ite_eq_right (fun h ↦ hhi.not_ge (h (n + 1) (by omega))),
    ite_eq_left (⟨n, hn, hlo⟩ : ∃ m : ℕ, 1 ≤ m ∧ v m ≤ x)]
  refine le_antisymm (csSup_le ⟨γ ^ ((n : ℝ)⁻¹), n, hn, hlo, rfl⟩ ?_)
    (le_csSup ⟨1, ?_⟩ ⟨n, hn, hlo, rfl⟩)
  · rintro _ ⟨m, hm1, hvm, rfl⟩
    have hmn : m ≤ n := by by_contra! hgt; exact hhi.not_ge ((hv hgt).trans hvm)
    exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le
      (inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmn))
  · rintro _ ⟨m, _, _, rfl⟩; exact rpow_le_one hγ.1.le hγ.2.le (by positivity)

/-- For any monotone sequence `v` and `γ ∈ (0, 1)`, `phantomDiscontCdf v γ` is a CDF. -/
theorem isCdf_phantomDiscontCdf {v : ℕ → ℝ} (hv : Monotone v) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IsCdf (phantomDiscontCdf v γ) := by
  have hmem_le (n : ℕ) : γ ^ ((n : ℝ)⁻¹) ≤ 1 := rpow_le_one hγ.1.le hγ.2.le (by positivity)
  have hbdd (x : ℝ) : BddAbove {y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ y = γ ^ ((n : ℝ)⁻¹)} :=
    ⟨1, by rintro _ ⟨n, _, _, rfl⟩; exact hmem_le n⟩
  have hle1 (x : ℝ) : phantomDiscontCdf v γ x ≤ 1 := by
    rw [phantomDiscontCdf_def]; split_ifs with _ hex
    · exact le_rfl
    · exact let ⟨n, hn, hvn⟩ := hex
        csSup_le ⟨γ ^ ((n : ℝ)⁻¹), n, hn, hvn, rfl⟩ (by rintro _ ⟨m, _, _, rfl⟩; exact hmem_le m)
    · exact zero_le_one
  have hmono : Monotone (phantomDiscontCdf v γ) := fun x y hxy ↦ by
    by_cases hy : ∀ n : ℕ, 1 ≤ n → v n ≤ y
    · exact (hle1 x).trans_eq (phantomDiscontCdf_of_forall_le γ hy).symm
    · have hx : ¬ ∀ n : ℕ, 1 ≤ n → v n ≤ x := fun h ↦ hy fun n hn ↦ (h n hn).trans hxy
      rw [phantomDiscontCdf_def, phantomDiscontCdf_def, ite_eq_right hx, ite_eq_right hy]
      by_cases hex_x : ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x
      · obtain ⟨n, hn, hvn⟩ := hex_x
        rw [ite_eq_left ⟨n, hn, hvn⟩, ite_eq_left ⟨n, hn, hvn.trans hxy⟩]
        exact csSup_le_csSup (hbdd y) ⟨γ ^ ((n : ℝ)⁻¹), n, hn, hvn, rfl⟩
          fun _ ⟨m, hm, hvm, hz⟩ ↦ ⟨m, hm, hvm.trans hxy, hz⟩
      · rw [ite_eq_right hex_x]; split_ifs with hex_y
        · obtain ⟨n, hn, hvn⟩ := hex_y
          exact (rpow_nonneg hγ.1.le _).trans (le_csSup (hbdd y) ⟨n, hn, hvn, rfl⟩)
        · exact le_rfl
  have hrc (x : ℝ) : ContinuousWithinAt (phantomDiscontCdf v γ) (Ici x) x := by
    by_cases hall : ∀ n : ℕ, 1 ≤ n → v n ≤ x
    · exact continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy ↦
          phantomDiscontCdf_of_forall_le γ fun n hn ↦ (hall n hn).trans hy)
        (phantomDiscontCdf_of_forall_le γ hall)
    · push Not at hall; obtain ⟨m, hm1, hxm⟩ := hall
      by_cases hex : ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x
      · classical
        have hfind : ∃ k : ℕ, 1 ≤ k ∧ x < v k := ⟨m, hm1, hxm⟩
        have hk := Nat.find_spec hfind
        have hk2 : 2 ≤ Nat.find hfind := by
          by_contra! hlt; obtain ⟨n, hn1, hvn⟩ := hex
          have hlt1 := hk.2; rw [show Nat.find hfind = 1 by omega] at hlt1
          exact hlt1.not_ge ((hv hn1).trans hvn)
        have hlo : v (Nat.find hfind - 1) ≤ x :=
          le_of_not_gt fun hgt ↦ Nat.find_min hfind (by omega) ⟨by omega, hgt⟩
        have hhi : x < v (Nat.find hfind - 1 + 1) := by
          rw [Nat.sub_add_cancel (by omega)]; exact hk.2
        refine continuousWithinAt_const.congr_of_eventuallyEq
          (by filter_upwards [Ico_mem_nhdsGE hhi] with y hy
              exact phantomDiscontCdf_of_mem_Ico hv hγ (by omega) (hlo.trans hy.1) hy.2)
          (phantomDiscontCdf_of_mem_Ico hv hγ (by omega) hlo hhi)
      · have hlt : x < v 1 := lt_of_not_ge fun h ↦ hex ⟨1, le_rfl, h⟩
        refine continuousWithinAt_const.congr_of_eventuallyEq
          (by filter_upwards [Ico_mem_nhdsGE hlt] with y hy
              exact phantomDiscontCdf_of_lt hv γ hy.2)
          (phantomDiscontCdf_of_lt hv γ hlt)
  have hbot : Tendsto (phantomDiscontCdf v γ) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (v 1)).mono fun x hx ↦
      (phantomDiscontCdf_of_lt hv γ hx).symm)
  have htop : Tendsto (phantomDiscontCdf v γ) atTop (𝓝 1) := by
    by_cases hbdd_v : ∃ M : ℝ, ∀ n : ℕ, 1 ≤ n → v n ≤ M
    · obtain ⟨M, hM⟩ := hbdd_v
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun x hx ↦
        (phantomDiscontCdf_of_forall_le γ fun n hn ↦ (hM n hn).trans hx).symm)
    · rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N, hN1, hN2⟩ := ((eventually_ge_atTop 1).and
        ((tendsto_rpow_inv_nat_one hγ.1).eventually (Ioi_mem_nhds (sub_lt_self 1 hε)))).exists
      filter_upwards [eventually_ge_atTop (v N)] with x hx
      have hge : γ ^ ((N : ℝ)⁻¹) ≤ phantomDiscontCdf v γ x := by
        rw [phantomDiscontCdf_def]; split_ifs with _ hex
        · exact hmem_le N
        · exact le_csSup (hbdd x) ⟨N, hN1, hx, rfl⟩
        · exact absurd ⟨N, hN1, hx⟩ hex
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle1 x))]; linarith
  exact ⟨hmono, hrc, hbot, htop⟩

private noncomputable def plateauStep (v : ℕ → ℝ) (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m)
    (r : ℕ) : ℕ := by
  classical
  exact Nat.find (let ⟨m, hm, hlt⟩ := hv_inf r; (⟨m, hm.le, hlt⟩ : ∃ m, r ≤ m ∧ v r < v m)) - 1

private theorem plateauStep_spec {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) (r : ℕ) :
    r ≤ plateauStep v hv_inf r ∧ v r = v (plateauStep v hv_inf r) ∧
      v (plateauStep v hv_inf r) < v (plateauStep v hv_inf r + 1) := by
  classical
  have hex : ∃ m : ℕ, r ≤ m ∧ v r < v m := let ⟨m, hm, hlt⟩ := hv_inf r; ⟨m, hm.le, hlt⟩
  change r ≤ Nat.find hex - 1 ∧ v r = v (Nat.find hex - 1) ∧
    v (Nat.find hex - 1) < v (Nat.find hex - 1 + 1)
  have hm := Nat.find_spec hex
  have hrm : r < Nat.find hex :=
    lt_of_le_of_ne hm.1 fun heq ↦ by rw [← heq] at hm; exact lt_irrefl _ hm.2
  have hq_eq : v r = v (Nat.find hex - 1) := le_antisymm (hv (by omega))
    (le_of_not_gt fun hlt ↦ Nat.find_min hex (by omega) ⟨by omega, hlt⟩)
  exact ⟨by omega, hq_eq, by rw [Nat.sub_add_cancel (by omega), ← hq_eq]; exact hm.2⟩

private noncomputable def plateauIdx (v : ℕ → ℝ) (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) : ℕ → ℕ
  | 0 => plateauStep v hv_inf 1
  | k + 1 => plateauStep v hv_inf (plateauIdx v hv_inf k + 1)

private theorem plateauIdx_spec {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) :
    (1 ≤ plateauIdx v hv_inf 0 ∧ v 1 = v (plateauIdx v hv_inf 0) ∧
      v (plateauIdx v hv_inf 0) < v (plateauIdx v hv_inf 0 + 1)) ∧
    ∀ k : ℕ, plateauIdx v hv_inf k < plateauIdx v hv_inf (k + 1) ∧
      v (plateauIdx v hv_inf k + 1) = v (plateauIdx v hv_inf (k + 1)) ∧
      v (plateauIdx v hv_inf (k + 1)) < v (plateauIdx v hv_inf (k + 1) + 1) := by
  refine ⟨plateauStep_spec hv hv_inf 1, fun k ↦ ?_⟩
  have h := plateauStep_spec hv hv_inf (plateauIdx v hv_inf k + 1)
  exact ⟨by change plateauIdx v hv_inf k < plateauStep v hv_inf _; omega, h.2.1, h.2.2⟩

private theorem strictMono_plateauIdx {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) : StrictMono (plateauIdx v hv_inf) :=
  strictMono_nat_of_lt_succ fun k ↦ ((plateauIdx_spec hv hv_inf).2 k).1

private theorem strictMono_v_plateauIdx {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) :
    StrictMono (fun k : ℕ ↦ v (plateauIdx v hv_inf k)) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hk := (plateauIdx_spec hv hv_inf).2 k
    cases k with
    | zero => exact (plateauIdx_spec hv hv_inf).1.2.2.trans_eq hk.2.1
    | succ k' => exact ((plateauIdx_spec hv hv_inf).2 k').2.2.trans_eq hk.2.1

private theorem plateauIdx_ge_one {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) (k : ℕ) : 1 ≤ plateauIdx v hv_inf k :=
  (plateauIdx_spec hv hv_inf).1.1.trans ((strictMono_plateauIdx hv hv_inf).monotone (Nat.zero_le k))

private theorem phantomDiscontCdf_plateauIdx {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (k : ℕ)
    {x : ℝ} (hlo : v (plateauIdx v hv_inf k) ≤ x) (hhi : x < v (plateauIdx v hv_inf (k + 1))) :
    phantomDiscontCdf v γ x = γ ^ (((plateauIdx v hv_inf k : ℕ) : ℝ)⁻¹) :=
  phantomDiscontCdf_of_mem_Ico hv hγ (plateauIdx_ge_one hv hv_inf k) hlo
    (((plateauIdx_spec hv hv_inf).2 k).2.1 ▸ hhi)

/-- Piecewise-linear exponent `g(x)` from Doukhan–Jakubowski–Lang (2015) defining the continuous
phantom CDF `phantomContCdf v γ x = γ ^ (phantomContExp v x)`. -/
def phantomContExp (v : ℕ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m then
    let p := plateauIdx v hv_inf
    if x < v (p 0) then v (p 0) - x + ((p 0 : ℝ)⁻¹)
    else if h : ∃ k : ℕ, x < v (p (k + 1)) then
      let k := Nat.find h
      ((p k : ℝ)⁻¹) + (((p (k + 1) : ℝ)⁻¹) - ((p k : ℝ)⁻¹)) *
        ((x - v (p k)) / (v (p (k + 1)) - v (p k)))
    else 0
  else 0

/-- Continuous phantom distribution function `G(x) = γ ^ (phantomContExp v x)` associated with a
monotone level sequence `v : ℕ → ℝ` and `γ ∈ (0, 1)`. -/
def phantomContCdf (v : ℕ → ℝ) (γ : ℝ) (x : ℝ) : ℝ :=
  γ ^ (phantomContExp v x)

/-- Definitional unfolding of `ProbabilityTheory.phantomContCdf`. -/
theorem phantomContCdf_def (v : ℕ → ℝ) (γ : ℝ) (x : ℝ) :
    phantomContCdf v γ x = γ ^ (phantomContExp v x) := (rfl)

/-- Explicit formula for `phantomContCdf` when `v` is strictly increasing on `ℕ`. -/
theorem phantomContCdf_eq_of_strictMono {v : ℕ → ℝ} (hv : StrictMono v) (γ : ℝ) (x : ℝ) :
    phantomContCdf v γ x =
      if x < v 1 then γ ^ (v 1 - x + 1)
      else @dite ℝ (∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ x < v (n + 1)) (Classical.propDecidable _)
        (fun h ↦ let n := h.choose
          γ ^ ((-x + ((n : ℝ) + 1) * v (n + 1) - (n : ℝ) * v n) /
            ((n : ℝ) * ((n : ℝ) + 1) * (v (n + 1) - v n))))
        (fun _ ↦ 1) := by
  classical
  have hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m :=
    fun n ↦ ⟨n + 1, Nat.lt_succ_self n, hv (Nat.lt_succ_self n)⟩
  have hp_eq (k : ℕ) : plateauIdx v hv_inf k = k + 1 := by
    have hsp := plateauIdx_spec hv.monotone hv_inf
    induction k with
    | zero => exact le_antisymm (by by_contra! h; exact (hv h).ne hsp.1.2.1) hsp.1.1
    | succ k ih =>
      have hk := hsp.2 k; rw [ih] at hk
      exact le_antisymm (by by_contra! h; exact (hv h).ne hk.2.1) (by omega)
  rw [phantomContCdf_def, phantomContExp, dite_eq_left hv_inf]; dsimp only; rw [hp_eq 0]
  by_cases hx1 : x < v 1
  · rw [ite_eq_left hx1, ite_eq_left hx1]; norm_num
  · rw [ite_eq_right hx1, ite_eq_right hx1]
    by_cases hex : ∃ k : ℕ, x < v (plateauIdx v hv_inf (k + 1))
    · have hk_spec : x < v (plateauIdx v hv_inf (Nat.find hex + 1)) := Nat.find_spec hex
      have hk_lo : v (Nat.find hex + 1) ≤ x := by
        cases hke : Nat.find hex with
        | zero => exact le_of_not_gt hx1
        | succ k' =>
          have hm := Nat.find_min hex (show k' < Nat.find hex by omega)
          rw [hp_eq (k' + 1)] at hm; exact le_of_not_gt hm
      have hk_hi : x < v (Nat.find hex + 2) := by rwa [hp_eq (Nat.find hex + 1)] at hk_spec
      have hex' : ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ x < v (n + 1) :=
        ⟨Nat.find hex + 1, by omega, hk_lo, hk_hi⟩
      rw [dite_eq_left hex, dite_eq_left hex']
      set k := Nat.find hex; set n := hex'.choose; have hn_spec := hex'.choose_spec
      have hk_eq : k + 1 = n := by
        by_contra hne; rcases lt_or_gt_of_ne hne with h | h
        · exact hk_hi.not_ge ((hv.monotone (by omega : k + 2 ≤ n)).trans hn_spec.2.1)
        · exact hn_spec.2.2.not_ge ((hv.monotone (by omega : n + 1 ≤ k + 1)).trans hk_lo)
      rw [hp_eq k, hp_eq (k + 1), show k + 1 + 1 = n + 1 by omega, hk_eq]; congr 1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hdiff : v (n + 1) - v n ≠ 0 := (sub_pos.mpr (hv (Nat.lt_succ_self n))).ne'
      push_cast; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0), hdiff]; ring
    · have hno : ¬ ∃ n : ℕ, 1 ≤ n ∧ v n ≤ x ∧ x < v (n + 1) := fun ⟨n, hn1, _, hlt⟩ ↦
        hex ⟨n - 1, by rwa [hp_eq (n - 1 + 1), Nat.sub_add_cancel hn1]⟩
      rw [dite_eq_right hex, dite_eq_right hno, rpow_zero]

private theorem exists_plateau_interval {v : ℕ → ℝ} (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m)
    {x : ℝ} (hlo0 : v (plateauIdx v hv_inf 0) ≤ x)
    (hnotall : ¬ ∀ k : ℕ, v (plateauIdx v hv_inf k) ≤ x) :
    ∃ k : ℕ, v (plateauIdx v hv_inf k) ≤ x ∧ x < v (plateauIdx v hv_inf (k + 1)) := by
  classical
  push Not at hnotall; obtain ⟨m, hm⟩ := hnotall
  have hex : ∃ k : ℕ, x < v (plateauIdx v hv_inf (k + 1)) := by
    cases m with
    | zero => exact absurd hm hlo0.not_gt
    | succ k => exact ⟨k, hm⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hke : Nat.find hex with
  | zero => exact hlo0
  | succ k' => exact le_of_not_gt (Nat.find_min hex (show k' < Nat.find hex by omega))

private theorem phantomContExp_props {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) :
    Antitone (phantomContExp v) ∧ Continuous (phantomContExp v) ∧
    Tendsto (phantomContExp v) atBot atTop ∧ Tendsto (phantomContExp v) atTop (𝓝 0) ∧
    (∀ x < v (plateauIdx v hv_inf 0), ((plateauIdx v hv_inf 0 : ℝ)⁻¹) < phantomContExp v x) ∧
    (∀ k x, v (plateauIdx v hv_inf k) ≤ x → x < v (plateauIdx v hv_inf (k + 1)) →
      ((plateauIdx v hv_inf (k + 1) : ℝ)⁻¹) < phantomContExp v x ∧
      phantomContExp v x ≤ ((plateauIdx v hv_inf k : ℝ)⁻¹)) ∧
    (∀ x, (∀ k : ℕ, v (plateauIdx v hv_inf k) ≤ x) → phantomContExp v x = 0) := by
  let p := plateauIdx v hv_inf
  have hp_sm := strictMono_plateauIdx hv hv_inf
  have hvp_sm := strictMono_v_plateauIdx hv hv_inf
  have hp_pos (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.mpr
    (lt_of_lt_of_le zero_lt_one (plateauIdx_ge_one hv hv_inf k))
  have hp_inv : StrictAnti (fun k : ℕ ↦ ((p k : ℝ)⁻¹)) := fun a b hab ↦
    inv_strictAnti₀ (hp_pos a) (by exact_mod_cast hp_sm hab)
  have h_left (x : ℝ) (hx : x < v (p 0)) : phantomContExp v x = v (p 0) - x + ((p 0 : ℝ)⁻¹) := by
    rw [phantomContExp, dite_eq_left hv_inf]; dsimp only; rw [ite_eq_left hx]
  have h_seg (k : ℕ) (x : ℝ) (hlo : v (p k) ≤ x) (hhi : x < v (p (k + 1))) :
      phantomContExp v x = ((p k : ℝ)⁻¹) + (((p (k + 1) : ℝ)⁻¹) - ((p k : ℝ)⁻¹)) *
        ((x - v (p k)) / (v (p (k + 1)) - v (p k))) := by
    classical
    rw [phantomContExp, dite_eq_left hv_inf]; dsimp only
    rw [ite_eq_right (not_lt.mpr ((hvp_sm.monotone (Nat.zero_le k)).trans hlo)),
      dite_eq_left (⟨k, hhi⟩ : ∃ m : ℕ, x < v (p (m + 1)))]
    have hfind : Nat.find (⟨k, hhi⟩ : ∃ m : ℕ, x < v (p (m + 1))) = k :=
      le_antisymm (Nat.find_min' _ hhi) (by
        by_contra! hlt
        exact (Nat.find_spec (⟨k, hhi⟩ : ∃ m : ℕ, x < v (p (m + 1)))).not_ge
          ((hvp_sm.monotone (by omega)).trans hlo))
    rw [hfind]
  have h_right (x : ℝ) (hx : ∀ k : ℕ, v (p k) ≤ x) : phantomContExp v x = 0 := by
    rw [phantomContExp, dite_eq_left hv_inf]; dsimp only
    rw [ite_eq_right (not_lt.mpr (hx 0)), dite_eq_right (fun ⟨k, hk⟩ ↦ hk.not_ge (hx (k + 1)))]
  have h_seg_b (k : ℕ) (x : ℝ) (hlo : v (p k) ≤ x) (hhi : x < v (p (k + 1))) :
      ((p (k + 1) : ℝ)⁻¹) < phantomContExp v x ∧ phantomContExp v x ≤ ((p k : ℝ)⁻¹) := by
    rw [h_seg k x hlo hhi]
    have hd : 0 < v (p (k + 1)) - v (p k) := sub_pos.mpr (hvp_sm (Nat.lt_succ_self k))
    have ht0 : 0 ≤ (x - v (p k)) / (v (p (k + 1)) - v (p k)) :=
      div_nonneg (sub_nonneg.mpr hlo) hd.le
    have ht1 : (x - v (p k)) / (v (p (k + 1)) - v (p k)) < 1 :=
      (div_lt_one hd).mpr (sub_lt_sub_right hhi _)
    have hi := hp_inv (Nat.lt_succ_self k); exact ⟨by nlinarith, by nlinarith⟩
  have h_anti : Antitone (phantomContExp v) := fun x y hxy ↦ by
    by_cases hx0 : x < v (p 0)
    · rw [h_left x hx0]
      by_cases hy0 : y < v (p 0)
      · rw [h_left y hy0]; linarith
      · by_cases hyall : ∀ k : ℕ, v (p k) ≤ y
        · rw [h_right y hyall]; positivity
        · obtain ⟨k, hlo, hhi⟩ := exists_plateau_interval hv_inf (le_of_not_gt hy0) hyall
          linarith [(h_seg_b k y hlo hhi).2, hp_inv.antitone (Nat.zero_le k)]
    · by_cases hxall : ∀ k : ℕ, v (p k) ≤ x
      · rw [h_right x hxall, h_right y fun k ↦ (hxall k).trans hxy]
      · obtain ⟨kx, hxlo, hxhi⟩ := exists_plateau_interval hv_inf (le_of_not_gt hx0) hxall
        by_cases hyall : ∀ k : ℕ, v (p k) ≤ y
        · rw [h_right y hyall]
          exact ((inv_pos.mpr (hp_pos (kx + 1))).trans (h_seg_b kx x hxlo hxhi).1).le
        · obtain ⟨ky, hylo, hyhi⟩ :=
            exists_plateau_interval hv_inf ((le_of_not_gt hx0).trans hxy) hyall
          have hle_k : kx ≤ ky := by
            by_contra! hgt; exact hyhi.not_ge ((hvp_sm.monotone hgt).trans (hxlo.trans hxy))
          rcases hle_k.eq_or_lt with rfl | hlt
          · rw [h_seg kx x hxlo hxhi, h_seg kx y hylo hyhi]
            have hd : 0 < v (p (kx + 1)) - v (p kx) := sub_pos.mpr (hvp_sm (Nat.lt_succ_self kx))
            have hi : ((p (kx + 1) : ℝ)⁻¹) - ((p kx : ℝ)⁻¹) < 0 :=
              sub_neg.mpr (hp_inv (Nat.lt_succ_self kx))
            nlinarith [div_le_div_of_nonneg_right (sub_le_sub_right hxy (v (p kx))) hd.le]
          · linarith [(h_seg_b ky y hylo hyhi).2, (h_seg_b kx x hxlo hxhi).1, hp_inv.antitone hlt]
  have hinv0 : Tendsto (fun k : ℕ ↦ ((p k : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hp_sm.tendsto_atTop)
  have h_val (k : ℕ) : phantomContExp v (v (p k)) = ((p k : ℝ)⁻¹) := by
    rw [h_seg k (v (p k)) le_rfl (hvp_sm (Nat.lt_succ_self k)), sub_self, zero_div, mul_zero,
      add_zero]
  have h_cont : Continuous (phantomContExp v) := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hx0 : x < v (p 0)
    · exact ((continuous_const.sub continuous_id).add continuous_const).continuousAt.congr
        (Filter.mem_of_superset (Iio_mem_nhds hx0) fun y hy ↦ (h_left y hy).symm)
    · by_cases hxall : ∀ k : ℕ, v (p k) ≤ x
      · rw [continuousAt_iff_continuous_left_right]
        refine ⟨?_, continuousWithinAt_const.congr_of_eventuallyEq
          (eventually_nhdsWithin_of_forall fun y hy ↦ h_right y fun k ↦ (hxall k).trans hy)
          (h_right x hxall)⟩
        rw [ContinuousWithinAt, h_right x hxall, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        obtain ⟨K, hK⟩ := (hinv0.eventually (Iio_mem_nhds hε)).exists
        have hlt : v (p K) < x := (hvp_sm (Nat.lt_succ_self K)).trans_le (hxall (K + 1))
        refine ⟨x - v (p K), sub_pos.mpr hlt, fun y hy hdist ↦ ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ((h_right x hxall) ▸ h_anti hy)]
        linarith [(h_val K) ▸ h_anti (show v (p K) ≤ y by linarith)]
      · obtain ⟨k, hlo, hhi⟩ := exists_plateau_interval hv_inf (le_of_not_gt hx0) hxall
        have hlin_cont (j : ℕ) : Continuous (fun y : ℝ ↦ ((p j : ℝ)⁻¹) + (((p (j + 1) : ℝ)⁻¹) -
            ((p j : ℝ)⁻¹)) * ((y - v (p j)) / (v (p (j + 1)) - v (p j)))) := by fun_prop
        have hrc : ContinuousWithinAt (phantomContExp v) (Ici x) x :=
          (hlin_cont k).continuousWithinAt.congr_of_eventuallyEq
            (by filter_upwards [Ico_mem_nhdsGE hhi] with y hy
                exact h_seg k y (hlo.trans hy.1) hy.2)
            (h_seg k x hlo hhi)
        rcases hlo.eq_or_lt with hEq | hLt
        · rw [continuousAt_iff_continuous_left_right]; refine ⟨?_, hrc⟩
          cases k with
          | zero =>
            have hc0 : Continuous (fun y : ℝ ↦ v (p 0) - y + ((p 0 : ℝ)⁻¹)) := by fun_prop
            exact continuousWithinAt_Iio_iff_Iic.mp
              (hc0.continuousWithinAt.congr_of_eventuallyEq
                (eventually_nhdsWithin_of_forall fun y hy ↦ h_left y (hEq ▸ hy))
                (by rw [← hEq, h_val 0, sub_self, zero_add]))
          | succ k' =>
            have hne : v (p (k' + 1)) - v (p k') ≠ 0 :=
              (sub_pos.mpr (hvp_sm (Nat.lt_succ_self k'))).ne'
            refine continuousWithinAt_Iio_iff_Iic.mp
              ((hlin_cont k').continuousWithinAt.congr_of_eventuallyEq ?_
                (by rw [← hEq, h_val (k' + 1), div_self hne, mul_one, add_sub_cancel]))
            filter_upwards [Ioo_mem_nhdsLT (hEq ▸ show v (p k') < v (p (k' + 1)) from
              hvp_sm (Nat.lt_succ_self k'))] with y hy
            exact h_seg k' y hy.1.le (by linarith [hy.2])
        · exact (hlin_cont k).continuousAt.congr
            (Filter.mem_of_superset (Ioo_mem_nhds hLt hhi) fun y hy ↦ (h_seg k y hy.1.le hy.2).symm)
  have h_bot : Tendsto (phantomContExp v) atBot atTop :=
    (tendsto_const_nhds (x := v (p 0) + ((p 0 : ℝ)⁻¹)).add_atTop
      (tendsto_neg_atBot_atTop.comp tendsto_id)).congr'
      ((eventually_lt_atBot (v (p 0))).mono fun x hx ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [h_left x hx]; ring)
  have h_top : Tendsto (phantomContExp v) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K, hK⟩ := (hinv0.eventually (Iio_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop (v (p K))] with x hx
    have hnn : 0 ≤ phantomContExp v x := by
      by_cases hall : ∀ k : ℕ, v (p k) ≤ x
      · rw [h_right x hall]
      · obtain ⟨k, hlo, hhi⟩ :=
          exists_plateau_interval hv_inf ((hvp_sm.monotone (Nat.zero_le K)).trans hx) hall
        exact ((inv_pos.mpr (hp_pos (k + 1))).trans (h_seg_b k x hlo hhi).1).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith [(h_val K) ▸ h_anti hx]
  exact ⟨h_anti, h_cont, h_bot, h_top, fun x hx ↦ by rw [h_left x hx]; linarith, h_seg_b, h_right⟩

/-- `phantomContCdf v γ` is continuous on `ℝ` whenever `v` is monotone and `γ ∈ (0, 1)`. -/
theorem continuous_phantomContCdf {v : ℕ → ℝ} (hv : Monotone v) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    Continuous (phantomContCdf v γ) := by
  by_cases hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m
  · exact continuous_const.rpow (phantomContExp_props hv hv_inf).2.1 fun _ ↦ Or.inl hγ.1.ne'
  · have hconst : phantomContCdf v γ = fun _ ↦ 1 := by
      ext x; rw [phantomContCdf_def, phantomContExp, dite_eq_right hv_inf, rpow_zero]
    rw [hconst]; exact continuous_const

/-- For a monotone sequence `v` with infinitely many distinct values and `γ ∈ (0, 1)`,
`phantomContCdf v γ` is a cumulative distribution function (`IsCdf`). -/
theorem isCdf_phantomContCdf {v : ℕ → ℝ} (hv : Monotone v)
    (hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IsCdf (phantomContCdf v γ) := by
  obtain ⟨hanti, _, hbot, htop, _, _, _⟩ := phantomContExp_props hv hv_inf
  refine ⟨fun _ _ hxy ↦ rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le (hanti hxy),
    fun _ ↦ (continuous_phantomContCdf hv hγ).continuousWithinAt, ?_, ?_⟩
  · refine ((tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (Real.log_neg hγ.1 hγ.2))).congr fun y ↦ ?_).comp hbot
    dsimp only [Function.comp_apply, id_eq]; rw [rpow_def_of_pos hγ.1]
  · have h1 := ((continuous_rpow_const_left hγ.1).tendsto 0).comp htop
    rwa [rpow_zero] at h1

/-- Whenever `phantomDiscontCdf v γ` is O'Brien regular (for monotone `v` and `γ ∈ (0, 1)`), the
continuous construction `phantomContCdf v γ` is a continuous CDF strictly tail-equivalent to
`phantomDiscontCdf v γ`. -/
theorem isStrictlyTailEquivalent_phantomDiscontCdf_phantomContCdf {v : ℕ → ℝ} (hv : Monotone v)
    {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) (hreg : IsOBrienRegular (phantomDiscontCdf v γ)) :
    IsCdf (phantomContCdf v γ) ∧
      IsStrictlyTailEquivalent (phantomDiscontCdf v γ) (phantomContCdf v γ) := by
  obtain ⟨hGtCdf, hGtEnd, hGtJump⟩ := isOBrienRegular_iff.mp hreg
  have hv_inf : ∀ n : ℕ, ∃ m > n, v n < v m := fun n ↦ by
    by_contra! hle
    have hG1 : phantomDiscontCdf v γ (v (max 1 n)) = 1 :=
      phantomDiscontCdf_of_forall_le γ fun m _ ↦ by
        by_cases hmn : m ≤ n
        · exact hv (hmn.trans (le_max_right 1 n))
        · exact (hle m (lt_of_not_ge hmn)).trans (hv (le_max_right 1 n))
    have hlt1 (x : ℝ) (hx : x < v (max 1 n)) :
        phantomDiscontCdf v γ x ≤ γ ^ (((max 1 n : ℕ) : ℝ)⁻¹) := by
      rw [phantomDiscontCdf_def, ite_eq_right (fun h ↦ hx.not_ge (h (max 1 n) (le_max_left 1 n)))]
      split_ifs with hex
      · obtain ⟨m₀, hm₀, hvm₀⟩ := hex
        refine csSup_le ⟨γ ^ ((m₀ : ℝ)⁻¹), m₀, hm₀, hvm₀, rfl⟩ ?_
        rintro _ ⟨m, hm, hvm, rfl⟩
        have hmk : m ≤ max 1 n := by
          by_contra! hgt
          have hveq : v m = v (max 1 n) := le_antisymm
            ((hle m (lt_of_le_of_lt (le_max_right 1 n) hgt)).trans (hv (le_max_right 1 n)))
            (hv hgt.le)
          exact hx.not_ge (hveq ▸ hvm)
        exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le
          (inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmk))
      · exact rpow_nonneg hγ.1.le _
    have hend_le : cdfRightEndpoint (phantomDiscontCdf v γ) ≤ (v (max 1 n) : EReal) :=
      hGtCdf.cdfRightEndpoint_le_coe_iff.mpr hG1
    lift cdfRightEndpoint (phantomDiscontCdf v γ) to ℝ using
      ⟨(hend_le.trans_lt (EReal.coe_lt_top _)).ne, hGtCdf.bot_lt_cdfRightEndpoint.ne'⟩ with x₀ hx₀
    have hleft1 := (hGtCdf.tendsto_one_cdfRightEndpointLeftFilter_iff.mp hGtEnd) x₀ hx₀.symm
    have hleft_le : cdfLeftLim (phantomDiscontCdf v γ) x₀ ≤ γ ^ (((max 1 n : ℕ) : ℝ)⁻¹) :=
      le_of_tendsto (hGtCdf.tendsto_cdfLeftLim x₀) (eventually_nhdsWithin_of_forall fun x hx ↦
        hlt1 x (lt_of_lt_of_le hx (EReal.coe_le_coe_iff.mp hend_le)))
    linarith [rpow_lt_one hγ.1.le hγ.2 (inv_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < max 1 n)))]
  have hC : IsCdf (phantomContCdf v γ) := isCdf_phantomContCdf hv hv_inf hγ
  refine ⟨hC, ((isStrictlyTailEquivalent_iff_tendsto_sSup_abs_pow_sub hreg hC).mpr ?_).2⟩
  let p := plateauIdx v hv_inf
  let d (k : ℕ) : ℝ := phantomDiscontCdf v γ (v (p k))
  obtain ⟨_, _, _, _, hleft, hseg, hright⟩ := phantomContExp_props hv hv_inf
  have hp_sm := strictMono_plateauIdx hv hv_inf
  have hvp_sm := strictMono_v_plateauIdx hv hv_inf
  have hp_pos (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.mpr
    (lt_of_lt_of_le zero_lt_one (plateauIdx_ge_one hv hv_inf k))
  have hd_val (k : ℕ) : d k = γ ^ (((p k : ℕ) : ℝ)⁻¹) :=
    phantomDiscontCdf_plateauIdx hv hv_inf hγ k le_rfl (hvp_sm (Nat.lt_succ_self k))
  have hd_lt1 (k : ℕ) : d k < 1 := by
    rw [hd_val k]; exact rpow_lt_one hγ.1.le hγ.2 (inv_pos.mpr (hp_pos k))
  have hd_left (k : ℕ) : cdfLeftLim (phantomDiscontCdf v γ) (v (p (k + 1))) = d k :=
    tendsto_nhds_unique (hGtCdf.tendsto_cdfLeftLim (v (p (k + 1))))
      (tendsto_const_nhds.congr' (Filter.eventually_of_mem
        (Ioo_mem_nhdsLT (hvp_sm (Nat.lt_succ_self k))) fun y hy ↦
          (hd_val k).trans (phantomDiscontCdf_plateauIdx hv hv_inf hγ k hy.1.le hy.2).symm))
  have hvp_filt :
      Tendsto (fun k : ℕ ↦ v (p k)) atTop (cdfRightEndpointLeftFilter (phantomDiscontCdf v γ)) :=
    hGtCdf.tendsto_cdfRightEndpointLeftFilter_of_tendsto_apply
      (((tendsto_rpow_inv_nat_one hγ.1).comp hp_sm.tendsto_atTop).congr fun k ↦ (hd_val k).symm)
      (Eventually.of_forall hd_lt1)
  have hratio : Tendsto (fun k : ℕ ↦ (1 - d k) / (1 - d (k + 1))) atTop (𝓝 1) :=
    ((hGtJump.comp hvp_filt).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [hd_left k]
  rw [tendsto_sSup_abs_pow_sub_iff hGtCdf hC]; intro ε hε
  let C : ℝ := max 1 (Real.log (2 / ε) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hratio.eventually
    (Iio_mem_nhds (lt_add_of_pos_right 1 (div_pos (half_pos hε) hC_pos))))
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (hGtCdf.nonneg (v (p K)))
      (hd_lt1 K)).eventually (Iio_mem_nhds hε), eventually_ge_atTop 1] with n hnK hn1 x
  by_cases hx0 : x < v (p 0)
  · have hGt0 : phantomDiscontCdf v γ x = 0 :=
      phantomDiscontCdf_of_lt hv γ ((plateauIdx_spec hv hv_inf).1.2.1.symm ▸ hx0)
    have hGx_le : phantomContCdf v γ x ≤ d 0 := by
      rw [phantomContCdf_def, hd_val 0]
      exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le (hleft x hx0).le
    rw [hGt0, zero_pow (by omega), zero_sub, abs_neg, abs_of_nonneg (pow_nonneg (hC.nonneg x) n)]
    exact (pow_le_pow_left₀ (hC.nonneg x) (hGx_le.trans
      (hGtCdf.monotone (hvp_sm.monotone (Nat.zero_le K)))) n).trans_lt hnK
  · by_cases hall : ∀ k : ℕ, v (p k) ≤ x
    · have hGt1 : phantomDiscontCdf v γ x = 1 := phantomDiscontCdf_of_forall_le γ fun m _ ↦
        let ⟨k, hk⟩ := (hp_sm.tendsto_atTop.eventually (eventually_ge_atTop m)).exists
        (hv hk).trans (hall k)
      have hG1 : phantomContCdf v γ x = 1 := by rw [phantomContCdf_def, hright x hall, rpow_zero]
      simpa only [hGt1, hG1, one_pow, sub_self, abs_zero] using hε
    · obtain ⟨k, hk_lo, hk_hi⟩ := exists_plateau_interval hv_inf (le_of_not_gt hx0) hall
      have hGtx : phantomDiscontCdf v γ x = d k :=
        (phantomDiscontCdf_plateauIdx hv hv_inf hγ k hk_lo hk_hi).trans (hd_val k).symm
      have hGx_ge : d k ≤ phantomContCdf v γ x := by
        rw [phantomContCdf_def, hd_val k]
        exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le (hseg k x hk_lo hk_hi).2
      have hGx_le : phantomContCdf v γ x ≤ d (k + 1) := by
        rw [phantomContCdf_def, hd_val (k + 1)]
        exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le (hseg k x hk_lo hk_hi).1.le
      have hdiff_le : |phantomDiscontCdf v γ x ^ n - phantomContCdf v γ x ^ n| ≤
          d (k + 1) ^ n - d k ^ n := by
        rw [hGtx, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hGtCdf.nonneg _) hGx_ge n))]
        linarith [pow_le_pow_left₀ (hC.nonneg x) hGx_le n]
      refine hdiff_le.trans_lt ?_
      by_cases hkK : k + 1 ≤ K
      · linarith [pow_le_pow_left₀ (hGtCdf.nonneg _) (hGtCdf.monotone (hvp_sm.monotone hkK)) n,
          pow_nonneg (hGtCdf.nonneg (v (p k))) n]
      · by_cases hbig : C ≤ (n : ℝ) * (1 - d (k + 1))
        · have hle_exp : d (k + 1) ^ n ≤ exp (-C) := by
            have h0 : d (k + 1) ≤ exp (-(1 - d (k + 1))) := by
              linarith [add_one_le_exp (-(1 - d (k + 1)))]
            have h1 := pow_le_pow_left₀ (hGtCdf.nonneg _) h0 n
            rw [← exp_natCast_mul] at h1; exact h1.trans (exp_le_exp.mpr (by linarith))
          have hexp_lt : exp (-C) < ε := by
            have h1 := exp_le_exp.mpr (neg_le_neg (le_max_right 1 (Real.log (2 / ε) + 1)))
            rw [neg_add, exp_add, exp_neg (Real.log (2 / ε)), exp_log (div_pos two_pos hε),
              inv_div] at h1
            nlinarith [exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
          linarith [pow_nonneg (hGtCdf.nonneg (v (p k))) n]
        · push Not at hbig
          have hpow := pow_sub_pow_le_mul_of_mem_Icc (hGtCdf.nonneg _) (hGtCdf.le_one _)
            (hGtCdf.monotone (hvp_sm (Nat.lt_succ_self k)).le) n
          have h1pos : 0 < 1 - d (k + 1) := sub_pos.mpr (hd_lt1 (k + 1))
          have hgap : (d (k + 1) - d k) / (1 - d (k + 1)) < ε / 2 / C := by
            have heq : (1 - d k) / (1 - d (k + 1)) - 1 = (d (k + 1) - d k) / (1 - d (k + 1)) := by
              field_simp [h1pos.ne']; ring
            linarith [hK k (by omega)]
          have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ h1pos).mp hgap)
            (Nat.cast_pos.mpr (by omega : 0 < n))
          have h4 := mul_lt_mul_of_pos_left hbig (by positivity : 0 < ε / 2 / C)
          rw [div_mul_cancel₀ _ hC_pos.ne'] at h4
          linarith [show (n : ℝ) * ((ε / 2 / C) * (1 - d (k + 1))) =
            (ε / 2 / C) * ((n : ℝ) * (1 - d (k + 1))) by ring]

end CondBAndConstructions

/-! ### 4. Five-Way Characterization of Phantom Distribution Existence -/

section Characterization

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem exists_monotone_of_dense_power_tendsto {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → ℝ} {γ : ℝ} {S : Set ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hS : ∀ a b : ℝ, 0 < a → a < b → ∃ t ∈ S, a < t ∧ t < b)
    (hlim : ∀ t ∈ S ∩ Ioi (0 : ℝ),
      Tendsto (fun n : ℕ ↦ prefixMaxProb X P ⌊(n : ℝ) * t⌋₊ (v n)) atTop (𝓝 (γ ^ t))) :
    ∃ w : ℕ → ℝ, Monotone w ∧ ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ ↦ prefixMaxProb X P ⌊(n : ℝ) * t⌋₊ (w n)) atTop (𝓝 (γ ^ t)) := by
  have hall_v (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n : ℕ ↦ prefixMaxProb X P ⌊(n : ℝ) * t⌋₊ (v n)) atTop (𝓝 (γ ^ t)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
      ((continuous_rpow_const_left hγ.1).continuousAt (x := t)) (ε / 2) (half_pos hε)
    obtain ⟨s₁, hs₁S, hs₁_lo, hs₁_hi⟩ := hS (max (t / 2) (t - δ)) t
      (lt_of_lt_of_le (half_pos ht) (le_max_left _ _)) (max_lt (half_lt_self ht) (sub_lt_self t hδ))
    obtain ⟨s₂, hs₂S, hs₂_lo, hs₂_hi⟩ := hS t (t + δ) ht (lt_add_of_pos_right t hδ)
    have hdist₁ : |γ ^ s₁ - γ ^ t| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_ball (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (t / 2) (t - δ)], by linarith⟩)
    have hdist₂ : |γ ^ s₂ - γ ^ t| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ_ball (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hs₁_pos : 0 < s₁ := (lt_of_lt_of_le (half_pos ht) (le_max_left _ _)).trans hs₁_lo
    filter_upwards [Metric.tendsto_nhds.mp (hlim s₁ ⟨hs₁S, hs₁_pos⟩) (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp (hlim s₂ ⟨hs₂S, ht.trans hs₂_lo⟩) (ε / 2) (half_pos hε)] with n hn₁ hn₂
    rw [Real.dist_eq] at hn₁ hn₂ ⊢
    have hp_hi := prefixMaxProb_antitone_nat X P (v n)
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hs₁_hi.le (Nat.cast_nonneg n)))
    have hp_lo := prefixMaxProb_antitone_nat X P (v n)
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hs₂_lo.le (Nat.cast_nonneg n)))
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hn₂).1, (abs_lt.mp hdist₂).1],
      by linarith [(abs_lt.mp hn₁).2, (abs_lt.mp hdist₁).2]⟩
  have h1_v : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ) := by
    have h := hall_v 1 one_pos; rw [rpow_one] at h; exact h.congr fun n ↦ by simp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (h1_v.eventually (Iio_mem_nhds (by linarith [hγ.2] : γ < (1 + γ) / 2)))
  have hev_gt (k : ℕ) (hk : N₀ ≤ k) : ∀ᶠ n : ℕ in atTop, v k < v n := by
    have hk_lt1 : prefixMaxProb X P k (v k) < 1 := (hN₀ k hk).trans (by linarith [hγ.2])
    have hpow0 : Tendsto (fun t : ℝ ↦ γ ^ t) (𝓝[>] 0) (𝓝 1) := by
      simpa only [rpow_zero] using
        ((continuous_rpow_const_left hγ.1).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨t₀, ht₀, ht₀_pos⟩ := ((hpow0.eventually (Ioi_mem_nhds hk_lt1)).and
      self_mem_nhdsWithin).exists
    filter_upwards [(hall_v t₀ ht₀_pos).eventually (Ioi_mem_nhds ht₀),
      eventually_ge_atTop (⌈(k : ℝ) / t₀⌉₊ + 1)] with n hn hnk
    have hkt : k ≤ ⌊(n : ℝ) * t₀⌋₊ := Nat.le_floor ((div_le_iff₀ ht₀_pos).mp ((Nat.le_ceil _).trans
      (by linarith [show (⌈(k : ℝ) / t₀⌉₊ : ℝ) + 1 ≤ n by exact_mod_cast hnk])))
    by_contra! hle
    linarith [(prefixMaxProb_mono X P ⌊(n : ℝ) * t₀⌋₊ hle).trans
      (prefixMaxProb_antitone_nat X P (v k) hkt)]
  let w : ℕ → ℝ := fun n ↦ (Finset.Icc N₀ (max N₀ n)).sup'
    ⟨N₀, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩ v
  have hw_mono : Monotone w := fun _ _ hmn ↦ Finset.sup'_le _ _ fun _ hi ↦
    Finset.le_sup' (f := v) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,
      (Finset.mem_Icc.mp hi).2.trans (max_le_max_left N₀ hmn)⟩)
  refine ⟨w, hw_mono, fun t ht ↦ ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hall_v t ht) ε hε)
  filter_upwards [eventually_ge_atTop (max N₀ N₁), (eventually_all_finset (Finset.Icc N₀
      (max N₀ N₁))).mpr fun k hk ↦ hev_gt k (Finset.mem_Icc.mp hk).1] with n hn hgt
  have hn_ge0 : N₀ ≤ n := (le_max_left N₀ N₁).trans hn
  have hvn_le : v n ≤ w n :=
    Finset.le_sup' (f := v) (Finset.mem_Icc.mpr ⟨hn_ge0, le_max_right N₀ n⟩)
  obtain ⟨k, hk_mem, hwk⟩ :=
    Finset.exists_mem_eq_sup' ⟨N₀, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left N₀ n⟩⟩ v
  have hk_b := Finset.mem_Icc.mp hk_mem
  have hk_le : k ≤ n := max_eq_right hn_ge0 ▸ hk_b.2
  have hk_ge1 : N₁ ≤ k := by
    by_contra! hlt
    exact (hgt k (Finset.mem_Icc.mpr ⟨hk_b.1, hlt.le.trans (le_max_right N₀ N₁)⟩)).not_ge
      (hwk ▸ hvn_le)
  have h1 := hN₁ n ((le_max_right N₀ N₁).trans hn); have h2 := hN₁ k hk_ge1
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hlo := prefixMaxProb_mono X P ⌊(n : ℝ) * t⌋₊ hvn_le
  have hhi : prefixMaxProb X P ⌊(n : ℝ) * t⌋₊ (w n) ≤ prefixMaxProb X P ⌊(k : ℝ) * t⌋₊ (v k) :=
    hwk ▸ prefixMaxProb_antitone_nat X P (v k)
      (Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) ht.le))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- **Five-way characterization of phantom distribution function existence** (O'Brien 1987,
Jakubowski 1991, 1993, Doukhan–Jakubowski–Lang 2015): for a sequence `X : ℕ → Ω → ℝ` on a
probability space `(Ω, P)`, the following are equivalent:
1. `X` admits a continuous phantom distribution function;
2. `X` admits an O'Brien-regular phantom distribution function;
3. there exist `v : ℕ → ℝ` and `γ ∈ (0, 1)` with `prefixMaxProb X P n (v n) → γ` and
   `SatisfiesCondBInfty X P v`;
4. there exist `v : ℕ → ℝ` and `γ ∈ (0, 1)` with `prefixMaxProb X P n (v n) → γ` and
   `∀ T > 0, SatisfiesCondBT X P v T`;
5. there exist `v : ℕ → ℝ`, `γ ∈ (0, 1)`, and a subset `S ⊆ ℝ` dense in `(0, ∞)` such that
   `prefixMaxProb X P ⌊n * t⌋₊ (v n) → γ ^ t` for all `t ∈ S ∩ (0, ∞)`. -/
theorem tfae_exists_hasPhantomCdf {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    List.TFAE [
      ∃ G : ℝ → ℝ, Continuous G ∧ HasPhantomCdf X P G,
      ∃ G : ℝ → ℝ, IsOBrienRegular G ∧ HasPhantomCdf X P G,
      ∃ (v : ℕ → ℝ) (γ : ℝ), γ ∈ Ioo (0 : ℝ) 1 ∧
        Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ) ∧
        SatisfiesCondBInfty X P v,
      ∃ (v : ℕ → ℝ) (γ : ℝ), γ ∈ Ioo (0 : ℝ) 1 ∧
        Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ) ∧
        ∀ T > 0, SatisfiesCondBT X P v T,
      ∃ (v : ℕ → ℝ) (γ : ℝ) (S : Set ℝ), γ ∈ Ioo (0 : ℝ) 1 ∧
        (∀ a b : ℝ, 0 < a → a < b → ∃ t ∈ S, a < t ∧ t < b) ∧
        ∀ t ∈ S ∩ Ioi (0 : ℝ),
          Tendsto (fun n : ℕ ↦ prefixMaxProb X P ⌊(n : ℝ) * t⌋₊ (v n)) atTop (𝓝 (γ ^ t))] := by
  tfae_have 1 → 2
  | ⟨G, hcont, hph⟩ => ⟨G, isOBrienRegular_of_continuous hph.1 hcont, hph⟩
  tfae_have 2 → 3
  | ⟨G, hGreg, hph⟩ => by
    have hGc := (isOBrienRegular_iff.mp hGreg).1
    obtain ⟨v, _, hvG⟩ := (isOBrienRegular_iff_forall_exists_monotone_tendsto_pow hGc).mp hGreg
      (1 / 2) ⟨by norm_num, by norm_num⟩
    have hsup := (hasPhantomCdf_iff_tendsto_sSup_abs_sub.mp hph).2
    refine ⟨v, 1 / 2, ⟨by norm_num, by norm_num⟩,
      by simpa only [zero_add, sub_add_cancel] using (hph.2 v).add hvG, fun ε hε ↦ ?_⟩
    let φ (m n : ℕ) : ℝ := prefixMaxProb X P m (v n)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsup (ε / 4) (by positivity))
    have hexp_half : exp (-(-Real.log (1 / 2))) = (1 / 2 : ℝ) := by
      rw [neg_neg, exp_log (by norm_num)]
    have hG1 : Tendsto (fun n : ℕ ↦ G (v n)) atTop (𝓝 1) :=
      tendsto_one_of_tendsto_mul_one_sub ((tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
        (Eventually.of_forall fun n ↦ hGc.mem_Icc (v n))).mp (hexp_half.symm ▸ hvG))
    have hM_prob (m : ℕ) : Tendsto (fun n : ℕ ↦ φ m n) atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]; intro δ hδ
      obtain ⟨M', hM'_ge, hM'_sup⟩ := ((eventually_ge_atTop m).and
        (Metric.tendsto_nhds.mp hsup (δ / 2) (half_pos hδ))).exists
      have hGM' : Tendsto (fun n : ℕ ↦ (G (v n)) ^ M') atTop (𝓝 1) := by simpa using hG1.pow M'
      filter_upwards [hGM'.eventually (Ioi_mem_nhds (sub_lt_self 1 (half_pos hδ)))] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
        (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hGc M') ⟨0, rfl⟩))] at hM'_sup
      have hcl := (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hGc M') ⟨v n, rfl⟩).trans_lt
        hM'_sup
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (prefixMaxProb_le_one X P m (v n)))]
      linarith [(abs_lt.mp hcl).1, prefixMaxProb_antitone_nat X P (v n) hM'_ge]
    have hfin : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Finset.range (M + 1), |φ m n - (G (v n)) ^ m| < ε / 4 :=
      (eventually_all_finset (Finset.range (M + 1))).mpr fun m _ ↦ by
        have hGm : Tendsto (fun n : ℕ ↦ (G (v n)) ^ m) atTop (𝓝 1) := by simpa using hG1.pow m
        have hsub := (hM_prob m).sub hGm; rw [sub_self] at hsub
        exact (Metric.tendsto_nhds.mp hsub (ε / 4) (by positivity)).mono fun _ h ↦
          by simpa only [Real.dist_eq, sub_zero] using h
    filter_upwards [hfin] with n hsm p q
    have herr (k : ℕ) : |φ k n - (G (v n)) ^ k| < ε / 4 := by
      by_cases hk : k ≤ M
      · exact hsm k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      · have h1 := hM k (le_of_not_ge hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans
          (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hGc k) ⟨0, rfl⟩))] at h1
        exact (le_csSup (bddAbove_range_abs_prefixMaxProb_sub hGc k) ⟨v n, rfl⟩).trans_lt h1
    have hid : φ (p + q) n - φ p n * φ q n = (φ (p + q) n - (G (v n)) ^ (p + q)) +
        (((G (v n)) ^ p - φ p n) * (G (v n)) ^ q + φ p n * ((G (v n)) ^ q - φ q n)) := by
      rw [pow_add]; ring
    change |φ (p + q) n - φ p n * φ q n| < ε; rw [hid]
    refine (abs_add_le _ _).trans_lt ((add_le_add le_rfl (abs_add_le _ _)).trans_lt ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (hGc.nonneg _) q),
      abs_of_nonneg (prefixMaxProb_nonneg X P p (v n))]
    have h1 := herr (p + q); have h2 := herr p; have h3 := herr q; rw [abs_sub_comm] at h2 h3
    nlinarith [pow_nonneg (hGc.nonneg (v n)) q,
      pow_le_one₀ (n := q) (hGc.nonneg (v n)) (hGc.le_one (v n)),
      prefixMaxProb_nonneg X P p (v n), prefixMaxProb_le_one X P p (v n),
      abs_nonneg (G (v n) ^ p - φ p n), abs_nonneg (G (v n) ^ q - φ q n)]
  tfae_have 3 → 4
  | ⟨v, γ, hγ, hlim, hB⟩ => ⟨v, γ, hγ, hlim, fun T _ ↦ hB.satisfiesCondBT T⟩
  tfae_have 4 → 5
  | ⟨v, γ, hγ, hlim, hBT⟩ => by
    have hB := satisfiesCondBInfty_of_forall_satisfiesCondBT hγ hlim hBT
    refine ⟨v, γ, {t : ℝ | ∃ p q : ℕ, 1 ≤ q ∧ t = (p : ℝ) / q}, hγ, fun a b ha hab ↦ ?_, ?_⟩
    · let q : ℕ := max 1 (⌈1 / (b - a)⌉₊ + 1)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by positivity)
      have hq_lt : 1 / (q : ℝ) < b - a := by
        have hc : 1 / (b - a) < q := (Nat.le_ceil _).trans_lt
          (by linarith [show (⌈1 / (b - a)⌉₊ : ℝ) + 1 ≤ q by exact_mod_cast le_max_right 1 _])
        rw [div_lt_iff₀ hq_pos]; nlinarith [(div_lt_iff₀ (sub_pos.mpr hab)).mp hc]
      let p : ℕ := ⌊a * (q : ℝ)⌋₊ + 1
      refine ⟨(p : ℝ) / q, ⟨p, q, le_max_left _ _, rfl⟩,
        (lt_div_iff₀ hq_pos).mpr (by dsimp [p]; push_cast; exact Nat.lt_floor_add_one _),
        (div_lt_iff₀ hq_pos).mpr (by
          dsimp [p]; push_cast
          linarith [Nat.floor_le (by positivity : 0 ≤ a * q), (div_lt_iff₀ hq_pos).mp hq_lt])⟩
    · rintro _ ⟨⟨p, q, hq, rfl⟩, _⟩
      let φ (m n : ℕ) : ℝ := prefixMaxProb X P m (v n)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hpow_iter (k : ℕ) (a : ℕ → ℕ) :
          Tendsto (fun n ↦ φ (k * a n) n - (φ (a n) n) ^ k) atTop (𝓝 0) := by
        induction k with
        | zero => simp [φ]
        | succ k ih =>
          rw [Metric.tendsto_nhds]; intro ε hε
          filter_upwards [hB (ε / 2) (half_pos hε),
            Metric.tendsto_nhds.mp ih (ε / 2) (half_pos hε)] with n hBn hih
          rw [Real.dist_eq, sub_zero] at hih ⊢
          rw [show φ ((k + 1) * a n) n - (φ (a n) n) ^ (k + 1) =
            (φ (k * a n + a n) n - φ (k * a n) n * φ (a n) n) +
            (φ (k * a n) n - (φ (a n) n) ^ k) * φ (a n) n by rw [Nat.succ_mul, pow_succ]; ring]
          refine (abs_add_le _ _).trans_lt ?_
          rw [abs_mul, abs_of_nonneg (prefixMaxProb_nonneg X P (a n) (v n))]
          nlinarith [hBn (k * a n) (a n), prefixMaxProb_nonneg X P (a n) (v n),
            prefixMaxProb_le_one X P (a n) (v n), abs_nonneg (φ (k * a n) n - (φ (a n) n) ^ k)]
      have hfixed (c : ℕ) : Tendsto (fun n ↦ φ c n) atTop (𝓝 1) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop 1).and
          ((tendsto_rpow_inv_nat_one (half_pos hγ.1)).eventually
            (Ioi_mem_nhds (sub_lt_self 1 hε)))).exists
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        filter_upwards [eventually_ge_atTop (m * c),
          hlim.eventually (Ioi_mem_nhds (by linarith [hγ.1] : 3 * γ / 4 < γ)),
          Metric.tendsto_nhds.mp (hpow_iter m (fun _ ↦ c)) (γ / 4)
            (div_pos hγ.1 (by norm_num))] with n hn hln hit
        rw [Real.dist_eq, sub_zero] at hit
        have h1 := rpow_le_rpow (half_pos hγ.1).le (show γ / 2 ≤ (φ c n) ^ m by
          linarith [(abs_lt.mp hit).2, prefixMaxProb_antitone_nat X P (v n) hn])
          (inv_pos.mpr hm_pos).le
        rw [← rpow_natCast _ m, ← rpow_mul (prefixMaxProb_nonneg X P c (v n)),
          mul_inv_cancel₀ hm_pos.ne', rpow_one] at h1
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (prefixMaxProb_le_one X P c (v n)))]
        linarith
      have hshift (a : ℕ → ℕ) (c : ℕ) :
          Tendsto (fun n ↦ φ (a n) n - φ (a n + c) n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ φ (a n + c) n - φ (a n) n * φ c n) atTop (𝓝 0) :=
          Metric.tendsto_nhds.mpr fun ε hε ↦ (hB ε hε).mono fun _ hn ↦
            by rw [Real.dist_eq, sub_zero]; exact hn _ _
        have hsub0 : Tendsto (fun n ↦ 1 - φ c n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hfixed c)
        have h2 : Tendsto (fun n ↦ φ (a n) n * (1 - φ c n)) atTop (𝓝 0) :=
          squeeze_zero_norm' (Eventually.of_forall fun n ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (prefixMaxProb_nonneg X P (a n) (v n))
              (sub_nonneg.mpr (prefixMaxProb_le_one X P c (v n))))]
            exact mul_le_of_le_one_left (sub_nonneg.mpr (prefixMaxProb_le_one X P c (v n)))
              (prefixMaxProb_le_one X P (a n) (v n))) hsub0
        have h3 := h2.sub h1; rw [sub_zero] at h3; exact h3.congr fun n ↦ by ring
      have hrem : Tendsto (fun n ↦ φ (q * (n / q)) n) atTop (𝓝 γ) := by
        have hd : Tendsto (fun n ↦ φ (q * (n / q)) n - φ n n) atTop (𝓝 0) :=
          squeeze_zero (fun n ↦ sub_nonneg.mpr
            (prefixMaxProb_antitone_nat X P (v n) (Nat.mul_div_le n q)))
            (fun n ↦ by
              have hge : n ≤ q * (n / q) + q := by
                have := Nat.div_add_mod n q; have := Nat.mod_lt n (by omega : 0 < q); omega
              linarith [prefixMaxProb_antitone_nat X P (v n) hge])
            (hshift (fun n ↦ q * (n / q)) q)
        simpa only [φ, zero_add, sub_add_cancel] using hd.add hlim
      have hstep1 : Tendsto (fun n ↦ φ (n / q) n) atTop (𝓝 (γ ^ ((q : ℝ)⁻¹))) := by
        have hpq : Tendsto (fun n ↦ (φ (n / q) n) ^ q) atTop (𝓝 γ) := by
          have hadd := hrem.sub (hpow_iter q (fun n ↦ n / q)); rw [sub_zero] at hadd
          exact hadd.congr fun n ↦ by ring
        refine (((continuous_id.rpow_const fun _ ↦ Or.inr (inv_pos.mpr hq_pos).le).tendsto
          γ).comp hpq).congr fun n ↦ ?_
        dsimp only [Function.comp_apply, id_eq]
        rw [← rpow_natCast _ q, ← rpow_mul (prefixMaxProb_nonneg X P (n / q) (v n)),
          mul_inv_cancel₀ hq_pos.ne', rpow_one]
      have hpow_p : Tendsto (fun n ↦ φ (p * (n / q)) n) atTop (𝓝 (γ ^ ((p : ℝ) / q))) := by
        have hp_lim := hstep1.pow p
        rw [← rpow_natCast _ p, ← rpow_mul hγ.1.le, mul_comm, ← div_eq_mul_inv] at hp_lim
        simpa only [zero_add, sub_add_cancel] using (hpow_iter p (fun n ↦ n / q)).add hp_lim
      have hfl_diff :
          Tendsto (fun n ↦ φ (p * (n / q)) n - φ ⌊(n : ℝ) * ((p : ℝ) / q)⌋₊ n) atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ sub_nonneg.mpr (prefixMaxProb_antitone_nat X P (v n) (Nat.le_floor
          (by rw [← mul_div_assoc, le_div_iff₀ hq_pos]
              exact_mod_cast (show p * (n / q) * q ≤ n * p by nlinarith [Nat.mul_div_le n q])))))
          (fun n ↦ by
            have hle : ⌊(n : ℝ) * ((p : ℝ) / q)⌋₊ ≤ p * (n / q) + p := Nat.floor_le_of_le (by
              rw [← mul_div_assoc, div_le_iff₀ hq_pos]
              have := Nat.div_add_mod n q; have := Nat.mod_lt n (by omega : 0 < q)
              exact_mod_cast (show n * p ≤ (p * (n / q) + p) * q by nlinarith))
            linarith [prefixMaxProb_antitone_nat X P (v n) hle]) (hshift (fun n ↦ p * (n / q)) p)
      simpa only [sub_zero, sub_sub_cancel] using hpow_p.sub hfl_diff
  tfae_have 5 → 1
  | ⟨v, γ, S, hγ, hS, hlim⟩ => by
    obtain ⟨w, hw_mono, hw_lim⟩ := exists_monotone_of_dense_power_tendsto hγ hS hlim
    have hGt_cdf := isCdf_phantomDiscontCdf hw_mono hγ
    have h1_w : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (w n)) atTop (𝓝 γ) := by
      have h := hw_lim 1 one_pos; rw [rpow_one] at h; exact h.congr fun n ↦ by simp
    have hw_lt (s : ℝ) (hs : 1 < s) : ∀ᶠ n : ℕ in atTop, w n < w ⌊(n : ℝ) * s⌋₊ := by
      have hs_pos : 0 < s := zero_lt_one.trans hs
      have hgap : γ ^ s < γ := by
        simpa only [rpow_one] using rpow_lt_rpow_of_exponent_gt hγ.1 hγ.2 hs
      have h1_sub := h1_w.comp
        (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs_pos))
      filter_upwards [(hw_lim s hs_pos).eventually
          (Iio_mem_nhds (by linarith : γ ^ s < (γ + γ ^ s) / 2)),
        h1_sub.eventually (Ioi_mem_nhds (by linarith : (γ + γ ^ s) / 2 < γ))] with n hlo hhi
      dsimp only [Function.comp_apply] at hhi
      by_contra! hle; linarith [prefixMaxProb_mono X P ⌊(n : ℝ) * s⌋₊ hle]
    have hGt_pow (t : ℝ) (ht : 0 < t) :
        Tendsto (fun n : ℕ ↦ (phantomDiscontCdf w γ (w n)) ^ ⌊(n : ℝ) * t⌋₊) atTop (𝓝 (γ ^ t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
        ((continuous_rpow_const_left hγ.1).continuousAt (x := t)) ε hε
      let r : ℝ := min (1 / 2) (δ / (2 * t + 2))
      have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hδ (by positivity))
      have hr_le : r * (2 * t + 2) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hdist_lo : |γ ^ (t / (1 + 2 * r)) - γ ^ t| < ε := by
        have hden : 0 < 1 + 2 * r := by linarith
        have hd : |t / (1 + 2 * r) - t| < δ := by
          rw [show t / (1 + 2 * r) - t = -(2 * r * t) / (1 + 2 * r) by field_simp [hden.ne']; ring,
            abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos hden, div_lt_iff₀ hden]
          nlinarith
        simpa only [Real.dist_eq] using hδ_ball (by simpa only [Real.dist_eq] using hd)
      have hdist_hi : |γ ^ (t * (1 + r)) - γ ^ t| < ε := by
        simpa only [Real.dist_eq] using hδ_ball (by
          rw [Real.dist_eq, show t * (1 + r) - t = r * t by ring, abs_of_pos (mul_pos hr_pos ht)]
          nlinarith)
      filter_upwards [hw_lt (1 + r) (by linarith),
        eventually_ge_atTop (max 2 (⌈1 / r⌉₊ + ⌈2 / (t * r)⌉₊ + 1))] with n hwn hn_ge
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hfl_s1 : 1 ≤ ⌊(n : ℝ) * (1 + r)⌋₊ :=
        Nat.le_floor (by push_cast; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])
      have hdef : phantomDiscontCdf w γ (w n) =
          sSup {y : ℝ | ∃ m : ℕ, 1 ≤ m ∧ w m ≤ w n ∧ y = γ ^ ((m : ℝ)⁻¹)} := by
        rw [phantomDiscontCdf_def, ite_eq_right (fun h ↦ hwn.not_ge (h _ hfl_s1)),
          ite_eq_left ⟨n, hn1, le_rfl⟩]
      have hwn_ge : γ ^ ((n : ℝ)⁻¹) ≤ phantomDiscontCdf w γ (w n) := hdef ▸ le_csSup
        ⟨1, by rintro _ ⟨m, _, _, rfl⟩; exact rpow_le_one hγ.1.le hγ.2.le (by positivity)⟩
        ⟨n, hn1, le_rfl, rfl⟩
      have hwn_le : phantomDiscontCdf w γ (w n) ≤ γ ^ (((⌊(n : ℝ) * (1 + r)⌋₊ : ℕ) : ℝ)⁻¹) := by
        rw [hdef]; refine csSup_le ⟨γ ^ ((n : ℝ)⁻¹), n, hn1, le_rfl, rfl⟩ ?_
        rintro _ ⟨m, hm1, hwm, rfl⟩
        have hmlt : m ≤ ⌊(n : ℝ) * (1 + r)⌋₊ :=
          le_of_not_gt fun hgt ↦ hwn.not_ge ((hw_mono hgt.le).trans hwm)
        exact rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le
          (inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmlt))
      have hpow_lo : γ ^ (t * (1 + r)) ≤ (phantomDiscontCdf w γ (w n)) ^ ⌊(n : ℝ) * t⌋₊ := by
        have h1 := pow_le_pow_left₀ (rpow_nonneg hγ.1.le _) hwn_ge ⌊(n : ℝ) * t⌋₊
        rw [← rpow_natCast (γ ^ _) ⌊(n : ℝ) * t⌋₊, ← rpow_mul hγ.1.le] at h1
        exact (rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le (by
          rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
          nlinarith [Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * t)])).trans h1
      have hpow_hi : (phantomDiscontCdf w γ (w n)) ^ ⌊(n : ℝ) * t⌋₊ ≤ γ ^ (t / (1 + 2 * r)) := by
        have h1 := pow_le_pow_left₀ (hGt_cdf.nonneg _) hwn_le ⌊(n : ℝ) * t⌋₊
        rw [← rpow_natCast (γ ^ _) ⌊(n : ℝ) * t⌋₊, ← rpow_mul hγ.1.le] at h1
        refine h1.trans (rpow_le_rpow_of_exponent_ge hγ.1 hγ.2.le ?_)
        rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith)
          (Nat.cast_pos.mpr (by omega : 0 < ⌊(n : ℝ) * (1 + r)⌋₊))]
        have htr : 2 < (n : ℝ) * (t * r) := (div_lt_iff₀ (mul_pos ht hr_pos)).mp
          ((Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈2 / (t * r)⌉₊ < n)))
        have hr_half : r ≤ 1 / 2 := min_le_left _ _
        nlinarith [Nat.lt_floor_add_one ((n : ℝ) * t),
          Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * (1 + r))]
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(abs_lt.mp hdist_hi).1], by linarith [(abs_lt.mp hdist_lo).2]⟩
    have hGt_ph : HasPhantomCdf X P (phantomDiscontCdf w γ) := by
      refine hasPhantomCdf_iff_tendsto_sSup_abs_sub.mpr ⟨hGt_cdf,
        tendsto_sSup_abs_sub_pow_of_grid hGt_cdf (prefixMaxProb_mono X P)
          (prefixMaxProb_nonneg X P) (prefixMaxProb_le_one X P) fun β hβ ↦ ?_⟩
      let t : ℝ := Real.log β / Real.log γ
      have ht_pos : 0 < t := div_pos_of_neg_of_neg (Real.log_neg hβ.1 hβ.2) (Real.log_neg hγ.1 hγ.2)
      have hγt : γ ^ t = β := by
        rw [rpow_def_of_pos hγ.1, mul_div_cancel₀ _ (Real.log_neg hγ.1 hγ.2).ne, exp_log hβ.1]
      have hm_atTop : Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) / t⌋₊) atTop atTop :=
        tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const ht_pos)
      have hbridge (g : ℕ → ℝ → ℝ) (hg_anti : ∀ x, Antitone (fun m ↦ g m x))
          (hg_lim : ∀ s > 0, Tendsto (fun m : ℕ ↦ g ⌊(m : ℝ) * s⌋₊ (w m)) atTop (𝓝 (γ ^ s))) :
          Tendsto (fun n : ℕ ↦ g n (w ⌊(n : ℝ) / t⌋₊)) atTop (𝓝 β) := by
        rw [← hγt, Metric.tendsto_nhds]; intro ε hε
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp
          ((continuous_rpow_const_left hγ.1).continuousAt (x := t)) (ε / 2) (half_pos hε)
        let s₁ : ℝ := max (t / 2) (t - δ / 2); let s₂ : ℝ := t + δ / 2
        have hs₁_pos : 0 < s₁ := lt_of_lt_of_le (half_pos ht_pos) (le_max_left _ _)
        have hs₁_lt : s₁ < t := max_lt (half_lt_self ht_pos) (by linarith)
        have hdist₁ : |γ ^ s₁ - γ ^ t| < ε / 2 := by
          simpa only [Real.dist_eq] using hδ_ball (by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [le_max_right (t / 2) (t - δ / 2)], by linarith⟩)
        have hdist₂ : |γ ^ s₂ - γ ^ t| < ε / 2 := by
          simpa only [Real.dist_eq] using hδ_ball (by
            rw [Real.dist_eq, abs_lt]; exact ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith⟩)
        filter_upwards [hm_atTop.eventually
            (Metric.tendsto_nhds.mp (hg_lim s₁ hs₁_pos) (ε / 2) (half_pos hε)),
          hm_atTop.eventually
            (Metric.tendsto_nhds.mp (hg_lim s₂ (by positivity)) (ε / 2) (half_pos hε)),
          eventually_ge_atTop (⌈(t * s₂ + 1) / (s₂ - t)⌉₊ + 2)] with n hn₁ hn₂ hnbig
        have hlo_fl : ⌊((⌊(n : ℝ) / t⌋₊ : ℕ) : ℝ) * s₁⌋₊ ≤ n := Nat.floor_le_of_le
          ((mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hs₁_pos.le).trans
            (by rw [div_mul_eq_mul_div, div_le_iff₀ ht_pos]; nlinarith))
        have hhi_fl : n ≤ ⌊((⌊(n : ℝ) / t⌋₊ : ℕ) : ℝ) * s₂⌋₊ := Nat.le_floor (by
          have h3 : t * s₂ + 1 < (n : ℝ) * (s₂ - t) := (div_lt_iff₀ (by dsimp [s₂]; linarith)).mp
            ((Nat.le_ceil _).trans_lt
              (by linarith [show (⌈(t * s₂ + 1) / (s₂ - t)⌉₊ : ℝ) + 2 ≤ n by exact_mod_cast hnbig]))
          have h5 : (n : ℝ) ≤ ((n : ℝ) / t - 1) * s₂ := by
            rw [sub_mul, one_mul, div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ ht_pos]
            linarith
          exact h5.trans (mul_le_mul_of_nonneg_right
            (by linarith [Nat.lt_floor_add_one ((n : ℝ) / t)]) (by positivity)))
        rw [Real.dist_eq] at hn₁ hn₂ ⊢
        exact abs_lt.mpr
          ⟨by linarith [(abs_lt.mp hn₂).1, (abs_lt.mp hdist₂).1, hg_anti (w ⌊(n : ℝ) / t⌋₊) hhi_fl],
           by linarith [(abs_lt.mp hn₁).2, (abs_lt.mp hdist₁).2, hg_anti (w ⌊(n : ℝ) / t⌋₊) hlo_fl]⟩
      exact ⟨fun n ↦ w ⌊(n : ℝ) / t⌋₊, hbridge _ (prefixMaxProb_antitone_nat X P) hw_lim,
        hbridge (fun m x ↦ (phantomDiscontCdf w γ x) ^ m)
          (fun x _ _ h ↦ pow_le_pow_of_le_one (hGt_cdf.nonneg x) (hGt_cdf.le_one x) h) hGt_pow⟩
    have hGt_reg := (isOBrienRegular_iff_exists_tendsto_pow hGt_cdf).mpr
      ⟨γ, hγ, w, by simpa using hGt_pow 1 one_pos⟩
    obtain ⟨hC_cdf, heq⟩ :=
      isStrictlyTailEquivalent_phantomDiscontCdf_phantomContCdf hw_mono hγ hGt_reg
    exact ⟨phantomContCdf w γ, continuous_phantomContCdf hw_mono hγ,
      hGt_ph.of_isStrictlyTailEquivalent hGt_reg hC_cdf heq⟩
  tfae_finish

/-- A sequence admits a continuous phantom distribution function iff it admits an O'Brien-regular
phantom distribution function. -/
theorem exists_continuous_hasPhantomCdf_iff_exists_isOBrienRegular {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    (∃ G : ℝ → ℝ, Continuous G ∧ HasPhantomCdf X P G) ↔
      ∃ G : ℝ → ℝ, IsOBrienRegular G ∧ HasPhantomCdf X P G :=
  (tfae_exists_hasPhantomCdf (X := X) (P := P)).out 1 2

/-- Condition `B_∞(v_n)` together with `prefixMaxProb X P n (v n) → γ ∈ (0, 1)` implies the
existence of a continuous phantom distribution function. -/
theorem exists_continuous_hasPhantomCdf_of_condBInfty {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → ℝ} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ))
    (hB : SatisfiesCondBInfty X P v) :
    ∃ G : ℝ → ℝ, Continuous G ∧ HasPhantomCdf X P G := by
  have h := (tfae_exists_hasPhantomCdf (X := X) (P := P)).out 3 1; exact h.mp ⟨v, γ, hγ, hlim, hB⟩

/-- Condition `B_T(v_n)` for all `T > 0` together with `prefixMaxProb X P n (v n) → γ ∈ (0, 1)`
implies the existence of a continuous phantom distribution function. -/
theorem exists_continuous_hasPhantomCdf_of_forall_condBT {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {v : ℕ → ℝ} {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ ↦ prefixMaxProb X P n (v n)) atTop (𝓝 γ))
    (hBT : ∀ T > 0, SatisfiesCondBT X P v T) :
    ∃ G : ℝ → ℝ, Continuous G ∧ HasPhantomCdf X P G := by
  have h := (tfae_exists_hasPhantomCdf (X := X) (P := P)).out 4 1; exact h.mp ⟨v, γ, hγ, hlim, hBT⟩

end Characterization
end ProbabilityTheory
