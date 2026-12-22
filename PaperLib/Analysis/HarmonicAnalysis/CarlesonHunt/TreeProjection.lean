module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.WavePacket
public import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# Carleson Model Operator, `2`-Tree Bessel Bound, and Littlewood–Paley Projections

This module defines the discrete Carleson model operator `carlesonModel`, bilinear form
`carlesonForm`, trees (`IsTree`, `IsOneTree`, `IsTwoTree`), energy (`HasEnergyBound`), and
mass (`HasMassBound`). It establishes:

* The Gram-matrix expansion `integral_norm_sq_sum_wavePacket_eq_gram` and `L^2` Bessel
  orthogonality `integral_norm_sq_sum_twoTree_le` on any `2`-tree.
* The Littlewood–Paley projection kernel `lpKernel`, its exact Fourier action on wave packets
  (`integral_lpKernel_mul_wavePacket_eq_self`, `integral_lpKernel_mul_wavePacket_eq_zero`),
  domination by `TauCeti.maximalFunction`, and scale-range truncation
  `enorm_twoTree_range_le_maximalFunction`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Model Operator, Trees, Energy, and Mass -/

/-- The wave-packet coefficient `⟨f, φ_P⟩ = ∫ f(x) * conj(φ_P(x)) dx`. -/
def tileCoeff (f : ℝ → ℂ) (P : Tile) : ℂ :=
  ∫ x, f x * star (wavePacket P x)

/-- The frequency-selection set `E(P) = {x | N(x) ∈ ω_{P_2}}`. -/
@[expose] def tileSet (N : ℝ → ℝ) (P : Tile) : Set ℝ :=
  {x : ℝ | N x ∈ P.freqRight}

/-- The full frequency set `{x | N(x) ∈ ω_P}` used in the mass functional. -/
@[expose] def tileFullSet (N : ℝ → ℝ) (P : Tile) : Set ℝ :=
  {x : ℝ | N x ∈ P.freqInt}

/-- The finite-collection discrete Carleson model operator
`C_{N, S} f(x) = ∑_{P ∈ S} ⟨f, φ_P⟩ φ_P(x) 1_{E(P)}(x)`. -/
def carlesonModel (N : ℝ → ℝ) (S : Finset Tile) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ P ∈ S, tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x

/-- The bilinear Carleson model form `⟨C_{N, S} f, g⟩ = ∫ C_{N, S} f(x) conj(g(x)) dx`. -/
def carlesonForm (N : ℝ → ℝ) (S : Finset Tile) (f g : ℝ → ℂ) : ℂ :=
  ∫ x, carlesonModel N S f x * star (g x)

/-- A finite collection `T` is a tree with top `(kTop, nTop, ξTop)` if every `P ∈ T` satisfies
`I_P ⊆ dyadicInt kTop nTop` and `ξTop ∈ ω_P`. -/
@[expose] def IsTree (T : Finset Tile) (kTop nTop : ℤ) (ξTop : ℝ) : Prop :=
  ∀ P ∈ T, P.spatialInt ⊆ dyadicInt kTop nTop ∧ ξTop ∈ P.freqInt

/-- A `1`-tree is a tree whose top frequency lies in the left half `ω_{P_1}` of every tile. -/
@[expose] def IsOneTree (T : Finset Tile) (kTop nTop : ℤ) (ξTop : ℝ) : Prop :=
  IsTree T kTop nTop ξTop ∧ ∀ P ∈ T, ξTop ∈ P.freqLeft

/-- A `2`-tree is a tree whose top frequency lies in the right half `ω_{P_2}` of every tile. -/
@[expose] def IsTwoTree (T : Finset Tile) (kTop nTop : ℤ) (ξTop : ℝ) : Prop :=
  IsTree T kTop nTop ξTop ∧ ∀ P ∈ T, ξTop ∈ P.freqRight

/-- Energy bound `E` for `f` on a finite tile collection `S`: every `2`-tree `T' ⊆ S` with top
scale `k` satisfies `∑_{P ∈ T'} |⟨f, φ_P⟩|^2 ≤ E^2 * 2^k`. -/
@[expose] def HasEnergyBound (S : Finset Tile) (f : ℝ → ℂ) (E : ℝ) : Prop :=
  0 ≤ E ∧ ∀ (T' : Finset Tile) (k n : ℤ) (ξ : ℝ),
    T' ⊆ S → IsTwoTree T' k n ξ → ∑ P ∈ T', ‖tileCoeff f P‖ ^ 2 ≤ E ^ 2 * (2 : ℝ) ^ k

/-- Mass bound `μ` (at weight decay exponent `M`) on `S` relative to `N` and `G'`. -/
@[expose] def HasMassBound (M : ℕ) (N : ℝ → ℝ) (G' : Set ℝ) (S : Finset Tile) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ P ∈ S, ∀ P' : Tile, P ≤ P' →
    ∫ x in tileFullSet N P' ∩ G', P'.weight M x ≤ μ * P'.spatialLen

lemma tileCoeff_def (f : ℝ → ℂ) (P : Tile) :
    tileCoeff f P = ∫ x, f x * star (wavePacket P x) := by rfl

lemma tileSet_def (N : ℝ → ℝ) (P : Tile) :
    tileSet N P = {x : ℝ | N x ∈ P.freqRight} := by rfl

lemma tileFullSet_def (N : ℝ → ℝ) (P : Tile) :
    tileFullSet N P = {x : ℝ | N x ∈ P.freqInt} := by rfl

lemma carlesonModel_def (N : ℝ → ℝ) (S : Finset Tile) (f : ℝ → ℂ) (x : ℝ) :
    carlesonModel N S f x =
      ∑ P ∈ S, tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x := by
  rfl

lemma carlesonForm_def (N : ℝ → ℝ) (S : Finset Tile) (f g : ℝ → ℂ) :
    carlesonForm N S f g = ∫ x, carlesonModel N S f x * star (g x) := by rfl

@[simp]
lemma carlesonModel_empty (N : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    carlesonModel N ∅ f x = 0 := by
  simp [carlesonModel_def]

@[simp]
lemma carlesonForm_empty (N : ℝ → ℝ) (f g : ℝ → ℂ) :
    carlesonForm N ∅ f g = 0 := by
  simp [carlesonForm_def]

lemma tileSet_subset_tileFullSet (N : ℝ → ℝ) (P : Tile) :
    tileSet N P ⊆ tileFullSet N P :=
  fun _ hx => P.freqRight_subset_freqInt hx

lemma measurableSet_tileSet {N : ℝ → ℝ} (hN : Measurable N) (P : Tile) :
    MeasurableSet (tileSet N P) := by
  rw [tileSet_def, Tile.freqRight_eq]
  exact hN (measurableSet_dyadicInt (-P.k - 1) (2 * P.m + 1))

lemma measurableSet_tileFullSet {N : ℝ → ℝ} (hN : Measurable N) (P : Tile) :
    MeasurableSet (tileFullSet N P) := by
  rw [tileFullSet_def, Tile.freqInt_eq]
  exact hN (measurableSet_dyadicInt (-P.k) P.m)

lemma measurable_carlesonModel {N : ℝ → ℝ} (hN : Measurable N) (S : Finset Tile) (f : ℝ → ℂ) :
    Measurable (carlesonModel N S f) := by
  classical
  change Measurable (fun x =>
    ∑ P ∈ S, tileCoeff f P * wavePacket P x * (tileSet N P).indicator (fun _ => (1 : ℂ)) x)
  refine Finset.measurable_sum S fun P _ => ?_
  exact (measurable_const.mul (continuous_wavePacket P).measurable).mul
    (measurable_const.indicator (measurableSet_tileSet hN P))

lemma integrable_tile_term {N : ℝ → ℝ} (hN : Measurable N) (f g : ℝ → ℂ)
    (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1) (P : Tile) :
    Integrable (fun x =>
      tileCoeff f P * wavePacket P x *
        (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x => tileCoeff f P * wavePacket P x *
        (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)) volume :=
    (((measurable_const.mul (continuous_wavePacket P).measurable).mul
      (measurable_const.indicator (measurableSet_tileSet hN P))).mul
        (continuous_star.measurable.comp hg_meas)).aestronglyMeasurable
  refine ((integrable_wavePacket P).norm.const_mul ‖tileCoeff f P‖).mono' hmeas
    (.of_forall fun x => ?_)
  have hind : ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
    by_cases hx : x ∈ tileSet N P
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  calc ‖tileCoeff f P * wavePacket P x *
          (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x)‖
      = ‖tileCoeff f P‖ * ‖wavePacket P x‖ *
          ‖(tileSet N P).indicator (fun _ => (1 : ℂ)) x‖ * ‖g x‖ := by
        simp
    _ ≤ ‖tileCoeff f P‖ * ‖wavePacket P x‖ * 1 * 1 := by
        gcongr
        exact hg_norm x
    _ = ‖tileCoeff f P‖ * ‖wavePacket P x‖ := by ring

lemma integrable_carlesonModel_mul_conj {N : ℝ → ℝ} (hN : Measurable N) (S : Finset Tile)
    (f g : ℝ → ℂ) (hg_meas : Measurable g) (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    Integrable (fun x => carlesonModel N S f x * star (g x)) volume := by
  have heq : (fun x => carlesonModel N S f x * star (g x)) =
      fun x => ∑ P ∈ S, tileCoeff f P * wavePacket P x *
        (tileSet N P).indicator (fun _ => (1 : ℂ)) x * star (g x) := by
    ext x
    rw [carlesonModel_def, Finset.sum_mul]
  rw [heq]
  exact MeasureTheory.integrable_finsetSum S fun P _ =>
    integrable_tile_term hN f g hg_meas hg_norm P

lemma carlesonForm_union_disjoint {N : ℝ → ℝ} (hN : Measurable N) {S₁ S₂ : Finset Tile}
    (hdisj : Disjoint S₁ S₂) (f g : ℝ → ℂ) (hg_meas : Measurable g)
    (hg_norm : ∀ x, ‖g x‖ ≤ 1) :
    carlesonForm N (S₁ ∪ S₂) f g = carlesonForm N S₁ f g + carlesonForm N S₂ f g := by
  simp only [carlesonForm_def]
  have heq : (fun x => carlesonModel N (S₁ ∪ S₂) f x * star (g x)) =
      fun x => carlesonModel N S₁ f x * star (g x) + carlesonModel N S₂ f x * star (g x) := by
    ext x
    simp only [carlesonModel_def, Finset.sum_union hdisj, add_mul]
  rw [heq]
  exact integral_add (integrable_carlesonModel_mul_conj hN S₁ f g hg_meas hg_norm)
    (integrable_carlesonModel_mul_conj hN S₂ f g hg_meas hg_norm)

lemma HasEnergyBound.mono {S₁ S₂ : Finset Tile} {f : ℝ → ℂ} {E : ℝ}
    (h : HasEnergyBound S₂ f E) (hsub : S₁ ⊆ S₂) : HasEnergyBound S₁ f E :=
  ⟨h.1, fun T' k n ξ hT' => h.2 T' k n ξ (hT'.trans hsub)⟩

lemma HasMassBound.mono {M : ℕ} {N : ℝ → ℝ} {G' : Set ℝ} {S₁ S₂ : Finset Tile} {μ : ℝ}
    (h : HasMassBound M N G' S₂ μ) (hsub : S₁ ⊆ S₂) : HasMassBound M N G' S₁ μ :=
  ⟨h.1, fun P hP => h.2 P (hsub hP)⟩

lemma norm_tileCoeff_sq_le_of_energy {S : Finset Tile} {f : ℝ → ℂ} {E : ℝ}
    (hE : HasEnergyBound S f E) {P : Tile} (hP : P ∈ S) :
    ‖tileCoeff f P‖ ^ 2 ≤ E ^ 2 * P.spatialLen := by
  have hmemR : dyadicCenter (-P.k - 1) (2 * P.m + 1) ∈ P.freqRight := by
    rw [Tile.freqRight_eq]
    exact dyadicCenter_mem_dyadicInt _ _
  have htree : IsTwoTree {P} P.k P.n (dyadicCenter (-P.k - 1) (2 * P.m + 1)) := by
    refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
    · rw [Finset.mem_singleton.mp hQ]
      exact ⟨by rw [Tile.spatialInt_eq], P.freqRight_subset_freqInt hmemR⟩
    · rw [Finset.mem_singleton.mp hQ]
      exact hmemR
  have hsum := hE.2 {P} P.k P.n (dyadicCenter (-P.k - 1) (2 * P.m + 1))
    (Finset.singleton_subset_iff.mpr hP) htree
  simpa using hsum

lemma norm_tileCoeff_le_of_energy {S : Finset Tile} {f : ℝ → ℂ} {E : ℝ}
    (hE : HasEnergyBound S f E) {P : Tile} (hP : P ∈ S) :
    ‖tileCoeff f P‖ ≤ E * (2 : ℝ) ^ ((P.k : ℝ) / 2) := by
  have hsq := norm_tileCoeff_sq_le_of_energy hE hP
  have hrhs_nonneg : 0 ≤ E * (2 : ℝ) ^ ((P.k : ℝ) / 2) := mul_nonneg hE.1 (by positivity)
  have hrhs_sq : (E * (2 : ℝ) ^ ((P.k : ℝ) / 2)) ^ 2 = E ^ 2 * P.spatialLen := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((P.k : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_intCast, Tile.spatialLen_eq]
  nlinarith [norm_nonneg (tileCoeff f P),
    sq_nonneg (‖tileCoeff f P‖ - E * (2 : ℝ) ^ ((P.k : ℝ) / 2))]

/-! ### 2. Structural Properties of Trees and `2`-Tree Bessel Bound -/

lemma tree_scale_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {P : Tile} (hP : P ∈ T) : P.k ≤ kTop := by
  have h := (hT P hP).1
  rw [Tile.spatialInt_eq] at h
  exact dyadicInt_scale_le_of_subset h

lemma tree_m_eq_of_k_eq {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {P P' : Tile} (hP : P ∈ T) (hP' : P' ∈ T)
    (hk : P.k = P'.k) : P.m = P'.m := by
  have h1 : ξTop ∈ dyadicInt (-P.k) P.m := by
    simpa [Tile.freqInt_eq] using (hT P hP).2
  have h2 : ξTop ∈ dyadicInt (-P.k) P'.m := by
    rw [hk]
    simpa [Tile.freqInt_eq] using (hT P' hP').2
  exact (existsUnique_mem_dyadicInt (-P.k) ξTop).unique h1 h2

lemma twoTree_freqLeft_disjoint {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTwoTree T kTop nTop ξTop) {P P' : Tile} (hP : P ∈ T) (hP' : P' ∈ T)
    (hk : P.k ≠ P'.k) : Disjoint P.freqLeft P'.freqLeft := by
  wlog hlt : P.k < P'.k generalizing P P'
  · exact (this hP' hP hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)).symm
  have hle : -P'.k ≤ -P.k - 1 := by omega
  have h1 : ξTop ∈ dyadicInt (-P'.k) P'.m := by simpa [Tile.freqInt_eq] using (hT.1 P' hP').2
  have h2 : ξTop ∈ dyadicInt (-P.k - 1) (2 * P.m + 1) := by
    simpa [Tile.freqRight_eq] using hT.2 P hP
  have hsub : P'.freqInt ⊆ P.freqRight := by
    rw [Tile.freqInt_eq, Tile.freqRight_eq]
    exact dyadicInt_subset_of_not_disjoint hle (Set.not_disjoint_iff.mpr ⟨ξTop, h1, h2⟩)
  exact P.freqLeft_disjoint_freqRight.mono_right (P'.freqLeft_subset_freqInt.trans hsub)

lemma oneTree_freqRight_disjoint {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsOneTree T kTop nTop ξTop) {P P' : Tile} (hP : P ∈ T) (hP' : P' ∈ T)
    (hk : P.k ≠ P'.k) : Disjoint P.freqRight P'.freqRight := by
  wlog hlt : P.k < P'.k generalizing P P'
  · exact (this hP' hP hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)).symm
  have hle : -P'.k ≤ -P.k - 1 := by omega
  have h1 : ξTop ∈ dyadicInt (-P'.k) P'.m := by simpa [Tile.freqInt_eq] using (hT.1 P' hP').2
  have h2 : ξTop ∈ dyadicInt (-P.k - 1) (2 * P.m) := by
    simpa [Tile.freqLeft_eq] using hT.2 P hP
  have hsub : P'.freqInt ⊆ P.freqLeft := by
    rw [Tile.freqInt_eq, Tile.freqLeft_eq]
    exact dyadicInt_subset_of_not_disjoint hle (Set.not_disjoint_iff.mpr ⟨ξTop, h1, h2⟩)
  exact P.freqLeft_disjoint_freqRight.symm.mono_right (P'.freqRight_subset_freqInt.trans hsub)

lemma twoTree_freqRight_subset {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTwoTree T kTop nTop ξTop) {P P' : Tile} (hP : P ∈ T) (hP' : P' ∈ T)
    (hk : P.k ≤ P'.k) : P'.freqRight ⊆ P.freqRight := by
  rw [Tile.freqRight_eq, Tile.freqRight_eq]
  have h1 : ξTop ∈ dyadicInt (-P'.k - 1) (2 * P'.m + 1) := by
    simpa [Tile.freqRight_eq] using hT.2 P' hP'
  have h2 : ξTop ∈ dyadicInt (-P.k - 1) (2 * P.m + 1) := by
    simpa [Tile.freqRight_eq] using hT.2 P hP
  exact dyadicInt_subset_of_not_disjoint (by omega) (Set.not_disjoint_iff.mpr ⟨ξTop, h1, h2⟩)

lemma sum_tree_scale_weight_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (y : ℝ) :
    ∑ P ∈ T.filter (fun P => P.k = k), P.weight N y ≤ 8 := by
  have hinj : Set.InjOn (fun P : Tile => P.n) ↑(T.filter (fun P => P.k = k)) := by
    intro P hP P' hP' hn
    simp only [Finset.mem_coe, Finset.mem_filter] at hP hP'
    have hk : P.k = P'.k := hP.2.trans hP'.2.symm
    have hm : P.m = P'.m := tree_m_eq_of_k_eq hT hP.1 hP'.1 hk
    exact Tile.ext hk hn hm
  have hrew : ∑ P ∈ T.filter (fun P => P.k = k), P.weight N y =
      ∑ P ∈ T.filter (fun P => P.k = k), bumpWeight N k (dyadicCenter k P.n) y := by
    refine Finset.sum_congr rfl fun P hP => ?_
    have hk : P.k = k := (Finset.mem_filter.mp hP).2
    simp only [Tile.weight_eq, Tile.spatialCenter_eq, hk]
  rw [hrew, ← Finset.sum_image (f := fun n => bumpWeight N k (dyadicCenter k n) y) hinj]
  exact sum_bumpWeight_dyadicCenter_le hN k y _

lemma norm_sum_tree_scale_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {f : ℝ → ℂ} {E : ℝ} (hE : HasEnergyBound T f E)
    (k : ℤ) (x : ℝ) :
    ∑ P ∈ T.filter (fun P => P.k = k), ‖tileCoeff f P‖ * ‖wavePacket P x‖ ≤
      8 * phiDecayConst 2 * E := by
  have h1 : ∑ P ∈ T.filter (fun P => P.k = k), ‖tileCoeff f P‖ * ‖wavePacket P x‖ ≤
      ∑ P ∈ T.filter (fun P => P.k = k), (phiDecayConst 2 * E) * P.weight 2 x := by
    refine Finset.sum_le_sum fun P hP => ?_
    have hPT : P ∈ T := (Finset.mem_filter.mp hP).1
    have hc := norm_tileCoeff_le_of_energy hE hPT
    have hw := norm_wavePacket_le 2 P x
    have hmul : ‖tileCoeff f P‖ * ‖wavePacket P x‖ ≤
        (E * (2 : ℝ) ^ ((P.k : ℝ) / 2)) *
          (phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight 2 x) :=
      mul_le_mul hc hw (norm_nonneg _) (mul_nonneg hE.1 (by positivity))
    refine hmul.trans_eq ?_
    have hcancel : (2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
      simp
    calc E * (2 : ℝ) ^ ((P.k : ℝ) / 2) *
          (phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight 2 x)
        = phiDecayConst 2 * E * ((2 : ℝ) ^ ((P.k : ℝ) / 2) * (2 : ℝ) ^ (-(P.k : ℝ) / 2)) *
            P.weight 2 x := by ring
      _ = phiDecayConst 2 * E * P.weight 2 x := by rw [hcancel, mul_one]
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  have hpos : 0 ≤ phiDecayConst 2 * E := mul_nonneg (phiDecayConst_pos 2).le hE.1
  calc (phiDecayConst 2 * E) * ∑ P ∈ T.filter (fun P => P.k = k), P.weight 2 x
      ≤ (phiDecayConst 2 * E) * 8 :=
        mul_le_mul_of_nonneg_left (sum_tree_scale_weight_le hT (le_refl 2) k x) hpos
    _ = 8 * phiDecayConst 2 * E := by ring

/-- Gram-matrix expansion of the `L^2` norm squared of a finite wave-packet sum. -/
lemma integral_norm_sq_sum_wavePacket_eq_gram (S : Finset Tile) (c : Tile → ℂ) :
    ∫ x, ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 =
      (∑ P ∈ S, ∑ P' ∈ S, c P * star (c P') *
        ∫ x, wavePacket P x * star (wavePacket P' x)).re := by
  have hint_prod : ∀ P P' : Tile,
      Integrable (fun x : ℝ => (c P * wavePacket P x) * star (c P' * wavePacket P' x)) volume := by
    intro P P'
    have h2 : Integrable (fun x : ℝ => ‖wavePacket P x‖ * ‖wavePacket P' x‖) volume :=
      (memLp_two_wavePacket P).norm.integrable_mul (memLp_two_wavePacket P').norm
    refine (h2.const_mul (‖c P‖ * ‖c P'‖)).mono'
      (((continuous_const.mul (continuous_wavePacket P)).mul
        (continuous_star.comp
          (continuous_const.mul (continuous_wavePacket P')))).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    simp only [norm_mul, norm_star]
    nlinarith [norm_nonneg (c P), norm_nonneg (c P'), norm_nonneg (wavePacket P x),
      norm_nonneg (wavePacket P' x)]
  have hpt : ∀ x : ℝ, ‖∑ P ∈ S, c P * wavePacket P x‖ ^ 2 =
      (∑ P ∈ S, ∑ P' ∈ S, (c P * wavePacket P x) * star (c P' * wavePacket P' x)).re := fun x => by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, star_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun P _ => Finset.mul_sum _ _ _
  simp_rw [hpt]
  have hint_sum : Integrable (fun x : ℝ =>
      ∑ P ∈ S, ∑ P' ∈ S, (c P * wavePacket P x) * star (c P' * wavePacket P' x)) volume :=
    MeasureTheory.integrable_finsetSum S fun P _ =>
      MeasureTheory.integrable_finsetSum S fun P' _ => hint_prod P P'
  have hre := integral_re hint_sum
  simp only [RCLike.re_eq_complex_re] at hre
  rw [hre]
  congr 1
  rw [MeasureTheory.integral_finsetSum S fun P _ =>
    MeasureTheory.integrable_finsetSum S fun P' _ => hint_prod P P']
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [MeasureTheory.integral_finsetSum S fun P' _ => hint_prod P P']
  refine Finset.sum_congr rfl fun P' _ => ?_
  have hfac : (fun x : ℝ => (c P * wavePacket P x) * star (c P' * wavePacket P' x)) =
      fun x => (c P * star (c P')) * (wavePacket P x * star (wavePacket P' x)) := by
    ext x
    rw [star_mul']
    ring
  rw [hfac, integral_const_mul]

/-- The universal Bessel constant for `2`-trees. -/
def twoTreeBesselConst : ℝ := 16 * phiDecayConst 2 * phiDecayConst 4

lemma twoTreeBesselConst_pos : 0 < twoTreeBesselConst := by
  rw [twoTreeBesselConst]
  positivity [phiDecayConst_pos 2, phiDecayConst_pos 4]

/-- `L^2` Bessel orthogonality on any `2`-tree: tiles at distinct scales are strictly orthogonal
and tiles at the same scale satisfy a Schur test with bound `twoTreeBesselConst`. -/
lemma integral_norm_sq_sum_twoTree_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTwoTree T kTop nTop ξTop) (c : Tile → ℂ) :
    ∫ x, ‖∑ P ∈ T, c P * wavePacket P x‖ ^ 2 ≤
      twoTreeBesselConst * ∑ P ∈ T, ‖c P‖ ^ 2 := by
  rw [integral_norm_sq_sum_wavePacket_eq_gram T c]
  have h1 : (∑ P ∈ T, ∑ P' ∈ T, c P * star (c P') *
        ∫ x, wavePacket P x * star (wavePacket P' x)).re ≤
      ∑ P ∈ T, ∑ P' ∈ T, ‖c P‖ * ‖c P'‖ *
        ‖∫ x, wavePacket P x * star (wavePacket P' x)‖ := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le T _).trans (Finset.sum_le_sum fun P _ => ?_)
    refine (norm_sum_le T _).trans (Finset.sum_le_sum fun P' _ => ?_)
    simp
  let K : ℝ := 2 * phiDecayConst 2 * phiDecayConst 4
  have hK_nonneg : 0 ≤ K := by positivity [phiDecayConst_pos 2, phiDecayConst_pos 4]
  have h2 : ∑ P ∈ T, ∑ P' ∈ T, ‖c P‖ * ‖c P'‖ *
        ‖∫ x, wavePacket P x * star (wavePacket P' x)‖ ≤
      ∑ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
        ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) := by
    refine Finset.sum_le_sum fun P hP => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun P' hP' => ?_
    by_cases hk : P'.k = P.k
    · simp only [hk, ↓reduceIte]
      have hgram := norm_integral_wavePacket_mul_conj_le 2 (le_of_eq hk)
      have hpow0 : (2 : ℝ) ^ (((P'.k : ℝ) - (P.k : ℝ)) / 2) = 1 := by
        simp [hk]
      rw [hpow0, mul_one, ← Tile.weight_eq] at hgram
      have ham : ‖c P‖ * ‖c P'‖ ≤ (‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c P‖ - ‖c P'‖)]
      exact mul_le_mul ham hgram (norm_nonneg _) (by positivity)
    · simp only [hk, ↓reduceIte]
      have horth := integral_wavePacket_mul_conj_eq_zero
        (twoTree_freqLeft_disjoint hT hP hP' (Ne.symm hk))
      rw [horth, norm_zero, mul_zero]
  refine h1.trans (h2.trans ?_)
  have hsplit : ∑ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
        ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) =
      ∑ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
        ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter) := by
    have hadd : ∀ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
          ((‖c P‖ ^ 2 + ‖c P'‖ ^ 2) / 2) * (K * P.weight 2 P'.spatialCenter) =
        (∑ P' ∈ T.filter (fun Q => Q.k = P.k),
          (‖c P‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter)) +
        (∑ P' ∈ T.filter (fun Q => Q.k = P.k),
          (‖c P'‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter)) := fun P _ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun P' _ => by ring
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
    have hswap : ∑ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
          (‖c P'‖ ^ 2 / 2) * (K * P.weight 2 P'.spatialCenter) =
        ∑ P' ∈ T, ∑ P ∈ T.filter (fun Q => Q.k = P'.k),
          (‖c P'‖ ^ 2 / 2) * (K * P'.weight 2 P.spatialCenter) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P' _ => Finset.sum_congr rfl fun P _ => ?_
      by_cases hk : P.k = P'.k
      · simp only [hk, ↓reduceIte]
        have hw : P.weight 2 P'.spatialCenter = P'.weight 2 P.spatialCenter := by
          simp only [Tile.weight_eq, bumpWeight_def, hk, abs_sub_comm]
        rw [hw]
      · have hk' : ¬ (P'.k = P.k) := Ne.symm hk
        simp [hk, hk']
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P' _ => by ring
  rw [hsplit]
  have hrow : ∀ P ∈ T, ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
        ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter) ≤
      (8 * K) * ‖c P‖ ^ 2 := fun P _ => by
    have hsym : ∀ P' ∈ T.filter (fun Q => Q.k = P.k),
        P.weight 2 P'.spatialCenter = P'.weight 2 P.spatialCenter := fun P' hP' => by
      have hk : P'.k = P.k := (Finset.mem_filter.mp hP').2
      simp only [Tile.weight_eq, bumpWeight_def, hk, abs_sub_comm]
    calc ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
            ‖c P‖ ^ 2 * (K * P.weight 2 P'.spatialCenter)
        = (‖c P‖ ^ 2 * K) * ∑ P' ∈ T.filter (fun Q => Q.k = P.k),
            P'.weight 2 P.spatialCenter := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P' hP' => by rw [hsym P' hP']; ring
      _ ≤ (‖c P‖ ^ 2 * K) * 8 :=
          mul_le_mul_of_nonneg_left
            (sum_tree_scale_weight_le hT.1 (le_refl 2) P.k P.spatialCenter) (by positivity)
      _ = (8 * K) * ‖c P‖ ^ 2 := by ring
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.mul_sum]
  have hconst : 8 * K = twoTreeBesselConst := by
    simp only [K, twoTreeBesselConst]
    ring
  rw [hconst]

/-! ### 3. Littlewood–Paley Kernel and Maximal Function Domination -/

/-- Littlewood–Paley convolution kernel centered at frequency `ξ₀` and spatial scale `2^r`. -/
def lpKernel (ξ₀ : ℝ) (r : ℤ) (u : ℝ) : ℂ :=
  ((2 : ℝ) ^ (-r) : ℝ) •
    (Complex.exp (↑(2 * π * ξ₀ * u) * Complex.I) * phi (u / (2 : ℝ) ^ r))

lemma lpKernel_def (ξ₀ : ℝ) (r : ℤ) (u : ℝ) :
    lpKernel ξ₀ r u =
      ((2 : ℝ) ^ (-r) : ℝ) •
        (Complex.exp (↑(2 * π * ξ₀ * u) * Complex.I) * phi (u / (2 : ℝ) ^ r)) := by rfl

lemma continuous_lpKernel (ξ₀ : ℝ) (r : ℤ) : Continuous (lpKernel ξ₀ r) := by
  have heq : lpKernel ξ₀ r = fun u => ((2 : ℝ) ^ (-r) : ℝ) •
      (Complex.exp (↑(2 * π * ξ₀ * u) * Complex.I) * phi (u / (2 : ℝ) ^ r)) :=
    funext (lpKernel_def ξ₀ r)
  rw [heq]
  have h1 : Continuous fun u : ℝ => Complex.exp (↑(2 * π * ξ₀ * u) * Complex.I) := by fun_prop
  have h2 : Continuous fun u : ℝ => phi (u / (2 : ℝ) ^ r) :=
    phi.continuous.comp (continuous_id.div_const _)
  exact (continuous_const : Continuous fun _ : ℝ => ((2 : ℝ) ^ (-r) : ℝ)).smul (h1.mul h2)

lemma norm_lpKernel_le (N : ℕ) (ξ₀ : ℝ) (r : ℤ) (u : ℝ) :
    ‖lpKernel ξ₀ r u‖ ≤ phiDecayConst N * (2 : ℝ) ^ (-r) * bumpWeight N r 0 u := by
  rw [lpKernel_def, norm_smul, Real.norm_of_nonneg (two_zpow_pos (-r)).le, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hphi := norm_phi_le N (u / (2 : ℝ) ^ r)
  have hbw : bumpWeight N r 0 u = (1 + |u / (2 : ℝ) ^ r|) ^ (-(N : ℝ)) := by
    rw [bumpWeight_def, sub_zero, abs_div, abs_of_pos (two_zpow_pos r)]
  rw [hbw]
  calc (2 : ℝ) ^ (-r) * ‖phi (u / (2 : ℝ) ^ r)‖
      ≤ (2 : ℝ) ^ (-r) * (phiDecayConst N * (1 + |u / (2 : ℝ) ^ r|) ^ (-(N : ℝ))) :=
        mul_le_mul_of_nonneg_left hphi (two_zpow_pos (-r)).le
    _ = phiDecayConst N * (2 : ℝ) ^ (-r) * (1 + |u / (2 : ℝ) ^ r|) ^ (-(N : ℝ)) := by ring

lemma integrable_lpKernel (ξ₀ : ℝ) (r : ℤ) : Integrable (lpKernel ξ₀ r) volume := by
  refine ((integrable_bumpWeight (le_refl 2) r 0).const_mul
    (phiDecayConst 2 * (2 : ℝ) ^ (-r))).mono'
    (continuous_lpKernel ξ₀ r).aestronglyMeasurable (.of_forall fun u => ?_)
  simpa [mul_assoc] using norm_lpKernel_le 2 ξ₀ r u

lemma integral_norm_lpKernel_le (ξ₀ : ℝ) (r : ℤ) :
    ∫ u, ‖lpKernel ξ₀ r u‖ ≤ 2 * phiDecayConst 2 := by
  have hint1 : Integrable (fun u => ‖lpKernel ξ₀ r u‖) volume := (integrable_lpKernel ξ₀ r).norm
  have hint2 : Integrable (fun u => phiDecayConst 2 * (2 : ℝ) ^ (-r) * bumpWeight 2 r 0 u)
      volume :=
    (integrable_bumpWeight (le_refl 2) r 0).const_mul _
  refine (integral_mono hint1 hint2 (norm_lpKernel_le 2 ξ₀ r)).trans ?_
  rw [integral_const_mul, integral_bumpWeight_two]
  have hcancel : (2 : ℝ) ^ (-r) * (2 : ℝ) ^ r = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
  have heq : phiDecayConst 2 * (2 : ℝ) ^ (-r) * (2 * (2 : ℝ) ^ r) = 2 * phiDecayConst 2 := by
    calc phiDecayConst 2 * (2 : ℝ) ^ (-r) * (2 * (2 : ℝ) ^ r)
        = 2 * phiDecayConst 2 * ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ r) := by ring
      _ = 2 * phiDecayConst 2 := by rw [hcancel, mul_one]
  exact heq.le

/-- Exact Fourier formula for convolving `lpKernel ξ₀ r` with `wavePacket P`. -/
lemma integral_lpKernel_mul_wavePacket (ξ₀ : ℝ) (r : ℤ) (P : Tile) (x : ℝ) :
    ∫ u, lpKernel ξ₀ r (x - u) * wavePacket P u =
      ∫ ξ, Complex.exp (↑(2 * π * x * ξ) * Complex.I) *
        (phiHat ((2 : ℝ) ^ r * (ξ - ξ₀)) * 𝓕 (wavePacket P) ξ) := by
  have hwp : ∀ u, lpKernel ξ₀ r (x - u) * wavePacket P u =
      ∫ ξ, lpKernel ξ₀ r (x - u) *
        (Complex.exp (↑(2 * π * u * ξ) * Complex.I) * 𝓕 (wavePacket P) ξ) := fun u => by
    rw [wavePacket_eq_fourierInv_fourier P u, ← integral_const_mul]
    congr 1 with ξ
    have harg : (2 : ℝ) * π * (ξ * u) = 2 * π * u * ξ := by ring
    rw [harg]
  simp_rw [hwp]
  have hprod : Integrable (Function.uncurry fun u ξ : ℝ =>
      lpKernel ξ₀ r (x - u) *
        (Complex.exp (↑(2 * π * u * ξ) * Complex.I) * 𝓕 (wavePacket P) ξ))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun u ξ : ℝ =>
        lpKernel ξ₀ r (x - u) *
          (Complex.exp (↑(2 * π * u * ξ) * Complex.I) * 𝓕 (wavePacket P) ξ))
        (volume.prod volume) := by
      have h1 : Continuous fun p : ℝ × ℝ => lpKernel ξ₀ r (x - p.1) :=
        (continuous_lpKernel ξ₀ r).comp (continuous_const.sub continuous_fst)
      have h2 : Continuous fun p : ℝ × ℝ => Complex.exp (↑(2 * π * p.1 * p.2) * Complex.I) := by
        fun_prop
      have h3 : Continuous fun p : ℝ × ℝ => 𝓕 (wavePacket P) p.2 := by
        have hc : Continuous (𝓕 (wavePacket P)) := by
          have heq : 𝓕 (wavePacket P) = fun ξ =>
              (((2 : ℝ) ^ ((P.k : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) *
                phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) :=
            funext (fourier_wavePacket P)
          rw [heq]
          have h3a : Continuous fun ξ : ℝ =>
              Complex.exp (↑(-2 * π * P.spatialCenter * (ξ - P.freqLeftCenter)) * Complex.I) := by
            fun_prop
          have h3b : Continuous fun ξ : ℝ => phiHat (P.spatialLen * (ξ - P.freqLeftCenter)) :=
            phiHat.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
          exact (continuous_const.mul h3a).mul h3b
        exact hc.comp continuous_snd
      exact (h1.mul (h2.mul h3)).aestronglyMeasurable
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ‖lpKernel ξ₀ r (x - p.1)‖ * ‖𝓕 (wavePacket P) p.2‖) (volume.prod volume) :=
      (((integrable_lpKernel ξ₀ r).comp_sub_left x).norm).mul_prod
        (integrable_fourier_wavePacket P).norm
    refine hdom.mono' hmeas (.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  have hpull : (∫ u, lpKernel ξ₀ r (x - u) *
        (Complex.exp (↑(2 * π * u * ξ) * Complex.I) * 𝓕 (wavePacket P) ξ)) =
      (∫ u, lpKernel ξ₀ r (x - u) * Complex.exp (↑(2 * π * u * ξ) * Complex.I)) *
        𝓕 (wavePacket P) ξ := by
    rw [← integral_mul_const]
    congr 1 with u
    ring
  rw [hpull]
  have hinner : (∫ u, lpKernel ξ₀ r (x - u) * Complex.exp (↑(2 * π * u * ξ) * Complex.I)) =
      Complex.exp (↑(2 * π * x * ξ) * Complex.I) * phiHat ((2 : ℝ) ^ r * (ξ - ξ₀)) := by
    have hsub : (∫ u, lpKernel ξ₀ r (x - u) * Complex.exp (↑(2 * π * u * ξ) * Complex.I)) =
        ∫ v, lpKernel ξ₀ r v * Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I) := by
      have := MeasureTheory.integral_sub_left_eq_self
        (fun v => lpKernel ξ₀ r v * Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I)) volume x
      simpa [sub_sub_cancel] using this
    rw [hsub]
    have hfac : ∀ v : ℝ,
        lpKernel ξ₀ r v * Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I) =
          Complex.exp (↑(2 * π * x * ξ) * Complex.I) *
            (((2 : ℝ) ^ (-r) : ℝ) •
              (Complex.exp (↑(-2 * π * (v / (2 : ℝ) ^ r) * ((2 : ℝ) ^ r * (ξ - ξ₀))) *
                Complex.I) * phi (v / (2 : ℝ) ^ r))) := fun v => by
      rw [lpKernel_def, smul_mul_assoc, Complex.real_smul, Complex.real_smul]
      have hexp : Complex.exp (↑(2 * π * ξ₀ * v) * Complex.I) *
            Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I) =
          Complex.exp (↑(2 * π * x * ξ) * Complex.I) *
            Complex.exp (↑(-2 * π * (v / (2 : ℝ) ^ r) * ((2 : ℝ) ^ r * (ξ - ξ₀))) *
              Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have h2r : (2 : ℝ) ^ r ≠ 0 := (two_zpow_pos r).ne'
        push_cast
        field_simp [h2r]
        ring
      calc (((2 : ℝ) ^ (-r) : ℝ) : ℂ) * (Complex.exp (↑(2 * π * ξ₀ * v) * Complex.I) *
              phi (v / (2 : ℝ) ^ r) * Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I))
          = (((2 : ℝ) ^ (-r) : ℝ) : ℂ) * (Complex.exp (↑(2 * π * ξ₀ * v) * Complex.I) *
              Complex.exp (↑(2 * π * (x - v) * ξ) * Complex.I)) * phi (v / (2 : ℝ) ^ r) := by
            ring
        _ = Complex.exp (↑(2 * π * x * ξ) * Complex.I) *
              ((((2 : ℝ) ^ (-r) : ℝ) : ℂ) * (Complex.exp (↑(-2 * π * (v / (2 : ℝ) ^ r) *
                ((2 : ℝ) ^ r * (ξ - ξ₀))) * Complex.I) * phi (v / (2 : ℝ) ^ r))) := by
            rw [hexp]; ring
    simp_rw [hfac, integral_const_mul]
    congr 1
    rw [integral_smul, Measure.integral_comp_div
      (fun w => Complex.exp (↑(-2 * π * w * ((2 : ℝ) ^ r * (ξ - ξ₀))) * Complex.I) * phi w)
      ((2 : ℝ) ^ r)]
    rw [smul_smul, abs_of_pos (two_zpow_pos r), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      neg_add_cancel, zpow_zero, one_smul]
    rw [← fourier_phi_apply ((2 : ℝ) ^ r * (ξ - ξ₀)), Real.fourier_eq']
    congr 1 with w
    simp only [RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hinner]
  ring

lemma integral_lpKernel_mul_wavePacket_eq_self {ξ₀ : ℝ} {r : ℤ} {P : Tile}
    (hξ₀ : ξ₀ ∈ P.freqRight) (hr : r + 4 ≤ P.k) (x : ℝ) :
    ∫ u, lpKernel ξ₀ r (x - u) * wavePacket P u = wavePacket P x := by
  rw [integral_lpKernel_mul_wavePacket, wavePacket_eq_fourierInv_fourier P x]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  have h2k : (2 : ℝ) ^ (-P.k) = 2 * (2 : ℝ) ^ (-P.k - 1) := by
    conv_lhs => rw [show (-P.k : ℤ) = (-P.k - 1) + 1 by omega]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have h18 : (1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k) = (2 : ℝ) ^ (-P.k - 1) / 4 := by
    rw [h2k]; ring
  by_cases hfar : (1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k) ≤ |ξ - P.freqLeftCenter|
  · simp [fourier_wavePacket_eq_zero_of_abs_ge hfar]
  · push Not at hfar
    have hξ₀_mem : ((2 * P.m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-P.k - 1) ≤ ξ₀ ∧
        ξ₀ < ((2 * P.m + 1 + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-P.k - 1) := by
      simpa [Tile.freqRight_eq, dyadicInt_def] using hξ₀
    have hc : P.freqLeftCenter = ((2 * P.m : ℤ) : ℝ) * (2 : ℝ) ^ (-P.k - 1) +
        (2 : ℝ) ^ (-P.k - 1) / 2 := by
      rw [Tile.freqLeftCenter_eq, dyadicCenter_def]
      ring
    have hdist : |ξ - ξ₀| ≤ (2 : ℝ) ^ (-P.k) := by
      have hsub1 : |ξ - P.freqLeftCenter| < (2 : ℝ) ^ (-P.k - 1) / 4 := by linarith
      have hlow : (2 : ℝ) ^ (-P.k - 1) / 2 ≤ ξ₀ - P.freqLeftCenter := by
        push_cast at hξ₀_mem hc
        linarith
      have hhigh : ξ₀ - P.freqLeftCenter < 3 / 2 * (2 : ℝ) ^ (-P.k - 1) := by
        push_cast at hξ₀_mem hc
        linarith
      rw [abs_lt] at hsub1
      rw [abs_le]
      constructor <;> linarith
    have habs : |(2 : ℝ) ^ r * (ξ - ξ₀)| ≤ 1 / 16 := by
      rw [abs_mul, abs_of_pos (two_zpow_pos r)]
      calc (2 : ℝ) ^ r * |ξ - ξ₀|
          ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-P.k) :=
            mul_le_mul_of_nonneg_left hdist (two_zpow_pos r).le
        _ = (2 : ℝ) ^ (r + -P.k) := (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) r (-P.k)).symm
        _ ≤ (2 : ℝ) ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 16 := by norm_num
    rw [phiHat_eq_one_of_abs_le habs, one_mul, mul_assoc (2 * π), mul_comm x ξ]

lemma integral_lpKernel_mul_wavePacket_eq_zero {ξ₀ : ℝ} {r : ℤ} {P : Tile}
    (hξ₀ : ξ₀ ∈ P.freqRight) (hr : P.k ≤ r) (x : ℝ) :
    ∫ u, lpKernel ξ₀ r (x - u) * wavePacket P u = 0 := by
  rw [integral_lpKernel_mul_wavePacket]
  have hzero : ∀ ξ, Complex.exp (↑(2 * π * x * ξ) * Complex.I) *
      (phiHat ((2 : ℝ) ^ r * (ξ - ξ₀)) * 𝓕 (wavePacket P) ξ) = 0 := fun ξ => by
    have h2k : (2 : ℝ) ^ (-P.k) = 2 * (2 : ℝ) ^ (-P.k - 1) := by
      conv_lhs => rw [show (-P.k : ℤ) = (-P.k - 1) + 1 by omega]
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have h18 : (1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k) = (2 : ℝ) ^ (-P.k - 1) / 4 := by
      rw [h2k]; ring
    by_cases hfar : (1 / 8 : ℝ) * (2 : ℝ) ^ (-P.k) ≤ |ξ - P.freqLeftCenter|
    · rw [fourier_wavePacket_eq_zero_of_abs_ge hfar, mul_zero, mul_zero]
    · push Not at hfar
      have hξ₀_mem : ((2 * P.m + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-P.k - 1) ≤ ξ₀ :=
        (by simpa [Tile.freqRight_eq, dyadicInt_def] using hξ₀ : _ ∧ _).1
      have hc : P.freqLeftCenter = ((2 * P.m : ℤ) : ℝ) * (2 : ℝ) ^ (-P.k - 1) +
          (2 : ℝ) ^ (-P.k - 1) / 2 := by
        rw [Tile.freqLeftCenter_eq, dyadicCenter_def]
        ring
      have hlow : (2 : ℝ) ^ (-P.k - 1) / 2 ≤ ξ₀ - P.freqLeftCenter := by
        push_cast at hξ₀_mem hc
        linarith
      have hsub1 : |ξ - P.freqLeftCenter| < (2 : ℝ) ^ (-P.k - 1) / 4 := by linarith
      rw [abs_lt] at hsub1
      have h2 : (2 : ℝ) ^ (-P.k - 3) = (2 : ℝ) ^ (-P.k - 1) / 4 := by
        have : (-P.k - 3 : ℤ) = (-P.k - 1) + (-2) := by omega
        rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num; ring
      have hgap : (2 : ℝ) ^ (-P.k - 3) ≤ |ξ - ξ₀| := by
        have : (2 : ℝ) ^ (-P.k - 1) / 4 ≤ ξ₀ - ξ := by linarith
        calc (2 : ℝ) ^ (-P.k - 3) = (2 : ℝ) ^ (-P.k - 1) / 4 := h2
          _ ≤ ξ₀ - ξ := this
          _ ≤ |ξ₀ - ξ| := le_abs_self _
          _ = |ξ - ξ₀| := abs_sub_comm _ _
      have habs : 1 / 8 ≤ |(2 : ℝ) ^ r * (ξ - ξ₀)| := by
        rw [abs_mul, abs_of_pos (two_zpow_pos r)]
        calc (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℤ) := by norm_num
          _ ≤ (2 : ℝ) ^ (r + (-P.k - 3)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = (2 : ℝ) ^ r * (2 : ℝ) ^ (-P.k - 3) := zpow_add₀ (by norm_num) r (-P.k - 3)
          _ ≤ (2 : ℝ) ^ r * |ξ - ξ₀| := mul_le_mul_of_nonneg_left hgap (two_zpow_pos r).le
      rw [phiHat_eq_zero_of_abs_ge habs, zero_mul, mul_zero]
  simp_rw [hzero]
  exact integral_zero _ _

/-- Pointwise domination of `lpKernel` convolution by the Hardy–Littlewood maximal function at any
point `y` within distance `8 * 2^r` of `x`. -/
lemma enorm_integral_lpKernel_mul_le_maximalFunction (ξ₀ : ℝ) (r : ℤ)
    {F : ℝ → ℂ} (hF : Measurable F) {x y : ℝ} (hxy : |x - y| ≤ 8 * (2 : ℝ) ^ r) :
    ‖∫ u, lpKernel ξ₀ r (x - u) * F u‖ₑ ≤
      ENNReal.ofReal (810 * phiDecayConst 2) * TauCeti.maximalFunction volume F y := by
  have hnorm_le : ‖∫ u, lpKernel ξ₀ r (x - u) * F u‖ₑ ≤
      ∫⁻ u, ‖lpKernel ξ₀ r (x - u) * F u‖ₑ := eNorm_integral_le_lintegral_eNorm _
  refine hnorm_le.trans ?_
  have hbw2 : ∀ (c u : ℝ), bumpWeight 2 r c u = ((1 + |u - c| / (2 : ℝ) ^ r) ^ 2)⁻¹ :=
    fun c u => by
      rw [bumpWeight_def, Real.rpow_neg (by positivity), Nat.cast_ofNat, Real.rpow_two]
  have hpt : ∀ u : ℝ, ‖lpKernel ξ₀ r (x - u) * F u‖ₑ ≤
      ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
        ((ball y ((2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u +
          ∑' m : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
            (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u) := by
    intro u
    rw [eNorm_mul]
    have hker : ‖lpKernel ξ₀ r (x - u)‖ ≤
        81 * phiDecayConst 2 * (2 : ℝ) ^ (-r) * bumpWeight 2 r y u := by
      have h1 := norm_lpKernel_le 2 ξ₀ r (x - u)
      have h2 : bumpWeight 2 r 0 (x - u) = bumpWeight 2 r x u := by
        simp [bumpWeight_def, abs_sub_comm]
      rw [h2] at h1
      have htri : bumpWeight 2 r x u ≤ 81 * bumpWeight 2 r y u := by
        have hpos : 0 < (2 : ℝ) ^ r := two_zpow_pos r
        have hineq : 1 + |u - y| / (2 : ℝ) ^ r ≤ 9 * (1 + |u - x| / (2 : ℝ) ^ r) := by
          have habs : |u - y| ≤ |x - y| + |u - x| := by
            have : u - y = (x - y) + (u - x) := by ring
            rw [this]
            exact abs_add_le _ _
          have hdiv : |u - y| / (2 : ℝ) ^ r ≤ 8 + |u - x| / (2 : ℝ) ^ r := by
            calc |u - y| / (2 : ℝ) ^ r ≤ (|x - y| + |u - x|) / (2 : ℝ) ^ r :=
                  div_le_div_of_nonneg_right habs hpos.le
              _ = |x - y| / (2 : ℝ) ^ r + |u - x| / (2 : ℝ) ^ r := add_div _ _ _
              _ ≤ 8 + |u - x| / (2 : ℝ) ^ r := by
                  gcongr
                  exact (div_le_iff₀ hpos).mpr hxy
          linarith [div_nonneg (abs_nonneg (u - x)) hpos.le]
        have ha : 0 < 1 + |u - x| / (2 : ℝ) ^ r := by positivity
        have hb : 0 < 1 + |u - y| / (2 : ℝ) ^ r := by positivity
        have hsq : (1 + |u - y| / (2 : ℝ) ^ r) ^ 2 ≤ 81 * (1 + |u - x| / (2 : ℝ) ^ r) ^ 2 := by
          have := pow_le_pow_left₀ hb.le hineq 2
          rw [mul_pow] at this
          norm_num at this
          exact this
        rw [hbw2 x u, hbw2 y u, inv_le_iff_one_le_mul₀ (pow_pos ha 2)]
        have hmul_le : ((1 + |u - y| / (2 : ℝ) ^ r) ^ 2)⁻¹ *
              (1 + |u - y| / (2 : ℝ) ^ r) ^ 2 ≤
            ((1 + |u - y| / (2 : ℝ) ^ r) ^ 2)⁻¹ *
              (81 * (1 + |u - x| / (2 : ℝ) ^ r) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        rw [inv_mul_cancel₀ (pow_pos hb 2).ne'] at hmul_le
        linarith
      calc ‖lpKernel ξ₀ r (x - u)‖
          ≤ phiDecayConst 2 * (2 : ℝ) ^ (-r) * bumpWeight 2 r x u := h1
        _ ≤ phiDecayConst 2 * (2 : ℝ) ^ (-r) * (81 * bumpWeight 2 r y u) :=
            mul_le_mul_of_nonneg_left htri (by positivity [phiDecayConst_pos 2])
        _ = 81 * phiDecayConst 2 * (2 : ℝ) ^ (-r) * bumpWeight 2 r y u := by ring
    have hker_e : ‖lpKernel ξ₀ r (x - u)‖ₑ ≤
        ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
          ENNReal.ofReal (bumpWeight 2 r y u) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity [phiDecayConst_pos 2])]
      exact ENNReal.ofReal_le_ofReal hker
    calc ‖lpKernel ξ₀ r (x - u)‖ₑ * ‖F u‖ₑ
        ≤ (ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
            ENNReal.ofReal (bumpWeight 2 r y u)) * ‖F u‖ₑ := by gcongr
      _ = ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
            (ENNReal.ofReal (bumpWeight 2 r y u) * ‖F u‖ₑ) := mul_assoc _ _ _
      _ ≤ _ := by
          gcongr
          by_cases hu : dist u y < (2 : ℝ) ^ r
          · have hmem : u ∈ ball y ((2 : ℝ) ^ r) := hu
            have hbw : bumpWeight 2 r y u ≤ 1 := bumpWeight_le_one 2 r y u
            calc ENNReal.ofReal (bumpWeight 2 r y u) * ‖F u‖ₑ
                ≤ 1 * ‖F u‖ₑ := by gcongr; exact ENNReal.ofReal_le_one.mpr hbw
              _ = (ball y ((2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u := by
                  rw [one_mul, Set.indicator_of_mem hmem]
              _ ≤ _ := le_self_add
          · push Not at hu
            have hdist_pos : (2 : ℝ) ^ r ≤ |u - y| := by simpa [Real.dist_eq] using hu
            have hratio : 1 ≤ |u - y| / (2 : ℝ) ^ r := (one_le_div (two_zpow_pos r)).mpr hdist_pos
            obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ,
                (2 : ℝ) ^ m ≤ |u - y| / (2 : ℝ) ^ r ∧
                  |u - y| / (2 : ℝ) ^ r < (2 : ℝ) ^ (m + 1) := by
              classical
              have hex : ∃ k : ℕ, |u - y| / (2 : ℝ) ^ r < (2 : ℝ) ^ k := by
                obtain ⟨k, hk⟩ := exists_nat_gt (|u - y| / (2 : ℝ) ^ r)
                refine ⟨k, hk.trans ?_⟩
                exact_mod_cast Nat.lt_two_pow_self
              let k := Nat.find hex
              have hk_lt : |u - y| / (2 : ℝ) ^ r < (2 : ℝ) ^ k := Nat.find_spec hex
              have hk_pos : 0 < k := by
                by_contra h0
                have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
                rw [hk0, pow_zero] at hk_lt
                linarith
              refine ⟨k - 1, ?_, ?_⟩
              · have hmin := Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos)
                push Not at hmin
                exact hmin
              · rwa [Nat.sub_add_cancel hk_pos]
            have hmem : u ∈ ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r) := by
              rw [Metric.mem_ball, Real.dist_eq]
              exact (div_lt_iff₀ (two_zpow_pos r)).mp hm2
            have hbw : bumpWeight 2 r y u ≤ (4 : ℝ)⁻¹ ^ m := by
              rw [hbw2 y u]
              have hpow : (2 : ℝ) ^ m ≤ 1 + |u - y| / (2 : ℝ) ^ r := by linarith
              have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (1 + |u - y| / (2 : ℝ) ^ r) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hpow 2
              have hinv : ((1 + |u - y| / (2 : ℝ) ^ r) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ m) ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) hsq
              refine hinv.trans_eq ?_
              rw [← pow_mul, mul_comm m 2, pow_mul, inv_pow]
              norm_num
            have hterm : ENNReal.ofReal (bumpWeight 2 r y u) * ‖F u‖ₑ ≤
                ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
                  (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u := by
              rw [Set.indicator_of_mem hmem]
              gcongr
            exact hterm.trans ((le_tsum (f := fun m : ℕ =>
              ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
                (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u) m).trans
              le_add_self)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_add_left (hF.eNorm.indicator measurableSet_ball)]
  have htsum_int :
      ∫⁻ u, (∑' m : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
        (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u) =
      ∑' m : ℕ, ∫⁻ u, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
        (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u :=
    lintegral_tsum fun m =>
      (measurable_const.mul (hF.eNorm.indicator measurableSet_ball)).aemeasurable
  rw [htsum_int]
  have hball0 : ∫⁻ u, (ball y ((2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ r) * TauCeti.maximalFunction volume F y := by
    rw [lintegral_indicator measurableSet_ball]
    have hvol : volume (ball y ((2 : ℝ) ^ r)) = ENNReal.ofReal (2 * (2 : ℝ) ^ r) := by
      rw [Real.volume_ball]
    calc ∫⁻ u in ball y ((2 : ℝ) ^ r), ‖F u‖ₑ
        ≤ volume (ball y ((2 : ℝ) ^ r)) * TauCeti.maximalFunction volume F y :=
          TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
      _ = ENNReal.ofReal (2 * (2 : ℝ) ^ r) * TauCeti.maximalFunction volume F y := by rw [hvol]
  have hballm : ∀ m : ℕ,
      ∫⁻ u, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
          (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u ≤
        ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m) *
          TauCeti.maximalFunction volume F y := fun m => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball]
    have hvol : volume (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)) =
        ENNReal.ofReal (2 * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)) := by
      rw [Real.volume_ball]
    calc ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
            ∫⁻ u in ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r), ‖F u‖ₑ
        ≤ ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
            (volume (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)) *
              TauCeti.maximalFunction volume F y) := by
          gcongr
          exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
      _ = ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m * (2 * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r))) *
            TauCeti.maximalFunction volume F y := by
          rw [hvol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m) *
            TauCeti.maximalFunction volume F y := by
          congr 2
          have hpow : (4 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = (2 : ℝ)⁻¹ ^ m := by
            rw [← mul_pow]
            norm_num
          calc (4 : ℝ)⁻¹ ^ m * (2 * ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r))
              = 4 * (2 : ℝ) ^ r * ((4 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) := by rw [pow_succ]; ring
            _ = 4 * (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m := by rw [hpow]
  have htsum : (∑' m : ℕ, ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m) *
        TauCeti.maximalFunction volume F y) =
      ENNReal.ofReal (8 * (2 : ℝ) ^ r) * TauCeti.maximalFunction volume F y := by
    rw [ENNReal.tsum_mul_right]
    congr 1
    have hsum : HasSum (fun m : ℕ => (4 * (2 : ℝ) ^ r) * (2 : ℝ)⁻¹ ^ m)
        ((4 * (2 : ℝ) ^ r) * (1 - (2 : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum.summable, hsum.tsum_eq]
    congr 1
    ring
  calc ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
        ((∫⁻ u, (ball y ((2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u) +
          ∑' m : ℕ, ∫⁻ u, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ m) *
            (ball y ((2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ r)).indicator (fun u => ‖F u‖ₑ) u)
      ≤ ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
        (ENNReal.ofReal (2 * (2 : ℝ) ^ r) * TauCeti.maximalFunction volume F y +
          ∑' m : ℕ, ENNReal.ofReal (4 * (2 : ℝ) ^ r * (2 : ℝ)⁻¹ ^ m) *
            TauCeti.maximalFunction volume F y) := by
        gcongr with m
        exact hballm m
    _ = ENNReal.ofReal (81 * phiDecayConst 2 * (2 : ℝ) ^ (-r)) *
        ((ENNReal.ofReal (2 * (2 : ℝ) ^ r) + ENNReal.ofReal (8 * (2 : ℝ) ^ r)) *
          TauCeti.maximalFunction volume F y) := by
        rw [htsum, ← add_mul]
    _ = ENNReal.ofReal (810 * phiDecayConst 2) * TauCeti.maximalFunction volume F y := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity [phiDecayConst_pos 2])]
        congr 2
        have hcancel : (2 : ℝ) ^ (-r) * (2 : ℝ) ^ r = 1 := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
        calc 81 * phiDecayConst 2 * (2 : ℝ) ^ (-r) * (2 * (2 : ℝ) ^ r + 8 * (2 : ℝ) ^ r)
            = 810 * phiDecayConst 2 * ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ r) := by ring
          _ = 810 * phiDecayConst 2 := by rw [hcancel, mul_one]

/-- Integrability of `u ↦ lpKernel ξ₀ r (x - u) * (c * wavePacket P u)`. -/
private lemma integrable_lpKernel_mul_wavePacket (ξ₀ : ℝ) (r : ℤ) (x : ℝ) (c : ℂ) (P : Tile) :
    Integrable (fun u => lpKernel ξ₀ r (x - u) * (c * wavePacket P u)) volume := by
  have hint : Integrable (fun u => lpKernel ξ₀ r (x - u)) volume :=
    (integrable_lpKernel ξ₀ r).comp_sub_left x
  have hmeas : AEStronglyMeasurable
      (fun u => lpKernel ξ₀ r (x - u) * (c * wavePacket P u)) volume :=
    (((continuous_lpKernel ξ₀ r).comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul (continuous_wavePacket P))).aestronglyMeasurable
  refine (hint.norm.const_mul
    (‖c‖ * (phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2)))).mono'
    hmeas (.of_forall fun u => ?_)
  have hw : ‖wavePacket P u‖ ≤ phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) := by
    calc ‖wavePacket P u‖
        ≤ phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * P.weight 2 u :=
          norm_wavePacket_le 2 P u
      _ ≤ phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2) * 1 := by
          rw [Tile.weight_eq]
          exact mul_le_mul_of_nonneg_left (bumpWeight_le_one 2 _ _ _)
            (by positivity [phiDecayConst_pos 2])
      _ = _ := mul_one _
  rw [norm_mul, norm_mul]
  calc ‖lpKernel ξ₀ r (x - u)‖ * (‖c‖ * ‖wavePacket P u‖)
      ≤ ‖lpKernel ξ₀ r (x - u)‖ *
          (‖c‖ * (phiDecayConst 2 * (2 : ℝ) ^ (-(P.k : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- Pointwise bound on a single scale-slice convolved with `lpKernel`. -/
lemma norm_lpKernel_conv_tree_scale_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {f : ℝ → ℂ} {E : ℝ} (hE : HasEnergyBound T f E)
    (r k : ℤ) (x : ℝ) :
    ‖∑ P ∈ T.filter (fun P => P.k = k),
      tileCoeff f P * ∫ u, lpKernel ξTop r (x - u) * wavePacket P u‖ ≤
      16 * (phiDecayConst 2) ^ 2 * E := by
  have heq : (∑ P ∈ T.filter (fun P => P.k = k),
        tileCoeff f P * ∫ u, lpKernel ξTop r (x - u) * wavePacket P u) =
      ∫ u, lpKernel ξTop r (x - u) *
        (∑ P ∈ T.filter (fun P => P.k = k), tileCoeff f P * wavePacket P u) := by
    have hterm : ∀ P ∈ T.filter (fun P => P.k = k),
        tileCoeff f P * ∫ u, lpKernel ξTop r (x - u) * wavePacket P u =
          ∫ u, lpKernel ξTop r (x - u) * (tileCoeff f P * wavePacket P u) := fun P _ => by
      rw [← integral_const_mul]
      congr 1 with u; ring
    rw [Finset.sum_congr rfl hterm, ← MeasureTheory.integral_finsetSum]
    · congr 1 with u
      rw [Finset.mul_sum]
    · intro P _
      exact integrable_lpKernel_mul_wavePacket ξTop r x (tileCoeff f P) P
  rw [heq]
  have hint_dom : Integrable (fun u => ‖lpKernel ξTop r (x - u)‖ * (8 * phiDecayConst 2 * E))
      volume :=
    ((integrable_lpKernel ξTop r).comp_sub_left x).norm.mul_const _
  have hcont_sum : Continuous fun u =>
      ∑ P ∈ T.filter (fun P => P.k = k), tileCoeff f P * wavePacket P u := by
    have hall : ∀ S : Finset Tile, Continuous fun u => ∑ P ∈ S, tileCoeff f P * wavePacket P u := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
      · intro P s hP ih
        have heq' : (fun u => ∑ Q ∈ insert P s, tileCoeff f Q * wavePacket Q u) =
            fun u => tileCoeff f P * wavePacket P u + ∑ Q ∈ s, tileCoeff f Q * wavePacket Q u := by
          ext u; exact Finset.sum_insert hP
        rw [heq']
        exact (continuous_const.mul (continuous_wavePacket P)).add ih
    exact hall _
  calc ‖∫ u, lpKernel ξTop r (x - u) *
          (∑ P ∈ T.filter (fun P => P.k = k), tileCoeff f P * wavePacket P u)‖
      ≤ ∫ u, ‖lpKernel ξTop r (x - u) *
          (∑ P ∈ T.filter (fun P => P.k = k), tileCoeff f P * wavePacket P u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u, ‖lpKernel ξTop r (x - u)‖ * (8 * phiDecayConst 2 * E) := by
        refine integral_mono ?_ hint_dom fun u => ?_
        · have hmeas : AEStronglyMeasurable (fun u => ‖lpKernel ξTop r (x - u) *
              (∑ P ∈ T.filter (fun P => P.k = k), tileCoeff f P * wavePacket P u)‖) volume :=
            ((((continuous_lpKernel ξTop r).comp (continuous_const.sub continuous_id)).mul
              hcont_sum).norm).aestronglyMeasurable
          refine hint_dom.mono' hmeas (.of_forall fun v => ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_mul]
          exact norm_sum_tree_scale_le hT hE k v
        · rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_mul]
          exact norm_sum_tree_scale_le hT hE k u
    _ = (∫ u, ‖lpKernel ξTop r u‖) * (8 * phiDecayConst 2 * E) := by
        rw [integral_mul_const]
        congr 1
        exact MeasureTheory.integral_sub_left_eq_self (fun u => ‖lpKernel ξTop r u‖) volume x
    _ ≤ (2 * phiDecayConst 2) * (8 * phiDecayConst 2 * E) :=
        mul_le_mul_of_nonneg_right (integral_norm_lpKernel_le ξTop r)
          (by positivity [phiDecayConst_pos 2, hE.1])
    _ = 16 * (phiDecayConst 2) ^ 2 * E := by ring

/-- Boundary constant in the Littlewood–Paley truncation of a `2`-tree. -/
def lpBoundaryConst : ℝ := 24 * phiDecayConst 2 + 96 * (phiDecayConst 2) ^ 2

lemma lpBoundaryConst_pos : 0 < lpBoundaryConst := by
  rw [lpBoundaryConst]
  positivity [phiDecayConst_pos 2]

/-- Truncation of a `2`-tree sum to an interval of scales `[k₁, k₂]` is bounded by the
Hardy–Littlewood maximal function of the full `2`-tree sum plus a boundary energy term. -/
lemma enorm_twoTree_range_le_maximalFunction {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTwoTree T kTop nTop ξTop) {f : ℝ → ℂ} {E : ℝ} (hE : HasEnergyBound T f E)
    {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) {x y : ℝ} (hxy : |x - y| ≤ (2 : ℝ) ^ (k₁ - 1)) :
    ‖∑ P ∈ T.filter (fun P => k₁ ≤ P.k ∧ P.k ≤ k₂), tileCoeff f P * wavePacket P x‖ₑ ≤
      ENNReal.ofReal (1620 * phiDecayConst 2) *
        TauCeti.maximalFunction volume (fun u => ∑ P ∈ T, tileCoeff f P * wavePacket P u) y +
      ENNReal.ofReal (lpBoundaryConst * E) := by
  let F : ℝ → ℂ := fun u => ∑ P ∈ T, tileCoeff f P * wavePacket P u
  let r₁ : ℤ := k₁ - 4
  let r₂ : ℤ := k₂
  let LP : ℤ → Tile → ℂ := fun r P => tileCoeff f P * ∫ u, lpKernel ξTop r (x - u) * wavePacket P u
  have hconv : ∀ r : ℤ, ∫ u, lpKernel ξTop r (x - u) * F u = ∑ P ∈ T, LP r P := fun r => by
    have hmul : ∀ u, lpKernel ξTop r (x - u) * F u =
        ∑ P ∈ T, lpKernel ξTop r (x - u) * (tileCoeff f P * wavePacket P u) := fun u => by
      simp only [F, Finset.mul_sum]
    simp_rw [hmul]
    rw [MeasureTheory.integral_finsetSum T fun P _ =>
      integrable_lpKernel_mul_wavePacket ξTop r x (tileCoeff f P) P]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [LP]
    rw [← integral_const_mul]
    congr 1 with u; ring
  let B₁ : Finset ℤ := {k₁ - 3, k₁ - 2, k₁ - 1}
  let B₂ : Finset ℤ := {k₂ + 1, k₂ + 2, k₂ + 3}
  let s1 : ℂ := ∑ s ∈ B₁, ∑ P ∈ T.filter (fun P => P.k = s), LP r₁ P
  let s2 : ℂ := ∑ s ∈ B₂, ∑ P ∈ T.filter (fun P => P.k = s), tileCoeff f P * wavePacket P x
  let s3 : ℂ := ∑ s ∈ B₂, ∑ P ∈ T.filter (fun P => P.k = s), LP r₂ P
  have hid : (∑ P ∈ T.filter (fun P => k₁ ≤ P.k ∧ P.k ≤ k₂), tileCoeff f P * wavePacket P x) =
      ((∫ u, lpKernel ξTop r₁ (x - u) * F u) - (∫ u, lpKernel ξTop r₂ (x - u) * F u)) +
      (-s1 - s2 + s3) := by
    rw [hconv r₁, hconv r₂]
    have hdiff : (∑ P ∈ T, LP r₁ P) - (∑ P ∈ T, LP r₂ P) =
        ∑ P ∈ T, (LP r₁ P - LP r₂ P) := (Finset.sum_sub_distrib _ _).symm
    rw [hdiff]
    have hterm : ∀ P ∈ T,
        LP r₁ P - LP r₂ P =
          (if k₁ ≤ P.k ∧ P.k ≤ k₂ then tileCoeff f P * wavePacket P x else 0) +
          (if P.k ∈ B₁ then LP r₁ P else 0) +
          (if P.k ∈ B₂ then tileCoeff f P * wavePacket P x else 0) -
          (if P.k ∈ B₂ then LP r₂ P else 0) := fun P hP => by
      have hξ : ξTop ∈ P.freqRight := hT.2 P hP
      have hLP1_0 : P.k ≤ r₁ → LP r₁ P = 0 := fun h => by
        simp [LP, integral_lpKernel_mul_wavePacket_eq_zero hξ h]
      have hLP1_1 : r₁ + 4 ≤ P.k → LP r₁ P = tileCoeff f P * wavePacket P x := fun h => by
        simp [LP, integral_lpKernel_mul_wavePacket_eq_self hξ h]
      have hLP2_0 : P.k ≤ r₂ → LP r₂ P = 0 := fun h => by
        simp [LP, integral_lpKernel_mul_wavePacket_eq_zero hξ h]
      have hLP2_1 : r₂ + 4 ≤ P.k → LP r₂ P = tileCoeff f P * wavePacket P x := fun h => by
        simp [LP, integral_lpKernel_mul_wavePacket_eq_self hξ h]
      by_cases hc1 : P.k ≤ k₁ - 4
      · have h1 : ¬ (k₁ ≤ P.k ∧ P.k ≤ k₂) := by omega
        have h2 : P.k ∉ B₁ := by simp only [B₁, Finset.mem_insert, Finset.mem_singleton]; omega
        have h3 : P.k ∉ B₂ := by simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; omega
        simp [h1, h2, h3, hLP1_0 (by omega), hLP2_0 (by omega)]
      · by_cases hc2 : P.k ≤ k₁ - 1
        · have h1 : ¬ (k₁ ≤ P.k ∧ P.k ≤ k₂) := by omega
          have h2 : P.k ∈ B₁ := by simp only [B₁, Finset.mem_insert, Finset.mem_singleton]; omega
          have h3 : P.k ∉ B₂ := by simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; omega
          simp [h1, h2, h3, hLP2_0 (by omega)]
        · by_cases hc3 : P.k ≤ k₂
          · have h1 : k₁ ≤ P.k ∧ P.k ≤ k₂ := by omega
            have h2 : P.k ∉ B₁ := by simp only [B₁, Finset.mem_insert, Finset.mem_singleton]; omega
            have h3 : P.k ∉ B₂ := by simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; omega
            simp [h1, h2, h3, hLP1_1 (by omega), hLP2_0 (by omega)]
          · by_cases hc4 : P.k ≤ k₂ + 3
            · have h1 : ¬ (k₁ ≤ P.k ∧ P.k ≤ k₂) := by omega
              have h2 : P.k ∉ B₁ := by
                simp only [B₁, Finset.mem_insert, Finset.mem_singleton]; omega
              have h3 : P.k ∈ B₂ := by
                simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; omega
              simp [h1, h2, h3, hLP1_1 (by omega)]
            · have h1 : ¬ (k₁ ≤ P.k ∧ P.k ≤ k₂) := by omega
              have h2 : P.k ∉ B₁ := by
                simp only [B₁, Finset.mem_insert, Finset.mem_singleton]; omega
              have h3 : P.k ∉ B₂ := by
                simp only [B₂, Finset.mem_insert, Finset.mem_singleton]; omega
              simp [h1, h2, h3, hLP1_1 (by omega), hLP2_1 (by omega)]
    have hsum_B : ∀ (B : Finset ℤ) (g : Tile → ℂ),
        ∑ P ∈ T, (if P.k ∈ B then g P else 0) =
          ∑ s ∈ B, ∑ P ∈ T.filter (fun P => P.k = s), g P := fun B g => by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, hsum_B,
      s1, s2, s3]
    ring
  have hcard3 : ∀ a b c : ℤ, (({a, b, c} : Finset ℤ).card : ℝ) ≤ 3 := fun a b c => by
    have h : ({a, b, c} : Finset ℤ).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
    exact_mod_cast h
  have hnorm_bdry : ‖-s1 - s2 + s3‖ ≤ lpBoundaryConst * E := by
    have hs1 : ‖s1‖ ≤ 48 * (phiDecayConst 2) ^ 2 * E := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ B₁, ‖∑ P ∈ T.filter (fun P => P.k = s), LP r₁ P‖
          ≤ ∑ _s ∈ B₁, 16 * (phiDecayConst 2) ^ 2 * E :=
            Finset.sum_le_sum fun s _ => norm_lpKernel_conv_tree_scale_le hT.1 hE r₁ s x
        _ = (B₁.card : ℝ) * (16 * (phiDecayConst 2) ^ 2 * E) := by simp
        _ ≤ 3 * (16 * (phiDecayConst 2) ^ 2 * E) :=
            mul_le_mul_of_nonneg_right (hcard3 _ _ _) (by positivity [phiDecayConst_pos 2, hE.1])
        _ = 48 * (phiDecayConst 2) ^ 2 * E := by ring
    have hs2 : ‖s2‖ ≤ 24 * phiDecayConst 2 * E := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ B₂, ‖∑ P ∈ T.filter (fun P => P.k = s), tileCoeff f P * wavePacket P x‖
          ≤ ∑ _s ∈ B₂, 8 * phiDecayConst 2 * E := Finset.sum_le_sum fun s _ => by
            refine (norm_sum_le _ _).trans ?_
            simp_rw [norm_mul]
            exact norm_sum_tree_scale_le hT.1 hE s x
        _ = (B₂.card : ℝ) * (8 * phiDecayConst 2 * E) := by simp
        _ ≤ 3 * (8 * phiDecayConst 2 * E) :=
            mul_le_mul_of_nonneg_right (hcard3 _ _ _) (by positivity [phiDecayConst_pos 2, hE.1])
        _ = 24 * phiDecayConst 2 * E := by ring
    have hs3 : ‖s3‖ ≤ 48 * (phiDecayConst 2) ^ 2 * E := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ s ∈ B₂, ‖∑ P ∈ T.filter (fun P => P.k = s), LP r₂ P‖
          ≤ ∑ _s ∈ B₂, 16 * (phiDecayConst 2) ^ 2 * E :=
            Finset.sum_le_sum fun s _ => norm_lpKernel_conv_tree_scale_le hT.1 hE r₂ s x
        _ = (B₂.card : ℝ) * (16 * (phiDecayConst 2) ^ 2 * E) := by simp
        _ ≤ 3 * (16 * (phiDecayConst 2) ^ 2 * E) :=
            mul_le_mul_of_nonneg_right (hcard3 _ _ _) (by positivity [phiDecayConst_pos 2, hE.1])
        _ = 48 * (phiDecayConst 2) ^ 2 * E := by ring
    have htri : ‖-s1 - s2 + s3‖ ≤ ‖s1‖ + ‖s2‖ + ‖s3‖ := by
      calc ‖-s1 - s2 + s3‖ ≤ ‖-s1 - s2‖ + ‖s3‖ := norm_add_le _ _
        _ ≤ (‖-s1‖ + ‖s2‖) + ‖s3‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖s1‖ + ‖s2‖ + ‖s3‖ := by rw [norm_neg]
    rw [lpBoundaryConst]
    linarith
  have hF_meas : Measurable F :=
    Finset.measurable_sum T fun P _ => measurable_const.mul (continuous_wavePacket P).measurable
  have hxy1 : |x - y| ≤ 8 * (2 : ℝ) ^ r₁ := by
    have : 8 * (2 : ℝ) ^ r₁ = (2 : ℝ) ^ (k₁ - 1) := by
      have hr : (k₁ - 1 : ℤ) = r₁ + 3 := by omega
      rw [hr, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    linarith
  have hxy2 : |x - y| ≤ 8 * (2 : ℝ) ^ r₂ := by
    have hle : (2 : ℝ) ^ (k₁ - 1) ≤ (2 : ℝ) ^ r₂ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [two_zpow_pos r₂]
  have hm1 := enorm_integral_lpKernel_mul_le_maximalFunction ξTop r₁ hF_meas hxy1
  have hm2 := enorm_integral_lpKernel_mul_le_maximalFunction ξTop r₂ hF_meas hxy2
  rw [hid]
  calc ‖((∫ u, lpKernel ξTop r₁ (x - u) * F u) - (∫ u, lpKernel ξTop r₂ (x - u) * F u)) +
          (-s1 - s2 + s3)‖ₑ
      ≤ ‖(∫ u, lpKernel ξTop r₁ (x - u) * F u) - (∫ u, lpKernel ξTop r₂ (x - u) * F u)‖ₑ +
          ‖-s1 - s2 + s3‖ₑ := eNorm_add_le _ _
    _ ≤ (‖∫ u, lpKernel ξTop r₁ (x - u) * F u‖ₑ + ‖∫ u, lpKernel ξTop r₂ (x - u) * F u‖ₑ) +
          ENNReal.ofReal (lpBoundaryConst * E) := by
        gcongr
        · exact eNorm_sub_le
        · rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hnorm_bdry
    _ ≤ (ENNReal.ofReal (810 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
          ENNReal.ofReal (810 * phiDecayConst 2) * TauCeti.maximalFunction volume F y) +
          ENNReal.ofReal (lpBoundaryConst * E) := by gcongr
    _ = ENNReal.ofReal (1620 * phiDecayConst 2) * TauCeti.maximalFunction volume F y +
          ENNReal.ofReal (lpBoundaryConst * E) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity [phiDecayConst_pos 2])
          (by positivity [phiDecayConst_pos 2])]
        congr 3
        ring

end CarlesonHunt

end
