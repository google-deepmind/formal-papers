module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Coded Caching Networks, Rate Metrics, and Entropic Cut-Set Bounds

Abstract centralized coded caching schemes with arbitrary admissible demand sets, normalized
delivery rates, peak, average, and uniform-average rate metrics, uniform independent file
libraries `uniformFilePMF`, general zero-error and $\varepsilon$-error Fano entropic cut-set lower
bounds, the homogeneous cut-set specialization
$R_{\mathrm{peak}}(S) \ge s - \frac{s M}{\lfloor N / s \rfloor}$,
and tight finite non-degenerate coding witnesses.

## Main definitions

- `PaperLib.InformationTheory.CachingScheme`: centralized zero-error coded caching scheme with
  arbitrary admissible demand set.
- `PaperLib.InformationTheory.CachingScheme.rate`,
  `PaperLib.InformationTheory.CachingScheme.peakRate`,
  `PaperLib.InformationTheory.CachingScheme.avgRate`,
  `PaperLib.InformationTheory.CachingScheme.uniformAvgRate`: normalized delivery, peak, average,
  and uniform-average rate metrics.
- `PaperLib.InformationTheory.uniformFilePMF`: independent uniform probability mass function on
  the file library `File → W`.
- `PaperLib.InformationTheory.uncodedBroadcastScheme`,
  `PaperLib.InformationTheory.twoUserCodedXorScheme`,
  `PaperLib.InformationTheory.dedupBroadcastScheme`: finite non-degenerate caching witnesses.

## Main results

- `PaperLib.InformationTheory.shannonEntropy_uniformFilePMF_restrict`,
  `PaperLib.InformationTheory.cut_set_entropy_bound`,
  `PaperLib.InformationTheory.cut_set_rate_sum_bound`,
  `PaperLib.InformationTheory.cut_set_peakRate_bound`,
  `PaperLib.InformationTheory.cut_set_div_peakRate_bound`,
  `PaperLib.InformationTheory.homogeneous_cut_set_bound`,
  `PaperLib.InformationTheory.cut_set_eps_rate_bound`.
- `PaperLib.InformationTheory.uncodedBroadcastScheme_tight`,
  `PaperLib.InformationTheory.twoUserCodedXorScheme_tight`,
  `PaperLib.InformationTheory.dedupBroadcastScheme_uniformAvgRate_lt_peakRate`.

## References

- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011
  (DOI: 10.1017/CBO9781139030687, ISBN: 978-1-107-00873-1).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006 (DOI: 10.1002/047174882x, ISBN: 978-0-471-24195-9).
- M. A. Maddah-Ali and U. Niesen, "Fundamental Limits of Caching," *IEEE Transactions on
  Information Theory*, 2014 (DOI: 10.1109/TIT.2014.2306938).
- U. Niesen and M. A. Maddah-Ali, "Coded Caching With Nonuniform Demands," *IEEE Conference on
  Computer Communications Workshops (INFOCOM WKSHPS)*, 2014
  (DOI: 10.1109/infcomw.2014.6849235).
* Ciyuan Zhang, Su Wang, Vaneet Aggarwal, Borja Peleato, *Coded Caching with Heterogeneous User
  Profiles*, arXiv:2201.10646 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory

namespace PaperLib.InformationTheory

/-! ### Coded caching schemes and transmission rate metrics -/

section Definitions

/-- A centralized zero-error coded caching scheme with user index type `User`, file index type
`File`, finite file alphabet `W`, and normalized per-user cache budget `M` (in file units). -/
structure CachingScheme (User File W : Type*) [Fintype W] (M : ℝ) where
  /-- Local cache alphabet for each user `u`. -/
  cacheType : User → Type*
  /-- Finiteness of each user's cache alphabet. -/
  instFintypeCache : ∀ u, Fintype (cacheType u)
  /-- Placement function mapping the file library `File → W` to user `u`'s cache state. -/
  place : (u : User) → (File → W) → cacheType u
  /-- Cache memory constraint $\log |\mathcal{Z}_u| \le M \log |\mathcal{W}|$. -/
  cacheBound : ∀ u, Real.log (Fintype.card (cacheType u) : ℝ) ≤ M * Real.log (Fintype.card W : ℝ)
  /-- Broadcast message alphabet for each demand vector `d : User → File`. -/
  msgType : (User → File) → Type*
  /-- Finiteness of each demand's broadcast message alphabet. -/
  instFintypeMsg : ∀ d, Fintype (msgType d)
  /-- Delivery encoder mapping the file library `File → W` to a broadcast message for `d`. -/
  deliver : (d : User → File) → (File → W) → msgType d
  /-- Decoding map recovering user `u`'s requested file from its cache and the broadcast. -/
  decode : (d : User → File) → (u : User) → cacheType u → msgType d → W
  /-- Set of admissible demand vectors on which zero-error recovery is required. -/
  admissible : Set (User → File)
  /-- Zero-error recovery for every admissible demand vector `d ∈ admissible`. -/
  correct : ∀ d ∈ admissible, ∀ (u : User) (w : File → W),
    decode d u (place u w) (deliver d w) = w (d u)

attribute [instance] CachingScheme.instFintypeCache CachingScheme.instFintypeMsg

namespace CachingScheme

variable {User File W : Type*} [Fintype W] {M : ℝ}

/-- Normalized delivery rate $R(\vec{d}) = \log |\mathcal{M}_{\vec{d}}| / \log |\mathcal{W}|$
of a caching scheme `S` at demand vector `d`. -/
@[expose] def rate (S : CachingScheme User File W M) (d : User → File) : ℝ :=
  Real.log (Fintype.card (S.msgType d) : ℝ) / Real.log (Fintype.card W : ℝ)

/-- Definitional unfolding of `CachingScheme.rate`. -/
lemma rate_def (S : CachingScheme User File W M) (d : User → File) :
    S.rate d = Real.log (Fintype.card (S.msgType d) : ℝ) / Real.log (Fintype.card W : ℝ) := rfl

/-- Normalized delivery rate `S.rate d` is always nonnegative when `W` is nonempty. -/
theorem rate_nonneg [Nonempty W] (S : CachingScheme User File W M) (d : User → File) :
    0 ≤ S.rate d := by
  have _ : Nonempty (S.msgType d) := ⟨S.deliver d (fun _ ↦ Classical.arbitrary W)⟩
  have hM : (1 : ℝ) ≤ Fintype.card (S.msgType d) := Nat.one_le_cast.mpr Fintype.card_pos
  have hW : (1 : ℝ) ≤ Fintype.card W := Nat.one_le_cast.mpr Fintype.card_pos
  exact div_nonneg (Real.log_nonneg hM) (Real.log_nonneg hW)

/-- Whenever `User` is nonempty and `2 ≤ Fintype.card W`, the cache budget `M` is nonnegative. -/
theorem memory_nonneg [Nonempty User] (S : CachingScheme User File W M)
    (hW : 2 ≤ Fintype.card W) : 0 ≤ M := by
  have u₀ : User := Classical.arbitrary User
  have hWne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have _ : Nonempty (S.cacheType u₀) := ⟨S.place u₀ (fun _ ↦ Classical.arbitrary W)⟩
  have hZ : 0 ≤ Real.log (Fintype.card (S.cacheType u₀) : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  have hlogW : 0 < Real.log (Fintype.card W : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card W))
  exact nonneg_of_mul_nonneg_left (hZ.trans (S.cacheBound u₀)) hlogW

/-- Worst-case (peak) normalized delivery rate $\sup_{\vec{d} \in \mathcal{D}} R(\vec{d})$ of a
caching scheme `S` over its admissible demand set. -/
@[expose] def peakRate (S : CachingScheme User File W M) : ℝ :=
  sSup (S.rate '' S.admissible)

/-- Definitional unfolding of `CachingScheme.peakRate`. -/
lemma peakRate_def (S : CachingScheme User File W M) :
    S.peakRate = sSup (S.rate '' S.admissible) := rfl

/-- Any admissible demand's rate is bounded above by `S.peakRate` when admissible rates are
bounded above. -/
theorem rate_le_peakRate (S : CachingScheme User File W M)
    (hBdd : BddAbove (S.rate '' S.admissible)) {d : User → File} (hd : d ∈ S.admissible) :
    S.rate d ≤ S.peakRate :=
  le_csSup hBdd ⟨d, hd, rfl⟩

/-- On finite user and file types, any admissible demand's rate is bounded above by `S.peakRate`. -/
theorem rate_le_peakRate_of_finite [Finite User] [Finite File] (S : CachingScheme User File W M)
    {d : User → File} (hd : d ∈ S.admissible) : S.rate d ≤ S.peakRate :=
  S.rate_le_peakRate ((Set.toFinite _).bddAbove) hd

/-- Peak rate is nonnegative when `W` is nonempty, `S.admissible` is nonempty, and admissible rates
are bounded above. -/
theorem peakRate_nonneg [Nonempty W] (S : CachingScheme User File W M)
    (hAdm : S.admissible.Nonempty) (hBdd : BddAbove (S.rate '' S.admissible)) :
    0 ≤ S.peakRate := by
  obtain ⟨d, hd⟩ := hAdm
  exact (S.rate_nonneg d).trans (S.rate_le_peakRate hBdd hd)

/-- On finite user and file types with nonempty `W` and `S.admissible`, `0 ≤ S.peakRate`. -/
theorem peakRate_nonneg_of_finite [Finite User] [Finite File] [Nonempty W]
    (S : CachingScheme User File W M) (hAdm : S.admissible.Nonempty) : 0 ≤ S.peakRate :=
  S.peakRate_nonneg hAdm (Set.toFinite _).bddAbove

/-- Average normalized delivery rate $\bar{R}(p) = \sum_{\vec{d}} p(\vec{d}) R(\vec{d})$ under a
demand distribution `p : PMF (User → File)`. -/
@[expose] def avgRate [Finite User] [Finite File] (S : CachingScheme User File W M)
    (p : PMF (User → File)) : ℝ :=
  let _ : Fintype (User → File) := Fintype.ofFinite _
  ∑ d : User → File, (p d).toReal * S.rate d

/-- Definitional unfolding of `CachingScheme.avgRate`. -/
lemma avgRate_def [Finite User] [Finite File] (S : CachingScheme User File W M)
    (p : PMF (User → File)) :
    S.avgRate p =
      let _ : Fintype (User → File) := Fintype.ofFinite _
      ∑ d : User → File, (p d).toReal * S.rate d := rfl

/-- Average rate under a point-mass demand `PMF.pure d` equals `S.rate d`. -/
@[simp, grind =] theorem avgRate_pure [Finite User] [Finite File]
    (S : CachingScheme User File W M) (d : User → File) :
    S.avgRate (PMF.pure d) = S.rate d := by
  classical
  let _ : Fintype (User → File) := Fintype.ofFinite _
  rw [avgRate_def]
  change ∑ x : User → File, (PMF.pure d x).toReal * S.rate x = S.rate d
  rw [Finset.sum_eq_single d]
  · simp [PMF.pure_apply]
  · intro x _ hx; simp [PMF.pure_apply, hx]
  · intro hd; exact False.elim (hd (Finset.mem_univ d))

/-- Average rate is nonnegative whenever `W` is nonempty. -/
theorem avgRate_nonneg [Finite User] [Finite File] [Nonempty W]
    (S : CachingScheme User File W M) (p : PMF (User → File)) : 0 ≤ S.avgRate p := by
  rw [avgRate_def]
  exact Finset.sum_nonneg fun d _ ↦ mul_nonneg ENNReal.toReal_nonneg (S.rate_nonneg d)

/-- Average rate under any demand PMF supported on `S.admissible` is at most `S.peakRate`. -/
theorem avgRate_le_peakRate [Finite User] [Finite File] (S : CachingScheme User File W M)
    (p : PMF (User → File)) (hp : p.support ⊆ S.admissible) : S.avgRate p ≤ S.peakRate := by
  let _ : Fintype (User → File) := Fintype.ofFinite _
  rw [avgRate_def]
  change ∑ d : User → File, (p d).toReal * S.rate d ≤ S.peakRate
  calc
    ∑ d : User → File, (p d).toReal * S.rate d
      ≤ ∑ d : User → File, (p d).toReal * S.peakRate := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        by_cases hpd : p d = 0
        · simp [hpd]
        · exact mul_le_mul_of_nonneg_left
            (S.rate_le_peakRate_of_finite (hp ((p.mem_support_iff d).2 hpd))) ENNReal.toReal_nonneg
    _ = S.peakRate := by
        have hsum1 : ∑ d : User → File, (p d).toReal = 1 := by
          have h : ∑ d : User → File, p d = 1 := (tsum_fintype fun d ↦ p d).symm.trans p.tsum_coe
          rw [← ENNReal.toReal_sum fun d _ ↦ p.apply_ne_top d, h, ENNReal.toReal_one]
        rw [← Finset.sum_mul, hsum1, one_mul]

/-- Uniform-average rate $\tilde{R}$ of `S` under the uniform probability distribution over the
Cartesian product `∀ u, demandSet u` of nonempty user demand sets. -/
@[expose] def uniformAvgRate [Finite User] [Finite File] (S : CachingScheme User File W M)
    (demandSet : User → Set File) (hne : ∀ u, (demandSet u).Nonempty) : ℝ :=
  let _ : Fintype (∀ u, demandSet u) := Fintype.ofFinite _
  let _ : Nonempty (∀ u, demandSet u) := ⟨fun u ↦ ⟨(hne u).some, (hne u).some_mem⟩⟩
  S.avgRate ((PMF.uniformFintype (∀ u, demandSet u)).map fun d u ↦ (d u).val)

/-- Definitional unfolding of `CachingScheme.uniformAvgRate`. -/
lemma uniformAvgRate_def [Finite User] [Finite File] (S : CachingScheme User File W M)
    (demandSet : User → Set File) (hne : ∀ u, (demandSet u).Nonempty) :
    S.uniformAvgRate demandSet hne =
      let _ : Fintype (∀ u, demandSet u) := Fintype.ofFinite _
      let _ : Nonempty (∀ u, demandSet u) := ⟨fun u ↦ ⟨(hne u).some, (hne u).some_mem⟩⟩
      S.avgRate ((PMF.uniformFintype (∀ u, demandSet u)).map fun d u ↦ (d u).val) := rfl

private lemma fintype_pi_card_congr {ι : Type*} {α : ι → Type*}
    (inst₁ inst₂ : Fintype (∀ i, α i)) :
    @Fintype.card (∀ i, α i) inst₁ = @Fintype.card (∀ i, α i) inst₂ := by
  rw [Subsingleton.elim inst₁ inst₂]

private lemma sum_pi_fintype_congr {ι : Type*} {α : ι → Type*}
    (inst₁ inst₂ : Fintype (∀ i, α i)) (f : (∀ i, α i) → ℝ) :
    (@Finset.univ (∀ i, α i) inst₁).sum f = (@Finset.univ (∀ i, α i) inst₂).sum f := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- Explicit finite-average formula for `CachingScheme.uniformAvgRate` over `∀ u, demandSet u`. -/
theorem uniformAvgRate_eq_sum [Fintype User] [DecidableEq User] [Finite File]
    (S : CachingScheme User File W M) (demandSet : User → Set File)
    (hne : ∀ u, (demandSet u).Nonempty) [∀ u, Fintype (demandSet u)] :
    S.uniformAvgRate demandSet hne =
      (∑ d : ∀ u, demandSet u, S.rate (fun u ↦ (d u).val)) /
        ∏ u : User, (Fintype.card (demandSet u) : ℝ) := by
  classical
  let instF : Fintype (∀ u, demandSet u) := Fintype.ofFinite _
  let instUF : Fintype (User → File) := Fintype.ofFinite _
  let instN : Nonempty (∀ u, demandSet u) := ⟨fun u ↦ ⟨(hne u).some, (hne u).some_mem⟩⟩
  let emb : (∀ u, demandSet u) → (User → File) := fun d u ↦ (d u).val
  have hemb_inj : Function.Injective emb := fun d₁ d₂ h ↦ funext fun u ↦ Subtype.ext (congrFun h u)
  let q : PMF (User → File) := (@PMF.uniformFintype (∀ u, demandSet u) instF instN).map emb
  have hval : S.uniformAvgRate demandSet hne = S.avgRate q := by
    rw [uniformAvgRate_def]
  rw [hval, avgRate_def]
  dsimp only
  have hq_map : ∀ d : ∀ u, demandSet u, q (emb d) = @PMF.uniformFintype _ instF instN d := by
    intro d
    rw [PMF.map_apply, tsum_eq_single d]
    · simp
    · intro d' hd'; simp [hemb_inj.eq_iff, Ne.symm hd']
  have hq_zero : ∀ d₀ : User → File, d₀ ∉ Set.range emb → q d₀ = 0 := by
    intro d₀ hd₀
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro d
    have hne_d : d₀ ≠ emb d := fun h ↦ hd₀ ⟨d, h.symm⟩
    simp [hne_d]
  let rng : Finset (User → File) := (@Finset.univ _ instF).image emb
  have hrng : ∀ d₀ : User → File, d₀ ∉ rng → (q d₀).toReal * S.rate d₀ = 0 := by
    intro d₀ hd₀
    have hnot : d₀ ∉ Set.range emb := by simpa [rng] using hd₀
    simp [hq_zero d₀ hnot]
  have hsum_rng :
      (@Finset.univ _ instUF).sum (fun d₀ ↦ (q d₀).toReal * S.rate d₀) =
        (@Finset.univ _ instF).sum
          (fun d ↦ (@PMF.uniformFintype _ instF instN d).toReal * S.rate (emb d)) := by
    let _ : Fintype (User → File) := instUF
    rw [← Finset.sum_subset (Finset.subset_univ rng) (fun d₀ _ hd₀ ↦ hrng d₀ hd₀),
      Finset.sum_image (fun d₁ _ d₂ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hq_map d]
  have hsum_avg :
      (let _ : Fintype (User → File) := Fintype.ofFinite _;
        ∑ d₀ : User → File, (q d₀).toReal * S.rate d₀) =
        (@Finset.univ _ instUF).sum (fun d₀ ↦ (q d₀).toReal * S.rate d₀) := rfl
  rw [hsum_avg, hsum_rng]
  have hcard : (@Fintype.card (∀ u, demandSet u) instF : ℝ) =
      ∏ u : User, (Fintype.card (demandSet u) : ℝ) := by
    rw [fintype_pi_card_congr instF Pi.instFintype, Fintype.card_pi, Nat.cast_prod]
  have hsum_congr :
      (@Finset.univ _ instF).sum (fun d ↦
        (@PMF.uniformFintype (∀ u, demandSet u) instF instN d).toReal * S.rate (emb d)) =
      (@Finset.univ _ instF).sum (fun d ↦
        ((@Fintype.card (∀ u, demandSet u) instF : ℝ)⁻¹ * S.rate (emb d))) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [@PMF.uniformFintype_apply _ instF instN d, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hsum_congr, ← Finset.mul_sum, ← div_eq_inv_mul, hcard,
    sum_pi_fintype_congr instF Pi.instFintype (fun d ↦ S.rate (emb d))]

/-- When every user has a singleton demand `{d₀ u}`, `uniformAvgRate` equals `S.rate d₀`. -/
@[simp, grind =] theorem uniformAvgRate_singleton [Finite User] [Finite File]
    (S : CachingScheme User File W M) (d₀ : User → File)
    (hne : ∀ u, ({d₀ u} : Set File).Nonempty := fun u ↦ ⟨d₀ u, rfl⟩) :
    S.uniformAvgRate (fun u ↦ {d₀ u}) hne = S.rate d₀ := by
  classical
  let _ : Fintype User := Fintype.ofFinite User
  let _ : ∀ u, Fintype ({d₀ u} : Set File) := fun _ ↦ inferInstance
  rw [uniformAvgRate_eq_sum]
  let huniq : Unique (∀ u, ({d₀ u} : Set File)) :=
    { default := fun u ↦ ⟨d₀ u, rfl⟩
      uniq := fun d ↦ funext fun u ↦ Subtype.ext (Set.mem_singleton_iff.mp (d u).property) }
  rw [Fintype.sum_unique, Finset.prod_eq_one (fun u _ ↦ by simp), div_one]
  rfl

/-- Uniform-average rate is nonnegative whenever `W` is nonempty. -/
theorem uniformAvgRate_nonneg [Finite User] [Finite File] [Nonempty W]
    (S : CachingScheme User File W M) (demandSet : User → Set File)
    (hne : ∀ u, (demandSet u).Nonempty) : 0 ≤ S.uniformAvgRate demandSet hne := by
  rw [uniformAvgRate_def]; exact S.avgRate_nonneg _

/-- If every demand vector inside `∀ u, demandSet u` is admissible, `uniformAvgRate ≤ peakRate`. -/
theorem uniformAvgRate_le_peakRate [Finite User] [Finite File]
    (S : CachingScheme User File W M) (demandSet : User → Set File)
    (hne : ∀ u, (demandSet u).Nonempty)
    (hadm : ∀ d : User → File, (∀ u, d u ∈ demandSet u) → d ∈ S.admissible) :
    S.uniformAvgRate demandSet hne ≤ S.peakRate := by
  rw [uniformAvgRate_def]
  refine S.avgRate_le_peakRate _ fun d hd ↦ ?_
  rw [PMF.support_map] at hd
  obtain ⟨d', _, rfl⟩ := hd
  exact hadm _ fun u ↦ (d' u).property

end CachingScheme
end Definitions

/-! ### Uniform independent file library and entropic cut-set lower bounds -/

section UniformLibrary

/-- Independent uniform probability mass function on the library `File → W`. -/
@[expose] def uniformFilePMF (File W : Type*) [Fintype File] [Fintype W] [Nonempty W] :
    PMF (File → W) :=
  PMF.pi (fun _ : File ↦ PMF.uniformFintype W)

/-- Definitional unfolding of `uniformFilePMF`. -/
lemma uniformFilePMF_def (File W : Type*) [Fintype File] [Fintype W] [Nonempty W] :
    uniformFilePMF File W = PMF.pi (fun _ : File ↦ PMF.uniformFintype W) := rfl

/-- Every file realization has mass `|W|⁻¹ ^ |File|` under `uniformFilePMF File W`. -/
@[simp, grind =] theorem uniformFilePMF_apply (File W : Type*) [Fintype File] [Fintype W]
    [Nonempty W] (w : File → W) :
    uniformFilePMF File W w = (Fintype.card W : ℝ≥0∞)⁻¹ ^ Fintype.card File := by
  rw [uniformFilePMF_def, PMF.pi_apply]
  simp [PMF.uniformFintype_apply, Finset.prod_const]

/-- `uniformFilePMF File W` has full support `Set.univ`. -/
@[simp] theorem support_uniformFilePMF (File W : Type*) [Fintype File] [Fintype W] [Nonempty W] :
    (uniformFilePMF File W).support = Set.univ := by
  ext w; simp [PMF.mem_support_iff, ENNReal.natCast_ne_top]

/-- `uniformFilePMF File W` coincides with the uniform PMF on `File → W`. -/
theorem uniformFilePMF_eq_uniformFintype (File W : Type*) [Fintype File] [DecidableEq File]
    [Fintype W] [Nonempty W] : uniformFilePMF File W = PMF.uniformFintype (File → W) := by
  ext w
  rw [uniformFilePMF_apply, PMF.uniformFintype_apply, Fintype.card_fun, Nat.cast_pow,
    ENNReal.inv_pow]

/-- Restricting a uniform independent file library `uniformFilePMF File W` to a file subset `V`
yields the uniform distribution on `V → W`, with Shannon entropy `|V| * log |W|`. -/
theorem shannonEntropy_uniformFilePMF_restrict {File W : Type*} [Fintype File] [DecidableEq File]
    [Fintype W] [Nonempty W] (V : Finset File) :
    pmfShannonEntropyReal ((uniformFilePMF File W).map (V.restrict : (File → W) → (V → W))) =
      (V.card : ℝ) * Real.log (Fintype.card W : ℝ) := by
  classical
  let rest := {f : File // f ∉ V}
  let e : (File → W) ≃ (V → W) × (rest → W) :=
    { toFun := fun w ↦ (V.restrict w, fun f ↦ w f.val)
      invFun := fun p f ↦ if hf : f ∈ V then p.1 ⟨f, hf⟩ else p.2 ⟨f, hf⟩
      left_inv := fun w ↦ funext fun f ↦ by by_cases hf : f ∈ V <;> simp [hf]
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext
        (funext fun ⟨f, hf⟩ ↦ by simp [hf])
        (funext fun ⟨f, hf⟩ ↦ by simp [hf]) }
  have hmap_e : (uniformFilePMF File W).map e = PMF.uniformFintype ((V → W) × (rest → W)) := by
    rw [uniformFilePMF_eq_uniformFintype]
    ext ⟨y₁, y₂⟩
    rw [PMF.map_apply, tsum_eq_single (e.symm (y₁, y₂))]
    · rw [ite_eq_left (e.apply_symm_apply (y₁, y₂)).symm, PMF.uniformFintype_apply,
        PMF.uniformFintype_apply, Fintype.card_congr e]
    · intro w hw
      have hne : (y₁, y₂) ≠ e w := fun h ↦ hw (e.injective (by simpa using h.symm))
      simp [hne]
  have hcomp : (V.restrict : (File → W) → (V → W)) = Prod.fst ∘ e := rfl
  have hmap_res : (uniformFilePMF File W).map (V.restrict : (File → W) → (V → W)) =
      PMF.uniformFintype (V → W) := by
    rw [hcomp, ← PMF.map_comp, hmap_e]
    ext y
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, PMF.uniformFintype_apply]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (.inl (ENNReal.natCast_ne_top _)),
        mul_left_comm, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        mul_one]
    · intro x _ hx
      exact Finset.sum_eq_zero fun z _ ↦ by simp [hx.symm]
    · intro hy; exact False.elim (hy (Finset.mem_univ _))
  rw [hmap_res, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_fun,
    Fintype.card_coe, Nat.cast_pow, Real.log_pow]

end UniformLibrary

section CutSetBounds

private lemma pmfShannonEntropyReal_prod_le_add {A B : Type*} [Fintype A] [Fintype B]
    (p : PMF (A × B)) :
    pmfShannonEntropyReal p ≤
      pmfShannonEntropyReal (p.map Prod.fst) + pmfShannonEntropyReal (p.map Prod.snd) := by
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSpace B := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (A × B) := inferInstance
  have hm_fst : Measurable (Prod.fst : A × B → A) := measurable_fst
  have hm_snd : Measurable (Prod.snd : A × B → B) := measurable_snd
  have h1 : pmfShannonEntropyReal p =
      shannonEntropyRVReal (fun z : A × B ↦ (z.1, z.2)) p.toMeasure := by
    rw [shannonEntropyRVReal_def, show (fun z : A × B ↦ (z.1, z.2)) = id from rfl,
      Measure.map_id, shannonEntropyReal_toMeasure]
  have h2 : pmfShannonEntropyReal (p.map Prod.fst) = shannonEntropyRVReal Prod.fst p.toMeasure := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.fst p hm_fst, shannonEntropyReal_toMeasure]
  have h3 : pmfShannonEntropyReal (p.map Prod.snd) = shannonEntropyRVReal Prod.snd p.toMeasure := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.snd p hm_snd, shannonEntropyReal_toMeasure]
  rw [h1, h2, h3]
  exact shannonEntropyRVReal_prod_le_add hm_fst.aemeasurable hm_snd.aemeasurable

private lemma pmfShannonEntropyReal_pi_fin_le_sum {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] (p : PMF (∀ i : Fin n, α i)) :
    pmfShannonEntropyReal p ≤ ∑ i : Fin n, pmfShannonEntropyReal (p.map fun x ↦ x i) := by
  induction n with
  | zero =>
    have huniq : Unique (∀ i : Fin 0, α i) := inferInstance
    have hp : p = PMF.pure default := by
      ext x; rw [Subsingleton.elim x default, PMF.pure_apply, ite_eq_left rfl]
      rw [← p.tsum_coe, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    rw [hp, pmfShannonEntropyReal_pure, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    let e : (∀ i : Fin (m + 1), α i) ≃ α 0 × (∀ j : Fin m, α j.succ) :=
      (Fin.consEquiv α).symm
    have hmap : pmfShannonEntropyReal p = pmfShannonEntropyReal (p.map e) :=
      (pmfShannonEntropyReal_map_of_injective p e.injective).symm
    have hsub := pmfShannonEntropyReal_prod_le_add (p.map e)
    have h0 : pmfShannonEntropyReal ((p.map e).map Prod.fst) =
        pmfShannonEntropyReal (p.map fun x ↦ x 0) := by
      rw [PMF.map_comp]; rfl
    have htail : (p.map e).map Prod.snd = p.map (fun x (j : Fin m) ↦ x j.succ) := by
      rw [PMF.map_comp]; rfl
    have htail_ent : pmfShannonEntropyReal ((p.map e).map Prod.snd) =
        pmfShannonEntropyReal (p.map (fun x (j : Fin m) ↦ x j.succ)) := by
      rw [htail]
    have hih := ih (p.map (fun x (j : Fin m) ↦ x j.succ))
    have hih_map : ∀ j : Fin m,
        ((p.map (fun x (j : Fin m) ↦ x j.succ)).map fun y ↦ y j) = p.map (fun x ↦ x j.succ) := by
      intro j; rw [PMF.map_comp]; rfl
    simp_rw [hih_map] at hih
    rw [Fin.sum_univ_succ]
    linarith [hmap, hsub, h0, htail_ent, hih]

private lemma pmfShannonEntropyReal_pi_le_sum_log_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : PMF (∀ i : ι, α i)) :
    pmfShannonEntropyReal p ≤ ∑ i : ι, Real.log (Fintype.card (α i) : ℝ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ev : (∀ i : ι, α i) ≃ (∀ k : Fin (Fintype.card ι), α (e k)) :=
    (Equiv.piCongrLeft α e).symm
  have h1 : pmfShannonEntropyReal p = pmfShannonEntropyReal (p.map ev) :=
    (pmfShannonEntropyReal_map_of_injective p ev.injective).symm
  have h2 := pmfShannonEntropyReal_pi_fin_le_sum (p.map ev)
  have h3 : ∑ k : Fin (Fintype.card ι), pmfShannonEntropyReal ((p.map ev).map fun x ↦ x k) ≤
      ∑ k : Fin (Fintype.card ι), Real.log (Fintype.card (α (e k)) : ℝ) :=
    Finset.sum_le_sum fun k _ ↦ pmfShannonEntropyReal_le_log_card _
  have h4 : ∑ k : Fin (Fintype.card ι), Real.log (Fintype.card (α (e k)) : ℝ) =
      ∑ i : ι, Real.log (Fintype.card (α i) : ℝ) :=
    e.sum_comp (fun i ↦ Real.log (Fintype.card (α i) : ℝ))
  linarith [h1, h2, h3, h4]

private lemma condEntropyRVReal_pi_fin_le_sum {Ω Y : Type*} [MeasurableSpace Ω]
    {n : ℕ} {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Fin n → Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ k, AEMeasurable (U k) P) (hV : AEMeasurable V P) :
    condEntropyRVReal (fun ω k ↦ U k ω) V P ≤ ∑ k : Fin n, condEntropyRVReal (U k) V P := by
  induction n with
  | zero =>
    have huniq : Unique (Fin 0 → X) := inferInstance
    rw [show (fun ω (k : Fin 0) ↦ U k ω) = fun _ ↦ default by
          funext ω; exact Subsingleton.elim _ _,
      condEntropyRVReal_const_left default hV, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    let e : (Fin (m + 1) → X) ≃ᵐ X × (Fin m → X) :=
      ⟨(Fin.snocEquiv (fun _ ↦ X)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRVReal (fun ω k ↦ U k ω) V P =
        condEntropyRVReal (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) V P := by
      rw [show (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U j.castSucc ω)) =
          e ∘ fun ω k ↦ U k ω by funext ω; ext1 <;> [rfl; (funext j; rfl)]]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hU) hV).symm
    have htail_ae : AEMeasurable (fun ω (j : Fin m) ↦ U j.castSucc ω) P :=
      AEMeasurable.of_eval fun j ↦ hU j.castSucc
    have hprod := condEntropyRVReal_prod_left (hU (Fin.last m)) htail_ae hV
    have hdrop := condEntropyRVReal_prod_right_le (hU (Fin.last m)) htail_ae hV
    have hih := ih (fun j ↦ hU j.castSucc)
    rw [Fin.sum_univ_castSucc]
    linarith [hcomp, hprod, hdrop, hih]

variable {User File W : Type*} [Fintype W] {M : ℝ}

private lemma zx_entropy_le_card_sum [DecidableEq User] [Fintype File] [Nonempty W]
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ} (d : Fin q → (User → File)) :
    pmfShannonEntropyReal ((uniformFilePMF File W).map fun w ↦
        ((fun u : U ↦ S.place u.val w), (fun j : Fin q ↦ S.deliver (d j) w))) ≤
      (∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ)) +
        ∑ j : Fin q, Real.log (Fintype.card (S.msgType (d j)) : ℝ) := by
  let P := uniformFilePMF File W
  let ZX : (File → W) → (∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j)) :=
    fun w ↦ (fun u ↦ S.place u.val w, fun j ↦ S.deliver (d j) w)
  have hprod := pmfShannonEntropyReal_prod_le_add (P.map ZX)
  have hfst : pmfShannonEntropyReal ((P.map ZX).map Prod.fst) =
      pmfShannonEntropyReal (P.map (fun w (u : U) ↦ S.place u.val w)) := by
    rw [PMF.map_comp]; rfl
  have hsnd : pmfShannonEntropyReal ((P.map ZX).map Prod.snd) =
      pmfShannonEntropyReal (P.map (fun w (j : Fin q) ↦ S.deliver (d j) w)) := by
    rw [PMF.map_comp]; rfl
  have hU := pmfShannonEntropyReal_pi_le_sum_log_card
    (P.map (fun w (u : U) ↦ S.place u.val w))
  have hU_sum : (∑ u : U, Real.log (Fintype.card (S.cacheType u.val) : ℝ)) =
      ∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ) :=
    Finset.sum_coe_sort U (fun u ↦ Real.log (Fintype.card (S.cacheType u) : ℝ))
  have hq := pmfShannonEntropyReal_pi_le_sum_log_card
    (P.map (fun w (j : Fin q) ↦ S.deliver (d j) w))
  linarith [hprod, hfst, hsnd, hU, hU_sum, hq]

private lemma card_sum_le_rate_mul_log (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ} (d : Fin q → (User → File)) :
    (∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ)) +
        ∑ j : Fin q, Real.log (Fintype.card (S.msgType (d j)) : ℝ) ≤
      ((U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j)) * Real.log (Fintype.card W : ℝ) := by
  have hlogW : 0 < Real.log (Fintype.card W : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card W))
  have hmem : ∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ) ≤
      (U.card : ℝ) * (M * Real.log (Fintype.card W : ℝ)) := by
    calc
      ∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ)
        ≤ ∑ _u ∈ U, (M * Real.log (Fintype.card W : ℝ)) :=
          Finset.sum_le_sum fun u _ ↦ S.cacheBound u
      _ = (U.card : ℝ) * (M * Real.log (Fintype.card W : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hmsg : ∑ j : Fin q, Real.log (Fintype.card (S.msgType (d j)) : ℝ) =
      (∑ j : Fin q, S.rate (d j)) * Real.log (Fintype.card W : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.rate_def, div_mul_cancel₀ _ hlogW.ne']
  linarith

/-- **General entropic cut-set lower bound**: for any finite user subset `U`, any `q` admissible
demand vectors `d : Fin q → (User → File)`, and any finite file subset `V` covered by
`(U, d)`, under the uniform independent library `uniformFilePMF File W`, the joint entropy of
user caches `(place u W)_{u ∈ U}` and deliveries `(deliver (d j) W)_{j < q}` satisfies
`|V| log |W| ≤ H(Z_U, X_0^{q-1}) ≤ ∑_{u ∈ U} log |cacheType u| + ∑_{j < q} log |msgType (d j)|`. -/
theorem cut_set_entropy_bound [DecidableEq User] [Fintype File] [Nonempty W]
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ}
    (d : Fin q → (User → File)) (hd : ∀ j, d j ∈ S.admissible)
    (V : Finset File) (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f) :
    (V.card : ℝ) * Real.log (Fintype.card W : ℝ) ≤
      pmfShannonEntropyReal ((uniformFilePMF File W).map fun w ↦
        ((fun u : U ↦ S.place u.val w), (fun j : Fin q ↦ S.deliver (d j) w))) ∧
    pmfShannonEntropyReal ((uniformFilePMF File W).map fun w ↦
        ((fun u : U ↦ S.place u.val w), (fun j : Fin q ↦ S.deliver (d j) w))) ≤
      (∑ u ∈ U, Real.log (Fintype.card (S.cacheType u) : ℝ)) +
        ∑ j : Fin q, Real.log (Fintype.card (S.msgType (d j)) : ℝ) := by
  classical
  let P := uniformFilePMF File W
  let ZX : (File → W) → (∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j)) :=
    fun w ↦ (fun u ↦ S.place u.val w, fun j ↦ S.deliver (d j) w)
  have hlo : (V.card : ℝ) * Real.log (Fintype.card W : ℝ) ≤ pmfShannonEntropyReal (P.map ZX) := by
    let jWit : V → Fin q := fun f ↦ (hV f.val f.property).choose
    let uWit : V → User := fun f ↦ (hV f.val f.property).choose_spec.choose
    have huWit : ∀ f : V, uWit f ∈ U := fun f ↦ (hV f.val f.property).choose_spec.choose_spec.1
    have hdWit : ∀ f : V, d (jWit f) (uWit f) = f.val :=
      fun f ↦ (hV f.val f.property).choose_spec.choose_spec.2
    let recov : (∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j)) → (V → W) :=
      fun zx f ↦ S.decode (d (jWit f)) (uWit f) (zx.1 ⟨uWit f, huWit f⟩) (zx.2 (jWit f))
    have hcomp : recov ∘ ZX = (V.restrict : (File → W) → (V → W)) := by
      funext w f
      dsimp only [Function.comp_apply, recov, ZX]
      rw [S.correct (d (jWit f)) (hd (jWit f)) (uWit f) w, hdWit f]
      rfl
    have hcontr := pmfShannonEntropyReal_map_le (P.map ZX) recov
    rw [PMF.map_comp, hcomp, shannonEntropy_uniformFilePMF_restrict V] at hcontr
    exact hcontr
  exact ⟨hlo, zx_entropy_le_card_sum S U d⟩

/-- **Cut-set sum-rate bound**: for `2 ≤ Fintype.card W` and any `(U, d, V)` covering `V`,
`|V| ≤ |U| * M + ∑ j, S.rate (d j)`. -/
theorem cut_set_rate_sum_bound [Finite File] (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ}
    (d : Fin q → (User → File)) (hd : ∀ j, d j ∈ S.admissible)
    (V : Finset File) (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f) :
    (V.card : ℝ) ≤ (U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j) := by
  classical
  let _ : Fintype File := Fintype.ofFinite File
  have _ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hlogW : 0 < Real.log (Fintype.card W : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card W))
  obtain ⟨hlo, hhi⟩ := cut_set_entropy_bound S U d hd V hV
  exact le_of_mul_le_mul_right
    ((hlo.trans hhi).trans (card_sum_le_rate_mul_log hW S U d)) hlogW

/-- **Cut-set peak-rate bound** (with explicit `BddAbove` guard):
`|V| ≤ |U| * M + q * S.peakRate`. -/
theorem cut_set_peakRate_bound [Finite File] (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (hBdd : BddAbove (S.rate '' S.admissible))
    (U : Finset User) {q : ℕ} (d : Fin q → (User → File)) (hd : ∀ j, d j ∈ S.admissible)
    (V : Finset File) (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f) :
    (V.card : ℝ) ≤ (U.card : ℝ) * M + (q : ℝ) * S.peakRate := by
  have hsum := cut_set_rate_sum_bound hW S U d hd V hV
  have hle : ∑ j : Fin q, S.rate (d j) ≤ (q : ℝ) * S.peakRate := by
    calc
      ∑ j : Fin q, S.rate (d j) ≤ ∑ _j : Fin q, S.peakRate :=
        Finset.sum_le_sum fun j _ ↦ S.rate_le_peakRate hBdd (hd j)
      _ = (q : ℝ) * S.peakRate := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  linarith

/-- **Cut-set peak-rate bound** on finite `User` and `File`:
`|V| ≤ |U| * M + q * S.peakRate`. -/
theorem cut_set_peakRate_bound_of_finite [Finite User] [Finite File] (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ}
    (d : Fin q → (User → File)) (hd : ∀ j, d j ∈ S.admissible)
    (V : Finset File) (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f) :
    (V.card : ℝ) ≤ (U.card : ℝ) * M + (q : ℝ) * S.peakRate :=
  cut_set_peakRate_bound hW S (Set.toFinite _).bddAbove U d hd V hV

/-- **Normalized cut-set peak-rate bound** for `0 < q`:
`|V| / q - |U| * M / q ≤ S.peakRate`. -/
theorem cut_set_div_peakRate_bound [Finite File] (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (hBdd : BddAbove (S.rate '' S.admissible))
    (U : Finset User) {q : ℕ} (hq : 0 < q) (d : Fin q → (User → File))
    (hd : ∀ j, d j ∈ S.admissible) (V : Finset File)
    (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f) :
    (V.card : ℝ) / (q : ℝ) - (U.card : ℝ) * M / (q : ℝ) ≤ S.peakRate := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hle := cut_set_peakRate_bound hW S hBdd U d hd V hV
  calc
    (V.card : ℝ) / (q : ℝ) - (U.card : ℝ) * M / (q : ℝ)
      = ((V.card : ℝ) - (U.card : ℝ) * M) / (q : ℝ) := (sub_div _ _ _).symm
    _ ≤ S.peakRate := (div_le_iff₀ hq_pos).mpr (by linarith)

/-- **Homogeneous cut-set lower bound** for `K` users (`Fin K`), `N` files (`Fin N`), and full
admissible demand set `Set.univ`: for every `1 ≤ s ≤ min K N`,
`s - s * M / ↑(N / s) ≤ S.peakRate`. -/
theorem homogeneous_cut_set_bound {K N : ℕ} (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme (Fin K) (Fin N) W M) (hadm : S.admissible = Set.univ)
    {s : ℕ} (hs1 : 1 ≤ s) (hsK : s ≤ K) (hsN : s ≤ N) :
    (s : ℝ) - (s : ℝ) * M / ((N / s : ℕ) : ℝ) ≤ S.peakRate := by
  let q : ℕ := N / s
  have hq_pos : 0 < q := Nat.div_pos hsN hs1
  have hqs_le : q * s ≤ N := Nat.div_mul_le_self N s
  let U : Finset (Fin K) := Finset.univ.filter fun u : Fin K ↦ u.val < s
  let V : Finset (Fin N) := Finset.univ.filter fun f : Fin N ↦ f.val < q * s
  have hU_card : U.card = s := by
    let e : Fin s ≃ ↥U :=
      { toFun := fun i ↦ ⟨⟨i.val, i.isLt.trans_le hsK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        invFun := fun u ↦ ⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hV_card : V.card = q * s := by
    let e : Fin (q * s) ≃ ↥V :=
      { toFun := fun i ↦ ⟨⟨i.val, i.isLt.trans_le hqs_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        invFun := fun f ↦ ⟨f.val.val, (Finset.mem_filter.mp f.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hN_pos : 0 < N := lt_of_lt_of_le hs1 hsN
  let d : Fin q → (Fin K → Fin N) := fun j u ↦
    if hu : u.val < s then ⟨j.val * s + u.val, by nlinarith [j.isLt, hqs_le]⟩ else ⟨0, hN_pos⟩
  have hd : ∀ j, d j ∈ S.admissible := fun j ↦ hadm ▸ Set.mem_univ _
  have hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f := by
    intro f hf
    have hf_lt : f.val < q * s := (Finset.mem_filter.mp hf).2
    have hs_pos : 0 < s := by omega
    have hj_lt : f.val / s < q := Nat.div_lt_of_lt_mul (by linarith)
    have hu_lt : f.val % s < s := Nat.mod_lt f.val hs_pos
    refine ⟨⟨f.val / s, hj_lt⟩, ⟨f.val % s, hu_lt.trans_le hsK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt⟩, ?_⟩
    dsimp only [d]
    rw [dite_eq_left hu_lt]
    exact Fin.ext (Nat.div_add_mod' f.val s)
  have hbound := cut_set_div_peakRate_bound hW S (Set.toFinite _).bddAbove U hq_pos d hd V hV
  have hq_ne : ((q : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
  rw [hU_card, hV_card, Nat.cast_mul, mul_div_cancel_left₀ _ hq_ne] at hbound
  exact hbound

/-- **$\varepsilon$-error Fano cut-set rate bound**: for general decoders `decHat` failing with
probability at most `ε` on each `(j, u)` (`u ∈ U`) under `uniformFilePMF File W`,
`|V| * (1 - (log 2 + ε * log (|W| - 1)) / log |W|) ≤ |U| * M + ∑ j, S.rate (d j)`. -/
theorem cut_set_eps_rate_bound [Fintype File] [Nonempty W] (hW : 2 ≤ Fintype.card W)
    (S : CachingScheme User File W M) (U : Finset User) {q : ℕ}
    (d : Fin q → (User → File)) (V : Finset File)
    (hV : ∀ f ∈ V, ∃ j u, u ∈ U ∧ d j u = f)
    (decHat : (j : Fin q) → (u : User) → S.cacheType u → S.msgType (d j) → W) {ε : ℝ}
    (herr : ∀ (j : Fin q) (u : User), u ∈ U →
      ((uniformFilePMF File W).toOuterMeasure
        {w : File → W | decHat j u (S.place u w) (S.deliver (d j) w) ≠ w (d j u)}).toReal ≤ ε) :
    (V.card : ℝ) *
        (1 - (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1)) /
          Real.log (Fintype.card W : ℝ)) ≤
      (U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j) := by
  classical
  have hlogW : 0 < Real.log (Fintype.card W : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card W))
  let _ : MeasurableSpace (File → W) := ⊤
  let _ : MeasurableSpace W := ⊤
  let _ : MeasurableSpace ((∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j))) := ⊤
  have _ : MeasurableSingletonClass (File → W) := ⟨fun _ ↦ trivial⟩
  have _ : DiscreteMeasurableSpace W := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass
      ((∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j))) := ⟨fun _ ↦ trivial⟩
  let P_pmf := uniformFilePMF File W
  let P : Measure (File → W) := P_pmf.toMeasure
  let ZX : (File → W) → (∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j)) :=
    fun w ↦ (fun u ↦ S.place u.val w, fun j ↦ S.deliver (d j) w)
  let W_V : (File → W) → (V → W) := V.restrict
  have hm_ZX : Measurable ZX := fun _ _ ↦ trivial
  have hm_WV : Measurable W_V := measurable_pi_iff.mpr fun _ _ _ ↦ trivial
  have hjoint := shannonEntropyRVReal_prod_eq_right hm_WV.aemeasurable hm_ZX.aemeasurable (P := P)
  have hjoint2 := shannonEntropyRVReal_prod_eq_left hm_WV.aemeasurable hm_ZX.aemeasurable (P := P)
  have hcond_nn := condEntropyRVReal_nonneg ZX W_V P
  have h_WV_eq : shannonEntropyRVReal W_V P = (V.card : ℝ) * Real.log (Fintype.card W : ℝ) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map W_V P_pmf hm_WV, shannonEntropyReal_toMeasure]
    exact shannonEntropy_uniformFilePMF_restrict V
  have h_ZX_le : shannonEntropyRVReal ZX P ≤
      ((U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j)) * Real.log (Fintype.card W : ℝ) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map ZX P_pmf hm_ZX, shannonEntropyReal_toMeasure]
    exact (zx_entropy_le_card_sum S U d).trans (card_sum_le_rate_mul_log hW S U d)
  have hcardV : Fintype.card ↥V = V.card := Fintype.card_coe V
  let eFin : Fin V.card ≃ ↥V := (finCongr hcardV.symm).trans (Fintype.equivFin ↥V).symm
  let U_f : Fin V.card → (File → W) → W := fun k w ↦ w (eFin k).val
  let eW : (V → W) ≃ᵐ (Fin V.card → W) :=
    ⟨Equiv.piCongrLeft' (fun _ ↦ W) eFin.symm, Measurable.of_discrete, Measurable.of_discrete⟩
  have hcond_eq : condEntropyRVReal W_V ZX P = condEntropyRVReal (fun w k ↦ U_f k w) ZX P := by
    have hcomp : (fun w k ↦ U_f k w) = eW ∘ W_V := by
      funext w k
      dsimp only [Function.comp_apply, eW, U_f, W_V, Equiv.piCongrLeft'_apply]
      simp [eFin]
    rw [hcomp]
    exact (condEntropyRVReal_comp_equiv_left eW hm_WV.aemeasurable hm_ZX.aemeasurable).symm
  have hU_ae : ∀ k, AEMeasurable (U_f k) P :=
    fun k ↦ Measurable.aemeasurable (f := U_f k) fun _ _ ↦ trivial
  have hcond_sum := condEntropyRVReal_pi_fin_le_sum hU_ae hm_ZX.aemeasurable
  have hlogW1_nn : 0 ≤ Real.log ((Fintype.card W : ℝ) - 1) := by
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ Fintype.card W := by exact_mod_cast hW
    linarith
  have hper_fano : ∀ k : Fin V.card,
      condEntropyRVReal (U_f k) ZX P ≤ Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1) := by
    intro k
    have hk_mem : (eFin k).val ∈ V := (eFin k).property
    let j_k := (hV _ hk_mem).choose
    let u_k := (hV _ hk_mem).choose_spec.choose
    have hu_k : u_k ∈ U := (hV _ hk_mem).choose_spec.choose_spec.1
    have hd_k : d j_k u_k = (eFin k).val := (hV _ hk_mem).choose_spec.choose_spec.2
    let gHat : (∀ u : U, S.cacheType u) × (∀ j : Fin q, S.msgType (d j)) → W :=
      fun zx ↦ decHat j_k u_k (zx.1 ⟨u_k, hu_k⟩) (zx.2 j_k)
    have hm_gHat : Measurable gHat := fun _ _ ↦ trivial
    have hfano :=
      condEntropyRVReal_le_binEntropy_add_mul_log hW (hU_ae k) hm_ZX.aemeasurable hm_gHat
    have hpe_le : P.real {w | gHat (ZX w) ≠ U_f k w} ≤ ε := by
      have hset : {w : File → W | gHat (ZX w) ≠ U_f k w} =
          {w : File → W |
            decHat j_k u_k (S.place u_k w) (S.deliver (d j_k) w) ≠ w (d j_k u_k)} := by
        ext w; simp [gHat, ZX, U_f, hd_k]
      rw [hset, Measure.real, PMF.toMeasure_apply (p := P_pmf) (hs := trivial),
        ← PMF.toOuterMeasure_apply]
      exact herr j_k u_k hu_k
    have hbin := Real.binEntropy_le_log_two (p := P.real {w | gHat (ZX w) ≠ U_f k w})
    have hmul_le : P.real {w | gHat (ZX w) ≠ U_f k w} * Real.log ((Fintype.card W : ℝ) - 1) ≤
        ε * Real.log ((Fintype.card W : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hpe_le hlogW1_nn
    linarith
  have hcond_le : condEntropyRVReal W_V ZX P ≤
      (V.card : ℝ) * (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1)) := by
    calc
      condEntropyRVReal W_V ZX P = condEntropyRVReal (fun w k ↦ U_f k w) ZX P := hcond_eq
      _ ≤ ∑ k : Fin V.card, condEntropyRVReal (U_f k) ZX P := hcond_sum
      _ ≤ ∑ _k : Fin V.card, (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1)) :=
          Finset.sum_le_sum fun k _ ↦ hper_fano k
      _ = (V.card : ℝ) * (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmul : (V.card : ℝ) * (Real.log (Fintype.card W : ℝ) -
        (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1))) ≤
      ((U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j)) * Real.log (Fintype.card W : ℝ) := by
    linarith [hjoint, hjoint2, hcond_nn, h_WV_eq, h_ZX_le, hcond_le]
  have hdiv : (V.card : ℝ) * (Real.log (Fintype.card W : ℝ) -
        (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1))) /
        Real.log (Fintype.card W : ℝ) ≤
      (U.card : ℝ) * M + ∑ j : Fin q, S.rate (d j) :=
    (div_le_iff₀ hlogW).mpr hmul
  have hid : (V.card : ℝ) *
      (1 - (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1)) /
        Real.log (Fintype.card W : ℝ)) =
      (V.card : ℝ) * (Real.log (Fintype.card W : ℝ) -
        (Real.log 2 + ε * Real.log ((Fintype.card W : ℝ) - 1))) /
        Real.log (Fintype.card W : ℝ) := by
    field_simp [hlogW.ne']
  rw [hid]
  exact hdiv

end CutSetBounds

/-! ### Non-degenerate concrete witnesses attaining the cut-set bound -/

section Witnesses

private lemma peakRate_eq_of_rate_eq_const {User File W : Type*} [Fintype W] {M : ℝ}
    {S : CachingScheme User File W M} [Nonempty (User → File)] (hadm : S.admissible = Set.univ)
    {r₀ : ℝ} (hr : ∀ d, S.rate d = r₀) : S.peakRate = r₀ := by
  rw [CachingScheme.peakRate_def]
  have himg : S.rate '' S.admissible = {r₀} := by
    ext r; simp only [Set.mem_image, hadm, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨d, hd⟩ ↦ hd.symm.trans (hr d), fun h ↦ ⟨Classical.arbitrary _, (hr _).trans h.symm⟩⟩
  rw [himg, csSup_singleton]

/-- Uncoded broadcast caching scheme for `2` users (`Fin 2`), `3` files (`Fin 3`), binary files
`Bool`, and zero cache memory `M = 0`. -/
def uncodedBroadcastScheme : CachingScheme (Fin 2) (Fin 3) Bool 0 where
  cacheType _ := Unit
  instFintypeCache _ := inferInstance
  place _ _ := ()
  cacheBound _ := by simp
  msgType _ := Fin 2 → Bool
  instFintypeMsg _ := inferInstance
  deliver d w u := w (d u)
  decode _ u _ m := m u
  admissible := Set.univ
  correct _ _ _ _ := rfl

/-- `uncodedBroadcastScheme` has constant delivery rate `2`, peak rate `2`, and attains equality
in `homogeneous_cut_set_bound` at `s = 2`. -/
theorem uncodedBroadcastScheme_tight :
    (∀ d, uncodedBroadcastScheme.rate d = 2) ∧
      uncodedBroadcastScheme.peakRate = 2 ∧
      (2 : ℝ) - (2 : ℝ) * 0 / ((3 / 2 : ℕ) : ℝ) = uncodedBroadcastScheme.peakRate := by
  have hrate : ∀ d, uncodedBroadcastScheme.rate d = 2 := by
    intro d; rw [CachingScheme.rate_def]
    have hcard : Fintype.card (uncodedBroadcastScheme.msgType d) = 4 := by
      change Fintype.card (Fin 2 → Bool) = 4; decide
    have hW : Fintype.card Bool = 2 := Fintype.card_bool
    rw [hcard, hW, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'; field_simp [h2ne]
  have hpeak : uncodedBroadcastScheme.peakRate = 2 := peakRate_eq_of_rate_eq_const rfl hrate
  refine ⟨hrate, hpeak, by rw [hpeak]; norm_num⟩

/-- Two-user, two-file coded XOR caching scheme over `Bool × Bool` with cache capacity `M = 1`:
user `0` caches the first subfile of every file, user `1` caches the second subfile of every file,
and the server broadcasts the single XOR bit `w (d 0) .2 ^^ w (d 1) .1`. -/
def twoUserCodedXorScheme : CachingScheme (Fin 2) (Fin 2) (Bool × Bool) 1 where
  cacheType _ := Bool × Bool
  instFintypeCache _ := inferInstance
  place u w := if u = 0 then ((w 0).1, (w 1).1) else ((w 0).2, (w 1).2)
  cacheBound _ := by simp
  msgType _ := Bool
  instFintypeMsg _ := inferInstance
  deliver d w := xor (w (d 0)).2 (w (d 1)).1
  decode d u z m :=
    if u = 0 then
      (if d 0 = 0 then z.1 else z.2, xor m (if d 1 = 0 then z.1 else z.2))
    else
      (xor m (if d 0 = 0 then z.1 else z.2), if d 1 = 0 then z.1 else z.2)
  admissible := Set.univ
  correct d _ u w := by
    have hxr : ∀ a b : Bool, xor (xor a b) b = a := by decide
    have hxl : ∀ a b : Bool, xor (xor a b) a = b := by decide
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h2 u with rfl | rfl <;> rcases h2 (d 0) with h0 | h0 <;>
      rcases h2 (d 1) with h1 | h1 <;> simp [h0, h1, hxr, hxl]

/-- `twoUserCodedXorScheme` has constant delivery rate `1 / 2`, peak rate `1 / 2`, and attains
exact equality in `homogeneous_cut_set_bound` at `s = 1` (`1 - 1 * 1 / ↑(2 / 1) = 1 / 2`). -/
theorem twoUserCodedXorScheme_tight :
    (∀ d, twoUserCodedXorScheme.rate d = 1 / 2) ∧
      twoUserCodedXorScheme.peakRate = 1 / 2 ∧
      (1 : ℝ) - (1 : ℝ) * 1 / ((2 / 1 : ℕ) : ℝ) = twoUserCodedXorScheme.peakRate := by
  have hrate : ∀ d, twoUserCodedXorScheme.rate d = 1 / 2 := by
    intro d; rw [CachingScheme.rate_def]
    have hcard : Fintype.card (twoUserCodedXorScheme.msgType d) = 2 := Fintype.card_bool
    have hW : Fintype.card (Bool × Bool) = 4 := by decide
    rw [hcard, hW, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'; field_simp [h2ne]
  have hpeak : twoUserCodedXorScheme.peakRate = 1 / 2 := peakRate_eq_of_rate_eq_const rfl hrate
  refine ⟨hrate, hpeak, by rw [hpeak]; norm_num⟩

/-- Two-user, two-file deduplicating broadcast scheme over `Bool` with `M = 0`: when both users
request the same file (`d 0 = d 1`) a single bit is broadcast; otherwise both bits are sent. -/
def dedupBroadcastScheme : CachingScheme (Fin 2) (Fin 2) Bool 0 where
  cacheType _ := Unit
  instFintypeCache _ := inferInstance
  place _ _ := ()
  cacheBound _ := by simp
  msgType d := Fin (if d 0 = d 1 then 1 else 2) → Bool
  instFintypeMsg _ := inferInstance
  deliver d w i := w (d ⟨i.val, by have hi := i.isLt; split_ifs at hi <;> omega⟩)
  decode d u _ m :=
    if h : d 0 = d 1 then m ⟨0, by simp [h]⟩
    else m ⟨u.val, by rw [ite_eq_right h]; exact u.isLt⟩
  admissible := Set.univ
  correct d _ u w := by
    dsimp only
    by_cases h : d 0 = d 1
    · rw [dite_eq_left h]
      fin_cases u <;> simp [h]
    · rw [dite_eq_right h]

/-- `dedupBroadcastScheme` achieves `uniformAvgRate = 3 / 2 < 2 = peakRate` over full user
demand sets `Set.univ`. -/
theorem dedupBroadcastScheme_uniformAvgRate_lt_peakRate
    (hne : ∀ _ : Fin 2, (Set.univ : Set (Fin 2)).Nonempty := fun _ ↦ ⟨0, Set.mem_univ _⟩) :
    dedupBroadcastScheme.uniformAvgRate (fun _ ↦ Set.univ) hne = 3 / 2 ∧
      dedupBroadcastScheme.peakRate = 2 ∧
      dedupBroadcastScheme.uniformAvgRate (fun _ ↦ Set.univ) hne <
        dedupBroadcastScheme.peakRate := by
  have hrate : ∀ d : Fin 2 → Fin 2,
      dedupBroadcastScheme.rate d = if d 0 = d 1 then 1 else 2 := by
    intro d
    rw [CachingScheme.rate_def]
    have hW : Fintype.card Bool = 2 := Fintype.card_bool
    have h2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    by_cases h : d 0 = d 1
    · have hcard : Fintype.card (dedupBroadcastScheme.msgType d) = 2 := by
        change Fintype.card (Fin (if d 0 = d 1 then 1 else 2) → Bool) = 2
        rw [Fintype.card_fun, ite_eq_left h, Fintype.card_fin, Fintype.card_bool]; norm_num
      rw [hcard, hW, show ((2 : ℕ) : ℝ) = 2 by norm_num, div_self h2ne, ite_eq_left h]
    · have hcard : Fintype.card (dedupBroadcastScheme.msgType d) = 4 := by
        change Fintype.card (Fin (if d 0 = d 1 then 1 else 2) → Bool) = 4
        rw [Fintype.card_fun, ite_eq_right h, Fintype.card_fin, Fintype.card_bool]; norm_num
      rw [hcard, hW, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
        show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.log_pow, Nat.cast_ofNat, ite_eq_right h]
      field_simp [h2ne]
  have havg : dedupBroadcastScheme.uniformAvgRate (fun _ ↦ Set.univ) hne = 3 / 2 := by
    let _ : Fin 2 → Fintype (↥(Set.univ : Set (Fin 2))) := fun _ ↦ Set.fintypeUniv
    rw [CachingScheme.uniformAvgRate_eq_sum]
    let eU : (Fin 2 → Fin 2) ≃ (Fin 2 → ↥(Set.univ : Set (Fin 2))) :=
      ⟨fun d u ↦ ⟨d u, Set.mem_univ _⟩, fun d u ↦ (d u).val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e₂ : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      ⟨fun d ↦ (d 0, d 1), fun p i ↦ if i = 0 then p.1 else p.2,
        fun d ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← eU.sum_comp, ← e₂.symm.sum_comp]
    have hsum_val :
        (∑ p : Fin 2 × Fin 2, dedupBroadcastScheme.rate fun u ↦ (eU (e₂.symm p) u).val) = 6 := by
      change (∑ p : Fin 2 × Fin 2, dedupBroadcastScheme.rate (e₂.symm p)) = 6
      simp_rw [hrate]
      rw [Fintype.sum_prod_type]
      simp [e₂, Fin.sum_univ_two]
      norm_num
    have hprod : (∏ _u : Fin 2, (Fintype.card ↥(Set.univ : Set (Fin 2)) : ℝ)) = 4 := by
      simp
      norm_num
    rw [hsum_val, hprod]
    norm_num
  have hpeak : dedupBroadcastScheme.peakRate = 2 := by
    rw [CachingScheme.peakRate_def]
    let d₀ : Fin 2 → Fin 2 := fun u ↦ if u = 0 then 0 else 1
    have hd₀ : dedupBroadcastScheme.rate d₀ = 2 := by
      rw [hrate, ite_eq_right (by decide : d₀ 0 ≠ d₀ 1)]
    refine le_antisymm (csSup_le ⟨2, ⟨d₀, Set.mem_univ _, hd₀⟩⟩ ?_)
      (le_csSup (Set.toFinite _).bddAbove ⟨d₀, Set.mem_univ _, hd₀⟩)
    rintro r ⟨d, _, rfl⟩
    rw [hrate]
    split_ifs <;> norm_num
  refine ⟨havg, hpeak, ?_⟩
  rw [havg, hpeak]; norm_num

end Witnesses

end PaperLib.InformationTheory

end
