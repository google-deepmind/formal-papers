module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Descriptive.StrongMeasureZero
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.FunctionFamily
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Sequences

/-!
# Property $(\gamma)$, Rothberger Spaces, Absolute Measure Zero, and Galvin--Miller

Layer 3 theory of topological $\gamma$-sets, Rothberger spaces, absolute measure zero sets on
$\mathbb{R}$, Booth's lemma, and the Galvin--Miller theorem under Martin's Axiom:

- `Topology.HasGammaProperty`, `Topology.IsRothbergerSpace`, and
  `MeasureTheory.IsAbsoluteMeasureZero` with `_def`/`_iff` APIs, sequential $\gamma$-set
  characterization, $\sigma$-ideal closure, and Bukovský's Theorem 8.2 intrinsic characterization
  `MeasureTheory.isAbsoluteMeasureZero_iff_forall_subtype_measure_eq_zero`.
- **Gerlits--Nagy theorem**: `Topology.HasGammaProperty.frechetUrysohnSpace_continuousRealFuns`
  (for $T_1$ spaces) and `Topology.frechetUrysohnSpace_continuousRealFuns_iff_hasGammaProperty`
  (for $T_{3.5}$ spaces).
- **Covering and measure hierarchy**: `HasGammaProperty` $\Rightarrow$ `IsRothbergerSpace`
  $\Rightarrow$ `Descriptive.IsStrongMeasureZeroReal` $\Rightarrow$ `IsAbsoluteMeasureZero`.
- **Booth's lemma and Galvin--Miller**: `Forcing.HasStrongFinInter`,
  `Forcing.exists_pseudoIntersection_of_martinsAxiom`, `Topology.hasGammaProperty_of_martinsAxiom`,
  and `MA` / `MA + ¬CH` corollaries for subsets of $\mathbb{R}$ below $\mathfrak{c}$ and of size
  $\aleph_1$, plus `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Topology.HasGammaProperty`, `Topology.hasGammaProperty_iff_exists_injective_seq`,
  `Topology.HasGammaProperty.of_countable`, `Topology.IsRothbergerSpace`,
  `Topology.IsRothbergerSpace.of_countable`, `Topology.not_isRothbergerSpace_empty`
- `MeasureTheory.IsAbsoluteMeasureZero`, `MeasureTheory.isAbsoluteMeasureZero_empty`,
  `MeasureTheory.isAbsoluteMeasureZero_singleton`, `MeasureTheory.IsAbsoluteMeasureZero.mono`,
  `MeasureTheory.IsAbsoluteMeasureZero.iUnion`, `Set.Countable.isAbsoluteMeasureZero`,
  `MeasureTheory.isAbsoluteMeasureZero_iff_forall_subtype_measure_eq_zero`
- `Topology.HasGammaProperty.frechetUrysohnSpace_continuousRealFuns`,
  `Topology.frechetUrysohnSpace_continuousRealFuns_imp_hasGammaProperty`,
  `Topology.frechetUrysohnSpace_continuousRealFuns_iff_hasGammaProperty`
- `Topology.HasGammaProperty.isRothbergerSpace`,
  `Topology.IsRothbergerSpace.isStrongMeasureZeroReal`,
  `Descriptive.IsStrongMeasureZeroReal.isAbsoluteMeasureZero`,
  `Topology.HasGammaProperty.isAbsoluteMeasureZero`,
  `Topology.frechetUrysohnSpace_continuousRealFuns_imp_isAbsoluteMeasureZero`
- `Forcing.HasStrongFinInter`, `Forcing.exists_pseudoIntersection_of_martinsAxiom`,
  `Topology.hasGammaProperty_of_martinsAxiom`, `Topology.hasGammaProperty_of_martinsAxiomFull`,
  `Topology.hasGammaProperty_and_frechetUrysohn_of_martinsAxiomFull`,
  `Topology.hasGammaProperty_of_martinsAxiomFull_not_ch`,
  `Topology.hasGammaProperty_and_frechetUrysohn_of_mk_eq_aleph_one`

## References

* Vladislav V. Maksimov, Evgenii A. Reznichenko, *When are metrizable linear subspaces of
  topological vector spaces finite-dimensional?*, arXiv:2610.30800 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u

open Filter Set
open scoped Topology ENNReal NNReal Function

/-! ### Property $(\gamma)$, Rothberger spaces, and countable spaces -/

namespace Topology

/-- A topological space $X$ has **property $(\gamma)$** (`HasGammaProperty X`, i.e., $X$ is a
$\gamma$-set) if every open $\omega$-cover of $X$ contains an open $\gamma$-subcover. -/
def HasGammaProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 ∈ omegaOpenCovers X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaOpenCovers X

/-- Definitional equality unfolding `Topology.HasGammaProperty`. -/
theorem hasGammaProperty_def (X : Type*) [TopologicalSpace X] :
    HasGammaProperty X = (∀ 𝒰 ∈ omegaOpenCovers X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaOpenCovers X) := rfl

/-- Defining equivalence for `Topology.HasGammaProperty`. -/
@[simp, grind =]
theorem hasGammaProperty_iff {X : Type*} [TopologicalSpace X] :
    HasGammaProperty X ↔ ∀ 𝒰 ∈ omegaOpenCovers X, ∃ 𝒱 ⊆ 𝒰, 𝒱 ∈ gammaOpenCovers X := Iff.rfl

/-- Sequential characterization of `HasGammaProperty X`: every open $\omega$-cover $\mathcal{U}$
admits an injective sequence $U : \mathbb{N} \to \mathcal{U}$ eventually containing every point. -/
theorem hasGammaProperty_iff_exists_injective_seq {X : Type*} [TopologicalSpace X] :
    HasGammaProperty X ↔
      ∀ 𝒰 ∈ omegaOpenCovers X,
        ∃ U : ℕ → Set X, Function.Injective U ∧ (∀ n, U n ∈ 𝒰) ∧
          ∀ x : X, ∀ᶠ n in atTop, x ∈ U n := by
  refine ⟨fun hγ 𝒰 h𝒰 ↦ ?_, fun hseq 𝒰 h𝒰 ↦ ?_⟩
  · obtain ⟨𝒱, h𝒱sub, h𝒱⟩ := hγ 𝒰 h𝒰
    obtain ⟨U, hU_inj, hU_rng, hU_evt⟩ :=
      (mem_gammaOpenCovers_iff.mp h𝒱).2.exists_injective_seq_eventually_mem
    exact ⟨U, hU_inj, fun n ↦ h𝒱sub (hU_rng ⟨n, rfl⟩), hU_evt⟩
  · obtain ⟨U, hU_inj, hU_mem, hU_evt⟩ := hseq 𝒰 h𝒰
    obtain ⟨h𝒰_open, h𝒰_om⟩ := mem_omegaOpenCovers_iff.mp h𝒰
    have h𝒰_univ : univ ∉ 𝒰 := (isProperCover_iff.mp (isOmegaCover_iff.mp h𝒰_om).1).2
    have hU_sub : range U ⊆ 𝒰 := by rintro _ ⟨n, rfl⟩; exact hU_mem n
    exact ⟨range U, hU_sub, mem_gammaOpenCovers_iff.mpr ⟨fun V hV ↦ h𝒰_open V (hU_sub hV),
      isGammaCover_range_of_injective_eventually_mem hU_inj
        (fun n hEq ↦ h𝒰_univ (hEq ▸ hU_mem n)) hU_evt⟩⟩

/-- Every countable topological space has property $(\gamma)$. -/
theorem HasGammaProperty.of_countable {X : Type*} [TopologicalSpace X] [Countable X] :
    HasGammaProperty X := by
  classical
  rw [hasGammaProperty_iff_exists_injective_seq]
  intro 𝒰 h𝒰
  obtain ⟨_, h𝒰_om⟩ := mem_omegaOpenCovers_iff.mp h𝒰
  rcases isEmpty_or_nonempty X with _ | _
  · exact absurd (Set.toFinite 𝒰) h𝒰_om.infinite
  · obtain ⟨e, he_surj⟩ := exists_surjective_nat X
    have hstep : ∀ (n : ℕ) (S : Finset (Set X)), ∃ U ∈ 𝒰, U ∉ S ∧ ∀ k ≤ n, e k ∈ U := fun n S ↦ by
      obtain ⟨U, ⟨hU𝒰, hUS⟩, hsub⟩ :=
        (isOmegaCover_iff.mp (h𝒰_om.diff_finite S.finite_toSet)).2 ((Finset.range (n + 1)).image e)
      refine ⟨U, hU𝒰, by simpa using hUS, fun k hk ↦ hsub ?_⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
    let G : ℕ → Finset (Set X) := Nat.rec ∅ fun n S ↦ insert (hstep n S).choose S
    let U : ℕ → Set X := fun n ↦ (hstep n (G n)).choose
    have hU_spec : ∀ n, U n ∈ 𝒰 ∧ U n ∉ G n ∧ ∀ k ≤ n, e k ∈ U n :=
      fun n ↦ (hstep n (G n)).choose_spec
    have hG_mono : ∀ ⦃m n⦄, m ≤ n → G m ⊆ G n := fun m n hmn ↦ by
      induction hmn with
      | refl => exact Subset.rfl
      | step _ ih => exact ih.trans (Finset.subset_insert _ _)
    have hmem_G : ∀ ⦃m n⦄, m < n → U m ∈ G n := fun m n hmn ↦
      hG_mono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self (U m) (G m))
    refine ⟨U, fun a b hab ↦ ?_, fun n ↦ (hU_spec n).1, fun x ↦ ?_⟩
    · rcases lt_trichotomy a b with h | rfl | h
      · exact absurd (hab ▸ hmem_G h) (hU_spec b).2.1
      · rfl
      · exact absurd (hab.symm ▸ hmem_G h) (hU_spec a).2.1
    · obtain ⟨k, rfl⟩ := he_surj x
      exact eventually_atTop.mpr ⟨k, fun n hn ↦ (hU_spec n).2.2 k hn⟩

/-- A topological space $X$ is a **Rothberger space** (`IsRothbergerSpace X`, property $C''$) if
for every sequence $\langle \mathcal{U}_n \rangle_{n \in \mathbb{N}}$ of open covers of $X$ there
exist $U_n \in \mathcal{U}_n$ with $\bigcup_{n} U_n = X$. -/
def IsRothbergerSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ⋃ n, U n = univ

/-- Definitional equality unfolding `Topology.IsRothbergerSpace`. -/
theorem isRothbergerSpace_def (X : Type*) [TopologicalSpace X] :
    IsRothbergerSpace X =
      (∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
        ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ⋃ n, U n = univ) := rfl

/-- Defining equivalence for `Topology.IsRothbergerSpace`. -/
@[simp, grind =]
theorem isRothbergerSpace_iff {X : Type*} [TopologicalSpace X] :
    IsRothbergerSpace X ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ) →
        ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ ⋃ n, U n = univ := Iff.rfl

/-- Every countable nonempty topological space is a Rothberger space. -/
theorem IsRothbergerSpace.of_countable {X : Type*} [TopologicalSpace X] [Countable X]
    [Nonempty X] : IsRothbergerSpace X := by
  intro 𝒰 h𝒰
  obtain ⟨e, he_surj⟩ := exists_surjective_nat X
  choose U hU_mem hU_cov using fun n ↦ mem_sUnion.mp ((h𝒰 n).2.symm ▸ mem_univ (e n))
  refine ⟨U, hU_mem, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he_surj x
  exact mem_iUnion.mpr ⟨n, hU_cov n⟩

/-- The empty space fails `IsRothbergerSpace` (witnessing the `[Nonempty X]` hypothesis of
`HasGammaProperty.isRothbergerSpace`, whereas `HasGammaProperty Empty` holds vacuously). -/
theorem not_isRothbergerSpace_empty : ¬ IsRothbergerSpace Empty := fun h ↦ by
  obtain ⟨U, hU, _⟩ := h (fun _ ↦ ∅) fun _ ↦ ⟨fun _ h' ↦ False.elim h', by ext x; exact x.elim⟩
  exact hU 0

end Topology

/-! ### Absolute measure zero and Bukovský's Theorem 8.2 -/

namespace MeasureTheory

/-- A subset $X \subseteq \mathbb{R}$ has **absolute measure zero** (`IsAbsoluteMeasureZero X`) if
every finite Borel measure on $\mathbb{R}$ vanishing on singletons assigns outer measure zero to
$X$. -/
def IsAbsoluteMeasureZero (X : Set ℝ) : Prop :=
  ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullSingletonClass μ → μ X = 0

/-- Definitional equality unfolding `MeasureTheory.IsAbsoluteMeasureZero`. -/
theorem isAbsoluteMeasureZero_def (X : Set ℝ) :
    IsAbsoluteMeasureZero X =
      (∀ μ : Measure ℝ, IsFiniteMeasure μ → NullSingletonClass μ → μ X = 0) := rfl

/-- Defining equivalence for `MeasureTheory.IsAbsoluteMeasureZero`. -/
@[simp, grind =]
theorem isAbsoluteMeasureZero_iff {X : Set ℝ} :
    IsAbsoluteMeasureZero X ↔
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullSingletonClass μ → μ X = 0 := Iff.rfl

/-- The empty subset of $\mathbb{R}$ has absolute measure zero. -/
@[grind .]
theorem isAbsoluteMeasureZero_empty : IsAbsoluteMeasureZero (∅ : Set ℝ) :=
  fun _ _ _ ↦ measure_empty

/-- Every singleton subset of $\mathbb{R}$ has absolute measure zero. -/
@[grind .]
theorem isAbsoluteMeasureZero_singleton (x : ℝ) : IsAbsoluteMeasureZero ({x} : Set ℝ) :=
  fun _ _ _ ↦ measure_singleton x

/-- Downward monotonicity of `IsAbsoluteMeasureZero`. -/
theorem IsAbsoluteMeasureZero.mono {X Y : Set ℝ} (hY : IsAbsoluteMeasureZero Y) (hXY : X ⊆ Y) :
    IsAbsoluteMeasureZero X := fun μ hfin hatom ↦ measure_mono_null hXY (hY μ hfin hatom)

/-- Countable union closure of `IsAbsoluteMeasureZero`. -/
theorem IsAbsoluteMeasureZero.iUnion {X : ℕ → Set ℝ} (hX : ∀ n, IsAbsoluteMeasureZero (X n)) :
    IsAbsoluteMeasureZero (⋃ n, X n) :=
  fun μ hfin hatom ↦ measure_iUnion_null fun n ↦ hX n μ hfin hatom

/-- Every countable subset of $\mathbb{R}$ has absolute measure zero. -/
theorem _root_.Set.Countable.isAbsoluteMeasureZero {X : Set ℝ} (hX : X.Countable) :
    IsAbsoluteMeasureZero X := fun μ _ _ ↦ hX.measure_zero μ

/-- **Bukovský's intrinsic characterization**: a subset $X \subseteq \mathbb{R}$ has absolute
measure zero if and only if every finite atomless (`NullSingletonClass`) Borel measure on the
subspace $X$ is the zero measure. -/
theorem isAbsoluteMeasureZero_iff_forall_subtype_measure_eq_zero {X : Set ℝ} :
    IsAbsoluteMeasureZero X ↔
      ∀ ν : Measure X, IsFiniteMeasure ν → NullSingletonClass ν → ν = 0 := by
  constructor
  · intro hX ν hfin hatom
    let μ : Measure ℝ := ν.map (Subtype.val : X → ℝ)
    have hμ_fin : IsFiniteMeasure μ := ⟨by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ]
      exact measure_lt_top ν univ⟩
    have hμ_atom : NullSingletonClass μ := ⟨fun r ↦ by
      rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton r)]
      exact (Set.Subsingleton.preimage (subsingleton_singleton (a := r))
        Subtype.val_injective).measure_zero ν⟩
    obtain ⟨t, hXt, ht_meas, hμt⟩ := exists_measurable_superset_of_null (hX μ hμ_fin hμ_atom)
    have hpre : (Subtype.val : X → ℝ) ⁻¹' t = univ := eq_univ_iff_forall.mpr fun x ↦ hXt x.property
    exact Measure.measure_univ_eq_zero.mp <| by
      rw [← hpre, ← Measure.map_apply measurable_subtypeVal ht_meas, hμt]
  · intro hsub μ hfin hatom
    let m : ∀ A : Set X, MeasurableSet A → ℝ≥0∞ := fun A _ ↦ μ (Subtype.val '' A)
    have mU : ∀ ⦃A : ℕ → Set X⦄ (hA : ∀ n, MeasurableSet (A n)),
        Pairwise (Disjoint on A) →
          m (⋃ n, A n) (MeasurableSet.iUnion hA) = ∑' n, m (A n) (hA n) := by
      intro A hA hdisj
      choose B hB_meas hB_eq using fun n ↦ (hA n : ∃ B : Set ℝ, MeasurableSet B ∧ _ = A n)
      let B' : ℕ → Set ℝ := disjointed B
      have hB'_meas : ∀ n, MeasurableSet (B' n) := MeasurableSet.disjointed hB_meas
      have hB'_inter : ∀ n, B' n ∩ X = Subtype.val '' A n := fun n ↦ by
        ext r; constructor
        · rintro ⟨hrB', hrX⟩
          exact ⟨⟨r, hrX⟩, by rw [← hB_eq n]; exact disjointed_subset B n hrB', rfl⟩
        · rintro ⟨⟨x, hxX⟩, hxA, rfl⟩
          refine ⟨?_, hxX⟩
          change x ∈ B n \ (Finset.Iio n).sup B
          simp only [Set.mem_sdiff, Finset.sup_eq_iSup, Set.iSup_eq_iUnion, Set.mem_iUnion,
            Finset.mem_Iio, not_exists]
          refine ⟨by simpa [← hB_eq n] using hxA, fun k hk hxk ↦ ?_⟩
          exact Disjoint.le_bot (hdisj hk.ne) ⟨by simpa [← hB_eq k] using hxk, hxA⟩
      have hU_eq : Subtype.val '' (⋃ n, A n) = (⋃ n, B' n) ∩ X := by
        rw [image_iUnion, iUnion_inter]; exact iUnion_congr fun n ↦ (hB'_inter n).symm
      dsimp only [m]
      rw [hU_eq, ← Measure.restrict_apply (MeasurableSet.iUnion hB'_meas),
        measure_iUnion (disjoint_disjointed B) hB'_meas]
      exact tsum_congr fun n ↦ by rw [Measure.restrict_apply (hB'_meas n), hB'_inter n]
    let ν : Measure X := Measure.ofMeasurable m (by simp [m]) mU
    have hν_apply : ∀ A : Set X, MeasurableSet A → ν A = μ (Subtype.val '' A) :=
      fun A hA ↦ Measure.ofMeasurable_apply A hA
    have hν_fin : IsFiniteMeasure ν := ⟨by
      rw [hν_apply univ MeasurableSet.univ, Subtype.coe_image_univ]
      exact (measure_mono (subset_univ X)).trans_lt (measure_lt_top μ univ)⟩
    have hν_atom : NullSingletonClass ν := ⟨fun x ↦ by
      rw [hν_apply {x} (measurableSet_singleton x), image_singleton]; exact measure_singleton x.val⟩
    have huniv : ν univ = 0 := by simp [hsub ν hν_fin hν_atom]
    rwa [hν_apply univ MeasurableSet.univ, Subtype.coe_image_univ] at huniv

end MeasureTheory

/-! ### Gerlits--Nagy theorem -/

namespace Topology

private lemma tendsto_atTop_of_eventually_ne {n : ℕ → ℕ}
    (hne : ∀ m : ℕ, ∀ᶠ k in atTop, n k ≠ m) : Tendsto n atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun N ↦ ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((eventually_all_finset (Finset.range N)).mpr fun m _ ↦ hne m)
  refine ⟨K, fun k hk ↦ by_contra fun hlt ↦
    hK k hk (n k) (Finset.mem_range.mpr (not_le.mp hlt)) rfl⟩

private lemma mem_closure_continuousRealFuns_iff {X : Type*} [TopologicalSpace X]
    {s : Set (continuousRealFuns X)} {g : continuousRealFuns X} :
    g ∈ closure s ↔
      ∀ (F : Finset X) (ε : ℝ), 0 < ε →
        ∃ f ∈ s, ∀ y ∈ F, |(f : X → ℝ) y - (g : X → ℝ) y| < ε := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro hg F ε hε
    have hV : {h : X → ℝ | ∀ y ∈ F, |h y - (g : X → ℝ) y| < ε} ∈ nhds (g : X → ℝ) := by
      rw [nhds_pi, Filter.mem_pi]
      exact ⟨(F : Set X), F.finite_toSet, fun y ↦ Metric.ball ((g : X → ℝ) y) ε,
        fun y ↦ Metric.ball_mem_nhds _ hε, fun h hh y hy ↦ by simpa [Real.dist_eq] using hh y hy⟩
    obtain ⟨f, hfV, hfs⟩ := hg _ (continuous_subtypeVal.continuousAt.preimage_mem_nhds hV)
    exact ⟨f, hfs, hfV⟩
  · intro hall t ht
    obtain ⟨S, hS, hSub⟩ := mem_comap.mp (nhds_induced Subtype.val g ▸ ht)
    have hS0 : (fun h : X → ℝ ↦ h + (g : X → ℝ)) ⁻¹' S ∈ nhds (0 : X → ℝ) := by
      have hcont : ContinuousAt (fun h : X → ℝ ↦ h + (g : X → ℝ)) 0 :=
        (continuous_id.add continuous_const).continuousAt
      simpa using hcont.preimage_mem_nhds (by simpa using hS)
    obtain ⟨F, ε, hε, hFsub⟩ := mem_nhds_zero_pi_iff.mp hS0
    obtain ⟨f, hfs, hfF⟩ := hall F ε hε
    have hdiff : (f : X → ℝ) - (g : X → ℝ) ∈ prodZeroBasicNhds F ε :=
      mem_prodZeroBasicNhds_iff.mpr hfF
    exact ⟨f, hSub (by simpa [sub_add_cancel] using hFsub hdiff), hfs⟩

/-- **Gerlits--Nagy Theorem (forward direction)**: for every $T_1$ space $X$, property $(\gamma)$
implies that $\mathrm{C}_p(X)$ is a Fréchet--Urysohn space. -/
theorem HasGammaProperty.frechetUrysohnSpace_continuousRealFuns {X : Type*} [TopologicalSpace X]
    [T1Space X] (hγ : HasGammaProperty X) : FrechetUrysohnSpace (continuousRealFuns X) := by
  rcases finite_or_infinite X with _ | _
  · have : Fintype X := Fintype.ofFinite X; infer_instance
  · refine ⟨fun s g hg ↦ ?_⟩
    let x : ℕ → X := Infinite.natEmbedding X
    have hx_inj : Function.Injective x := (Infinite.natEmbedding X).injective
    let 𝒲 : Set (Set X) :=
      {W | ∃ (n : ℕ) (f : continuousRealFuns X), f ∈ s ∧
        W = {y : X | |(f : X → ℝ) y - (g : X → ℝ) y| < 1 / (n + 1 : ℝ)} \ {x n}}
    have h𝒲 : 𝒲 ∈ omegaOpenCovers X := by
      refine mem_omegaOpenCovers_iff.mpr ⟨?_, isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
        ⟨isUnrestrictedOmegaCover_iff.mpr fun F ↦ ?_, ?_⟩⟩
      · rintro _ ⟨n, f, _, rfl⟩
        exact (isOpen_lt ((mem_continuousRealFuns_iff.mp f.property).sub
          (mem_continuousRealFuns_iff.mp g.property)).abs continuous_const).sdiff isClosed_singleton
      · obtain ⟨n, hn⟩ := (infinite_univ.sdiff (F.finite_toSet.preimage hx_inj.injOn)).nonempty
        obtain ⟨f, hfs, hfF⟩ :=
          mem_closure_continuousRealFuns_iff.mp hg F (1 / (n + 1 : ℝ)) (by positivity)
        exact ⟨_, ⟨n, f, hfs, rfl⟩, fun y hy ↦ ⟨hfF y hy, fun hEq ↦ hn.2 <| by
          rw [mem_singleton_iff] at hEq; exact mem_preimage.mpr (hEq ▸ hy)⟩⟩
      · rintro ⟨n, f, _, hEq⟩
        have hmem : x n ∈ {y : X | |(f : X → ℝ) y - (g : X → ℝ) y| < 1 / (n + 1 : ℝ)} \ {x n} := by
          rw [← hEq]; trivial
        exact hmem.2 rfl
    obtain ⟨W, _, hW_mem, hW_evt⟩ := hasGammaProperty_iff_exists_injective_seq.mp hγ 𝒲 h𝒲
    choose n u hu_s hW_eq using hW_mem
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_of_eventually_ne fun m ↦ (hW_evt (x m)).mono fun k hk hnm ↦ by
        rw [hW_eq k, hnm] at hk; exact hk.2 rfl
    refine ⟨u, hu_s, IsInducing.subtypeVal.tendsto_nhds_iff.mpr <| tendsto_pi_nhds.mpr fun y ↦
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ :=
      eventually_atTop.mp ((hW_evt y).and (hn_top.eventually (eventually_ge_atTop N)))
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hyW, hNk⟩ := hK k hk
    rw [hW_eq k] at hyW
    have hinv : (1 : ℝ) / (n k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNk 1)
    rw [Real.dist_eq]; exact lt_trans (lt_of_lt_of_le hyW.1 hinv) hN

/-- **Gerlits--Nagy Theorem (converse direction)**: for every completely regular space $X$, if
$\mathrm{C}_p(X)$ is Fréchet--Urysohn, then $X$ has property $(\gamma)$. -/
theorem frechetUrysohnSpace_continuousRealFuns_imp_hasGammaProperty {X : Type*}
    [TopologicalSpace X] [CompletelyRegularSpace X]
    (hfu : FrechetUrysohnSpace (continuousRealFuns X)) : HasGammaProperty X := by
  intro 𝒰 h𝒰
  obtain ⟨h𝒰_open, h𝒰_om⟩ := mem_omegaOpenCovers_iff.mp h𝒰
  obtain ⟨h𝒰_prop, h𝒰_fin⟩ := isOmegaCover_iff.mp h𝒰_om
  have h𝒰_univ : univ ∉ 𝒰 := (isProperCover_iff.mp h𝒰_prop).2
  let s : Set (continuousRealFuns X) := {f | ∃ U ∈ 𝒰, ∀ y ∉ U, (f : X → ℝ) y = 1}
  let g0 : continuousRealFuns X := ⟨0, mem_continuousRealFuns_iff.mpr continuous_const⟩
  have hg0 : g0 ∈ closure s := mem_closure_continuousRealFuns_iff.mpr fun F ε hε ↦ by
    obtain ⟨U, hU𝒰, hFU⟩ := h𝒰_fin F
    choose φ hφ_cont hφ_zero hφ_one using fun y : F ↦
      CompletelyRegularSpace.completely_regular_isOpen y.val U (h𝒰_open U hU𝒰) (hFU y.property)
    let fFun : X → ℝ := fun x ↦ ∏ y ∈ F.attach, (φ y x : ℝ)
    refine ⟨⟨fFun, mem_continuousRealFuns_iff.mpr <|
      continuous_finsetProd F.attach fun y _ ↦ continuous_subtypeVal.comp (hφ_cont y)⟩,
      ⟨U, hU𝒰, fun z hz ↦ Finset.prod_eq_one fun w _ ↦ congrArg Subtype.val (hφ_one w hz)⟩,
      fun y hy ↦ ?_⟩
    have hf0 : fFun y = 0 :=
      Finset.prod_eq_zero (Finset.mem_attach F ⟨y, hy⟩) (congrArg Subtype.val (hφ_zero ⟨y, hy⟩))
    simpa [g0, hf0] using hε
  obtain ⟨u, hu_s, hu_tend⟩ := hfu.closure_subset_seqClosure s hg0
  choose U hU_mem hU_one using hu_s
  have hevt : ∀ y : X, ∀ᶠ k in atTop, y ∈ U k := fun y ↦ by
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp
      (tendsto_pi_nhds.mp (IsInducing.subtypeVal.tendsto_nhds_iff.mp hu_tend) y) 1 zero_lt_one
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ by_contra fun hyU ↦ ?_⟩
    have hdist : dist ((u k : X → ℝ) y) (0 : ℝ) < 1 := hK k hk
    rw [hU_one k y hyU, Real.dist_eq, sub_zero, abs_one] at hdist
    exact lt_irrefl (1 : ℝ) hdist
  have hU_sub : range U ⊆ 𝒰 := by rintro _ ⟨k, rfl⟩; exact hU_mem k
  exact ⟨range U, hU_sub, mem_gammaOpenCovers_iff.mpr ⟨fun V hV ↦ h𝒰_open V (hU_sub hV),
    isGammaCover_range_of_eventually_mem (fun k hEq ↦ h𝒰_univ (hEq ▸ hU_mem k)) hevt⟩⟩

/-- **Gerlits--Nagy Theorem**: for every $T_{3.5}$ (Tychonoff) space $X$, $\mathrm{C}_p(X)$ is
Fréchet--Urysohn if and only if $X$ has property $(\gamma)$. -/
theorem frechetUrysohnSpace_continuousRealFuns_iff_hasGammaProperty {X : Type*}
    [TopologicalSpace X] [T35Space X] :
    FrechetUrysohnSpace (continuousRealFuns X) ↔ HasGammaProperty X :=
  ⟨frechetUrysohnSpace_continuousRealFuns_imp_hasGammaProperty,
    HasGammaProperty.frechetUrysohnSpace_continuousRealFuns⟩

/-! ### Covering and measure hierarchy -/

private def triNum (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma triNum_succ (k : ℕ) : triNum (k + 1) = triNum k + (k + 1) := by
  dsimp only [triNum]
  rw [show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

private lemma triNum_strictMono : StrictMono triNum :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [triNum_succ]; omega

private def triBlock (k : ℕ) : Finset ℕ := Finset.Ico (triNum k) (triNum (k + 1))

private lemma disjoint_triBlock {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (triBlock k₁) (triBlock k₂) := by
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  simp only [triBlock, Finset.mem_Ico] at hi₁ hi₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : triNum (k₁ + 1) ≤ triNum k₂ := triNum_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : triNum (k₂ + 1) ≤ triNum k₁ := triNum_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

private lemma exists_strictMono_comp_of_tendsto_atTop {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (k ∘ φ) := by
  have hstep : ∀ n : ℕ, ∃ m > n, k n < k m := fun n ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hk.eventually (eventually_gt_atTop (k n)))
    exact ⟨max (n + 1) M, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
      hM _ (le_max_right _ _)⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  exact ⟨φ, strictMono_nat_of_lt_succ fun j ↦ (hstep (φ j)).choose_spec.1,
    strictMono_nat_of_lt_succ fun j ↦ (hstep (φ j)).choose_spec.2⟩

/-- Every nonempty $T_1$ space with property $(\gamma)$ is a Rothberger space. -/
theorem HasGammaProperty.isRothbergerSpace {X : Type*} [TopologicalSpace X] [T1Space X]
    [Nonempty X] (hγ : HasGammaProperty X) : IsRothbergerSpace X := by
  rcases finite_or_infinite X with _ | _
  · exact IsRothbergerSpace.of_countable
  · intro 𝒰 h𝒰
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h𝒰_ne : ∀ n, (𝒰 n).Nonempty := fun n ↦
      let ⟨U, hU, _⟩ := mem_sUnion.mp ((h𝒰 n).2.symm ▸ mem_univ x₀); ⟨U, hU⟩
    let x : ℕ → X := Infinite.natEmbedding X
    have hx_inj : Function.Injective x := (Infinite.natEmbedding X).injective
    let 𝒲 : Set (Set X) :=
      {W | ∃ (k : ℕ) (f : ℕ → Set X), (∀ i ∈ triBlock k, f i ∈ 𝒰 i) ∧
        W = (⋃ i ∈ triBlock k, f i) \ {x k}}
    have h𝒲 : 𝒲 ∈ omegaOpenCovers X := by
      refine mem_omegaOpenCovers_iff.mpr ⟨?_, isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
        ⟨isUnrestrictedOmegaCover_iff.mpr fun F ↦ ?_, ?_⟩⟩
      · rintro _ ⟨k, f, hf, rfl⟩
        exact (isOpen_biUnion fun i hi ↦ (h𝒰 i).1 (f i) (hf i hi)).sdiff isClosed_singleton
      · have hIci_inf : ({k : ℕ | F.card ≤ k}).Infinite :=
          Set.infinite_of_forall_exists_gt fun m ↦ ⟨max m F.card + 1,
            le_trans (le_max_right _ _) (Nat.le_succ _), Nat.lt_succ_of_le (le_max_left _ _)⟩
        obtain ⟨k, hk_le, hxk⟩ := (hIci_inf.sdiff (F.finite_toSet.preimage hx_inj.injOn)).nonempty
        let e : F ≃ Fin F.card := F.equivFin
        have hpick : ∀ i : ℕ, ∃ U ∈ 𝒰 i,
            ∀ h : i - triNum k < F.card, (e.symm ⟨i - triNum k, h⟩ : X) ∈ U := fun i ↦ by
          by_cases h : i - triNum k < F.card
          · obtain ⟨U, hU, hmem⟩ :=
              mem_sUnion.mp ((h𝒰 i).2.symm ▸ mem_univ (e.symm ⟨i - triNum k, h⟩ : X))
            exact ⟨U, hU, fun _ ↦ hmem⟩
          · obtain ⟨U, hU⟩ := h𝒰_ne i; exact ⟨U, hU, fun h' ↦ absurd h' h⟩
        choose f hf_mem hf_cov using hpick
        refine ⟨_, ⟨k, f, fun i _ ↦ hf_mem i, rfl⟩, fun y hy ↦ ⟨?_, fun hEq ↦ hxk ?_⟩⟩
        · let j : Fin F.card := e ⟨y, hy⟩
          have hi_mem : triNum k + j.val ∈ triBlock k := by
            simp only [triBlock, Finset.mem_Ico, triNum_succ]
            exact ⟨Nat.le_add_right _ _,
              Nat.add_lt_add_left (Nat.lt_succ_of_lt (j.isLt.trans_le hk_le)) _⟩
          have hsub : triNum k + j.val - triNum k < F.card := by simp
          have hval : (e.symm ⟨triNum k + j.val - triNum k, hsub⟩ : X) = y := by
            have hfin : (⟨triNum k + j.val - triNum k, hsub⟩ : Fin F.card) = j :=
              Fin.ext (Nat.add_sub_cancel_left _ _)
            rw [hfin]; exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
          exact mem_biUnion hi_mem (hval ▸ hf_cov (triNum k + j.val) hsub)
        · rw [mem_singleton_iff] at hEq; exact mem_preimage.mpr (hEq ▸ hy)
      · rintro ⟨k, f, _, hEq⟩
        have hmem : x k ∈ (⋃ i ∈ triBlock k, f i) \ {x k} := by rw [← hEq]; trivial
        exact hmem.2 rfl
    obtain ⟨W, _, hW_mem, hW_evt⟩ := hasGammaProperty_iff_exists_injective_seq.mp hγ 𝒲 h𝒲
    choose k f hf hW_eq using hW_mem
    have hk_top : Tendsto k atTop atTop :=
      tendsto_atTop_of_eventually_ne fun c ↦ (hW_evt (x c)).mono fun m hm hkc ↦ by
        rw [hW_eq m, hkc] at hm; exact hm.2 rfl
    obtain ⟨φ, hφ_mono, hkφ_mono⟩ := exists_strictMono_comp_of_tendsto_atTop hk_top
    classical
    let U : ℕ → Set X := fun n ↦
      if h : ∃ j : ℕ, n ∈ triBlock (k (φ j)) then f (φ h.choose) n else (h𝒰_ne n).some
    have hU_mem : ∀ n, U n ∈ 𝒰 n := fun n ↦ by
      dsimp only [U]; split_ifs with h
      · exact hf (φ h.choose) n h.choose_spec
      · exact (h𝒰_ne n).some_mem
    have hU_eq : ∀ j n, n ∈ triBlock (k (φ j)) → U n = f (φ j) n := fun j n hn ↦ by
      dsimp only [U]; split_ifs with h
      · have hj_eq : h.choose = j := by_contra fun hne ↦
          Finset.disjoint_left.mp (disjoint_triBlock (hkφ_mono.injective.ne hne)) h.choose_spec hn
        rw [hj_eq]
      · exact absurd ⟨j, hn⟩ h
    refine ⟨U, hU_mem, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hW_evt y)
    have hyW : y ∈ W (φ M) := hM (φ M) (hφ_mono.id_le M)
    rw [hW_eq (φ M)] at hyW
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hyW.1
    exact mem_iUnion.mpr ⟨i, (hU_eq M i hi).symm ▸ hyi⟩

/-- Every Rothberger subspace $X \subseteq \mathbb{R}$ has strong measure zero. -/
theorem IsRothbergerSpace.isStrongMeasureZeroReal {X : Set ℝ} (h : IsRothbergerSpace X) :
    Descriptive.IsStrongMeasureZeroReal X := by
  rw [Descriptive.isStrongMeasureZeroReal_iff_ball]
  intro ε hε
  let r : ℕ → ℝ := fun n ↦ ε n / 3
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by dsimp only [r]; linarith [hε n]
  let 𝒰 : ℕ → Set (Set X) := fun n ↦
    {U | ∃ c : ℝ, U = (Subtype.val : X → ℝ) ⁻¹' Metric.ball c (r n)}
  have h𝒰 : ∀ n, (∀ U ∈ 𝒰 n, IsOpen U) ∧ ⋃₀ 𝒰 n = univ := fun n ↦
    ⟨by rintro _ ⟨c, rfl⟩; exact Metric.isOpen_ball.preimage continuous_subtypeVal,
      eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr
        ⟨(Subtype.val : X → ℝ) ⁻¹' Metric.ball x.val (r n), ⟨x.val, rfl⟩,
          Metric.mem_ball_self (hr_pos n)⟩⟩
  obtain ⟨U, hU_mem, hU_cov⟩ := h 𝒰 h𝒰
  choose c hc using hU_mem
  refine ⟨c, r, hr_pos, fun n ↦ by dsimp only [r]; linarith [hε n], fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hU_cov.symm ▸ mem_univ (⟨x, hx⟩ : X))
  rw [hc n] at hn
  exact mem_iUnion.mpr ⟨n, hn⟩

private lemma continuous_measure_Iic_toReal (μ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.NullSingletonClass μ] :
    Continuous (fun t : ℝ ↦ (μ (Iic t)).toReal) := by
  let F : ℝ → ℝ := fun t ↦ (μ (Iic t)).toReal
  have hF_mono : Monotone F := fun a b hab ↦
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _)
      (MeasureTheory.measure_mono (Iic_subset_Iic.mpr hab))
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hright_inter : (⋂ n : ℕ, Iic (x + 1 / (n + 1 : ℝ))) = Iic x := by
    ext y; simp only [mem_iInter, mem_Iic]
    refine ⟨fun h ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_,
      fun h n ↦ le_add_of_le_of_nonneg h (by positivity)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; linarith [h n]
  have hright_tend : Tendsto (fun n : ℕ ↦ F (x + 1 / (n + 1 : ℝ))) atTop (nhds (F x)) :=
    (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top μ _)).tendsto.comp <| by
      rw [← hright_inter]
      exact MeasureTheory.tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
        (fun _ _ hmn ↦ Iic_subset_Iic.mpr (by gcongr)) ⟨0, MeasureTheory.measure_ne_top μ _⟩
  have hleft_union : (⋃ n : ℕ, Iic (x - 1 / (n + 1 : ℝ))) = Iio x := by
    ext y; simp only [mem_iUnion, mem_Iic, mem_Iio]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn (sub_lt_self x (by positivity)), fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h); exact ⟨n, by linarith⟩
  have hleft_tend : Tendsto (fun n : ℕ ↦ F (x - 1 / (n + 1 : ℝ))) atTop (nhds (F x)) :=
    (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top μ _)).tendsto.comp <| by
      rw [← MeasureTheory.measure_congr (μ := μ) MeasureTheory.Iio_ae_eq_Iic, ← hleft_union]
      exact MeasureTheory.tendsto_measure_iUnion_atTop fun m n hmn ↦ Iic_subset_Iic.mpr <| by
        have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hright_tend ε hε
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hleft_tend ε hε
  refine ⟨min (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ)), lt_min (by positivity) (by positivity),
    fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy ⊢
  have h1 := abs_lt.mp (Real.dist_eq _ _ ▸ hn₁ n₁ le_rfl)
  have h2 := abs_lt.mp (Real.dist_eq _ _ ▸ hn₂ n₂ le_rfl)
  exact ⟨by linarith [hF_mono (show x - 1 / (n₂ + 1 : ℝ) ≤ y by
      linarith [hy.1, min_le_right (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ))]), h2.1],
    by linarith [hF_mono (show y ≤ x + 1 / (n₁ + 1 : ℝ) by
      linarith [hy.2, min_le_left (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ))]), h1.2]⟩

/-- Every strong measure zero subset $X \subseteq \mathbb{R}$ has absolute measure zero. -/
theorem _root_.Descriptive.IsStrongMeasureZeroReal.isAbsoluteMeasureZero {X : Set ℝ}
    (hX : Descriptive.IsStrongMeasureZeroReal X) : MeasureTheory.IsAbsoluteMeasureZero X := by
  intro μ hfin hatom
  have hcov : X = ⋃ k : ℕ, X ∩ Icc (-(k : ℝ)) k := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := exists_nat_ge |x|; ⟨k, hx, neg_le_of_abs_le hk, le_of_abs_le hk⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hcov, MeasureTheory.measure_iUnion_null_iff]
  intro k
  let K : Set ℝ := Icc (-(k : ℝ)) k
  let K' : Set ℝ := Icc (-(k : ℝ) - 1) ((k : ℝ) + 1)
  let F : ℝ → ℝ := fun t ↦ (μ (Iic t)).toReal
  have hF_unif : UniformContinuousOn F K' :=
    isCompact_Icc.uniformContinuousOn_of_continuous (continuous_measure_Iic_toReal μ).continuousOn
  rw [← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  rw [zero_add]
  have hc : 0 < (δ : ℝ) / 2 := half_pos (by exact_mod_cast hδ)
  have hδn : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ u ∈ K', ∀ v ∈ K', |u - v| < ε → |F u - F v| < ((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n := fun n ↦ by
    obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.uniformContinuousOn_iff.mp hF_unif
      (((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n) (mul_pos hc (pow_pos (by norm_num) n))
    refine ⟨min (ε₀ / 2) (1 / 2), lt_min (half_pos hε₀_pos) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun u hu v hv huv ↦ ?_⟩
    simpa [Real.dist_eq] using hε₀ u hu v hv
      (by rw [Real.dist_eq]; exact huv.trans_le ((min_le_left _ _).trans (half_le_self hε₀_pos.le)))
  choose ε hε_pos hε_lt hε_spec using hδn
  obtain ⟨a, b, hab, hlen, hsub⟩ := (hX.mono inter_subset_left) ε hε_pos
  have hsub' : X ∩ K ⊆ ⋃ n, Ioo (a n) (b n) ∩ K := fun x hx ↦
    let ⟨n, hn⟩ := mem_iUnion.mp (hsub hx); mem_iUnion.mpr ⟨n, hn, hx.2⟩
  calc
    μ (X ∩ K) ≤ ∑' n, μ (Ioo (a n) (b n) ∩ K) :=
      (MeasureTheory.measure_mono hsub').trans (MeasureTheory.measure_iUnion_le _)
    _ ≤ ∑' n, ENNReal.ofReal (((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n) := by
      refine tsum_le_tsum fun n ↦ ?_
      by_cases hne : (Ioo (a n) (b n) ∩ K).Nonempty
      · obtain ⟨z, ⟨haz, hzb⟩, hzK⟩ := hne
        have haK' : a n ∈ K' := ⟨by linarith [hzK.1, hlen n, hε_lt n], by linarith [hzK.2]⟩
        have hbK' : b n ∈ K' := ⟨by linarith [hzK.1], by linarith [hzK.2, hlen n, hε_lt n]⟩
        have hFlt := hε_spec n (b n) hbK' (a n) haK'
          (by rw [abs_of_nonneg (sub_nonneg.mpr (hab n))]; exact hlen n)
        have hIoc : μ (Ioc (a n) (b n)) = ENNReal.ofReal (F (b n) - F (a n)) := by
          rw [show Ioc (a n) (b n) = Iic (b n) \ Iic (a n) by ext t; simp,
            MeasureTheory.measure_sdiff (Iic_subset_Iic.mpr (hab n))
              measurableSet_Iic.nullMeasurableSet (MeasureTheory.measure_ne_top μ _),
            ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ _),
            ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top μ _)]
        exact (MeasureTheory.measure_mono (inter_subset_left.trans Ioo_subset_Ioc_self)).trans <|
          hIoc.trans_le <| ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hFlt.le)
      · rw [not_nonempty_iff_eq_empty.mp hne, MeasureTheory.measure_empty]; exact bot_le
    _ = ↑δ := by
      have hfun : (fun n : ℕ ↦ ENNReal.ofReal (((δ : ℝ) / 2) * (2⁻¹ : ℝ) ^ n)) =
          fun n : ℕ ↦ ENNReal.ofReal ((δ : ℝ) / 2) * (2⁻¹ : ℝ≥0∞) ^ n := by
        ext n; rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [hfun, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul hc.le, div_mul_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]

/-- Every subset $X \subseteq \mathbb{R}$ with property $(\gamma)$ has absolute measure zero. -/
theorem HasGammaProperty.isAbsoluteMeasureZero {X : Set ℝ} (hγ : HasGammaProperty X) :
    MeasureTheory.IsAbsoluteMeasureZero X := by
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact MeasureTheory.isAbsoluteMeasureZero_empty
  · have : Nonempty X := hne.to_subtype
    exact hγ.isRothbergerSpace.isStrongMeasureZeroReal.isAbsoluteMeasureZero

/-- If $\mathrm{C}_p(X)$ is Fréchet--Urysohn for $X \subseteq \mathbb{R}$, then $X$ has absolute
measure zero. -/
theorem frechetUrysohnSpace_continuousRealFuns_imp_isAbsoluteMeasureZero {X : Set ℝ}
    (hfu : FrechetUrysohnSpace (continuousRealFuns X)) :
    MeasureTheory.IsAbsoluteMeasureZero X :=
  (frechetUrysohnSpace_continuousRealFuns_imp_hasGammaProperty hfu).isAbsoluteMeasureZero

end Topology

/-! ### Booth's lemma -/

namespace Forcing

/-- A family $A : I \to \mathcal{P}(\mathbb{N})$ has the **strong finite intersection property**
(`HasStrongFinInter A`) if every finite subfamily has infinite intersection. -/
def HasStrongFinInter {I : Type*} (A : I → Set ℕ) : Prop :=
  ∀ F : Finset I, (⋂ i ∈ F, A i).Infinite

/-- Definitional equality unfolding `Forcing.HasStrongFinInter`. -/
theorem hasStrongFinInter_def {I : Type*} (A : I → Set ℕ) :
    HasStrongFinInter A = (∀ F : Finset I, (⋂ i ∈ F, A i).Infinite) := rfl

/-- Defining equivalence for `Forcing.HasStrongFinInter`. -/
@[simp, grind =]
theorem hasStrongFinInter_iff {I : Type*} {A : I → Set ℕ} :
    HasStrongFinInter A ↔ ∀ F : Finset I, (⋂ i ∈ F, A i).Infinite := Iff.rfl

private structure MathiasCond (I : Type u) : Type u where
  stem : Finset ℕ
  side : Finset I

@[instance_reducible]
private def mathiasPreorder {I : Type u} (A : I → Set ℕ) : Preorder (MathiasCond I) where
  le q p := p.stem ⊆ q.stem ∧ p.side ⊆ q.side ∧ ∀ n ∈ q.stem, n ∉ p.stem → ∀ i ∈ p.side, n ∈ A i
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ h1 h2 ↦ absurd h1 h2⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun n hnr hnp i hip ↦
      if hnq : n ∈ q.stem then hqp.2.2 n hnq hnp i hip
      else hrq.2.2 n hnr hnq i (hqp.2.1 hip)⟩

/-- **Booth's Lemma**: under `MA(κ)`, every family $A : I \to \mathcal{P}(\mathbb{N})$ of
cardinality $|I| \le \kappa$ with the strong finite intersection property admits an infinite
pseudo-intersection $P \subseteq \mathbb{N}$ (i.e., $P \setminus A_i$ is finite for every $i$). -/
theorem exists_pseudoIntersection_of_martinsAxiom {κ : Cardinal.{u}}
    (hma : Cardinal.MartinsAxiom.{u} κ) {I : Type u} {A : I → Set ℕ}
    (hI : Cardinal.mk I ≤ κ) (hsfip : HasStrongFinInter A) :
    ∃ P : Set ℕ, P.Infinite ∧ ∀ i, (P \ A i).Finite := by
  let _instPre : Preorder (MathiasCond I) := mathiasPreorder A
  let _instNe : Nonempty (MathiasCond I) := ⟨⟨∅, ∅⟩⟩
  have hK : Order.HasKnasterCondition (MathiasCond I) := ⟨fun U hU ↦ by
    obtain ⟨s, hV_unc⟩ := Set.exists_uncountable_fiber_of_countable hU MathiasCond.stem
    refine ⟨{p ∈ U | p.stem = s}, sep_subset _ _, hV_unc, fun p hp q hq _ ↦ ?_⟩
    classical
    exact Order.compatible_iff.mpr ⟨⟨s, p.side ∪ q.side⟩,
      ⟨hp.2 ▸ Finset.Subset.rfl, Finset.subset_union_left, fun _ h1 h2 ↦ absurd (hp.2 ▸ h1) h2⟩,
      ⟨hq.2 ▸ Finset.Subset.rfl, Finset.subset_union_right, fun _ h1 h2 ↦ absurd (hq.2 ▸ h1) h2⟩⟩⟩
  let D_side : I → Set (MathiasCond I) := fun i ↦ {p | i ∈ p.side}
  let D_inf : ULift.{u} ℕ → Set (MathiasCond I) := fun m ↦ {p | ∃ n ∈ p.stem, m.down ≤ n}
  let 𝒟 : Set (Set (MathiasCond I)) := range D_side ∪ range D_inf
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := fun D hD ↦ by
    rw [Order.isDenseSet_iff]
    rcases hD with ⟨i, rfl⟩ | ⟨⟨m⟩, rfl⟩
    · intro p; classical
      exact ⟨⟨p.stem, insert i p.side⟩, Finset.mem_insert_self i p.side,
        Finset.Subset.rfl, Finset.subset_insert i p.side, fun _ h1 h2 ↦ absurd h1 h2⟩
    · intro p
      obtain ⟨n, hn_inter, hn_ge⟩ := ((hsfip p.side).sdiff (finite_Iio m)).nonempty
      classical
      refine ⟨⟨insert n p.stem, p.side⟩, ⟨n, Finset.mem_insert_self n p.stem, not_lt.mp hn_ge⟩,
        Finset.subset_insert n p.stem, Finset.Subset.rfl, fun k hk_ins hk_not i hi ↦
          ((Finset.mem_insert.mp hk_ins).resolve_right hk_not) ▸ mem_iInter₂.mp hn_inter i hi⟩
  have hma' : Cardinal.MartinsAxiom.{u} (max κ Cardinal.aleph0) := by
    rcases le_total κ Cardinal.aleph0 with hle | hle
    · rw [max_eq_right hle]; exact Cardinal.martinsAxiom_aleph0
    · rw [max_eq_left hle]; exact hma
  have hmk : Cardinal.mk 𝒟 ≤ max κ Cardinal.aleph0 := calc
    Cardinal.mk 𝒟 ≤ Cardinal.mk (range D_side) + Cardinal.mk (range D_inf) :=
      Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk I + Cardinal.mk (ULift.{u} ℕ) :=
      add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ ≤ max κ Cardinal.aleph0 + max κ Cardinal.aleph0 :=
      add_le_add (hI.trans (le_max_left _ _)) (by simp)
    _ = max κ Cardinal.aleph0 := Cardinal.add_eq_self (le_max_right _ _)
  obtain ⟨G, hG⟩ :=
    (Cardinal.martinsAxiom_iff.mp hma') (MathiasCond I) hK.hasCountableChainCondition 𝒟 hdense hmk
  let P : Set ℕ := ⋃ p ∈ (G : Set (MathiasCond I)), (p.stem : Set ℕ)
  refine ⟨P, Set.infinite_of_forall_exists_gt fun m ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨p, ⟨n, hn_stem, hmn⟩, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG
      (D_inf (ULift.up (m + 1))) (Or.inr ⟨ULift.up (m + 1), rfl⟩)
    exact ⟨n, mem_biUnion hpG hn_stem, Nat.lt_of_succ_le hmn⟩
  · obtain ⟨p, hpi, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG (D_side i) (Or.inl ⟨i, rfl⟩)
    refine p.stem.finite_toSet.subset fun n ⟨hnP, hnA⟩ ↦ ?_
    obtain ⟨q, hqG, hnq⟩ := mem_iUnion₂.mp hnP
    obtain ⟨r, -, hrp, hrq⟩ := G.directed p hpG q hqG
    exact by_contra fun hnp ↦ hnA (hrp.2.2 n (hrq.1 hnq) hnp i hpi)

end Forcing

/-! ### Galvin--Miller theorem and `MA` / `MA + ¬CH` corollaries -/

namespace Topology

private lemma exists_countable_omegaSubcover {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {𝒰 : Set (Set X)} (h𝒰 : 𝒰 ∈ omegaOpenCovers X) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ 𝒱 ∈ omegaOpenCovers X := by
  obtain ⟨h𝒰_open, h𝒰_om⟩ := mem_omegaOpenCovers_iff.mp h𝒰
  obtain ⟨h𝒰_prop, h𝒰_fin⟩ := isOmegaCover_iff.mp h𝒰_om
  have h𝒰_univ : univ ∉ 𝒰 := (isProperCover_iff.mp h𝒰_prop).2
  obtain ⟨ℬ, hℬ_cnt, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable ℬ := hℬ_cnt.to_subtype
  let finU : Finset ℬ → Set X := fun S ↦ ⋃ B ∈ S, (B : Set X)
  let Good : Set (Finset ℬ) := {S | ∃ U ∈ 𝒰, finU S ⊆ U}
  classical
  let pick : Finset ℬ → Set X := fun S ↦ if h : ∃ U ∈ 𝒰, finU S ⊆ U then h.choose else ∅
  let 𝒱 : Set (Set X) := pick '' Good
  have h𝒱_sub : 𝒱 ⊆ 𝒰 := by
    rintro _ ⟨S, hS, rfl⟩; dsimp only [pick]; split_ifs
    · exact hS.choose_spec.1
    · contradiction
  refine ⟨𝒱, h𝒱_sub, (Set.to_countable Good).image pick, mem_omegaOpenCovers_iff.mpr
    ⟨fun V hV ↦ h𝒰_open V (h𝒱_sub hV), isOmegaCover_iff_isUnrestrictedOmegaCover.mpr
      ⟨isUnrestrictedOmegaCover_iff.mpr fun F ↦ ?_, fun hu ↦ h𝒰_univ (h𝒱_sub hu)⟩⟩⟩
  obtain ⟨U, hU𝒰, hFU⟩ := h𝒰_fin F
  choose B hB_mem hB_y hB_sub using fun y : F ↦
    hℬ_basis.isOpen_iff.mp (h𝒰_open U hU𝒰) y.val (hFU y.property)
  let S : Finset ℬ := F.attach.image fun y ↦ ⟨B y, hB_mem y⟩
  have hSgood : S ∈ Good := ⟨U, hU𝒰, iUnion₂_subset fun B' hB' ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hB'; exact hB_sub y⟩
  refine ⟨pick S, ⟨S, hSgood, rfl⟩, fun y hy ↦ ?_⟩
  dsimp only [pick]; split_ifs with h'
  · exact h'.choose_spec.2 (mem_biUnion
      (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach F _, rfl⟩) (hB_y ⟨y, hy⟩))
  · exact absurd hSgood h'

/-- **Galvin--Miller Theorem**: under `MA(κ)`, every second-countable topological space $X$ of
cardinality $|X| \le \kappa$ has property $(\gamma)$. -/
theorem hasGammaProperty_of_martinsAxiom {κ : Cardinal.{0}}
    (hma : Cardinal.MartinsAxiom.{0} κ) {X : Type 0} [TopologicalSpace X]
    [SecondCountableTopology X] (hX : Cardinal.mk X ≤ κ) : HasGammaProperty X := by
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱sub, h𝒱cnt, h𝒱⟩ := exists_countable_omegaSubcover h𝒰
  obtain ⟨h𝒱_open, h𝒱_om⟩ := mem_omegaOpenCovers_iff.mp h𝒱
  have h𝒱_univ : univ ∉ 𝒱 := (isProperCover_iff.mp (isOmegaCover_iff.mp h𝒱_om).1).2
  have : Infinite 𝒱 := h𝒱_om.infinite.to_subtype
  have : Countable 𝒱 := h𝒱cnt.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := 𝒱)
  let V : ℕ → Set X := fun n ↦ (e n : Set X)
  have hV_inj : Function.Injective V := Subtype.val_injective.comp e.injective
  let A : X → Set ℕ := fun x ↦ {n : ℕ | x ∈ V n}
  have hsfip : Forcing.HasStrongFinInter A := fun F ↦ by_contra fun hfin ↦ by
    rw [Set.not_infinite] at hfin
    obtain ⟨W, ⟨hW𝒱, hWnot⟩, hFW⟩ := (isOmegaCover_iff.mp (h𝒱_om.diff_finite (hfin.image V))).2 F
    let n : ℕ := e.symm ⟨W, hW𝒱⟩
    have hVn : V n = W := by simp [V, n]
    exact hWnot ⟨n, mem_iInter₂.mpr fun x hx ↦ show x ∈ V n from hVn ▸ hFW hx, hVn⟩
  obtain ⟨P, hP_inf, hP_pseudo⟩ := Forcing.exists_pseudoIntersection_of_martinsAxiom hma hX hsfip
  have hsub : V '' P ⊆ 𝒱 := by rintro _ ⟨n, _, rfl⟩; exact (e n).property
  refine ⟨V '' P, hsub.trans h𝒱sub, mem_gammaOpenCovers_iff.mpr ⟨fun W hW ↦ h𝒱_open W (hsub hW),
    isGammaCover_iff_isUnrestrictedGammaCover.mpr
      ⟨isUnrestrictedGammaCover_iff.mpr ⟨hP_inf.image hV_inj.injOn, fun x ↦
        ((hP_pseudo x).image V).subset (by
          rintro _ ⟨⟨n, hnP, rfl⟩, hxn⟩; exact ⟨n, ⟨hnP, hxn⟩, rfl⟩)⟩,
        fun hu ↦ h𝒱_univ (hsub hu)⟩⟩⟩

/-- Under full Martin's Axiom (`MA`), every second-countable space of cardinality strictly below
the continuum has property $(\gamma)$. -/
theorem hasGammaProperty_of_martinsAxiomFull {X : Type 0} [TopologicalSpace X]
    [SecondCountableTopology X] (hma : Cardinal.MartinsAxiomFull.{0})
    (hX : Cardinal.mk X < Cardinal.continuum) : HasGammaProperty X :=
  hasGammaProperty_of_martinsAxiom
    ((Cardinal.martinsAxiomFull_iff.mp hma) (Cardinal.mk X) hX) le_rfl

/-- Under full Martin's Axiom (`MA`), every second-countable $T_1$ space of cardinality strictly
below $\mathfrak{c}$ has property $(\gamma)$ and Fréchet--Urysohn $\mathrm{C}_p(X)$. -/
theorem hasGammaProperty_and_frechetUrysohn_of_martinsAxiomFull {X : Type 0} [TopologicalSpace X]
    [T1Space X] [SecondCountableTopology X] (hma : Cardinal.MartinsAxiomFull.{0})
    (hX : Cardinal.mk X < Cardinal.continuum) :
    HasGammaProperty X ∧ FrechetUrysohnSpace (continuousRealFuns X) :=
  have hγ := hasGammaProperty_of_martinsAxiomFull hma hX
  ⟨hγ, hγ.frechetUrysohnSpace_continuousRealFuns⟩

/-- Under `MA + ¬CH`, every subset $X \subseteq \mathbb{R}$ of cardinality $\le \aleph_1$ has
property $(\gamma)$ and Fréchet--Urysohn $\mathrm{C}_p(X)$. -/
theorem hasGammaProperty_of_martinsAxiomFull_not_ch (hma : Cardinal.MartinsAxiomFull.{0})
    (hnc : ¬ Cardinal.ContinuumHypothesis) {X : Set ℝ} (hX : Cardinal.mk X ≤ Cardinal.aleph 1) :
    HasGammaProperty X ∧ FrechetUrysohnSpace (continuousRealFuns X) :=
  hasGammaProperty_and_frechetUrysohn_of_martinsAxiomFull hma <|
    hX.trans_lt (hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc).aleph_one_lt_continuum

/-- Under `MA + ¬CH`, every subset $X \subseteq \mathbb{R}$ of cardinality $\aleph_1$ has property
$(\gamma)$ and Fréchet--Urysohn $\mathrm{C}_p(X)$. -/
theorem hasGammaProperty_and_frechetUrysohn_of_mk_eq_aleph_one
    (hma : Cardinal.MartinsAxiomFull.{0}) (hnc : ¬ Cardinal.ContinuumHypothesis) {X : Set ℝ}
    (hX : Cardinal.mk X = Cardinal.aleph 1) :
    HasGammaProperty X ∧ FrechetUrysohnSpace (continuousRealFuns X) :=
  hasGammaProperty_of_martinsAxiomFull_not_ch hma hnc hX.le

/-- Positive witness: `ℕ` has property $(\gamma)$. -/
theorem hasGammaProperty_nat : HasGammaProperty ℕ := HasGammaProperty.of_countable

/-- Positive witness: `ℕ` is a Rothberger space. -/
theorem isRothbergerSpace_nat : IsRothbergerSpace ℕ := IsRothbergerSpace.of_countable

/-- Positive witness: `Set.range ((↑) : ℕ → ℝ)` has absolute measure zero. -/
theorem isAbsoluteMeasureZero_range_natCast :
    MeasureTheory.IsAbsoluteMeasureZero (range ((↑) : ℕ → ℝ)) :=
  (countable_range _).isAbsoluteMeasureZero

/-- Negative witness: `Set.univ : Set ℝ` does not have absolute measure zero. -/
theorem not_isAbsoluteMeasureZero_univ :
    ¬ MeasureTheory.IsAbsoluteMeasureZero (univ : Set ℝ) := fun hamz ↦ by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)
  have h0 := hamz μ ⟨by simp [μ]⟩ inferInstance
  simp [μ] at h0

/-- Negative witness: `Set.univ : Set ℝ` is not a Rothberger space. -/
theorem not_isRothbergerSpace_univ_real : ¬ IsRothbergerSpace (univ : Set ℝ) :=
  fun h ↦ Descriptive.not_isStrongMeasureZeroReal_univ h.isStrongMeasureZeroReal

/-- Negative witness: `Set.univ : Set ℝ` does not have property $(\gamma)$. -/
theorem not_hasGammaProperty_univ_real : ¬ HasGammaProperty (univ : Set ℝ) :=
  fun h ↦ not_isAbsoluteMeasureZero_univ h.isAbsoluteMeasureZero

/-- Combined `[Nontrivial]` positive and negative witnesses for `HasGammaProperty`,
`IsRothbergerSpace`, and `IsAbsoluteMeasureZero`. -/
theorem exists_nontrivial_gamma_rothberger_amz_witnesses :
    (Nontrivial ℕ ∧ HasGammaProperty ℕ ∧ IsRothbergerSpace ℕ) ∧
    (Nontrivial (range ((↑) : ℕ → ℝ)) ∧
      MeasureTheory.IsAbsoluteMeasureZero (range ((↑) : ℕ → ℝ))) ∧
    (Nontrivial (univ : Set ℝ) ∧ ¬ MeasureTheory.IsAbsoluteMeasureZero (univ : Set ℝ) ∧
      ¬ IsRothbergerSpace (univ : Set ℝ) ∧ ¬ HasGammaProperty (univ : Set ℝ)) :=
  ⟨⟨inferInstance, hasGammaProperty_nat, isRothbergerSpace_nat⟩,
    ⟨⟨⟨0, ⟨0, Nat.cast_zero⟩⟩, ⟨1, ⟨1, Nat.cast_one⟩⟩,
      fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩, isAbsoluteMeasureZero_range_natCast⟩,
    ⟨⟨⟨0, trivial⟩, ⟨1, trivial⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
      not_isAbsoluteMeasureZero_univ, not_isRothbergerSpace_univ_real,
      not_hasGammaProperty_univ_real⟩⟩

end Topology
