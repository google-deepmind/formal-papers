module

public import PaperLib.Analysis.Fourier.VilenkinSystem.Martingale

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Basic.Denumerable

/-!
# Weisz Atomic Decomposition and Sublinear Interpolation on Vilenkin Hardy Spaces

Weisz's (1994, 2002) atomic decomposition of $H_p(G_m)$ ($0 < p \le 1$) on bounded Vilenkin
groups $G_m = \prod_{k=0}^\infty \mathbb{Z}/m_k\mathbb{Z}$: parent stopping times $\nu_j$,
atomic characterizations of $H_p(G_m)$ and its zero-mean subspace, norm equivalence,
real-valuedness, necessity of constant atoms, and sublinear operator interpolation
$H_p(G_m) \to L^p(G_m, \mu_m)$.

## Main declarations

* `PaperLib.VilenkinSystem.vilenkinExceedanceSet`, `vilenkinParentIntervals`,
  `vilenkinParentCover`, `IsVilenkinMaximalParent`, `vilenkinParentStopping`,
  `vilenkinStoppedMartingale`
* `IsSimpleAtom.norm_vilenkinPartialSum_vilenkinModulus_le`, `exists_isZeroMeanSimpleAtom_decomp`,
  `vilenkinHardyENorm_rpow_le_of_hasSum_isSimpleAtom`, `exists_isSimpleAtom_decomp`,
  `tendstoUniformly_vilenkinPartialSum_of_isSimpleAtom`,
  `vilenkinHardyNorm_equiv_sInf_isSimpleAtom`, `memMartingaleHp_of_tendstoUniformly_isSimpleAtom`,
  `memMartingaleHp_iff_exists_isSimpleAtom_decomp`,
  `memMartingaleHp_and_isZeroMean_iff_exists_isZeroMeanSimpleAtom_decomp`,
  `vilenkinHardyNorm_equiv_sInf_isZeroMeanSimpleAtom`,
  `not_exists_isZeroMeanSimpleAtom_decomp_const_one`
* `PaperLib.VilenkinSystem.eLpNorm_le_of_sublinear_on_atoms_ennreal`,
  `eLpNorm_le_of_sublinear_on_atoms`

## References

* George Tephnadze, *A note on the Vilenkin-Fourier coefficients*, arXiv:1410.7075 (2014)
  (source licensed under CC-PDDC).
-/

open scoped ENNReal Topology
namespace PaperLib.VilenkinSystem
open MeasureTheory
public section

/-! ### Maximal Parent-Interval Cover and Predictable Stopping Time -/

/-- Level-$j$ maximal-function exceedance set $\Omega_j = \{x \in G_m : f^*(x) > 2^j\}$. -/
def vilenkinExceedanceSet (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) : Set (VilenkinGroup m) :=
  {x | ENNReal.ofReal ((2 : ℝ) ^ j) < vilenkinMaximal m f x}
theorem vilenkinExceedanceSet_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) :
  vilenkinExceedanceSet m f j = {x | ENNReal.ofReal ((2 : ℝ) ^ j) < vilenkinMaximal m f x} := by rfl
@[simp, grind =] theorem mem_vilenkinExceedanceSet {m : ℕ → ℕ} {f : VilenkinMartingale m}
    {j : ℤ} {x : VilenkinGroup m} : x ∈ vilenkinExceedanceSet m f j ↔
      ENNReal.ofReal ((2 : ℝ) ^ j) < vilenkinMaximal m f x := by rfl

/-- Characterization of `vilenkinExceedanceSet m f j` by pointwise norm exceedance at some level. -/
theorem mem_vilenkinExceedanceSet_iff_exists {m : ℕ → ℕ} {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} : x ∈ vilenkinExceedanceSet m f j ↔ ∃ n : ℕ, (2 : ℝ) ^ j < ‖f n x‖ := by
  rw [mem_vilenkinExceedanceSet, vilenkinMaximal_def, lt_iSup_iff]
  refine exists_congr fun n ↦ ?_; rw [← ofReal_norm]
  exact ⟨fun h ↦ by by_contra hle; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (not_lt.1 hle)) h,
    fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (lt_trans (by positivity) h)).2 h⟩

/-- Every exceedance set `vilenkinExceedanceSet m f j` is Borel measurable on `VilenkinGroup m`. -/
@[measurability] theorem measurableSet_vilenkinExceedanceSet (m : ℕ → ℕ) (f : VilenkinMartingale m)
    (j : ℤ) : MeasurableSet (vilenkinExceedanceSet m f j) :=
  measurableSet_lt measurable_const (measurable_vilenkinMaximal m f)

/-- Collection $\mathcal{C}_j$ of parent intervals $I_{n-1}(y)$ ($n \ge 1$) whose child $I_n(y)$
lies inside $\{|f^{(n)}| > 2^j\}$. -/
def vilenkinParentIntervals (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) :
    Set (Set (VilenkinGroup m)) := {J | ∃ (n : ℕ) (y : VilenkinGroup m), 1 ≤ n ∧
      J = vilenkinInterval m (n - 1) y ∧ ∀ u ∈ vilenkinInterval m n y, (2 : ℝ) ^ j < ‖f n u‖}
theorem vilenkinParentIntervals_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) :
  vilenkinParentIntervals m f j = {J | ∃ (n : ℕ) (y : VilenkinGroup m), 1 ≤ n ∧
    J = vilenkinInterval m (n - 1) y ∧ ∀ u ∈ vilenkinInterval m n y, (2 : ℝ) ^ j < ‖f n u‖} := by
  rfl
@[simp, grind =] theorem mem_vilenkinParentIntervals {m : ℕ → ℕ} {f : VilenkinMartingale m}
    {j : ℤ} {J : Set (VilenkinGroup m)} : J ∈ vilenkinParentIntervals m f j ↔
      ∃ (n : ℕ) (y : VilenkinGroup m), 1 ≤ n ∧ J = vilenkinInterval m (n - 1) y ∧
        ∀ u ∈ vilenkinInterval m n y, (2 : ℝ) ^ j < ‖f n u‖ := by rfl

/-- Union $\widetilde{\Omega}_j = \bigcup_{J \in \mathcal{C}_j} J$ of all parent intervals. -/
def vilenkinParentCover (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) : Set (VilenkinGroup m) :=
  ⋃₀ vilenkinParentIntervals m f j
theorem vilenkinParentCover_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) :
    vilenkinParentCover m f j = ⋃₀ vilenkinParentIntervals m f j := by rfl
@[simp, grind =] theorem mem_vilenkinParentCover {m : ℕ → ℕ} {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} :
    x ∈ vilenkinParentCover m f j ↔ ∃ J ∈ vilenkinParentIntervals m f j, x ∈ J := by rfl

/-- Predicate selecting canonical finite coordinate prefixes `p : ∀ i : Fin k, ZMod (m i)` whose
Vilenkin interval $I_k(\mathrm{rep}(p))$ is maximal (minimal order $k$) in $\mathcal{C}_j$. -/
def IsVilenkinMaximalParent (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) (k : ℕ)
    (p : ∀ i : Fin k, ZMod (m i)) : Prop :=
  vilenkinInterval m k (vilenkinCosetRep m p) ∈ vilenkinParentIntervals m f j ∧
    ∀ ℓ < k, vilenkinInterval m ℓ (vilenkinCosetRep m p) ∉ vilenkinParentIntervals m f j
theorem isVilenkinMaximalParent_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ) (k : ℕ)
    (p : ∀ i : Fin k, ZMod (m i)) : IsVilenkinMaximalParent m f j k p =
    (vilenkinInterval m k (vilenkinCosetRep m p) ∈ vilenkinParentIntervals m f j ∧
      ∀ ℓ < k, vilenkinInterval m ℓ (vilenkinCosetRep m p) ∉ vilenkinParentIntervals m f j) := by
  rfl
@[grind =] theorem isVilenkinMaximalParent_iff {m : ℕ → ℕ} {f : VilenkinMartingale m}
    {j : ℤ} {k : ℕ} {p : ∀ i : Fin k, ZMod (m i)} : IsVilenkinMaximalParent m f j k p ↔
    vilenkinInterval m k (vilenkinCosetRep m p) ∈ vilenkinParentIntervals m f j ∧
      ∀ ℓ < k, vilenkinInterval m ℓ (vilenkinCosetRep m p) ∉ vilenkinParentIntervals m f j := by rfl

/-- Predictable parent stopping time $\nu_j : G_m \to \mathbb{N} \cup \{\infty\}$, equal to the
minimal order $k \in \mathbb{N}$ with $I_k(x) \in \mathcal{C}_j$, or $\infty$ off
$\widetilde{\Omega}_j$. -/
noncomputable def vilenkinParentStopping (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ)
    (x : VilenkinGroup m) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : vilenkinInterval m k x ∈ vilenkinParentIntervals m f j), (k : ℕ∞)
/-- Definitional equation for `vilenkinParentStopping`. -/
theorem vilenkinParentStopping_def (m : ℕ → ℕ) (f : VilenkinMartingale m) (j : ℤ)
    (x : VilenkinGroup m) : vilenkinParentStopping m f j x =
      ⨅ (k : ℕ) (_ : vilenkinInterval m k x ∈ vilenkinParentIntervals m f j), (k : ℕ∞) := by rfl

section ParentStopping
variable {m : ℕ → ℕ}

private lemma vilenkinInterval_inj_order [IsVilenkinSeq m] {k₁ k₂ : ℕ} {x₁ x₂ : VilenkinGroup m}
    (h : vilenkinInterval m k₁ x₁ = vilenkinInterval m k₂ x₂) : k₁ = k₂ := by
  have hm := congrArg (fun s ↦ (vilenkinMeasure m s)⁻¹) h
  rw [vilenkinMeasure_vilenkinInterval, vilenkinMeasure_vilenkinInterval, inv_inv, inv_inv] at hm
  exact strictMono_vilenkinModulus.injective (Nat.cast_injective (R := ℝ≥0∞) hm)

private lemma vilenkinInterval_mem_parentIntervals_iff [IsVilenkinSeq m]
    {f : VilenkinMartingale m} {j : ℤ} {k : ℕ} {x : VilenkinGroup m} :
    vilenkinInterval m k x ∈ vilenkinParentIntervals m f j ↔
      ∃ y ∈ vilenkinInterval m k x, (2 : ℝ) ^ j < ‖f (k + 1) y‖ := by
  rw [mem_vilenkinParentIntervals]; constructor
  · rintro ⟨n, y, _, heq, hgt⟩
    obtain rfl : n = k + 1 := by have := vilenkinInterval_inj_order heq; omega
    exact ⟨y, heq ▸ self_mem_vilenkinInterval _ y, hgt y (self_mem_vilenkinInterval _ y)⟩
  · rintro ⟨y, hyx, hygt⟩; refine ⟨k + 1, y, Nat.le_add_left 1 k,
      by rw [Nat.add_sub_cancel, vilenkinInterval_eq_of_mem hyx], fun u hu ↦ ?_⟩
    rwa [measurable_vilenkinFiltration_iff.1 (f.measurable_level (k + 1)) y u hu]

private lemma mem_vilenkinParentCover_iff_exists_interval {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} : x ∈ vilenkinParentCover m f j ↔
      ∃ k : ℕ, vilenkinInterval m k x ∈ vilenkinParentIntervals m f j := by
  rw [mem_vilenkinParentCover]; exact ⟨fun ⟨_, ⟨n, y, hn, rfl, hy⟩, hxJ⟩ ↦
    ⟨n - 1, n, y, hn, by rw [vilenkinInterval_eq_of_mem hxJ], hy⟩,
    fun ⟨k, hk⟩ ↦ ⟨vilenkinInterval m k x, hk, self_mem_vilenkinInterval k x⟩⟩

/-- Lower-bound characterization for `vilenkinParentStopping m f j x`. -/
theorem le_vilenkinParentStopping_iff {f : VilenkinMartingale m} {j : ℤ} {x : VilenkinGroup m}
    {a : ℕ∞} : a ≤ vilenkinParentStopping m f j x ↔
      ∀ k : ℕ, vilenkinInterval m k x ∈ vilenkinParentIntervals m f j → a ≤ (k : ℕ∞) :=
  (vilenkinParentStopping_def m f j x).symm ▸ le_iInf₂_iff

/-- Characterization of `vilenkinParentStopping m f j x = (k : ℕ∞)` as minimality of `k` among
orders with $I_k(x) \in \mathcal{C}_j$. -/
theorem vilenkinParentStopping_eq_natCast_iff {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} {k : ℕ} : vilenkinParentStopping m f j x = (k : ℕ∞) ↔
      vilenkinInterval m k x ∈ vilenkinParentIntervals m f j ∧
        ∀ ℓ < k, vilenkinInterval m ℓ x ∉ vilenkinParentIntervals m f j := by
  refine ⟨fun h ↦ ?_, fun ⟨hk, hmin⟩ ↦ le_antisymm (vilenkinParentStopping_def m f j x ▸
    iInf₂_le k hk) (le_vilenkinParentStopping_iff.2 fun ℓ hℓ ↦ ENat.natCast_le_natCast.2
      (by by_contra hlt; exact hmin ℓ (Nat.lt_of_not_ge hlt) hℓ))⟩
  have hex : ∃ n : ℕ, vilenkinInterval m n x ∈ vilenkinParentIntervals m f j := by
    by_contra hnone; push Not at hnone; refine (h ▸ ENat.natCast_lt_top k).ne ?_
    rw [vilenkinParentStopping_def, iInf_eq_top]; intro n; rw [iInf_eq_top]
    exact fun hn ↦ (hnone n hn).elim
  classical
  let k₀ := Nat.find hex; obtain rfl : k = k₀ := ENat.natCast_inj.1 <| h.symm.trans <| le_antisymm
    (iInf₂_le k₀ (Nat.find_spec hex))
    (le_vilenkinParentStopping_iff.2 fun ℓ hℓ ↦ ENat.natCast_le_natCast.2 (Nat.find_min' hex hℓ))
  exact ⟨Nat.find_spec hex, fun ℓ hℓ ↦ Nat.find_min hex hℓ⟩

/-- Stopping time `vilenkinParentStopping m f j x = ⊤` iff `x ∉ vilenkinParentCover m f j`. -/
@[simp, grind =] theorem vilenkinParentStopping_eq_top_iff {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} : vilenkinParentStopping m f j x = ⊤ ↔ x ∉ vilenkinParentCover m f j := by
  rw [vilenkinParentStopping_def, mem_vilenkinParentCover_iff_exists_interval]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_exists]

/-- Stopping time `vilenkinParentStopping m f j x` is finite iff `x ∈ vilenkinParentCover m f j`. -/
theorem vilenkinParentStopping_lt_top_iff {f : VilenkinMartingale m} {j : ℤ}
    {x : VilenkinGroup m} : vilenkinParentStopping m f j x < ⊤ ↔ x ∈ vilenkinParentCover m f j := by
  rw [lt_top_iff_ne_top, ne_eq, vilenkinParentStopping_eq_top_iff, not_not]

/-- Constancy of `vilenkinParentStopping m f j` on $I_k(x)$ when $\nu_j(x) = k$. -/
theorem vilenkinParentStopping_eq_of_mem {f : VilenkinMartingale m} {j : ℤ} {x y : VilenkinGroup m}
    {k : ℕ} (hx : vilenkinParentStopping m f j x = (k : ℕ∞)) (hy : y ∈ vilenkinInterval m k x) :
    vilenkinParentStopping m f j y = (k : ℕ∞) := by
  obtain ⟨hk, hmin⟩ := vilenkinParentStopping_eq_natCast_iff.1 hx
  refine vilenkinParentStopping_eq_natCast_iff.2 ⟨by rwa [vilenkinInterval_eq_of_mem hy],
    fun ℓ hℓ hmem ↦ hmin ℓ hℓ ?_⟩
  rwa [← vilenkinInterval_eq_of_mem (vilenkinInterval_anti y hℓ.le
    (vilenkinInterval_eq_of_mem hy ▸ self_mem_vilenkinInterval k x))] at hmem

private lemma vilenkinParentStopping_le_of_mem {f : VilenkinMartingale m} {j : ℤ}
    {x y : VilenkinGroup m} {n : ℕ} (hx : vilenkinParentStopping m f j x ≤ (n : ℕ∞))
    (hy : y ∈ vilenkinInterval m n x) : vilenkinParentStopping m f j y ≤ (n : ℕ∞) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (lt_of_le_of_lt hx (ENat.natCast_lt_top n)).ne
  rw [← hk, ENat.natCast_le_natCast] at hx
  exact (vilenkinParentStopping_eq_of_mem hk.symm (vilenkinInterval_anti x hx hy)).trans_le
    (ENat.natCast_le_natCast.2 hx)

/-- Maximal intervals in $\mathcal{C}_j$, indexed by canonical coordinate prefixes, are pairwise
disjoint. -/
theorem pairwiseDisjoint_vilenkinMaximalParent (f : VilenkinMartingale m) (j : ℤ) :
    Pairwise (Function.onFun Disjoint fun p : {p : Σ k : ℕ, (∀ i : Fin k, ZMod (m i)) //
      IsVilenkinMaximalParent m f j p.1 p.2} ↦
        vilenkinInterval m p.val.1 (vilenkinCosetRep m p.val.2)) := by
  rintro ⟨⟨k₁, q₁⟩, h₁⟩ ⟨⟨k₂, q₂⟩, h₂⟩ hne; rw [Function.onFun, Set.disjoint_left]; intro w hw₁ hw₂
  obtain rfl : k₁ = k₂ := ENat.natCast_inj.1 <|
    (vilenkinParentStopping_eq_of_mem (vilenkinParentStopping_eq_natCast_iff.2 h₁) hw₁).symm.trans
      (vilenkinParentStopping_eq_of_mem (vilenkinParentStopping_eq_natCast_iff.2 h₂) hw₂)
  apply hne; ext; · rfl
  · simp only [heq_eq_eq]
    rw [mem_vilenkinInterval_iff_vilenkinPrefix_eq, vilenkinPrefix_vilenkinCosetRep] at hw₁ hw₂
    exact hw₁.symm.trans hw₂

/-- The union of the countable maximal parent-interval family equals $\widetilde{\Omega}_j$. -/
theorem iUnion_vilenkinMaximalParent_eq (f : VilenkinMartingale m) (j : ℤ) :
    (⋃ p : {p : Σ k : ℕ, (∀ i : Fin k, ZMod (m i)) // IsVilenkinMaximalParent m f j p.1 p.2},
      vilenkinInterval m p.val.1 (vilenkinCosetRep m p.val.2)) = vilenkinParentCover m f j := by
  ext x; simp only [Set.mem_iUnion, Subtype.exists]; refine ⟨fun ⟨⟨k, q⟩, hq, hxq⟩ ↦
    ⟨vilenkinInterval m k (vilenkinCosetRep m q), hq.1, hxq⟩, fun hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (vilenkinParentStopping_lt_top_iff.2 hx).ne
  obtain ⟨hk_mem, hk_min⟩ := vilenkinParentStopping_eq_natCast_iff.1 hk.symm
  have hrep := vilenkinInterval_vilenkinCosetRep_vilenkinPrefix (m := m) k x
  refine ⟨⟨k, vilenkinPrefix m k x⟩, ⟨by rwa [hrep], fun ℓ hℓ hmem ↦ hk_min ℓ hℓ ?_⟩,
    by rw [hrep]; exact self_mem_vilenkinInterval k x⟩
  have hsub : vilenkinInterval m ℓ (vilenkinCosetRep m (vilenkinPrefix m k x)) =
      vilenkinInterval m ℓ x := vilenkinInterval_eq_of_mem (mem_vilenkinInterval.2 fun i hi ↦ by
    rw [vilenkinCosetRep_apply_of_lt _ (hi.trans hℓ), vilenkinPrefix_apply])
  rwa [← hsub]

/-- Every parent-interval cover `vilenkinParentCover m f j` is Borel measurable on $G_m$. -/
@[measurability] theorem measurableSet_vilenkinParentCover [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (j : ℤ) : MeasurableSet (vilenkinParentCover m f j) :=
  iUnion_vilenkinMaximalParent_eq f j ▸ MeasurableSet.iUnion fun p ↦
    measurableSet_vilenkinInterval p.val.1 _

/-- Exact measure identity $\mu_m(\widetilde{\Omega}_j) = \sum_{r} \mu_m(I^{(j,r)})$. -/
theorem vilenkinMeasure_vilenkinParentCover_eq_tsum [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (j : ℤ) : vilenkinMeasure m (vilenkinParentCover m f j) =
      ∑' p : {p : Σ k : ℕ, (∀ i : Fin k, ZMod (m i)) // IsVilenkinMaximalParent m f j p.1 p.2},
        vilenkinMeasure m (vilenkinInterval m p.val.1 (vilenkinCosetRep m p.val.2)) :=
  iUnion_vilenkinMaximalParent_eq f j ▸ measure_iUnion (pairwiseDisjoint_vilenkinMaximalParent f j)
    fun p ↦ measurableSet_vilenkinInterval p.val.1 _

/-- For a zero-mean martingale, $\Omega_j \subseteq \widetilde{\Omega}_j$. -/
theorem vilenkinExceedanceSet_subset_vilenkinParentCover [IsVilenkinSeq m]
    {f : VilenkinMartingale m} (hf0 : f.IsZeroMean) (j : ℤ) :
    vilenkinExceedanceSet m f j ⊆ vilenkinParentCover m f j := fun x hx ↦ by
  obtain ⟨n, hn⟩ := mem_vilenkinExceedanceSet_iff_exists.1 hx
  have hn_pos : 1 ≤ n := by
    by_contra h0; obtain rfl : n = 0 := by omega
    have h0' := VilenkinMartingale.isZeroMean_iff.1 hf0 x
    rw [h0', norm_zero] at hn; exact not_lt_of_ge (by positivity) hn
  exact mem_vilenkinParentCover_iff_exists_interval.2 ⟨n - 1,
    vilenkinInterval_mem_parentIntervals_iff.2 ⟨x, self_mem_vilenkinInterval _ x, by
      rwa [show n - 1 + 1 = n by omega]⟩⟩

/-- Monotonicity $\widetilde{\Omega}_{j+1} \subseteq \widetilde{\Omega}_j$. -/
theorem vilenkinParentCover_mono_int (f : VilenkinMartingale m) (j : ℤ) :
    vilenkinParentCover m f (j + 1) ⊆ vilenkinParentCover m f j := fun x hx ↦ by
  obtain ⟨J, ⟨n, y, hn, rfl, hy⟩, hxJ⟩ := mem_vilenkinParentCover.1 hx
  refine mem_vilenkinParentCover.2 ⟨_, ⟨n, y, hn, rfl, fun u hu ↦ lt_of_le_of_lt ?_ (hy u hu)⟩, hxJ⟩
  rw [zpow_add_one₀ (by norm_num)]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j]

/-- Parent-cover measure bound $\mu_m(\widetilde{\Omega}_j) \le (\sup_k m_k)\,\mu_m(\Omega_j)$. -/
theorem vilenkinMeasure_vilenkinParentCover_le [IsBoundedVilenkinSeq m] (f : VilenkinMartingale m)
    (j : ℤ) : vilenkinMeasure m (vilenkinParentCover m f j) ≤
      (vilenkinSupBound m : ℝ≥0∞) * vilenkinMeasure m (vilenkinExceedanceSet m f j) := by
  let Λ := {p : Σ k : ℕ, (∀ i : Fin k, ZMod (m i)) // IsVilenkinMaximalParent m f j p.1 p.2}
  let I (p : Λ) := vilenkinInterval m p.val.1 (vilenkinCosetRep m p.val.2)
  have hterm : ∀ p : Λ, vilenkinMeasure m (I p) ≤
      (vilenkinSupBound m : ℝ≥0∞) * vilenkinMeasure m (I p ∩ vilenkinExceedanceSet m f j) := by
    rintro ⟨⟨k, q⟩, hq⟩; obtain ⟨y, hyI, _⟩ := vilenkinInterval_mem_parentIntervals_iff.1 hq.1
    have hmeas_child : (vilenkinModulus m (k + 1) : ℝ≥0∞)⁻¹ ≤
        vilenkinMeasure m (I ⟨⟨k, q⟩, hq⟩ ∩ vilenkinExceedanceSet m f j) :=
      (vilenkinMeasure_vilenkinInterval (k + 1) y).symm ▸ measure_mono fun u hu ↦ ⟨by
        change u ∈ vilenkinInterval m k (vilenkinCosetRep m q)
        rw [← vilenkinInterval_eq_of_mem hyI]; exact vilenkinInterval_anti y (Nat.le_succ k) hu,
        mem_vilenkinExceedanceSet_iff_exists.2 ⟨k + 1, by
          rwa [measurable_vilenkinFiltration_iff.1 (f.measurable_level (k + 1)) y u hu]⟩⟩
    have hm : (1 : ℝ≥0∞) ≤ (vilenkinSupBound m : ℝ≥0∞) * (m k : ℝ≥0∞)⁻¹ := by
      rw [mul_comm, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le
        (Or.inl (Nat.cast_ne_zero.2 (IsVilenkinSeq.ne_zero k))) (Or.inl (ENNReal.natCast_ne_top _)),
        one_mul]; exact Nat.cast_le.2 (le_vilenkinSupBound k)
    have hMk : (vilenkinModulus m k : ℝ≥0∞)⁻¹ ≤
        (vilenkinSupBound m : ℝ≥0∞) * (vilenkinModulus m (k + 1) : ℝ≥0∞)⁻¹ :=
      (one_mul _).symm.trans_le ((mul_le_mul hm le_rfl bot_le bot_le).trans_eq (by
        rw [vilenkinModulus_succ (m := m) k, Nat.cast_mul, ENNReal.mul_inv
          (Or.inl (Nat.cast_ne_zero.2 (IsVilenkinSeq.ne_zero k)))
          (Or.inl (ENNReal.natCast_ne_top _))]; ring))
    rw [show I ⟨⟨k, q⟩, hq⟩ = vilenkinInterval m k (vilenkinCosetRep m q) from rfl,
      vilenkinMeasure_vilenkinInterval]; exact hMk.trans (mul_le_mul_right hmeas_child _)
  calc vilenkinMeasure m (vilenkinParentCover m f j)
      = ∑' p : Λ, vilenkinMeasure m (I p) := vilenkinMeasure_vilenkinParentCover_eq_tsum f j
    _ ≤ ∑' p : Λ, (vilenkinSupBound m : ℝ≥0∞) *
          vilenkinMeasure m (I p ∩ vilenkinExceedanceSet m f j) := tsum_le_tsum hterm
    _ = (vilenkinSupBound m : ℝ≥0∞) *
          vilenkinMeasure m (⋃ p : Λ, I p ∩ vilenkinExceedanceSet m f j) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun _ _ hne ↦
          (pairwiseDisjoint_vilenkinMaximalParent f j hne).mono Set.inter_subset_left
            Set.inter_subset_left) fun p ↦ (measurableSet_vilenkinInterval p.val.1 _).inter
          (measurableSet_vilenkinExceedanceSet m f j)]
    _ ≤ _ := mul_le_mul_right (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)) _

/-- Stopping-time measurability: $\{\nu_j \le n\} \in \mathcal{F}_n$ for every $n$. -/
theorem measurableSet_vilenkinParentStopping_le [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (j : ℤ) (n : ℕ) :
    MeasurableSet[vilenkinFiltration m n] {x | vilenkinParentStopping m f j x ≤ (n : ℕ∞)} :=
  measurableSet_vilenkinFiltration_iff.2 fun _ hx _ hy ↦ vilenkinParentStopping_le_of_mem hx hy

/-- Monotonicity $\nu_j(x) \le \nu_{j+1}(x)$ everywhere on $G_m$. -/
theorem vilenkinParentStopping_mono_int (f : VilenkinMartingale m) (j : ℤ) (x : VilenkinGroup m) :
    vilenkinParentStopping m f j x ≤ vilenkinParentStopping m f (j + 1) x := by
  rw [vilenkinParentStopping_def, vilenkinParentStopping_def]
  refine iInf_mono fun k ↦ iInf_mono' fun ⟨n, y, hn, heq, hy⟩ ↦
    ⟨⟨n, y, hn, heq, fun u hu ↦ lt_of_le_of_lt ?_ (hy u hu)⟩, le_rfl⟩
  rw [zpow_add_one₀ (by norm_num)]; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) j]

private lemma vilenkinStoppedFun_of_le {f : VilenkinMartingale m} {j : ℤ} {n : ℕ}
    {x : VilenkinGroup m} (h : (n : ℕ∞) ≤ vilenkinParentStopping m f j x) :
    (ENat.recTopCoe (f n x) (fun k ↦ f (min n k) x) (vilenkinParentStopping m f j x) : ℂ) =
      f n x := by cases hν : vilenkinParentStopping m f j x with
  | top => rfl | coe k => rw [hν, ENat.natCast_le_natCast] at h; simp [min_eq_left h]

private lemma vilenkinStoppedFun_of_lt {f : VilenkinMartingale m} {j : ℤ} {n k : ℕ}
    {x : VilenkinGroup m} (hx : vilenkinParentStopping m f j x = (k : ℕ∞)) (hk : k < n) :
    (ENat.recTopCoe (f n x) (fun k ↦ f (min n k) x) (vilenkinParentStopping m f j x) : ℂ) =
      f k x := by rw [hx]; simp [min_eq_right hk.le]

/-- Stopped Vilenkin martingale $f^{\nu_j} = (f^{(n \wedge \nu_j)})_{n \in \mathbb{N}}$. -/
noncomputable def vilenkinStoppedMartingale [IsVilenkinSeq m] (f : VilenkinMartingale m) (j : ℤ) :
    VilenkinMartingale m :=
  let Fn := fun r x ↦
    ENat.recTopCoe (f r x) (fun k ↦ f (min r k) x) (vilenkinParentStopping m f j x)
  have hmeas : ∀ r, Measurable[vilenkinFiltration m r] (Fn r) := fun r ↦
    measurable_vilenkinFiltration_iff.2 fun x y hy ↦ by
      by_cases hx : vilenkinParentStopping m f j x < (r : ℕ∞)
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (lt_of_lt_of_le hx le_top).ne_top
        rw [← hk, ENat.natCast_lt_natCast] at hx
        rw [show Fn r x = f k x from vilenkinStoppedFun_of_lt hk.symm hx,
          show Fn r y = f k y from vilenkinStoppedFun_of_lt
            (vilenkinParentStopping_eq_of_mem hk.symm (vilenkinInterval_anti x hx.le hy)) hx]
        exact measurable_vilenkinFiltration_iff.1 (f.measurable_level k) x y
          (vilenkinInterval_anti x hx.le hy)
      · rw [not_lt] at hx; have hy_le : (r : ℕ∞) ≤ vilenkinParentStopping m f j y := by
          by_contra hylt; rw [not_le] at hylt
          obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (lt_of_lt_of_le hylt le_top).ne_top
          rw [← hk, ENat.natCast_lt_natCast] at hylt
          have hxn : x ∈ vilenkinInterval m r y :=
            (vilenkinInterval_eq_of_mem hy).symm ▸ self_mem_vilenkinInterval r x
          rw [vilenkinParentStopping_eq_of_mem hk.symm (vilenkinInterval_anti y hylt.le hxn),
            ENat.natCast_le_natCast] at hx; omega
        rw [show Fn r x = f r x from vilenkinStoppedFun_of_le hx,
          show Fn r y = f r y from vilenkinStoppedFun_of_le hy_le]
        exact measurable_vilenkinFiltration_iff.1 (f.measurable_level r) x y hy
  have hstep : ∀ n, vilenkinCondExp m n (Fn (n + 1)) = Fn n := fun n ↦ by
    let A := {x | vilenkinParentStopping m f j x ≤ (n : ℕ∞)}ᶜ
    have hA : MeasurableSet[vilenkinFiltration m n] A :=
      (measurableSet_vilenkinParentStopping_le f j n).compl
    have hdiff : Fn (n + 1) = Fn n + A.indicator (f (n + 1) - f n) := by
      ext x; by_cases hx : vilenkinParentStopping m f j x ≤ (n : ℕ∞)
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (lt_of_le_of_lt hx (ENat.natCast_lt_top n)).ne
        rw [← hk, ENat.natCast_le_natCast] at hx; dsimp only [Fn]
        simp [A, hx, ← hk, min_eq_right (hx.trans (Nat.le_succ n))]
      · have hx_succ : ((n + 1 : ℕ) : ℕ∞) ≤ vilenkinParentStopping m f j x := by
          cases hν : vilenkinParentStopping m f j x with | top => exact le_top | coe k =>
            rw [hν, ENat.natCast_le_natCast] at hx; rw [ENat.natCast_le_natCast]; omega
        rw [Pi.add_apply, Set.indicator_of_mem (by simp [A, hx]), Pi.sub_apply]; dsimp only [Fn]
        rw [vilenkinStoppedFun_of_le (le_of_not_ge hx), vilenkinStoppedFun_of_le hx_succ]; ring
    rw [hdiff, vilenkinCondExp_add (integrable_of_measurable_vilenkinFiltration (hmeas n))
        (((f.integrable (n + 1)).sub (f.integrable n)).indicator (vilenkinFiltration_le m n _ hA)),
      vilenkinCondExp_eq_self_of_measurable (hmeas n), vilenkinCondExp_indicator hA,
      vilenkinCondExp_sub (f.integrable (n + 1)) (f.integrable n),
      f.condExp_eq (Nat.le_succ n), f.condExp_eq le_rfl, sub_self]; ext x; simp
  { toFun := Fn, measurable_level := hmeas
    condExp_level := fun n k hnk ↦ by induction hnk with
      | refl => exact vilenkinCondExp_eq_self_of_measurable (hmeas n)
      | @step k hnk ih =>
        rw [← vilenkinCondExp_vilenkinCondExp
          (integrable_of_measurable_vilenkinFiltration (hmeas (k + 1))) hnk]
        exact (congrArg (vilenkinCondExp m n) (hstep k)).trans ih }

/-- Pointwise evaluation of the stopped martingale $f^{\nu_j}$. -/
@[simp, grind =] theorem vilenkinStoppedMartingale_apply [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (j : ℤ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinStoppedMartingale f j n x =
      ENat.recTopCoe (f n x) (fun k ↦ f (min n k) x) (vilenkinParentStopping m f j x) := by rfl

/-- On $\{x : n \le \nu_j(x)\}$, the stopped martingale agrees with $f^{(n)}(x)$. -/
theorem vilenkinStoppedMartingale_apply_of_le [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (j : ℤ) {n : ℕ} {x : VilenkinGroup m} (h : (n : ℕ∞) ≤ vilenkinParentStopping m f j x) :
    vilenkinStoppedMartingale f j n x = f n x := vilenkinStoppedFun_of_le h

/-- On $\{x : \nu_j(x) = k\}$ with $k < n$, the stopped martingale agrees with $f^{(k)}(x)$. -/
theorem vilenkinStoppedMartingale_apply_of_lt [IsVilenkinSeq m] (f : VilenkinMartingale m)
    (j : ℤ) {n k : ℕ} {x : VilenkinGroup m}
    (hx : vilenkinParentStopping m f j x = (k : ℕ∞)) (hk : k < n) :
    vilenkinStoppedMartingale f j n x = f k x := vilenkinStoppedFun_of_lt hx hk

/-- The stopped martingale $f^{\nu_j}$ preserves real-valuedness. -/
theorem IsRealValued.vilenkinStoppedMartingale [IsVilenkinSeq m] {f : VilenkinMartingale m}
    (hf : f.IsRealValued) (j : ℤ) : (vilenkinStoppedMartingale f j).IsRealValued :=
  VilenkinMartingale.isRealValued_iff.2 fun n x ↦ by
    have hf' := VilenkinMartingale.isRealValued_iff.1 hf; rw [vilenkinStoppedMartingale_apply]
    cases vilenkinParentStopping m f j x with | top => exact hf' n x | coe k => exact hf' _ x

/-- The stopped martingale $f^{\nu_j}$ preserves zero-mean ($f^{(0)} \equiv 0$). -/
theorem IsZeroMean.vilenkinStoppedMartingale [IsVilenkinSeq m] {f : VilenkinMartingale m}
    (hf0 : f.IsZeroMean) (j : ℤ) : (vilenkinStoppedMartingale f j).IsZeroMean :=
  VilenkinMartingale.isZeroMean_iff.2 fun x ↦ by
    have hf0' := VilenkinMartingale.isZeroMean_iff.1 hf0; rw [vilenkinStoppedMartingale_apply]
    cases vilenkinParentStopping m f j x with | top => exact hf0' x | coe k => simp [hf0' x]

/-- Uniform $L^\infty$ bound $\|f^{(n \wedge \nu_j)}(x)\| \le 2^j$ for a zero-mean martingale. -/
theorem norm_vilenkinStoppedMartingale_le [IsVilenkinSeq m] {f : VilenkinMartingale m}
    (hf0 : f.IsZeroMean) (j : ℤ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinStoppedMartingale f j n x‖ ≤ (2 : ℝ) ^ j := by
  let q : ℕ := ENat.recTopCoe n (fun k ↦ min n k) (vilenkinParentStopping m f j x)
  have hval : vilenkinStoppedMartingale f j n x = f q x := by
    rw [vilenkinStoppedMartingale_apply]; dsimp only [q]
    cases vilenkinParentStopping m f j x <;> rfl
  have hq_le : (q : ℕ∞) ≤ vilenkinParentStopping m f j x := by
    dsimp only [q]; cases vilenkinParentStopping m f j x with
    | top => exact le_top | coe k => simp [min_le_right n k]
  rw [hval]; by_contra hgt; rw [not_le] at hgt
  have hq_pos : 1 ≤ q := by
    by_contra h0; have hq0 : q = 0 := by omega
    have h0' := VilenkinMartingale.isZeroMean_iff.1 hf0 x
    rw [hq0, h0', norm_zero] at hgt; exact not_lt_of_ge (by positivity) hgt
  have hmem := vilenkinInterval_mem_parentIntervals_iff.2
    ⟨x, self_mem_vilenkinInterval (q - 1) x, by rwa [show q - 1 + 1 = q by omega]⟩
  have := ENat.natCast_le_natCast.1
    (hq_le.trans (vilenkinParentStopping_def m f j x ▸ iInf₂_le (q - 1) hmem)); omega

/-- Stabilization at large thresholds: for each fixed $n \in \mathbb{N}$, there exists $L \ge 0$
such that $2^j \ge L$ forces $\nu_j(x) \ge n$ and $f^{(n \wedge \nu_j)}(x) = f^{(n)}(x)$ for all
$x \in G_m$. -/
theorem exists_le_vilenkinParentStopping_and_vilenkinStoppedMartingale_eq [IsVilenkinSeq m]
    (f : VilenkinMartingale m) (n : ℕ) :
    ∃ L ≥ 0, ∀ j : ℤ, L ≤ (2 : ℝ) ^ j → ∀ x : VilenkinGroup m,
      (n : ℕ∞) ≤ vilenkinParentStopping m f j x ∧ vilenkinStoppedMartingale f j n x = f n x := by
  choose C hC0 hC using fun k ↦ exists_norm_le_of_measurable_vilenkinFiltration
    (f.measurable_level k)
  refine ⟨∑ k ∈ Finset.range (n + 1), C k, Finset.sum_nonneg fun k _ ↦ hC0 k, fun j hj x ↦ ?_⟩
  have hle : (n : ℕ∞) ≤ vilenkinParentStopping m f j x := le_vilenkinParentStopping_iff.2
    fun k hk ↦ ENat.natCast_le_natCast.2 <| by
      by_contra hlt; obtain ⟨y, _, hygt⟩ := vilenkinInterval_mem_parentIntervals_iff.1 hk
      linarith [hC (k + 1) y, Finset.single_le_sum (fun i _ ↦ hC0 i)
        (Finset.mem_range.2 (by omega : k + 1 < n + 1))]
  exact ⟨hle, vilenkinStoppedMartingale_apply_of_le f j hle⟩

end ParentStopping

/-! ### Weisz Atomic Characterization of $H_p(G_m)$ ($0 < p \le 1$) -/

section AtomicSufficiency
variable {m : ℕ → ℕ}

private lemma rpow_finset_sum_le {ι : Type*} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (s : Finset ι)
    {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) : (∑ i ∈ s, g i) ^ p ≤ ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with | empty => simp [hp.ne'] | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs0 := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow (hg a (Finset.mem_insert_self a s)) (Finset.sum_nonneg hs0)
      hp.le hp1).trans (add_le_add le_rfl (ih hs0))

private lemma rpow_finset_sum_le_ennreal {ι : Type*} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ι) (g : ι → ℝ≥0∞) : (∑ i ∈ s, g i) ^ p ≤ ∑ i ∈ s, g i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp] | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

private lemma ennreal_rpow_tsum_le_tsum_rpow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (g : ℕ → ℝ≥0∞) : (∑' k : ℕ, g k) ^ p ≤ ∑' k : ℕ, g k ^ p := by
  refine le_of_forall_lt fun b hb ↦ ?_
  have hb_rpow : b ^ (1 / p) < ∑' k : ℕ, g k := (ENNReal.rpow_lt_rpow hb (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one])
  rw [ENNReal.tsum_eq_iSup_nat] at hb_rpow; obtain ⟨K, hK⟩ := lt_iSup_iff.1 hb_rpow
  have hb1 : b = (b ^ (1 / p)) ^ p := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  calc b = (b ^ (1 / p)) ^ p := hb1
    _ < (∑ k ∈ Finset.range K, g k) ^ p := ENNReal.rpow_lt_rpow hK hp
    _ ≤ ∑' k : ℕ, g k ^ p := (rpow_finset_sum_le_ennreal hp hp1 _ _).trans (sum_le_tsum _)

private lemma summable_abs_of_summable_abs_rpow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {μw : ℕ → ℝ} (hμ : Summable fun k ↦ |μw k| ^ p) :
    Summable (fun k ↦ |μw k|) ∧ ∑' k, |μw k| ≤ (∑' k, |μw k| ^ p) ^ (1 / p) := by
  have hbound : ∀ s : Finset ℕ, ∑ k ∈ s, |μw k| ≤ (∑' k, |μw k| ^ p) ^ (1 / p) := fun s ↦ by
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) _)
      ((rpow_finset_sum_le hp hp1 s fun k _ ↦ abs_nonneg (μw k)).trans
        (hμ.sum_le_tsum s fun k _ ↦ by positivity)) (one_div_nonneg.2 hp.le)
    rwa [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), mul_one_div_cancel hp.ne',
      Real.rpow_one] at h2
  exact ⟨summable_of_sum_le (fun _ ↦ abs_nonneg _) hbound,
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) hbound⟩

/-- Uniform bound $\|S_{M_n} a(x)\| \le M_n^{1/p}$ for every general simple $p$-atom ($p > 0$). -/
theorem IsSimpleAtom.norm_vilenkinPartialSum_vilenkinModulus_le [IsVilenkinSeq m] {p : ℝ}
    (hp : 0 < p) {a : VilenkinGroup m → ℂ} (ha : IsSimpleAtom m p a) (n : ℕ)
    (x : VilenkinGroup m) :
    ‖vilenkinPartialSum m (vilenkinModulus m n) a x‖ ≤ (vilenkinModulus m n : ℝ) ^ (1 / p) := by
  rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus ha.integrable n x]
  rcases isSimpleAtom_iff.1 ha with ha_zm | ⟨c, hc, rfl⟩
  · obtain ⟨N, z, ha₀⟩ := isZeroMeanSimpleAtom_iff.1 ha_zm
    by_cases hn : n ≤ N
    · rw [ha₀.vilenkinCondExp_eq_zero_of_le hn x, norm_zero]; positivity
    · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (isZeroMeanSimpleAtomOn_iff.1 ha₀).2.2.2
      rw [measureReal_vilenkinInterval, neg_div, Real.inv_rpow (Nat.cast_nonneg _),
        Real.rpow_neg (Nat.cast_nonneg _), inv_inv, ENNReal.toReal_ofReal (by positivity)] at h1
      exact (norm_vilenkinCondExp_le_eLpNorm_top ha₀.memLp_top n x).trans <| h1.trans <|
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.2 (vilenkinModulus_mono (Nat.le_of_not_ge hn))) (by positivity)
  · rw [vilenkinCondExp_const]
    exact hc.trans (Real.one_le_rpow (Nat.one_le_cast.2 (vilenkinModulus_pos n)) (by positivity))

private lemma IsSimpleAtom.norm_mul_partialSum_le [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleAtom m p a) (w : ℝ) (n : ℕ) (x : VilenkinGroup m) :
    ‖(w : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) a x‖ ≤
      |w| * (vilenkinModulus m n : ℝ) ^ (1 / p) :=
  (norm_mul _ _).trans_le (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.norm_vilenkinPartialSum_vilenkinModulus_le hp n x)
      (abs_nonneg _))

/-- Hardy norm bound for any Vilenkin martingale represented levelwise by a pointwise convergent
$\ell^p$ series of general simple $p$-atoms ($0 < p \le 1$). -/
theorem vilenkinHardyENorm_rpow_le_of_hasSum_isSimpleAtom [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ k, IsSimpleAtom m p (a k))
    {μw : ℕ → ℝ} (hμ : Summable fun k ↦ |μw k| ^ p) (f : VilenkinMartingale m)
    (hf : ∀ n x, HasSum (fun k ↦ (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x)
      (f n x)) :
    MemMartingaleHp m f p ∧ vilenkinHardyENorm m p f ^ p ≤ ∑' k, ENNReal.ofReal (|μw k| ^ p) ∧
      vilenkinHardyNorm m p f ≤ (∑' k, |μw k| ^ p) ^ (1 / p) := by
  let fa := fun k ↦ VilenkinMartingale.ofIntegrable m (a k) (ha k).integrable
  have hμ1 := (summable_abs_of_summable_abs_rpow hp hp1 hμ).1
  have hmax_pt : ∀ x, vilenkinMaximal m f x ≤
      ∑' k, ENNReal.ofReal |μw k| * vilenkinMaximal m (fa k) x := fun x ↦
    vilenkinMaximal_def m f x ▸ iSup_le fun n ↦ by
    have hnorm_sum : Summable fun k ↦ ‖(μw k : ℂ) * fa k n x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
        rw [VilenkinMartingale.ofIntegrable_eq_vilenkinPartialSum]
        exact (ha k).norm_mul_partialSum_le hp (μw k) n x) (hμ1.mul_right _)
    have hle_real : ‖f n x‖ ≤ ∑' k, |μw k| * ‖fa k n x‖ := (hf n x).tsum_eq ▸
      (norm_tsum_le_tsum_norm (hnorm_sum.congr fun k ↦ by
        rw [VilenkinMartingale.ofIntegrable_eq_vilenkinPartialSum])).trans_eq (tsum_congr fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          VilenkinMartingale.ofIntegrable_eq_vilenkinPartialSum])
    exact (ofReal_norm (f n x)).symm ▸ ((ENNReal.ofReal_le_ofReal hle_real).trans_eq
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hnorm_sum.congr fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))).trans (tsum_le_tsum fun k ↦ by
          rw [ENNReal.ofReal_mul (abs_nonneg _), ofReal_norm]
          exact mul_le_mul_right (le_vilenkinMaximal (fa k) n x) _)
  have hhardy_le : vilenkinHardyENorm m p f ^ p ≤ ∑' k, ENNReal.ofReal (|μw k| ^ p) :=
    calc vilenkinHardyENorm m p f ^ p = ∫⁻ x, vilenkinMaximal m f x ^ p ∂vilenkinMeasure m := by
          rw [vilenkinHardyENorm_eq_lintegral_rpow hp, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ ∫⁻ x, ∑' k, ENNReal.ofReal (|μw k| ^ p) * vilenkinMaximal m (fa k) x ^ p
            ∂vilenkinMeasure m := lintegral_mono fun x ↦ ((ENNReal.rpow_le_rpow (hmax_pt x) hp.le)
          |>.trans (ennreal_rpow_tsum_le_tsum_rpow hp hp1 _)).trans_eq (tsum_congr fun k ↦ by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le])
      _ = ∑' k, ENNReal.ofReal (|μw k| ^ p) *
            ∫⁻ x, vilenkinMaximal m (fa k) x ^ p ∂vilenkinMeasure m := by
          rw [lintegral_tsum fun k ↦
            (((measurable_vilenkinMaximal m (fa k)).pow_const p).const_mul _).aemeasurable]
          exact tsum_congr fun k ↦ lintegral_const_mul _
            ((measurable_vilenkinMaximal m (fa k)).pow_const p)
      _ ≤ ∑' k, ENNReal.ofReal (|μw k| ^ p) * 1 := tsum_le_tsum fun k ↦ mul_le_mul_right (by
          have h1 := ENNReal.rpow_le_rpow ((ha k).vilenkinHardyENorm_le_one hp) hp.le
          rwa [ENNReal.one_rpow, vilenkinHardyENorm_eq_lintegral_rpow hp, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp.ne', ENNReal.rpow_one] at h1) _
      _ = _ := by simp
  have hlt_top : vilenkinHardyENorm m p f < ⊤ := lt_top_iff_ne_top.2 fun hnot ↦ by
    have h := hhardy_le.trans_lt hμ.tsum_ofReal_lt_top
    rw [hnot, ENNReal.top_rpow_of_pos hp] at h; exact lt_irrefl ⊤ h
  have htsum_nn : 0 ≤ ∑' k, |μw k| ^ p := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have h1 := ENNReal.rpow_le_rpow hhardy_le (one_div_nonneg.2 hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ,
    ENNReal.ofReal_rpow_of_nonneg htsum_nn (by positivity)] at h1
  exact ⟨memMartingaleHp_iff.2 ⟨hp, hlt_top⟩, hhardy_le, by
    simpa [vilenkinHardyNorm_def, ENNReal.toReal_ofReal (Real.rpow_nonneg htsum_nn _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1⟩

/-- Construction of the $H_p(G_m)$ martingale from an $\ell^p$-weighted family of general simple
$p$-atoms ($0 < p \le 1$): uniform levelwise convergence, $H_p$ membership, norm bound, and
zero-mean preservation when all atoms have zero mean. -/
theorem tendstoUniformly_vilenkinPartialSum_of_isSimpleAtom [IsVilenkinSeq m] {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ k, IsSimpleAtom m p (a k))
    {μw : ℕ → ℝ} (hμ : Summable fun k ↦ |μw k| ^ p) :
    ∃ f : VilenkinMartingale m,
      (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      MemMartingaleHp m f p ∧ vilenkinHardyENorm m p f ^ p ≤ ∑' k, ENNReal.ofReal (|μw k| ^ p) ∧
      vilenkinHardyNorm m p f ≤ (∑' k, |μw k| ^ p) ^ (1 / p) ∧
      ((∀ k, IsZeroMeanSimpleAtom m p (a k)) → f.IsZeroMean) := by
  have hμ1 := (summable_abs_of_summable_abs_rpow hp hp1 hμ).1
  let F := fun n x ↦ ∑' k, (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x
  have hterm_bdd := fun n k x ↦ (ha k).norm_mul_partialSum_le hp (μw k) n x
  have hsumm_u := fun n ↦ hμ1.mul_right ((vilenkinModulus m n : ℝ) ^ (1 / p))
  have hmeas : ∀ n, Measurable[vilenkinFiltration m n] (F n) := fun n ↦
    measurable_vilenkinFiltration_iff.2 fun x y hy ↦ tsum_congr fun k ↦ by
      rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (ha k).integrable n y,
        ← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (ha k).integrable n x,
        measurable_vilenkinFiltration_iff.1 (measurable_vilenkinCondExp_filtration n (a k)) x y hy]
  have hcond : ∀ ⦃n k : ℕ⦄, n ≤ k → vilenkinCondExp m n (F k) = F n := fun n k hnk ↦ by
    ext x; rw [vilenkinCondExp_def]
    let g := fun j t ↦ (μw j : ℂ) * vilenkinPartialSum m (vilenkinModulus m k) (a j) t
    have hsumm_lint : ∑' j, ∫⁻ t in vilenkinInterval m n x, ‖g j t‖ₑ ∂vilenkinMeasure m ≠ ∞ :=
      ne_top_of_le_ne_top (hsumm_u k).tsum_ofReal_ne_top <| tsum_le_tsum fun j ↦
        (setLIntegral_mono' (measurableSet_vilenkinInterval n x) fun t _ ↦
          (ofReal_norm (g j t)).symm ▸ ENNReal.ofReal_le_ofReal (hterm_bdd k j t)).trans <| by
            rw [setLIntegral_const]; exact mul_le_of_le_one_right bot_le
              ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    rw [show F k = fun t ↦ ∑' j, g j t from rfl, integral_tsum (fun j ↦
        ((continuous_vilenkinPartialSum m _ (a j)).const_mul _).aestronglyMeasurable) hsumm_lint,
      ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    change (vilenkinModulus m n : ℂ) * ∫ t in vilenkinInterval m n x,
        (μw j : ℂ) * vilenkinPartialSum m (vilenkinModulus m k) (a j) t ∂vilenkinMeasure m = _
    simp_rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (ha j).integrable k]
    rw [show (fun t ↦ (μw j : ℂ) * vilenkinCondExp m k (a j) t) =
        fun t ↦ (μw j : ℂ) • vilenkinCondExp m k (a j) t from rfl, integral_smul, smul_eq_mul,
      mul_left_comm, ← vilenkinCondExp_def, vilenkinCondExp_vilenkinCondExp (ha j).integrable hnk,
      vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus (ha j).integrable n x]
  let f : VilenkinMartingale m := ⟨F, hmeas, hcond⟩
  obtain ⟨hmem, henorm, hnorm⟩ := vilenkinHardyENorm_rpow_le_of_hasSum_isSimpleAtom hp hp1 ha hμ f
    fun n x ↦ (Summable.of_norm_bounded (hsumm_u n) (hterm_bdd n · x)).hasSum
  refine ⟨f, fun n ↦ tendstoUniformly_tsum_nat (hsumm_u n) (hterm_bdd n), hmem, henorm, hnorm,
    fun hzero ↦ VilenkinMartingale.isZeroMean_iff.2 fun x ↦ (tsum_congr fun k ↦ ?_).trans tsum_zero⟩
  obtain ⟨N, z, ha₀⟩ := isZeroMeanSimpleAtom_iff.1 (hzero k)
  rw [ha₀.vilenkinPartialSum_eq_zero_of_le (vilenkinModulus_mono (Nat.zero_le N)) x, mul_zero]

/-- Any martingale $f$ obtained as a uniform levelwise limit of an $\ell^p$-weighted series of
general simple $p$-atoms ($0 < p \le 1$) belongs to $H_p(G_m)$ with explicit norm control. -/
theorem memMartingaleHp_of_tendstoUniformly_isSimpleAtom [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {a : ℕ → VilenkinGroup m → ℂ} (ha : ∀ k, IsSimpleAtom m p (a k))
    {μw : ℕ → ℝ} (hμ : Summable fun k ↦ |μw k| ^ p) (f : VilenkinMartingale m)
    (hunif : ∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
      (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) :
    MemMartingaleHp m f p ∧ vilenkinHardyENorm m p f ^ p ≤ ∑' k, ENNReal.ofReal (|μw k| ^ p) ∧
      vilenkinHardyNorm m p f ≤ (∑' k, |μw k| ^ p) ^ (1 / p) :=
  vilenkinHardyENorm_rpow_le_of_hasSum_isSimpleAtom hp hp1 ha hμ f fun n x ↦
    (Summable.of_norm_bounded ((summable_abs_of_summable_abs_rpow hp hp1 hμ).1.mul_right
      ((vilenkinModulus m n : ℝ) ^ (1 / p))) fun k ↦
      (ha k).norm_mul_partialSum_le hp (μw k) n x).hasSum_iff_tendsto_nat.2
        ((hunif n).tendsto_at x)

end AtomicSufficiency

section AtomicNecessity
variable {m : ℕ → ℕ}

private lemma lintegral_zpow_exceedance_le {p : ℝ} (hp : 0 < p) (f : VilenkinMartingale m) :
    ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
      vilenkinMeasure m (vilenkinExceedanceSet m f j) ≤
      ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * vilenkinHardyENorm m p f ^ p := by
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  have hC_pos : 0 < (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := div_pos (by positivity) (sub_pos.2 h2p)
  simp_rw [show ∀ j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
      vilenkinMeasure m (vilenkinExceedanceSet m f j) = ∫⁻ x,
      (vilenkinExceedanceSet m f j).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p))) x
        ∂vilenkinMeasure m from fun j ↦
    by rw [lintegral_indicator (measurableSet_vilenkinExceedanceSet m f j), setLIntegral_const]]
  rw [← lintegral_tsum fun j ↦
    (measurable_const.indicator (measurableSet_vilenkinExceedanceSet m f j)).aemeasurable]
  have hpt : ∀ x : VilenkinGroup m, ∑' j : ℤ, (vilenkinExceedanceSet m f j).indicator
        (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p))) x ≤
      ENNReal.ofReal ((2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1)) * vilenkinMaximal m f x ^ p := fun x ↦ by
    rcases eq_or_lt_of_le (bot_le (a := vilenkinMaximal m f x)) with hx0 | hx_pos
    · exact le_of_eq_of_le ((tsum_congr fun j ↦ Set.indicator_of_notMem (fun hj ↦
        not_lt_of_ge bot_le (by rwa [mem_vilenkinExceedanceSet, ← hx0] at hj)) _).trans tsum_zero)
        bot_le
    rcases eq_or_lt_of_le (le_top (a := vilenkinMaximal m f x)) with hx_top | hx_lt
    · rw [hx_top, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']
      exact le_top
    let u := (vilenkinMaximal m f x).toReal
    have hu_pos : 0 < u := ENNReal.toReal_pos hx_pos.ne' hx_lt.ne
    have hu_eq : ENNReal.ofReal u = vilenkinMaximal m f x := ENNReal.ofReal_toReal hx_lt.ne
    let k₀ : ℤ := ⌈Real.log u / Real.log 2⌉ - 1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk₀_lt : (2 : ℝ) ^ (k₀ : ℝ) < u := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      exact (Real.exp_lt_exp.2 ((lt_div_iff₀' hlog2).1 (by
        dsimp only [k₀]; push_cast; linarith [Int.ceil_lt_add_one (Real.log u / Real.log 2)])))
        |>.trans_eq (Real.exp_log hu_pos)
    have hmem_iff : ∀ j : ℤ, x ∈ vilenkinExceedanceSet m f j ↔ j ≤ k₀ := fun j ↦ by
      rw [mem_vilenkinExceedanceSet, ← hu_eq, ENNReal.ofReal_lt_ofReal_iff hu_pos]
      refine ⟨fun hj ↦ ?_, fun hj ↦ lt_of_le_of_lt ?_ hk₀_lt⟩
      · have hle_k₀1 : u ≤ (2 : ℝ) ^ ((k₀ + 1 : ℤ) : ℝ) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          exact (Real.exp_log hu_pos).symm.trans_le (Real.exp_le_exp.2 ((div_le_iff₀' hlog2).1
            (by dsimp only [k₀]; push_cast; linarith [Int.le_ceil (Real.log u / Real.log 2)])))
        by_contra hgt; have hpow : (2 : ℝ) ^ ((k₀ + 1 : ℤ) : ℝ) ≤ (2 : ℝ) ^ j :=
          (Real.rpow_intCast 2 j).symm ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (Int.cast_le.2 (by omega))
        linarith
      · simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.cast_le.2 hj)
    let φ : ℕ → ℤ := fun n ↦ k₀ - (n : ℤ)
    rw [← (show Function.Injective φ from fun a b h ↦ by dsimp [φ] at h; omega).tsum_eq
      (fun j hj ↦ ⟨(k₀ - j).toNat, by
        have := (hmem_iff j).1 (by by_contra h; simp [Set.indicator_of_notMem h] at hj)
        dsimp [φ]; omega⟩)]
    have hlt1 : (2 : ℝ) ^ (-p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hp)
    have hgeom : (1 - (2 : ℝ) ^ (-p))⁻¹ = (2 : ℝ) ^ p / ((2 : ℝ) ^ p - 1) := by
      rw [Real.rpow_neg (by norm_num)]; have : (2 : ℝ) ^ p ≠ 0 := by positivity
      have : (2 : ℝ) ^ p - 1 ≠ 0 := (sub_pos.2 h2p).ne'; field_simp
    have hstep1 : ∑' n : ℕ, (vilenkinExceedanceSet m f (φ n)).indicator
          (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((φ n : ℤ) : ℝ) * p))) x =
        ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * p)) *
          ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-p)) ^ n) := by
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      rw [Set.indicator_of_mem ((hmem_iff _).2 (by dsimp [φ]; omega)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [show ((φ n : ℤ) : ℝ) * p = (k₀ : ℝ) * p + (-p) * (n : ℝ) by
          dsimp [φ]; push_cast; ring, Real.rpow_add (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) n, ← Real.rpow_mul (by norm_num)]
    rw [hstep1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) hlt1),
      tsum_geometric_of_lt_one (by positivity) hlt1, hgeom, ← ENNReal.ofReal_mul (by positivity),
      mul_comm, Real.rpow_mul (by norm_num), ← hu_eq, ENNReal.ofReal_rpow_of_nonneg hu_pos.le hp.le,
      ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hk₀_lt.le hp.le) hC_pos.le)
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul _ ((measurable_vilenkinMaximal m f).pow_const p),
    vilenkinHardyENorm_eq_lintegral_rpow hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

private lemma tsum_int_sub_eq_of_eventually_const {g : ℤ → ℂ} {c : ℂ}
    (hsumm : Summable fun j : ℤ ↦ g (j + 1) - g j)
    (hneg : Filter.Tendsto (fun K : ℕ ↦ g (-(K : ℤ))) Filter.atTop (𝓝 0))
    (hpos : ∃ J₂ : ℤ, 0 ≤ J₂ ∧ ∀ j ≥ J₂, g j = c) : (∑' j : ℤ, (g (j + 1) - g j)) = c := by
  let eZ : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Nat.cast (fun n ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun j ↦ if 0 ≤ j then Sum.inl j.toNat else Sum.inr ((-j - 1).toNat)
      left_inv := by rintro (n | n) <;> simp; omega
      right_inv := by intro j; by_cases h : 0 ≤ j <;> simp [h]; omega }
  let h : ℤ → ℂ := fun j ↦ g (j + 1) - g j
  have hsum_pos : Summable fun n : ℕ ↦ h (n : ℤ) := hsumm.comp_injective fun a b hab ↦ by omega
  have hsum_neg : Summable fun n : ℕ ↦ h (-((n + 1 : ℕ) : ℤ)) :=
    hsumm.comp_injective fun a b hab ↦ by omega
  rw [← Equiv.tsum_eq eZ, (HasSum.sum hsum_pos.hasSum hsum_neg.hasSum).tsum_eq]
  obtain ⟨J₂, _, hJ₂⟩ := hpos; have hpos_val : ∑' n : ℕ, h (n : ℤ) = c - g 0 := by
    rw [tsum_eq_sum (s := Finset.range J₂.toNat) (fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; dsimp only [h]
      rw [hJ₂ ((n : ℤ) + 1) (by omega), hJ₂ (n : ℤ) (by omega), sub_self])]
    have htel : ∑ n ∈ Finset.range J₂.toNat, h (n : ℤ) = g (J₂.toNat : ℤ) - g 0 := by
      dsimp only [h]; induction J₂.toNat with
      | zero => simp | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [htel, hJ₂ _ (by omega)]
  have hneg_tel : ∀ K : ℕ, ∑ n ∈ Finset.range K, h (-((n + 1 : ℕ) : ℤ)) = g 0 - g (-(K : ℤ)) :=
    fun K ↦ by induction K with | zero => simp | succ K ih =>
      rw [Finset.sum_range_succ, ih]; dsimp only [h]; push_cast
      rw [show -((K : ℤ) + 1) + 1 = -(K : ℤ) by ring]; ring
  rw [hpos_val, tendsto_nhds_unique hsum_neg.hasSum.tendsto_sum_nat
    (by simpa using (tendsto_const_nhds (x := g 0).sub hneg).congr fun K ↦ (hneg_tel K).symm),
    sub_add_cancel]

private lemma stopped_diff_ae_eq [IsVilenkinSeq m] {f : VilenkinMartingale m}
    (g : ℤ → VilenkinGroup m → ℂ) (hg_meas : ∀ j, Measurable (g j))
    (hg_tend : ∀ j, Filter.Tendsto (fun n ↦ eLpNorm (vilenkinStoppedMartingale f j n - g j) 2
      (vilenkinMeasure m)) Filter.atTop (𝓝 0)) (j : ℤ) :
    (vilenkinParentCover m f j).indicator (fun x ↦ g (j + 1) x - g j x) =ᵐ[vilenkinMeasure m]
      fun x ↦ g (j + 1) x - g j x := by
  let compl_d := (vilenkinParentCover m f j)ᶜ.indicator (fun x ↦ g (j + 1) x - g j x)
  have hdiff_ae : ∀ n, eLpNorm compl_d 2 (vilenkinMeasure m) ≤
      eLpNorm (vilenkinStoppedMartingale f (j + 1) n - g (j + 1)) 2 (vilenkinMeasure m) +
        eLpNorm (vilenkinStoppedMartingale f j n - g j) 2 (vilenkinMeasure m) := fun n ↦ by
    have hagree : compl_d = (vilenkinParentCover m f j)ᶜ.indicator ((g (j + 1) - g j) -
        (vilenkinStoppedMartingale f (j + 1) n - vilenkinStoppedMartingale f j n)) := by
      ext x; by_cases hx : x ∈ vilenkinParentCover m f j
      · simp [compl_d, Set.indicator_of_notMem (by simp [hx] : x ∉ (vilenkinParentCover m f j)ᶜ)]
      · simp [compl_d, Set.indicator_of_mem (show x ∈ (vilenkinParentCover m f j)ᶜ from hx),
          vilenkinStoppedMartingale_apply,
          vilenkinParentStopping_eq_top_iff.2 (fun hm ↦ hx (vilenkinParentCover_mono_int f j hm)),
          vilenkinParentStopping_eq_top_iff.2 hx]
    rw [hagree]
    calc eLpNorm ((vilenkinParentCover m f j)ᶜ.indicator _) 2 (vilenkinMeasure m)
        ≤ eLpNorm ((g (j + 1) - g j) - (vilenkinStoppedMartingale f (j + 1) n -
            vilenkinStoppedMartingale f j n)) 2 (vilenkinMeasure m) :=
          eLpNorm_mono_eNorm ((((hg_meas (j + 1)).sub (hg_meas j)).sub
            (((vilenkinStoppedMartingale f (j + 1)).measurable n).sub
              ((vilenkinStoppedMartingale f j).measurable n))).indicator
            (measurableSet_vilenkinParentCover f j).compl |>.aestronglyMeasurable) fun x ↦ by
              by_cases hx : x ∈ (vilenkinParentCover m f j)ᶜ <;> simp [Set.indicator, hx]
      _ = eLpNorm ((g (j + 1) - vilenkinStoppedMartingale f (j + 1) n) +
            (vilenkinStoppedMartingale f j n - g j)) 2 (vilenkinMeasure m) := by
          congr 1; ext x; simp; ring
      _ ≤ _ := by rw [eLpNorm_sub_comm (vilenkinStoppedMartingale f (j + 1) n)]
                  exact eLpNorm_add_le (by norm_num)
  have h0 : eLpNorm compl_d 2 (vilenkinMeasure m) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (hg_tend (j + 1)).add (hg_tend j)) hdiff_ae) bot_le
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).1 h0] with x hx
  by_cases hxc : x ∈ vilenkinParentCover m f j
  · simp [Set.indicator_of_mem hxc]
  · have hx0 : g (j + 1) x - g j x = 0 := by
      simpa [compl_d, Set.indicator_of_mem (show x ∈ (vilenkinParentCover m f j)ᶜ from hxc)]
        using hx
    simp [Set.indicator_of_notMem hxc, hx0]

private noncomputable def maximalParentWeight (m : ℕ → ℕ) (f : VilenkinMartingale m) (p : ℝ) :
    ℤ × (Σ k : ℕ, (∀ i : Fin k, ZMod (m i))) → ℝ :=
  {idx | IsVilenkinMaximalParent m f idx.1 idx.2.1 idx.2.2}.indicator fun idx ↦
    3 * (2 : ℝ) ^ idx.1 * ((vilenkinMeasure m).real
      (vilenkinInterval m idx.2.1 (vilenkinCosetRep m idx.2.2))) ^ (1 / p)

private noncomputable def maximalParentAtom (m : ℕ → ℕ) (f : VilenkinMartingale m) (p : ℝ)
    (d : ℤ → VilenkinGroup m → ℂ) :
    ℤ × (Σ k : ℕ, (∀ i : Fin k, ZMod (m i))) → VilenkinGroup m → ℂ :=
  {idx | IsVilenkinMaximalParent m f idx.1 idx.2.1 idx.2.2}.indicator fun idx ↦
    (vilenkinInterval m idx.2.1 (vilenkinCosetRep m idx.2.2)).indicator fun t ↦
      ((maximalParentWeight m f p idx : ℝ) : ℂ)⁻¹ * d idx.1 t

private lemma isZeroMeanSimpleAtomOn_of_maximal_parent [IsVilenkinSeq m] {p : ℝ}
    {f : VilenkinMartingale m} {d : ℤ → VilenkinGroup m → ℂ} (hd_meas : ∀ j, Measurable (d j))
    (hd_norm : ∀ j x, ‖d j x‖ ≤ 3 * (2 : ℝ) ^ j)
    (hd_cond : ∀ j n, vilenkinCondExp m n (d j) =
      vilenkinStoppedMartingale f (j + 1) n - vilenkinStoppedMartingale f j n)
    {j : ℤ} {k : ℕ} {q : ∀ i : Fin k, ZMod (m i)} (hmax : IsVilenkinMaximalParent m f j k q) :
    IsZeroMeanSimpleAtomOn m p k (vilenkinCosetRep m q)
      (maximalParentAtom m f p d (j, ⟨k, q⟩)) := by
  let I := vilenkinInterval m k (vilenkinCosetRep m q)
  let μjr : ℝ := 3 * (2 : ℝ) ^ j * ((vilenkinMeasure m).real I) ^ (1 / p)
  have h2j : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hμjr_pos : 0 < μjr := by
    dsimp only [μjr, I]; rw [measureReal_vilenkinInterval]
    exact mul_pos (mul_pos (by norm_num) h2j)
      (Real.rpow_pos_of_pos (inv_pos.2 (Nat.cast_pos.2 (vilenkinModulus_pos k))) _)
  change IsZeroMeanSimpleAtomOn m p k (vilenkinCosetRep m q) _
  rw [show maximalParentAtom m f p d (j, ⟨k, q⟩) =
      I.indicator (fun x ↦ (μjr : ℂ)⁻¹ * d j x) by
    dsimp only [maximalParentAtom, maximalParentWeight, I, μjr]
    rw [Set.indicator_of_mem hmax, Set.indicator_of_mem hmax]]
  refine IsZeroMeanSimpleAtomOn.of_pointwise
    (((hd_meas j).const_mul _).indicator (measurableSet_vilenkinInterval k _))
    Set.support_indicator_subset ?_ fun t ↦ ?_
  · rw [setIntegral_congr_fun (measurableSet_vilenkinInterval k _)
        (fun t ht ↦ Set.indicator_of_mem ht _), integral_const_mul]
    have hstop_j := vilenkinParentStopping_eq_natCast_iff.2 hmax
    rw [show ∫ t in I, d j t ∂vilenkinMeasure m =
        (vilenkinModulus m k : ℂ)⁻¹ * vilenkinCondExp m k (d j) (vilenkinCosetRep m q) by
          rw [vilenkinCondExp_def, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero k)), one_mul],
      congrFun (hd_cond j k) (vilenkinCosetRep m q), Pi.sub_apply,
      vilenkinStoppedMartingale_apply_of_le f j hstop_j.ge,
      vilenkinStoppedMartingale_apply_of_le f (j + 1)
        (hstop_j ▸ vilenkinParentStopping_mono_int f j _), sub_self, mul_zero, mul_zero]
  · by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hμjr_pos]
      refine (mul_le_mul_of_nonneg_left (hd_norm j t) (inv_nonneg.2 hμjr_pos.le)).trans_eq ?_
      dsimp only [μjr, I]; rw [measureReal_vilenkinInterval, Real.inv_rpow (Nat.cast_nonneg _),
        mul_inv, inv_inv]
      have h2jne : (3 * (2 : ℝ) ^ j) ≠ 0 := mul_ne_zero (by norm_num) h2j.ne'; field_simp [h2jne]
    · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

private lemma maximalParent_weight_tsum_le [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    ∑' idx : ℤ × (Σ k : ℕ, (∀ i : Fin k, ZMod (m i))),
        ENNReal.ofReal (|maximalParentWeight m f p idx| ^ p) ≤
      ENNReal.ofReal ((6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) *
        vilenkinHardyNorm m p f ^ p) := by
  let P := Σ k : ℕ, (∀ i : Fin k, ZMod (m i))
  rw [tsum_prod']; have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)
  have hinner : ∀ j : ℤ, ∑' pq : P, ENNReal.ofReal (|maximalParentWeight m f p (j, pq)| ^ p) ≤
      ENNReal.ofReal (3 ^ p * (vilenkinSupBound m : ℝ)) * (ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p))
        * vilenkinMeasure m (vilenkinExceedanceSet m f j)) := fun j ↦ by
    let Λj := {pq : P // IsVilenkinMaximalParent m f j pq.1 pq.2}
    have hsupp : Function.support (fun pq : P ↦
        ENNReal.ofReal (|maximalParentWeight m f p (j, pq)| ^ p)) ⊆
        Set.range (Subtype.val : Λj → P) := fun ⟨k, q⟩ hne ↦ by
      by_contra hnot; apply hne; dsimp only [maximalParentWeight]
      rw [Set.indicator_of_notMem fun h ↦ hnot ⟨⟨⟨k, q⟩, h⟩, rfl⟩, abs_zero, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero]
    rw [← Subtype.val_injective.tsum_eq hsupp]
    have hterm_eq : ∀ r : Λj, ENNReal.ofReal (|maximalParentWeight m f p (j, r.val)| ^ p) =
        ENNReal.ofReal (3 ^ p) * ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * p)) *
          vilenkinMeasure m (vilenkinInterval m r.val.1 (vilenkinCosetRep m r.val.2)) := by
      rintro ⟨⟨k, q⟩, hmax⟩
      have hpos_w : 0 ≤ 3 * (2 : ℝ) ^ j * ((vilenkinMeasure m).real
          (vilenkinInterval m k (vilenkinCosetRep m q))) ^ (1 / p) := by
        rw [measureReal_vilenkinInterval]; positivity
      dsimp only [maximalParentWeight]; rw [Set.indicator_of_mem hmax, abs_of_nonneg hpos_w,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg MeasureTheory.measureReal_nonneg _),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul MeasureTheory.measureReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one,
        ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [hterm_eq, ENNReal.tsum_mul_left]
    rw [show ∑' r : Λj, vilenkinMeasure m (vilenkinInterval m r.val.1 (vilenkinCosetRep m r.val.2))
        = vilenkinMeasure m (vilenkinParentCover m f j) from
      (vilenkinMeasure_vilenkinParentCover_eq_tsum f j).symm]
    exact (mul_le_mul_right (vilenkinMeasure_vilenkinParentCover_le f j) _).trans_eq
      (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; ring)
  refine (ENNReal.tsum_mul_left ▸ tsum_le_tsum hinner).trans
    ((mul_le_mul_right (lintegral_zpow_exceedance_le hp f) _).trans_eq ?_)
  rw [show vilenkinHardyENorm m p f ^ p = ENNReal.ofReal (vilenkinHardyNorm m p f ^ p) by
      rw [vilenkinHardyNorm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
        ENNReal.ofReal_toReal (memMartingaleHp_iff.1 hf).2.ne],
    ← ENNReal.ofReal_mul (div_nonneg (by positivity) h2p.le),
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Nat.cast_nonneg _))]
  congr 1; have h32 : (3 : ℝ) ^ p * (2 : ℝ) ^ p = 6 ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  rw [← h32]; ring

private lemma maximalParent_inner_sum_eq [IsVilenkinSeq m] {p : ℝ}
    {f : VilenkinMartingale m} {d : ℤ → VilenkinGroup m → ℂ} (hd_meas : ∀ j, Measurable (d j))
    (hd_norm : ∀ j x, ‖d j x‖ ≤ 3 * (2 : ℝ) ^ j)
    (hd_cond : ∀ j n, vilenkinCondExp m n (d j) =
      vilenkinStoppedMartingale f (j + 1) n - vilenkinStoppedMartingale f j n)
    (n : ℕ) (x : VilenkinGroup m) (j : ℤ) :
    ∑' pq : (Σ k : ℕ, (∀ i : Fin k, ZMod (m i))),
        (maximalParentWeight m f p (j, pq) : ℂ) *
          vilenkinPartialSum m (vilenkinModulus m n) (maximalParentAtom m f p d (j, pq)) x =
      vilenkinStoppedMartingale f (j + 1) n x - vilenkinStoppedMartingale f j n x := by
  let P := Σ k : ℕ, (∀ i : Fin k, ZMod (m i))
  have haIdx_atomOn := fun k q (h : IsVilenkinMaximalParent m f j k q) ↦
    isZeroMeanSimpleAtomOn_of_maximal_parent (p := p) hd_meas hd_norm hd_cond h
  have hterm_zero : ∀ k q, (IsVilenkinMaximalParent m f j k q →
      (n ≤ k ∨ x ∉ vilenkinInterval m k (vilenkinCosetRep m q))) →
      (maximalParentWeight m f p (j, ⟨k, q⟩) : ℂ) * vilenkinPartialSum m (vilenkinModulus m n)
        (maximalParentAtom m f p d (j, ⟨k, q⟩)) x = 0 := by
    intro k q hcond_k; by_cases hmax : IsVilenkinMaximalParent m f j k q
    · have ha_mem := haIdx_atomOn k q hmax
      rcases hcond_k hmax with hnk | hnotx
      · rw [ha_mem.vilenkinPartialSum_eq_zero_of_le (vilenkinModulus_mono hnk) x, mul_zero]
      · by_cases hkn : k < n
        · have hdisj : Disjoint (vilenkinInterval m k (vilenkinCosetRep m q))
              (vilenkinInterval m n x) := Set.disjoint_left.2 fun u huI hun ↦ hnotx <| by
            rw [← vilenkinInterval_eq_of_mem huI,
              vilenkinInterval_eq_of_mem (vilenkinInterval_anti x hkn.le hun)]
            exact self_mem_vilenkinInterval k x
          rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus ha_mem.integrable n x,
            vilenkinCondExp_def, setIntegral_congr_fun (measurableSet_vilenkinInterval n x)
              (g := fun _ ↦ (0 : ℂ)) (fun t ht ↦ by
                dsimp only [maximalParentAtom]; rw [Set.indicator_of_mem hmax]
                exact Set.indicator_of_notMem (Set.disjoint_right.1 hdisj ht) _),
            setIntegral_const, smul_zero, mul_zero, mul_zero]
        · rw [ha_mem.vilenkinPartialSum_eq_zero_of_le
            (vilenkinModulus_mono (Nat.le_of_not_lt hkn)) x, mul_zero]
    · rw [show maximalParentWeight m f p (j, ⟨k, q⟩) = 0 from Set.indicator_of_notMem hmax _,
        Complex.ofReal_zero, zero_mul]
  by_cases hle : (n : ℕ∞) ≤ vilenkinParentStopping m f j x
  · rw [vilenkinStoppedMartingale_apply_of_le f (j + 1)
        (hle.trans (vilenkinParentStopping_mono_int f j x)),
      vilenkinStoppedMartingale_apply_of_le f j hle, sub_self]
    refine (tsum_congr fun ⟨k, q⟩ ↦ hterm_zero k q fun hmax ↦ ?_).trans tsum_zero
    by_contra hnot; push Not at hnot
    have hstop :=
      vilenkinParentStopping_eq_of_mem (vilenkinParentStopping_eq_natCast_iff.2 hmax) hnot.2
    rw [hstop, ENat.natCast_le_natCast] at hle; omega
  · rw [not_le] at hle
    obtain ⟨k₀, hk₀⟩ := ENat.ne_top_iff_exists.1 (lt_of_lt_of_le hle le_top).ne_top
    rw [← hk₀, ENat.natCast_lt_natCast] at hle; let pq₀ : P := ⟨k₀, vilenkinPrefix m k₀ x⟩
    have hrep := vilenkinInterval_vilenkinCosetRep_vilenkinPrefix (m := m) k₀ x
    have hmax₀ : IsVilenkinMaximalParent m f j pq₀.1 pq₀.2 := by
      obtain ⟨hk_mem, hk_min⟩ := vilenkinParentStopping_eq_natCast_iff.1 hk₀.symm
      refine ⟨by rwa [hrep], fun ℓ hℓ hmem ↦ hk_min ℓ hℓ ?_⟩
      have hsub : vilenkinInterval m ℓ (vilenkinCosetRep m pq₀.2) = vilenkinInterval m ℓ x :=
        vilenkinInterval_eq_of_mem (mem_vilenkinInterval.2 fun i hi ↦ by
          dsimp only [pq₀]; rw [vilenkinCosetRep_apply_of_lt _ (hi.trans hℓ), vilenkinPrefix_apply])
      rwa [← hsub]
    rw [tsum_eq_single pq₀ fun ⟨k, q⟩ hne ↦ hterm_zero k q fun hmax ↦ by
      by_contra hnot; push Not at hnot
      have hstop :=
        vilenkinParentStopping_eq_of_mem (vilenkinParentStopping_eq_natCast_iff.2 hmax) hnot.2
      obtain rfl : k = k₀ := ENat.natCast_inj.1 (hstop.symm.trans hk₀.symm)
      apply hne; ext; · rfl
      · simp only [heq_eq_eq, pq₀]
        have hx := hnot.2; rw [mem_vilenkinInterval_iff_vilenkinPrefix_eq,
          vilenkinPrefix_vilenkinCosetRep] at hx; exact hx.symm]
    have hw_pos' : 0 < maximalParentWeight m f p (j, pq₀) := by
      dsimp only [maximalParentWeight]
      rw [Set.indicator_of_mem hmax₀, measureReal_vilenkinInterval]
      exact mul_pos (mul_pos (by norm_num) (zpow_pos (by norm_num) j))
        (Real.rpow_pos_of_pos (inv_pos.2 (Nat.cast_pos.2 (vilenkinModulus_pos _))) _)
    have hint_eq : ∫ t in vilenkinInterval m n x, maximalParentAtom m f p d (j, pq₀) t
          ∂vilenkinMeasure m = ((maximalParentWeight m f p (j, pq₀) : ℂ)⁻¹) *
        ∫ t in vilenkinInterval m n x, d j t ∂vilenkinMeasure m := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_vilenkinInterval n x) fun t ht ↦ ?_
      dsimp only [maximalParentAtom]; rw [Set.indicator_of_mem hmax₀]
      exact Set.indicator_of_mem (hrep.symm ▸ vilenkinInterval_anti x hle.le ht) _
    rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus
        (haIdx_atomOn pq₀.1 pq₀.2 hmax₀).integrable n x, vilenkinCondExp_def, hint_eq,
      mul_left_comm (maximalParentWeight m f p (j, pq₀) : ℂ),
      ← mul_assoc (maximalParentWeight m f p (j, pq₀) : ℂ),
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hw_pos'.ne'), one_mul, ← vilenkinCondExp_def,
      congrFun (hd_cond j n) x, Pi.sub_apply]

/-- Existence of a zero-mean simple $p$-atom decomposition on bounded Vilenkin groups
($0 < p \le 1$) for every zero-mean martingale $f \in H_p(G_m)$, preserving real-valuedness and
satisfying the explicit $\ell^p$ estimate. -/
theorem exists_isZeroMeanSimpleAtom_decomp [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) (hf0 : f.IsZeroMean) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, IsZeroMeanSimpleAtom m p (a k)) ∧
      (f.IsRealValued → ∀ k x, (a k x).im = 0) ∧ Summable (fun k ↦ |μw k| ^ p) ∧
      (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      ∑' k, |μw k| ^ p ≤
        (6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) * vilenkinHardyNorm m p f ^ p := by
  choose g hg_meas hg_norm hg_im hg_cond hg_tend using fun j : ℤ ↦
    exists_representing_fun_of_uniform_bound (vilenkinStoppedMartingale f j) (by positivity)
      (norm_vilenkinStoppedMartingale_le hf0 j)
  let d := fun j ↦ (vilenkinParentCover m f j).indicator (fun x ↦ g (j + 1) x - g j x)
  have hd_meas := fun j ↦
    ((hg_meas (j + 1)).sub (hg_meas j)).indicator (measurableSet_vilenkinParentCover f j)
  have hd_norm : ∀ j x, ‖d j x‖ ≤ 3 * (2 : ℝ) ^ j := fun j x ↦ by
    dsimp only [d]; by_cases hx : x ∈ vilenkinParentCover m f j
    · rw [Set.indicator_of_mem hx]
      have h21 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [zpow_add_one₀ (by norm_num)]; ring
      linarith [norm_sub_le (g (j + 1) x) (g j x), hg_norm (j + 1) x, hg_norm j x]
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  have hd_im : f.IsRealValued → ∀ j x, (d j x).im = 0 := fun hfreal j x ↦ by
    dsimp only [d]; by_cases hx : x ∈ vilenkinParentCover m f j
    · rw [Set.indicator_of_mem hx, Complex.sub_im,
        hg_im (j + 1) (IsRealValued.vilenkinStoppedMartingale hfreal (j + 1)) x,
        hg_im j (IsRealValued.vilenkinStoppedMartingale hfreal j) x, sub_zero]
    · simp [Set.indicator_of_notMem hx]
  have hd_cond : ∀ j n, vilenkinCondExp m n (d j) =
      vilenkinStoppedMartingale f (j + 1) n - vilenkinStoppedMartingale f j n := fun j n ↦ by
    have hint : ∀ r : ℤ, Integrable (g r) (vilenkinMeasure m) := fun r ↦ Integrable.of_bound
      (hg_meas r).aestronglyMeasurable ((2 : ℝ) ^ r) (Filter.Eventually.of_forall (hg_norm r))
    rw [vilenkinCondExp_congr_ae (stopped_diff_ae_eq g hg_meas hg_tend j) n]
    change vilenkinCondExp m n (g (j + 1) - g j) = _
    rw [vilenkinCondExp_sub (hint (j + 1)) (hint j), hg_cond (j + 1) n, hg_cond j n]
  let P := Σ k : ℕ, (∀ i : Fin k, ZMod (m i)); let Idx := ℤ × P
  let wIdx := maximalParentWeight m f p; let aIdx := maximalParentAtom m f p d
  have hIdx_inf : Infinite Idx := Infinite.of_surjective Prod.fst Prod.fst_surjective
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Idx)
  have haIdx_atom : ∀ idx : Idx, IsZeroMeanSimpleAtom m p (aIdx idx) := by
    rintro ⟨j, ⟨k, q⟩⟩; by_cases hmax : IsVilenkinMaximalParent m f j k q
    · exact isZeroMeanSimpleAtom_iff.2 ⟨k, vilenkinCosetRep m q,
        isZeroMeanSimpleAtomOn_of_maximal_parent hd_meas hd_norm hd_cond hmax⟩
    · exact isZeroMeanSimpleAtom_iff.2 ⟨0, 0, by
        rw [show aIdx (j, ⟨k, q⟩) = 0 from Set.indicator_of_notMem hmax _]
        exact IsZeroMeanSimpleAtomOn.of_pointwise (p := p) (N := 0) (z := 0) (a := 0)
          measurable_const (by simp) (by simp) (by simp)⟩
  have haIdx_im : f.IsRealValued → ∀ idx x, (aIdx idx x).im = 0 := fun hfreal ⟨j, ⟨k, q⟩⟩ x ↦ by
    by_cases hmax : IsVilenkinMaximalParent m f j k q
    · dsimp only [aIdx, maximalParentAtom]; rw [Set.indicator_of_mem hmax]
      by_cases hx : x ∈ vilenkinInterval m k (vilenkinCosetRep m q)
      · rw [Set.indicator_of_mem hx, Complex.mul_im, ← Complex.ofReal_inv,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hd_im hfreal j x, mul_zero]
      · rw [Set.indicator_of_notMem hx, Complex.zero_im]
    · rw [show aIdx (j, ⟨k, q⟩) = 0 from Set.indicator_of_notMem hmax _]; simp
  have hwIdx_sum_le : ∀ s : Finset Idx, ∑ idx ∈ s, |wIdx idx| ^ p ≤
      (6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) * vilenkinHardyNorm m p f ^ p := fun s ↦
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg (mul_nonneg (by positivity)
      (Nat.cast_nonneg _)) (sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)).le)
      (Real.rpow_nonneg (vilenkinHardyNorm_def m p f ▸ ENNReal.toReal_nonneg) _))).1 <| by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        exact (sum_le_tsum s).trans (maximalParent_weight_tsum_le hp hf)
  let a := fun k ↦ aIdx (e k); let μw := fun k ↦ wIdx (e k)
  have hμ_summ : Summable fun k ↦ |μw k| ^ p :=
    (e.summable_iff).2 (summable_of_sum_le (fun _ ↦ by positivity) hwIdx_sum_le)
  have hμ_tsum : ∑' k, |μw k| ^ p ≤ (6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) *
      vilenkinHardyNorm m p f ^ p := e.tsum_eq (fun idx ↦ |wIdx idx| ^ p) ▸
    Real.tsum_le_of_sum_le (fun _ ↦ by positivity) hwIdx_sum_le
  have hμ1 := (summable_abs_of_summable_abs_rpow hp hp1 hμ_summ).1
  have hwIdx_abs_summ : Summable fun idx : Idx ↦ |wIdx idx| := (e.summable_iff).1 hμ1
  have hunif : ∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K, (μw k : ℂ) *
      vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop := fun n ↦ by
    have hsum_eq : (fun x ↦ ∑' k, (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) =
        f n := funext fun x ↦ by
      let term := fun idx ↦ (wIdx idx : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (aIdx idx) x
      have hterm_summ : Summable term := Summable.of_norm_bounded
        (hwIdx_abs_summ.mul_right ((vilenkinModulus m n : ℝ) ^ (1 / p))) fun idx ↦
          (isSimpleAtom_iff.2 (Or.inl (haIdx_atom idx))).norm_mul_partialSum_le hp (wIdx idx) n x
      have hterm_factor : ∀ j : ℤ, Summable fun pq : P ↦ term (j, pq) := fun j ↦
        hterm_summ.comp_injective fun a b hab ↦ (Prod.ext_iff.1 hab).2
      have hinner_eq := maximalParent_inner_sum_eq (p := p) hd_meas hd_norm hd_cond n x
      rw [show (fun k ↦ (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) =
          fun k ↦ term (e k) from rfl, e.tsum_eq term, hterm_summ.tsum_prod' hterm_factor]
      simp_rw [show ∀ j, ∑' pq, term (j, pq) = vilenkinStoppedMartingale f (j + 1) n x -
          vilenkinStoppedMartingale f j n x from hinner_eq]
      refine tsum_int_sub_eq_of_eventually_const (g := fun j ↦ vilenkinStoppedMartingale f j n x)
        (((hterm_summ.hasSum.prod_fiberwise fun j ↦ (hterm_factor j).hasSum).summable).congr
          hinner_eq)
        (tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun K ↦ (norm_vilenkinStoppedMartingale_le hf0 (-(K : ℤ)) n x).trans_eq
            (by rw [zpow_neg, zpow_natCast, inv_pow]))
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)))) ?_
      obtain ⟨L, _, hL⟩ := exists_le_vilenkinParentStopping_and_vilenkinStoppedMartingale_eq f n
      refine ⟨(Nat.ceil L : ℤ), Nat.cast_nonneg _, fun j hj ↦ (hL j ((Nat.le_ceil L).trans ?_) x).2⟩
      have hnat_le : (Nat.ceil L : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil L) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil L)).le
      exact hnat_le.trans (by simpa using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.cast_le.2 hj))
    rw [← hsum_eq]; exact tendstoUniformly_tsum_nat (hμ1.mul_right _) fun k x ↦
      (isSimpleAtom_iff.2 (Or.inl (haIdx_atom (e k)))).norm_mul_partialSum_le hp (μw k) n x
  exact ⟨a, μw, fun k ↦ haIdx_atom (e k), fun hfreal k x ↦ haIdx_im hfreal (e k) x,
    hμ_summ, hunif, hμ_tsum⟩

/-- Existence of a general simple $p$-atom decomposition on bounded Vilenkin groups ($0 < p \le 1$)
for every $f \in H_p(G_m)$, preserving real-valuedness and satisfying the explicit $\ell^p$
estimate. -/
theorem exists_isSimpleAtom_decomp [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, IsSimpleAtom m p (a k)) ∧
      (f.IsRealValued → ∀ k x, (a k x).im = 0) ∧ Summable (fun k ↦ |μw k| ^ p) ∧
      (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      ∑' k, |μw k| ^ p ≤
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) * vilenkinHardyNorm m p f ^ p := by
  let c₀ := f 0 0; let f₀ := f - VilenkinMartingale.const m c₀
  have hf0_const : ∀ x, f 0 x = c₀ := fun x ↦
    measurable_vilenkinFiltration_iff.1 (f.measurable_level 0) 0 x (by simp)
  have hc₀_enorm : ‖c₀‖ₑ ^ p ≤ vilenkinHardyENorm m p f ^ p := by
    rw [vilenkinHardyENorm_eq_lintegral_rpow hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, show ‖c₀‖ₑ ^ p = ∫⁻ _ : VilenkinGroup m, ‖c₀‖ₑ ^ p ∂vilenkinMeasure m by
        simp]
    exact lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hf0_const x ▸ le_vilenkinMaximal f 0 x) hp.le
  have hf₀_pow : vilenkinHardyENorm m p f₀ ^ p ≤ 2 * vilenkinHardyENorm m p f ^ p := by
    rw [show f₀ = f + VilenkinMartingale.const m (-c₀) from
      VilenkinMartingale.ext_apply fun n x ↦ by simp [f₀, sub_eq_add_neg]]
    refine (rpow_p_vilenkinHardyENorm_add_le hp hp1 f _).trans (by
      rw [two_mul]; refine add_le_add le_rfl ?_
      rw [vilenkinHardyENorm_eq_lintegral_rpow hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
        ENNReal.rpow_one]; simpa [vilenkinMaximal_def] using hc₀_enorm)
  have hf_ne : vilenkinHardyENorm m p f ≠ ⊤ := (memMartingaleHp_iff.1 hf).2.ne
  have hpow_ne := (ENNReal.rpow_lt_top_of_nonneg hp.le hf_ne).ne
  have hf₀_mem : MemMartingaleHp m f₀ p := memMartingaleHp_iff.2 ⟨hp, lt_top_iff_ne_top.2 fun h ↦ by
    have hlt := hf₀_pow.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hpow_ne.lt_top)
    rw [h, ENNReal.top_rpow_of_pos hp] at hlt; exact lt_irrefl ⊤ hlt⟩
  have hf₀_real : vilenkinHardyNorm m p f₀ ^ p ≤ 2 * vilenkinHardyNorm m p f ^ p := by
    simpa [vilenkinHardyNorm_def, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hpow_ne) hf₀_pow
  have hc₀_real : ‖c₀‖ ^ p ≤ vilenkinHardyNorm m p f ^ p := by
    simpa [vilenkinHardyNorm_def, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
        hp.le, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.toReal_rpow] using ENNReal.toReal_mono hpow_ne hc₀_enorm
  obtain ⟨a₀, μw₀, ha₀_atom, ha₀_im, hμ₀_summ, hunif₀, hμ₀_tsum⟩ :=
    exists_isZeroMeanSimpleAtom_decomp hp hp1 hf₀_mem
      (VilenkinMartingale.isZeroMean_iff.2 fun x ↦ by simp [f₀, hf0_const x])
  let a : ℕ → VilenkinGroup m → ℂ
    | 0 => if c₀ = 0 then fun _ ↦ 1 else fun _ ↦ c₀ / (‖c₀‖ : ℂ) | k + 1 => a₀ k
  let μw : ℕ → ℝ | 0 => ‖c₀‖ | k + 1 => μw₀ k
  have ha_atom : ∀ k, IsSimpleAtom m p (a k) := by
    rintro (_ | k)
    · refine isSimpleAtom_iff.2 (Or.inr ?_); by_cases hc : c₀ = 0
      · exact ⟨1, by simp, by simp [a, hc]⟩
      · exact ⟨c₀ / (‖c₀‖ : ℂ), by rw [norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 hc)], by simp [a, hc]⟩
    · exact isSimpleAtom_iff.2 (Or.inl (ha₀_atom k))
  have ha_im : f.IsRealValued → ∀ k x, (a k x).im = 0 := fun hfreal ↦ by
    have hfr := VilenkinMartingale.isRealValued_iff.1 hfreal
    have hc₀_im : c₀.im = 0 := hfr 0 0; rintro (_ | k) x
    · dsimp only [a]; split_ifs with hc <;> simp [Complex.div_ofReal_im, hc₀_im]
    · exact ha₀_im (VilenkinMartingale.isRealValued_iff.2 fun n x ↦ by simp [f₀, hfr n x, hc₀_im])
        k x
  have hμ_summ : Summable fun k ↦ |μw k| ^ p :=
    (summable_nat_add_iff 1).1 (by simpa [μw] using hμ₀_summ)
  have hμ_tsum : ∑' k, |μw k| ^ p ≤
      (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) * vilenkinHardyNorm m p f ^ p := by
    rw [hμ_summ.tsum_eq_zero_add, show |μw 0| ^ p = ‖c₀‖ ^ p by simp [μw],
      show (∑' k, |μw (k + 1)| ^ p) = ∑' k, |μw₀ k| ^ p from rfl]
    exact (add_le_add hc₀_real (hμ₀_tsum.trans (mul_le_mul_of_nonneg_left hf₀_real (div_nonneg
      (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)).le)))).trans_eq (by ring)
  have hunif : ∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K, (μw k : ℂ) *
      vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop := fun n ↦ by
    have h0_term : ∀ x, (μw 0 : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a 0) x = c₀ :=
      fun x ↦ by
        have hcp : ∀ ζ : ℂ, vilenkinPartialSum m (vilenkinModulus m n) (fun _ ↦ ζ) x = ζ :=
          fun ζ ↦ by rw [← vilenkinCondExp_eq_vilenkinPartialSum_vilenkinModulus
            (integrable_const ζ) n x, vilenkinCondExp_const]
        dsimp only [μw, a]; split_ifs with hc
        · simp [hc, hcp 1]
        · rw [hcp (c₀ / (‖c₀‖ : ℂ)), mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2
            (norm_ne_zero_iff.2 hc))]
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 (hunif₀ n)) ε hε)
    refine Filter.eventually_atTop.2 ⟨K₀ + 1, fun K hK x ↦ ?_⟩
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [add_right_comm, Finset.sum_range_succ', h0_term x, dist_eq_norm, add_comm _ c₀]
    simpa [f₀, μw, a, sub_add_eq_sub_sub, dist_eq_norm] using hK₀ (K₀ + K') (by omega) x
  exact ⟨a, μw, ha_atom, ha_im, hμ_summ, hunif, hμ_tsum⟩

/-- Atomic characterization of $H_p(G_m)$ ($0 < p \le 1$): a Vilenkin martingale lies in
$H_p(G_m)$ if and only if it admits a uniformly levelwise convergent $\ell^p$-weighted expansion
into general simple $p$-atoms. -/
theorem memMartingaleHp_iff_exists_isSimpleAtom_decomp [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {f : VilenkinMartingale m} : MemMartingaleHp m f p ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, IsSimpleAtom m p (a k)) ∧
        Summable (fun k ↦ |μw k| ^ p) ∧ ∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
          (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop :=
  ⟨fun hf ↦ let ⟨a, μw, ha, _, hμ, hunif, _⟩ := exists_isSimpleAtom_decomp hp hp1 hf
      ⟨a, μw, ha, hμ, hunif⟩,
    fun ⟨_, _, ha, hμ, hunif⟩ ↦
      (memMartingaleHp_of_tendstoUniformly_isSimpleAtom hp hp1 ha hμ f hunif).1⟩

/-- Atomic characterization of the zero-mean subspace $\{f \in H_p(G_m) : f^{(0)} \equiv 0\}$
($0 < p \le 1$) via zero-mean simple $p$-atoms. -/
theorem memMartingaleHp_and_isZeroMean_iff_exists_isZeroMeanSimpleAtom_decomp
    [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {f : VilenkinMartingale m} :
    (MemMartingaleHp m f p ∧ f.IsZeroMean) ↔
      ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, IsZeroMeanSimpleAtom m p (a k)) ∧
        Summable (fun k ↦ |μw k| ^ p) ∧ ∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
          (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop :=
  ⟨fun ⟨hf, hf0⟩ ↦
      let ⟨a, μw, ha, _, hμ, hunif, _⟩ := exists_isZeroMeanSimpleAtom_decomp hp hp1 hf hf0
      ⟨a, μw, ha, hμ, hunif⟩,
    fun ⟨a, μw, ha, hμ, hunif⟩ ↦ ⟨(memMartingaleHp_of_tendstoUniformly_isSimpleAtom hp hp1
      (fun k ↦ isSimpleAtom_iff.2 (Or.inl (ha k))) hμ f hunif).1,
      VilenkinMartingale.isZeroMean_iff.2 fun x ↦ by
        have htend := (hunif 0).tendsto_at x
        have hzero : ∀ K, ∑ k ∈ Finset.range K, (μw k : ℂ) * vilenkinPartialSum m
            (vilenkinModulus m 0) (a k) x = 0 := fun K ↦ Finset.sum_eq_zero fun k _ ↦ by
          obtain ⟨N, z, ha₀⟩ := isZeroMeanSimpleAtom_iff.1 (ha k)
          rw [ha₀.vilenkinPartialSum_eq_zero_of_le (vilenkinModulus_mono (Nat.zero_le N)) x,
            mul_zero]
        simp_rw [hzero] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds⟩⟩

private lemma sInf_atomic_equiv_of_decomp [IsVilenkinSeq m] {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {f : VilenkinMartingale m} {P : (VilenkinGroup m → ℂ) → Prop}
    (hP : ∀ g, P g → IsSimpleAtom m p g) {C : ℝ} (hC0 : 0 ≤ C)
    (hex : ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, P (a k)) ∧
      Summable (fun k ↦ |μw k| ^ p) ∧ (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      ∑' k, |μw k| ^ p ≤ C * vilenkinHardyNorm m p f ^ p) :
    let S : Set ℝ := {t | ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, P (a k)) ∧
      Summable (fun k ↦ |μw k| ^ p) ∧ (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      t = (∑' k, |μw k| ^ p) ^ (1 / p)}
    vilenkinHardyNorm m p f ≤ sInf S ∧ sInf S ≤ C ^ (1 / p) * vilenkinHardyNorm m p f := by
  intro S; obtain ⟨a, μw, ha, hμ, hunif, htsum⟩ := hex
  have hlow : ∀ t ∈ S, vilenkinHardyNorm m p f ≤ t := by
    rintro t ⟨a', μw', ha', hμ', hunif', rfl⟩
    exact (memMartingaleHp_of_tendstoUniformly_isSimpleAtom hp hp1 (fun k ↦ hP _ (ha' k))
      hμ' f hunif').2.2
  refine ⟨le_csInf ⟨_, a, μw, ha, hμ, hunif, rfl⟩ hlow,
    (csInf_le ⟨vilenkinHardyNorm m p f, hlow⟩ ⟨a, μw, ha, hμ, hunif, rfl⟩).trans
      ((Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum
        (one_div_nonneg.2 hp.le)).trans_eq (by
          rw [vilenkinHardyNorm_def, Real.mul_rpow hC0 (Real.rpow_nonneg ENNReal.toReal_nonneg _),
            ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]))⟩

/-- Quantitative norm equivalence between $\|f\|_{H_p(G_m)}$ and the infimum atomic norm over
general simple $p$-atom decompositions ($0 < p \le 1$). -/
theorem vilenkinHardyNorm_equiv_sInf_isSimpleAtom [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    let S : Set ℝ := {t | ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ),
      (∀ k, IsSimpleAtom m p (a k)) ∧ Summable (fun k ↦ |μw k| ^ p) ∧
      (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      t = (∑' k, |μw k| ^ p) ^ (1 / p)}
    vilenkinHardyNorm m p f ≤ sInf S ∧
      sInf S ≤ (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) ^ (1 / p) *
        vilenkinHardyNorm m p f :=
  let ⟨a, μw, ha, _, hμ, hunif, htsum⟩ := exists_isSimpleAtom_decomp hp hp1 hf
  sInf_atomic_equiv_of_decomp hp hp1 (fun _ h ↦ h) (add_nonneg zero_le_one (div_nonneg
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)).le)) ⟨a, μw, ha, hμ, hunif, htsum⟩

/-- Quantitative norm equivalence between $\|f\|_{H_p(G_m)}$ and the infimum atomic norm over
zero-mean simple $p$-atom decompositions ($0 < p \le 1$, $f^{(0)} \equiv 0$). -/
theorem vilenkinHardyNorm_equiv_sInf_isZeroMeanSimpleAtom [IsBoundedVilenkinSeq m] {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p)
    (hf0 : f.IsZeroMean) :
    let S : Set ℝ := {t | ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ),
      (∀ k, IsZeroMeanSimpleAtom m p (a k)) ∧ Summable (fun k ↦ |μw k| ^ p) ∧
      (∀ n, TendstoUniformly (fun K x ↦ ∑ k ∈ Finset.range K,
        (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x) (f n) Filter.atTop) ∧
      t = (∑' k, |μw k| ^ p) ^ (1 / p)}
    vilenkinHardyNorm m p f ≤ sInf S ∧
      sInf S ≤ (6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1)) ^ (1 / p) *
        vilenkinHardyNorm m p f :=
  let ⟨a, μw, ha, _, hμ, hunif, htsum⟩ := exists_isZeroMeanSimpleAtom_decomp hp hp1 hf hf0
  sInf_atomic_equiv_of_decomp hp hp1 (fun _ h ↦ isSimpleAtom_iff.2 (Or.inl h)) (div_nonneg
    (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)).le) ⟨a, μw, ha, hμ, hunif, htsum⟩

/-- Necessity of constant atoms: no series of zero-mean simple $p$-atoms can represent the
constant martingale $1$ at level $0$, on any Vilenkin group and for any $p \in \mathbb{R}$. -/
theorem not_exists_isZeroMeanSimpleAtom_decomp_const_one [IsVilenkinSeq m] (p : ℝ) :
    ¬ ∃ (a : ℕ → VilenkinGroup m → ℂ) (μw : ℕ → ℝ), (∀ k, IsZeroMeanSimpleAtom m p (a k)) ∧
      ∀ x, HasSum (fun k ↦ (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m 0) (a k) x)
        (VilenkinMartingale.const m 1 0 x) := by
  rintro ⟨a, μw, ha, hhas⟩
  exact one_ne_zero (hasSum_zero.unique (by
    convert hhas 0 using 1
    · ext k; obtain ⟨N, z, ha₀⟩ := isZeroMeanSimpleAtom_iff.1 (ha k)
      rw [ha₀.vilenkinPartialSum_eq_zero_of_le (vilenkinModulus_mono (Nat.zero_le N)) 0, mul_zero]
    · simp [VilenkinMartingale.const_apply])).symm
end AtomicNecessity

/-! ### Sublinear Operator Boundedness $H_p(G_m) \to L^p(G_m, \mu_m)$ -/

section SublinearInterpolation
variable {m : ℕ → ℕ}

/-- Boundedness of an $\mathbb{R}_{\ge 0}^\infty$-valued sublinear operator from $H_p(G_m)$ into
$L^p(G_m, \mu_m)$ ($0 < p \le 1$) on a bounded Vilenkin group, deduced from an $L^\infty$ bound and
a uniform off-support $L^p$ bound on zero-mean simple $p$-atoms. -/
theorem eLpNorm_le_of_sublinear_on_atoms_ennreal [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (T : VilenkinMartingale m → VilenkinGroup m → ℝ≥0∞)
    (hT_meas : ∀ f, AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hT_add : ∀ f h, MemMartingaleHp m f p → MemMartingaleHp m h p →
      ∀ᵐ x ∂vilenkinMeasure m, T (f + h) x ≤ T f x + T h x)
    (hT_smul : ∀ (r : ℝ) f, MemMartingaleHp m f p →
      ∀ᵐ x ∂vilenkinMeasure m, T (r • f) x = ENNReal.ofReal |r| * T f x)
    (hT_liminf : ∀ (f : VilenkinMartingale m) (fK : ℕ → VilenkinMartingale m),
      MemMartingaleHp m f p → (∀ K, MemMartingaleHp m (fK K) p) →
      (∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
        Filter.atTop (𝓝 0)) →
      ∀ᵐ x ∂vilenkinMeasure m, T f x ≤ Filter.liminf (fun K ↦ T (fK K) x) Filter.atTop)
    {A_inf c_p : ℝ} (hA_inf_nonneg : 0 ≤ A_inf)
    (hT_top : ∀ g : VilenkinGroup m → ℂ, Measurable g → ∀ hg_top : MemLp g ⊤ (vilenkinMeasure m),
      eLpNorm (T (VilenkinMartingale.ofIntegrable m g
        (memLp_one_iff_integrable.1 (hg_top.mono_exponent le_top)))) ⊤ (vilenkinMeasure m) ≤
        ENNReal.ofReal A_inf * eLpNorm g ⊤ (vilenkinMeasure m))
    (hc_p_nonneg : 0 ≤ c_p)
    (hT_atom : ∀ (N : ℕ) (z : VilenkinGroup m) (a : VilenkinGroup m → ℂ)
      (ha : IsZeroMeanSimpleAtomOn m p N z a), ∫⁻ x in (vilenkinInterval m N z)ᶜ,
        (T (VilenkinMartingale.ofIntegrable m a ha.integrable) x) ^ p ∂vilenkinMeasure m ≤
        ENNReal.ofReal c_p)
    {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal (((A_inf ^ p + c_p) *
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p)) *
        vilenkinHardyENorm m p f ∧
      (eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m)).toReal ≤ ((A_inf ^ p + c_p) *
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p) *
        vilenkinHardyNorm m p f := by
  have hsingle : ∀ a : VilenkinGroup m → ℂ, ∀ ha : IsSimpleAtom m p a,
      ∫⁻ x, (T (VilenkinMartingale.ofIntegrable m a ha.integrable) x) ^ p ∂vilenkinMeasure m ≤
        ENNReal.ofReal (A_inf ^ p + c_p) := fun a ha ↦ by
    let fa := VilenkinMartingale.ofIntegrable m a ha.integrable
    have hae : ∀ {B : ℝ}, 0 ≤ B → eLpNorm (T fa) ⊤ (vilenkinMeasure m) ≤ ENNReal.ofReal B →
        ∀ᵐ x ∂vilenkinMeasure m, T fa x ^ p ≤ ENNReal.ofReal (B ^ p) := fun {B} hB htop ↦ by
      filter_upwards [eNorm_ae_le_eLpNormEssSup (T fa) (vilenkinMeasure m)] with x hx
      rw [eNorm_eq_self, ← eLpNorm_exponent_top (hT_meas fa)] at hx
      exact (ENNReal.rpow_le_rpow (hx.trans htop) hp.le).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg hB hp.le)
    rcases isSimpleAtom_iff.1 ha with ha_zm | ⟨c, hc, rfl⟩
    · obtain ⟨N, z, ha₀⟩ := isZeroMeanSimpleAtom_iff.1 ha_zm
      have h2 := (isZeroMeanSimpleAtomOn_iff.1 ha₀).2.2.2
      rw [measureReal_vilenkinInterval, neg_div, Real.inv_rpow (Nat.cast_nonneg _),
        Real.rpow_neg (Nat.cast_nonneg _), inv_inv] at h2
      have hin : ∫⁻ x in vilenkinInterval m N z, T fa x ^ p ∂vilenkinMeasure m ≤
          ENNReal.ofReal (A_inf ^ p) := (setLIntegral_mono_ae' (measurableSet_vilenkinInterval N z)
        ((hae (by positivity) ((hT_top a (isZeroMeanSimpleAtomOn_iff.1 ha₀).1 ha₀.memLp_top).trans
          ((mul_le_mul_right h2 _).trans_eq (ENNReal.ofReal_mul hA_inf_nonneg).symm))).mono
          fun _ hx _ ↦ hx.trans_eq (by rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hp.ne',
            Real.rpow_one]))).trans_eq (by rw [setLIntegral_const, vilenkinMeasure_vilenkinInterval,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (vilenkinModulus_ne_zero N))
          (ENNReal.natCast_ne_top _), mul_one])
      rw [← lintegral_add_compl _ (measurableSet_vilenkinInterval N z),
        ENNReal.ofReal_add (by positivity) hc_p_nonneg]; exact add_le_add hin (hT_atom N z a ha₀)
    · have hc_norm : eLpNorm (fun _ : VilenkinGroup m ↦ c) ⊤ (vilenkinMeasure m) ≤ 1 := by
        simpa using eLpNorm_le_of_ae_bound (μ := vilenkinMeasure m) (p := ⊤)
          measurable_const.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ hc)
      refine (lintegral_mono_ae (hae hA_inf_nonneg ((hT_top _ measurable_const
        (memLp_const c)).trans ((mul_le_mul_right hc_norm _).trans (by simp))))).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hc_p_nonneg)
  obtain ⟨a, μw, ha_atom, _, hμ_summ, hunif, hμ_tsum⟩ := exists_isSimpleAtom_decomp hp hp1 hf
  let fa := fun k ↦ VilenkinMartingale.ofIntegrable m (a k) (ha_atom k).integrable
  let fK : ℕ → VilenkinMartingale m := fun K ↦ ∑ k ∈ Finset.range K, (μw k) • fa k
  have hfK_mem : ∀ K, MemMartingaleHp m (fK K) p := fun K ↦ by
    induction K with | zero => simpa [fK] using MemMartingaleHp.zero (m := m) hp | succ K ih =>
      rw [show fK (K + 1) = fK K + (μw K) • fa K by simp [fK, Finset.sum_range_succ]]
      exact ih.add (((ha_atom K).memMartingaleHp hp).real_smul (μw K))
  have hfK_L1 : ∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
      Filter.atTop (𝓝 0) := fun n ↦ Metric.tendsto_atTop.2 fun ε hε ↦ by
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.1 (hunif n)) (ε / 2) (half_pos hε))
    refine ⟨K₀, fun K hK ↦ ?_⟩
    have hpt : ∀ x, ‖fK K n x - f n x‖ ≤ ε / 2 := fun x ↦ by
      rw [show fK K n x = ∑ k ∈ Finset.range K,
          (μw k : ℂ) * vilenkinPartialSum m (vilenkinModulus m n) (a k) x by
        simp only [fK, fa, VilenkinMartingale.finset_sum_apply, VilenkinMartingale.real_smul_apply,
          Complex.real_smul, VilenkinMartingale.ofIntegrable_eq_vilenkinPartialSum],
        ← Complex.dist_eq, dist_comm]; exact (hK₀ K hK x).le
    have hle : ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m ≤ ε / 2 :=
      (integral_mono (Integrable.of_bound ((((fK K).measurable n).sub
        (f.measurable n)).norm.aestronglyMeasurable) (ε / 2)
        (Filter.Eventually.of_forall fun x ↦ by simpa using hpt x))
        (integrable_const _) hpt).trans_eq (by simp)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; linarith
  have hfK_sub : ∀ K, ∀ᵐ x ∂vilenkinMeasure m,
      T (fK K) x ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal |μw k| * T (fa k) x := fun K ↦ by
    induction K with
    | zero => filter_upwards [hT_smul 0 0 (MemMartingaleHp.zero hp)] with x hx
              rw [show fK 0 = (0 : ℝ) • 0 by ext; simp [fK], hx]; simp
    | succ K ih =>
      filter_upwards [ih, hT_add (fK K) ((μw K) • fa K) (hfK_mem K)
          (((ha_atom K).memMartingaleHp hp).real_smul _),
        hT_smul (μw K) (fa K) ((ha_atom K).memMartingaleHp hp)] with x hx_ih hx_add hx_smul
      rw [show fK (K + 1) = fK K + (μw K) • fa K by simp [fK, Finset.sum_range_succ],
        Finset.sum_range_succ]; exact hx_add.trans (add_le_add hx_ih hx_smul.le)
  have hfK_int : ∀ K, ∫⁻ x, (T (fK K) x) ^ p ∂vilenkinMeasure m ≤
      ENNReal.ofReal (A_inf ^ p + c_p) * ∑' k, ENNReal.ofReal (|μw k| ^ p) := fun K ↦ by
    refine (lintegral_mono_ae ((hfK_sub K).mono fun x hx ↦ ((ENNReal.rpow_le_rpow hx hp.le).trans
      (rpow_finset_sum_le_ennreal hp hp1 _ _)).trans_eq (Finset.sum_congr rfl fun k _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_nonneg
          (abs_nonneg _) hp.le]))).trans ?_
    rw [lintegral_finsetSum' _ fun k _ ↦ ((hT_meas (fa k)).aemeasurable.pow_const p).const_mul _]
    simp_rw [fun k ↦ lintegral_const_mul'' (ENNReal.ofReal (|μw k| ^ p))
      ((hT_meas (fa k)).aemeasurable.pow_const p)]
    refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_right (hsingle (a k) (ha_atom k)) _).trans ?_
    rw [← Finset.sum_mul, mul_comm]; exact mul_le_mul_right (sum_le_tsum _) _
  have hC0 : 0 ≤ 1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1) := add_nonneg zero_le_one
    (div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)).le)
  have hpow_int : ∫⁻ x, (T f x) ^ p ∂vilenkinMeasure m ≤ ENNReal.ofReal ((A_inf ^ p + c_p) *
      (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) * vilenkinHardyENorm m p f ^ p := by
    refine ((lintegral_mono_ae ((hT_liminf f fK hf hfK_mem hfK_L1).mono fun x hx ↦
      le_of_forall_lt fun b hb ↦ by
        obtain ⟨c, hbc, hcf⟩ := exists_between
          ((ENNReal.rpow_lt_rpow hb (one_div_pos.2 hp)).trans_eq
            (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]))
        exact ((ENNReal.rpow_lt_rpow hbc hp).trans_eq' (by rw [← ENNReal.rpow_mul,
          one_div_mul_cancel hp.ne', ENNReal.rpow_one])).trans_le (Filter.le_liminf_of_le
            (by isBoundedDefault) ((Filter.eventually_lt_of_lt_liminf
              (hcf.trans_le hx)).mono fun K hK ↦ ENNReal.rpow_le_rpow hK.le hp.le)))).trans
      (lintegral_liminf_le' fun K ↦ (hT_meas (fK K)).aemeasurable.pow_const p)).trans
      ((Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hfK_int).frequently).trans
        ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ_summ]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hμ_tsum) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hC0, ← mul_assoc, ← ENNReal.ofReal_mul (add_nonneg
        (Real.rpow_nonneg hA_inf_nonneg _) hc_p_nonneg), vilenkinHardyNorm_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
      ENNReal.ofReal_toReal (memMartingaleHp_iff.1 hf).2.ne]
  have hmain : eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal (((A_inf ^ p +
      c_p) * (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p)) *
      vilenkinHardyENorm m p f := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      (hT_meas f), ENNReal.toReal_ofReal hp.le]; simp only [eNorm_eq_self]
    exact (ENNReal.rpow_le_rpow hpow_int (one_div_nonneg.2 hp.le)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hp.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (add_nonneg (Real.rpow_nonneg hA_inf_nonneg _) hc_p_nonneg) hC0)
          (one_div_nonneg.2 hp.le)])
  have hf_ne := (memMartingaleHp_iff.1 hf).2.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_ne) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← vilenkinHardyNorm_def] at hr
  exact ⟨hmain, hr⟩

/-- Boundedness of a $\mathbb{C}$-valued sublinear operator $T : H_p(G_m) \to L^p(G_m, \mu_m)$
($0 < p \le 1$) from an $L^\infty$ bound and uniform off-support $L^p$ bound on simple atoms. -/
theorem eLpNorm_le_of_sublinear_on_atoms [IsBoundedVilenkinSeq m] {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (T : VilenkinMartingale m → VilenkinGroup m → ℂ)
    (hT_meas : ∀ f, AEStronglyMeasurable (T f) (vilenkinMeasure m))
    (hT_add : ∀ f h, MemMartingaleHp m f p → MemMartingaleHp m h p →
      ∀ᵐ x ∂vilenkinMeasure m, ‖T (f + h) x‖ ≤ ‖T f x‖ + ‖T h x‖)
    (hT_smul : ∀ (r : ℝ) f, MemMartingaleHp m f p →
      ∀ᵐ x ∂vilenkinMeasure m, ‖T (r • f) x‖ = |r| * ‖T f x‖)
    (hT_liminf : ∀ (f : VilenkinMartingale m) (fK : ℕ → VilenkinMartingale m),
      MemMartingaleHp m f p → (∀ K, MemMartingaleHp m (fK K) p) →
      (∀ n, Filter.Tendsto (fun K ↦ ∫ x, ‖fK K n x - f n x‖ ∂vilenkinMeasure m)
        Filter.atTop (𝓝 0)) →
      ∀ᵐ x ∂vilenkinMeasure m, ‖T f x‖ₑ ≤ Filter.liminf (fun K ↦ ‖T (fK K) x‖ₑ) Filter.atTop)
    {A_inf c_p : ℝ} (hA_inf_nonneg : 0 ≤ A_inf)
    (hT_top : ∀ g : VilenkinGroup m → ℂ, Measurable g → ∀ hg_top : MemLp g ⊤ (vilenkinMeasure m),
      eLpNorm (T (VilenkinMartingale.ofIntegrable m g
        (memLp_one_iff_integrable.1 (hg_top.mono_exponent le_top)))) ⊤ (vilenkinMeasure m) ≤
        ENNReal.ofReal A_inf * eLpNorm g ⊤ (vilenkinMeasure m))
    (hc_p_nonneg : 0 ≤ c_p)
    (hT_atom : ∀ (N : ℕ) (z : VilenkinGroup m) (a : VilenkinGroup m → ℂ)
      (ha : IsZeroMeanSimpleAtomOn m p N z a), ∫⁻ x in (vilenkinInterval m N z)ᶜ,
        ‖T (VilenkinMartingale.ofIntegrable m a ha.integrable) x‖ₑ ^ p ∂vilenkinMeasure m ≤
        ENNReal.ofReal c_p)
    {f : VilenkinMartingale m} (hf : MemMartingaleHp m f p) :
    MemLp (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ∧
      eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m) ≤ ENNReal.ofReal (((A_inf ^ p + c_p) *
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p)) *
        vilenkinHardyENorm m p f ∧
      (eLpNorm (T f) (ENNReal.ofReal p) (vilenkinMeasure m)).toReal ≤ ((A_inf ^ p + c_p) *
        (1 + 2 * 6 ^ p * (vilenkinSupBound m : ℝ) / (2 ^ p - 1))) ^ (1 / p) *
        vilenkinHardyNorm m p f :=
  let T' : VilenkinMartingale m → VilenkinGroup m → ℝ≥0∞ := fun f x ↦ ‖T f x‖ₑ
  let ⟨hbound, hreal⟩ := eLpNorm_le_of_sublinear_on_atoms_ennreal hp hp1 T'
    (fun g ↦ (hT_meas g).eNorm.aestronglyMeasurable)
    (fun g₁ g₂ hg₁ hg₂ ↦ (hT_add g₁ g₂ hg₁ hg₂).mono fun x hx ↦ by
      simp only [T', ← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal hx).trans_eq
        (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)))
    (fun r g hg ↦ (hT_smul r g hg).mono fun x hx ↦ by
      simp only [T', ← ofReal_norm, hx, ENNReal.ofReal_mul (abs_nonneg _)])
    hT_liminf hA_inf_nonneg (fun g hg_meas hg_top ↦ by
      simpa only [T', eLpNorm_eNorm _ (hT_meas _)] using hT_top g hg_meas hg_top)
    hc_p_nonneg hT_atom hf
  ⟨(memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.2 hp)).2 <| (eLpNorm_eNorm _ (hT_meas f) ▸
      hbound).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memMartingaleHp_iff.1 hf).2),
    eLpNorm_eNorm _ (hT_meas f) ▸ hbound, eLpNorm_eNorm _ (hT_meas f) ▸ hreal⟩
end SublinearInterpolation
end
end PaperLib.VilenkinSystem
