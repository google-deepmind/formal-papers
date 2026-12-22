module

public import PaperLib.Order.Heyting.Brouwerian
public import PaperLib.Topology.Separation.BasicallyDisconnected
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.Bezout
import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.UrysohnsLemma

/-!
# $F$-Spaces, Bézout Function Rings, and Pseudocomplemented Prime Spectra

This module develops topological $F$-spaces (`TopologicalSpace.IsFSpace`), defined by requiring
every finitely generated ideal of $C(X, \mathbb{R})$ to be principal (`IsBezout C(X, ℝ)`), proves
that every compact Hausdorff basically disconnected space is an $F$-space, establishes the
Bezhanishvili--Tressl pseudocomplemented-spectrum characterization of basic disconnectedness on
compact Hausdorff spaces, and provides separating positive and negative witnesses:

1. **$F$-spaces and homeomorphism invariance**: `TopologicalSpace.IsFSpace`,
   `TopologicalSpace.isFSpace_iff`, and `Homeomorph.isFSpace_iff`.
2. **Basically disconnected compact Hausdorff spaces are $F$-spaces**:
   - absolute-value principalization on basically disconnected spaces
     (`ContinuousMap.abs_mem_span_singleton`, `ContinuousMap.span_abs_eq_span`);
   - nonnegative ideal domination on compact Hausdorff basically disconnected spaces via Nakano's
     Dedekind $\sigma$-completeness theorem and Urysohn bump bounds
     (`ContinuousMap.mem_span_singleton_of_nonneg_le`);
   - principalization of two-generator ideals (`ContinuousMap.span_pair_eq_span_add_abs`),
     Bézoutness (`TopologicalSpace.IsBasicallyDisconnected.isBezout_continuousMap`), and the induced
     $F$-space instance (`TopologicalSpace.IsBasicallyDisconnected.toIsFSpace`).
3. **Bezhanishvili--Tressl PC-spectrum theorem**: on any compact Hausdorff space $X$, $X$ is
   basically disconnected if and only if the meet-semilattice `CompactOpens (PrimeSpectrum C(X, ℝ))`
   is pseudocomplemented
   (`TopologicalSpace.isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum`,
   `TopologicalSpace.isPseudocomplemented_compactOpens_primeSpectrum_of_isBasicallyDisconnected`,
   `TopologicalSpace.isBasicallyDisconnected_iff_isPseudocomplemented_compactOpens_primeSpectrum`),
   proved via prime-ideal solidity, the subexponential growth barrier
   `r ↦ (Real.log (2 + 1 / r))⁻¹`, and clopen indicator basic opens.
4. **Positive and negative witnesses**: Stone--Čech compactifications of discrete spaces are
   $F$-spaces (`StoneCech.isFSpace_of_discrete`, `StoneCech.isFSpace_nat`), whereas the closed unit
   interval `[0, 1]` fails both `IsFSpace` (`TopologicalSpace.not_isFSpace_Icc_zero_one`) and
   pseudocomplementedness of `CompactOpens (PrimeSpectrum C([0, 1], ℝ))`
   (`TopologicalSpace.not_isPseudocomplemented_compactOpens_primeSpectrum_Icc_zero_one`).

## Main declarations

- `TopologicalSpace.IsFSpace`, `TopologicalSpace.isFSpace_iff`, `Homeomorph.isFSpace_iff`:
  topological $F$-spaces via Bézoutness of $C(X, \mathbb{R})$ and homeomorphism invariance.
- `ContinuousMap.abs_mem_span_singleton`, `ContinuousMap.span_abs_eq_span`,
  `ContinuousMap.mem_span_singleton_of_nonneg_le`, `ContinuousMap.span_pair_eq_span_add_abs`:
  modulus principalization and nonnegative domination in $C(X, \mathbb{R})$.
- `TopologicalSpace.IsBasicallyDisconnected.isBezout_continuousMap`,
  `TopologicalSpace.IsBasicallyDisconnected.toIsFSpace`: compact Hausdorff basically disconnected
  spaces are $F$-spaces.
- `TopologicalSpace.isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum`,
  `TopologicalSpace.isPseudocomplemented_compactOpens_primeSpectrum_of_isBasicallyDisconnected`,
  `TopologicalSpace.isBasicallyDisconnected_iff_isPseudocomplemented_compactOpens_primeSpectrum`:
  Bezhanishvili--Tressl PC-spectrum characterization of basic disconnectedness.
- `StoneCech.isFSpace_of_discrete`, `StoneCech.isFSpace_nat`,
  `TopologicalSpace.not_isFSpace_Icc_zero_one`,
  `TopologicalSpace.not_isPseudocomplemented_compactOpens_primeSpectrum_Icc_zero_one`:
  positive and negative witnesses.

## References

* Evgeny Kuznetsov, *The Algebra of compact-open subsets in the spectrum of the ring $C(T)$ for
  an infinite compact Hausdorff space $T$*, arXiv:2608.08251 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Topological $F$-Spaces and Homeomorphism Invariance -/

namespace TopologicalSpace

section FSpaceDef

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is an *$F$-space* if the ring $C(X, \mathbb{R})$ of continuous
real-valued functions on $X$ is a Bézout ring (`IsBezout C(X, ℝ)`). -/
class IsFSpace : Prop where
  /-- Every finitely generated ideal of $C(X, \mathbb{R})$ is principal. -/
  isBezout_continuousMap : IsBezout C(X, ℝ)

attribute [instance] IsFSpace.isBezout_continuousMap

variable {X}

/-- Equivalence characterization of `TopologicalSpace.IsFSpace`. -/
@[grind =]
theorem isFSpace_iff : IsFSpace X ↔ IsBezout C(X, ℝ) :=
  ⟨fun h ↦ h.isBezout_continuousMap, fun h ↦ ⟨h⟩⟩

end FSpaceDef

end TopologicalSpace

private lemma isFSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : TopologicalSpace.IsFSpace X) : TopologicalSpace.IsFSpace Y := by
  have : IsBezout C(X, ℝ) := hX.isBezout_continuousMap
  let φ : C(X, ℝ) →+* C(Y, ℝ) :=
    { toFun := fun f ↦ f.comp ⟨e.symm, e.symm.continuous⟩
      map_one' := by ext y; simp
      map_mul' := fun f g ↦ by ext y; simp
      map_zero' := by ext y; simp
      map_add' := fun f g ↦ by ext y; simp }
  have hsurj : Function.Surjective φ := fun g ↦
    ⟨g.comp ⟨e, e.continuous⟩, by ext y; simp [φ]⟩
  exact ⟨hsurj.isBezout φ⟩

/-- Homeomorphisms preserve the $F$-space property. -/
theorem Homeomorph.isFSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsFSpace X ↔ TopologicalSpace.IsFSpace Y :=
  ⟨isFSpace_of_homeomorph e, isFSpace_of_homeomorph e.symm⟩

/-! ### 2. Basically Disconnected Compact Hausdorff Spaces are $F$-Spaces -/

private lemma continuous_if_isClopen {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsClopen K) [DecidablePred (· ∈ K)] (c₁ c₂ : ℝ) :
    Continuous (fun x : X ↦ if x ∈ K then c₁ else c₂) := by
  refine continuous_of_cover_nhds (s := fun b : Bool ↦ if b then K else Kᶜ)
    (fun x ↦ if hx : x ∈ K then ⟨true, hK.isOpen.mem_nhds hx⟩
      else ⟨false, hK.isClosed.isOpen_compl.mem_nhds hx⟩) ?_
  rintro (_ | _)
  · exact continuousOn_const.congr fun _ hx ↦ ite_eq_right hx
  · exact continuousOn_const.congr fun _ hx ↦ ite_eq_left hx

namespace ContinuousMap

section BasicallyDisconnectedFSpace

variable {X : Type*} [TopologicalSpace X]

private lemma exists_sign_unit_mul_eq_abs [TopologicalSpace.IsBasicallyDisconnected X]
    (f : C(X, ℝ)) : ∃ s : C(X, ℝ), s * s = 1 ∧ s * f = |f| := by
  classical
  let P : Set X := {x : X | 0 < f x}
  let N : Set X := {x : X | f x < 0}
  have hP_coz : P ∈ TopologicalSpace.cozeroSets X := by
    refine TopologicalSpace.mem_cozeroSets_iff.mpr ⟨f ⊔ 0, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ContinuousMap.sup_apply, zero_apply, ne_eq,
      max_eq_right_iff, not_le, P]
  have hN_open : IsOpen N := isOpen_lt f.continuous continuous_const
  have hPN : Disjoint P N := Set.disjoint_left.mpr fun _ (h1 : 0 < f _) (h2 : f _ < 0) ↦
    lt_asymm h1 h2
  have hdisj : Disjoint (closure P) (closure N) :=
    TopologicalSpace.IsBasicallyDisconnected.disjoint_closure_of_mem_cozeroSets hP_coz hN_open hPN
  let K : Set X := closure P
  have hK : IsClopen K :=
    TopologicalSpace.IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets hP_coz
  let s : C(X, ℝ) := ⟨fun x ↦ if x ∈ K then 1 else -1, continuous_if_isClopen hK 1 (-1)⟩
  refine ⟨s, ?_, ?_⟩
  · ext x
    simp only [s, mul_apply, ContinuousMap.coe_mk, one_apply]
    split_ifs <;> norm_num
  · ext x
    simp only [s, mul_apply, ContinuousMap.coe_mk, ContinuousMap.abs_apply]
    by_cases hxK : x ∈ K
    · have hx_notN : x ∉ N := fun hxN ↦
        Set.disjoint_left.mp hdisj hxK (subset_closure hxN)
      have hfx : 0 ≤ f x := not_lt.mp hx_notN
      rw [ite_eq_left hxK, one_mul, abs_of_nonneg hfx]
    · have hx_notP : x ∉ P := fun hxP ↦ hxK (subset_closure hxP)
      have hfx : f x ≤ 0 := not_lt.mp hx_notP
      rw [ite_eq_right hxK, neg_one_mul, abs_of_nonpos hfx]

/-- On any basically disconnected space $X$, $|f|$ lies in the principal ideal generated by $f$ in
$C(X, \mathbb{R})$. -/
theorem abs_mem_span_singleton [TopologicalSpace.IsBasicallyDisconnected X] (f : C(X, ℝ)) :
    |f| ∈ Ideal.span {f} := by
  obtain ⟨s, -, hsf⟩ := exists_sign_unit_mul_eq_abs f
  exact Ideal.mem_span_singleton.mpr ⟨s, by rw [← hsf, mul_comm]⟩

/-- On any basically disconnected space $X$, $f$ and $|f|$ generate the same principal ideal in
$C(X, \mathbb{R})$. -/
theorem span_abs_eq_span [TopologicalSpace.IsBasicallyDisconnected X] (f : C(X, ℝ)) :
    Ideal.span {|f|} = Ideal.span {f} := by
  obtain ⟨s, hss, hsf⟩ := exists_sign_unit_mul_eq_abs f
  refine le_antisymm (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (abs_mem_span_singleton f)))
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  refine Ideal.mem_span_singleton.mpr ⟨s, ?_⟩
  calc f = (s * s) * f := by rw [hss, one_mul]
    _ = |f| * s := by rw [mul_assoc, hsf, mul_comm]

/-- On a compact Hausdorff basically disconnected space $X$, if $0 \le a \le k$ pointwise in
$C(X, \mathbb{R})$, then $a$ belongs to the principal ideal generated by $k$. -/
theorem mem_span_singleton_of_nonneg_le [CompactSpace X] [T2Space X]
    [TopologicalSpace.IsBasicallyDisconnected X] {a k : C(X, ℝ)} (ha : 0 ≤ a) (hak : a ≤ k) :
    a ∈ Ideal.span {k} := by
  let u : ℕ → C(X, ℝ) := fun n ↦
    ⟨fun x ↦ a x / max (k x) ((n + 1 : ℝ)⁻¹),
      a.continuous.div (k.continuous.max continuous_const) fun x ↦
        (lt_of_lt_of_le (by positivity) (le_max_right (k x) ((n + 1 : ℝ)⁻¹))).ne'⟩
  have hu_bounds : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 1 := fun n x ↦ by
    have hden_pos : 0 < max (k x) ((n + 1 : ℝ)⁻¹) :=
      lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hax_nonneg : 0 ≤ a x := ha x
    have hax_le : a x ≤ max (k x) ((n + 1 : ℝ)⁻¹) := (hak x).trans (le_max_left _ _)
    exact ⟨div_nonneg hax_nonneg hden_pos.le, (div_le_one hden_pos).mpr hax_le⟩
  have hbdd : BddAbove (Set.range u) :=
    ⟨1, by rintro _ ⟨n, rfl⟩ x; exact (hu_bounds n x).2⟩
  obtain ⟨w, hw⟩ := exists_isLUB_of_bddAbove_range_of_compactSpace u hbdd
  refine Ideal.mem_span_singleton.mpr ⟨w, ?_⟩
  ext x
  simp only [mul_apply]
  by_cases hkx : k x = 0
  · have hax : a x = 0 := le_antisymm ((hak x).trans_eq hkx) (ha x)
    rw [hkx, zero_mul, hax]
  · have hk_pos : 0 < k x := lt_of_le_of_ne ((ha x).trans (hak x)) (Ne.symm hkx)
    have hwx : w x = a x / k x := by
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let r : ℝ := a x / k x + ε
        have hr_nonneg : 0 ≤ r := add_nonneg (div_nonneg (ha x) hk_pos.le) hε.le
        let V : Set X := {y : X | 0 < k y} ∩ {y : X | a y < r * k y}
        have hVo : IsOpen V := (isOpen_lt continuous_const k.continuous).inter
          (isOpen_lt a.continuous (continuous_const.mul k.continuous))
        have hxV : x ∈ V := ⟨hk_pos, by
          change a x < (a x / k x + ε) * k x
          rw [add_mul, div_mul_cancel₀ _ hk_pos.ne']
          linarith [mul_pos hε hk_pos]⟩
        obtain ⟨χ, hχx, hχV, hχIcc⟩ := exists_continuous_zero_one_of_isClosed
          (isClosed_singleton (x := x)) hVo.isClosed_compl
          (Set.disjoint_singleton_left.mpr (not_not.mpr hxV))
        let ψ : C(X, ℝ) := (ContinuousMap.const X r + χ) ⊓ 1
        have hψ_ub : ψ ∈ upperBounds (Set.range u) := by
          rintro _ ⟨n, rfl⟩ y
          change u n y ≤ min (r + χ y) 1
          refine le_min ?_ (hu_bounds n y).2
          by_cases hyV : y ∈ V
          · have hky_pos : 0 < k y := hyV.1
            have hay_lt : a y < r * k y := hyV.2
            have hle_div : u n y ≤ a y / k y :=
              div_le_div_of_nonneg_left (ha y) hky_pos (le_max_left _ _)
            have hdiv_lt : a y / k y < r := (div_lt_iff₀ hky_pos).mpr hay_lt
            exact hle_div.trans (hdiv_lt.le.trans (le_add_of_nonneg_right (hχIcc y).1))
          · have hχ1 : χ y = 1 := hχV hyV
            exact (hu_bounds n y).2.trans (by rw [hχ1]; linarith)
        have hle_ψ : w x ≤ ψ x := hw.2 hψ_ub x
        have hχ0 : χ x = 0 := hχx rfl
        have hψx : ψ x ≤ r := (min_le_left _ _).trans (by simp [hχ0])
        exact hle_ψ.trans hψx
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hk_pos
        have hinv : (n + 1 : ℝ)⁻¹ < k x := by simpa [one_div] using hn
        have hun : u n x = a x / k x := by
          change a x / max (k x) ((n + 1 : ℝ)⁻¹) = a x / k x
          rw [max_eq_left hinv.le]
        exact hun ▸ hw.1 (Set.mem_range_self n) x
    rw [hwx, mul_div_cancel₀ _ hk_pos.ne']

/-- On a compact Hausdorff basically disconnected space $X$, the ideal generated by $f, g \in
C(X, \mathbb{R})$ equals the principal ideal generated by $|f| + |g|$. -/
theorem span_pair_eq_span_add_abs [CompactSpace X] [T2Space X]
    [TopologicalSpace.IsBasicallyDisconnected X] (f g : C(X, ℝ)) :
    Ideal.span {f, g} = Ideal.span {|f| + |g|} := by
  refine le_antisymm (Ideal.span_le.mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩))
    (Ideal.span_le.mpr ?_)
  · have hf_abs : |f| ∈ Ideal.span {|f| + |g|} :=
      mem_span_singleton_of_nonneg_le (fun _ ↦ abs_nonneg _)
        (fun x ↦ le_add_of_nonneg_right (abs_nonneg (g x)))
    exact (span_abs_eq_span f ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf_abs))
      (Ideal.subset_span rfl)
  · rw [Set.singleton_subset_iff]
    have hg_abs : |g| ∈ Ideal.span {|f| + |g|} :=
      mem_span_singleton_of_nonneg_le (fun _ ↦ abs_nonneg _)
        (fun x ↦ le_add_of_nonneg_left (abs_nonneg (f x)))
    exact (span_abs_eq_span g ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hg_abs))
      (Ideal.subset_span rfl)
  · rw [Set.singleton_subset_iff]
    exact Ideal.add_mem _
      ((Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (abs_mem_span_singleton f))
      ((Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
        (abs_mem_span_singleton g))

end BasicallyDisconnectedFSpace

end ContinuousMap

namespace TopologicalSpace

/-- Every compact Hausdorff basically disconnected space has Bézout ring of continuous
real-valued functions $C(X, \mathbb{R})$. -/
theorem IsBasicallyDisconnected.isBezout_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [IsBasicallyDisconnected X] : IsBezout C(X, ℝ) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro f g
  exact ⟨⟨|f| + |g|, ContinuousMap.span_pair_eq_span_add_abs f g⟩⟩

/-- Every compact Hausdorff basically disconnected space is an $F$-space. -/
instance (priority := 100) IsBasicallyDisconnected.toIsFSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [IsBasicallyDisconnected X] : IsFSpace X :=
  ⟨IsBasicallyDisconnected.isBezout_continuousMap⟩

end TopologicalSpace

/-! ### 3. Bezhanishvili--Tressl PC-Spectrum Characterization -/

section BezhanishviliTressl

private lemma mem_of_abs_le_of_isPrime {X : Type*} [TopologicalSpace X] {P : Ideal C(X, ℝ)}
    (hP : P.IsPrime) {f g : C(X, ℝ)} (hfg : ∀ x : X, |f x| ≤ |g x|) (hg : g ∈ P) : f ∈ P := by
  classical
  have habs_sq : |g| * |g| = g * g := by
    ext x
    simp
  have hg_abs : |g| ∈ P :=
    (hP.mem_or_mem (habs_sq ▸ P.mul_mem_left g hg)).elim id id
  let uFun : X → ℝ := fun x ↦ if g x = 0 then 0 else f x / Real.sqrt |g x|
  have hu_bound : ∀ x : X, |uFun x| ≤ Real.sqrt |g x| := fun x ↦ by
    dsimp only [uFun]
    split_ifs with hgx
    · simp
    · have hsqrt_pos : 0 < Real.sqrt |g x| := Real.sqrt_pos.mpr (abs_pos.mpr hgx)
      rw [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (abs_nonneg _)]
      exact hfg x
  have hu_cont : Continuous uFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hgx₀ : g x₀ = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hsqrt_tend : Tendsto (fun x ↦ Real.sqrt |g x|) (𝓝 x₀) (𝓝 0) := by
        simpa [hgx₀] using (g.continuous.abs.sqrt.continuousAt (x := x₀)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp hsqrt_tend ε hε] with x hx
      have hlt : Real.sqrt |g x| < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hx
      have hu₀ : uFun x₀ = 0 := by simp [uFun, hgx₀]
      rw [Real.dist_eq, hu₀, sub_zero]
      exact (hu_bound x).trans_lt hlt
    · have hsqrt_ne : Real.sqrt |g x₀| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hgx₀)).ne'
      have hdiv_cont : ContinuousAt (fun x ↦ f x / Real.sqrt |g x|) x₀ :=
        f.continuous.continuousAt.div g.continuous.abs.sqrt.continuousAt hsqrt_ne
      refine hdiv_cont.congr ?_
      have hopen : IsOpen {x : X | g x ≠ 0} := isOpen_ne.preimage g.continuous
      filter_upwards [hopen.mem_nhds hgx₀] with x hx
      simp [uFun, hx]
  let u : C(X, ℝ) := ⟨uFun, hu_cont⟩
  have hfac : f * f = (u * u) * |g| := by
    ext x
    simp only [mul_apply, ContinuousMap.abs_apply, u, ContinuousMap.coe_mk]
    dsimp only [uFun]
    split_ifs with hgx
    · have hfx : f x = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa [hgx] using hfg x) (abs_nonneg _))
      simp [hfx]
    · have habs_ne : |g x| ≠ 0 := abs_ne_zero.mpr hgx
      have hsq_sqrt : Real.sqrt |g x| * Real.sqrt |g x| = |g x| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc f x * f x
          = (f x * f x) / |g x| * |g x| := (div_mul_cancel₀ _ habs_ne).symm
        _ = (f x / Real.sqrt |g x| * (f x / Real.sqrt |g x|)) * |g x| := by
          rw [div_mul_div_comm, hsq_sqrt]
  have hff : f * f ∈ P := hfac ▸ P.mul_mem_left (u * u) hg_abs
  exact (hP.mem_or_mem hff).elim id id

private def compactBasicOpen {R : Type*} [CommSemiring R] (f : R) :
    TopologicalSpace.CompactOpens (PrimeSpectrum R) :=
  ⟨⟨PrimeSpectrum.basicOpen f, PrimeSpectrum.isCompact_basicOpen f⟩,
    PrimeSpectrum.isOpen_basicOpen⟩

private lemma coe_compactBasicOpen {R : Type*} [CommSemiring R] (f : R) :
    (compactBasicOpen f : Set (PrimeSpectrum R)) = PrimeSpectrum.basicOpen f :=
  rfl

private lemma compactBasicOpen_mul {R : Type*} [CommSemiring R] (f g : R) :
    compactBasicOpen (f * g) = compactBasicOpen f ⊓ compactBasicOpen g := by
  ext p
  simp only [coe_compactBasicOpen, TopologicalSpace.CompactOpens.coe_inf,
    PrimeSpectrum.basicOpen_mul]
  rfl

private lemma compactBasicOpen_eq_bot_iff {R : Type*} [CommRing R] [IsReduced R] (f : R) :
    compactBasicOpen f = ⊥ ↔ f = 0 := by
  rw [← SetLike.coe_set_eq, coe_compactBasicOpen, TopologicalSpace.CompactOpens.coe_bot,
    ← TopologicalSpace.Opens.coe_bot (α := PrimeSpectrum R), TopologicalSpace.Opens.coe_inj,
    PrimeSpectrum.basicOpen_eq_bot_iff, isNilpotent_iff_eq_zero]

private lemma compactBasicOpen_le_iff {R : Type*} [CommSemiring R] (f g : R) :
    compactBasicOpen f ≤ compactBasicOpen g ↔ f ∈ (Ideal.span {g}).radical := by
  rw [← SetLike.coe_subset_coe, coe_compactBasicOpen, coe_compactBasicOpen,
    SetLike.coe_subset_coe, PrimeSpectrum.basicOpen_le_basicOpen_iff]

private lemma exists_finset_eq_compactOpens {R : Type*} [CommSemiring R]
    (U : TopologicalSpace.CompactOpens (PrimeSpectrum R)) :
    ∃ S : Finset R, (U : Set (PrimeSpectrum R)) =
      ⋃ g ∈ S, (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) := by
  obtain ⟨S, hS⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp ⟨U.isCompact, U.isOpen⟩
  refine ⟨S, hS.symm.trans ?_⟩
  ext p
  simp [Set.not_subset]

private lemma compactBasicOpen_sum_sq {X : Type*} [TopologicalSpace X] (S : Finset C(X, ℝ)) :
    (compactBasicOpen (∑ g ∈ S, g ^ 2) : Set (PrimeSpectrum C(X, ℝ))) =
      ⋃ g ∈ S, (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C(X, ℝ))) := by
  let k : C(X, ℝ) := ∑ g ∈ S, g ^ 2
  ext p
  simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Set.mem_iUnion, exists_prop]
  constructor
  · intro hk
    by_contra! hall
    exact hk (p.asIdeal.sum_mem fun g hg ↦ by
      rw [sq]
      exact Ideal.mul_mem_left _ g (hall g hg))
  · rintro ⟨g, hgS, hg_not⟩ hk
    have hle : ∀ x : X, |(g ^ 2) x| ≤ |k x| := fun x ↦ by
      have hsq_nonneg : ∀ f ∈ S, 0 ≤ (f x) ^ 2 := fun f _ ↦ sq_nonneg (f x)
      have hkx : k x = ∑ f ∈ S, (f x) ^ 2 := by
        simp [k, sum_apply, pow_apply]
      have hk_nonneg : 0 ≤ k x := hkx ▸ Finset.sum_nonneg hsq_nonneg
      rw [pow_apply, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hk_nonneg, hkx]
      exact Finset.single_le_sum hsq_nonneg hgS
    have hg2 : g ^ 2 ∈ p.asIdeal := mem_of_abs_le_of_isPrime p.isPrime hle hk
    rw [sq] at hg2
    exact hg_not ((p.isPrime.mem_or_mem hg2).elim id id)

private noncomputable def psiFun (r : ℝ) : ℝ :=
  if 0 < r then (Real.log (2 + 1 / r))⁻¹ else 0

private lemma psiFun_of_nonpos {r : ℝ} (hr : r ≤ 0) : psiFun r = 0 :=
  ite_eq_right (not_lt.mpr hr)

private lemma psiFun_of_pos {r : ℝ} (hr : 0 < r) :
    psiFun r = (Real.log (2 + 1 / r))⁻¹ :=
  ite_eq_left hr

private lemma continuous_psiFun : Continuous psiFun := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rcases lt_trichotomy r₀ 0 with hr₀ | rfl | hr₀
  · exact (continuousAt_const (y := (0 : ℝ))).congr <|
      Filter.mem_of_superset (Iio_mem_nhds hr₀) fun r hr ↦ (psiFun_of_nonpos hr.le).symm
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := (Real.exp (ε⁻¹))⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (Real.exp_pos _)
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun r hr ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    dsimp only [Set.mem_ofPred_eq]
    rw [psiFun_of_nonpos le_rfl, Real.dist_eq, sub_zero]
    rcases le_or_gt r 0 with hr_le | hr_pos
    · rwa [psiFun_of_nonpos hr_le, abs_zero]
    · have hr_lt : r < δ := (le_abs_self r).trans_lt hr
      have hinv_gt : Real.exp (ε⁻¹) < 1 / r := by
        rw [one_div, lt_inv_comm₀ (Real.exp_pos _) hr_pos]
        exact hr_lt
      have harg_gt : Real.exp (ε⁻¹) < 2 + 1 / r := by linarith
      have hlog_gt : ε⁻¹ < Real.log (2 + 1 / r) := by
        rw [← Real.log_exp (ε⁻¹)]
        exact Real.log_lt_log (Real.exp_pos _) harg_gt
      have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
      have hpsi_lt : (Real.log (2 + 1 / r))⁻¹ < ε := by
        simpa [inv_inv] using inv_strictAnti₀ hinv_pos hlog_gt
      have hlog_pos : 0 < Real.log (2 + 1 / r) := hinv_pos.trans hlog_gt
      rw [psiFun_of_pos hr_pos, abs_of_pos (inv_pos.mpr hlog_pos)]
      exact hpsi_lt
  · have harg_pos : 0 < 2 + 1 / r₀ := by positivity
    have hlog_gt1 : 1 < 2 + 1 / r₀ := by
      have : 0 < 1 / r₀ := one_div_pos.mpr hr₀
      linarith
    have hlog_ne : Real.log (2 + 1 / r₀) ≠ 0 :=
      (Real.log_pos hlog_gt1).ne'
    have harg_cont : ContinuousAt (fun r : ℝ ↦ 2 + 1 / r) r₀ :=
      continuous_const.continuousAt.add (continuous_const.continuousAt.div continuousAt_id hr₀.ne')
    have hlog_cont : ContinuousAt (fun r : ℝ ↦ Real.log (2 + 1 / r)) r₀ :=
      ContinuousAt.comp (g := Real.log) (f := fun r : ℝ ↦ 2 + 1 / r)
        (Real.continuousAt_log harg_pos.ne') harg_cont
    have hcont_pos : ContinuousAt (fun r : ℝ ↦ (Real.log (2 + 1 / r))⁻¹) r₀ :=
      hlog_cont.inv₀ hlog_ne
    exact hcont_pos.congr <|
      Filter.mem_of_superset (Ioi_mem_nhds hr₀) fun r hr ↦ (psiFun_of_pos hr).symm

private lemma tendsto_psiFun_pow_div_nhdsGT_zero (m : ℕ) :
    Tendsto (fun r : ℝ ↦ psiFun r ^ m / r) (𝓝[>] 0) atTop := by
  have h_inv : Tendsto (fun r : ℝ ↦ 1 / r) (𝓝[>] 0) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have h_log : Tendsto (fun r : ℝ ↦ Real.log (2 + 1 / r)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop h_inv)
  have h_exp : Tendsto (fun r : ℝ ↦
      Real.exp (Real.log (2 + 1 / r)) / (Real.log (2 + 1 / r)) ^ m - 2) (𝓝[>] 0) atTop :=
    ((Real.tendsto_exp_div_pow_atTop m).comp h_log).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ h_exp
  filter_upwards [h_log.eventually_ge_atTop (1 : ℝ), self_mem_nhdsWithin] with r hr_log hr_pos
  have hr_pos' : 0 < r := hr_pos
  have harg_pos : 0 < 2 + 1 / r := by positivity
  have hexp_eq : Real.exp (Real.log (2 + 1 / r)) = 2 + 1 / r := Real.exp_log harg_pos
  have hpow_ge1 : (1 : ℝ) ≤ (Real.log (2 + 1 / r)) ^ m := one_le_pow₀ hr_log
  have hdiv_le2 : 2 / (Real.log (2 + 1 / r)) ^ m ≤ 2 :=
    div_le_self zero_le_two hpow_ge1
  have hpsi_eq : psiFun r ^ m / r = (1 / r) / (Real.log (2 + 1 / r)) ^ m := by
    rw [psiFun_of_pos hr_pos', inv_pow]
    ring
  rw [hpsi_eq, hexp_eq, add_div, add_sub_assoc]
  linarith

namespace TopologicalSpace

section PCSpectrumCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- **Bezhanishvili--Tressl theorem (sufficiency)**: if $X$ is compact Hausdorff and
`CompactOpens (PrimeSpectrum C(X, ℝ))` is pseudocomplemented, then $X$ is basically
disconnected. -/
theorem isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum
    [CompactSpace X] [T2Space X]
    (hpc : IsPseudocomplemented (CompactOpens (PrimeSpectrum C(X, ℝ)))) :
    IsBasicallyDisconnected X := by
  let _ : IsPseudocomplemented (CompactOpens (PrimeSpectrum C(X, ℝ))) := hpc
  rw [isBasicallyDisconnected_iff_forall_continuousMap]
  intro h
  obtain ⟨S, hS⟩ := exists_finset_eq_compactOpens (R := C(X, ℝ)) (pseudocompl (compactBasicOpen h))
  let k : C(X, ℝ) := ∑ g ∈ S, g ^ 2
  have hk_nonneg : ∀ x : X, 0 ≤ k x := fun x ↦ by
    have hkx : k x = ∑ g ∈ S, (g x) ^ 2 := by
      simp [k, sum_apply, pow_apply]
    exact hkx ▸ Finset.sum_nonneg fun g _ ↦ sq_nonneg (g x)
  have hpc_eq : pseudocompl (compactBasicOpen h) = compactBasicOpen k :=
    SetLike.coe_injective (hS.trans (compactBasicOpen_sum_sq S).symm)
  have hrad : ∀ a : C(X, ℝ), a * h = 0 ↔ a ∈ (Ideal.span {k}).radical := fun a ↦ by
    rw [← compactBasicOpen_eq_bot_iff, compactBasicOpen_mul, ← le_pseudocompl_iff, hpc_eq,
      compactBasicOpen_le_iff]
  have hk_zeroSet : k.zeroSet = closure {x : X | h x ≠ 0} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (closure_minimal (fun x hx ↦ ?_) k.isClosed_zeroSet)
    · by_contra hx_not
      obtain ⟨b, hb_cl, hbx, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
        (isClosed_singleton (x := x)) (Set.disjoint_right.mpr fun _ h1 _ ↦ hx_not (h1 ▸ ‹_›))
      have hbh : b * h = 0 := by
        ext y
        by_cases hy : h y = 0
        · simp [hy]
        · have hy_cl : y ∈ closure {z : X | h z ≠ 0} := subset_closure hy
          simp [hb_cl hy_cl]
      obtain ⟨m, hm_span⟩ := Ideal.mem_radical_iff.mp ((hrad b).mp hbh)
      obtain ⟨u, hum⟩ := Ideal.mem_span_singleton.mp hm_span
      have hpt := DFunLike.congr_fun hum x
      have hbx1 : b x = 1 := hbx rfl
      have hkx0 : k x = 0 := hx
      simp [hbx1, hkx0] at hpt
    · have hkh : k * h = 0 := (hrad k).mpr (Ideal.le_radical (Ideal.subset_span rfl))
      have hpt := DFunLike.congr_fun hkh x
      simp only [mul_apply, zero_apply] at hpt
      exact (mul_eq_zero.mp hpt).resolve_right hx
  let a : C(X, ℝ) := ⟨fun x ↦ psiFun (k x), continuous_psiFun.comp k.continuous⟩
  have hah : a * h = 0 := by
    ext x
    by_cases hx : h x = 0
    · simp [hx]
    · have hkx : k x = 0 := ContinuousMap.mem_zeroSet_iff.mp (hk_zeroSet.symm ▸ subset_closure hx)
      simp [a, hkx, psiFun_of_nonpos le_rfl]
  obtain ⟨m, hm_span⟩ := Ideal.mem_radical_iff.mp ((hrad a).mp hah)
  obtain ⟨u, hum⟩ := Ideal.mem_span_singleton.mp hm_span
  obtain ⟨M₀, hM₀⟩ := (isCompact_range u.continuous).bddAbove
  let M : ℝ := max M₀ 1
  have hu_le : ∀ x : X, u x ≤ M := fun x ↦ (hM₀ (Set.mem_range_self x)).trans (le_max_left _ _)
  have htend : ∀ᶠ r in 𝓝[>] 0, M < psiFun r ^ m / r :=
    (tendsto_psiFun_pow_div_nhdsGT_zero m).eventually (eventually_gt_atTop M)
  obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp htend
  have hzero_eq : k.zeroSet = {x : X | k x < δ} := by
    ext x
    rw [ContinuousMap.mem_zeroSet_iff]
    refine ⟨fun hkx ↦ by simpa [hkx] using hδ_pos, fun hlt ↦ ?_⟩
    by_contra hkx0
    have hkx_pos : 0 < k x := lt_of_le_of_ne (hk_nonneg x) (Ne.symm hkx0)
    have hM_lt : M < psiFun (k x) ^ m / k x := hδ ⟨hkx_pos, hlt⟩
    have hpt : a x ^ m = k x * u x := by
      simpa [pow_apply, mul_apply] using DFunLike.congr_fun hum x
    have hdiv_eq : psiFun (k x) ^ m / k x = u x := by
      change a x ^ m / k x = u x
      rw [hpt, mul_div_cancel_left₀ _ hkx_pos.ne']
    linarith [hu_le x]
  rw [← hk_zeroSet, hzero_eq]
  exact isOpen_lt k.continuous continuous_const

/-- **Bezhanishvili--Tressl theorem (necessity)**: for any basically disconnected space $X$,
`CompactOpens (PrimeSpectrum C(X, ℝ))` is pseudocomplemented, with the pseudocomplement of
`basicOpen f` represented by the indicator of `(closure {x | f x ≠ 0})ᶜ`. -/
theorem isPseudocomplemented_compactOpens_primeSpectrum_of_isBasicallyDisconnected
    [IsBasicallyDisconnected X] :
    IsPseudocomplemented (CompactOpens (PrimeSpectrum C(X, ℝ))) := by
  classical
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_finset_eq_compactOpens (R := C(X, ℝ)) U
  let f : C(X, ℝ) := ∑ g ∈ S, g ^ 2
  have hU_eq : U = compactBasicOpen f :=
    SetLike.coe_injective (hS.trans (compactBasicOpen_sum_sq S).symm)
  let K : Set X := closure {x : X | f x ≠ 0}
  have hK_clopen : IsClopen K :=
    IsBasicallyDisconnected.isClopen_closure_of_mem_cozeroSets
      (mem_cozeroSets_iff.mpr ⟨f, rfl⟩)
  let χ : C(X, ℝ) := ⟨fun x ↦ if x ∈ Kᶜ then 1 else 0, continuous_if_isClopen hK_clopen.compl 1 0⟩
  have hχ_mul_f : χ * f = 0 := by
    ext x
    simp only [mul_apply, ContinuousMap.coe_mk, zero_apply, χ]
    split_ifs with hx
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (subset_closure hne)
      simp [hfx]
    · simp
  refine ⟨compactBasicOpen χ, fun V ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_finset_eq_compactOpens (R := C(X, ℝ)) V
  let a : C(X, ℝ) := ∑ g ∈ T, g ^ 2
  have hV_eq : V = compactBasicOpen a :=
    SetLike.coe_injective (hT.trans (compactBasicOpen_sum_sq T).symm)
  rw [hV_eq, hU_eq, ← compactBasicOpen_mul, compactBasicOpen_eq_bot_iff, compactBasicOpen_le_iff]
  refine ⟨fun ha_rad ↦ ?_, fun haf ↦ ?_⟩
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha_rad
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hn
    cases n with
    | zero =>
      rw [pow_zero] at hu
      have hf0 : f = 0 := by
        calc f = 1 * f := (one_mul f).symm
          _ = (χ * u) * f := by rw [hu]
          _ = u * (χ * f) := by ring
          _ = 0 := by rw [hχ_mul_f, mul_zero]
      simp [hf0]
    | succ k =>
      refine eq_zero_of_pow_eq_zero (n := k + 1) ?_
      calc (a * f) ^ (k + 1) = a ^ (k + 1) * f ^ (k + 1) := mul_pow a f (k + 1)
        _ = (χ * u) * (f * f ^ k) := by rw [hu, pow_succ']
        _ = (χ * f) * (u * f ^ k) := by ring
        _ = 0 := by rw [hχ_mul_f, zero_mul]
  · have hsub : {x : X | f x ≠ 0} ⊆ a.zeroSet := fun x hx ↦ by
      have hpt := DFunLike.congr_fun haf x
      simp only [mul_apply, zero_apply] at hpt
      exact (mul_eq_zero.mp hpt).resolve_right hx
    have hK_sub : K ⊆ a.zeroSet := closure_minimal hsub a.isClosed_zeroSet
    have ha_eq : a = χ * a := by
      ext x
      simp only [mul_apply, ContinuousMap.coe_mk, χ]
      by_cases hx : x ∈ Kᶜ
      · rw [ite_eq_left hx, one_mul]
      · have hxK : x ∈ K := not_not.mp hx
        have hax : a x = 0 := hK_sub hxK
        rw [ite_eq_right hx, zero_mul, hax]
    exact Ideal.le_radical (Ideal.mem_span_singleton.mpr ⟨a, ha_eq⟩)

/-- **Bezhanishvili--Tressl characterization**: a compact Hausdorff space $X$ is basically
disconnected if and only if the meet-semilattice `CompactOpens (PrimeSpectrum C(X, ℝ))` is
pseudocomplemented. -/
theorem isBasicallyDisconnected_iff_isPseudocomplemented_compactOpens_primeSpectrum
    [CompactSpace X] [T2Space X] :
    IsBasicallyDisconnected X ↔
      IsPseudocomplemented (CompactOpens (PrimeSpectrum C(X, ℝ))) :=
  ⟨fun _ ↦ isPseudocomplemented_compactOpens_primeSpectrum_of_isBasicallyDisconnected,
    isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum⟩

end PCSpectrumCharacterization

end TopologicalSpace

end BezhanishviliTressl

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

namespace StoneCech

/-- Positive witness: the Stone--Čech compactification of every discrete space is an $F$-space. -/
theorem isFSpace_of_discrete {D : Type*} [TopologicalSpace D] [DiscreteTopology D] :
    TopologicalSpace.IsFSpace (StoneCech D) := by
  have : TopologicalSpace.IsBasicallyDisconnected (StoneCech D) :=
    isBasicallyDisconnected_of_discrete
  infer_instance

/-- Positive witness: `StoneCech ℕ` is a compact Hausdorff $F$-space. -/
theorem isFSpace_nat : TopologicalSpace.IsFSpace (StoneCech ℕ) :=
  isFSpace_of_discrete

end StoneCech

namespace TopologicalSpace

/-- Negative witness: the closed unit interval `Set.Icc (0 : ℝ) 1` is not an $F$-space. -/
theorem not_isFSpace_Icc_zero_one : ¬ IsFSpace (Set.Icc (0 : ℝ) 1) := by
  intro hF
  have : IsBezout C(Set.Icc (0 : ℝ) 1, ℝ) := hF.isBezout_continuousMap
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ max ((x : ℝ) - 1 / 2) 0,
      (continuous_subtypeVal.sub continuous_const).max continuous_const⟩
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ max (1 / 2 - (x : ℝ)) 0,
      (continuous_const.sub continuous_subtypeVal).max continuous_const⟩
  obtain ⟨k, hk⟩ := IsBezout.span_pair_isPrincipal f g
  change Ideal.span {f, g} = Ideal.span {k} at hk
  have hf_mem : f ∈ Ideal.span {k} := by rw [← hk]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hg_mem : g ∈ Ideal.span {k} := by
    rw [← hk]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hk_mem : k ∈ Ideal.span {f, g} := by rw [hk]; exact Ideal.subset_span rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hf_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hg_mem
  rw [Ideal.mem_span_pair] at hk_mem
  obtain ⟨a, b, hab⟩ := hk_mem
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let p : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / 2 + ((n + 3 : ℕ) : ℝ)⁻¹, by
      have hpos : (0 : ℝ) < (n + 3 : ℕ) := by positivity
      have hle : ((n + 3 : ℕ) : ℝ)⁻¹ ≤ 1 / 3 := by
        rw [one_div, inv_le_inv₀ hpos (by norm_num)]
        exact_mod_cast (by omega : 3 ≤ n + 3)
      constructor <;> linarith [inv_nonneg.mpr hpos.le]⟩
  let q : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / 2 - ((n + 3 : ℕ) : ℝ)⁻¹, by
      have hpos : (0 : ℝ) < (n + 3 : ℕ) := by positivity
      have hle : ((n + 3 : ℕ) : ℝ)⁻¹ ≤ 1 / 3 := by
        rw [one_div, inv_le_inv₀ hpos (by norm_num)]
        exact_mod_cast (by omega : 3 ≤ n + 3)
      constructor <;> linarith [inv_nonneg.mpr hpos.le]⟩
  have hp_tend : Tendsto p atTop (𝓝 mid) := by
    rw [tendsto_subtype_rng]
    simpa [p, mid] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))).const_add (1 / 2 : ℝ)
  have hq_tend : Tendsto q atTop (𝓝 mid) := by
    rw [tendsto_subtype_rng]
    simpa [q, mid] using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))).const_sub (1 / 2 : ℝ)
  have hvp_zero : ∀ n : ℕ, v (p n) = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ := by positivity
    have hfp : f (p n) ≠ 0 := by
      change max (1 / 2 + ((n + 3 : ℕ) : ℝ)⁻¹ - 1 / 2) 0 ≠ 0
      rw [add_sub_cancel_left, max_eq_left hpos.le]
      exact hpos.ne'
    have hgp : g (p n) = 0 := by
      change max (1 / 2 - (1 / 2 + ((n + 3 : ℕ) : ℝ)⁻¹)) 0 = 0
      rw [max_eq_right (by linarith)]
    have hkp : k (p n) ≠ 0 := fun hk0 ↦ by
      have hpt := DFunLike.congr_fun hu (p n)
      simp only [mul_apply, hk0, zero_mul] at hpt
      exact hfp hpt
    have hptv := DFunLike.congr_fun hv (p n)
    simp only [mul_apply, hgp] at hptv
    exact (mul_eq_zero.mp hptv.symm).resolve_left hkp
  have huq_zero : ∀ n : ℕ, u (q n) = 0 := fun n ↦ by
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ := by positivity
    have hgq : g (q n) ≠ 0 := by
      change max (1 / 2 - (1 / 2 - ((n + 3 : ℕ) : ℝ)⁻¹)) 0 ≠ 0
      rw [sub_sub_cancel, max_eq_left hpos.le]
      exact hpos.ne'
    have hfq : f (q n) = 0 := by
      change max (1 / 2 - ((n + 3 : ℕ) : ℝ)⁻¹ - 1 / 2) 0 = 0
      rw [max_eq_right (by linarith)]
    have hkq : k (q n) ≠ 0 := fun hk0 ↦ by
      have hpt := DFunLike.congr_fun hv (q n)
      simp only [mul_apply, hk0, zero_mul] at hpt
      exact hgq hpt
    have hptu := DFunLike.congr_fun hu (q n)
    simp only [mul_apply, hfq] at hptu
    exact (mul_eq_zero.mp hptu.symm).resolve_left hkq
  have hau_one : ∀ n : ℕ, a (p n) * u (p n) + b (p n) * v (p n) = 1 := fun n ↦ by
    have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ)⁻¹ := by positivity
    have hfp : f (p n) ≠ 0 := by
      change max (1 / 2 + ((n + 3 : ℕ) : ℝ)⁻¹ - 1 / 2) 0 ≠ 0
      rw [add_sub_cancel_left, max_eq_left hpos.le]
      exact hpos.ne'
    have hkp : k (p n) ≠ 0 := fun hk0 ↦ by
      have hpt := DFunLike.congr_fun hu (p n)
      simp only [mul_apply, hk0, zero_mul] at hpt
      exact hfp hpt
    have hptk := DFunLike.congr_fun hab (p n)
    have hptu := DFunLike.congr_fun hu (p n)
    have hptv := DFunLike.congr_fun hv (p n)
    simp only [add_apply, mul_apply] at hptk hptu hptv
    have hmul : (a (p n) * u (p n) + b (p n) * v (p n)) * k (p n) = 1 * k (p n) := by
      calc (a (p n) * u (p n) + b (p n) * v (p n)) * k (p n)
          = a (p n) * (k (p n) * u (p n)) + b (p n) * (k (p n) * v (p n)) := by ring
        _ = a (p n) * f (p n) + b (p n) * g (p n) := by rw [← hptu, ← hptv]
        _ = k (p n) := hptk
        _ = 1 * k (p n) := (one_mul _).symm
    exact mul_right_cancel₀ hkp hmul
  have hv_mid : v mid = 0 :=
    tendsto_nhds_unique (v.continuous.continuousAt.tendsto.comp hp_tend)
      (by simp only [Function.comp_def, hvp_zero]; exact tendsto_const_nhds)
  have hu_mid : u mid = 0 :=
    tendsto_nhds_unique (u.continuous.continuousAt.tendsto.comp hq_tend)
      (by simp only [Function.comp_def, huq_zero]; exact tendsto_const_nhds)
  have hau_mid : a mid * u mid + b mid * v mid = 1 :=
    tendsto_nhds_unique (((a * u + b * v).continuous.continuousAt.tendsto).comp hp_tend)
      (by simp only [Function.comp_def, add_apply, mul_apply, hau_one]
          exact tendsto_const_nhds)
  rw [hu_mid, hv_mid, mul_zero, mul_zero, add_zero] at hau_mid
  exact zero_ne_one hau_mid

/-- Negative witness: `CompactOpens (PrimeSpectrum C(Set.Icc (0 : ℝ) 1, ℝ))` is not
pseudocomplemented. -/
theorem not_isPseudocomplemented_compactOpens_primeSpectrum_Icc_zero_one :
    ¬ IsPseudocomplemented (CompactOpens (PrimeSpectrum C(Set.Icc (0 : ℝ) 1, ℝ))) :=
  fun h ↦ not_isBasicallyDisconnected_Icc_zero_one
    (isBasicallyDisconnected_of_isPseudocomplemented_compactOpens_primeSpectrum h)

end TopologicalSpace

end Witnesses
