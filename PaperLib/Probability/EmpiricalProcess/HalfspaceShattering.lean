module

public import PaperLib.Probability.EmpiricalProcess.HalfspaceVC
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Probability.Distributions.BinomialSampling
import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Vapnik–Chervonenkis Dimension of Open Halfspaces and One-Sided Symmetrization

Exact Vapnik–Chervonenkis shattering theory for open homogeneous linear halfspaces
$\mathcal{H}_d^+ = \{\{x \in \mathbb{R}^d : \langle x, v \rangle > 0\} : v \in \mathbb{R}^d\}$
(factored onto `ProbabilityTheory.openLinearHalfspaces` from `HalfspaceVC`)
and distribution-free one-sided double-sample coordinate-swap symmetrization under standard Lean
axioms:

1. **Open homogeneous linear halfspaces (`ProbabilityTheory.openHalfspaces`)**:
   realization as `WithLp.toLp 2`-preimages of `openLinearHalfspaces`, definitional
   characterization, membership equivalence, and nonemptiness.
2. **Sharp Vapnik–Chervonenkis dimension via preimage transfer from `HalfspaceVC`**:
   every $(d + 1)$-point subset $S \subseteq \mathbb{R}^d$ fails to be shattered by
   $\mathcal{H}_d^+$ (`ProbabilityTheory.hasVCDimLe_openHalfspaces`), every standard basis
   $\{e_0, \dots, e_{d - 1}\}$ is shattered
   (`ProbabilityTheory.shattersSet_openHalfspaces_range_single`), giving sharpness
   `¬ HasVCDimLe (openHalfspaces d) (d - 1)` for $d \ge 1$
   (`ProbabilityTheory.not_hasVCDimLe_openHalfspaces_sub_one`), and preimage families along
   arbitrary maps preserve `HasVCDimLe` (`ProbabilityTheory.hasVCDimLe_preimage`).
3. **One-sided double-sample symmetrization**
   (`ProbabilityTheory.one_sided_double_sample_symmetrization`):
   for any countable measurable set family $\mathcal{V}$ on a probability space
   $(\mathcal{W}, \mathbb{P})$ with $(2N)$-tuple trace cardinality at most $M$ and
   $\varepsilon N \ge 8$, the probability of drawing an $N$-sample that misses some
   $V \in \mathcal{V}$ of measure $\mathbb{P}(V) > \varepsilon$ is at most
   $2 M \cdot 2^{-\varepsilon N / 2}$.
4. **Planar separation witnesses**:
   explicit $\mathbb{R}^2$ shattering of $\{(1, 0), (0, 1)\}$
   (`ProbabilityTheory.shattersSet_openHalfspaces_fin2`) and non-shattering of every $3$-point
   subset (`ProbabilityTheory.not_shattersSet_openHalfspaces_fin2_card_three`).

## Main declarations

- `ProbabilityTheory.openHalfspaces`,
  `ProbabilityTheory.openHalfspaces_eq_preimage_openLinearHalfspaces`,
  `ProbabilityTheory.openHalfspaces_def`,
  `ProbabilityTheory.mem_openHalfspaces_iff`, `ProbabilityTheory.empty_mem_openHalfspaces`,
  `ProbabilityTheory.openHalfspaces_nonempty`: open homogeneous linear halfspace family in
  $\mathbb{R}^d$.
- `ProbabilityTheory.hasVCDimLe_openHalfspaces`,
  `ProbabilityTheory.shattersSet_openHalfspaces_range_single`,
  `ProbabilityTheory.not_hasVCDimLe_openHalfspaces_sub_one`,
  `ProbabilityTheory.hasVCDimLe_preimage`: VC-dimension upper bound,
  standard-basis tightness, and preimage preservation of `ProbabilityTheory.HasVCDimLe`.
- `ProbabilityTheory.one_sided_double_sample_symmetrization`: one-sided double-sample
  coordinate-swap symmetrization inequality.
- `ProbabilityTheory.shattersSet_openHalfspaces_fin2`,
  `ProbabilityTheory.not_shattersSet_openHalfspaces_fin2_card_three`: explicit planar halfspace
  shattering separation.

## References

* Martina Mammarella, Victor Mirasierra, Matthias Lorenzen, Teodoro Alamo, Fabrizio Dabbene,
  *Chance constrained sets approximation: A probabilistic scaling approach -- EXTENDED VERSION*,
  arXiv:2101.06052 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### 1. Open Homogeneous Linear Halfspaces -/

private lemma inner_toLp_eq_dotProduct {d : ℕ} (v x : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 x) = dotProduct x v := by
  rw [PiLp.inner_apply]
  simp [dotProduct, mul_comm]

private lemma inner_toLp_left_eq_dotProduct {d : ℕ} (w : EuclideanSpace ℝ (Fin d))
    (x : Fin d → ℝ) :
    inner ℝ w (WithLp.toLp 2 x) = dotProduct x w.ofLp := by
  rw [PiLp.inner_apply]
  simp [dotProduct]

/-- The family $\mathcal{H}_d^+ = \{\{x \in \mathbb{R}^d : \langle x, v \rangle > 0\} :
v \in \mathbb{R}^d\}$ of open homogeneous linear halfspaces in $\mathbb{R}^d$, realized as
preimages of `openLinearHalfspaces d` under `WithLp.toLp 2`. -/
def openHalfspaces (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  (fun H ↦ WithLp.toLp 2 ⁻¹' H) '' openLinearHalfspaces d

/-- Identification of `openHalfspaces d` as `WithLp.toLp 2`-preimages of `openLinearHalfspaces d`
from `HalfspaceVC`. -/
theorem openHalfspaces_eq_preimage_openLinearHalfspaces (d : ℕ) :
    openHalfspaces d = (fun H ↦ WithLp.toLp 2 ⁻¹' H) '' openLinearHalfspaces d := by
  rfl

/-- Definitional expansion of `ProbabilityTheory.openHalfspaces`. -/
theorem openHalfspaces_def (d : ℕ) :
    openHalfspaces d = {S | ∃ v : Fin d → ℝ, S = {x | 0 < dotProduct x v}} := by
  ext S
  simp only [openHalfspaces_eq_preimage_openLinearHalfspaces, mem_image,
    mem_openLinearHalfspaces_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨H, ⟨w, rfl⟩, rfl⟩
    refine ⟨w.ofLp, ?_⟩
    ext x
    simp only [mem_preimage, mem_openLinearHalfspace_iff, mem_ofPred_eq,
      inner_toLp_left_eq_dotProduct]
  · rintro ⟨v, rfl⟩
    refine ⟨openLinearHalfspace d (WithLp.toLp 2 v), ⟨WithLp.toLp 2 v, rfl⟩, ?_⟩
    ext x
    simp only [mem_preimage, mem_openLinearHalfspace_iff, mem_ofPred_eq,
      inner_toLp_eq_dotProduct]

/-- Membership characterization for `ProbabilityTheory.openHalfspaces`. -/
@[simp, grind =]
theorem mem_openHalfspaces_iff {d : ℕ} {S : Set (Fin d → ℝ)} :
    S ∈ openHalfspaces d ↔ ∃ v : Fin d → ℝ, S = {x | 0 < dotProduct x v} := by
  rw [openHalfspaces_def]
  rfl

/-- The empty set belongs to `ProbabilityTheory.openHalfspaces d` (realized by the zero normal
vector $v = 0$). -/
theorem empty_mem_openHalfspaces (d : ℕ) : (∅ : Set (Fin d → ℝ)) ∈ openHalfspaces d :=
  mem_openHalfspaces_iff.mpr ⟨0, by ext x; simp⟩

/-- The family `ProbabilityTheory.openHalfspaces d` is nonempty for every $d \in \mathbb{N}$. -/
theorem openHalfspaces_nonempty (d : ℕ) : (openHalfspaces d).Nonempty :=
  ⟨∅, empty_mem_openHalfspaces d⟩

/-! ### 2. Vapnik–Chervonenkis Dimension of Open Halfspaces and Preimages -/

/-- **Preimage preservation of VC dimension**: if `HasVCDimLe 𝒞 d` and $\psi : \beta \to \alpha$
is any map, then the preimage family $\{\psi^{-1}(C) : C \in \mathcal{C}\}$ also satisfies
`HasVCDimLe _ d`. -/
theorem hasVCDimLe_preimage {α β : Type*} (ψ : β → α) {𝒞 : Set (Set α)} {d : ℕ}
    (h : HasVCDimLe 𝒞 d) :
    HasVCDimLe ((fun C ↦ ψ ⁻¹' C) '' 𝒞) d := by
  classical
  rw [hasVCDimLe_iff] at h ⊢
  intro S hcard hshat
  have hinj : Set.InjOn ψ (S : Set β) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨_, ⟨C, _, rfl⟩, hSC⟩ := shattersSet_iff.mp hshat (singleton_subset_iff.mpr hx)
    have hxC : ψ x ∈ C := ((hSC.symm ▸ mem_singleton x) : x ∈ (S : Set β) ∩ ψ ⁻¹' C).2
    have hy_in : y ∈ (S : Set β) ∩ ψ ⁻¹' C := ⟨hy, show ψ y ∈ C from hxy ▸ hxC⟩
    rw [hSC, mem_singleton_iff] at hy_in
    exact hne hy_in.symm
  have himg_card : (S.image ψ).card = d + 1 := (Finset.card_image_of_injOn hinj).trans hcard
  refine h (S.image ψ) himg_card (shattersSet_iff.mpr fun T hT ↦ ?_)
  obtain ⟨_, ⟨C, hC, rfl⟩, hSC⟩ :=
    shattersSet_iff.mp hshat (inter_subset_left : (S : Set β) ∩ ψ ⁻¹' T ⊆ (S : Set β))
  refine ⟨C, hC, Subset.antisymm ?_ ?_⟩
  · rintro a ⟨haS, haC⟩
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp haS)
    have hb_in : b ∈ (S : Set β) ∩ ψ ⁻¹' C := ⟨Finset.mem_coe.mpr hbS, haC⟩
    rw [hSC] at hb_in
    exact hb_in.2
  · intro a haT
    have haS : a ∈ ((S.image ψ : Finset α) : Set α) := hT haT
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp haS)
    have hb_in : b ∈ (S : Set β) ∩ ψ ⁻¹' T := ⟨Finset.mem_coe.mpr hbS, haT⟩
    rw [← hSC] at hb_in
    exact ⟨haS, hb_in.2⟩

/-- **Vapnik–Chervonenkis dimension of open linear halfspaces via `HalfspaceVC`**: for every
$d \in \mathbb{N}$, $\mathcal{H}_d^+$ shatters no subset of $\mathbb{R}^d$ of cardinality
$d + 1$. -/
theorem hasVCDimLe_openHalfspaces (d : ℕ) : HasVCDimLe (openHalfspaces d) d := by
  rw [openHalfspaces_eq_preimage_openLinearHalfspaces]
  exact hasVCDimLe_preimage (WithLp.toLp 2) (hasVCDimLe_openLinearHalfspaces d)

/-- **Standard-basis shattering by open halfspaces**: for every $d \in \mathbb{N}$,
`openHalfspaces d` shatters the standard basis $\{e_i : i \in \mathrm{Fin}\,d\} \subseteq
\mathbb{R}^d$. -/
theorem shattersSet_openHalfspaces_range_single (d : ℕ) :
    ShattersSet (openHalfspaces d) (Set.range fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
  rw [shattersSet_iff]
  intro T hT
  have himg_sub : (WithLp.toLp 2 '' T) ⊆
      (unitBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨x, hxT, rfl⟩
    obtain ⟨i, rfl⟩ := hT hxT
    rw [coe_unitBasisFinset]
    exact ⟨i, rfl⟩
  obtain ⟨H, hH_mem, hSH⟩ :=
    shattersSet_iff.mp (shattersSet_openLinearHalfspaces_unitBasis d) himg_sub
  refine ⟨WithLp.toLp 2 ⁻¹' H, ⟨H, hH_mem, rfl⟩, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_range]
  constructor
  · rintro ⟨⟨i, rfl⟩, hxH⟩
    have hxS : WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈
        (unitBasisFinset d : Set (EuclideanSpace ℝ (Fin d))) :=
      (coe_unitBasisFinset d).symm ▸ ⟨i, rfl⟩
    have hx_img : WithLp.toLp 2 (Pi.single i (1 : ℝ)) ∈ WithLp.toLp 2 '' T :=
      hSH ▸ ⟨hxS, hxH⟩
    obtain ⟨y, hyT, hy_eq⟩ := hx_img
    have heq : y = Pi.single i (1 : ℝ) := (WithLp.equiv 2 (Fin d → ℝ)).symm.injective hy_eq
    exact heq ▸ hyT
  · intro hxT
    refine ⟨hT hxT, ?_⟩
    have hx_img : WithLp.toLp 2 x ∈ WithLp.toLp 2 '' T := ⟨x, hxT, rfl⟩
    exact (hSH.symm ▸ hx_img).2

/-- **Sharpness of the halfspace VC-dimension bound**: for every $d \ge 1$,
`openHalfspaces d` does not have VC dimension at most $d - 1$. -/
theorem not_hasVCDimLe_openHalfspaces_sub_one {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasVCDimLe (openHalfspaces d) (d - 1) := by
  classical
  rw [hasVCDimLe_iff]
  push Not
  let S : Finset (Fin d → ℝ) := Finset.univ.image fun i : Fin d ↦ Pi.single i (1 : ℝ)
  have hinj : Function.Injective (fun i : Fin d ↦ Pi.single i (1 : ℝ)) := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    dsimp only at hval
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    norm_num at hval
  have hcard : S.card = d - 1 + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  have hcoe : (S : Set (Fin d → ℝ)) = Set.range fun i : Fin d ↦ Pi.single i (1 : ℝ) := by
    simp [S]
  exact ⟨S, hcard, hcoe ▸ shattersSet_openHalfspaces_range_single d⟩

/-! ### 3. One-Sided Double-Sample Symmetrization via Coordinate Swaps -/

private def coordSwapBool {𝒲 : Type*} {N : ℕ} (sgn : Fin N → Bool)
    (p : (Fin N → 𝒲) × (Fin N → 𝒲)) : (Fin N → 𝒲) × (Fin N → 𝒲) :=
  (fun i ↦ if sgn i then p.2 i else p.1 i, fun i ↦ if sgn i then p.1 i else p.2 i)

private lemma measurePreserving_coordSwapBool {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {N : ℕ} (sgn : Fin N → Bool) :
    MeasurePreserving (coordSwapBool (𝒲 := 𝒲) sgn)
      ((Measure.pi fun _ : Fin N ↦ P).prod (Measure.pi fun _ : Fin N ↦ P))
      ((Measure.pi fun _ : Fin N ↦ P).prod (Measure.pi fun _ : Fin N ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow 𝒲 𝒲 (Fin N)
  let f (i : Fin N) : 𝒲 × 𝒲 → 𝒲 × 𝒲 := if sgn i then Prod.swap else id
  have mp_f : ∀ i : Fin N, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    cases h : sgn i
    · simp [f, h, MeasurePreserving.id]
    · simp [f, h, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow 𝒲 𝒲 (Fin N) (fun _ ↦ P) (fun _ ↦ P)
  have heq : (e1 ∘ (fun (z : Fin N → 𝒲 × 𝒲) i ↦ f i (z i)) ∘ e1.symm) =
      coordSwapBool sgn := by
    ext p i
    · cases h : sgn i <;> simp [e1, f, coordSwapBool, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
    · cases h : sgn i <;> simp [e1, f, coordSwapBool, h, MeasurableEquiv.arrowProdEquivProdArrow,
        Equiv.arrowProdEquivProdArrow]
  rw [← heq]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma sum_indicator_one_eq_card_filter {ι 𝒲 : Type*} [Fintype ι] (V : Set 𝒲)
    (w : ι → 𝒲) [DecidablePred fun j : ι ↦ w j ∈ V] :
    (∑ j : ι, V.indicator (fun _ ↦ (1 : ℝ)) (w j)) =
      ((Finset.univ.filter fun j : ι ↦ w j ∈ V).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : w j ∈ V <;> simp [hj]

private lemma ghost_tail_half_le {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] {V : Set 𝒲} (hV : MeasurableSet V)
    {N : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hεV : ε < P.real V) (hεN : 8 ≤ ε * N) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin N ↦ P).real
      {w' : Fin N → 𝒲 | ε * N / 2 ≤ ∑ j : Fin N, V.indicator (fun _ ↦ (1 : ℝ)) (w' j)} := by
  classical
  let μN : Measure (Fin N → 𝒲) := Measure.pi fun _ : Fin N ↦ P
  let countV : (Fin N → 𝒲) → ℕ := fun w' ↦ (Finset.univ.filter fun j : Fin N ↦ w' j ∈ V).card
  let G : Set (Fin N → 𝒲) := {w' : Fin N → 𝒲 | ε * N / 2 ≤ (countV w' : ℝ)}
  have hG_eq :
      {w' : Fin N → 𝒲 | ε * N / 2 ≤ ∑ j : Fin N, V.indicator (fun _ ↦ (1 : ℝ)) (w' j)} = G := by
    ext w'
    simp only [G, countV, mem_ofPred_eq, sum_indicator_one_eq_card_filter]
  rw [hG_eq]
  have hcount_meas : Measurable countV := by
    have heq : countV = fun w' : Fin N → 𝒲 ↦ ∑ j : Fin N, if w' j ∈ V then 1 else 0 := by
      ext w'
      simp only [countV, Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.ite hV measurable_const).comp (measurable_pi_apply j)
  have hG_meas : MeasurableSet G :=
    measurableSet_le measurable_const (measurable_from_top.comp hcount_meas)
  have hPV_le1 : P.real V ≤ 1 := (measureReal_mono (Set.subset_univ V)).trans_eq probReal_univ
  let p : unitInterval := ⟨P.real V, ⟨hε0.le.trans hεV.le, hPV_le1⟩⟩
  have hlaw : HasLaw countV Bin(N, p) μN := by
    have hlaw0 := TauCeti.Probability.hasLaw_card_filter_mem_pi
      (fun _ : Fin N ↦ P) (s := fun _ ↦ V) (fun _ ↦ hV)
    have hmeas_eq :
        (TauCeti.Probability.poissonBinomialMeasure fun _ : Fin N ↦
          (⟨P.real V, by simp⟩ : unitInterval)) = Bin(N, p) := by
      have hp_eq : (fun _ : Fin N ↦ (⟨P.real V, by simp⟩ : unitInterval)) = fun _ ↦ p := rfl
      rw [hp_eq, TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin]
    refine ⟨hlaw0.aemeasurable.congr (Filter.Eventually.of_forall fun w' ↦ by simp [countV]), ?_⟩
    rw [← hmeas_eq, ← hlaw0.map_eq]
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hεp : ε * (N : ℝ) ≤ (p : ℝ) * N := mul_le_mul_of_nonneg_right hεV.le hN_nn
  have hpN_ge : 8 ≤ (p : ℝ) * N := hεN.trans hεp
  have hcompl_sub :
      Gᶜ ⊆ {w' : Fin N → 𝒲 | (countV w' : ℝ) < (1 - (1 / 2 : ℝ)) * ((p : ℝ) * N)} := by
    intro w' hw'
    simp only [G, mem_compl_iff, mem_ofPred_eq, not_le] at hw' ⊢
    linarith
  have hchernoff :
      μN.real {w' : Fin N → 𝒲 | (countV w' : ℝ) < (1 - (1 / 2 : ℝ)) * ((p : ℝ) * N)} ≤
        Real.exp (-((p : ℝ) * N) * (1 / 2 : ℝ) ^ 2 / 2) :=
    measureReal_lt_one_sub_mul_le_exp_of_hasLaw_binomial hlaw (by norm_num)
  have hexp_le : Real.exp (-((p : ℝ) * N) * (1 / 2 : ℝ) ^ 2 / 2) ≤ 1 / 2 := by
    have hexp_m1 : Real.exp (-((p : ℝ) * N) * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hm1_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ zero_lt_two h2_lt_e
    exact hexp_m1.trans hm1_lt.le
  have hGc_le : μN.real Gᶜ ≤ 1 / 2 :=
    ((measureReal_mono hcompl_sub).trans hchernoff).trans hexp_le
  have hcompl_eq : μN.real Gᶜ = 1 - μN.real G := by
    rw [measureReal_compl₀ hG_meas.nullMeasurableSet, probReal_univ]
  linarith

private lemma card_compat_swaps_le {N : ℕ} (in1 in2 : Fin N → Bool) (ε : ℝ)
    (Compat : (Fin N → Bool) → Prop) [DecidablePred Compat]
    (hCompat_iff : ∀ sgn : Fin N → Bool, Compat sgn ↔
      (∀ i : Fin N, (if sgn i then in2 i else in1 i) = false) ∧
      ε * N / 2 ≤ ((Finset.univ.filter fun j : Fin N ↦
        (if sgn j then in1 j else in2 j) = true).card : ℝ)) :
    ((Finset.univ.filter Compat).card : ℝ) ≤
      (2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2)) := by
  by_cases hne : (Finset.univ.filter Compat).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨sgn₀, hsgn₀⟩ := hne
  by_cases hboth : ∃ i₀ : Fin N, in1 i₀ = true ∧ in2 i₀ = true
  · obtain ⟨i₀, h1, h2⟩ := hboth
    have hemp : Finset.univ.filter Compat = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro sgn _ hsgn
      have hi₀ := ((hCompat_iff sgn).mp hsgn).1 i₀
      cases hsgn_i : sgn i₀ <;> simp [h1, h2, hsgn_i] at hi₀
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hboth
    let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ in1 i = true ∨ in2 i = true
    have hm_ge : ε * N / 2 ≤ (A.card : ℝ) := by
      have hCompat := (hCompat_iff sgn₀).mp (Finset.mem_filter.mp hsgn₀).2
      have hsub : (Finset.univ.filter fun j : Fin N ↦
          (if sgn₀ j then in1 j else in2 j) = true) ⊆ A := by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        cases hsgn_j : sgn₀ j
        · simp only [hsgn_j, Bool.false_eq_true, ↓reduceIte] at hj'
          exact Or.inr hj'
        · simp only [hsgn_j, ↓reduceIte] at hj'
          exact Or.inl hj'
      exact hCompat.2.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
    have hdet : ∀ sgn ∈ Finset.univ.filter Compat, ∀ i ∈ A, sgn i = in1 i := by
      intro sgn hsgn i hiA
      have hCompat := (hCompat_iff sgn).mp (Finset.mem_filter.mp hsgn).2
      have hi1 := hCompat.1 i
      have hi2 := (Finset.mem_filter.mp hiA).2
      have hi3 := hboth i
      cases h1 : in1 i <;> cases h2 : in2 i <;> cases hsgn_i : sgn i <;> simp_all
    let restrict : (Fin N → Bool) → (↥(Aᶜ) → Bool) := fun sgn i ↦ sgn i.val
    have hinj : Set.InjOn restrict (Finset.univ.filter Compat : Set (Fin N → Bool)) := by
      intro sgn₁ hsgn₁ sgn₂ hsgn₂ hreq
      ext i
      by_cases hiA : i ∈ A
      · exact (hdet sgn₁ hsgn₁ i hiA).trans (hdet sgn₂ hsgn₂ i hiA).symm
      · have hiAc : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
        exact congrFun hreq ⟨i, hiAc⟩
    have hcard_le : (Finset.univ.filter Compat).card ≤ 2 ^ (N - A.card) := by
      calc
        (Finset.univ.filter Compat).card ≤ Fintype.card (↥(Aᶜ) → Bool) :=
          Finset.card_le_card_of_injOn restrict (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = 2 ^ Aᶜ.card := by simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
        _ = 2 ^ (N - A.card) := by rw [Finset.card_compl, Fintype.card_fin]
    have hmN : A.card ≤ N := (Finset.card_le_univ A).trans_eq (Fintype.card_fin N)
    calc
      ((Finset.univ.filter Compat).card : ℝ) ≤ ((2 ^ (N - A.card) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard_le
      _ = (2 : ℝ) ^ ((N - A.card : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((N : ℝ) + (-(A.card : ℝ))) := by
        rw [Nat.cast_sub hmN, sub_eq_add_neg]
      _ = (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ (-(A.card : ℝ)) :=
        Real.rpow_add two_pos _ _
      _ ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2)) := by
        rw [Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hm_ge)) (by positivity)

private lemma sum_indicator_coordSwapBool_le {𝒲 : Type*} (𝒱 𝒱ε : Set (Set 𝒲))
    (h𝒱ε_sub : 𝒱ε ⊆ 𝒱) {N M : ℕ} {ε : ℝ}
    (hM : ∀ z : Fin (2 * N) → 𝒲, (tupleTrace 𝒱 z).card ≤ M)
    (B : Set ((Fin N → 𝒲) × (Fin N → 𝒲)))
    (hB_def : ∀ q : (Fin N → 𝒲) × (Fin N → 𝒲), q ∈ B ↔
      ∃ V ∈ 𝒱ε, (∀ i : Fin N, q.1 i ∉ V) ∧
        ε * N / 2 ≤ ((let _ := Classical.propDecidable
          Finset.univ.filter fun j : Fin N ↦ q.2 j ∈ V).card : ℝ))
    (p : (Fin N → 𝒲) × (Fin N → 𝒲)) :
    (∑ sgn : Fin N → Bool, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p)) ≤
      (M : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2))) := by
  classical
  rcases p with ⟨w, w'⟩
  let z : Fin (2 * N) → 𝒲 := fun k ↦
    if h : k.val < N then w ⟨k.val, h⟩ else w' ⟨k.val - N, by omega⟩
  let in1 : Finset (Fin (2 * N)) → Fin N → Bool := fun s i ↦
    decide ((⟨i.val, by omega⟩ : Fin (2 * N)) ∈ s)
  let in2 : Finset (Fin (2 * N)) → Fin N → Bool := fun s i ↦
    decide ((⟨N + i.val, by omega⟩ : Fin (2 * N)) ∈ s)
  let Compat : Finset (Fin (2 * N)) → (Fin N → Bool) → Prop := fun s sgn ↦
    (∀ i : Fin N, (if sgn i then in2 s i else in1 s i) = false) ∧
    ε * N / 2 ≤ ((Finset.univ.filter fun j : Fin N ↦
      (if sgn j then in1 s j else in2 s j) = true).card : ℝ)
  have hsub_swaps :
      (Finset.univ.filter fun sgn : Fin N → Bool ↦ coordSwapBool sgn (w, w') ∈ B) ⊆
      (tupleTrace 𝒱 z).biUnion (fun s ↦ Finset.univ.filter (Compat s)) := by
    intro sgn hsgn
    obtain ⟨V, hV, h1, h2⟩ := (hB_def _).mp (Finset.mem_filter.mp hsgn).2
    let s : Finset (Fin (2 * N)) := Finset.univ.filter fun k : Fin (2 * N) ↦ z k ∈ V
    refine Finset.mem_biUnion.mpr ⟨s, filter_mem_tupleTrace (h𝒱ε_sub hV) z,
      Finset.mem_filter.mpr ⟨Finset.mem_univ sgn, ?_, ?_⟩⟩
    · intro i
      have hi := h1 i
      cases hsgn_i : sgn i
      · have hzi : z ⟨i.val, by omega⟩ = w i := by simp [z]
        have hnot : (⟨i.val, by omega⟩ : Fin (2 * N)) ∉ s := by
          simpa [s, hzi, coordSwapBool, hsgn_i] using hi
        simp [in1, hnot]
      · have hzi : z ⟨N + i.val, by omega⟩ = w' i := by
          have hnotlt : ¬ (N + i.val < N) := by omega
          simp [z, hnotlt]
        have hnot : (⟨N + i.val, by omega⟩ : Fin (2 * N)) ∉ s := by
          simpa [s, hzi, coordSwapBool, hsgn_i] using hi
        simp [in2, hnot]
    · refine h2.trans_eq (congrArg Nat.cast (congrArg Finset.card ?_))
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hsgn_j : sgn j
      · have hzj : z ⟨N + j.val, by omega⟩ = w' j := by
          have hnotlt : ¬ (N + j.val < N) := by omega
          simp [z, hnotlt]
        simp [coordSwapBool, hsgn_j, s, in2, hzj]
      · have hzj : z ⟨j.val, by omega⟩ = w j := by simp [z]
        simp [coordSwapBool, hsgn_j, s, in1, hzj]
  have hind_sum :
      (∑ sgn : Fin N → Bool, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn (w, w'))) =
      ((Finset.univ.filter fun sgn : Fin N → Bool ↦
        coordSwapBool sgn (w, w') ∈ B).card : ℝ) :=
    sum_indicator_one_eq_card_filter B fun sgn ↦ coordSwapBool sgn (w, w')
  rw [hind_sum]
  calc
    ((Finset.univ.filter fun sgn : Fin N → Bool ↦ coordSwapBool sgn (w, w') ∈ B).card : ℝ)
        ≤ (((tupleTrace 𝒱 z).biUnion (fun s ↦ Finset.univ.filter (Compat s))).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_swaps)
    _ ≤ ∑ s ∈ tupleTrace 𝒱 z, ((Finset.univ.filter (Compat s)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ tupleTrace 𝒱 z, (2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2)) :=
        Finset.sum_le_sum fun s _ ↦
          card_compat_swaps_le (in1 s) (in2 s) ε (Compat s) fun _ ↦ Iff.rfl
    _ = ((tupleTrace 𝒱 z).card : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2))) := by
        simp [Finset.sum_const]
    _ ≤ (M : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM z)) (by positivity)

/-- **One-sided double-sample symmetrization via coordinate swaps**: for a countable family
$\mathcal{V}$ of measurable subsets of a probability space $(\mathcal{W}, \mathbb{P})$ with
tuple trace bound $|\mathcal{V}|_z| \le M$ on all $(2N)$-tuples and $\varepsilon N \ge 8$,
$\mathbb{P}^{\otimes N}\{w : \exists V \in \mathcal{V},\; \mathbb{P}(V) > \varepsilon \text{ and }
\forall i,\; w_i \notin V\} \le 2 M \cdot 2^{-\varepsilon N / 2}$. -/
theorem one_sided_double_sample_symmetrization {𝒲 : Type*} [MeasurableSpace 𝒲]
    (P : Measure 𝒲) [IsProbabilityMeasure P] (𝒱 : Set (Set 𝒲)) (hcount : 𝒱.Countable)
    (hmeas : ∀ V ∈ 𝒱, MeasurableSet V) (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hεN : 8 ≤ ε * N)
    (M : ℕ) (hM : ∀ z : Fin (2 * N) → 𝒲, (tupleTrace 𝒱 z).card ≤ M) :
    (Measure.pi fun _ : Fin N ↦ P).real
        {w : Fin N → 𝒲 | ∃ V ∈ 𝒱, ε < P.real V ∧ ∀ i : Fin N, w i ∉ V} ≤
      2 * (M : ℝ) * (2 : ℝ) ^ (-(ε * N / 2)) := by
  classical
  let μN : Measure (Fin N → 𝒲) := Measure.pi fun _ : Fin N ↦ P
  let μ2 : Measure ((Fin N → 𝒲) × (Fin N → 𝒲)) := μN.prod μN
  let 𝒱ε : Set (Set 𝒲) := {V ∈ 𝒱 | ε < P.real V}
  let A : Set (Fin N → 𝒲) := {w : Fin N → 𝒲 | ∃ V ∈ 𝒱ε, ∀ i : Fin N, w i ∉ V}
  have hgoal_eq :
      {w : Fin N → 𝒲 | ∃ V ∈ 𝒱, ε < P.real V ∧ ∀ i : Fin N, w i ∉ V} = A := by
    ext w
    simp only [A, 𝒱ε, mem_ofPred_eq]
    exact exists_congr fun V ↦ by tauto
  rw [hgoal_eq]
  change μN.real A ≤ 2 * (M : ℝ) * (2 : ℝ) ^ (-(ε * N / 2))
  rcases le_or_gt 1 ε with hε1 | hε1
  · have hA_empty : A = ∅ := by
      ext w
      simp only [A, 𝒱ε, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro V ⟨_, hPV⟩ _
      have hPV1 : P.real V ≤ 1 := (measureReal_mono (Set.subset_univ V)).trans_eq probReal_univ
      exact absurd (hPV.trans_le hPV1) (not_lt.mpr hε1)
    rw [hA_empty, measureReal_empty]
    positivity
  have h𝒱ε_count : 𝒱ε.Countable := hcount.mono fun _ hV ↦ hV.1
  let B : Set ((Fin N → 𝒲) × (Fin N → 𝒲)) :=
    {p | ∃ V ∈ 𝒱ε, (∀ i : Fin N, p.1 i ∉ V) ∧
      ε * N / 2 ≤ ((Finset.univ.filter fun j : Fin N ↦ p.2 j ∈ V).card : ℝ)}
  have hB_eq : B = ⋃ V ∈ 𝒱ε,
      ({w : Fin N → 𝒲 | ∀ i : Fin N, w i ∉ V} ×ˢ
       {w' : Fin N → 𝒲 |
         ε * N / 2 ≤ ((Finset.univ.filter fun j : Fin N ↦ w' j ∈ V).card : ℝ)}) := by
    ext ⟨w, w'⟩
    simp only [B, mem_ofPred_eq, mem_iUnion, mem_prod, exists_prop]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    refine MeasurableSet.biUnion h𝒱ε_count fun V hV ↦ MeasurableSet.prod ?_ ?_
    · have hpi : {w : Fin N → 𝒲 | ∀ i : Fin N, w i ∉ V} = Set.pi Set.univ fun _ ↦ Vᶜ := by
        ext w; simp
      rw [hpi]
      exact MeasurableSet.univ_pi fun _ ↦ (hmeas V hV.1).compl
    · let fV : (Fin N → 𝒲) → ℝ := fun w' ↦ ∑ j : Fin N, V.indicator (fun _ ↦ (1 : ℝ)) (w' j)
      have hfV_meas : Measurable fV :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          (measurable_const.indicator (hmeas V hV.1)).comp (measurable_pi_apply j)
      have hfV_eq : {w' : Fin N → 𝒲 |
          ε * N / 2 ≤ ((Finset.univ.filter fun j : Fin N ↦ w' j ∈ V).card : ℝ)} =
          fV ⁻¹' Set.Ici (ε * N / 2) := by
        ext w'
        simp only [fV, mem_ofPred_eq, mem_preimage, mem_Ici, sum_indicator_one_eq_card_filter]
      rw [hfV_eq]
      exact measurableSet_Ici.preimage hfV_meas
  have hlower : (1 / 2 : ℝ) * μN.real A ≤ μ2.real B := by
    have hpt : ∀ w : Fin N → 𝒲,
        A.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) w ≤ μN (Prod.mk w ⁻¹' B) := by
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        obtain ⟨V, hV, hwV⟩ := hw
        have hsub : {w' : Fin N → 𝒲 |
            ε * N / 2 ≤ ∑ j : Fin N, V.indicator (fun _ ↦ (1 : ℝ)) (w' j)} ⊆
            Prod.mk w ⁻¹' B := fun w' hw' ↦
          ⟨V, hV, hwV, (sum_indicator_one_eq_card_filter V w') ▸ hw'⟩
        have hhalf := ghost_tail_half_le P (hmeas V hV.1) hε hV.2 hεN
        have hhalf_enn : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos zero_lt_two]
          simp
        have hENN : (1 / 2 : ℝ≥0∞) ≤ μN {w' : Fin N → 𝒲 |
            ε * N / 2 ≤ ∑ j : Fin N, V.indicator (fun _ ↦ (1 : ℝ)) (w' j)} := by
          rw [hhalf_enn, ← ENNReal.ofReal_toReal (measure_ne_top μN _)]
          exact ENNReal.ofReal_le_ofReal hhalf
        exact hENN.trans (measure_mono hsub)
      · rw [Set.indicator_of_notMem hw]
        exact bot_le
    have hmeas_A : MeasurableSet A := by
      have hA_eq : A = ⋃ V ∈ 𝒱ε, Set.pi Set.univ fun _ : Fin N ↦ Vᶜ := by
        ext w; simp [A]
      rw [hA_eq]
      exact MeasurableSet.biUnion h𝒱ε_count fun V hV ↦
        MeasurableSet.univ_pi fun _ ↦ (hmeas V hV.1).compl
    have hint_ENN : (1 / 2 : ℝ≥0∞) * μN A ≤ μ2 B := by
      calc
        (1 / 2 : ℝ≥0∞) * μN A = ∫⁻ w, A.indicator (fun _ ↦ (1 / 2 : ℝ≥0∞)) w ∂μN := by
          rw [lintegral_indicator hmeas_A, setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ w, μN (Prod.mk w ⁻¹' B) ∂μN := lintegral_mono hpt
        _ = μ2 B := (Measure.prod_apply hB_meas).symm
    have hreal := ENNReal.toReal_mono (measure_ne_top μ2 B) hint_ENN
    rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num] at hreal
    exact hreal
  have hupper : μ2.real B ≤ (M : ℝ) * (2 : ℝ) ^ (-(ε * N / 2)) := by
    have hswap_eq : ∀ sgn : Fin N → Bool,
        μ2.real B = ∫ p, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p) ∂μ2 := by
      intro sgn
      have hmp := measurePreserving_coordSwapBool P sgn
      have hmeas_pre : MeasurableSet (coordSwapBool sgn ⁻¹' B) := hB_meas.preimage hmp.measurable
      rw [← hmp.measureReal_preimage hB_meas.nullMeasurableSet,
        ← integral_indicator_one hmeas_pre]
      rfl
    have hint_swap : ∀ sgn : Fin N → Bool,
        Integrable (fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p)) μ2 := fun sgn ↦
      (integrable_const (1 : ℝ)).indicator
        (hB_meas.preimage (measurePreserving_coordSwapBool P sgn).measurable)
    have hsum_eq : (2 : ℝ) ^ N * μ2.real B =
        ∫ p, (∑ sgn : Fin N → Bool, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p)) ∂μ2 := by
      have hconst : (2 : ℝ) ^ N * μ2.real B =
          ∑ sgn : Fin N → Bool, ∫ p, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p) ∂μ2 := by
        rw [Finset.sum_congr rfl fun sgn _ ↦ (hswap_eq sgn).symm]
        simp [Finset.sum_const, Finset.card_univ]
      rw [hconst]
      exact (integral_finsetSum Finset.univ fun sgn _ ↦ hint_swap sgn).symm
    have hpt_upper : ∀ p : (Fin N → 𝒲) × (Fin N → 𝒲),
        (∑ sgn : Fin N → Bool, B.indicator (fun _ ↦ (1 : ℝ)) (coordSwapBool sgn p)) ≤
          (M : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2))) :=
      sum_indicator_coordSwapBool_le 𝒱 𝒱ε (fun _ hV ↦ hV.1) hM B fun _ ↦ by
        convert Iff.rfl
    have hint_le : (2 : ℝ) ^ N * μ2.real B ≤
        (M : ℝ) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(ε * N / 2))) := by
      rw [hsum_eq]
      refine (integral_mono (integrable_finsetSum Finset.univ fun sgn _ ↦ hint_swap sgn)
        (integrable_const _) hpt_upper).trans_eq ?_
      simp [probReal_univ]
    have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    nlinarith
  linarith

/-! ### 4. Planar Halfspace Shattering Separation -/

/-- On $\mathbb{R}^2$, `openHalfspaces 2` shatters the two-point set $\{(1, 0), (0, 1)\}$. -/
theorem shattersSet_openHalfspaces_fin2 :
    ShattersSet (openHalfspaces 2) ({(![1, 0] : Fin 2 → ℝ), ![0, 1]} : Set (Fin 2 → ℝ)) := by
  have hrange : ({(![1, 0] : Fin 2 → ℝ), ![0, 1]} : Set (Fin 2 → ℝ)) =
      Set.range fun i : Fin 2 ↦ Pi.single i (1 : ℝ) := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two]
    have h0 : Pi.single (0 : Fin 2) (1 : ℝ) = ![1, 0] := by
      ext i
      fin_cases i <;> simp
    have h1 : Pi.single (1 : Fin 2) (1 : ℝ) = ![0, 1] := by
      ext i
      fin_cases i <;> simp
    rw [h0, h1]
    tauto
  rw [hrange]
  exact shattersSet_openHalfspaces_range_single 2

/-- On $\mathbb{R}^2$, `openHalfspaces 2` shatters no $3$-element subset. -/
theorem not_shattersSet_openHalfspaces_fin2_card_three (S : Finset (Fin 2 → ℝ))
    (hS : S.card = 3) :
    ¬ ShattersSet (openHalfspaces 2) (S : Set (Fin 2 → ℝ)) :=
  hasVCDimLe_iff.mp (hasVCDimLe_openHalfspaces 2) S hS

end ProbabilityTheory
