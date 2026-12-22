module

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Topological Exactness, Rényi–Parry $\beta$-Transformations, and Parry Invariant Measures

Topological exactness, mixing, and transitivity on subsets, branch partitions, cylinders, Markov
refinements, Walters's covering theorem, and Parry's $BV([0, 1))$ invariant probability measure.

## Main declarations
- `IsTopologicallyExact`, `IsTopologicallyExactOn`, `IsTopologicallyMixingOn`,
  `IsTopologicallyTransitiveOn`, `Homeomorph.isTopologicallyExactOn_iff`,
  `not_isTopologicallyTransitiveOn_id_Ico`, `not_isTopologicallyMixingOn_id_Ico`,
  `exists_not_isTopologicallyTransitiveOn`, `exists_not_isTopologicallyMixingOn`.
- `betaMap`, `betaBranch`, `upperBetaMap`, `upperBetaOrbit`, `IsBetaNumber`, `betaCylinder`,
  `exists_finite_markov_refinement_of_isBetaNumber`, `isTopologicallyExactOn_betaMap`.
- `unnormParryDensity`, `parryNormConst`, `parryDensity`, `parryMeasure`,
  `measurePreserving_betaMap_parryMeasure`.

## References

* Émilie Charlier, Célia Cisternino, *Expansions in Cantor real bases*, arXiv:2102.07722 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section
namespace Dynamics
section TopologicalExactness
open Set
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Every nonempty open set maps onto $X$ under some iterate $T^{[n]}$. -/
def IsTopologicallyExact (T : X → X) : Prop := ∀ U, IsOpen U → U.Nonempty → ∃ n, T^[n] '' U = univ

lemma isTopologicallyExact_def (T : X → X) :
    IsTopologicallyExact T = ∀ U, IsOpen U → U.Nonempty → ∃ n, T^[n] '' U = univ := rfl

@[simp, grind =] lemma isTopologicallyExact_iff {T : X → X} :
    IsTopologicallyExact T ↔ ∀ U, IsOpen U → U.Nonempty → ∃ n, T^[n] '' U = univ := .rfl

/-- A topologically exact map on a $T_0$ space is surjective. -/
lemma IsTopologicallyExact.surjective [T0Space X] {T : X → X} (h : IsTopologicallyExact T) :
    Function.Surjective T := fun y ↦ by
  by_contra hy; obtain ⟨U, hU, hx⟩ := not_inseparable_iff_exists_open.mp fun s ↦ hy ⟨y, s.eq.symm⟩
  obtain ⟨_ | n, hn⟩ := h U hU (hx.elim (fun h1 ↦ ⟨y, h1.1⟩) fun h2 ↦ ⟨T y, h2.1⟩)
  · simp only [Function.iterate_zero, image_id] at hn; simp [hn] at hx
  · rw [Function.iterate_succ', image_comp] at hn
    obtain ⟨x, _, e⟩ := hn.symm.subset (mem_univ y); exact hy ⟨x, e⟩

/-- Nonempty relatively open subsets $U \subseteq s$ satisfy $s \subseteq T^{[n]}(U)$. -/
def IsTopologicallyExactOn (T : X → X) (s : Set X) : Prop :=
  ∀ U, (∃ V, IsOpen V ∧ V ∩ s = U) → U.Nonempty → ∃ n, s ⊆ T^[n] '' U

lemma isTopologicallyExactOn_def (T : X → X) (s : Set X) : IsTopologicallyExactOn T s =
    ∀ U, (∃ V, IsOpen V ∧ V ∩ s = U) → U.Nonempty → ∃ n, s ⊆ T^[n] '' U := rfl

@[simp, grind =] lemma isTopologicallyExactOn_iff {T : X → X} {s : Set X} :
    IsTopologicallyExactOn T s ↔
      ∀ U, (∃ V, IsOpen V ∧ V ∩ s = U) → U.Nonempty → ∃ n, s ⊆ T^[n] '' U := .rfl

/-- Ambient-open characterization of `IsTopologicallyExactOn`. -/
lemma isTopologicallyExactOn_iff_forall_isOpen {T : X → X} {s : Set X} :
    IsTopologicallyExactOn T s ↔ ∀ V, IsOpen V → (V ∩ s).Nonempty → ∃ n, s ⊆ T^[n] '' (V ∩ s) :=
  ⟨fun h V hV ↦ h (V ∩ s) ⟨V, hV, rfl⟩, fun h _ ⟨V, hV, hVs⟩ hne ↦ hVs ▸ h V hV (hVs.symm ▸ hne)⟩

@[grind =] lemma isTopologicallyExactOn_univ_iff {T : X → X} :
    IsTopologicallyExactOn T univ ↔ IsTopologicallyExact T := by
  rw [isTopologicallyExactOn_iff_forall_isOpen]; simp [univ_subset_iff]

lemma IsTopologicallyExactOn.exists_image_iterate_eq {T : X → X} {s : Set X}
    (h : IsTopologicallyExactOn T s) (hinv : MapsTo T s s) {U : Set X}
    (hU : ∃ V, IsOpen V ∧ V ∩ s = U) (hne : U.Nonempty) : ∃ n, T^[n] '' U = s :=
  let ⟨_, hV, hVs⟩ := hU; let ⟨n, hn⟩ := h U ⟨_, hV, hVs⟩ hne
  ⟨n, ((hinv.iterate n).mono (hVs ▸ inter_subset_right) .rfl).image_subset.antisymm hn⟩

lemma isTopologicallyExactOn_of_exists_image_iterate_eq {T : X → X} {s : Set X}
    (h : ∀ U, (∃ V, IsOpen V ∧ V ∩ s = U) → U.Nonempty → ∃ n, T^[n] '' U = s) :
    IsTopologicallyExactOn T s := fun U hU hne ↦ let ⟨n, hn⟩ := h U hU hne; ⟨n, hn.symm.subset⟩

/-- Under `MapsTo T s s`, `IsTopologicallyExactOn` is equivalent to `T^[n] '' U = s`. -/
lemma isTopologicallyExactOn_iff_exists_image_iterate_eq {T : X → X} {s : Set X}
    (hinv : MapsTo T s s) : IsTopologicallyExactOn T s ↔
      ∀ U, (∃ V, IsOpen V ∧ V ∩ s = U) → U.Nonempty → ∃ n, T^[n] '' U = s :=
  ⟨fun h _ ↦ h.exists_image_iterate_eq hinv, isTopologicallyExactOn_of_exists_image_iterate_eq⟩

lemma IsTopologicallyExactOn.eventually_subset_image_iterate {T : X → X} {s : Set X}
    (h : IsTopologicallyExactOn T s) (hsurj : s ⊆ T '' s) {U : Set X}
    (hU : ∃ V, IsOpen V ∧ V ∩ s = U) (hne : U.Nonempty) : ∃ n₀, ∀ n ≥ n₀, s ⊆ T^[n] '' U := by
  have hit : ∀ k, s ⊆ T^[k] '' s := fun k ↦ Nat.recOn k (by simp) fun k ih ↦ by
    rw [Function.iterate_succ', image_comp]; exact hsurj.trans (image_mono ih)
  obtain ⟨n₀, hn₀⟩ := h U hU hne; refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [(Nat.sub_add_cancel hn).symm, Function.iterate_add, image_comp]
  exact (hit (n - n₀)).trans (image_mono hn₀)

/-- Under `T '' s = s`, exact equality `T^[n] '' U = s` persists for all $n \ge n_0$. -/
lemma IsTopologicallyExactOn.eventually_image_iterate_eq {T : X → X} {s : Set X}
    (h : IsTopologicallyExactOn T s) (hinv : T '' s = s) {U : Set X}
    (hU : ∃ V, IsOpen V ∧ V ∩ s = U) (hne : U.Nonempty) : ∃ n₀, ∀ n ≥ n₀, T^[n] '' U = s := by
  have hm : MapsTo T s s := fun x hx ↦ hinv ▸ ⟨x, hx, rfl⟩; obtain ⟨V, hV, rfl⟩ := hU
  obtain ⟨n₀, hn₀⟩ := h.eventually_subset_image_iterate hinv.symm.subset ⟨V, hV, rfl⟩ hne
  exact ⟨n₀, fun n hn ↦ ((hm.iterate n).mono inter_subset_right .rfl).image_subset.antisymm
    (hn₀ n hn)⟩

/-- Subset-relative topological mixing of $T$ on $s \subseteq X$. -/
def IsTopologicallyMixingOn (T : X → X) (s : Set X) : Prop := ∀ U V, IsOpen U → IsOpen V →
  (U ∩ s).Nonempty → (V ∩ s).Nonempty → ∃ N, ∀ n ≥ N, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty

lemma isTopologicallyMixingOn_def (T : X → X) (s : Set X) : IsTopologicallyMixingOn T s =
    ∀ U V, IsOpen U → IsOpen V → (U ∩ s).Nonempty → (V ∩ s).Nonempty →
      ∃ N, ∀ n ≥ N, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty := rfl

@[simp, grind =] lemma isTopologicallyMixingOn_iff {T : X → X} {s : Set X} :
    IsTopologicallyMixingOn T s ↔ ∀ U V, IsOpen U → IsOpen V → (U ∩ s).Nonempty →
      (V ∩ s).Nonempty → ∃ N, ∀ n ≥ N, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty := .rfl

@[grind =] lemma isTopologicallyMixingOn_univ_iff {T : X → X} :
    IsTopologicallyMixingOn T univ ↔ IsTopologicallyMixing T := by
  simp only [isTopologicallyMixingOn_iff, isTopologicallyMixing_iff, inter_univ]
  exact ⟨fun h U V hU hUne hV ↦ h U V hU hV hUne, fun h U V hU hV hUne ↦ h U V hU hUne hV⟩

/-- Subset-relative topological transitivity of $T$ on $s \subseteq X$. -/
def IsTopologicallyTransitiveOn (T : X → X) (s : Set X) : Prop := ∀ U V, IsOpen U → IsOpen V →
  (U ∩ s).Nonempty → (V ∩ s).Nonempty → ∃ n, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty

lemma isTopologicallyTransitiveOn_def (T : X → X) (s : Set X) : IsTopologicallyTransitiveOn T s =
    ∀ U V, IsOpen U → IsOpen V → (U ∩ s).Nonempty → (V ∩ s).Nonempty →
      ∃ n, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty := rfl

@[simp, grind =] lemma isTopologicallyTransitiveOn_iff {T : X → X} {s : Set X} :
    IsTopologicallyTransitiveOn T s ↔ ∀ U V, IsOpen U → IsOpen V → (U ∩ s).Nonempty →
      (V ∩ s).Nonempty → ∃ n, (T^[n] '' (U ∩ s) ∩ (V ∩ s)).Nonempty := .rfl

@[grind =] lemma isTopologicallyTransitiveOn_univ_iff {T : X → X} :
    IsTopologicallyTransitiveOn T univ ↔ IsTopologicallyTransitive T := by
  simp only [isTopologicallyTransitiveOn_iff, isTopologicallyTransitive_iff, inter_univ]
  exact ⟨fun h U V hU hUne hV ↦ h U V hU hV hUne, fun h U V hU hV hUne ↦ h U V hU hUne hV⟩

lemma IsTopologicallyMixingOn.isTopologicallyTransitiveOn {T : X → X} {s : Set X}
    (h : IsTopologicallyMixingOn T s) : IsTopologicallyTransitiveOn T s :=
  fun U V hU hV hu hv ↦ let ⟨N, hN⟩ := h U V hU hV hu hv; ⟨N, hN N le_rfl⟩

/-- Under `s ⊆ T '' s`, topological exactness on $s$ implies topological mixing on $s$. -/
lemma IsTopologicallyExactOn.isTopologicallyMixingOn {T : X → X} {s : Set X}
    (h : IsTopologicallyExactOn T s) (hsurj : s ⊆ T '' s) : IsTopologicallyMixingOn T s :=
  fun U _ hU _ hu ⟨v, hvV, hvs⟩ ↦
    let ⟨N, hN⟩ := h.eventually_subset_image_iterate hsurj ⟨U, hU, rfl⟩ hu
    ⟨N, fun n hn ↦ ⟨v, hN n hn hvs, hvV, hvs⟩⟩

lemma IsTopologicallyExactOn.isTopologicallyTransitiveOn {T : X → X} {s : Set X}
    (h : IsTopologicallyExactOn T s) (hsurj : s ⊆ T '' s) : IsTopologicallyTransitiveOn T s :=
  (h.isTopologicallyMixingOn hsurj).isTopologicallyTransitiveOn

/-- Global topological exactness implies global topological mixing. -/
lemma IsTopologicallyExact.isTopologicallyMixing {T : X → X} (h : IsTopologicallyExact T) :
    IsTopologicallyMixing T := fun U V hU ⟨u, hu⟩ hV hVne ↦ by
  by_cases hVu : V = univ; · exact ⟨0, fun n _ ↦ ⟨T^[n] u, ⟨u, hu, rfl⟩, hVu ▸ mem_univ _⟩⟩
  obtain ⟨_ | k, hk⟩ := h V hV hVne; · exact (hVu (by simpa using hk)).elim
  rw [Function.iterate_succ', image_comp] at hk
  exact isTopologicallyMixingOn_univ_iff.mp ((isTopologicallyExactOn_univ_iff.mpr
    h).isTopologicallyMixingOn (hk.symm.subset.trans (image_mono (subset_univ _))))
    U V hU ⟨u, hu⟩ hV hVne

lemma IsTopologicallyExact.isTopologicallyTransitive {T : X → X} (h : IsTopologicallyExact T) :
    IsTopologicallyTransitive T := h.isTopologicallyMixing.isTopologicallyTransitive

private lemma homeomorph_isTopologicallyExactOn_image (e : X ≃ₜ Y) {T : X → X} {S : Y → Y}
    {s : Set X} (hinv : MapsTo T s s) (hconj : ∀ x ∈ s, e (T x) = S (e x))
    (h : IsTopologicallyExactOn T s) : IsTopologicallyExactOn S (e '' s) := by
  have hit : ∀ n x, x ∈ s → e (T^[n] x) = S^[n] (e x) := fun n ↦ Nat.recOn n (fun _ _ ↦ rfl)
    fun n ih x hx ↦ by rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      hconj _ ((hinv.iterate n) hx), ih x hx]
  rw [isTopologicallyExactOn_iff_forall_isOpen] at h ⊢; rintro V hV ⟨_, hyV, x, hxs, rfl⟩
  obtain ⟨n, hn⟩ := h (e ⁻¹' V) (hV.preimage e.continuous) ⟨x, hyV, hxs⟩
  exact ⟨n, fun _ ⟨z, hzs, e'⟩ ↦ let ⟨w, ⟨hwV, hws⟩, hwz⟩ := hn hzs
    e' ▸ ⟨e w, ⟨hwV, w, hws, rfl⟩, by rw [← hit n w hws, hwz]⟩⟩

/-- Topological exactness on subsets is preserved by homeomorphism conjugacy under `MapsTo`. -/
lemma _root_.Homeomorph.isTopologicallyExactOn_iff (e : X ≃ₜ Y) {T : X → X} {S : Y → Y} {s : Set X}
    (hinv : MapsTo T s s) (hconj : ∀ x ∈ s, e (T x) = S (e x)) :
    IsTopologicallyExactOn T s ↔ IsTopologicallyExactOn S (e '' s) :=
  ⟨homeomorph_isTopologicallyExactOn_image e hinv hconj, fun hS ↦ by
    have hT := homeomorph_isTopologicallyExactOn_image (T := S) (S := T) e.symm
      (by rintro _ ⟨x, hx, rfl⟩; exact ⟨T x, hinv hx, hconj x hx⟩)
      (by rintro _ ⟨x, hx, rfl⟩; simp [← hconj x hx]) hS
    rwa [← image_comp, e.symm_comp_self, image_id] at hT⟩

lemma not_isTopologicallyExactOn_id_Ico : ¬ IsTopologicallyExactOn (id : ℝ → ℝ) (Ico 0 1) :=
  fun h ↦ by
    obtain ⟨n, hn⟩ := h (Ioo 0 (1 / 2)) ⟨Ioo 0 (1 / 2), isOpen_Ioo, inter_eq_left.mpr fun _ hx ↦
      ⟨hx.1.le, hx.2.trans (by norm_num)⟩⟩ ⟨1 / 4, by norm_num⟩
    have hm := hn (show (3 / 4 : ℝ) ∈ Ico 0 1 by norm_num); simp at hm; linarith

lemma exists_not_isTopologicallyExactOn : ∃ (Z : Type) (_ : Nontrivial Z) (_ : TopologicalSpace Z)
    (T : Z → Z) (s : Set Z), ¬ IsTopologicallyExactOn T s :=
  ⟨ℝ, inferInstance, inferInstance, id, Ico 0 1, not_isTopologicallyExactOn_id_Ico⟩

/-- Negative witness: the identity map on $[0, 1) \subseteq \mathbb{R}$ is not topologically
transitive on $[0, 1)$. -/
theorem not_isTopologicallyTransitiveOn_id_Ico :
    ¬ IsTopologicallyTransitiveOn (id : ℝ → ℝ) (Ico 0 1) := fun h ↦ by
  obtain ⟨n, x, ⟨y, ⟨hyU, _⟩, rfl⟩, hxV, _⟩ :=
    h (Ioo 0 (1 / 2)) (Ioo (1 / 2) 1) isOpen_Ioo isOpen_Ioo
      ⟨1 / 4, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  simp only [Function.iterate_id, id_eq] at hxV
  linarith [hyU.2, hxV.1]

/-- Negative witness: the identity map on $[0, 1) \subseteq \mathbb{R}$ is not topologically
mixing on $[0, 1)$. -/
theorem not_isTopologicallyMixingOn_id_Ico :
    ¬ IsTopologicallyMixingOn (id : ℝ → ℝ) (Ico 0 1) :=
  fun h ↦ not_isTopologicallyTransitiveOn_id_Ico h.isTopologicallyTransitiveOn

/-- Non-tautology witness on a nontrivial topological space for
`Dynamics.IsTopologicallyTransitiveOn`. -/
theorem exists_not_isTopologicallyTransitiveOn :
    ∃ (Z : Type) (_ : Nontrivial Z) (_ : TopologicalSpace Z) (T : Z → Z) (s : Set Z),
      ¬ IsTopologicallyTransitiveOn T s :=
  ⟨ℝ, inferInstance, inferInstance, id, Ico 0 1, not_isTopologicallyTransitiveOn_id_Ico⟩

/-- Non-tautology witness on a nontrivial topological space for
`Dynamics.IsTopologicallyMixingOn`. -/
theorem exists_not_isTopologicallyMixingOn :
    ∃ (Z : Type) (_ : Nontrivial Z) (_ : TopologicalSpace Z) (T : Z → Z) (s : Set Z),
      ¬ IsTopologicallyMixingOn T s :=
  ⟨ℝ, inferInstance, inferInstance, id, Ico 0 1, not_isTopologicallyMixingOn_id_Ico⟩
end TopologicalExactness

section BetaMapAndBranches
open Set
private lemma cast_ceil_sub_one_add_one {t : ℝ} (ht : 0 < t) :
    ((Nat.ceil t - 1 : ℕ) : ℝ) + 1 = (Nat.ceil t : ℝ) :=
  by exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne')

private lemma cast_ceil_sub_one_lt {t : ℝ} (ht : 0 < t) : ((Nat.ceil t - 1 : ℕ) : ℝ) < t :=
  Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr ht) zero_lt_one)

private lemma pairwise_disjoint_of_lt {ι α : Type*} [LinearOrder ι] [PartialOrder α] [OrderBot α]
    {f : ι → α} (h : ∀ {i j}, i < j → Disjoint (f i) (f j)) :
    Pairwise (Function.onFun Disjoint f) := fun _ _ e ↦ (lt_or_gt_of_ne e).elim h fun g ↦ (h g).symm

/-- The Rényi–Parry $\beta$-transformation $T_\beta(x) = \mathrm{fract}(\beta x)$. -/
noncomputable def betaMap (β x : ℝ) : ℝ := Int.fract (β * x)

lemma betaMap_def (β : ℝ) : betaMap β = fun x ↦ Int.fract (β * x) := rfl

@[simp, grind =] lemma betaMap_apply (β x : ℝ) : betaMap β x = Int.fract (β * x) := rfl

lemma betaMap_zero (β : ℝ) : betaMap β 0 = 0 := by simp

lemma betaMap_mem_Ico (β x : ℝ) : betaMap β x ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma mapsTo_betaMap_Ico (β : ℝ) : MapsTo (betaMap β) (Ico 0 1) (Ico 0 1) :=
  fun x _ ↦ betaMap_mem_Ico β x

lemma measurable_betaMap (β : ℝ) : Measurable (betaMap β) := measurable_fract.comp (by fun_prop)

/-- For $\beta \ge 1$, `betaMap β` maps $[0, 1)$ surjectively onto $[0, 1)$. -/
theorem image_betaMap_Ico {β : ℝ} (hβ : 1 ≤ β) : betaMap β '' Ico 0 1 = Ico 0 1 :=
  have hβ0 : 0 < β := by linarith
  (mapsTo_betaMap_Ico β).image_subset.antisymm fun y hy ↦ ⟨y / β, ⟨div_nonneg hy.1 hβ0.le,
    (div_lt_one hβ0).mpr (hy.2.trans_le hβ)⟩,
    by rw [betaMap_apply, mul_div_cancel₀ y hβ0.ne', Int.fract_eq_self.mpr hy]⟩

/-- The $k$-th affine branch subinterval $[k / \beta, \min((k + 1) / \beta, 1))$ for $\beta > 0$. -/
noncomputable def betaBranch (β : ℝ) (k : ℕ) : Set ℝ :=
  if 0 < β then Ico ((k : ℝ) / β) (min (((k : ℝ) + 1) / β) 1) else ∅

lemma betaBranch_def (β : ℝ) (k : ℕ) :
    betaBranch β k = if 0 < β then Ico ((k : ℝ) / β) (min (((k : ℝ) + 1) / β) 1) else ∅ := rfl

lemma betaBranch_of_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    betaBranch β k = Ico ((k : ℝ) / β) (min (((k : ℝ) + 1) / β) 1) := by simp [betaBranch, hβ]

lemma betaBranch_eq_empty_of_nonpos {β : ℝ} (hβ : β ≤ 0) (k : ℕ) : betaBranch β k = ∅ := by
  simp [betaBranch, not_lt.mpr hβ]

lemma betaBranch_nonempty {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : k < Nat.ceil β) :
    (betaBranch β k).Nonempty := by rw [betaBranch_of_pos hβ, nonempty_Ico, lt_min_iff]; exact
  ⟨div_lt_div_of_pos_right (by linarith) hβ, (div_lt_one hβ).mpr (Nat.lt_ceil.mp hk)⟩

lemma betaBranch_subset_Ico (β : ℝ) (k : ℕ) : betaBranch β k ⊆ Ico 0 1 :=
  (le_or_gt β 0).elim (fun h ↦ by simp [betaBranch_eq_empty_of_nonpos h]) fun h _ hx ↦
    have hx := betaBranch_of_pos h k ▸ hx
    ⟨le_trans (by positivity) hx.1, hx.2.trans_le (min_le_right _ _)⟩

lemma betaBranch_eq_empty_of_ceil_le {β : ℝ} {k : ℕ} (hk : Nat.ceil β ≤ k) : betaBranch β k = ∅ :=
  (le_or_gt β 0).elim (fun hβ ↦ betaBranch_eq_empty_of_nonpos hβ k) fun hβ ↦ by
    rw [betaBranch_of_pos hβ, Ico_eq_empty_iff, not_lt]
    exact (min_le_right _ _).trans ((one_le_div hβ).mpr (Nat.ceil_le.mp hk))

/-- The branch intervals `betaBranch β k` are pairwise disjoint. -/
theorem pairwise_disjoint_betaBranch (β : ℝ) : Pairwise (Function.onFun Disjoint (betaBranch β)) :=
  (le_or_gt β 0).elim (fun hβ _ _ _ ↦ by simp [Function.onFun, betaBranch_eq_empty_of_nonpos hβ])
    fun hβ ↦ pairwise_disjoint_of_lt fun {j k} hjk ↦ by
      rw [betaBranch_of_pos hβ, betaBranch_of_pos hβ]; refine disjoint_left.mpr fun _ hj hk ↦ ?_
      linarith [hj.2, hk.1, (min_le_left (((j : ℝ) + 1) / β) 1).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hjk : (j : ℝ) + 1 ≤ k) hβ.le)]

/-- For $\beta > 0$, $[0, 1)$ is the union of `betaBranch β k` over $k < \lceil \beta \rceil$. -/
theorem biUnion_betaBranch {β : ℝ} (hβ : 0 < β) : (⋃ k < Nat.ceil β, betaBranch β k) = Ico 0 1 :=
  (iUnion₂_subset fun k _ ↦ betaBranch_subset_Ico β k).antisymm fun x hx ↦
    have hk_le : (⌊β * x⌋₊ : ℝ) ≤ β * x := Nat.floor_le (mul_nonneg hβ.le hx.1)
    mem_iUnion₂.mpr ⟨⌊β * x⌋₊, Nat.lt_ceil.mpr (hk_le.trans_lt (mul_lt_of_lt_one_right hβ hx.2)),
      betaBranch_of_pos hβ _ ▸ ⟨(div_le_iff₀' hβ).mpr hk_le,
        lt_min ((lt_div_iff₀' hβ).mpr (Nat.lt_floor_add_one _)) hx.2⟩⟩

/-- For $\beta > 0$, $[0, 1)$ is the union of `betaBranch β k` over `Fin (Nat.ceil β)`. -/
theorem iUnion_fin_betaBranch {β : ℝ} (hβ : 0 < β) :
    (⋃ k : Fin (Nat.ceil β), betaBranch β k) = Ico 0 1 := by
  ext x; rw [← biUnion_betaBranch hβ]; simp [Fin.exists_iff]

lemma betaMap_eq_on_betaBranch (β : ℝ) (k : ℕ) {x : ℝ} (hx : x ∈ betaBranch β k) :
    betaMap β x = β * x - (k : ℝ) := by
  have hβ : 0 < β := by by_contra h; simp [betaBranch, h] at hx
  rw [betaBranch_of_pos hβ] at hx; rw [betaMap_apply, Int.fract_eq_iff]
  exact ⟨by linarith [(div_le_iff₀' hβ).mp hx.1],
    by linarith [(lt_div_iff₀' hβ).mp (hx.2.trans_le (min_le_left _ _))], k, by push_cast; ring⟩

lemma strictMonoOn_betaMap_betaBranch {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    StrictMonoOn (betaMap β) (betaBranch β k) := fun _ hx _ hy hxy ↦ by
  rw [betaMap_eq_on_betaBranch β k hx, betaMap_eq_on_betaBranch β k hy]
  linarith [mul_lt_mul_of_pos_left hxy hβ]

lemma continuousOn_betaMap_betaBranch (β : ℝ) (k : ℕ) : ContinuousOn (betaMap β) (betaBranch β k) :=
  (Continuous.continuousOn (by fun_prop)).congr fun _ ↦ betaMap_eq_on_betaBranch β k

lemma hasDerivAt_betaMap_of_mem_interior_betaBranch (β : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ interior (betaBranch β k)) : HasDerivAt (betaMap β) β x :=
  (by simpa using ((hasDerivAt_id x).const_mul β).sub_const (k : ℝ) :
    HasDerivAt (fun y : ℝ ↦ β * y - k) β x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx)
      fun _ ↦ betaMap_eq_on_betaBranch β k)

/-- For $\beta > 0$, `betaBranch β k` maps bijectively onto $[0, \min(1, \beta - k))$. -/
theorem bijOn_betaMap_betaBranch {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    BijOn (betaMap β) (betaBranch β k) (Ico 0 (min 1 (β - (k : ℝ)))) := by
  refine ⟨fun x hx ↦ ?_, (strictMonoOn_betaMap_betaBranch hβ k).injOn, fun y hy ↦ ?_⟩
  · rw [betaMap_eq_on_betaBranch β k hx]; rw [betaBranch_of_pos hβ] at hx
    exact ⟨by linarith [(div_le_iff₀' hβ).mp hx.1],
      lt_min (by linarith [(lt_div_iff₀' hβ).mp (hx.2.trans_le (min_le_left _ _))])
        (by linarith [mul_lt_of_lt_one_right hβ (hx.2.trans_le (min_le_right _ _))])⟩
  · have hm : (y + k) / β ∈ betaBranch β k := (betaBranch_of_pos hβ k).symm ▸
      ⟨div_le_div_of_nonneg_right (by linarith [hy.1]) hβ.le,
        lt_min (div_lt_div_of_pos_right (by linarith [hy.2.trans_le (min_le_left _ _)]) hβ)
          ((div_lt_one hβ).mpr (by linarith [hy.2.trans_le (min_le_right _ _)]))⟩
    exact ⟨_, hm, by rw [betaMap_eq_on_betaBranch β k hm, mul_div_cancel₀ _ hβ.ne']; ring⟩

/-- For $\beta > 0$, `betaMap β` maps `betaBranch β k` onto $[0, \min(1, \beta - k))$. -/
theorem image_betaMap_betaBranch {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    betaMap β '' betaBranch β k = Ico 0 (min 1 (β - (k : ℝ))) :=
  (bijOn_betaMap_betaBranch hβ k).image_eq

/-- For $k + 1 \le \beta$, `betaMap β` maps `betaBranch β k` bijectively onto $[0, 1)$. -/
theorem bijOn_betaMap_betaBranch_of_add_one_le {β : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 ≤ β) :
    BijOn (betaMap β) (betaBranch β k) (Ico 0 1) := min_eq_left (by linarith : (1 : ℝ) ≤ β - k) ▸
  bijOn_betaMap_betaBranch (by linarith [Nat.cast_nonneg (α := ℝ) k]) k

/-- For $k + 1 \le \beta$, `betaMap β` maps `betaBranch β k` onto $[0, 1)$. -/
theorem image_betaMap_betaBranch_of_add_one_le {β : ℝ} {k : ℕ} (hk : (k : ℝ) + 1 ≤ β) :
    betaMap β '' betaBranch β k = Ico 0 1 := (bijOn_betaMap_betaBranch_of_add_one_le hk).image_eq

/-- For $\beta > 0$, the top branch maps onto $[0, \beta - (\lceil \beta \rceil - 1))$. -/
theorem image_betaMap_top_betaBranch {β : ℝ} (hβ : 0 < β) :
    betaMap β '' betaBranch β (Nat.ceil β - 1) = Ico 0 (β - ((Nat.ceil β - 1 : ℕ) : ℝ)) := by
  rw [image_betaMap_betaBranch hβ,
    min_eq_right (by linarith [Nat.le_ceil β, cast_ceil_sub_one_add_one hβ])]

/-- For $\beta > 0$, the top branch maps onto $[0, 1)$ iff $\beta$ is a positive natural. -/
theorem image_betaMap_top_betaBranch_eq_Ico_one_iff {β : ℝ} (hβ : 0 < β) :
    betaMap β '' betaBranch β (Nat.ceil β - 1) = Ico 0 1 ↔ ∃ m : ℕ, 1 ≤ m ∧ β = (m : ℝ) := by
  rw [image_betaMap_top_betaBranch hβ]; refine ⟨fun heq ↦ ?_, fun ⟨m, hm, hβm⟩ ↦ ?_⟩
  · have hsup := congr_arg sSup heq
    rw [csSup_Ico (by linarith [cast_ceil_sub_one_lt hβ]), csSup_Ico zero_lt_one] at hsup
    exact ⟨Nat.ceil β, Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hβ).ne',
      by linarith [cast_ceil_sub_one_add_one hβ]⟩
  · subst hβm; rw [Nat.ceil_natCast, Nat.cast_sub hm, Nat.cast_one, sub_sub_cancel]
end BetaMapAndBranches

section UpperBetaOrbitAndMarkov
open Set
/-- Upper $\beta$-transformation $T_\beta^*(y) = \beta y - \max(\lceil \beta y \rceil - 1, 0)$. -/
noncomputable def upperBetaMap (β y : ℝ) : ℝ := β * y - ((Nat.ceil (β * y) - 1 : ℕ) : ℝ)

lemma upperBetaMap_def (β : ℝ) :
    upperBetaMap β = fun y ↦ β * y - ((Nat.ceil (β * y) - 1 : ℕ) : ℝ) := rfl

@[simp, grind =] lemma upperBetaMap_apply (β y : ℝ) :
    upperBetaMap β y = β * y - ((Nat.ceil (β * y) - 1 : ℕ) : ℝ) := rfl

lemma upperBetaMap_mem_Ioc {β y : ℝ} (hβ : 0 < β) (hy : 0 < y) : upperBetaMap β y ∈ Ioc 0 1 :=
  ⟨by linarith [upperBetaMap_apply β y, cast_ceil_sub_one_lt (mul_pos hβ hy)],
    by linarith [upperBetaMap_apply β y, Nat.le_ceil (β * y),
      cast_ceil_sub_one_add_one (mul_pos hβ hy)]⟩

lemma mapsTo_upperBetaMap_Ioc {β : ℝ} (hβ : 0 < β) : MapsTo (upperBetaMap β) (Ioc 0 1) (Ioc 0 1) :=
  fun _ hy ↦ upperBetaMap_mem_Ioc hβ hy.1

lemma upperBetaMap_add_ceil_sub_one (β y : ℝ) :
    ((Nat.ceil (β * y) - 1 : ℕ) : ℝ) + upperBetaMap β y = β * y := by rw [upperBetaMap_apply]; ring

lemma upperBetaMap_eq_betaMap_of_not_int {β y : ℝ} (hby : 0 < β * y)
    (hnot : ∀ m : ℕ, β * y ≠ (m : ℝ)) : upperBetaMap β y = betaMap β y := by
  have hc : Nat.ceil (β * y) = ⌊β * y⌋₊ + 1 := le_antisymm
    (Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one (β * y)).le))
    (Nat.add_one_le_iff.mpr
      (Nat.lt_ceil.mpr (lt_of_le_of_ne (Nat.floor_le hby.le) fun h ↦ hnot ⌊β * y⌋₊ h.symm)))
  rw [upperBetaMap_apply, betaMap_apply, Int.fract, hc, Nat.add_sub_cancel, Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hby.le, by exact_mod_cast Nat.lt_floor_add_one _⟩,
    Int.cast_natCast]

/-- For $\beta > 0$ not a natural number, the top branch maps onto $[0, \mathrm{fract}(\beta))$. -/
theorem image_betaMap_top_betaBranch_of_not_nat {β : ℝ} (hβ : 0 < β) (hnot : ∀ m : ℕ, β ≠ (m : ℝ)) :
    betaMap β '' betaBranch β (Nat.ceil β - 1) = Ico 0 (Int.fract β) := by
  have heq := upperBetaMap_eq_betaMap_of_not_int (mul_pos hβ zero_lt_one) (by simpa using hnot)
  simp only [upperBetaMap_apply, betaMap_apply, mul_one] at heq
  rw [image_betaMap_top_betaBranch hβ, heq]

/-- The upper endpoint orbit $b_n = (T_\beta^*)^{[n]}(1)$ of $1$ under `upperBetaMap β`. -/
noncomputable def upperBetaOrbit (β : ℝ) (n : ℕ) : ℝ := (upperBetaMap β)^[n] 1

lemma upperBetaOrbit_def (β : ℝ) (n : ℕ) : upperBetaOrbit β n = (upperBetaMap β)^[n] 1 := rfl

@[simp, grind =] lemma upperBetaOrbit_zero (β : ℝ) : upperBetaOrbit β 0 = 1 := rfl

@[simp, grind =] lemma upperBetaOrbit_succ (β : ℝ) (n : ℕ) :
    upperBetaOrbit β (n + 1) = upperBetaMap β (upperBetaOrbit β n) :=
  Function.iterate_succ_apply' (upperBetaMap β) n 1

lemma upperBetaOrbit_mem_Ioc {β : ℝ} (hβ : 0 < β) (n : ℕ) : upperBetaOrbit β n ∈ Ioc 0 1 :=
  ((mapsTo_upperBetaMap_Ioc hβ).iterate n) ⟨zero_lt_one, le_rfl⟩

lemma upperBetaOrbit_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < upperBetaOrbit β n :=
  (upperBetaOrbit_mem_Ioc hβ n).1

lemma upperBetaOrbit_le_one {β : ℝ} (hβ : 0 < β) (n : ℕ) : upperBetaOrbit β n ≤ 1 :=
  (upperBetaOrbit_mem_Ioc hβ n).2

lemma upperBetaOrbit_one (β : ℝ) : upperBetaOrbit β 1 = β - ((Nat.ceil β - 1 : ℕ) : ℝ) := by
  simp [upperBetaOrbit_def]

lemma upperBetaOrbit_natCast {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : upperBetaOrbit (m : ℝ) n = 1 :=
  Nat.recOn n rfl fun n ih ↦ by rw [upperBetaOrbit_succ, ih, upperBetaMap_apply, mul_one,
    Nat.ceil_natCast, Nat.cast_sub hm, Nat.cast_one, sub_sub_cancel]

/-- For $k < m$, `betaMap m` maps `betaBranch m k` onto $\bigcup_{j < m} I_j(m)$. -/
theorem image_betaMap_betaBranch_natCast {m k : ℕ} (hk : k < m) :
    betaMap (m : ℝ) '' betaBranch (m : ℝ) k = ⋃ j : Fin m, betaBranch (m : ℝ) j := by
  rw [image_betaMap_betaBranch_of_add_one_le (by exact_mod_cast hk),
    ← iUnion_fin_betaBranch (β := m) (by exact_mod_cast Nat.zero_lt_of_lt hk), Nat.ceil_natCast]

/-- A real number $\beta > 1$ with finite upper orbit of $1$ under `upperBetaMap β`. -/
def IsBetaNumber (β : ℝ) : Prop := 1 < β ∧ (range (upperBetaOrbit β)).Finite

lemma isBetaNumber_def (β : ℝ) : IsBetaNumber β = (1 < β ∧ (range (upperBetaOrbit β)).Finite) := rfl

@[simp, grind =] lemma isBetaNumber_iff {β : ℝ} :
    IsBetaNumber β ↔ 1 < β ∧ (range (upperBetaOrbit β)).Finite := .rfl

/-- Every integer $m \ge 2$ is a Parry $\beta$-number. -/
lemma isBetaNumber_natCast {m : ℕ} (hm : 2 ≤ m) : IsBetaNumber (m : ℝ) :=
  ⟨by exact_mod_cast hm, (finite_singleton 1).subset fun _ ⟨n, hn⟩ ↦
    hn ▸ mem_singleton_iff.mpr (upperBetaOrbit_natCast (by omega) n)⟩

/-- The golden ratio $(1 + \sqrt{5}) / 2$ is a Parry $\beta$-number. -/
lemma isBetaNumber_goldenRatio : IsBetaNumber ((1 + Real.sqrt 5) / 2) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2; have hs5 : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
    ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
  have h1 : upperBetaMap φ 1 = φ - 1 := by
    rw [upperBetaMap_apply, mul_one, show ⌈φ⌉₊ = 2 from le_antisymm (Nat.ceil_le.mpr
      (by dsimp [φ]; linarith [hs5.2])) (Nat.lt_ceil.mpr (by dsimp [φ]; linarith [hs5.1]))]
    norm_num
  have h2 : upperBetaMap φ (φ - 1) = 1 := by rw [upperBetaMap_apply, show φ * (φ - 1) = 1 by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]]; norm_num
  have hm : ∀ n, upperBetaOrbit φ n ∈ ({1, φ - 1} : Set ℝ) := fun n ↦ Nat.recOn n (.inl rfl)
    fun n ih ↦ ih.elim (fun h ↦ .inr (by rw [upperBetaOrbit_succ, h, h1]; rfl))
      fun h ↦ .inl (by rw [upperBetaOrbit_succ, (mem_singleton_iff.mp h), h2])
  exact ⟨by linarith [show (1 : ℝ) < φ by dsimp [φ]; linarith [hs5.1]],
    ((finite_singleton _).insert _).subset fun _ ⟨n, hn⟩ ↦ hn ▸ hm n⟩

lemma exists_isBetaNumber : ∃ β : ℝ, IsBetaNumber β := ⟨_, isBetaNumber_goldenRatio⟩

lemma injective_upperBetaOrbit_three_halves : Function.Injective (upperBetaOrbit (3 / 2)) := by
  have hodd : ∀ n, ∃ m : ℤ, (2 : ℝ) ^ n * upperBetaOrbit (3 / 2) n = ((2 * m + 1 : ℤ) : ℝ) :=
    fun n ↦ Nat.recOn n ⟨0, by simp⟩ fun n ⟨m, hm⟩ ↦ by
      let d : ℕ := ⌈(3 / 2 : ℝ) * upperBetaOrbit (3 / 2) n⌉₊ - 1
      refine ⟨3 * m + 1 - (2 : ℤ) ^ n * d, ?_⟩; rw [upperBetaOrbit_succ, upperBetaMap_apply,
        show (2 : ℝ) ^ (n + 1) * ((3 / 2) * upperBetaOrbit (3 / 2) n - d) = 3 * ((2 : ℝ) ^ n *
          upperBetaOrbit (3 / 2) n) - (2 : ℝ) ^ (n + 1) * d by rw [pow_succ]; ring, hm]
      push_cast; ring
  have hne : ∀ {j k}, j < k → upperBetaOrbit (3 / 2) j ≠ upperBetaOrbit (3 / 2) k :=
    fun {j k} h e ↦ by
      obtain ⟨mj, hmj⟩ := hodd j; obtain ⟨mk, hmk⟩ := hodd k
      have hi : (2 * mk + 1 : ℤ) = (2 : ℤ) ^ (k - j) * (2 * mj + 1) := by exact_mod_cast
        (by rw [← hmk, ← hmj, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h.le, e] :
          ((2 * mk + 1 : ℤ) : ℝ) = (2 : ℝ) ^ (k - j) * ((2 * mj + 1 : ℤ) : ℝ))
      rw [show k - j = (k - j - 1) + 1 by omega, pow_succ', mul_assoc] at hi; omega
  exact fun j k e ↦ (lt_trichotomy j k).elim (fun h ↦ (hne h e).elim)
    fun h ↦ h.elim id fun h' ↦ (hne h' e.symm).elim

/-- $\beta = 3 / 2$ is not a Parry $\beta$-number. -/
lemma not_isBetaNumber_three_halves : ¬ IsBetaNumber (3 / 2) :=
  fun h ↦ (infinite_range_of_injective injective_upperBetaOrbit_three_halves) h.2

lemma exists_not_isBetaNumber : ∃ β : ℝ, 1 < β ∧ ¬ IsBetaNumber β :=
  ⟨3 / 2, by norm_num, not_isBetaNumber_three_halves⟩

private lemma image_betaMap_Ico_of_subset_betaBranch {β : ℝ} (hβ : 0 < β) {k : ℕ} {a b : ℝ}
    (hsub : Ico a b ⊆ betaBranch β k) :
    betaMap β '' Ico a b = Ico (β * a - (k : ℝ)) (β * b - (k : ℝ)) := by
  refine Subset.antisymm (fun _ ⟨x, hx, e⟩ ↦ e ▸ betaMap_eq_on_betaBranch β k (hsub hx) ▸
    ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 hβ.le],
      by linarith [mul_lt_mul_of_pos_left hx.2 hβ]⟩) fun y hy ↦ ?_
  have hm : (y + k) / β ∈ Ico a b :=
    ⟨(le_div_iff₀' hβ).mpr (by linarith [hy.1]), (div_lt_iff₀' hβ).mpr (by linarith [hy.2])⟩
  exact ⟨_, hm, by rw [betaMap_eq_on_betaBranch β k (hsub hm), mul_div_cancel₀ _ hβ.ne']; ring⟩

/-- Telescoping union of adjacent half-open intervals `[u (p + r), u (p + r + 1))`. -/
lemma biUnion_range_Ico_eq_Ico_of_monotone {α : Type*} [LinearOrder α] {u : ℕ → α} (p d : ℕ)
    (hmono : ∀ r < d, u (p + r) ≤ u (p + r + 1)) :
    (⋃ r ∈ Finset.range d, Ico (u (p + r)) (u (p + r + 1))) = Ico (u p) (u (p + d)) :=
  Nat.recOn d (by simp) (fun d ih hmono ↦ by
    rw [Finset.range_add_one, Finset.set_biUnion_insert,
      ih (fun r hr ↦ hmono r (Nat.lt_succ_of_lt hr)), union_comm]
    have hle1 : u p ≤ u (p + d) := Nat.recOn d (by simp)
      (fun s ihs hs ↦ (ihs fun r hr ↦ hs r (Nat.lt_succ_of_lt hr)).trans (hs s s.lt_succ_self))
      fun r hr ↦ hmono r (Nat.lt_succ_of_lt hr)
    simpa only [Nat.add_assoc] using Ico_union_Ico_eq_Ico hle1 (hmono d d.lt_succ_self)) hmono

private lemma exists_cutFinset_of_isBetaNumber {β : ℝ} (h : IsBetaNumber β) :
    ∃ F : Finset ℝ, (0 : ℝ) ∈ F ∧ (1 : ℝ) ∈ F ∧ (∀ k < Nat.ceil β, (k : ℝ) / β ∈ F) ∧
      ∀ x ∈ F, x ∈ Icc (0 : ℝ) 1 ∧ (x < 1 → betaMap β x ∈ F) ∧
        (0 < x → upperBetaMap β x ∈ F) := by
  classical have hβ0 : 0 < β := zero_lt_one.trans h.1
  let F : Finset ℝ := {1} ∪ (Finset.range ⌈β⌉₊).image (fun k : ℕ ↦ (k : ℝ) / β) ∪ h.2.toFinset
  have hB : ∀ k < ⌈β⌉₊, (k : ℝ) / β ∈ F := fun k hk ↦ Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
  have h0F : (0 : ℝ) ∈ F := by simpa using hB 0 (Nat.ceil_pos.mpr hβ0)
  have h1F : (1 : ℝ) ∈ F := Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))
  have horb : ∀ n, upperBetaOrbit β n ∈ F :=
    fun n ↦ Finset.mem_union_right _ (h.2.mem_toFinset.mpr ⟨n, rfl⟩)
  refine ⟨F, h0F, h1F, hB, fun x hx ↦ ?_⟩
  simp only [F, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range,
    Finite.mem_toFinset, mem_range] at hx
  rcases hx with (rfl | ⟨k, hk, rfl⟩) | ⟨n, rfl⟩
  · exact ⟨⟨zero_le_one, le_rfl⟩, fun h1 ↦ (lt_irrefl _ h1).elim,
      fun _ ↦ by simpa [upperBetaOrbit_succ] using horb 1⟩
  · refine ⟨⟨by positivity, ((div_lt_one hβ0).mpr (Nat.lt_ceil.mp hk)).le⟩,
      fun _ ↦ by simpa [betaMap_apply, mul_div_cancel₀ _ hβ0.ne', Int.fract_natCast] using h0F,
      fun hx0 ↦ ?_⟩
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hx0
    simpa [upperBetaMap_apply, mul_div_cancel₀ _ hβ0.ne', Nat.ceil_natCast, Nat.cast_sub hk1]
      using h1F
  · refine ⟨⟨(upperBetaOrbit_pos hβ0 n).le, upperBetaOrbit_le_one hβ0 n⟩, fun _ ↦ ?_,
      fun _ ↦ by simpa [upperBetaOrbit_succ] using horb (n + 1)⟩
    by_cases hi : ∃ m : ℕ, β * upperBetaOrbit β n = m
    · obtain ⟨m, hm⟩ := hi; simpa [betaMap_apply, hm, Int.fract_natCast] using h0F
    · push Not at hi; rw [← upperBetaMap_eq_betaMap_of_not_int (mul_pos hβ0
        (upperBetaOrbit_pos hβ0 n)) hi, ← upperBetaOrbit_succ]; exact horb (n + 1)

/-- Every Parry $\beta$-number admits a finite pairwise disjoint half-open Markov refinement of
`betaBranch β` partitioning $[0, 1)$. -/
theorem exists_finite_markov_refinement_of_isBetaNumber {β : ℝ} (h : IsBetaNumber β) :
    ∃ (M : ℕ) (J : Fin M → Set ℝ), 1 ≤ M ∧ (∀ i : Fin M, ∃ a b : ℝ, a < b ∧ J i = Ico a b) ∧
      Pairwise (Function.onFun Disjoint J) ∧ (⋃ i : Fin M, J i) = Ico 0 1 ∧
      (∀ i : Fin M, ∃ k < Nat.ceil β, J i ⊆ betaBranch β k) ∧
      (∀ i : Fin M, ∃ S : Finset (Fin M), betaMap β '' J i = ⋃ j ∈ S, J j) := by
  classical have hβ0 : 0 < β := zero_lt_one.trans h.1
  obtain ⟨F, h0F, h1F, hcut, hF⟩ := exists_cutFinset_of_isBetaNumber h
  have hcard : 2 ≤ F.card := Finset.one_lt_card.mpr ⟨0, h0F, 1, h1F, by norm_num⟩
  let M := F.card - 1; let e : Fin (M + 1) ≃o F := F.orderIsoOfFin (by omega)
  let u : ℕ → ℝ := fun r ↦ if hr : r < M + 1 then e ⟨r, hr⟩ else 1
  let J : Fin M → Set ℝ := fun i ↦ Ico (e i.castSucc : ℝ) (e i.succ : ℝ)
  have hu : ∀ r : Fin (M + 1), u r.val = e r := fun r ↦ by simp only [u, r.isLt, dite_true]
  have hbij : ∀ p q : Fin (M + 1), p ≤ q → Ico (e p : ℝ) (e q : ℝ) =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin M ↦ p.val ≤ j.val ∧ j.val < q.val), J j :=
          fun p q hpq ↦ by
    have hrng := biUnion_range_Ico_eq_Ico_of_monotone (u := u) p.val (q.val - p.val) fun r hr ↦ by
      simp only [u, show p.val + r < M + 1 by omega, show p.val + r + 1 < M + 1 by omega, dite_true]
      exact (e.strictMono (Nat.lt_succ_self _)).le
    rw [Nat.add_sub_of_le hpq, hu p, hu q] at hrng; rw [← hrng]; ext x
    simp only [mem_iUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, J]
    exact ⟨fun ⟨r, hr, hx⟩ ↦ let i : Fin M := ⟨p.val + r, by omega⟩; ⟨i, ⟨Nat.le_add_right _ _,
      by dsimp [i]; omega⟩, by rwa [← hu i.castSucc, ← hu i.succ]⟩, fun ⟨j, ⟨hp, _⟩, hx⟩ ↦
      ⟨j.val - p.val, by omega, by simpa [Nat.add_sub_of_le hp, ← hu j.castSucc, ← hu j.succ]
          using hx⟩⟩
  have href : ∀ i : Fin M, ∃ k < Nat.ceil β, J i ⊆ betaBranch β k := fun i ↦ by
    have hilt : (e i.castSucc : ℝ) < e i.succ := e.strictMono i.castSucc_lt_succ
    have hui : (e i.castSucc : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨(hF _ (e _).property).1.1, hilt.trans_le (hF _ (e _).property).1.2⟩
    obtain ⟨k, hk, huik⟩ := mem_iUnion₂.mp ((biUnion_betaBranch hβ0) ▸ hui)
    rw [betaBranch_of_pos hβ0] at huik; refine ⟨k, hk, fun x hx ↦
      (betaBranch_of_pos hβ0 k).symm ▸ ⟨huik.1.trans hx.1, hx.2.trans_le ?_⟩⟩
    by_contra hb; push Not at hb; have hd : ((k : ℝ) + 1) / β < 1 := by
      by_contra hg; linarith [hb.trans_le (hF _ (e _).property).1.2, min_eq_right (not_lt.mp hg)]
    rw [min_eq_left hd.le] at hb huik; let r := e.symm ⟨((k + 1 : ℕ) : ℝ) / β,
      hcut _ (Nat.lt_ceil.mpr (by exact_mod_cast (div_lt_one hβ0).mp hd))⟩
    have hr : (e r : ℝ) = ((k : ℝ) + 1) / β := by simp [r]
    exact (Fin.succ_le_castSucc_iff.mpr (e.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr
      (hr ▸ huik.2)))).not_gt (e.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr (hr.symm ▸ hb)))
  refine ⟨M, J, by omega, fun i ↦ ⟨_, _, e.strictMono i.castSucc_lt_succ, rfl⟩,
    pairwise_disjoint_of_lt fun {i j} hij ↦ disjoint_left.mpr fun _ hxi hxj ↦ by
      have hle : (e i.succ : ℝ) ≤ e j.castSucc :=
        Subtype.coe_le_coe.mpr (e.monotone (Fin.succ_le_castSucc_iff.mpr hij))
      linarith [hxi.2, hxj.1], by
      have h01 := hbij 0 (Fin.last M) (Fin.zero_le _)
      have h0 : (e 0 : ℝ) = 0 := le_antisymm ((Subtype.coe_le_coe.mpr (e.monotone (Fin.zero_le
        (e.symm ⟨0, h0F⟩)))).trans_eq (by simp)) (hF _ (e 0).property).1.1
      have hM : (e (Fin.last M) : ℝ) = 1 :=
          le_antisymm (hF _ (e _).property).1.2 ((by simp : (1 : ℝ) =
        e (e.symm ⟨1, h1F⟩)).trans_le (Subtype.coe_le_coe.mpr (e.monotone (Fin.le_last _))))
      rw [h0, hM] at h01; ext x; rw [h01]; simp [Fin.last], href, fun i ↦ ?_⟩
  obtain ⟨k, _, hsub⟩ := href i
  have hilt : (e i.castSucc : ℝ) < e i.succ := e.strictMono i.castSucc_lt_succ
  have hl : β * e i.castSucc - k ∈ F := betaMap_eq_on_betaBranch β k (hsub ⟨le_rfl, hilt⟩) ▸
    (hF _ (e _).property).2.1 (hilt.trans_le (hF _ (e _).property).1.2)
  have hr : β * e i.succ - k ∈ F := by
    have hs := (Ico_subset_Ico_iff hilt).mp (betaBranch_of_pos hβ0 k ▸ hsub)
    have hld : (e i.succ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / β := by
      push_cast; exact hs.2.trans (min_le_left _ _)
    have hc : Nat.ceil (β * e i.succ) = k + 1 := le_antisymm
      (Nat.ceil_le.mpr ((le_div_iff₀' hβ0).mp hld))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr ((div_lt_iff₀' hβ0).mp (hs.1.trans_lt hilt))))
    exact (by rw [upperBetaMap_apply, hc, Nat.add_sub_cancel] : upperBetaMap β (e i.succ) = _) ▸
      (hF _ (e _).property).2.2 (lt_of_le_of_lt (hF _ (e _).property).1.1 hilt)
  let pl := e.symm ⟨_, hl⟩; let pr := e.symm ⟨_, hr⟩
  refine ⟨Finset.univ.filter (fun j : Fin M ↦ pl.val ≤ j.val ∧ j.val < pr.val), ?_⟩
  simpa [pl, pr] using (image_betaMap_Ico_of_subset_betaBranch hβ0 hsub).trans (by
    simpa [pl, pr] using hbij pl pr (e.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
      (by linarith [mul_lt_mul_of_pos_left hilt hβ0]))).le)
end UpperBetaOrbitAndMarkov

section CylindersAndExactness
open Set
/-- Rank-$n$ cylinder $C_n(w) \subseteq [0, 1)$ of `betaMap β` for a word $w$. -/
noncomputable def betaCylinder (β : ℝ) (n : ℕ) (w : Fin n → ℕ) : Set ℝ :=
  {x | x ∈ Ico 0 1 ∧ ∀ i, (betaMap β)^[i.val] x ∈ betaBranch β (w i)}

lemma betaCylinder_def (β : ℝ) (n : ℕ) (w : Fin n → ℕ) : betaCylinder β n w =
    {x | x ∈ Ico 0 1 ∧ ∀ i, (betaMap β)^[i.val] x ∈ betaBranch β (w i)} := rfl

@[simp, grind =] lemma mem_betaCylinder_iff {β : ℝ} {n : ℕ} {w : Fin n → ℕ} {x : ℝ} :
    x ∈ betaCylinder β n w ↔ x ∈ Ico 0 1 ∧ ∀ i, (betaMap β)^[i.val] x ∈ betaBranch β (w i) := .rfl

lemma betaCylinder_zero (β : ℝ) (w : Fin 0 → ℕ) : betaCylinder β 0 w = Ico 0 1 := by ext x; simp

lemma betaCylinder_subset_Ico (β : ℝ) (n : ℕ) (w : Fin n → ℕ) :
    betaCylinder β n w ⊆ Ico 0 1 := fun _ hx ↦ hx.1

/-- Distinct words of length $n$ define disjoint rank-$n$ cylinders `betaCylinder β n`. -/
theorem pairwise_disjoint_betaCylinder (β : ℝ) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (betaCylinder β n)) := fun _ _ hw ↦
  let ⟨i, hi⟩ := Function.ne_iff.mp hw; disjoint_left.mpr fun _ hx₁ hx₂ ↦
    disjoint_left.mp (pairwise_disjoint_betaBranch β hi) (hx₁.2 i) (hx₂.2 i)

/-- For $\beta > 0$ and $n \in \mathbb{N}$, `betaCylinder β n w` partitions $[0, 1)$. -/
theorem iUnion_betaCylinder {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (⋃ w : Fin n → ℕ, betaCylinder β n w) = Ico 0 1 :=
  (iUnion_subset fun w ↦ betaCylinder_subset_Ico β n w).antisymm fun x hx ↦
    mem_iUnion.mpr ⟨fun i ↦ ⌊β * (betaMap β)^[i.val] x⌋₊, hx, fun i ↦
      have hm : (betaMap β)^[i.val] x ∈ Ico 0 1 := ((mapsTo_betaMap_Ico β).iterate i.val) hx
      betaBranch_of_pos hβ _ ▸ ⟨(div_le_iff₀' hβ).mpr (Nat.floor_le (mul_nonneg hβ.le hm.1)),
        lt_min ((lt_div_iff₀' hβ).mpr (Nat.lt_floor_add_one _)) hm.2⟩⟩

private lemma inter_Ico_zero_betaBranch_self {β y : ℝ} (hβ : 0 < β) (hy : y ∈ Ioc 0 1) :
    Ico 0 y ∩ betaBranch β (⌈β * y⌉₊ - 1) = Ico (((⌈β * y⌉₊ - 1 : ℕ) : ℝ) / β) y := by
  have hle : y ≤ min ((((⌈β * y⌉₊ - 1 : ℕ) : ℝ) + 1) / β) 1 := le_min ((le_div_iff₀' hβ).mpr
    (by linarith [Nat.le_ceil (β * y), cast_ceil_sub_one_add_one (mul_pos hβ hy.1)])) hy.2
  ext z; simp only [mem_inter_iff, betaBranch_of_pos hβ, mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, h1.2⟩,
    fun hz ↦ ⟨⟨le_trans (by positivity) hz.1, hz.2⟩, ⟨hz.1, hz.2.trans_le hle⟩⟩⟩

private lemma bijOn_pow_mul_sub_Ico {β : ℝ} (hβ : 0 < β) (n : ℕ) (a L : ℝ) :
    BijOn (fun x ↦ β ^ n * (x - a)) (Ico a (a + L / β ^ n)) (Ico 0 L) :=
  have hbn : 0 < β ^ n := pow_pos hβ n
  ⟨fun _ ⟨h1, h2⟩ ↦ ⟨mul_nonneg hbn.le (sub_nonneg.mpr h1), (lt_div_iff₀' hbn).mp (by linarith)⟩,
   fun _ _ _ _ h ↦ by linarith [mul_left_cancel₀ hbn.ne' h], fun z ⟨h1, h2⟩ ↦ ⟨a + z / β ^ n,
    ⟨by linarith [div_nonneg h1 hbn.le], by linarith [div_lt_div_of_pos_right h2 hbn]⟩,
    by dsimp; rw [add_sub_cancel_left, mul_div_cancel₀ _ hbn.ne']⟩⟩

/-- For $\beta > 0$, every nonempty `betaCylinder β n w` equals $[a, a + b_m / \beta^n)$ for some
$a \in [0, 1)$ and $m \le n$, with `(betaMap β)^[n]` mapping bijectively onto $[0, b_m)$. -/
theorem exists_Ico_eq_betaCylinder_of_nonempty {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ)
    (hne : (betaCylinder β n w).Nonempty) : ∃ a ∈ Ico (0 : ℝ) 1, ∃ m ≤ n,
      betaCylinder β n w = Ico a (a + upperBetaOrbit β m / β ^ n) ∧
      (∀ x ∈ betaCylinder β n w, (betaMap β)^[n] x = β ^ n * (x - a)) ∧
      BijOn ((betaMap β)^[n]) (betaCylinder β n w) (Ico 0 (upperBetaOrbit β m)) := by
  induction n with
  | zero => exact ⟨0, ⟨le_rfl, zero_lt_one⟩, 0, le_rfl, by simp [betaCylinder_zero],
      fun _ _ ↦ by simp, by simpa [betaCylinder_zero] using bijOn_id (Ico (0 : ℝ) 1)⟩
  | succ n ih =>
    let w' : Fin n → ℕ := fun i ↦ w i.castSucc; let k : ℕ := w (Fin.last n)
    have hsp (x) : x ∈ betaCylinder β (n + 1) w ↔
        x ∈ betaCylinder β n w' ∧ (betaMap β)^[n] x ∈ betaBranch β k := by
      simp [Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, and_assoc, w', k]
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨a, ha, m, hmn, hC', haff', hbij'⟩ := ih w' ⟨x₀, ((hsp x₀).mp hx₀).1⟩
    have hbm : upperBetaOrbit β m ∈ Ioc 0 1 := upperBetaOrbit_mem_Ioc hβ m
    have hbn : 0 < β ^ n := pow_pos hβ n; let d : ℕ := ⌈β * upperBetaOrbit β m⌉₊ - 1
    have hkd : k ≤ d := by
      by_contra hgt; have hx₀' := (hsp x₀).mp hx₀
      have hp := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hβ hbm.1)).ne'
      linarith [(hbij'.mapsTo hx₀'.1).2, (betaBranch_of_pos hβ k ▸ hx₀'.2).1,
        (le_div_iff₀' hβ).mpr (Nat.ceil_le.mp (by omega : ⌈β * upperBetaOrbit β m⌉₊ ≤ k))]
    let a' : ℝ := a + k / β ^ (n + 1)
    have hstep {v} (hi : Ico 0 (upperBetaOrbit β m) ∩ betaBranch β k = Ico ((k : ℝ) / β) v) :
        betaCylinder β (n + 1) w = Ico a' (a + v / β ^ n) := ext fun x ↦ by
      have hm (u z) : β ^ n * (x - a) ∈ Ico u z ↔ x ∈ Ico (a + u / β ^ n) (a + z / β ^ n) :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith [(div_le_iff₀' hbn).mpr h1],
          by linarith [(lt_div_iff₀' hbn).mpr h2]⟩, fun ⟨h1, h2⟩ ↦
          ⟨(div_le_iff₀' hbn).mp (by linarith), (lt_div_iff₀' hbn).mp (by linarith)⟩⟩
      rw [hsp, show a' = a + ((k : ℝ) / β) / β ^ n by dsimp [a']; rw [div_div, ← pow_succ'],
        ← hm, ← hi, mem_inter_iff]
      refine ⟨fun ⟨hxC, hxB⟩ ↦ haff' x hxC ▸ ⟨hbij'.mapsTo hxC, hxB⟩, fun ⟨hz0, hzB⟩ ↦ ?_⟩
      have hxC : x ∈ betaCylinder β n w' := by simpa [hC'] using (hm 0 _).mp hz0
      exact haff' x hxC ▸ ⟨hxC, hzB⟩
    obtain ⟨m', hm', hsub⟩ : ∃ m' ≤ n + 1,
        betaCylinder β (n + 1) w = Ico a' (a' + upperBetaOrbit β m' / β ^ (n + 1)) := by
      rcases hkd.lt_or_eq with hlt | hkeq
      · have hd : ((k : ℝ) + 1) / β < upperBetaOrbit β m :=
          (div_lt_iff₀' hβ).mpr (by exact_mod_cast Nat.lt_ceil.mp (by omega : k + 1 < _))
        refine ⟨0, Nat.zero_le _, ?_⟩; rw [hstep (ext fun z ↦ by
          rw [mem_inter_iff, betaBranch_of_pos hβ, min_eq_left (hd.trans_le hbm.2).le]
          exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨⟨le_trans (by positivity) hz.1, hz.2.trans hd⟩, hz⟩⟩),
          upperBetaOrbit_zero]; dsimp [a']; rw [div_div, ← pow_succ']; ring_nf
      · refine ⟨m + 1, Nat.succ_le_succ hmn, ?_⟩
        rw [hstep (by simpa only [hkeq] using inter_Ico_zero_betaBranch_self hβ hbm),
          upperBetaOrbit_succ]; congr 1; dsimp [a', d] at hkeq ⊢
        rw [add_assoc, ← add_div, hkeq, ← upperBetaMap_apply, upperBetaMap_add_ceil_sub_one,
          pow_succ', mul_div_mul_left _ _ hβ.ne']
    have haff (x) (hx : x ∈ betaCylinder β (n + 1) w) :
        (betaMap β)^[n + 1] x = β ^ (n + 1) * (x - a') := by
      rw [Function.iterate_succ_apply', betaMap_eq_on_betaBranch β k ((hsp x).mp hx).2,
        haff' x ((hsp x).mp hx).1, pow_succ']; dsimp [a']
      field_simp [(pow_pos hβ (n + 1)).ne']; ring
    exact ⟨a', ⟨add_nonneg ha.1 (by positivity), (hsub ▸ hx₀).1.trans_lt
      (betaCylinder_subset_Ico β (n + 1) w hx₀).2⟩, m', hm', hsub, haff,
      (hsub.symm ▸ bijOn_pow_mul_sub_Ico hβ (n + 1) a' _).congr fun x hx ↦ (haff x hx).symm⟩

/-- For $\beta > 0$, every cylinder `betaCylinder β n w` has diameter at most $(1 / \beta)^n$. -/
theorem diam_betaCylinder_le {β : ℝ} (hβ : 0 < β) (n : ℕ) (w : Fin n → ℕ) :
    Metric.diam (betaCylinder β n w) ≤ (1 / β) ^ n :=
  (betaCylinder β n w).eq_empty_or_nonempty.elim
    (fun e ↦ by rw [e, Metric.diam_empty]; positivity) fun hne ↦ by
    obtain ⟨a, _, m, _, hC, _, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ n w hne
    have hl : upperBetaOrbit β m / β ^ n ≤ (1 / β) ^ n :=
      one_div_pow β n ▸ div_le_div_of_nonneg_right (upperBetaOrbit_le_one hβ m) (by positivity)
    exact ((Metric.diam_mono (hC ▸ fun _ hx ↦ ⟨hx.1, hx.2.le.trans (by linarith)⟩ :
      _ ⊆ Icc a (a + (1 / β) ^ n)) (Metric.isBounded_Icc _ _)).trans_eq
      (Real.diam_Icc (by linarith [show (0 : ℝ) ≤ (1 / β) ^ n by positivity]))).trans_eq (by ring)

/-- Every open $(u, v) \subseteq [0, 1]$ contains a nonempty cylinder of rank $n \ge N_0$. -/
theorem exists_betaCylinder_subset_Ioo {β : ℝ} (hβ : 1 < β) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (N₀ : ℕ) : ∃ (n : ℕ) (w : Fin n → ℕ), N₀ ≤ n ∧
      (betaCylinder β n w).Nonempty ∧ betaCylinder β n w ⊆ Ioo u v := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; let c : ℝ := (u + v) / 2; let r : ℝ := (v - u) / 4
  obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop'.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity) ((div_lt_one hβ0).mpr hβ))) (Iio r) (Iio_mem_nhds (by dsimp [r]; linarith))
  let n : ℕ := max N₀ N₁; have hp : (1 / β) ^ n < r := hN₁ n (le_max_right N₀ N₁)
  have hc : c ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  obtain ⟨w, hcw⟩ := mem_iUnion.mp ((iUnion_betaCylinder hβ0 n) ▸ hc)
  obtain ⟨a, _, m, _, hC, _, _⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ0 n w ⟨c, hcw⟩
  refine ⟨n, w, le_max_left N₀ N₁, ⟨c, hcw⟩, fun x hx ↦ ?_⟩; rw [hC] at hcw hx
  have hl : upperBetaOrbit β m / β ^ n ≤ (1 / β) ^ n :=
    one_div_pow β n ▸ div_le_div_of_nonneg_right (upperBetaOrbit_le_one hβ0 m) (by positivity)
  dsimp [c, r] at hcw hp; exact ⟨by linarith [hcw.2, hx.1], by linarith [hcw.1, hx.2]⟩

private lemma exists_inv_lt_upperBetaMap_iterate {β y : ℝ} (hβ : 1 < β) (hy : y ∈ Ioc 0 1) :
    ∃ j : ℕ, 1 / β < (upperBetaMap β)^[j] y := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; by_contra hall; push Not at hall
  have hp : ∀ j, (upperBetaMap β)^[j] y = β ^ j * y := fun j ↦ Nat.recOn j (by simp) fun j ih ↦ by
    have hc : ⌈β * (upperBetaMap β)^[j] y⌉₊ = 1 :=
      le_antisymm (Nat.ceil_le.mpr (by simpa using (le_div_iff₀' hβ0).mp (hall j)))
        (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr
          (mul_pos hβ0 (((mapsTo_upperBetaMap_Ioc hβ0).iterate j) hy).1)).ne')
    rw [Function.iterate_succ_apply', upperBetaMap_apply, hc, ih]; simp [pow_succ']; ring
  obtain ⟨j, hj⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ) (2 / y)).exists
  linarith [hp j, (div_le_iff₀ hy.1).mp hj, (((mapsTo_upperBetaMap_Ioc hβ0).iterate j) hy).2]

/-- For $\beta > 1$ and $y \in (0, 1]$, some positive iterate of `betaMap β` maps $[0, y)$ onto
$[0, 1)$. -/
theorem exists_image_iterate_betaMap_Ico_zero_eq {β : ℝ} (hβ : 1 < β) {y : ℝ}
    (hy : y ∈ Ioc 0 1) : ∃ j : ℕ, (betaMap β)^[j + 1] '' Ico 0 y = Ico 0 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hst (z) (hz : z ∈ Ioc (0 : ℝ) 1) : Ico 0 (upperBetaMap β z) ⊆ betaMap β '' Ico 0 z := by
    have hi := inter_Ico_zero_betaBranch_self hβ0 hz
    have hm := image_betaMap_Ico_of_subset_betaBranch hβ0 (hi ▸ inter_subset_right)
    rw [mul_div_cancel₀ _ hβ0.ne', sub_self, ← upperBetaMap_apply] at hm
    exact hm ▸ image_mono (hi ▸ inter_subset_left)
  have hit (j) : Ico 0 ((upperBetaMap β)^[j] y) ⊆ (betaMap β)^[j] '' Ico 0 y := Nat.recOn j
    (by simp) fun j ih ↦ by
      rw [Function.iterate_succ_apply', Function.iterate_succ', image_comp]
      exact (hst _ (((mapsTo_upperBetaMap_Ioc hβ0).iterate j) hy)).trans (image_mono ih)
  obtain ⟨j, hj⟩ := exists_inv_lt_upperBetaMap_iterate hβ hy
  refine ⟨j, (((mapsTo_betaMap_Ico β).iterate (j + 1)).mono
    (fun x (hx : x ∈ Ico 0 y) ↦ ⟨hx.1, hx.2.trans_le hy.2⟩) .rfl).image_subset.antisymm ?_⟩
  rw [Function.iterate_succ', image_comp,
    ← image_betaMap_betaBranch_of_add_one_le (by simpa using hβ.le : ((0 : ℕ) : ℝ) + 1 ≤ β)]
  refine image_mono (Subset.trans (fun x hx ↦ ?_) (hit j))
  rw [betaBranch_of_pos hβ0, Nat.cast_zero, zero_div, zero_add] at hx
  exact ⟨hx.1, (hx.2.trans_le (min_le_left _ _)).trans hj⟩

/-- Walters's covering theorem: for $\beta > 1$, every open $(u, v) \subseteq [0, 1]$ maps onto
$[0, 1)$ under some iterate of `betaMap β`. -/
theorem exists_image_iterate_betaMap_Ioo_eq {β : ℝ} (hβ : 1 < β) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) : ∃ N : ℕ, (betaMap β)^[N] '' Ioo u v = Ico 0 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  obtain ⟨n, w, _, hne, hsub⟩ := exists_betaCylinder_subset_Ioo hβ hu huv hv 0
  obtain ⟨_, _, m, _, _, _, hbij⟩ := exists_Ico_eq_betaCylinder_of_nonempty hβ0 n w hne
  obtain ⟨j, hj⟩ := exists_image_iterate_betaMap_Ico_zero_eq hβ (upperBetaOrbit_mem_Ioc hβ0 m)
  refine ⟨j + 1 + n, (((mapsTo_betaMap_Ico β).iterate _).mono
    (fun _ (hx : _ ∈ Ioo u v) ↦ ⟨hu.trans hx.1.le, hx.2.trans_le hv⟩)
    .rfl).image_subset.antisymm ?_⟩
  rw [Function.iterate_add, image_comp, ← hj, ← hbij.image_eq]; exact image_mono (image_mono hsub)

/-- For every $\beta > 1$, `betaMap β` is topologically exact on $[0, 1)$. -/
theorem isTopologicallyExactOn_betaMap {β : ℝ} (hβ : 1 < β) :
    IsTopologicallyExactOn (betaMap β) (Ico 0 1) := by
  rw [isTopologicallyExactOn_iff_forall_isOpen]; intro V hV ⟨x₀, hx₀V, hx₀I⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
  let δ : ℝ := min ε (1 - x₀); have hδ : x₀ + δ ≤ 1 := by linarith [min_le_right ε (1 - x₀)]
  obtain ⟨N, hN⟩ := exists_image_iterate_betaMap_Ioo_eq (u := x₀) (v := x₀ + δ) hβ hx₀I.1
    (by linarith [lt_min hε (sub_pos.mpr hx₀I.2)]) hδ
  exact ⟨N, hN.symm.subset.trans (image_mono fun x hx ↦
    ⟨hball (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
               exact (by linarith [hx.2] : x - x₀ < δ).trans_le (min_le_left ε (1 - x₀))),
      hx₀I.1.trans hx.1.le, hx.2.trans_le hδ⟩)⟩

/-- For every $\beta > 1$, `betaMap β` is topologically mixing on $[0, 1)$. -/
theorem isTopologicallyMixingOn_betaMap {β : ℝ} (hβ : 1 < β) :
    IsTopologicallyMixingOn (betaMap β) (Ico 0 1) :=
  (isTopologicallyExactOn_betaMap hβ).isTopologicallyMixingOn (image_betaMap_Ico hβ.le).symm.subset

/-- For every $\beta > 1$, `betaMap β` is topologically transitive on $[0, 1)$. -/
theorem isTopologicallyTransitiveOn_betaMap {β : ℝ} (hβ : 1 < β) :
    IsTopologicallyTransitiveOn (betaMap β) (Ico 0 1) :=
  (isTopologicallyMixingOn_betaMap hβ).isTopologicallyTransitiveOn

lemma exists_isTopologicallyExactOn : ∃ (Z : Type) (_ : Nontrivial Z) (_ : TopologicalSpace Z)
    (T : Z → Z) (s : Set Z), IsTopologicallyExactOn T s :=
  ⟨ℝ, inferInstance, inferInstance, betaMap 2, Ico 0 1, isTopologicallyExactOn_betaMap one_lt_two⟩
end CylindersAndExactness

section ParryDensityAndMeasure
open MeasureTheory Set
open scoped ENNReal
/-- Parry's unnormalized invariant density $\sum_{n=0}^\infty \beta^{-n} \mathbf{1}_{x < b_n}$. -/
noncomputable def unnormParryDensity (β x : ℝ) : ℝ :=
  ∑' n : ℕ, (1 / β) ^ n * (if x < upperBetaOrbit β n then 1 else 0)

lemma unnormParryDensity_def (β x : ℝ) : unnormParryDensity β x =
    ∑' n : ℕ, (1 / β) ^ n * (if x < upperBetaOrbit β n then 1 else 0) := rfl

/-- For $\beta > 1$, the defining series of `unnormParryDensity β x` is summable. -/
theorem summable_unnormParryDensity_term {β : ℝ} (hβ : 1 < β) (x : ℝ) :
    Summable (fun n : ℕ ↦ (1 / β) ^ n * (if x < upperBetaOrbit β n then 1 else 0)) :=
  .of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one (zero_lt_one.trans hβ)).mpr hβ))

private lemma unnormParryDensity_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ unnormParryDensity β x := tsum_nonneg fun n ↦
  mul_nonneg (pow_nonneg (div_nonneg zero_le_one hβ) n) (by split_ifs <;> norm_num)

private lemma unnormParryDensity_of_one_le {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    unnormParryDensity β x = 0 := by
  simp [unnormParryDensity_def, fun n ↦ not_lt.mpr ((upperBetaOrbit_le_one hβ n).trans hx)]

private lemma unnormParryDensity_zero {β : ℝ} (hβ : 1 < β) :
    unnormParryDensity β 0 = β / (β - 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [unnormParryDensity_def, show (fun n : ℕ ↦ (1 / β) ^ n *
    (if (0 : ℝ) < upperBetaOrbit β n then 1 else 0)) = fun n ↦ (1 / β) ^ n by
      ext n; simp [upperBetaOrbit_pos hβ0 n],
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)]
  field_simp [hβ0.ne', sub_ne_zero.mpr hβ.ne']

/-- For $\beta > 1$, `unnormParryDensity β` is antitone on $\mathbb{R}$. -/
theorem antitone_unnormParryDensity {β : ℝ} (hβ : 1 < β) : Antitone (unnormParryDensity β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; intro x y hxy
  exact (summable_unnormParryDensity_term hβ y).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
    (by split_ifs with h1 h2; exacts [le_rfl, (h2 (hxy.trans_lt h1)).elim, zero_le_one, le_rfl])
    (by positivity)) (summable_unnormParryDensity_term hβ x)

/-- For $\beta > 1$ and $x < 1$, `unnormParryDensity β x` is at least $1$. -/
theorem one_le_unnormParryDensity {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x < 1) :
    1 ≤ unnormParryDensity β x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; rw [unnormParryDensity_def]
  exact le_trans (by simp [hx]) ((summable_unnormParryDensity_term hβ x).le_tsum 0 fun _ _ ↦
    mul_nonneg (by positivity) (by split_ifs <;> norm_num))

/-- For $\beta > 1$ and $x \ge 0$, `unnormParryDensity β x` is at most $\beta / (\beta - 1)$. -/
theorem unnormParryDensity_le {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    unnormParryDensity β x ≤ β / (β - 1) :=
  unnormParryDensity_zero hβ ▸ antitone_unnormParryDensity hβ hx

private lemma boundedVariationOn_Ico_of_antitone {f : ℝ → ℝ} (hf : Antitone f) {C : ℝ}
    (h0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ f x) (hC : ∀ x ∈ Ico (0 : ℝ) 1, f x ≤ C) :
    BoundedVariationOn f (Ico 0 1) :=
  (show (Neg.neg ∘ fun x ↦ -f x) = f from funext fun x ↦ neg_neg (f x)) ▸
    (LipschitzWith.of_dist_le_mul (K := 1) fun _ _ ↦ by simp [dist_neg_neg]).comp_boundedVariationOn
      (((hf.antitoneOn _).neg).boundedVariationOn fun x hx ↦ by
        rw [abs_neg, abs_of_nonneg (h0 x hx)]; exact hC x hx)

/-- For $\beta > 1$, `unnormParryDensity β` has bounded variation on $[0, 1)$. -/
theorem boundedVariationOn_unnormParryDensity_Ico {β : ℝ} (hβ : 1 < β) :
    BoundedVariationOn (unnormParryDensity β) (Ico 0 1) :=
  boundedVariationOn_Ico_of_antitone (antitone_unnormParryDensity hβ)
    (fun x _ ↦ unnormParryDensity_nonneg (by linarith) x) fun _ hx ↦ unnormParryDensity_le hβ hx.1

/-- For $\beta > 1$, `unnormParryDensity β` is Lebesgue integrable on $[0, 1)$. -/
theorem integrableOn_unnormParryDensity_Ico {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (unnormParryDensity β) (Ico 0 1) volume :=
  (integrableOn_const (C := β / (β - 1)) (hs := by simp) (hC := by simp)).mono'
    (antitone_unnormParryDensity hβ).measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (unnormParryDensity_nonneg (by linarith) x)]
      exact unnormParryDensity_le hβ hx.1)

/-- Lebesgue integral of `unnormParryDensity β` over $[0, 1)$, normalizing Parry's density. -/
noncomputable def parryNormConst (β : ℝ) : ℝ := ∫ x in Ico 0 1, unnormParryDensity β x

lemma parryNormConst_def (β : ℝ) : parryNormConst β = ∫ x in Ico 0 1, unnormParryDensity β x := rfl

/-- For $\beta > 1$, `parryNormConst β` is at least $1$. -/
theorem one_le_parryNormConst {β : ℝ} (hβ : 1 < β) : 1 ≤ parryNormConst β := by
  simpa [parryNormConst_def, Real.volume_real_Ico] using setIntegral_mono_on
    (integrableOn_const (by simp)) (integrableOn_unnormParryDensity_Ico hβ) measurableSet_Ico
    fun _ hx ↦ one_le_unnormParryDensity hβ hx.2

/-- For $\beta > 1$, `parryNormConst β` is at most $\beta / (\beta - 1)$. -/
theorem parryNormConst_le {β : ℝ} (hβ : 1 < β) : parryNormConst β ≤ β / (β - 1) := by
  simpa [parryNormConst_def, Real.volume_real_Ico] using setIntegral_mono_on
    (integrableOn_unnormParryDensity_Ico hβ) (integrableOn_const (by simp)) measurableSet_Ico
    fun _ hx ↦ unnormParryDensity_le hβ hx.1

private lemma parryNormConst_pos {β : ℝ} (hβ : 1 < β) : 0 < parryNormConst β :=
  zero_lt_one.trans_le (one_le_parryNormConst hβ)

private lemma sum_ite_div_lt_eq_ceil_sub_one_add {β y x : ℝ} (hβ : 0 < β) (hy : y ∈ Ioc 0 1)
    (hx : x ∈ Ico 0 1) : (∑ k : Fin ⌈β⌉₊, if (x + (k : ℝ)) / β < y then (1 : ℝ) else 0) =
      ((⌈β * y⌉₊ - 1 : ℕ) : ℝ) + (if x < upperBetaMap β y then 1 else 0) := by
  let d : ℕ := ⌈β * y⌉₊ - 1; have hp := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (mul_pos hβ hy.1)).ne'
  have hd1 : d + 1 ≤ ⌈β⌉₊ := by have := Nat.ceil_mono (mul_le_of_le_one_right hβ.le hy.2); omega
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if (x + (k : ℝ)) / β < y then (1 : ℝ) else 0),
    ← Finset.sum_subset (Finset.range_mono hd1) fun k _ hnot ↦ by
      have hdk : ⌈β * y⌉₊ ≤ k := by simp only [Finset.mem_range, not_lt] at hnot; omega
      have hge : y ≤ (x + k) / β :=
        (le_div_iff₀' hβ).mpr ((Nat.ceil_le.mp hdk).trans (by linarith [hx.1]))
      simp [not_lt.mpr hge],
    Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun k hk ↦ by
      have hlt : ((k + 1 : ℕ) : ℝ) < β * y :=
        Nat.lt_ceil.mp (by simp only [Finset.mem_range] at hk; omega)
      push_cast at hlt; simp [(div_lt_iff₀' hβ).mpr (by linarith [hx.2] : x + k < β * y)]]
  have htop : ((x + (d : ℝ)) / β < y) ↔ (x < upperBetaMap β y) := by
    rw [div_lt_iff₀' hβ, upperBetaMap_apply]; dsimp [d]; constructor <;> intro h <;> linarith
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, htop, d]

/-- Perron–Frobenius fixed-point identity for `unnormParryDensity β` on $[0, 1)$. -/
theorem perronFrobenius_unnormParryDensity {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∑ k : Fin (Nat.ceil β), (if (x + (k : ℝ)) / β < 1 then
      (1 / β) * unnormParryDensity β ((x + (k : ℝ)) / β) else 0) = unnormParryDensity β x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hdrop (k : Fin ⌈β⌉₊) : (if (x + (k : ℝ)) / β < 1 then
      (1 / β) * unnormParryDensity β ((x + (k : ℝ)) / β) else 0) =
      (1 / β) * unnormParryDensity β ((x + (k : ℝ)) / β) := by
    split_ifs with hlt; · rfl
    · rw [unnormParryDensity_of_one_le hβ0 (not_lt.mp hlt), mul_zero]
  simp_rw [hdrop, unnormParryDensity_def, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ ↦ (summable_unnormParryDensity_term hβ _).mul_left _)]
  let g : ℕ → ℝ := fun n ↦ (1 / β) ^ n * upperBetaOrbit β n
  let f : ℕ → ℝ := fun n ↦ (1 / β) ^ n * (if x < upperBetaOrbit β n then 1 else 0)
  have hgs : Summable g := .of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (upperBetaOrbit_pos hβ0 n).le)
    (fun n ↦ mul_le_of_le_one_right (by positivity) (upperBetaOrbit_le_one hβ0 n))
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ))
  have hg1 : Summable (fun n ↦ g (n + 1)) := hgs.comp_injective (add_left_injective 1)
  have hfs : Summable f := summable_unnormParryDensity_term hβ x
  have hf1 : Summable (fun n ↦ f (n + 1)) := hfs.comp_injective (add_left_injective 1)
  have hterm (n) : (∑ k : Fin ⌈β⌉₊, 1 / β * ((1 / β) ^ n *
      if (x + (k : ℝ)) / β < upperBetaOrbit β n then (1 : ℝ) else 0)) =
      (g n - g (n + 1)) + f (n + 1) := by
    simp_rw [← mul_assoc, ← pow_succ', ← Finset.mul_sum]
    rw [sum_ite_div_lt_eq_ceil_sub_one_add hβ0 (upperBetaOrbit_mem_Ioc hβ0 n) hx]
    dsimp only [g, f]; rw [upperBetaOrbit_succ, mul_add,
      show ((⌈β * upperBetaOrbit β n⌉₊ - 1 : ℕ) : ℝ) =
        β * upperBetaOrbit β n - upperBetaMap β (upperBetaOrbit β n) by
          linarith [upperBetaMap_add_ceil_sub_one β (upperBetaOrbit β n)],
      mul_sub, ← mul_assoc, show (1 / β) ^ (n + 1) * β = (1 / β) ^ n by
        rw [pow_succ', mul_comm (1 / β), mul_assoc, one_div_mul_cancel hβ0.ne', mul_one]]
  simp_rw [hterm]; rw [(hgs.sub hg1).tsum_add hf1, hgs.tsum_sub hg1, hgs.tsum_eq_zero_add,
    hfs.tsum_eq_zero_add, show g 0 = 1 by simp [g], show f 0 = 1 by simp [f, hx.2]]; ring

/-- Parry's normalized density, dividing `unnormParryDensity β x` by `parryNormConst β`. -/
noncomputable def parryDensity (β x : ℝ) : ℝ := unnormParryDensity β x / parryNormConst β

lemma parryDensity_def (β x : ℝ) :
    parryDensity β x = unnormParryDensity β x / parryNormConst β := rfl

private lemma parryDensity_nonneg {β : ℝ} (hβ : 1 < β) (x : ℝ) : 0 ≤ parryDensity β x :=
  div_nonneg (unnormParryDensity_nonneg (zero_lt_one.trans hβ).le x) (parryNormConst_pos hβ).le

/-- For $\beta > 1$, `parryDensity β` is antitone on $\mathbb{R}$. -/
theorem antitone_parryDensity {β : ℝ} (hβ : 1 < β) : Antitone (parryDensity β) := fun _ _ hxy ↦
  div_le_div_of_nonneg_right (antitone_unnormParryDensity hβ hxy) (parryNormConst_pos hβ).le

/-- For $\beta > 1$ and $x \in [0, 1)$, `parryDensity β x` is at least $(\beta - 1) / \beta$. -/
theorem le_parryDensity_of_mem_Ico {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ico 0 1) :
    (β - 1) / β ≤ parryDensity β x := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; have hsub : 0 < β - 1 := sub_pos.mpr hβ
  rw [show (β - 1) / β = 1 / (β / (β - 1)) by field_simp [hβ0.ne', hsub.ne'], parryDensity_def]
  exact div_le_div₀ (unnormParryDensity_nonneg hβ0.le x) (one_le_unnormParryDensity hβ hx.2)
    (parryNormConst_pos hβ) (parryNormConst_le hβ)

lemma parryDensity_pos_of_mem_Ico {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ico 0 1) :
    0 < parryDensity β x :=
  (div_pos (sub_pos.mpr hβ) (zero_lt_one.trans hβ)).trans_le (le_parryDensity_of_mem_Ico hβ hx)

/-- For $\beta > 1$ and $x \ge 0$, `parryDensity β x` is at most $\beta / (\beta - 1)$. -/
theorem parryDensity_le {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : 0 ≤ x) :
    parryDensity β x ≤ β / (β - 1) :=
  parryDensity_def β x ▸ (div_le_self (unnormParryDensity_nonneg (zero_lt_one.trans hβ).le x)
    (one_le_parryNormConst hβ)).trans (unnormParryDensity_le hβ hx)

/-- For $\beta > 1$, `parryDensity β` has bounded variation on $[0, 1)$. -/
theorem boundedVariationOn_parryDensity_Ico {β : ℝ} (hβ : 1 < β) :
    BoundedVariationOn (parryDensity β) (Ico 0 1) :=
  boundedVariationOn_Ico_of_antitone (antitone_parryDensity hβ)
    (fun x _ ↦ parryDensity_nonneg hβ x) fun _ hx ↦ parryDensity_le hβ hx.1

/-- Lebesgue integrability of `parryDensity β` on $[0, 1)$ for $\beta > 1$. -/
theorem integrableOn_parryDensity_Ico {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (parryDensity β) (Ico 0 1) volume :=
  (integrableOn_unnormParryDensity_Ico hβ).div_const (parryNormConst β)

/-- For $\beta > 1$, the Lebesgue integral of `parryDensity β` over $[0, 1)$ equals $1$. -/
theorem setIntegral_parryDensity_Ico {β : ℝ} (hβ : 1 < β) :
    ∫ x in Ico 0 1, parryDensity β x = 1 := by
  simp [parryDensity_def, integral_div, ← parryNormConst_def, (parryNormConst_pos hβ).ne']

/-- Perron–Frobenius fixed-point identity for `parryDensity β` on $[0, 1)$. -/
theorem perronFrobenius_parryDensity {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∑ k : Fin (Nat.ceil β), (if (x + (k : ℝ)) / β < 1 then
      (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0) = parryDensity β x := by
  have heq (k : Fin ⌈β⌉₊) :
      (if (x + (k : ℝ)) / β < 1 then (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0) =
      (if (x + (k : ℝ)) / β < 1 then (1 / β) * unnormParryDensity β ((x + (k : ℝ)) / β) else 0) /
        parryNormConst β := by split_ifs <;> simp [parryDensity_def, mul_div_assoc]
  simp_rw [heq, ← Finset.sum_div, perronFrobenius_unnormParryDensity hβ hx, parryDensity_def]

/-- Parry's measure on $\mathbb{R}$, supported on $[0, 1)$ with density `parryDensity β`. -/
noncomputable def parryMeasure (β : ℝ) : Measure ℝ :=
  (volume.restrict (Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (parryDensity β x)

lemma parryMeasure_def (β : ℝ) : parryMeasure β =
    (volume.restrict (Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (parryDensity β x) := rfl

/-- For $\beta > 1$, `parryMeasure β` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_parryMeasure {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (parryMeasure β) := ⟨by
  rw [parryMeasure_def, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_parryDensity_Ico hβ)
      (.of_forall fun x ↦ parryDensity_nonneg hβ x), setIntegral_parryDensity_Ico hβ]; simp⟩

private lemma measurable_pfBranchTerm {β : ℝ} (hβ : 1 < β) (k : ℕ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal
      (if (x + (k : ℝ)) / β < 1 then (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0) :=
  (Measurable.ite (measurableSet_lt ((measurable_id.add measurable_const).div_const β)
    measurable_const) (measurable_const.mul ((antitone_parryDensity hβ).measurable.comp
      ((measurable_id.add measurable_const).div_const β))) measurable_const).ennreal_ofReal

private lemma setLIntegral_betaBranch_preimage {β : ℝ} (hβ : 1 < β) {B : Set ℝ}
    (hB : MeasurableSet B) (hBI : B ⊆ Ico 0 1) (k : ℕ) :
    (∫⁻ y in (betaMap β ⁻¹' B) ∩ betaBranch β k, ENNReal.ofReal (parryDensity β y) ∂volume) =
      ∫⁻ x in B, ENNReal.ofReal (if (x + (k : ℝ)) / β < 1 then
        (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0) ∂volume := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; let gk : ℝ → ℝ≥0∞ := B.indicator fun x ↦ ENNReal.ofReal
    (if (x + (k : ℝ)) / β < 1 then (1 / β) * parryDensity β ((x + (k : ℝ)) / β) else 0)
  have hgk : Measurable gk := (measurable_pfBranchTerm hβ k).indicator hB
  have hm (y) : y ∈ (betaMap β ⁻¹' B) ∩ betaBranch β k ↔ β * y - k ∈ B ∧ y < 1 :=
    ⟨fun hy ↦ ⟨betaMap_eq_on_betaBranch β k hy.2 ▸ hy.1,
      (betaBranch_of_pos hβ0 k ▸ hy.2).2.trans_le (min_le_right _ _)⟩, fun ⟨hxB, hy1⟩ ↦
      have hyBr : y ∈ betaBranch β k := (betaBranch_of_pos hβ0 k).symm ▸
        ⟨(div_le_iff₀' hβ0).mpr (by linarith [(hBI hxB).1]),
          lt_min ((lt_div_iff₀' hβ0).mpr (by linarith [(hBI hxB).2])) hy1⟩
      ⟨by rw [mem_preimage, betaMap_eq_on_betaBranch β k hyBr]; exact hxB, hyBr⟩⟩
  have hpt (y) : indicator ((betaMap β ⁻¹' B) ∩ betaBranch β k)
      (fun y ↦ ENNReal.ofReal (parryDensity β y)) y = ENNReal.ofReal β * gk (β * y - k) := by
    have harg : (β * y - k + k) / β = y := by rw [sub_add_cancel, mul_div_cancel_left₀ y hβ0.ne']
    by_cases hy : y ∈ (betaMap β ⁻¹' B) ∩ betaBranch β k
    · obtain ⟨hxB, hy1⟩ := (hm y).mp hy
      simp only [indicator_of_mem hy, gk, indicator_of_mem hxB, harg, hy1, ↓reduceIte,
        ← ENNReal.ofReal_mul hβ0.le, ← mul_assoc, mul_one_div_cancel hβ0.ne', one_mul]
    · rw [indicator_of_notMem hy]; dsimp [gk]; by_cases hxB : β * y - k ∈ B
      · have hn : ¬ y < 1 := fun h1 ↦ hy ((hm y).mpr ⟨hxB, h1⟩)
        rw [indicator_of_mem hxB, harg]; simp [hn]
      · simp [indicator_of_notMem hxB]
  rw [← lintegral_indicator ((hB.preimage (measurable_betaMap β)).inter
      (betaBranch_of_pos hβ0 k ▸ measurableSet_Ico))]; simp_rw [hpt]
  rw [lintegral_const_mul (ENNReal.ofReal β) (f := fun y ↦ gk (β * y - k))
      (hgk.comp ((measurable_const_mul β).sub measurable_const)),
    ← lintegral_map (f := fun z ↦ gk (z - k)) (hgk.comp (measurable_id.sub measurable_const))
      (measurable_const_mul β), Real.map_volume_mul_left hβ0.ne', lintegral_smul_measure,
    smul_eq_mul, abs_of_pos (inv_pos.mpr hβ0), show (∫⁻ z, gk (z - k) ∂volume) = ∫⁻ x, gk x ∂volume
      by simpa [sub_eq_add_neg] using lintegral_add_right_eq_self gk (-k),
    ← mul_assoc, ← ENNReal.ofReal_mul hβ0.le, mul_inv_cancel₀ hβ0.ne', ENNReal.ofReal_one, one_mul,
    lintegral_indicator hB]

/-- Parry's theorem: for every $\beta > 1$, `betaMap β` is measure-preserving with respect to
`parryMeasure β`. -/
theorem measurePreserving_betaMap_parryMeasure {β : ℝ} (hβ : 1 < β) :
    MeasurePreserving (betaMap β) (parryMeasure β) (parryMeasure β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ; refine ⟨measurable_betaMap β, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply (measurable_betaMap β) hA]
  let B : Set ℝ := A ∩ Ico 0 1; have hB : MeasurableSet B := hA.inter measurableSet_Ico
  have hlhs : (betaMap β ⁻¹' A) ∩ Ico 0 1 =
      ⋃ k ∈ (Finset.univ : Finset (Fin ⌈β⌉₊)), (betaMap β ⁻¹' B) ∩ betaBranch β k.val := ext fun y ↦
    ⟨fun ⟨hyA, hyI⟩ ↦ let ⟨k, hky⟩ := mem_iUnion.mp ((iUnion_fin_betaBranch hβ0) ▸ hyI)
      mem_biUnion (Finset.mem_univ k) ⟨⟨hyA, betaMap_mem_Ico β y⟩, hky⟩, fun hy ↦
      let ⟨k, _, ⟨hyA, _⟩, hky⟩ := mem_iUnion₂.mp hy; ⟨hyA, betaBranch_subset_Ico β k.val hky⟩⟩
  have hdisj : PairwiseDisjoint (↑(Finset.univ : Finset (Fin ⌈β⌉₊)))
      (fun k : Fin ⌈β⌉₊ ↦ (betaMap β ⁻¹' B) ∩ betaBranch β k.val) := fun _ _ _ _ hk ↦
    (pairwise_disjoint_betaBranch β (Fin.val_ne_of_ne hk)).mono inter_subset_right
      inter_subset_right
  rw [parryMeasure_def, withDensity_apply _ (hA.preimage (measurable_betaMap β)),
    Measure.restrict_restrict (hA.preimage (measurable_betaMap β)), hlhs,
    lintegral_biUnion_finset hdisj fun k _ ↦ (hB.preimage (measurable_betaMap β)).inter
      (betaBranch_of_pos hβ0 k.val ▸ measurableSet_Ico),
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  simp_rw [setLIntegral_betaBranch_preimage hβ hB inter_subset_right]
  rw [← lintegral_finsetSum' _ fun k _ ↦ (measurable_pfBranchTerm hβ k.val).aemeasurable]
  refine setLIntegral_congr_fun hB fun x hxB ↦ ?_; rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
      split_ifs; exacts [mul_nonneg (by positivity) (parryDensity_nonneg hβ _), le_rfl],
    perronFrobenius_parryDensity hβ hxB.2]

lemma parryDensity_natCast_of_mem_Ico {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hx : x ∈ Ico 0 1) :
    parryDensity (m : ℝ) x = 1 := by
  have hc : ∀ y ∈ Ico (0 : ℝ) 1, unnormParryDensity m y = unnormParryDensity m 0 := fun y hy ↦ by
    dsimp [unnormParryDensity]; congr 1 with n
    rw [upperBetaOrbit_natCast (by omega) n]; simp [hy.2]
  rw [parryDensity_def, hc x hx, ← show parryNormConst m = unnormParryDensity m 0 by
    simp [parryNormConst_def, setIntegral_congr_fun measurableSet_Ico hc, Real.volume_real_Ico],
    div_self (parryNormConst_pos (by exact_mod_cast hm)).ne']

/-- For every integer $m \ge 2$, `parryMeasure m` coincides with Lebesgue measure on $[0, 1)$. -/
theorem parryMeasure_natCast {m : ℕ} (hm : 2 ≤ m) :
    parryMeasure (m : ℝ) = volume.restrict (Ico (0 : ℝ) 1) := by
  ext A hA; rw [parryMeasure_def, withDensity_apply _ hA, Measure.restrict_restrict hA,
    Measure.restrict_apply hA, setLIntegral_congr_fun (hA.inter measurableSet_Ico) fun x hx ↦ by
      rw [parryDensity_natCast_of_mem_Ico hm hx.2, ENNReal.ofReal_one], setLIntegral_one]
end ParryDensityAndMeasure
end Dynamics
