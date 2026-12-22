module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Normal Upper-Semicontinuous Fuzzy Sets and Zadeh Extensions

This module formalizes normal upper-semicontinuous compactly-supported fuzzy sets on a
topological space $X$ (`FuzzySet.NormalFuzzySet`) together with their $\alpha$-level cuts in
`Set X` and `TopologicalSpace.NonemptyCompacts X`, crisp characteristic embeddings, finite weighted
maxima of nonempty compact sets, the Zadeh extension principle for continuous self-maps on
Hausdorff spaces, and concrete `[Nontrivial]` positive and independence witnesses on $\mathbb{R}$.

## Main declarations

- `FuzzySet.NormalFuzzySet`: upper-semicontinuous $u : X \to [0, 1]$ with compact zero-cut
  $\mathrm{cl}(\{x \mid 0 < u(x)\})$ and nonempty $1$-core, with `FunLike`, `ext`, `coe_mk`,
  `upperSemicontinuous`, `isCompact_zeroCut`, and `nonempty_oneCut`.
- `FuzzySet.NormalFuzzySet.zeroCut`, `FuzzySet.NormalFuzzySet.levelCut`,
  `FuzzySet.NormalFuzzySet.levelCompact`: closed compact level cuts $u_\alpha$, antitonicity,
  nonemptiness, cut-extensionality (`ext_levelCut_iff`, `ext_levelCut_forall_iff`,
  `ext_levelCompact_iff`), and `zeroCut_eq_closure_iUnion`.
- `FuzzySet.NormalFuzzySet.ofCompact`, `FuzzySet.NormalFuzzySet.maxWeighted`: crisp characteristic
  sets $\chi_K$ and finite weighted maxima $\max_i \alpha_i \chi_{K_i}$ in Hausdorff spaces, with
  `levelCut_ofCompact`, `levelCompact_ofCompact`, `levelCut_maxWeighted`, and
  `levelCompact_maxWeighted`.
- `FuzzySet.NormalFuzzySet.zadehMap`: Zadeh extension $\widehat{f}(u)(y) = \sup u(f^{-1}(\{y\}))$
  on Hausdorff spaces, with `levelCut_zadehMap`, `levelCompact_zadehMap`, `zadehMap_ofCompact`,
  `zadehMap_id`, `zadehMap_comp`, and `zadehMap_iterate`.
- `FuzzySet.exists_nontrivial_normalFuzzySet`, `FuzzySet.exists_nontrivial_not_upperSemicontinuous`,
  `FuzzySet.exists_nontrivial_not_isCompact_zeroCut`,
  `FuzzySet.exists_nontrivial_not_nonempty_oneCut`: `[Nontrivial]` witnesses on $\mathbb{R}$.

## References

* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace FuzzySet

/-! ### Part 1: Normal Upper-Semicontinuous Fuzzy Sets -/

/-- A normal upper-semicontinuous compactly-supported fuzzy set on a topological space `X`:
a membership function `toFun : X → unitInterval` that is upper semicontinuous, has compact
closure of its strict support `{x : X | 0 < toFun x}`, and attains `1` at some point. -/
structure NormalFuzzySet (X : Type*) [TopologicalSpace X] where
  /-- Underlying membership function `X → unitInterval`. -/
  toFun : X → unitInterval
  /-- Upper semicontinuity of `toFun`. -/
  upperSemicontinuous' : UpperSemicontinuous toFun
  /-- Compactness of the zero-level closure `closure {x : X | 0 < toFun x}`. -/
  isCompact_zeroCut' : IsCompact (closure {x : X | 0 < toFun x})
  /-- Normality: the `1`-level set `{x : X | toFun x = 1}` is nonempty. -/
  nonempty_oneCut' : {x : X | toFun x = 1}.Nonempty

namespace NormalFuzzySet

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` instance coercing `u : NormalFuzzySet X` to `X → unitInterval`. -/
instance : FunLike (NormalFuzzySet X) X unitInterval where
  coe := NormalFuzzySet.toFun
  coe_injective u v h := by cases u; cases v; congr

/-- Extensionality for `NormalFuzzySet X`: pointwise equal fuzzy sets are equal. -/
@[ext]
lemma ext {u v : NormalFuzzySet X} (h : ∀ x, u x = v x) : u = v := DFunLike.ext u v h

/-- Coercion to `X → unitInterval` of a `NormalFuzzySet.mk` term. -/
@[simp, grind =]
lemma coe_mk (f : X → unitInterval) (husc : UpperSemicontinuous f)
    (hcomp : IsCompact (closure {x : X | 0 < f x})) (hne : {x : X | f x = 1}.Nonempty) :
    ⇑(mk f husc hcomp hne) = f := rfl

/-- Every normal fuzzy set is upper semicontinuous. -/
lemma upperSemicontinuous (u : NormalFuzzySet X) : UpperSemicontinuous u := u.upperSemicontinuous'

/-- The closure of `{x : X | 0 < u x}` is compact for any normal fuzzy set `u`. -/
lemma isCompact_zeroCut (u : NormalFuzzySet X) : IsCompact (closure {x : X | 0 < u x}) :=
  u.isCompact_zeroCut'

/-- Every normal fuzzy set attains the value `1` at some point. -/
lemma nonempty_oneCut (u : NormalFuzzySet X) : {x : X | u x = 1}.Nonempty := u.nonempty_oneCut'

/-! ### Part 2: Level Cuts and Compact Level Hyperspace Maps -/

/-- The zero-level cut $u_0 = \mathrm{cl}(\{x \in X \mid 0 < u(x)\})$ of a normal fuzzy set `u`. -/
def zeroCut (u : NormalFuzzySet X) : Set X := closure {x : X | 0 < u x}

/-- Definitional unfolding of `NormalFuzzySet.zeroCut`. -/
lemma zeroCut_def (u : NormalFuzzySet X) : u.zeroCut = closure {x : X | 0 < u x} := rfl

/-- The zero-level cut `u.zeroCut` is compact. -/
lemma isCompact_zeroCut_set (u : NormalFuzzySet X) : IsCompact u.zeroCut := u.isCompact_zeroCut

/-- The zero-level cut `u.zeroCut` is closed. -/
lemma isClosed_zeroCut (u : NormalFuzzySet X) : IsClosed u.zeroCut := isClosed_closure

/-- Any point with strictly positive membership grade `0 < u x` lies in `u.zeroCut`. -/
lemma mem_zeroCut_of_pos {u : NormalFuzzySet X} {x : X} (hx : 0 < u x) : x ∈ u.zeroCut :=
  subset_closure hx

/-- The $\alpha$-level cut $u_\alpha$ of a normal fuzzy set `u`: `u.zeroCut` when $\alpha = 0$,
and $\{x \in X \mid \alpha \le u(x)\}$ when $0 < \alpha$. -/
noncomputable def levelCut (u : NormalFuzzySet X) (α : unitInterval) : Set X :=
  if α = 0 then u.zeroCut else {x : X | α ≤ u x}

/-- Definitional unfolding of `NormalFuzzySet.levelCut`. -/
lemma levelCut_def (u : NormalFuzzySet X) (α : unitInterval) :
    u.levelCut α = if α = 0 then u.zeroCut else {x : X | α ≤ u x} := rfl

/-- At `α = 0`, `u.levelCut 0` equals `u.zeroCut`. -/
@[simp, grind =] lemma levelCut_zero (u : NormalFuzzySet X) : u.levelCut 0 = u.zeroCut := by
  simp [levelCut]

/-- At `0 < α`, `u.levelCut α` equals `{x : X | α ≤ u x}`. -/
@[simp, grind =] lemma levelCut_of_pos (u : NormalFuzzySet X) {α : unitInterval} (hα : 0 < α) :
    u.levelCut α = {x : X | α ≤ u x} := by simp [levelCut, hα.ne']

/-- Membership characterization for `u.levelCut α` when `0 < α`. -/
lemma mem_levelCut_of_pos {u : NormalFuzzySet X} {α : unitInterval} (hα : 0 < α) {x : X} :
    x ∈ u.levelCut α ↔ α ≤ u x := by simp [hα]

/-- At `α = 1`, `u.levelCut 1` equals `{x : X | u x = 1}`. -/
lemma levelCut_one (u : NormalFuzzySet X) : u.levelCut 1 = {x : X | u x = 1} := by
  rw [levelCut_of_pos u zero_lt_one]
  ext x; simp only [mem_ofPred_eq]
  exact ⟨fun hx ↦ le_antisymm unitInterval.le_one' hx, fun hx ↦ hx ▸ le_rfl⟩

/-- The zero-level cut `u.zeroCut` equals the closure of the union of all positive level cuts. -/
lemma zeroCut_eq_closure_iUnion (u : NormalFuzzySet X) :
    u.zeroCut = closure (⋃ (α : unitInterval) (_ : 0 < α), u.levelCut α) := by
  have h_eq : {x : X | 0 < u x} = ⋃ (α : unitInterval) (_ : 0 < α), u.levelCut α := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨α, hα, hx⟩ ↦ hα.trans_le ((mem_levelCut_of_pos hα).mp hx)⟩
    have hx' : 0 < u x := mem_ofPred_eq.mp hx
    exact ⟨u x, hx', (mem_levelCut_of_pos hx').mpr le_rfl⟩
  exact congrArg closure h_eq

/-- Level cuts are antitone in `α : unitInterval`:
if `α ≤ β`, then `u.levelCut β ⊆ u.levelCut α`. -/
lemma levelCut_antitone (u : NormalFuzzySet X) : Antitone u.levelCut := by
  intro α β hαβ
  by_cases hα : α = 0
  · subst hα; rw [levelCut_zero]
    by_cases hβ : β = 0
    · subst hβ; rw [levelCut_zero]
    · have hβpos : 0 < β := unitInterval.pos_iff_ne_zero.mpr hβ
      rw [levelCut_of_pos u hβpos]
      exact fun x hx ↦ u.mem_zeroCut_of_pos (hβpos.trans_le hx)
  · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
    rw [levelCut_of_pos u hαpos, levelCut_of_pos u (hαpos.trans_le hαβ)]
    exact fun _ hx ↦ hαβ.trans hx

/-- Every level cut `u.levelCut α` is nonempty. -/
lemma levelCut_nonempty (u : NormalFuzzySet X) (α : unitInterval) : (u.levelCut α).Nonempty :=
  (u.levelCut_one ▸ u.nonempty_oneCut).mono (u.levelCut_antitone unitInterval.le_one')

/-- Every level cut `u.levelCut α` is closed. -/
lemma isClosed_levelCut (u : NormalFuzzySet X) (α : unitInterval) : IsClosed (u.levelCut α) := by
  by_cases hα : α = 0
  · subst hα; rw [levelCut_zero]; exact u.isClosed_zeroCut
  · rw [levelCut_of_pos u (unitInterval.pos_iff_ne_zero.mpr hα)]
    exact u.upperSemicontinuous.isClosed_preimage α

/-- Every level cut `u.levelCut α` is compact. -/
lemma isCompact_levelCut (u : NormalFuzzySet X) (α : unitInterval) : IsCompact (u.levelCut α) :=
  u.isCompact_zeroCut_set.of_isClosed_subset (u.isClosed_levelCut α)
    (u.levelCut_zero ▸ u.levelCut_antitone unitInterval.nonneg')

/-- Two normal fuzzy sets are equal if and only if all of their positive level cuts coincide. -/
theorem ext_levelCut_iff {u v : NormalFuzzySet X} :
    u = v ↔ ∀ α : unitInterval, 0 < α → u.levelCut α = v.levelCut α := by
  refine ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext fun x ↦ le_antisymm ?_ ?_⟩
  · by_cases hux : 0 < u x
    · exact (mem_levelCut_of_pos hux).mp (h (u x) hux ▸ (mem_levelCut_of_pos hux).mpr le_rfl)
    · exact (le_antisymm (not_lt.mp hux) unitInterval.nonneg') ▸ unitInterval.nonneg'
  · by_cases hvx : 0 < v x
    · exact (mem_levelCut_of_pos hvx).mp ((h (v x) hvx).symm ▸ (mem_levelCut_of_pos hvx).mpr le_rfl)
    · exact (le_antisymm (not_lt.mp hvx) unitInterval.nonneg') ▸ unitInterval.nonneg'

/-- Two normal fuzzy sets are equal if and only if all of their level cuts coincide. -/
theorem ext_levelCut_forall_iff {u v : NormalFuzzySet X} :
    u = v ↔ ∀ α : unitInterval, u.levelCut α = v.levelCut α :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ext_levelCut_iff.mpr fun α _ ↦ h α⟩

/-- The $\alpha$-level cut of `u` packaged as an element of
`TopologicalSpace.NonemptyCompacts X`. -/
noncomputable def levelCompact (u : NormalFuzzySet X) (α : unitInterval) :
    TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨u.levelCut α, u.isCompact_levelCut α⟩, u.levelCut_nonempty α⟩

/-- Underlying set coercion of `u.levelCompact α` equals `u.levelCut α`. -/
@[simp, grind =] lemma coe_levelCompact (u : NormalFuzzySet X) (α : unitInterval) :
    (u.levelCompact α : Set X) = u.levelCut α := rfl

/-- `u.levelCompact` is antitone in `α : unitInterval`. -/
lemma levelCompact_antitone (u : NormalFuzzySet X) : Antitone u.levelCompact :=
  fun _ _ h ↦ u.levelCut_antitone h

/-- Two normal fuzzy sets are equal if and only if all of their compact level cuts coincide. -/
theorem ext_levelCompact_iff {u v : NormalFuzzySet X} :
    u = v ↔ ∀ α : unitInterval, u.levelCompact α = v.levelCompact α :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ ext_levelCut_forall_iff.mpr fun α ↦ congrArg SetLike.coe (h α)⟩

/-- Two normal fuzzy sets are equal if and only if all of their positive compact level cuts
coincide. -/
theorem ext_levelCompact_of_pos_iff {u v : NormalFuzzySet X} :
    u = v ↔ ∀ α : unitInterval, 0 < α → u.levelCompact α = v.levelCompact α :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ext_levelCut_iff.mpr fun α hα ↦ congrArg SetLike.coe (h α hα)⟩

private lemma upperSemicontinuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (g : ι → X → unitInterval) (hg : ∀ i ∈ s, UpperSemicontinuous (g i)) :
    UpperSemicontinuous (fun x ↦ s.sup' hs (fun i ↦ g i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simpa only [Finset.sup'_cons ht] using
      (hg a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma coe_nonemptyCompacts_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (K : ι → TopologicalSpace.NonemptyCompacts X) :
    (↑(s.sup' hs K) : Set X) = ⋃ i ∈ s, (K i : Set X) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, TopologicalSpace.NonemptyCompacts.coe_sup, ih]
    ext x; simp [Finset.mem_cons]

private lemma pos_finset_sup'_indicator_eq_iUnion {N : ℕ} (hN : 0 < N)
    (α : Fin N → unitInterval) (hα_pos : ∀ i, 0 < α i)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) :
    {x : X | (0 : unitInterval) < Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      (fun i ↦ (K i : Set X).indicator (fun _ ↦ α i) x)} = ⋃ i : Fin N, (K i : Set X) := by
  ext x; simp only [mem_ofPred_eq, mem_iUnion, SetLike.mem_coe]; rw [Finset.lt_sup'_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, ?_⟩⟩
  · by_cases hxi : x ∈ K i
    · exact ⟨i, hxi⟩
    · simp [Set.indicator_of_notMem (show x ∉ (K i : Set X) from hxi)] at hi
  · simpa [Set.indicator_of_mem (show x ∈ (K i : Set X) from hi)] using hα_pos i

end Basic

section HausdorffConstructions
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Characteristic normal fuzzy set $\chi_K$ of a nonempty compact subset
`K : TopologicalSpace.NonemptyCompacts X` in a Hausdorff space `X`. -/
noncomputable def ofCompact (K : TopologicalSpace.NonemptyCompacts X) : NormalFuzzySet X where
  toFun := (K : Set X).indicator fun _ ↦ 1
  upperSemicontinuous' := K.isCompact.isClosed.upperSemicontinuous_indicator unitInterval.nonneg'
  isCompact_zeroCut' := by
    have h_eq : {x : X | 0 < (K : Set X).indicator (fun _ ↦ (1 : unitInterval)) x} =
        (K : Set X) := by ext x; by_cases hx : x ∈ (K : Set X) <;> simp [hx]
    rw [h_eq, K.isCompact.isClosed.closure_eq]; exact K.isCompact
  nonempty_oneCut' :=
    let ⟨x, hx⟩ := K.nonempty; ⟨x, by rw [mem_ofPred_eq, Set.indicator_of_mem hx]⟩

/-- Pointwise evaluation of `NormalFuzzySet.ofCompact K`. -/
@[simp, grind =]
lemma ofCompact_apply (K : TopologicalSpace.NonemptyCompacts X) (x : X) :
    ofCompact K x = (by classical exact if x ∈ (K : Set X) then 1 else 0) := by
  classical
  by_cases hx : x ∈ (K : Set X) <;> simp [ofCompact, hx]

/-- Definitional unfolding of `NormalFuzzySet.ofCompact`. -/
lemma ofCompact_def (K : TopologicalSpace.NonemptyCompacts X) :
    (ofCompact K : X → unitInterval) =
      (by classical exact fun x ↦ if x ∈ (K : Set X) then 1 else 0) :=
  funext (ofCompact_apply K)

/-- Every level cut of `ofCompact K` equals `(K : Set X)`. -/
@[simp, grind =]
lemma levelCut_ofCompact (K : TopologicalSpace.NonemptyCompacts X) (α : unitInterval) :
    (ofCompact K).levelCut α = (K : Set X) := by
  classical
  by_cases hα : α = 0
  · subst hα; rw [levelCut_zero, zeroCut_def]
    have h_eq : {x : X | 0 < ofCompact K x} = (K : Set X) := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rw [h_eq, K.isCompact.isClosed.closure_eq]
  · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
    rw [levelCut_of_pos _ hαpos]; ext x
    by_cases hx : x ∈ K <;> simp [hx, unitInterval.le_one', not_le.mpr hαpos]

/-- Every compact level cut of `ofCompact K` equals `K`. -/
@[simp, grind =]
lemma levelCompact_ofCompact (K : TopologicalSpace.NonemptyCompacts X) (α : unitInterval) :
    (ofCompact K).levelCompact α = K :=
  TopologicalSpace.NonemptyCompacts.ext (levelCut_ofCompact K α)

/-- The characteristic embedding
`ofCompact : TopologicalSpace.NonemptyCompacts X → NormalFuzzySet X` is injective. -/
lemma ofCompact_injective :
    Function.Injective (ofCompact : TopologicalSpace.NonemptyCompacts X → NormalFuzzySet X) :=
  fun _ _ h ↦ by simpa using congrArg (fun u ↦ u.levelCompact 1) h

/-- Finite weighted maximum $\max_{i < N} \alpha_i \chi_{K_i}$ of nonempty compact subsets `K i`
with strictly positive weights `α i` attaining `1` at some index. -/
noncomputable def maxWeighted {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) : NormalFuzzySet X where
  toFun x :=
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      fun i ↦ (K i : Set X).indicator (fun _ ↦ α i) x
  upperSemicontinuous' := by
    exact upperSemicontinuous_finset_sup' Finset.univ
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) _
      fun i _ ↦ (K i).isCompact.isClosed.upperSemicontinuous_indicator unitInterval.nonneg'
  isCompact_zeroCut' := by
    rw [pos_finset_sup'_indicator_eq_iUnion hN α hα_pos K,
      (isClosed_iUnion_of_finite fun i ↦ (K i).isCompact.isClosed).closure_eq]
    exact isCompact_iUnion fun i ↦ (K i).isCompact
  nonempty_oneCut' := by
    obtain ⟨i₀, hi₀⟩ := hα_top; obtain ⟨x₀, hx₀⟩ := (K i₀).nonempty
    refine ⟨x₀, le_antisymm unitInterval.le_one' ?_⟩
    rw [← hi₀]
    have h_le := Finset.le_sup'
      (fun i ↦ (K i : Set X).indicator (fun _ ↦ α i) x₀) (Finset.mem_univ i₀)
    rwa [Set.indicator_of_mem hx₀] at h_le

/-- Pointwise evaluation of `NormalFuzzySet.maxWeighted`. -/
@[simp, grind =]
lemma maxWeighted_apply {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) (x : X) :
    maxWeighted hN α hα_pos hα_top K x =
      (by
        classical
        exact Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          fun i ↦ if x ∈ (K i : Set X) then α i else 0) := by
  classical
  dsimp only [maxWeighted, coe_mk]; congr 1

/-- Definitional unfolding of `NormalFuzzySet.maxWeighted`. -/
lemma maxWeighted_def {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) :
    (maxWeighted hN α hα_pos hα_top K : X → unitInterval) =
      (by
        classical
        exact fun x ↦ Finset.univ.sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
          fun i ↦ if x ∈ (K i : Set X) then α i else 0) :=
  funext (maxWeighted_apply hN α hα_pos hα_top K)

/-- Level cut of `maxWeighted` at any threshold `β : unitInterval`. -/
theorem levelCut_maxWeighted {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) (β : unitInterval) :
    (maxWeighted hN α hα_pos hα_top K).levelCut β =
      ⋃ i ∈ {i : Fin N | β ≤ α i}, (K i : Set X) := by
  classical
  by_cases hβ : β = 0
  · subst hβ; rw [levelCut_zero, zeroCut_def]
    have h_eq : {x : X | 0 < maxWeighted hN α hα_pos hα_top K x} =
        ⋃ i : Fin N, (K i : Set X) := pos_finset_sup'_indicator_eq_iUnion hN α hα_pos K
    rw [h_eq, (isClosed_iUnion_of_finite fun i ↦ (K i).isCompact.isClosed).closure_eq]
    ext x; simp
  · have hβpos : 0 < β := unitInterval.pos_iff_ne_zero.mpr hβ
    rw [levelCut_of_pos _ hβpos]; ext x
    simp only [mem_ofPred_eq, maxWeighted_apply, mem_iUnion, exists_prop, SetLike.mem_coe]
    rw [Finset.le_sup'_iff]
    refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨i, hβα, hxi⟩ ↦ ⟨i, Finset.mem_univ i, by simp [hxi, hβα]⟩⟩
    by_cases hxi : x ∈ K i
    · simp only [hxi, ↓reduceIte] at hi; exact ⟨i, hi, hxi⟩
    · simp only [hxi, ↓reduceIte] at hi; exact (not_le_of_gt hβpos hi).elim

/-- Zero-level cut of `maxWeighted` equals the union of all `K i`. -/
theorem levelCut_maxWeighted_zero {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) :
    (maxWeighted hN α hα_pos hα_top K).levelCut 0 = ⋃ i : Fin N, (K i : Set X) := by
  rw [levelCut_maxWeighted]; ext x; simp

/-- Underlying set of the compact level cut `(maxWeighted ...).levelCompact β`. -/
theorem levelCompact_maxWeighted {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) (β : unitInterval) :
    ((maxWeighted hN α hα_pos hα_top K).levelCompact β : Set X) =
      ⋃ i ∈ {i : Fin N | β ≤ α i}, (K i : Set X) :=
  levelCut_maxWeighted hN α hα_pos hα_top K β

/-- Compact level cut of `maxWeighted` expressed as a finite supremum in
`TopologicalSpace.NonemptyCompacts X`. -/
theorem levelCompact_maxWeighted_eq_sup' {N : ℕ} (hN : 0 < N) (α : Fin N → unitInterval)
    (hα_pos : ∀ i, 0 < α i) (hα_top : ∃ i, α i = 1)
    (K : Fin N → TopologicalSpace.NonemptyCompacts X) (β : unitInterval)
    {s : Finset (Fin N)} (hs : s.Nonempty) (hs_iff : ∀ i, i ∈ s ↔ β ≤ α i) :
    (maxWeighted hN α hα_pos hα_top K).levelCompact β = s.sup' hs K := by
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_levelCompact, levelCut_maxWeighted, coe_nonemptyCompacts_sup']
  ext x; simp [hs_iff]

/-! ### Part 3: Zadeh Extension Principle on Normal Fuzzy Sets -/

private lemma zadehMap_le_iff {f : X → X} (hf : Continuous f) (u : NormalFuzzySet X)
    {α : unitInterval} (hα : 0 < α) (y : X) :
    α ≤ sSup (u '' (f ⁻¹' {y})) ↔ y ∈ f '' (u.levelCut α) := by
  constructor
  · intro hy
    have h_pos : ∃ x₀ ∈ f ⁻¹' {y}, 0 < u x₀ := by
      by_contra h_all; push Not at h_all
      have h_le : sSup (u '' (f ⁻¹' {y})) ≤ 0 := sSup_le fun z ⟨x, hx, hzx⟩ ↦
        hzx ▸ (le_antisymm (h_all x hx) unitInterval.nonneg').le
      exact not_lt_of_ge hy (lt_of_le_of_lt h_le hα)
    obtain ⟨x₀, hx₀y, hx₀pos⟩ := h_pos
    let S : Set X := u.zeroCut ∩ f ⁻¹' {y}
    have hSne : S.Nonempty := ⟨x₀, u.mem_zeroCut_of_pos hx₀pos, hx₀y⟩
    have hScmp : IsCompact S := u.isCompact_zeroCut_set.inter_right (isClosed_singleton.preimage hf)
    obtain ⟨x, hxS, hxmax⟩ := (u.upperSemicontinuous.upperSemicontinuousOn S).exists_isMaxOn
      hSne hScmp
    have hsup_le : sSup (u '' (f ⁻¹' {y})) ≤ u x := by
      refine sSup_le fun z ⟨x', hx'y, hzx'⟩ ↦ hzx' ▸ ?_
      by_cases hx'pos : 0 < u x'
      · exact hxmax ⟨u.mem_zeroCut_of_pos hx'pos, hx'y⟩
      · exact (le_antisymm (not_lt.mp hx'pos) unitInterval.nonneg') ▸ unitInterval.nonneg'
    exact ⟨x, (mem_levelCut_of_pos hα).mpr (hy.trans hsup_le), hxS.2⟩
  · rintro ⟨x, hx, rfl⟩; exact ((mem_levelCut_of_pos hα).mp hx).trans (le_sSup ⟨x, rfl, rfl⟩)

private lemma zadehMap_zeroCut_eq {f : X → X} (hf : Continuous f) (u : NormalFuzzySet X) :
    closure {y : X | 0 < sSup (u '' (f ⁻¹' {y}))} = f '' u.zeroCut := by
  apply Subset.antisymm
  · refine (u.isCompact_zeroCut_set.image hf).isClosed.closure_subset_iff.mpr fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := (zadehMap_le_iff hf u hy y).mp le_rfl
    exact ⟨x, u.mem_zeroCut_of_pos (hy.trans_le ((mem_levelCut_of_pos hy).mp hx)), hxy⟩
  · refine (image_closure_subset_closure_image hf).trans (closure_mono ?_)
    rintro _ ⟨x, (hx : 0 < u x), rfl⟩; exact hx.trans_le (le_sSup ⟨x, rfl, rfl⟩)

/-- Zadeh extension $\widehat{f}(u)$ of a normal fuzzy set `u` along a continuous self-map
`f : X → X` on a Hausdorff space `X`, defined pointwise by
$\widehat{f}(u)(y) = \sup u(f^{-1}(\{y\}))$ (with $\sup \emptyset = 0$). -/
noncomputable def zadehMap (f : X → X) (hf : Continuous f) (u : NormalFuzzySet X) :
    NormalFuzzySet X where
  toFun y := sSup (u '' (f ⁻¹' {y}))
  upperSemicontinuous' := by
    refine upperSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_
    by_cases hα : α = 0
    · subst hα
      exact (eq_univ_of_forall fun _ ↦ unitInterval.nonneg' :
        (fun y ↦ sSup (u '' (f ⁻¹' {y}))) ⁻¹' Ici 0 = univ) ▸ isClosed_univ
    · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
      have h_eq : (fun y ↦ sSup (u '' (f ⁻¹' {y}))) ⁻¹' Ici α = f '' (u.levelCut α) := by
        ext y; exact zadehMap_le_iff hf u hαpos y
      exact h_eq ▸ ((u.isCompact_levelCut α).image hf).isClosed
  isCompact_zeroCut' := by rw [zadehMap_zeroCut_eq hf u]; exact u.isCompact_zeroCut_set.image hf
  nonempty_oneCut' := let ⟨x, hx⟩ := u.nonempty_oneCut
    ⟨f x, le_antisymm unitInterval.le_one' (hx ▸ le_sSup ⟨x, rfl, rfl⟩)⟩

/-- Definitional unfolding of `NormalFuzzySet.zadehMap`. -/
lemma zadehMap_def (f : X → X) (hf : Continuous f) (u : NormalFuzzySet X) :
    (u.zadehMap f hf : X → unitInterval) = fun y ↦ sSup (u '' (f ⁻¹' {y})) := rfl

/-- Pointwise evaluation of `NormalFuzzySet.zadehMap`. -/
@[simp, grind =]
lemma zadehMap_apply (f : X → X) (hf : Continuous f) (u : NormalFuzzySet X) (y : X) :
    u.zadehMap f hf y = sSup (u '' (f ⁻¹' {y})) := rfl

/-- Commutation of Zadeh's extension with $\alpha$-level cuts:
`(u.zadehMap f hf).levelCut α = f '' (u.levelCut α)` for every `α : unitInterval`. -/
@[simp, grind =]
theorem levelCut_zadehMap {f : X → X} {hf : Continuous f} (u : NormalFuzzySet X)
    (α : unitInterval) : (u.zadehMap f hf).levelCut α = f '' (u.levelCut α) := by
  by_cases hα : α = 0
  · subst hα; rw [levelCut_zero, levelCut_zero, zeroCut_def]; exact zadehMap_zeroCut_eq hf u
  · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
    rw [levelCut_of_pos _ hαpos]; ext y; exact zadehMap_le_iff hf u hαpos y

/-- Commutation of Zadeh's extension with compact level cuts in
`TopologicalSpace.NonemptyCompacts X`. -/
@[simp, grind =] theorem levelCompact_zadehMap {f : X → X} {hf : Continuous f}
    (u : NormalFuzzySet X) (α : unitInterval) :
    (u.zadehMap f hf).levelCompact α =
      TopologicalSpace.NonemptyCompacts.map f hf (u.levelCompact α) :=
  TopologicalSpace.NonemptyCompacts.ext (levelCut_zadehMap u α)

/-- Zadeh's extension maps characteristic normal fuzzy sets to characteristic normal fuzzy sets of
the image compact set. -/
@[simp, grind =] theorem zadehMap_ofCompact {f : X → X} {hf : Continuous f}
    (K : TopologicalSpace.NonemptyCompacts X) :
    (ofCompact K).zadehMap f hf = ofCompact (TopologicalSpace.NonemptyCompacts.map f hf K) :=
  ext_levelCut_iff.mpr fun α _ ↦ by simp

/-- Identity law for Zadeh's extension on normal fuzzy sets. -/
@[simp, grind =] theorem zadehMap_id (u : NormalFuzzySet X) : u.zadehMap id continuous_id = u :=
  ext_levelCut_iff.mpr fun α _ ↦ by simp

/-- Composition law for Zadeh's extension on normal fuzzy sets. -/
theorem zadehMap_comp (g f : X → X) (hg : Continuous g) (hf : Continuous f)
    (u : NormalFuzzySet X) :
    u.zadehMap (g ∘ f) (hg.comp hf) = (u.zadehMap f hf).zadehMap g hg :=
  ext_levelCut_iff.mpr fun α _ ↦ by simp [Set.image_image]

/-- Iteration law for Zadeh's extension on normal fuzzy sets. -/
@[simp, grind =] theorem zadehMap_iterate (f : X → X) (hf : Continuous f) (n : ℕ)
    (u : NormalFuzzySet X) :
    (zadehMap f hf)^[n] u = u.zadehMap (f^[n]) (hf.iterate n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← zadehMap_comp]
    exact ext_levelCut_iff.mpr fun α _ ↦ by
      simp only [levelCut_zadehMap, Function.comp_apply]
      congr 1; funext a
      exact (Function.iterate_succ_apply' f n a).symm.trans (Function.iterate_succ_apply f n a)

end HausdorffConstructions

end NormalFuzzySet

/-! ### Part 4: Concrete `[Nontrivial]` Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{R}$: the continuous tent membership function
$x \mapsto \max(0, 1 - |x|)$ defines a nontrivial normal upper-semicontinuous fuzzy set. -/
theorem exists_nontrivial_normalFuzzySet :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (u : NormalFuzzySet X),
      ∃ x y : X, x ≠ y ∧ u x = 1 ∧ u y = 0 := by
  let f : ℝ → unitInterval := fun x ↦
    ⟨max 0 (1 - |x|), le_max_left 0 _, max_le zero_le_one (sub_le_self 1 (abs_nonneg x))⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.sub continuous_abs)) _
  have hsupp : {x : ℝ | (0 : unitInterval) < f x} = Ioo (-1 : ℝ) 1 := by
    ext x; simp only [mem_ofPred_eq, ← unitInterval.coe_pos, mem_Ioo, f]
    rw [lt_max_iff]; simp [sub_pos, abs_lt]
  have hcomp : IsCompact (closure {x : ℝ | (0 : unitInterval) < f x}) := by
    rw [hsupp, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact isCompact_Icc
  let u : NormalFuzzySet ℝ :=
    ⟨f, hf_cont.upperSemicontinuous, hcomp, ⟨0, Subtype.ext (by simp [f])⟩⟩
  refine ⟨ℝ, inferInstance, inferInstance, u, 0, 2, by norm_num, ?_, ?_⟩
  · change f 0 = 1; exact Subtype.ext (by simp [f])
  · change f 2 = 0; exact Subtype.ext (by norm_num [f])

/-- Independence witness on $\mathbb{R}$: the open-interval indicator $\chi_{(0, 1)}$ has compact
support closure $[0, 1]$ and nonempty $1$-core, yet fails `UpperSemicontinuous`. -/
theorem exists_nontrivial_not_upperSemicontinuous :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (f : X → unitInterval),
      IsCompact (closure {x : X | 0 < f x}) ∧ {x : X | f x = 1}.Nonempty ∧
        ¬ UpperSemicontinuous f := by
  let f : ℝ → unitInterval := (Ioo (0 : ℝ) 1).indicator fun _ ↦ 1
  have hsupp : {x : ℝ | (0 : unitInterval) < f x} = Ioo (0 : ℝ) 1 := by
    ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx]
  have hcomp : IsCompact (closure {x : ℝ | (0 : unitInterval) < f x}) := by
    rw [hsupp, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact isCompact_Icc
  have hne : {x : ℝ | f x = 1}.Nonempty :=
    ⟨1 / 2, by simp only [mem_ofPred_eq, f]; rw [indicator_of_mem]; constructor <;> norm_num⟩
  refine ⟨ℝ, inferInstance, inferInstance, f, hcomp, hne, fun husc ↦ ?_⟩
  have hpre : f ⁻¹' Ici 1 = Ioo (0 : ℝ) 1 := by
    ext x; by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx]
  have hclosed : IsClosed (Ioo (0 : ℝ) 1) := hpre ▸ husc.isClosed_preimage 1
  have h0_mem : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [← hclosed.closure_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  exact h0_mem.1.false

/-- Independence witness on $\mathbb{R}$: the constant function $1$ is upper semicontinuous and has
nonempty $1$-core, yet fails `IsCompact (closure {x : ℝ | 0 < f x})`. -/
theorem exists_nontrivial_not_isCompact_zeroCut :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (f : X → unitInterval),
      UpperSemicontinuous f ∧ {x : X | f x = 1}.Nonempty ∧
        ¬ IsCompact (closure {x : X | 0 < f x}) := by
  let f : ℝ → unitInterval := fun _ ↦ 1
  have hsupp : {x : ℝ | (0 : unitInterval) < f x} = univ := by ext x; simp [f]
  refine ⟨ℝ, inferInstance, inferInstance, f, upperSemicontinuous_const, ⟨0, rfl⟩, ?_⟩
  rw [hsupp, closure_univ, isCompact_univ_iff]; exact not_compactSpace_iff.mpr inferInstance

/-- Independence witness on $\mathbb{R}$: the half-height indicator $\frac{1}{2}\chi_{[0, 1]}$ is
upper semicontinuous with compact support closure $[0, 1]$, yet fails normality
`{x : ℝ | f x = 1}.Nonempty`. -/
theorem exists_nontrivial_not_nonempty_oneCut :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (f : X → unitInterval),
      UpperSemicontinuous f ∧ IsCompact (closure {x : X | 0 < f x}) ∧
        ¬ {x : X | f x = 1}.Nonempty := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : ℝ → unitInterval := (Icc (0 : ℝ) 1).indicator fun _ ↦ half
  have hhalf_pos : (0 : unitInterval) < half := by rw [← unitInterval.coe_pos]; norm_num [half]
  have hsupp : {x : ℝ | (0 : unitInterval) < f x} = Icc (0 : ℝ) 1 := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [f, hx, hhalf_pos]
  have hcomp : IsCompact (closure {x : ℝ | (0 : unitInterval) < f x}) := by
    rw [hsupp, isClosed_Icc.closure_eq]; exact isCompact_Icc
  refine ⟨ℝ, inferInstance, inferInstance, f,
    isClosed_Icc.upperSemicontinuous_indicator unitInterval.nonneg', hcomp, ?_⟩
  rintro ⟨x, hx⟩
  by_cases hmem : x ∈ Icc (0 : ℝ) 1
  · simp only [mem_ofPred_eq, f, indicator_of_mem hmem] at hx
    have hval := congrArg Subtype.val hx; norm_num [half] at hval
  · simp [f, hmem] at hx

end Witnesses

end FuzzySet
