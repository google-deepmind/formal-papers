module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Topology.MetricSpace.Completion
public import TauCeti.MeasureTheory.SetAlgebra

import TauCeti.MeasureTheory.Measure.AddContent.Basic
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff
import TauCeti.Order.SymmDiff

/-!
# Premeasure Boolean Metric Spaces, Cauchy Closure, and Sequential Completion

This module develops foundational infrastructure for the completion-based approach to Carathéodory
extension from a finite countably additive content on $\Omega \subseteq \mathcal{P}(X)$:

1. **Countably additive and finite contents
   (`PaperLib.MeasureTheory.AddContent.IsCountablyAdditive`,
   `PaperLib.MeasureTheory.AddContent.IsFinite`)**: equivalence between countable additivity and
   $\sigma$-subadditivity on any set algebra $\Omega$, boundedness of finite contents, the induced
   outer measure `PaperLib.MeasureTheory.AddContent.outerMeasure`, and its Carathéodory measure
   `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure` (finite when the content is finite).
2. **The `PremeasureSet` Boolean algebra and Fréchet–Nikodym pseudometric
   (`PaperLib.MeasureTheory.PremeasureSet`)**: $\Omega$ forms a `BooleanAlgebra` carrying an
   unconditional `PseudoEMetricSpace` structure $d^*(A, B) = m(A \triangle B)$ and, under
   `[PaperLib.MeasureTheory.AddContent.IsFinite m]`, a compatible `PseudoMetricSpace` structure
   $d_m(A, B) = m(A \triangle B)$ in $\mathbb{R}$, with isometric complementation, $2$-Lipschitz
   binary Boolean operations, $1$-Lipschitz mass evaluation, and the joint union bound
   `PaperLib.MeasureTheory.PremeasureSet.dist_sup_sup_le`.
3. **Cauchy-approximation closure (`PaperLib.MeasureTheory.AddContent.cauchyClosure`,
   $\widetilde{\mathbf{S}}$)**: equivalence
   `PaperLib.MeasureTheory.AddContent.mem_cauchyClosure_iff_isCaratheodory` between the
   $\mu^*$-closure of Cauchy sequences in `PaperLib.MeasureTheory.PremeasureSet` and Carathéodory
   measurability, together with limit mass continuity, closure as a set algebra, and measurable-set
   characterization.
4. **Sequential characterization of `UniformSpace.Completion`
   (`PaperLib.UniformSpace.Completion.ofCauchySeq`)**: realization of elements of
   `UniformSpace.Completion α` as limits of Cauchy sequences in `[PseudoMetricSpace α]`, equality
   and distance limit characterizations, and sequential functoriality for `Completion.map`,
   `Completion.map₂`, and `Completion.extension`.
5. **Measure restrictions and concrete witnesses**: restriction
   `PaperLib.MeasureTheory.Measure.toAddContent` of any measure to an additive content, finite
   countably additive Lebesgue restriction on $[0, 1]$, infinite Lebesgue content on $\mathbb{R}$,
   and the finite non-countably-additive finite-cofinite content on $\mathbb{N}$.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.AddContent.IsCountablyAdditive`,
  `PaperLib.MeasureTheory.AddContent.IsFinite`,
  `PaperLib.MeasureTheory.AddContent.outerMeasure`,
  `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure`
- `PaperLib.MeasureTheory.PremeasureSet`,
  `PaperLib.MeasureTheory.PremeasureSet.instBooleanAlgebra`,
  `PaperLib.MeasureTheory.PremeasureSet.instPseudoEMetricSpace`,
  `PaperLib.MeasureTheory.PremeasureSet.instPseudoMetricSpace`
- `PaperLib.MeasureTheory.AddContent.cauchyClosure`
- `PaperLib.UniformSpace.Completion.ofCauchySeq`
- `PaperLib.MeasureTheory.Measure.toAddContent`

## Main results

- `PaperLib.MeasureTheory.AddContent.isCountablyAdditive_iff_isSigmaSubadditive`,
  `PaperLib.MeasureTheory.AddContent.outerMeasure_apply_of_mem`,
  `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure_apply_of_mem`
- `PaperLib.MeasureTheory.PremeasureSet.isometry_compl`,
  `PaperLib.MeasureTheory.PremeasureSet.lipschitzWith_sup`,
  `PaperLib.MeasureTheory.PremeasureSet.lipschitzWith_measureReal`,
  `PaperLib.MeasureTheory.PremeasureSet.dist_sup_sup_le`
- `PaperLib.MeasureTheory.AddContent.mem_cauchyClosure_iff_isCaratheodory`,
  `PaperLib.MeasureTheory.AddContent.tendsto_measure_of_mem_cauchyClosure`,
  `PaperLib.MeasureTheory.AddContent.isSetAlgebra_cauchyClosure`,
  `PaperLib.MeasureTheory.AddContent.measurableSet_caratheodory_iff_mem_cauchyClosure`
- `PaperLib.UniformSpace.Completion.tendsto_ofCauchySeq`,
  `PaperLib.UniformSpace.Completion.ofCauchySeq_eq_iff`,
  `PaperLib.UniformSpace.Completion.dist_ofCauchySeq`,
  `PaperLib.UniformSpace.Completion.exists_cauchySeq`,
  `PaperLib.UniformSpace.Completion.ofCauchySeq_const`,
  `PaperLib.UniformSpace.Completion.map_ofCauchySeq`,
  `PaperLib.UniformSpace.Completion.map₂_ofCauchySeq`,
  `PaperLib.UniformSpace.Completion.extension_ofCauchySeq`

## References

- Paul R. Halmos, *Measure Theory*, Springer-Verlag New York, 1950,
  `doi:10.1007/978-1-4684-9440-2`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`.
- Donald L. Cohn, *Measure Theory*, 2nd ed., Birkhäuser, Springer New York, 2013,
  `doi:10.1007/978-1-4614-6956-8`.
* Jun Tanaka, Peter F. McLoughlin, *Construction of A Lattice on the completion space of an
  algebra and an isomorphism to its Caratheodory Extension*, arXiv:0806.2940 (2008) (source
  licensed under CC BY 3.0).
-/

public section

open scoped ENNReal symmDiff Topology NNReal Function
open Set Filter

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-! ### 1. Countably Additive and Finite Contents on Set Algebras -/

namespace AddContent

section CountableAndFinite

variable {X : Type*} {Ω : Set (Set X)}

/-- An additive content $m : \Omega \to [0, \infty]$ is *countably additive* if for every
pairwise disjoint sequence $(f_n)$ in $\Omega$ whose union $\bigcup_n f_n$ lies in $\Omega$,
$m(\bigcup_n f_n) = \sum_{n=0}^\infty m(f_n)$. -/
@[expose] def IsCountablyAdditive (m : AddContent ℝ≥0∞ Ω) : Prop :=
  ∀ f : ℕ → Set X, (∀ n, f n ∈ Ω) → Pairwise (Disjoint on f) → (⋃ n, f n) ∈ Ω →
    m (⋃ n, f n) = ∑' n, m (f n)

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.IsCountablyAdditive`. -/
lemma isCountablyAdditive_def (m : AddContent ℝ≥0∞ Ω) :
    IsCountablyAdditive m =
      (∀ f : ℕ → Set X, (∀ n, f n ∈ Ω) → Pairwise (Disjoint on f) → (⋃ n, f n) ∈ Ω →
        m (⋃ n, f n) = ∑' n, m (f n)) := rfl

/-- Characterization of `PaperLib.MeasureTheory.AddContent.IsCountablyAdditive`. -/
@[grind =]
lemma isCountablyAdditive_iff {m : AddContent ℝ≥0∞ Ω} :
    IsCountablyAdditive m ↔
      ∀ f : ℕ → Set X, (∀ n, f n ∈ Ω) → Pairwise (Disjoint on f) → (⋃ n, f n) ∈ Ω →
        m (⋃ n, f n) = ∑' n, m (f n) := Iff.rfl

/-- On a set algebra, every countably additive content is $\sigma$-subadditive. -/
theorem IsCountablyAdditive.isSigmaSubadditive {m : AddContent ℝ≥0∞ Ω}
    (hm : IsCountablyAdditive m) (hΩ : IsSetAlgebra Ω) : m.IsSigmaSubadditive :=
  isSigmaSubadditive_of_addContent_iUnion_eq_tsum hΩ.isSetRing fun f hf hUf hd ↦ hm f hf hd hUf

/-- On a set algebra $\Omega$, an additive content $m : \Omega \to [0, \infty]$ is countably
additive if and only if it is $\sigma$-subadditive. -/
theorem isCountablyAdditive_iff_isSigmaSubadditive {m : AddContent ℝ≥0∞ Ω}
    (hΩ : IsSetAlgebra Ω) : IsCountablyAdditive m ↔ m.IsSigmaSubadditive :=
  ⟨fun hm ↦ hm.isSigmaSubadditive hΩ, fun hm f hf hd hUf ↦
    addContent_iUnion_eq_tsum_of_disjoint_of_IsSigmaSubadditive
      hΩ.isSetRing.isSetSemiring hm f hf hUf hd⟩

/-- An additive content $m : \Omega \to [0, \infty]$ is *finite* if the ambient space has finite
content $m(X) \ne \infty$. -/
class IsFinite (m : AddContent ℝ≥0∞ Ω) : Prop where
  /-- The ambient space has finite content. -/
  univ_ne_top : m Set.univ ≠ ∞

/-- Characterization of `PaperLib.MeasureTheory.AddContent.IsFinite`. -/
@[grind =]
lemma isFinite_iff {m : AddContent ℝ≥0∞ Ω} : IsFinite m ↔ m Set.univ ≠ ∞ :=
  ⟨fun h ↦ h.univ_ne_top, fun h ↦ ⟨h⟩⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.IsFinite`. -/
lemma isFinite_def (m : AddContent ℝ≥0∞ Ω) : IsFinite m = (m Set.univ ≠ ∞) :=
  propext isFinite_iff

/-- Every set in a set algebra has finite content under a finite additive content. -/
lemma IsFinite.ne_top_of_mem {m : AddContent ℝ≥0∞ Ω} [IsFinite m] (hΩ : IsSetAlgebra Ω)
    {s : Set X} (hs : s ∈ Ω) : m s ≠ ∞ :=
  ne_top_of_le_ne_top (IsFinite.univ_ne_top (m := m))
    (addContent_mono hΩ.isSetRing.isSetSemiring hs hΩ.univ_mem (subset_univ s))

/-- On a set algebra $\Omega$, an additive content is finite if and only if it takes finite values
on every set in $\Omega$. -/
theorem isFinite_iff_forall_ne_top {m : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω) :
    IsFinite m ↔ ∀ s ∈ Ω, m s ≠ ∞ :=
  ⟨fun _ _ hs ↦ IsFinite.ne_top_of_mem hΩ hs, fun h ↦ ⟨h _ hΩ.univ_mem⟩⟩

end CountableAndFinite

section OuterMeasureAndCaratheodory

variable {X : Type*} {Ω : Set (Set X)}

/-- The Carathéodory outer measure induced by an additive content $m$ on a set algebra $\Omega$. -/
@[expose] noncomputable def outerMeasure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) :
    OuterMeasure X :=
  inducedOuterMeasure (fun x _ ↦ m x) hΩ.empty_mem addContent_empty

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.outerMeasure`. -/
lemma outerMeasure_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) :
    outerMeasure hΩ m = inducedOuterMeasure (fun x _ ↦ m x) hΩ.empty_mem addContent_empty := rfl

/-- For a $\sigma$-subadditive content $m$ on a set algebra $\Omega$, the induced outer measure
agrees with $m$ on every set in $\Omega$. -/
@[simp, grind =]
theorem outerMeasure_apply_of_mem {m : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω)
    (hmσ : m.IsSigmaSubadditive) {s : Set X} (hs : s ∈ Ω) : outerMeasure hΩ m s = m s :=
  _root_.MeasureTheory.AddContent.inducedOuterMeasure_eq hΩ.isSetRing.isSetSemiring m hmσ hs

/-- For a $\sigma$-subadditive content $m$ on a set algebra $\Omega$, the induced outer measure of
the ambient space equals $m(X)$. -/
theorem outerMeasure_univ_eq {m : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω)
    (hmσ : m.IsSigmaSubadditive) : outerMeasure hΩ m Set.univ = m Set.univ :=
  outerMeasure_apply_of_mem hΩ hmσ hΩ.univ_mem

/-- Every set in the set algebra $\Omega$ is Carathéodory measurable with respect to
`PaperLib.MeasureTheory.AddContent.outerMeasure hΩ m`. -/
theorem isCaratheodory_outerMeasure_of_mem (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {s : Set X} (hs : s ∈ Ω) : (outerMeasure hΩ m).IsCaratheodory s :=
  _root_.MeasureTheory.AddContent.isCaratheodory_inducedOuterMeasure_of_mem
    hΩ.isSetRing.isSetSemiring m hs

/-- On every set in $\Omega$, `PaperLib.MeasureTheory.AddContent.outerMeasure hΩ m` is bounded
above by $m$. -/
theorem outerMeasure_le_of_mem (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    {s : Set X} (hs : s ∈ Ω) : outerMeasure hΩ m s ≤ m s :=
  le_inducedOuterMeasure.mp le_rfl s hs

/-- Under `[IsFinite m]`, `PaperLib.MeasureTheory.AddContent.outerMeasure hΩ m` is everywhere
finite on all subsets of $X$. -/
theorem outerMeasure_ne_top (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m]
    (s : Set X) : outerMeasure hΩ m s ≠ ∞ :=
  ne_top_of_le_ne_top (IsFinite.univ_ne_top (m := m))
    (((outerMeasure hΩ m).mono (subset_univ s)).trans (outerMeasure_le_of_mem hΩ m hΩ.univ_mem))

/-- The Carathéodory measure on the $\sigma$-algebra of Carathéodory-measurable sets induced by a
$\sigma$-subadditive content $m$ on a set algebra $\Omega$. -/
@[expose] noncomputable def caratheodoryMeasure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    (hmσ : m.IsSigmaSubadditive) : @Measure X (outerMeasure hΩ m).caratheodory :=
  m.measureCaratheodory hΩ.isSetRing.isSetSemiring hmσ

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure`. -/
lemma caratheodoryMeasure_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    (hmσ : m.IsSigmaSubadditive) :
    caratheodoryMeasure hΩ m hmσ = m.measureCaratheodory hΩ.isSetRing.isSetSemiring hmσ := rfl

/-- On every subset of $X$, `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure` agrees with
`PaperLib.MeasureTheory.AddContent.outerMeasure`. -/
@[simp]
lemma caratheodoryMeasure_apply_eq_outerMeasure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    (hmσ : m.IsSigmaSubadditive) (s : Set X) :
    caratheodoryMeasure hΩ m hmσ s = outerMeasure hΩ m s := rfl

/-- On every set in $\Omega$, `PaperLib.MeasureTheory.AddContent.caratheodoryMeasure` agrees with
$m$. -/
@[simp high, grind =]
theorem caratheodoryMeasure_apply_of_mem {m : AddContent ℝ≥0∞ Ω} (hΩ : IsSetAlgebra Ω)
    (hmσ : m.IsSigmaSubadditive) {s : Set X} (hs : s ∈ Ω) :
    caratheodoryMeasure hΩ m hmσ s = m s :=
  m.measureCaratheodory_eq hΩ.isSetRing.isSetSemiring hmσ hs

/-- The Carathéodory extension measure of a finite $\sigma$-subadditive content is finite. -/
instance instIsFiniteMeasureCaratheodoryMeasure {hΩ : IsSetAlgebra Ω}
    {m : AddContent ℝ≥0∞ Ω} [IsFinite m] {hmσ : m.IsSigmaSubadditive} :
    @IsFiniteMeasure X (outerMeasure hΩ m).caratheodory (caratheodoryMeasure hΩ m hmσ) where
  measure_univ_lt_top := by
    rw [caratheodoryMeasure_apply_of_mem hΩ hmσ hΩ.univ_mem]
    exact (IsFinite.univ_ne_top (m := m)).lt_top

end OuterMeasureAndCaratheodory

end AddContent

/-! ### 2. The `PremeasureSet` Boolean Algebra and Fréchet–Nikodym Pseudometric -/

/-- Elements of a set algebra $\Omega$ paired with the data of an additive content $m$ on $\Omega$,
serving as the carrier for the Boolean algebra and Fréchet–Nikodym pseudometric space. -/
@[ext]
structure PremeasureSet {X : Type*} {Ω : Set (Set X)} (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) where
  /-- The underlying subset of $X$. -/
  set : Set X
  /-- Membership of the underlying subset in $\Omega$. -/
  mem : set ∈ Ω

namespace PremeasureSet

section BooleanAlgebra

variable {X : Type*} {Ω : Set (Set X)} {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω}

private lemma symmDiff_mem_of_mem (hΩ : IsSetAlgebra Ω) {A B : Set X} (hA : A ∈ Ω) (hB : B ∈ Ω) :
    A ∆ B ∈ Ω :=
  hΩ.union_mem (hΩ.sdiff_mem hA hB) (hΩ.sdiff_mem hB hA)

/-- `PaperLib.MeasureTheory.PremeasureSet hΩ m` forms a Boolean algebra ordered by set
inclusion. -/
instance instBooleanAlgebra : BooleanAlgebra (PremeasureSet hΩ m) where
  sup A B := ⟨A.set ∪ B.set, hΩ.union_mem A.mem B.mem⟩
  inf A B := ⟨A.set ∩ B.set, hΩ.inter_mem A.mem B.mem⟩
  le A B := A.set ⊆ B.set
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := PremeasureSet.ext (Subset.antisymm h₁ h₂)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  le_sup_inf A B C := (union_inter_distrib_left A.set B.set C.set).ge
  top := ⟨Set.univ, hΩ.univ_mem⟩
  bot := ⟨∅, hΩ.empty_mem⟩
  le_top _ := subset_univ _
  bot_le _ := empty_subset _
  compl A := ⟨A.setᶜ, hΩ.compl_mem A.mem⟩
  sdiff A B := ⟨A.set \ B.set, hΩ.sdiff_mem A.mem B.mem⟩
  himp A B := ⟨B.set ∪ A.setᶜ, hΩ.union_mem B.mem (hΩ.compl_mem A.mem)⟩
  inf_compl_le_bot A := (inter_compl_self A.set).le
  top_le_sup_compl A := (union_compl_self A.set).ge
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- `PaperLib.MeasureTheory.PremeasureSet hΩ m` is inhabited by $\bot = \emptyset$. -/
instance instInhabited : Inhabited (PremeasureSet hΩ m) := ⟨⊥⟩

/-- The underlying set of $\bot$ in `PaperLib.MeasureTheory.PremeasureSet hΩ m` is
$\emptyset$. -/
@[simp, grind =] lemma bot_set : (⊥ : PremeasureSet hΩ m).set = ∅ := rfl

/-- The underlying set of $\top$ in `PaperLib.MeasureTheory.PremeasureSet hΩ m` is
`Set.univ`. -/
@[simp, grind =] lemma top_set : (⊤ : PremeasureSet hΩ m).set = Set.univ := rfl

/-- The underlying set of $A^c$ is the complement of `A.set`. -/
@[simp, grind =] lemma compl_set (A : PremeasureSet hΩ m) : (Aᶜ).set = A.setᶜ := rfl

/-- The underlying set of $A \sqcup B$ is `A.set ∪ B.set`. -/
@[simp, grind =] lemma sup_set (A B : PremeasureSet hΩ m) : (A ⊔ B).set = A.set ∪ B.set := rfl

/-- The underlying set of $A \sqcap B$ is `A.set ∩ B.set`. -/
@[simp, grind =] lemma inf_set (A B : PremeasureSet hΩ m) : (A ⊓ B).set = A.set ∩ B.set := rfl

/-- The underlying set of $A \setminus B$ is `A.set \ B.set`. -/
@[simp, grind =] lemma sdiff_set (A B : PremeasureSet hΩ m) : (A \ B).set = A.set \ B.set := rfl

/-- The underlying set of $A \triangle B$ is `A.set ∆ B.set`. -/
@[simp, grind =] lemma symmDiff_set (A B : PremeasureSet hΩ m) :
    (A ∆ B).set = A.set ∆ B.set := rfl

/-- The partial order on `PaperLib.MeasureTheory.PremeasureSet hΩ m` is inclusion of underlying
sets. -/
@[simp, grind =] lemma le_iff_subset {A B : PremeasureSet hΩ m} : A ≤ B ↔ A.set ⊆ B.set := Iff.rfl

/-- When $X$ is nonempty, $\bot = \emptyset$ and $\top = X$ are distinct. -/
instance instNontrivial [Nonempty X] : Nontrivial (PremeasureSet hΩ m) :=
  ⟨⟨⊥, ⊤, fun h ↦ ‹Nonempty X›.elim fun x ↦ by
    have hx : x ∈ (⊤ : PremeasureSet hΩ m).set := trivial
    rw [← h, bot_set] at hx; exact hx⟩⟩

end BooleanAlgebra

section EMetric

variable {X : Type*} {Ω : Set (Set X)} {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω}

/-- Unconditional extended pseudometric $d^*(A, B) = m(A \triangle B)$ on
`PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (PremeasureSet hΩ m) where
  edist A B := m (A.set ∆ B.set)
  edist_self A := by simp [symmDiff_self]
  edist_comm A B := by rw [symmDiff_comm]
  edist_triangle A B C := by
    have hAC : A.set ∆ C.set ∈ Ω := symmDiff_mem_of_mem hΩ A.mem C.mem
    have hAB : A.set ∆ B.set ∈ Ω := symmDiff_mem_of_mem hΩ A.mem B.mem
    have hBC : B.set ∆ C.set ∈ Ω := symmDiff_mem_of_mem hΩ B.mem C.mem
    exact (addContent_mono hΩ.isSetRing.isSetSemiring hAC (hΩ.union_mem hAB hBC)
      (symmDiff_triangle A.set B.set C.set)).trans (addContent_union_le hΩ.isSetRing hAB hBC)

/-- Extended distance in `PaperLib.MeasureTheory.PremeasureSet hΩ m` equals
$m(A \triangle B)$. -/
lemma edist_eq (A B : PremeasureSet hΩ m) : edist A B = m (A.set ∆ B.set) := rfl

/-- Extended distance from $A$ to $\bot = \emptyset$ equals $m(A)$. -/
@[simp, grind =]
lemma edist_bot_right (A : PremeasureSet hΩ m) : edist A ⊥ = m A.set := by
  simp [edist_eq, Set.symmDiff_def]

/-- Extended distance from $\bot = \emptyset$ to $A$ equals $m(A)$. -/
@[simp, grind =]
lemma edist_bot_left (A : PremeasureSet hΩ m) : edist ⊥ A = m A.set := by
  rw [edist_comm, edist_bot_right]

/-- Complementation $A \mapsto A^c$ on `PaperLib.MeasureTheory.PremeasureSet hΩ m` is an
isometry. -/
theorem isometry_compl : Isometry (fun A : PremeasureSet hΩ m ↦ Aᶜ) := fun A B ↦ by
  simp [edist_eq]

private lemma edist_pair_le_two_mul_edist {p q : PremeasureSet hΩ m × PremeasureSet hΩ m}
    {S : Set X} (hS : S ∈ Ω) (hsub : S ⊆ (p.1.set ∆ q.1.set) ∪ (p.2.set ∆ q.2.set)) :
    m S ≤ (2 : ℝ≥0) * edist p q := by
  have h1 : m S ≤ edist p.1 q.1 + edist p.2 q.2 :=
    (addContent_mono hΩ.isSetRing.isSetSemiring hS
      (hΩ.union_mem (symmDiff_mem_of_mem hΩ p.1.mem q.1.mem)
        (symmDiff_mem_of_mem hΩ p.2.mem q.2.mem)) hsub).trans
      (addContent_union_le hΩ.isSetRing (symmDiff_mem_of_mem hΩ p.1.mem q.1.mem)
        (symmDiff_mem_of_mem hΩ p.2.mem q.2.mem))
  have hmax : edist p.1 q.1 + edist p.2 q.2 ≤ edist p q + edist p q :=
    add_le_add (le_max_left _ _) (le_max_right _ _)
  simpa [two_mul] using h1.trans hmax

/-- Binary union $(A, B) \mapsto A \cup B$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureSet hΩ m × PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem lipschitzWith_sup :
    LipschitzWith 2 (fun p : PremeasureSet hΩ m × PremeasureSet hΩ m ↦ p.1 ⊔ p.2) :=
  fun p q ↦ edist_pair_le_two_mul_edist (hΩ := hΩ) (m := m)
    (symmDiff_mem_of_mem hΩ (p.1 ⊔ p.2).mem (q.1 ⊔ q.2).mem) union_symmDiff_union_subset

/-- Binary intersection $(A, B) \mapsto A \cap B$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureSet hΩ m × PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem lipschitzWith_inf :
    LipschitzWith 2 (fun p : PremeasureSet hΩ m × PremeasureSet hΩ m ↦ p.1 ⊓ p.2) :=
  fun p q ↦ edist_pair_le_two_mul_edist (hΩ := hΩ) (m := m)
    (symmDiff_mem_of_mem hΩ (p.1 ⊓ p.2).mem (q.1 ⊓ q.2).mem) fun _ hx ↦ by
      simp only [inf_set, Set.mem_symmDiff, mem_inter_iff, mem_union] at hx ⊢; tauto

/-- Set difference $(A, B) \mapsto A \setminus B$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureSet hΩ m × PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem lipschitzWith_sdiff :
    LipschitzWith 2 (fun p : PremeasureSet hΩ m × PremeasureSet hΩ m ↦ p.1 \ p.2) :=
  fun p q ↦ edist_pair_le_two_mul_edist (hΩ := hΩ) (m := m)
    (symmDiff_mem_of_mem hΩ (p.1 \ p.2).mem (q.1 \ q.2).mem) fun _ hx ↦ by
      simp only [sdiff_set, Set.mem_symmDiff, Set.mem_sdiff, mem_union] at hx ⊢; tauto

/-- Symmetric difference $(A, B) \mapsto A \triangle B$ is $2$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureSet hΩ m × PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem lipschitzWith_symmDiff :
    LipschitzWith 2 (fun p : PremeasureSet hΩ m × PremeasureSet hΩ m ↦ p.1 ∆ p.2) :=
  fun p q ↦ edist_pair_le_two_mul_edist (hΩ := hΩ) (m := m)
    (symmDiff_mem_of_mem hΩ (p.1 ∆ p.2).mem (q.1 ∆ q.2).mem) <| by
      simp only [symmDiff_set]; rw [symmDiff_symmDiff_symmDiff_comm]; exact symmDiff_subset_union

end EMetric

section Metric

variable {X : Type*} {Ω : Set (Set X)} {hΩ : IsSetAlgebra Ω} {m : AddContent ℝ≥0∞ Ω}
  [AddContent.IsFinite m]

/-- For a finite additive content $m$, `PaperLib.MeasureTheory.PremeasureSet hΩ m` carries the
Fréchet–Nikodym pseudometric $d_m(A, B) = m(A \triangle B).\mathrm{toReal}$, compatible with
`edist` and the uniform structure of `instPseudoEMetricSpace`. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (PremeasureSet hΩ m) :=
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist
    (fun A B ↦ (m (A.set ∆ B.set)).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg)
    fun A B ↦ (ENNReal.ofReal_toReal (AddContent.IsFinite.ne_top_of_mem hΩ
      (hΩ.union_mem (hΩ.sdiff_mem A.mem B.mem) (hΩ.sdiff_mem B.mem A.mem)))).symm

/-- Distance in `PaperLib.MeasureTheory.PremeasureSet hΩ m` equals $m(A \triangle B)$ in
$\mathbb{R}$. -/
lemma dist_eq (A B : PremeasureSet hΩ m) : dist A B = (m (A.set ∆ B.set)).toReal := rfl

/-- Distance from $A$ to $\bot = \emptyset$ equals $m(A)$ in $\mathbb{R}$. -/
@[simp, grind =]
lemma dist_bot_right (A : PremeasureSet hΩ m) : dist A ⊥ = (m A.set).toReal := by
  simp [dist_eq, Set.symmDiff_def]

/-- Distance from $\bot = \emptyset$ to $A$ equals $m(A)$ in $\mathbb{R}$. -/
@[simp, grind =]
lemma dist_bot_left (A : PremeasureSet hΩ m) : dist ⊥ A = (m A.set).toReal := by
  rw [dist_comm, dist_bot_right]

/-- For a $\sigma$-subadditive finite content, distance in
`PaperLib.MeasureTheory.PremeasureSet hΩ m` equals the outer measure of $A \triangle B$ in
$\mathbb{R}$. -/
theorem dist_eq_outerMeasure_symmDiff (hmσ : m.IsSigmaSubadditive) (A B : PremeasureSet hΩ m) :
    dist A B = (AddContent.outerMeasure hΩ m (A.set ∆ B.set)).toReal := by
  rw [dist_eq, AddContent.outerMeasure_apply_of_mem hΩ hmσ (symmDiff_mem_of_mem hΩ A.mem B.mem)]

/-- The real-valued mass map $A \mapsto m(A).\mathrm{toReal}$ is $1$-Lipschitz on
`PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
theorem lipschitzWith_measureReal :
    LipschitzWith 1 (fun A : PremeasureSet hΩ m ↦ (m A.set).toReal) := by
  have hle (A B : PremeasureSet hΩ m) : (m A.set).toReal ≤ dist A B + (m B.set).toReal := by
    have hAB : m (A.set ∆ B.set) ≠ ∞ :=
      AddContent.IsFinite.ne_top_of_mem hΩ (symmDiff_mem_of_mem hΩ A.mem B.mem)
    have hB : m B.set ≠ ∞ := AddContent.IsFinite.ne_top_of_mem hΩ B.mem
    have hsub : m A.set ≤ m (A.set ∆ B.set) + m B.set :=
      (addContent_mono hΩ.isSetRing.isSetSemiring A.mem
        (hΩ.union_mem (symmDiff_mem_of_mem hΩ A.mem B.mem) B.mem)
        (le_symmDiff_sup_right A.set B.set)).trans
        (addContent_union_le hΩ.isSetRing (symmDiff_mem_of_mem hΩ A.mem B.mem) B.mem)
    exact ENNReal.toReal_le_add hsub hAB hB
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [hle B A, dist_comm A B], by linarith [hle A B]⟩

/-- Joint union bound: $d_m(A_1 \cup A_2, A_3 \cup A_4) \le d_m(A_1, A_3) + d_m(A_2, A_4)$. -/
theorem dist_sup_sup_le (A₁ A₂ A₃ A₄ : PremeasureSet hΩ m) :
    dist (A₁ ⊔ A₂) (A₃ ⊔ A₄) ≤ dist A₁ A₃ + dist A₂ A₄ := by
  have h13 : m (A₁.set ∆ A₃.set) ≠ ∞ :=
    AddContent.IsFinite.ne_top_of_mem hΩ (symmDiff_mem_of_mem hΩ A₁.mem A₃.mem)
  have h24 : m (A₂.set ∆ A₄.set) ≠ ∞ :=
    AddContent.IsFinite.ne_top_of_mem hΩ (symmDiff_mem_of_mem hΩ A₂.mem A₄.mem)
  have hle : m ((A₁ ⊔ A₂).set ∆ (A₃ ⊔ A₄).set) ≤ m (A₁.set ∆ A₃.set) + m (A₂.set ∆ A₄.set) :=
    (addContent_mono hΩ.isSetRing.isSetSemiring
      (symmDiff_mem_of_mem hΩ (A₁ ⊔ A₂).mem (A₃ ⊔ A₄).mem)
      (hΩ.union_mem (symmDiff_mem_of_mem hΩ A₁.mem A₃.mem)
        (symmDiff_mem_of_mem hΩ A₂.mem A₄.mem))
      union_symmDiff_union_subset).trans
      (addContent_union_le hΩ.isSetRing (symmDiff_mem_of_mem hΩ A₁.mem A₃.mem)
        (symmDiff_mem_of_mem hΩ A₂.mem A₄.mem))
  exact ENNReal.toReal_le_add hle h13 h24

end Metric

end PremeasureSet

/-! ### 3. Cauchy-Approximation Closure and Carathéodory Equivalence -/

namespace AddContent

section CauchyClosure

variable {X : Type*} {Ω : Set (Set X)}

/-- The Cauchy-approximation closure $\widetilde{\mathbf{S}}$ associated with a finite additive
content $m$ on a set algebra $\Omega$: the family of subsets $S \subseteq X$ approximated in
outer measure by some Cauchy sequence $(B_n)$ in `PaperLib.MeasureTheory.PremeasureSet hΩ m`. -/
@[expose] def cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m] :
    Set (Set X) :=
  {S : Set X | ∃ B : ℕ → PremeasureSet hΩ m,
    CauchySeq B ∧ Tendsto (fun n ↦ (outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0)}

/-- Definitional unfolding of `PaperLib.MeasureTheory.AddContent.cauchyClosure`. -/
lemma cauchyClosure_def (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m] :
    cauchyClosure hΩ m = {S : Set X | ∃ B : ℕ → PremeasureSet hΩ m,
      CauchySeq B ∧ Tendsto (fun n ↦ (outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0)} :=
  rfl

/-- Membership characterization for `PaperLib.MeasureTheory.AddContent.cauchyClosure`. -/
@[grind =]
lemma mem_cauchyClosure_iff (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m]
    {S : Set X} :
    S ∈ cauchyClosure hΩ m ↔ ∃ B : ℕ → PremeasureSet hΩ m,
      CauchySeq B ∧ Tendsto (fun n ↦ (outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0) :=
  Iff.rfl

private lemma tendsto_outerMeasure_symmDiff_of_toReal {hΩ : IsSetAlgebra Ω}
    {m : AddContent ℝ≥0∞ Ω} [IsFinite m] {B : ℕ → Set X} {S : Set X}
    (h : Tendsto (fun n ↦ (outerMeasure hΩ m (B n ∆ S)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ outerMeasure hΩ m (B n ∆ S)) atTop (𝓝 0) := by
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (outerMeasure hΩ m (B n ∆ S)).toReal) atTop
      (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal h
  simpa [ENNReal.ofReal_toReal (outerMeasure_ne_top hΩ m _)] using hof

private lemma isCaratheodory_of_mem_cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [IsFinite m] {S : Set X} (hS : S ∈ cauchyClosure hΩ m) :
    (outerMeasure hΩ m).IsCaratheodory S := by
  rcases hS with ⟨B, _, hB_lim⟩
  let μ := outerMeasure hΩ m
  have hB_enn : Tendsto (fun n ↦ μ ((B n).set ∆ S)) atTop (𝓝 0) :=
    tendsto_outerMeasure_symmDiff_of_toReal hB_lim
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  have hbound (n : ℕ) : μ (T ∩ S) + μ (T \ S) ≤ μ T + (μ ((B n).set ∆ S) + μ ((B n).set ∆ S)) := by
    have hsub1 : T ∩ S ⊆ (T ∩ (B n).set) ∪ ((B n).set ∆ S) := fun x ⟨hxT, hxS⟩ ↦ by
      by_cases hxB : x ∈ (B n).set
      · exact Or.inl ⟨hxT, hxB⟩
      · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨hxS, hxB⟩))
    have hsub2 : T \ S ⊆ (T \ (B n).set) ∪ ((B n).set ∆ S) := fun x ⟨hxT, hxS⟩ ↦ by
      by_cases hxB : x ∈ (B n).set
      · exact Or.inr (mem_symmDiff.mpr (Or.inl ⟨hxB, hxS⟩))
      · exact Or.inl ⟨hxT, hxB⟩
    have h1 : μ (T ∩ S) ≤ μ (T ∩ (B n).set) + μ ((B n).set ∆ S) :=
      (μ.mono hsub1).trans (measure_union_le (μ := μ) (T ∩ (B n).set) ((B n).set ∆ S))
    have h2 : μ (T \ S) ≤ μ (T \ (B n).set) + μ ((B n).set ∆ S) :=
      (μ.mono hsub2).trans (measure_union_le (μ := μ) (T \ (B n).set) ((B n).set ∆ S))
    have hC := isCaratheodory_outerMeasure_of_mem hΩ m (B n).mem T
    calc μ (T ∩ S) + μ (T \ S)
      _ ≤ (μ (T ∩ (B n).set) + μ ((B n).set ∆ S)) + (μ (T \ (B n).set) + μ ((B n).set ∆ S)) :=
          add_le_add h1 h2
      _ = (μ (T ∩ (B n).set) + μ (T \ (B n).set)) + (μ ((B n).set ∆ S) + μ ((B n).set ∆ S)) := by
          ac_rfl
      _ = μ T + (μ ((B n).set ∆ S) + μ ((B n).set ∆ S)) := by rw [← hC]
  have htend : Tendsto (fun n ↦ μ T + (μ ((B n).set ∆ S) + μ ((B n).set ∆ S))) atTop
      (𝓝 (μ T)) := by
    simpa using tendsto_const_nhds.add (hB_enn.add hB_enn)
  exact ge_of_tendsto' htend hbound

private lemma exists_premeasureSet_outerMeasure_symmDiff_lt (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) [IsFinite m] {S : Set X} (hS : (outerMeasure hΩ m).IsCaratheodory S)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε_top : ε ≠ ∞) :
    ∃ A : PremeasureSet hΩ m, outerMeasure hΩ m (A.set ∆ S) ≤ ε + ε := by
  let μ := outerMeasure hΩ m
  have hS_ne_top : μ S ≠ ∞ := outerMeasure_ne_top hΩ m S
  have hμ_eq : μ S =
      ⨅ (f : ℕ → Set X) (_ : ∀ i, f i ∈ Ω) (_ : S ⊆ ⋃ i, f i),
        ∑' i, extend (fun x (_ : x ∈ Ω) ↦ m x) (f i) := by
    rw [show μ = OuterMeasure.ofFunction (extend (fun x (_ : x ∈ Ω) ↦ m x))
        (extend_empty hΩ.empty_mem addContent_empty) from rfl]
    exact OuterMeasure.ofFunction_eq_iInf_mem _ _ (P := (· ∈ Ω)) (fun _ ↦ extend_eq_top _) S
  have hlt : μ S < μ S + ε := ENNReal.lt_add_right hS_ne_top hε0.ne'
  conv_lhs at hlt => rw [hμ_eq]
  rw [iInf_lt_iff] at hlt
  rcases hlt with ⟨f, hlt⟩
  simp only [iInf_lt_iff] at hlt
  rcases hlt with ⟨hf, hSf, hsum_lt⟩
  have hsum_m : ∑' i, m (f i) < μ S + ε := by
    simpa [extend_eq _ (hf _)] using hsum_lt
  have hsum_ne_top : ∑' i, m (f i) ≠ ∞ :=
    (lt_trans hsum_m (ENNReal.add_lt_top.mpr ⟨hS_ne_top.lt_top, hε_top.lt_top⟩)).ne
  have hUS_lt : μ ((⋃ i, f i) \ S) < ε := by
    have hU_le : μ (⋃ i, f i) ≤ ∑' i, m (f i) :=
      (measure_iUnion_le f).trans (tsum_le_tsum fun i ↦ outerMeasure_le_of_mem hΩ m (hf i))
    have hcar : μ (⋃ i, f i) = μ S + μ ((⋃ i, f i) \ S) := by
      have h := hS (⋃ i, f i)
      rwa [inter_eq_self_of_subset_right hSf] at h
    have hadd : μ S + μ ((⋃ i, f i) \ S) < μ S + ε := hcar ▸ hU_le.trans_lt hsum_m
    exact (ENNReal.add_lt_add_iff_left hS_ne_top).mp hadd
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k, m (f (k + N)) < ε :=
    ((ENNReal.tendsto_sum_nat_add _ hsum_ne_top).eventually (gt_mem_nhds hε0)).exists
  let A : PremeasureSet hΩ m :=
    ⟨⋃ i ∈ Finset.range N, f i, hΩ.biUnion_mem (Finset.range N) (fun i _ ↦ hf i)⟩
  refine ⟨A, ?_⟩
  have h1 : μ (A.set \ S) ≤ ε :=
    (μ.mono (sdiff_subset_sdiff_left (iUnion₂_subset fun i _ ↦ subset_iUnion f i))).trans hUS_lt.le
  have h2 : μ (S \ A.set) ≤ ε := by
    have hsub : S \ A.set ⊆ ⋃ k, f (k + N) := by
      intro x ⟨hxS, hxF⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hSf hxS)
      have hNi : N ≤ i := by
        by_contra! hiN
        exact hxF (mem_biUnion (Finset.mem_range.mpr hiN) hi)
      refine mem_iUnion.mpr ⟨i - N, ?_⟩
      rwa [Nat.sub_add_cancel hNi]
    exact (μ.mono hsub).trans ((measure_iUnion_le _).trans
      ((tsum_le_tsum fun k ↦ outerMeasure_le_of_mem hΩ m (hf (k + N))).trans hN.le))
  calc μ (A.set ∆ S)
    _ = μ ((A.set \ S) ∪ (S \ A.set)) := congrArg μ (Set.symmDiff_def _ _)
    _ ≤ μ (A.set \ S) + μ (S \ A.set) := measure_union_le (μ := μ) (A.set \ S) (S \ A.set)
    _ ≤ ε + ε := add_le_add h1 h2

private lemma cauchySeq_of_tendsto_outerMeasure_symmDiff (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) [IsFinite m] (hmσ : m.IsSigmaSubadditive) {S : Set X}
    {B : ℕ → PremeasureSet hΩ m}
    (hB : Tendsto (fun n ↦ (outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0)) :
    CauchySeq B := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have htri : outerMeasure hΩ m ((B k).set ∆ (B l).set) ≤
      outerMeasure hΩ m ((B k).set ∆ S) + outerMeasure hΩ m ((B l).set ∆ S) := by
    have hle := (outerMeasure hΩ m).mono (symmDiff_triangle (B k).set S (B l).set)
    rw [symmDiff_comm S (B l).set] at hle
    exact hle.trans (measure_union_le (μ := outerMeasure hΩ m) ((B k).set ∆ S) ((B l).set ∆ S))
  have hdist : dist (B k) (B l) ≤
      (outerMeasure hΩ m ((B k).set ∆ S)).toReal +
        (outerMeasure hΩ m ((B l).set ∆ S)).toReal := by
    rw [PremeasureSet.dist_eq_outerMeasure_symmDiff hmσ]
    exact ENNReal.toReal_le_add htri (outerMeasure_ne_top hΩ m _) (outerMeasure_ne_top hΩ m _)
  have hk' : (outerMeasure hΩ m ((B k).set ∆ S)).toReal < ε / 2 := by
    simpa [Real.dist_eq, ENNReal.toReal_nonneg] using hN k hk
  have hl' : (outerMeasure hΩ m ((B l).set ∆ S)).toReal < ε / 2 := by
    simpa [Real.dist_eq, ENNReal.toReal_nonneg] using hN l hl
  linarith

/-- **Carathéodory Equivalence**: For a finite $\sigma$-subadditive content $m$ on a set algebra
$\Omega$, a subset $S \subseteq X$ belongs to the Cauchy-approximation closure
$\widetilde{\mathbf{S}}$ (`PaperLib.MeasureTheory.AddContent.cauchyClosure`) if and only if $S$ is
Carathéodory measurable with respect to `PaperLib.MeasureTheory.AddContent.outerMeasure hΩ m`. -/
theorem mem_cauchyClosure_iff_isCaratheodory (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [IsFinite m] (hmσ : m.IsSigmaSubadditive) {S : Set X} :
    S ∈ cauchyClosure hΩ m ↔ (outerMeasure hΩ m).IsCaratheodory S := by
  refine ⟨isCaratheodory_of_mem_cauchyClosure hΩ m, fun hS ↦ ?_⟩
  have hchoose : ∀ k : ℕ, ∃ A : PremeasureSet hΩ m,
      outerMeasure hΩ m (A.set ∆ S) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun k ↦ exists_premeasureSet_outerMeasure_symmDiff_lt hΩ m hS
      (ENNReal.inv_pos.mpr (by simp)) (by simp)
  choose B hB using hchoose
  have hlim_enn : Tendsto (fun k ↦ outerMeasure hΩ m ((B k).set ∆ S)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        atTop (𝓝 0) := by
      simpa using hinv.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) hB
  have hlim_real : Tendsto (fun k ↦ (outerMeasure hΩ m ((B k).set ∆ S)).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).tendsto.comp hlim_enn
    simpa [Function.comp_def] using hcomp
  exact ⟨B, cauchySeq_of_tendsto_outerMeasure_symmDiff hΩ m hmσ hlim_real, hlim_real⟩

/-- If $(B_n)$ approximates $S$ in outer measure under a finite $\sigma$-subadditive content,
then the real-valued masses $m(B_n).\mathrm{toReal}$ converge to $\mu^*(S).\mathrm{toReal}$. -/
theorem tendsto_measure_of_mem_cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω)
    [IsFinite m] (hmσ : m.IsSigmaSubadditive) {S : Set X} {B : ℕ → PremeasureSet hΩ m}
    (hB : Tendsto (fun n ↦ (outerMeasure hΩ m ((B n).set ∆ S)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m (B n).set).toReal) atTop (𝓝 ((outerMeasure hΩ m S).toReal)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hB
  rw [Real.dist_eq, ← outerMeasure_apply_of_mem hΩ hmσ (B n).mem]
  exact TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff
    (outerMeasure_ne_top hΩ m _) (outerMeasure_ne_top hΩ m _)

/-- Every set in the base algebra $\Omega$ belongs to
`PaperLib.MeasureTheory.AddContent.cauchyClosure hΩ m`. -/
theorem subset_cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m] :
    Ω ⊆ cauchyClosure hΩ m := fun S hS ↦
  ⟨fun _ ↦ (⟨S, hS⟩ : PremeasureSet hΩ m), cauchySeq_const (⟨S, hS⟩ : PremeasureSet hΩ m),
    by simp [symmDiff_self]⟩

/-- The Cauchy-approximation closure `PaperLib.MeasureTheory.AddContent.cauchyClosure hΩ m` is a
set algebra. -/
theorem isSetAlgebra_cauchyClosure (hΩ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω) [IsFinite m] :
    IsSetAlgebra (cauchyClosure hΩ m) where
  empty_mem := subset_cauchyClosure hΩ m hΩ.empty_mem
  compl_mem := by
    rintro S ⟨B, hBc, hBlim⟩
    refine ⟨fun n ↦ (B n)ᶜ, PremeasureSet.isometry_compl.uniformContinuous.comp_cauchySeq hBc, ?_⟩
    have hcomp (n : ℕ) : (B n)ᶜ.set ∆ Sᶜ = (B n).set ∆ S := by
      ext x; simp [Set.mem_symmDiff]
    simpa [hcomp] using hBlim
  union_mem := by
    rintro S₁ S₂ ⟨B₁, hB₁c, hB₁lim⟩ ⟨B₂, hB₂c, hB₂lim⟩
    refine ⟨fun n ↦ B₁ n ⊔ B₂ n,
      PremeasureSet.lipschitzWith_sup.uniformContinuous.comp_cauchySeq (hB₁c.prodMk hB₂c), ?_⟩
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using hB₁lim.add hB₂lim)
    have hunion : outerMeasure hΩ m (((B₁ n).set ∆ S₁) ∪ ((B₂ n).set ∆ S₂)) ≤
        outerMeasure hΩ m ((B₁ n).set ∆ S₁) + outerMeasure hΩ m ((B₂ n).set ∆ S₂) :=
      measure_union_le _ _
    have hle : outerMeasure hΩ m ((B₁ n ⊔ B₂ n).set ∆ (S₁ ∪ S₂)) ≤
        outerMeasure hΩ m ((B₁ n).set ∆ S₁) + outerMeasure hΩ m ((B₂ n).set ∆ S₂) :=
      ((outerMeasure hΩ m).mono union_symmDiff_union_subset).trans hunion
    exact ENNReal.toReal_le_add hle (outerMeasure_ne_top hΩ m _) (outerMeasure_ne_top hΩ m _)

/-- A subset $S \subseteq X$ is measurable for the Carathéodory $\sigma$-algebra of a finite
$\sigma$-subadditive content $m$ on $\Omega$ if and only if $S \in \widetilde{\mathbf{S}}$. -/
theorem measurableSet_caratheodory_iff_mem_cauchyClosure (hΩ : IsSetAlgebra Ω)
    (m : AddContent ℝ≥0∞ Ω) [IsFinite m] (hmσ : m.IsSigmaSubadditive) {S : Set X} :
    MeasurableSet[(outerMeasure hΩ m).caratheodory] S ↔ S ∈ cauchyClosure hΩ m :=
  (mem_cauchyClosure_iff_isCaratheodory hΩ m hmσ).symm

end CauchyClosure

end AddContent

end PaperLib.MeasureTheory

/-! ### 4. Sequential Characterization of `UniformSpace.Completion` -/

namespace PaperLib.UniformSpace.Completion

section Sequential

open Filter _root_.UniformSpace
open scoped Topology

variable {α : Type*}

/-- Canonical element of `UniformSpace.Completion α` represented by a Cauchy sequence
`u : ℕ → α`. -/
@[expose] noncomputable def ofCauchySeq [UniformSpace α] (u : ℕ → α) (_hu : CauchySeq u) :
    _root_.UniformSpace.Completion α :=
  let _ : Nonempty (_root_.UniformSpace.Completion α) :=
    ⟨(u 0 : _root_.UniformSpace.Completion α)⟩
  limUnder atTop (fun n ↦ (u n : _root_.UniformSpace.Completion α))

/-- Definitional unfolding of `PaperLib.UniformSpace.Completion.ofCauchySeq`. -/
lemma ofCauchySeq_def [UniformSpace α] (u : ℕ → α) (hu : CauchySeq u) :
    ofCauchySeq u hu =
      let _ : Nonempty (_root_.UniformSpace.Completion α) :=
        ⟨(u 0 : _root_.UniformSpace.Completion α)⟩
      limUnder atTop (fun n ↦ (u n : _root_.UniformSpace.Completion α)) :=
  rfl

/-- The embedded sequence `(u n : UniformSpace.Completion α)` converges to `ofCauchySeq u hu`. -/
theorem tendsto_ofCauchySeq [UniformSpace α] (u : ℕ → α) (hu : CauchySeq u) :
    Tendsto (fun n ↦ (u n : _root_.UniformSpace.Completion α)) atTop (𝓝 (ofCauchySeq u hu)) := by
  let _ : Nonempty (_root_.UniformSpace.Completion α) :=
    ⟨(u 0 : _root_.UniformSpace.Completion α)⟩
  have hc : CauchySeq (fun n ↦ (u n : _root_.UniformSpace.Completion α)) :=
    (_root_.UniformSpace.Completion.uniformContinuous_coe α).comp_cauchySeq hu
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- Constant sequences embed to the corresponding point in `UniformSpace.Completion α`. -/
@[simp]
theorem ofCauchySeq_const [UniformSpace α] (a : α) {hu : CauchySeq (fun _ ↦ a)} :
    ofCauchySeq (fun _ ↦ a) hu = (a : _root_.UniformSpace.Completion α) := by
  let _ : Nonempty (_root_.UniformSpace.Completion α) :=
    ⟨(a : _root_.UniformSpace.Completion α)⟩
  exact (tendsto_const_nhds :
    Tendsto (fun _ : ℕ ↦ (a : _root_.UniformSpace.Completion α)) atTop
      (𝓝 (a : _root_.UniformSpace.Completion α))).limUnder_eq

/-- Lifting a uniformly continuous map along `ofCauchySeq`. -/
theorem map_ofCauchySeq [UniformSpace α] {β : Type*} [UniformSpace β] {f : α → β}
    (hf : UniformContinuous f) {u : ℕ → α} (hu : CauchySeq u) :
    _root_.UniformSpace.Completion.map f (ofCauchySeq u hu) =
      ofCauchySeq (f ∘ u) (hf.comp_cauchySeq hu) := by
  have h1 := ((_root_.UniformSpace.Completion.continuous_map (α := α) (β := β) (f := f)).tendsto
    (ofCauchySeq u hu)).comp (tendsto_ofCauchySeq u hu)
  simp only [Function.comp_def, _root_.UniformSpace.Completion.map_coe hf] at h1
  exact tendsto_nhds_unique h1 (tendsto_ofCauchySeq (f ∘ u) (hf.comp_cauchySeq hu))

/-- Lifting a jointly uniformly continuous binary map along `ofCauchySeq`. -/
theorem map₂_ofCauchySeq [UniformSpace α] {β γ : Type*} [UniformSpace β] [UniformSpace γ]
    {f : α → β → γ} (hf : UniformContinuous₂ f) {u : ℕ → α} {v : ℕ → β}
    (hu : CauchySeq u) (hv : CauchySeq v) :
    _root_.UniformSpace.Completion.map₂ f (ofCauchySeq u hu) (ofCauchySeq v hv) =
      ofCauchySeq (fun n ↦ f (u n) (v n)) (hf.comp_cauchySeq (hu.prodMk hv)) := by
  have h1 := ((_root_.UniformSpace.Completion.uniformContinuous_map₂ f).continuous.tendsto
    (ofCauchySeq u hu, ofCauchySeq v hv)).comp
    ((tendsto_ofCauchySeq u hu).prodMk_nhds (tendsto_ofCauchySeq v hv))
  simp only [Function.comp_def, Function.uncurry_apply_pair,
    _root_.UniformSpace.Completion.map₂_coe_coe _ _ f hf] at h1
  exact tendsto_nhds_unique h1
    (tendsto_ofCauchySeq (fun n ↦ f (u n) (v n)) (hf.comp_cauchySeq (hu.prodMk hv)))

/-- Sequential convergence of `UniformSpace.Completion.extension f` on `ofCauchySeq u hu`. -/
theorem tendsto_extension_ofCauchySeq [UniformSpace α] {β : Type*} [UniformSpace β]
    [CompleteSpace β] [T0Space β] {f : α → β} (hf : UniformContinuous f) {u : ℕ → α}
    (hu : CauchySeq u) :
    Tendsto (fun n ↦ f (u n)) atTop
      (𝓝 (_root_.UniformSpace.Completion.extension f (ofCauchySeq u hu))) := by
  have h1 :=
    ((_root_.UniformSpace.Completion.continuous_extension (α := α) (β := β) (f := f)).tendsto
      (ofCauchySeq u hu)).comp (tendsto_ofCauchySeq u hu)
  simpa [Function.comp_def, _root_.UniformSpace.Completion.extension_coe hf] using h1

/-- Evaluating `UniformSpace.Completion.extension f` on `ofCauchySeq u hu` as a sequential
limit. -/
theorem extension_ofCauchySeq [UniformSpace α] {β : Type*} [UniformSpace β]
    [CompleteSpace β] [T0Space β] {f : α → β} (hf : UniformContinuous f) {u : ℕ → α}
    (hu : CauchySeq u) :
    _root_.UniformSpace.Completion.extension f (ofCauchySeq u hu) =
      let _ : Nonempty β := ⟨f (u 0)⟩
      limUnder atTop (fun n ↦ f (u n)) :=
  let _ : Nonempty β := ⟨f (u 0)⟩
  (tendsto_extension_ofCauchySeq hf hu).limUnder_eq.symm

section PseudoMetric

variable [PseudoMetricSpace α]

/-- Distance along two Cauchy sequences converges to the completion distance of their
`ofCauchySeq` limits. -/
theorem dist_ofCauchySeq (u : ℕ → α) (hu : CauchySeq u) (v : ℕ → α) (hv : CauchySeq v) :
    Tendsto (fun n ↦ dist (u n) (v n)) atTop
      (𝓝 (dist (ofCauchySeq u hu) (ofCauchySeq v hv))) := by
  simpa [_root_.UniformSpace.Completion.dist_eq] using
    (tendsto_ofCauchySeq u hu).dist (tendsto_ofCauchySeq v hv)

/-- Two Cauchy sequences represent the same point in `UniformSpace.Completion α` if and only if
`dist (u n) (v n) → 0`. -/
theorem ofCauchySeq_eq_iff (u : ℕ → α) (hu : CauchySeq u) (v : ℕ → α) (hv : CauchySeq v) :
    ofCauchySeq u hu = ofCauchySeq v hv ↔ Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [h] using dist_ofCauchySeq u hu v hv
  · exact dist_eq_zero.mp (tendsto_nhds_unique (dist_ofCauchySeq u hu v hv) h)

/-- Every point of the completion of a pseudometric space is represented as `ofCauchySeq u hu` for
some Cauchy sequence `u : ℕ → α`. -/
theorem exists_cauchySeq (x : _root_.UniformSpace.Completion α) :
    ∃ (u : ℕ → α) (hu : CauchySeq u), x = ofCauchySeq u hu := by
  have hd : ∀ n : ℕ, ∃ y : α, dist x (y : _root_.UniformSpace.Completion α) < 1 / ((n : ℝ) + 1) :=
    fun n ↦ Metric.denseRange_iff.mp (_root_.UniformSpace.Completion.denseRange_coe (α := α)) x _
      (div_pos zero_lt_one (Nat.cast_add_one_pos n))
  choose u hu_dist using hd
  have hlim : Tendsto (fun n ↦ (u n : _root_.UniformSpace.Completion α)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hu_dist n).le
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [← _root_.UniformSpace.Completion.dist_eq]
    exact hN m hm n hn
  let _ : Nonempty (_root_.UniformSpace.Completion α) := ⟨x⟩
  exact ⟨u, hu_cauchy, hlim.limUnder_eq.symm⟩

end PseudoMetric

end Sequential

end PaperLib.UniformSpace.Completion

/-! ### 5. Concrete Witnesses on `ℝ` and `ℕ` -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section Witnesses

open scoped ENNReal

/-- Every nonnegative measure restricts to an `AddContent ℝ≥0∞` on its measurable sets. -/
@[expose] noncomputable def Measure.toAddContent {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    AddContent ℝ≥0∞ {s : Set X | MeasurableSet s} where
  toFun := μ
  empty' := measure_empty
  sUnion' I hI hdis _ := by
    rw [Set.sUnion_eq_biUnion]
    exact measure_biUnion_finset hdis fun s hs ↦ hI hs

/-- Definitional unfolding of `PaperLib.MeasureTheory.Measure.toAddContent`. -/
lemma Measure.toAddContent_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (Measure.toAddContent μ : Set X → ℝ≥0∞) = μ := rfl

/-- Evaluation of `PaperLib.MeasureTheory.Measure.toAddContent` returns the measure of the set. -/
@[simp, grind =]
lemma Measure.toAddContent_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    Measure.toAddContent μ s = μ s := rfl

/-- The `AddContent` associated with any measure is countably additive. -/
theorem isCountablyAdditive_toAddContent {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    AddContent.IsCountablyAdditive (Measure.toAddContent μ) := fun f hf hd _ ↦ by
  simp only [Measure.toAddContent_apply]
  exact measure_iUnion hd hf

/-- The `AddContent` associated with a finite measure is finite. -/
instance instIsFiniteToAddContent {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : AddContent.IsFinite (Measure.toAddContent μ) :=
  ⟨measure_ne_top μ Set.univ⟩

/-- Positive witness on `ℝ`: Lebesgue measure restricted to `[0, 1]` induces a finite countably
additive content on `{s : Set ℝ | MeasurableSet s}` with nontrivial Fréchet–Nikodym distance
$d(\emptyset, \mathbb{R}) = 1$ and $[0, 1/2]$ in its Cauchy closure. -/
theorem exists_finite_isCountablyAdditive_real :
    let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
    let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
    let m : AddContent ℝ≥0∞ Ω :=
      Measure.toAddContent ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1))
    AddContent.IsFinite m ∧ AddContent.IsCountablyAdditive m ∧
      dist (⊥ : PremeasureSet hΩ m) ⊤ = 1 ∧
      Icc (0 : ℝ) (1 / 2) ∈ AddContent.cauchyClosure hΩ m := by
  let Ω : Set (Set ℝ) := {s : Set ℝ | MeasurableSet s}
  let hΩ : IsSetAlgebra Ω := isSetAlgebra_measurableSet (α := ℝ)
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  let m : AddContent ℝ≥0∞ Ω := Measure.toAddContent μ
  refine ⟨inferInstance, isCountablyAdditive_toAddContent μ, ?_,
    AddContent.subset_cauchyClosure hΩ m (measurableSet_Icc (a := (0 : ℝ)) (b := 1 / 2))⟩
  rw [PremeasureSet.dist_bot_left, PremeasureSet.top_set]
  simp

/-- Negative finiteness witness on `ℝ`: full Lebesgue measure on `ℝ` yields a countably additive
content that is not finite. -/
theorem exists_isCountablyAdditive_not_isFinite_real :
    let m : AddContent ℝ≥0∞ {s : Set ℝ | MeasurableSet s} :=
      Measure.toAddContent (volume : Measure ℝ)
    AddContent.IsCountablyAdditive m ∧ ¬ AddContent.IsFinite m := by
  refine ⟨isCountablyAdditive_toAddContent volume, fun hfin ↦ ?_⟩
  have hne : (volume : Measure ℝ) Set.univ ≠ ∞ := hfin.univ_ne_top
  simp at hne

/-- Negative countable-additivity witness on `ℕ`: the finite-cofinite content on
$\{S \subseteq \mathbb{N} \mid S \text{ finite or } S^c \text{ finite}\}$ is finite yet not
countably additive. -/
theorem exists_isFinite_not_isCountablyAdditive_nat :
    ∃ (Ω : Set (Set ℕ)) (_ : IsSetAlgebra Ω) (m : AddContent ℝ≥0∞ Ω),
      AddContent.IsFinite m ∧ ¬ AddContent.IsCountablyAdditive m := by
  classical
  let Ω : Set (Set ℕ) := {s : Set ℕ | s.Finite ∨ sᶜ.Finite}
  have hΩ : IsSetAlgebra Ω :=
    { empty_mem := Or.inl finite_empty
      compl_mem := fun s hs ↦ hs.elim (fun h ↦ Or.inr (by simpa using h)) fun h ↦ Or.inl h
      union_mem := fun s t hs ht ↦ by
        rcases hs with hs | hs
        · rcases ht with ht | ht
          · exact Or.inl (hs.union ht)
          · exact Or.inr (by rw [compl_union]; exact ht.subset inter_subset_right)
        · exact Or.inr (by rw [compl_union]; exact hs.subset inter_subset_left) }
  let f : Set ℕ → ℝ≥0∞ := fun s ↦ if s.Finite then 0 else 1
  have hf_add : ∀ {s t : Set ℕ}, s ∈ Ω → t ∈ Ω → Disjoint s t → f (s ∪ t) = f s + f t := by
    intro s t hs ht hdis
    by_cases hs_fin : s.Finite <;> by_cases ht_fin : t.Finite
    · simp [f, hs_fin, ht_fin, hs_fin.union ht_fin]
    · have hun : ¬ (s ∪ t).Finite := fun h ↦ ht_fin (h.subset subset_union_right)
      simp [f, hs_fin, ht_fin, hun]
    · have hun : ¬ (s ∪ t).Finite := fun h ↦ hs_fin (h.subset subset_union_left)
      simp [f, hs_fin, ht_fin, hun]
    · exfalso
      have hsc : sᶜ.Finite := hs.resolve_left hs_fin
      have htc : tᶜ.Finite := ht.resolve_left ht_fin
      have huniv : (Set.univ : Set ℕ).Finite := by
        have hsub : (Set.univ : Set ℕ) ⊆ sᶜ ∪ tᶜ := fun n _ ↦ by
          by_cases hns : n ∈ s
          · exact Or.inr fun hnt ↦ hdis.le_bot ⟨hns, hnt⟩
          · exact Or.inl hns
        exact (hsc.union htc).subset hsub
      exact Set.infinite_univ huniv
  let m : AddContent ℝ≥0∞ Ω := hΩ.isSetRing.addContent_of_union f (by simp [f]) hf_add
  refine ⟨Ω, hΩ, m, ⟨by change f Set.univ ≠ ∞; simp [f, Set.infinite_univ]⟩, fun hca ↦ ?_⟩
  have hsing : ∀ n : ℕ, ({n} : Set ℕ) ∈ Ω := fun n ↦ Or.inl (finite_singleton n)
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ ({n} : Set ℕ)) :=
    fun i j hij ↦ disjoint_singleton.mpr hij
  have hU_univ : (⋃ n : ℕ, ({n} : Set ℕ)) = Set.univ := by ext n; simp
  have heq := hca (fun n ↦ ({n} : Set ℕ)) hsing hdisj (hU_univ ▸ hΩ.univ_mem)
  have h1 : m (⋃ n : ℕ, ({n} : Set ℕ)) = 1 := by
    rw [hU_univ]
    change f Set.univ = 1
    simp [f, Set.infinite_univ]
  have h0 : ∑' n : ℕ, m ({n} : Set ℕ) = 0 := by
    have hpt : ∀ n : ℕ, m {n} = 0 := fun n ↦ by change f {n} = 0; simp [f]
    simp [hpt]
  rw [h1, h0] at heq
  exact one_ne_zero heq

end Witnesses

end PaperLib.MeasureTheory
