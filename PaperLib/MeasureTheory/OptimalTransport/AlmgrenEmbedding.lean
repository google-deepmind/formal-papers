module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Data.Sym.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
import Mathlib.Algebra.Order.Rearrangement

/-!
# Unordered `m`-Tuples and Almgren's Bi-Lipschitz Embedding Theorem

This module develops the metric and Wasserstein theory of unordered `m`-tuples
`MeasureTheory.UnorderedTuple m X` (written $\mathcal{A}_m(X)$) and proves Almgren's bi-Lipschitz
embedding theorem for $\mathcal{A}_m(\mathbb{R}^n)$ under standard Lean axioms:

1. **Unnormalized counting Dirac sums (`MeasureTheory.diracSum`) and Birkhoff–von Neumann
   matching**: for $p : \mathrm{Fin}\;m \to X$, `diracSum p` is the unnormalized sum
   $\sum_{i=0}^{m-1} \delta_{p(i)}$ of mass $m$. Scaling
   `MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq` proves the exact unnormalized
   permutation-matching formula `MeasureTheory.wassersteinEDist_two_diracSum_sq` for all
   $m \in \mathbb{N}$ (including $m = 0$).
2. **Unordered `m`-tuples (`MeasureTheory.UnorderedTuple`)**: wrapper over `Sym X m` carrying the
   canonical zero element, counting measure `toMeasure` (injective when singletons are measurable),
   functorial pushforward `map`, the quadratic Wasserstein `PseudoMetricSpace` and `MetricSpace`
   instances induced by the permutation-infimum $W_2$ metric, and the exact Wasserstein bridge
   `edist_eq_wassersteinEDist` and `dist_eq_wassersteinDist`.
3. **One-dimensional sorting isometry (`MeasureTheory.sortEmbed`)**: sorting unordered $m$-tuples in
   $\mathbb{R}$ into nondecreasing order yields an isometric embedding into
   `EuclideanSpace ℝ (Fin m)` vanishing at $0$, proved via the rearrangement inequality.
4. **Almgren's bi-Lipschitz embedding theorem**: an explicit deterministic grid of directional
   projections (`MeasureTheory.almgrenGridEmbed`) produces a bi-Lipschitz embedding
   $\xi : \mathcal{A}_m(\mathbb{R}^n) \to \mathbb{R}^N$ with $\xi(0) = 0$ and quadratic distortion
   bound $4\sqrt{2}\, n m^2$ (`MeasureTheory.exists_almgrenEmbedding_quadratic`), immediately
   implying the classical polynomial distortion bound $c m^{n+1}$
   (`MeasureTheory.exists_almgrenEmbedding`).
5. **Non-vacuity witnesses**: explicit $m = 2$ witnesses in $\mathbb{R}$ and $\mathbb{R}^2$
   verifying strict non-identity optimal matching, the exact $W_2$ bridge, and positive image
   separation under `MeasureTheory.almgrenGridEmbed`.

## Main declarations

- `MeasureTheory.diracSum`, `MeasureTheory.diracSum_def`, `MeasureTheory.diracSum_zero`,
  `MeasureTheory.diracSum_apply`, `MeasureTheory.diracSum_apply_of_measurableSingleton`,
  `MeasureTheory.diracSum_univ`, `MeasureTheory.isFiniteMeasure_diracSum`,
  `MeasureTheory.map_diracSum`, `MeasureTheory.diracSum_comp_perm`,
  `MeasureTheory.diracSum_eq_of_ofFn_eq`, `MeasureTheory.wassersteinEDist_two_diracSum_sq`.
- `MeasureTheory.UnorderedTuple`, `MeasureTheory.UnorderedTuple.val`,
  `MeasureTheory.UnorderedTuple.ext`, `MeasureTheory.UnorderedTuple.ofTuple`,
  `MeasureTheory.UnorderedTuple.ofTuple_comp_perm`,
  `MeasureTheory.UnorderedTuple.ofTuple_eq_ofTuple_iff`,
  `MeasureTheory.UnorderedTuple.ofTuple_surjective`,
  `MeasureTheory.UnorderedTuple.exists_ofTuple_eq`, `MeasureTheory.UnorderedTuple.ind`,
  `MeasureTheory.UnorderedTuple.instZero`, `MeasureTheory.UnorderedTuple.zero_eq_ofTuple`,
  `MeasureTheory.UnorderedTuple.toMeasure`, `MeasureTheory.UnorderedTuple.toMeasure_ofTuple`,
  `MeasureTheory.UnorderedTuple.isFiniteMeasure_toMeasure`,
  `MeasureTheory.UnorderedTuple.toMeasure_univ`,
  `MeasureTheory.UnorderedTuple.toMeasure_injective`, `MeasureTheory.UnorderedTuple.map`,
  `MeasureTheory.UnorderedTuple.map_ofTuple`, `MeasureTheory.UnorderedTuple.map_id`,
  `MeasureTheory.UnorderedTuple.map_comp`, `MeasureTheory.UnorderedTuple.map_zero`,
  `MeasureTheory.UnorderedTuple.toMeasure_map`,
  `MeasureTheory.UnorderedTuple.instPseudoMetricSpace`,
  `MeasureTheory.UnorderedTuple.instMetricSpace`,
  `MeasureTheory.UnorderedTuple.dist_ofTuple`, `MeasureTheory.UnorderedTuple.dist_ofTuple_sq`,
  `MeasureTheory.UnorderedTuple.dist_ofTuple_le_sqrt_sum`,
  `MeasureTheory.UnorderedTuple.dist_ofTuple_sq_le_sum`,
  `MeasureTheory.UnorderedTuple.exists_perm_dist_ofTuple_sq`,
  `MeasureTheory.UnorderedTuple.lipschitzWith_map`,
  `MeasureTheory.UnorderedTuple.isometry_map`,
  `MeasureTheory.UnorderedTuple.edist_eq_wassersteinEDist`,
  `MeasureTheory.UnorderedTuple.dist_eq_wassersteinDist`.
- `MeasureTheory.sortEmbed`, `MeasureTheory.sortEmbed_def`, `MeasureTheory.sortEmbed_ofTuple`,
  `MeasureTheory.monotone_sortEmbed`, `MeasureTheory.sortEmbed_zero`,
  `MeasureTheory.ofTuple_sortEmbed`, `MeasureTheory.isometry_sortEmbed`.
- `MeasureTheory.almgrenGridVec`, `MeasureTheory.norm_almgrenGridVec_le_one`,
  `MeasureTheory.almgrenGridEmbed`, `MeasureTheory.almgrenGridEmbed_zero`,
  `MeasureTheory.almgrenGridEmbed_bounds`,
  `MeasureTheory.exists_almgrenEmbedding_quadratic`,
  `MeasureTheory.exists_almgrenEmbedding`.
- `MeasureTheory.unorderedTuple_finTwo_real_sortEmbed_witness`,
  `MeasureTheory.unorderedTuple_finTwo_euclidean_witness`.

## References

* David Bate, Ana Lucía García Pulido, *Bi-Lipschitz embeddings of the space of unordered
  $m$-tuples with a partial transportation metric*, arXiv:2212.01280 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Counting Dirac Sums and Unnormalized Birkhoff–von Neumann Matching -/

section DiracSum

variable {m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Unnormalized counting Dirac sum `∑ i : Fin m, Measure.dirac (p i)` associated with an
ordered `m`-tuple `p : Fin m → X`. -/
def diracSum (p : Fin m → X) : Measure X :=
  ∑ i : Fin m, Measure.dirac (p i)

/-- Definitional equation for `MeasureTheory.diracSum`. -/
theorem diracSum_def (p : Fin m → X) :
    diracSum p = ∑ i : Fin m, Measure.dirac (p i) :=
  rfl

/-- At `m = 0`, `MeasureTheory.diracSum` is the zero measure. -/
@[simp]
theorem diracSum_zero (p : Fin 0 → X) : diracSum p = 0 := by
  simp [diracSum_def]

/-- Evaluation of `MeasureTheory.diracSum` on a measurable set. -/
@[simp, grind =]
theorem diracSum_apply (p : Fin m → X) {s : Set X} (hs : MeasurableSet s) :
    diracSum p s = ∑ i : Fin m, s.indicator 1 (p i) := by
  rw [diracSum_def]
  simp only [sum_apply, Measure.dirac_apply' _ hs]

/-- Evaluation of `MeasureTheory.diracSum` on an arbitrary set when singletons are measurable. -/
theorem diracSum_apply_of_measurableSingleton [MeasurableSingletonClass X]
    (p : Fin m → X) (s : Set X) :
    diracSum p s = ∑ i : Fin m, s.indicator 1 (p i) := by
  rw [diracSum_def]
  simp only [sum_apply, Measure.dirac_apply]

/-- Total mass of `MeasureTheory.diracSum p` equals `m`. -/
@[grind =]
theorem diracSum_univ (p : Fin m → X) : diracSum p Set.univ = (m : ℝ≥0∞) := by
  rw [diracSum_apply p MeasurableSet.univ]
  simp

/-- Every `MeasureTheory.diracSum` is a finite measure. -/
instance isFiniteMeasure_diracSum (p : Fin m → X) : IsFiniteMeasure (diracSum p) :=
  ⟨by simp⟩

private lemma map_finset_sum_dirac {ι : Type*} (s : Finset ι) (p : ι → X)
    {f : X → Y} (hf : Measurable f) :
    (∑ i ∈ s, Measure.dirac (p i)).map f = ∑ i ∈ s, Measure.dirac (f (p i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
      have htfin : IsFiniteMeasure (∑ j ∈ t, Measure.dirac (p j)) :=
        ⟨by
          rw [sum_apply]
          exact ENNReal.sum_lt_top.2 fun j _ ↦ by simp⟩
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.map_add _ _ hf,
        Measure.map_dirac' hf, ih]

/-- Pushforward of `MeasureTheory.diracSum` along a measurable map. -/
@[simp, grind =]
theorem map_diracSum (p : Fin m → X) {f : X → Y} (hf : Measurable f) :
    (diracSum p).map f = diracSum (f ∘ p) := by
  rw [diracSum_def, diracSum_def]
  exact map_finset_sum_dirac Finset.univ p hf

/-- Reindexing an ordered tuple by a permutation preserves `MeasureTheory.diracSum`. -/
@[simp]
theorem diracSum_comp_perm (σ : Equiv.Perm (Fin m)) (p : Fin m → X) :
    diracSum (p ∘ σ) = diracSum p := by
  rw [diracSum_def, diracSum_def]
  exact Equiv.sum_comp σ fun i ↦ Measure.dirac (p i)

/-- Two ordered tuples representing the same symmetric power have the same `diracSum`. -/
theorem diracSum_eq_of_ofFn_eq {p q : Fin m → X} (h : Sym.ofFn p = Sym.ofFn q) :
    diracSum p = diracSum q := by
  obtain ⟨σ, rfl⟩ := Sym.ofFn_eq_ofFn_iff.1 h
  exact (diracSum_comp_perm σ p).symm

/-- **Birkhoff–von Neumann unnormalized permutation-matching formula**: for all `m : ℕ` and
`p, q : Fin m → X`, the squared `2`-Wasserstein extended distance between `diracSum p` and
`diracSum q` equals the minimum over permutations `σ : Equiv.Perm (Fin m)` of the sum of squared
pairwise extended distances. -/
theorem wassersteinEDist_two_diracSum_sq [MeasurableSingletonClass X] [PseudoEMetricSpace X]
    (p q : Fin m → X) :
    TauCeti.wassersteinEDist 2 (diracSum p) (diracSum q) ^ 2 =
      ⨅ σ : Equiv.Perm (Fin m), ∑ i : Fin m, edist (p i) (q (σ i)) ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    rw [diracSum_zero, diracSum_zero]
    have hW0 : TauCeti.wassersteinEDist 2 (0 : Measure X) 0 = 0 := by
      refine nonpos_iff_eq_zero.1 ?_
      have hc : TauCeti.IsCoupling (0 : Measure (X × X)) 0 0 :=
        ⟨Measure.fst_zero, Measure.snd_zero⟩
      exact (TauCeti.wassersteinEDist_le hc 2).trans_eq eLpNorm_measure_zero
    simp [hW0]
  · have : NeZero m := ⟨hm⟩
    have hsmul : ∀ r : Fin m → X,
        diracSum r = (m : ℝ≥0∞) • (TauCeti.Probability.empiricalMeasureOfFintype r : Measure X) :=
      fun r ↦ by
        rw [diracSum_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.card_fin, smul_smul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m), one_smul]
    rw [hsmul p, hsmul q, TauCeti.wassersteinEDist_smul (Nat.cast_ne_zero.2 hm)
      (ENNReal.natCast_ne_top m), mul_pow]
    have hpow : ((m : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal) ^ 2 = (m : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]
      norm_num
    rw [hpow, wassersteinEDist_two_empiricalMeasureOfFintype_sq p q,
      ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m)]
    refine iInf_congr fun σ ↦ ?_
    rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hm) (ENNReal.natCast_ne_top m),
      one_mul]

end DiracSum

/-! ### 2. Unordered `m`-Tuples `𝒜_m(X)` and Metric/Wasserstein Structure -/

/-- The space $\mathcal{A}_m(X)$ of unordered `m`-tuples of points in `X`, wrapped around `Sym X m`
so that it carries its own canonical `W₂`-type metric and zero element without clashing with the
quotient topology or bottleneck metric on `Sym X m`. -/
inductive UnorderedTuple (m : ℕ) (X : Type*) : Type _
  | mk (val : Sym X m) : UnorderedTuple m X

namespace UnorderedTuple

section Basic

variable {m : ℕ} {X Y Z : Type*}

/-- The underlying `Sym X m` of an `UnorderedTuple m X`. -/
def val (a : UnorderedTuple m X) : Sym X m :=
  match a with
  | .mk v => v

/-- Evaluating `UnorderedTuple.val` on `UnorderedTuple.mk v` yields `v`. -/
@[simp]
theorem val_mk (v : Sym X m) : (UnorderedTuple.mk v).val = v :=
  rfl

/-- Reconstructing an `UnorderedTuple` from `a.val` recovers `a`. -/
@[simp]
theorem mk_val (a : UnorderedTuple m X) : UnorderedTuple.mk a.val = a := by
  cases a; rfl

/-- Extensionality for `UnorderedTuple m X`. -/
@[ext]
theorem ext {a b : UnorderedTuple m X} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

/-- `UnorderedTuple.val` is injective. -/
theorem val_injective : Function.Injective (val (m := m) (X := X)) :=
  fun _ _ h ↦ ext h

/-- Canonical quotient map sending an ordered `m`-tuple `p : Fin m → X` to `UnorderedTuple m X`. -/
def ofTuple (p : Fin m → X) : UnorderedTuple m X :=
  ⟨Sym.ofFn p⟩

/-- Definitional equation for `UnorderedTuple.ofTuple`. -/
theorem ofTuple_def (p : Fin m → X) : ofTuple p = ⟨Sym.ofFn p⟩ :=
  rfl

/-- Underlying `Sym` of `UnorderedTuple.ofTuple p` is `Sym.ofFn p`. -/
@[simp]
theorem val_ofTuple (p : Fin m → X) : (ofTuple p).val = Sym.ofFn p :=
  rfl

/-- Reindexing an ordered tuple by a permutation preserves `UnorderedTuple.ofTuple`. -/
@[simp]
theorem ofTuple_comp_perm (σ : Equiv.Perm (Fin m)) (p : Fin m → X) :
    ofTuple (p ∘ σ) = ofTuple p :=
  ext (Sym.ofFn_comp_perm σ p)

/-- Two ordered tuples determine the same unordered tuple iff one is a permutation of the other. -/
theorem ofTuple_eq_ofTuple_iff {p q : Fin m → X} :
    ofTuple p = ofTuple q ↔ ∃ σ : Equiv.Perm (Fin m), p ∘ σ = q := by
  rw [← val_injective.eq_iff, val_ofTuple, val_ofTuple, Sym.ofFn_eq_ofFn_iff]

/-- `UnorderedTuple.ofTuple` is surjective. -/
theorem ofTuple_surjective : Function.Surjective (ofTuple (m := m) (X := X)) :=
  fun ⟨v⟩ ↦ let ⟨p, hp⟩ := Sym.ofFn_surjective v; ⟨p, ext hp⟩

/-- Every unordered `m`-tuple admits an ordered representative `Fin m → X`. -/
theorem exists_ofTuple_eq (a : UnorderedTuple m X) : ∃ p : Fin m → X, ofTuple p = a :=
  ofTuple_surjective a

/-- Induction principle on `UnorderedTuple m X` using ordered tuple representatives. -/
@[elab_as_elim]
protected theorem ind {P : UnorderedTuple m X → Prop}
    (h : ∀ p : Fin m → X, P (ofTuple p)) (a : UnorderedTuple m X) : P a :=
  let ⟨p, hp⟩ := exists_ofTuple_eq a
  hp ▸ h p

/-- `UnorderedTuple 0 X` has a single element. -/
instance instSubsingletonZero : Subsingleton (UnorderedTuple 0 X) :=
  ⟨fun a b ↦ ext (Subsingleton.elim a.val b.val)⟩

/-- Over a `Subsingleton` carrier `X`, `UnorderedTuple m X` is a `Subsingleton`. -/
instance instSubsingletonOfSubsingleton [Subsingleton X] :
    Subsingleton (UnorderedTuple m X) :=
  ⟨fun a b ↦ ext (Subsingleton.elim a.val b.val)⟩

/-- Inhabited instance on `UnorderedTuple m X` from `[Inhabited X]`. -/
instance instInhabited [Inhabited X] : Inhabited (UnorderedTuple m X) :=
  ⟨ofTuple (fun _ ↦ default)⟩

/-- Canonical zero unordered `m`-tuple `ofTuple (fun _ ↦ 0)`. -/
instance instZero [Zero X] : Zero (UnorderedTuple m X) :=
  ⟨ofTuple (fun _ ↦ 0)⟩

/-- Characterization of the zero unordered tuple as the constant zero tuple. -/
theorem zero_eq_ofTuple [Zero X] : (0 : UnorderedTuple m X) = ofTuple (fun _ ↦ 0) :=
  rfl

/-- Constant zero tuple equals `0 : UnorderedTuple m X`. -/
@[simp]
theorem ofTuple_const_zero [Zero X] : ofTuple (fun _ : Fin m ↦ (0 : X)) = 0 :=
  rfl

/-- Pushforward of an unordered `m`-tuple along `f : X → Y`. -/
def map (f : X → Y) (a : UnorderedTuple m X) : UnorderedTuple m Y :=
  ⟨Sym.map f a.val⟩

/-- Definitional equation for `UnorderedTuple.map`. -/
theorem map_def (f : X → Y) (a : UnorderedTuple m X) : a.map f = ⟨Sym.map f a.val⟩ :=
  rfl

/-- Evaluation of `UnorderedTuple.map` on an ordered representative. -/
@[simp, grind =]
theorem map_ofTuple (f : X → Y) (p : Fin m → X) : (ofTuple p).map f = ofTuple (f ∘ p) :=
  ext (Sym.map_ofFn f p)

/-- Mapping the identity function `fun x ↦ x` leaves an unordered tuple unchanged. -/
@[simp]
theorem map_id' (a : UnorderedTuple m X) : a.map (fun x ↦ x) = a :=
  ext (Sym.map_id' a.val)

/-- Mapping `id` leaves an unordered tuple unchanged. -/
theorem map_id (a : UnorderedTuple m X) : a.map id = a :=
  map_id' a

/-- Composition law for `UnorderedTuple.map`. -/
@[simp]
theorem map_comp (g : Y → Z) (f : X → Y) (a : UnorderedTuple m X) :
    (a.map f).map g = a.map (g ∘ f) :=
  ext (Sym.map_map g f a.val)

/-- A map preserving `0` sends `0 : UnorderedTuple m X` to `0 : UnorderedTuple m Y`. -/
@[simp]
theorem map_zero [Zero X] [Zero Y] {f : X → Y} (hf : f 0 = 0) :
    (0 : UnorderedTuple m X).map f = 0 := by
  rw [zero_eq_ofTuple, map_ofTuple, Function.comp_def]
  simp [hf]

end Basic

section Measure

variable {m : ℕ} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Unnormalized counting measure `∑ i, δ_{p i}` associated with an unordered `m`-tuple. -/
def toMeasure (a : UnorderedTuple m X) : Measure X :=
  (Multiset.map Measure.dirac (a.val : Multiset X)).sum

/-- Definitional equation for `UnorderedTuple.toMeasure`. -/
theorem toMeasure_def (a : UnorderedTuple m X) :
    a.toMeasure = (Multiset.map Measure.dirac (a.val : Multiset X)).sum :=
  rfl

/-- On an ordered representative `ofTuple p`, `toMeasure` agrees with `MeasureTheory.diracSum p`. -/
@[simp, grind =]
theorem toMeasure_ofTuple (p : Fin m → X) : (ofTuple p).toMeasure = diracSum p := by
  rw [toMeasure_def, val_ofTuple, Sym.coe_ofFn, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn, diracSum_def]
  rfl

/-- Every `UnorderedTuple.toMeasure` is a finite measure. -/
instance isFiniteMeasure_toMeasure (a : UnorderedTuple m X) : IsFiniteMeasure a.toMeasure := by
  induction a using UnorderedTuple.ind with
  | h p => rw [toMeasure_ofTuple]; infer_instance

/-- Total mass of `a.toMeasure` equals `m`. -/
@[simp, grind =]
theorem toMeasure_univ (a : UnorderedTuple m X) : a.toMeasure Set.univ = (m : ℝ≥0∞) := by
  induction a using UnorderedTuple.ind with
  | h p => rw [toMeasure_ofTuple, diracSum_univ]

/-- Pushforward of `a.toMeasure` along a measurable map equals `(a.map f).toMeasure`. -/
@[simp, grind =]
theorem toMeasure_map (a : UnorderedTuple m X) {f : X → Y} (hf : Measurable f) :
    (a.map f).toMeasure = a.toMeasure.map f := by
  induction a using UnorderedTuple.ind with
  | h p => rw [map_ofTuple, toMeasure_ofTuple, toMeasure_ofTuple, map_diracSum p hf]

/-- On a space with measurable singletons, `UnorderedTuple.toMeasure` is injective. -/
theorem toMeasure_injective [MeasurableSingletonClass X] :
    Function.Injective (toMeasure (m := m) (X := X)) := by
  classical
  intro a b hab
  induction a using UnorderedTuple.ind with
  | h p =>
    induction b using UnorderedTuple.ind with
    | h q =>
      rw [toMeasure_ofTuple, toMeasure_ofTuple] at hab
      refine ext (Sym.coe_injective (Multiset.ext.2 fun x ↦ ?_))
      rw [val_ofTuple, val_ofTuple, Sym.count_coe_ofFn, Sym.count_coe_ofFn]
      have hx := congrArg (fun μ : Measure X ↦ μ {x}) hab
      rw [diracSum_apply_of_measurableSingleton, diracSum_apply_of_measurableSingleton] at hx
      have hcard : ∀ r : Fin m → X,
          (∑ i : Fin m, ({x} : Set X).indicator 1 (r i)) =
            ((Finset.univ.filter fun i ↦ r i = x).card : ℝ≥0∞) := fun r ↦ by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : r i = x <;> simp [hi]
      rw [hcard p, hcard q] at hx
      exact Nat.cast_inj.1 hx

/-- Two unordered tuples have equal counting measures iff they are equal. -/
@[simp]
theorem toMeasure_inj [MeasurableSingletonClass X] {a b : UnorderedTuple m X} :
    a.toMeasure = b.toMeasure ↔ a = b :=
  toMeasure_injective.eq_iff

end Measure

section PseudoMetric

variable {m : ℕ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma inf_perm_sum_dist_sq_congr {p₁ p₂ q₁ q₂ : Fin m → X}
    (hp : ofTuple p₁ = ofTuple p₂) (hq : ofTuple q₁ = ofTuple q₂) :
    (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist (p₁ i) (q₁ (σ i)) ^ 2) =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist (p₂ i) (q₂ (σ i)) ^ 2 := by
  obtain ⟨τ₁, rfl⟩ := ofTuple_eq_ofTuple_iff.1 hp
  obtain ⟨τ₂, rfl⟩ := ofTuple_eq_ofTuple_iff.1 hq
  let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    (Equiv.mulLeft τ₂).trans (Equiv.mulRight τ₁⁻¹)
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      ∑ i : Fin m, dist (p₁ (τ₁ i)) (q₁ (τ₂ (σ i))) ^ 2 =
        ∑ j : Fin m, dist (p₁ j) (q₁ (e σ j)) ^ 2 := fun σ ↦ by
    rw [← Equiv.sum_comp τ₁⁻¹]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [e, Equiv.Perm.mul_apply]
  simp_rw [Function.comp_apply, hterm]
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' _ _ fun σ _ ↦ Finset.inf'_le _ (Finset.mem_univ (e σ))
  · refine Finset.le_inf' _ _ fun σ _ ↦ ?_
    have hle := Finset.inf'_le
      (fun τ : Equiv.Perm (Fin m) ↦ ∑ j : Fin m, dist (p₁ j) (q₁ (e τ j)) ^ 2)
      (Finset.mem_univ (e.symm σ))
    rwa [e.apply_symm_apply] at hle

private lemma inf_perm_sum_dist_sq_nonneg (p q : Fin m → X) :
    0 ≤ Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
      ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2 :=
  Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Canonical quadratic Wasserstein pseudometric on `UnorderedTuple m X` when `X` is a
pseudometric space. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (UnorderedTuple m X) where
  dist a b := Real.sqrt <| Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
    ∑ i : Fin m, dist ((exists_ofTuple_eq a).choose i) ((exists_ofTuple_eq b).choose (σ i)) ^ 2
  dist_self a := by
    have hle : (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist ((exists_ofTuple_eq a).choose i)
          ((exists_ofTuple_eq a).choose (σ i)) ^ 2) ≤ 0 := by
      refine (Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))).trans_eq ?_
      simp
    exact Real.sqrt_eq_zero'.2 hle
  dist_comm a b := by
    have hle_symm : ∀ x y : UnorderedTuple m X,
        (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
          ∑ i : Fin m, dist ((exists_ofTuple_eq x).choose i)
            ((exists_ofTuple_eq y).choose (σ i)) ^ 2) ≤
        Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
          ∑ i : Fin m, dist ((exists_ofTuple_eq y).choose i)
            ((exists_ofTuple_eq x).choose (σ i)) ^ 2 := fun x y ↦ by
      refine Finset.le_inf' _ _ fun σ _ ↦ ?_
      refine (Finset.inf'_le
        (fun τ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m,
          dist ((exists_ofTuple_eq x).choose i) ((exists_ofTuple_eq y).choose (τ i)) ^ 2)
        (Finset.mem_univ σ⁻¹)).trans_eq ?_
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [dist_comm]
    exact congrArg Real.sqrt (le_antisymm (hle_symm a b) (hle_symm b a))
  dist_triangle a b c := by
    set p := (exists_ofTuple_eq a).choose
    set q := (exists_ofTuple_eq b).choose
    set r := (exists_ofTuple_eq c).choose
    obtain ⟨σ₁, -, hσ₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2)
    obtain ⟨σ₂, -, hσ₂⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, dist (q i) (r (σ i)) ^ 2)
    rw [hσ₁, hσ₂]
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ dist (p i) (q (σ₁ i))
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ dist (q (σ₁ i)) (r (σ₂ (σ₁ i)))
    have hu : ‖u‖ = Real.sqrt (∑ i : Fin m, dist (p i) (q (σ₁ i)) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp [u]
    have hv : ‖v‖ = Real.sqrt (∑ i : Fin m, dist (q i) (r (σ₂ i)) ^ 2) := by
      rw [EuclideanSpace.norm_eq, ← Equiv.sum_comp σ₁ (fun j ↦ dist (q j) (r (σ₂ j)) ^ 2)]
      simp [v]
    have huv : Real.sqrt (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist (p i) (r (σ i)) ^ 2) ≤ ‖u + v‖ := by
      refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (Finset.inf'_le (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, dist (p i) (r (σ i)) ^ 2)
        (Finset.mem_univ (σ₂ * σ₁))).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri : dist (p i) (r ((σ₂ * σ₁) i)) ≤ (u + v) i := by
        simpa [u, v, Equiv.Perm.mul_apply] using dist_triangle (p i) (q (σ₁ i)) (r (σ₂ (σ₁ i)))
      have hnn : 0 ≤ dist (p i) (r ((σ₂ * σ₁) i)) := dist_nonneg
      nlinarith [htri, hnn]
    exact huv.trans ((norm_add_le u v).trans_eq (by rw [hu, hv]))

/-- Permutation-infimum formula for `dist` on ordered representatives in `UnorderedTuple m X`. -/
theorem dist_ofTuple (p q : Fin m → X) :
    dist (ofTuple p) (ofTuple q) =
      Real.sqrt (Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2) := by
  change Real.sqrt _ = _
  rw [inf_perm_sum_dist_sq_congr (exists_ofTuple_eq (ofTuple p)).choose_spec
    (exists_ofTuple_eq (ofTuple q)).choose_spec]

/-- Squared permutation-infimum formula for `dist` on ordered representatives. -/
theorem dist_ofTuple_sq (p q : Fin m → X) :
    dist (ofTuple p) (ofTuple q) ^ 2 =
      Finset.univ.inf' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2 := by
  rw [dist_ofTuple, Real.sq_sqrt (inf_perm_sum_dist_sq_nonneg p q)]

/-- Any permutation `σ` bounds `dist (ofTuple p) (ofTuple q)` by `√(∑ d(pᵢ, q_{σᵢ})²)`. -/
theorem dist_ofTuple_le_sqrt_sum (p q : Fin m → X) (σ : Equiv.Perm (Fin m)) :
    dist (ofTuple p) (ofTuple q) ≤ Real.sqrt (∑ i : Fin m, dist (p i) (q (σ i)) ^ 2) := by
  rw [dist_ofTuple]
  exact Real.sqrt_le_sqrt (Finset.inf'_le _ (Finset.mem_univ σ))

/-- Any permutation `σ` bounds `dist (ofTuple p) (ofTuple q) ^ 2` by `∑ d(pᵢ, q_{σᵢ})²`. -/
theorem dist_ofTuple_sq_le_sum (p q : Fin m → X) (σ : Equiv.Perm (Fin m)) :
    dist (ofTuple p) (ofTuple q) ^ 2 ≤ ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2 := by
  rw [dist_ofTuple_sq]
  exact Finset.inf'_le _ (Finset.mem_univ σ)

/-- There exists an optimal permutation `σ : Equiv.Perm (Fin m)` attaining
`dist (ofTuple p) (ofTuple q) ^ 2`. -/
theorem exists_perm_dist_ofTuple_sq (p q : Fin m → X) :
    ∃ σ : Equiv.Perm (Fin m),
      dist (ofTuple p) (ofTuple q) ^ 2 = ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2 := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2)
  exact ⟨σ, (dist_ofTuple_sq p q).trans hσ⟩

/-- Pushforward along a `K`-Lipschitz map is `K`-Lipschitz on `UnorderedTuple m X`. -/
theorem lipschitzWith_map {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (UnorderedTuple.map f (m := m)) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  induction a using UnorderedTuple.ind with
  | h p =>
    induction b using UnorderedTuple.ind with
    | h q =>
      obtain ⟨σ, hσ⟩ := exists_perm_dist_ofTuple_sq p q
      rw [map_ofTuple, map_ofTuple]
      refine (dist_ofTuple_le_sqrt_sum (f ∘ p) (f ∘ q) σ).trans ?_
      have hsum : ∑ i : Fin m, dist (f (p i)) (f (q (σ i))) ^ 2 ≤
          ((K : ℝ) ^ 2) * ∑ i : Fin m, dist (p i) (q (σ i)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle : dist (f (p i)) (f (q (σ i))) ≤ (K : ℝ) * dist (p i) (q (σ i)) :=
          hf.dist_le_mul _ _
        have hsq := pow_le_pow_left₀ dist_nonneg hle 2
        simpa [mul_pow] using hsq
      have hroot := Real.sqrt_le_sqrt hsum
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq K.coe_nonneg, ← hσ,
        Real.sqrt_sq dist_nonneg] at hroot
      exact hroot

/-- Pushforward along an isometry is an isometry on `UnorderedTuple m X`. -/
theorem isometry_map {f : X → Y} (hf : Isometry f) :
    Isometry (UnorderedTuple.map f (m := m)) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  induction a using UnorderedTuple.ind with
  | h p =>
    induction b using UnorderedTuple.ind with
    | h q =>
      rw [map_ofTuple, map_ofTuple, dist_ofTuple, dist_ofTuple]
      congr 1
      refine Finset.inf'_congr Finset.univ_nonempty rfl fun σ _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, hf.dist_eq]

/-- **Exact Wasserstein bridge (extended distance)**: `edist a b` on `UnorderedTuple m X` equals
`TauCeti.wassersteinEDist 2 a.toMeasure b.toMeasure`. -/
theorem edist_eq_wassersteinEDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : UnorderedTuple m X) :
    edist a b = TauCeti.wassersteinEDist 2 a.toMeasure b.toMeasure := by
  induction a using UnorderedTuple.ind with
  | h p =>
    induction b using UnorderedTuple.ind with
    | h q =>
      rw [toMeasure_ofTuple, toMeasure_ofTuple]
      have hsq : edist (ofTuple p) (ofTuple q) ^ 2 =
          TauCeti.wassersteinEDist 2 (diracSum p) (diracSum q) ^ 2 := by
        rw [wassersteinEDist_two_diracSum_sq p q, edist_dist,
          ← ENNReal.ofReal_pow dist_nonneg]
        obtain ⟨σ₀, hσ₀⟩ := exists_perm_dist_ofTuple_sq p q
        rw [hσ₀]
        refine le_antisymm ?_ ?_
        · refine le_iInf fun σ ↦ ?_
          have hle := dist_ofTuple_sq_le_sum p q σ
          rw [hσ₀] at hle
          calc
            ENNReal.ofReal (∑ i : Fin m, dist (p i) (q (σ₀ i)) ^ 2)
                ≤ ENNReal.ofReal (∑ i : Fin m, dist (p i) (q (σ i)) ^ 2) :=
              ENNReal.ofReal_le_ofReal hle
            _ = ∑ i : Fin m, edist (p i) (q (σ i)) ^ 2 := by
              rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
        · refine (iInf_le _ σ₀).trans_eq ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [edist_dist, ENNReal.ofReal_pow dist_nonneg]
      have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (1 / 2 : ℝ)) hsq
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul] at hpow
      norm_num at hpow
      exact hpow

/-- **Exact Wasserstein bridge (real distance)**: `dist a b` on `UnorderedTuple m X` equals
`(TauCeti.wassersteinEDist 2 a.toMeasure b.toMeasure).toReal`. -/
theorem dist_eq_wassersteinDist [MeasurableSpace X] [MeasurableSingletonClass X]
    (a b : UnorderedTuple m X) :
    dist a b = (TauCeti.wassersteinEDist 2 a.toMeasure b.toMeasure).toReal := by
  rw [← edist_eq_wassersteinEDist, edist_dist, ENNReal.toReal_ofReal dist_nonneg]

end PseudoMetric

section Metric

variable {m : ℕ} {X : Type*} [MetricSpace X]

/-- Metric space structure on `UnorderedTuple m X` when `X` is a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (UnorderedTuple m X) where
  toPseudoMetricSpace := instPseudoMetricSpace
  eq_of_dist_eq_zero {a b} h := by
    induction a using UnorderedTuple.ind with
    | h p =>
      induction b using UnorderedTuple.ind with
      | h q =>
        have hsq : dist (ofTuple p) (ofTuple q) ^ 2 = 0 := by simp [h]
        obtain ⟨σ, hσ⟩ := exists_perm_dist_ofTuple_sq p q
        rw [hsq] at hσ
        have hall : ∀ i ∈ (Finset.univ : Finset (Fin m)), dist (p i) (q (σ i)) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hσ.symm
        have hpq : q ∘ σ = p := funext fun i ↦ by
          have hi := hall i (Finset.mem_univ i)
          rw [sq_eq_zero_iff, dist_eq_zero] at hi
          exact hi.symm
        rw [← hpq, ofTuple_comp_perm]

end Metric

end UnorderedTuple

/-! ### 3. One-Dimensional Sorting Isometry -/

section SortEmbed

/-- Canonical sorting embedding `UnorderedTuple m ℝ → EuclideanSpace ℝ (Fin m)` arranging the
entries of an unordered `m`-tuple of reals into nondecreasing order. -/
def sortEmbed {m : ℕ} (a : UnorderedTuple m ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    (UnorderedTuple.exists_ofTuple_eq a).choose
      (Tuple.sort (UnorderedTuple.exists_ofTuple_eq a).choose i)

/-- Definitional equation for `MeasureTheory.sortEmbed`. -/
theorem sortEmbed_def {m : ℕ} (a : UnorderedTuple m ℝ) :
    sortEmbed a = WithLp.toLp 2 fun i ↦
      (UnorderedTuple.exists_ofTuple_eq a).choose
        (Tuple.sort (UnorderedTuple.exists_ofTuple_eq a).choose i) :=
  rfl

/-- On an ordered representative `ofTuple p`, `MeasureTheory.sortEmbed` evaluates to
`p ∘ Tuple.sort p` in `EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem sortEmbed_ofTuple {m : ℕ} (p : Fin m → ℝ) :
    sortEmbed (UnorderedTuple.ofTuple p) = WithLp.toLp 2 (p ∘ Tuple.sort p) := by
  set q := (UnorderedTuple.exists_ofTuple_eq (UnorderedTuple.ofTuple p)).choose
  have hq : UnorderedTuple.ofTuple q = UnorderedTuple.ofTuple p :=
    (UnorderedTuple.exists_ofTuple_eq (UnorderedTuple.ofTuple p)).choose_spec
  obtain ⟨σ, hσ⟩ := UnorderedTuple.ofTuple_eq_ofTuple_iff.1 hq
  rw [sortEmbed_def]
  change WithLp.toLp 2 (q ∘ Tuple.sort q) = WithLp.toLp 2 (p ∘ Tuple.sort p)
  rw [← hσ, Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- The coordinates of `MeasureTheory.sortEmbed a` are nondecreasing (`Monotone`). -/
theorem monotone_sortEmbed {m : ℕ} (a : UnorderedTuple m ℝ) :
    Monotone (fun i : Fin m ↦ sortEmbed a i) := by
  induction a using UnorderedTuple.ind with
  | h p =>
    rw [sortEmbed_ofTuple]
    exact Tuple.monotone_sort p

/-- `MeasureTheory.sortEmbed` maps `0 : UnorderedTuple m ℝ` to `0 : EuclideanSpace ℝ (Fin m)`. -/
@[simp]
theorem sortEmbed_zero {m : ℕ} : sortEmbed (0 : UnorderedTuple m ℝ) = 0 := by
  rw [UnorderedTuple.zero_eq_ofTuple, sortEmbed_ofTuple]
  ext i
  simp

/-- Viewing `MeasureTheory.sortEmbed a` back as an unordered tuple recovers `a`. -/
theorem ofTuple_sortEmbed {m : ℕ} (a : UnorderedTuple m ℝ) :
    UnorderedTuple.ofTuple (fun i ↦ sortEmbed a i) = a := by
  induction a using UnorderedTuple.ind with
  | h p =>
    rw [sortEmbed_ofTuple]
    exact UnorderedTuple.ofTuple_comp_perm (Tuple.sort p) p

/-- **One-dimensional sorting isometry**: `MeasureTheory.sortEmbed` is an isometry from
`UnorderedTuple m ℝ` into `EuclideanSpace ℝ (Fin m)`. -/
theorem isometry_sortEmbed {m : ℕ} : Isometry (sortEmbed (m := m)) := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  induction a using UnorderedTuple.ind with
  | h p =>
    induction b using UnorderedTuple.ind with
    | h q =>
      let p' : Fin m → ℝ := p ∘ Tuple.sort p
      let q' : Fin m → ℝ := q ∘ Tuple.sort q
      have hp' : Monotone p' := Tuple.monotone_sort p
      have hq' : Monotone q' := Tuple.monotone_sort q
      have hsq : dist (sortEmbed (UnorderedTuple.ofTuple p))
            (sortEmbed (UnorderedTuple.ofTuple q)) ^ 2 =
          dist (UnorderedTuple.ofTuple p) (UnorderedTuple.ofTuple q) ^ 2 := by
        rw [sortEmbed_ofTuple, sortEmbed_ofTuple, EuclideanSpace.dist_sq_eq]
        have hp_eq : UnorderedTuple.ofTuple p = UnorderedTuple.ofTuple p' :=
          (UnorderedTuple.ofTuple_comp_perm (Tuple.sort p) p).symm
        have hq_eq : UnorderedTuple.ofTuple q = UnorderedTuple.ofTuple q' :=
          (UnorderedTuple.ofTuple_comp_perm (Tuple.sort q) q).symm
        rw [hp_eq, hq_eq, UnorderedTuple.dist_ofTuple_sq p' q']
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' _ _ fun σ _ ↦ ?_
          have hrearr : ∑ i : Fin m, p' i * q' (σ i) ≤ ∑ i : Fin m, p' i * q' i :=
            (hp'.monovary hq').sum_mul_comp_perm_le_sum_mul
          have hqsq : ∑ i : Fin m, q' (σ i) ^ 2 = ∑ i : Fin m, q' i ^ 2 :=
            Equiv.sum_comp σ (fun j ↦ q' j ^ 2)
          have hl : (∑ i : Fin m, dist (p' i) (q' i) ^ 2) =
              ∑ i : Fin m, p' i ^ 2 - 2 * ∑ i : Fin m, p' i * q' i + ∑ i : Fin m, q' i ^ 2 := by
            simp_rw [Real.dist_eq, sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              mul_assoc, ← Finset.mul_sum]
          have hr : (∑ i : Fin m, dist (p' i) (q' (σ i)) ^ 2) =
              ∑ i : Fin m, p' i ^ 2 - 2 * ∑ i : Fin m, p' i * q' (σ i) +
                ∑ i : Fin m, q' (σ i) ^ 2 := by
            simp_rw [Real.dist_eq, sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              mul_assoc, ← Finset.mul_sum]
          change ∑ i : Fin m, dist (p' i) (q' i) ^ 2 ≤ _
          rw [hl, hr, hqsq]
          linarith
        · exact Finset.inf'_le
            (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m, dist (p' i) (q' (σ i)) ^ 2)
            (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hsq

end SortEmbed

/-! ### 4. Almgren's Bi-Lipschitz Embedding Theorem -/

section AlmgrenGrid

/-- Grid unit-ball direction vector `e_a ∈ EuclideanSpace ℝ (Fin n)` with coordinates
`aᵢ / (√n * (2 m²))` for `a : Fin n → Fin (2 * m ^ 2)`. -/
def almgrenGridVec (n m : ℕ) (a : Fin n → Fin (2 * m ^ 2)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (a i : ℝ) / (Real.sqrt n * ((2 * m ^ 2 : ℕ) : ℝ))

/-- Definitional equation for `MeasureTheory.almgrenGridVec`. -/
theorem almgrenGridVec_def (n m : ℕ) (a : Fin n → Fin (2 * m ^ 2)) :
    almgrenGridVec n m a =
      WithLp.toLp 2 fun i ↦ (a i : ℝ) / (Real.sqrt n * ((2 * m ^ 2 : ℕ) : ℝ)) :=
  rfl

/-- Every grid direction vector `MeasureTheory.almgrenGridVec n m a` has norm at most `1`. -/
theorem norm_almgrenGridVec_le_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (a : Fin n → Fin (2 * m ^ 2)) : ‖almgrenGridVec n m a‖ ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hL_pos : (0 : ℝ) < ((2 * m ^ 2 : ℕ) : ℝ) := by positivity
  have hsq : ‖almgrenGridVec n m a‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin n, (almgrenGridVec n m a i) ^ 2
          ≤ ∑ _i : Fin n, (1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [almgrenGridVec_def, PiLp.toLp_apply]
            have hai : (a i : ℝ) ≤ ((2 * m ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast (a i).isLt.le
            have hdiv : ((a i : ℝ) / (Real.sqrt n * ((2 * m ^ 2 : ℕ) : ℝ))) ^ 2 ≤
                (((2 * m ^ 2 : ℕ) : ℝ) / (Real.sqrt n * ((2 * m ^ 2 : ℕ) : ℝ))) ^ 2 := by
              refine pow_le_pow_left₀ (by positivity) ?_ 2
              exact div_le_div_of_nonneg_right hai (by positivity)
            refine hdiv.trans_eq ?_
            have hsimp : (((2 * m ^ 2 : ℕ) : ℝ) / (Real.sqrt n * ((2 * m ^ 2 : ℕ) : ℝ))) =
                1 / Real.sqrt n := by
              field_simp [hsqrt_pos.ne', hL_pos.ne']
            rw [hsimp, one_div, inv_pow, Real.sq_sqrt hn_pos.le, one_div]
      _ = 1 := by
            simp [Finset.sum_const, nsmul_eq_mul, hn_pos.ne']
  nlinarith [norm_nonneg (almgrenGridVec n m a)]

/-- Deterministic grid projection embedding of `UnorderedTuple m (EuclideanSpace ℝ (Fin n))` into
`EuclideanSpace ℝ (Fin ((2 * m ^ 2) ^ n * m))`. -/
def almgrenGridEmbed (n m : ℕ) (p : UnorderedTuple m (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin ((2 * m ^ 2) ^ n * m)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Fintype.equivFin _).trans (finCongr (by simp)))
    (WithLp.toLp 2 fun ai : (Fin n → Fin (2 * m ^ 2)) × Fin m ↦
      (1 / Real.sqrt (((2 * m ^ 2 : ℕ) : ℝ) ^ n)) *
        sortEmbed (p.map fun x ↦ inner ℝ x (almgrenGridVec n m ai.1)) ai.2)

/-- `MeasureTheory.almgrenGridEmbed n m` sends `0` to `0`. -/
@[simp]
theorem almgrenGridEmbed_zero (n m : ℕ) : almgrenGridEmbed n m 0 = 0 := by
  rw [almgrenGridEmbed]
  have hzero : (WithLp.toLp 2 fun ai : (Fin n → Fin (2 * m ^ 2)) × Fin m ↦
      (1 / Real.sqrt (((2 * m ^ 2 : ℕ) : ℝ) ^ n)) *
        sortEmbed ((0 : UnorderedTuple m (EuclideanSpace ℝ (Fin n))).map
          fun x ↦ inner ℝ x (almgrenGridVec n m ai.1)) ai.2) = 0 := by
    ext ai
    have hmap : (0 : UnorderedTuple m (EuclideanSpace ℝ (Fin n))).map
        (fun x ↦ inner ℝ x (almgrenGridVec n m ai.1)) = 0 :=
      UnorderedTuple.map_zero (inner_zero_left _)
    simp [hmap]
  rw [hzero, map_zero]

private lemma almgrenGridEmbed_norm_sub_sq (n m : ℕ)
    (p q : UnorderedTuple m (EuclideanSpace ℝ (Fin n))) :
    ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖ ^ 2 =
      (1 / (((2 * m ^ 2 : ℕ) : ℝ) ^ n)) *
        ∑ a : Fin n → Fin (2 * m ^ 2),
          ‖sortEmbed (p.map fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
            sortEmbed (q.map fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2 := by
  let iso : EuclideanSpace ℝ ((Fin n → Fin (2 * m ^ 2)) × Fin m) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin ((2 * m ^ 2) ^ n * m)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Fintype.equivFin _).trans (finCongr (by simp)))
  have hsub : almgrenGridEmbed n m p - almgrenGridEmbed n m q =
      iso (WithLp.toLp 2 fun ai : (Fin n → Fin (2 * m ^ 2)) × Fin m ↦
        (1 / Real.sqrt (((2 * m ^ 2 : ℕ) : ℝ) ^ n)) *
          (sortEmbed (p.map fun x ↦ inner ℝ x (almgrenGridVec n m ai.1)) ai.2 -
            sortEmbed (q.map fun x ↦ inner ℝ x (almgrenGridVec n m ai.1)) ai.2)) := by
    rw [almgrenGridEmbed, almgrenGridEmbed, ← map_sub]
    congr 1
    ext ai
    simp only [PiLp.sub_apply]
    ring
  rw [hsub, iso.norm_map, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [mul_pow, one_div, inv_pow,
    Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) n), ← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma almgren_bad_grid_card_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (v : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.filter fun a : Fin n → Fin (2 * m ^ 2) ↦
      |inner ℝ v (almgrenGridVec n m a)| <
        (1 / (2 * (n : ℝ) * ((2 * m ^ 2 : ℕ) : ℝ))) * ‖v‖).card ≤
      (2 * m ^ 2) ^ (n - 1) := by
  set L : ℕ := 2 * m ^ 2
  set δ : ℝ := 1 / (2 * (n : ℝ) * (L : ℝ))
  let B : Finset (Fin n → Fin L) :=
    Finset.univ.filter fun a ↦ |inner ℝ v (almgrenGridVec n m a)| < δ * ‖v‖
  change B.card ≤ L ^ (n - 1)
  by_cases hv : v = 0
  · subst hv
    have hB : B = ∅ := Finset.filter_eq_empty_iff.2 fun a _ ↦ by simp
    rw [hB, Finset.card_empty]
    exact Nat.zero_le _
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm_sq : ∑ k : Fin n, (u k) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne', one_pow]
  have hk₀_ex : ∃ k₀ : Fin n, 1 / (n : ℝ) ≤ (u k₀) ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ ↦ hlt k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      one_div, mul_inv_cancel₀ hn_pos.ne'] at hsum
    linarith
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hk₀_abs : 1 / Real.sqrt n ≤ |u k₀| := by
    have hrt := Real.sqrt_le_sqrt hk₀
    rwa [one_div, Real.sqrt_inv, Real.sqrt_sq_eq_abs, ← one_div] at hrt
  let πOff : (Fin n → Fin L) → ({k : Fin n // k ≠ k₀} → Fin L) := fun a k ↦ a k.val
  have hinj : Set.InjOn πOff (B : Set (Fin n → Fin L)) := by
    intro a ha a' ha' hπ
    have haB : |inner ℝ v (almgrenGridVec n m a)| < δ * ‖v‖ := (Finset.mem_filter.1 ha).2
    have ha'B : |inner ℝ v (almgrenGridVec n m a')| < δ * ‖v‖ := (Finset.mem_filter.1 ha').2
    have hdiff_lt : |inner ℝ u (almgrenGridVec n m a - almgrenGridVec n m a')| <
        1 / ((n : ℝ) * (L : ℝ)) := by
      have hu_lt : ∀ b : Fin n → Fin L,
          |inner ℝ v (almgrenGridVec n m b)| < δ * ‖v‖ →
            |inner ℝ u (almgrenGridVec n m b)| < δ :=
        fun b hb ↦ by
          rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.2 hv_pos.le),
            inv_mul_lt_iff₀ hv_pos, mul_comm ‖v‖ δ]
          exact hb
      have htri : |inner ℝ u (almgrenGridVec n m a - almgrenGridVec n m a')| ≤
          |inner ℝ u (almgrenGridVec n m a)| + |inner ℝ u (almgrenGridVec n m a')| := by
        rw [inner_sub_right]
        exact abs_sub _ _
      have h2δ : 2 * δ = 1 / ((n : ℝ) * (L : ℝ)) := by
        dsimp [δ]
        field_simp [hn_pos.ne', hL_pos.ne']
      linarith [hu_lt a haB, hu_lt a' ha'B]
    have hdiff_coord : inner ℝ u (almgrenGridVec n m a - almgrenGridVec n m a') =
        (((a k₀ : ℝ) - (a' k₀ : ℝ)) / (Real.sqrt n * (L : ℝ))) * u k₀ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single k₀]
      · simp only [PiLp.sub_apply, almgrenGridVec_def, Real.inner_apply]
        dsimp [L]
        ring
      · intro k _ hk
        have hkeq : a k = a' k := congrFun hπ ⟨k, hk⟩
        simp [almgrenGridVec_def, hkeq]
      · intro hk
        exact absurd (Finset.mem_univ k₀) hk
    set dR : ℝ := (a k₀ : ℝ) - (a' k₀ : ℝ)
    have hdiff_ge : |dR| / ((n : ℝ) * (L : ℝ)) ≤
        |inner ℝ u (almgrenGridVec n m a - almgrenGridVec n m a')| := by
      rw [hdiff_coord, abs_mul, abs_div, abs_of_pos (mul_pos hsqrt_pos hL_pos)]
      calc
        |dR| / ((n : ℝ) * (L : ℝ))
            = (|dR| / (Real.sqrt n * (L : ℝ))) * (1 / Real.sqrt n) := by
              have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
              field_simp [hsqrt_pos.ne', hL_pos.ne', hn_pos.ne']
              rw [hsqn]
        _ ≤ (|dR| / (Real.sqrt n * (L : ℝ))) * |u k₀| :=
              mul_le_mul_of_nonneg_left hk₀_abs (div_nonneg (abs_nonneg _) (by positivity))
    have habs_lt_one : |dR| < 1 := by
      have hdiv_lt : |dR| / ((n : ℝ) * (L : ℝ)) < 1 / ((n : ℝ) * (L : ℝ)) :=
        hdiff_ge.trans_lt hdiff_lt
      exact (div_lt_div_iff_of_pos_right (mul_pos hn_pos hL_pos)).1 hdiv_lt
    have hk₀_eq : a k₀ = a' k₀ := by
      have hcast : |(((a k₀ : ℤ) - (a' k₀ : ℤ) : ℤ) : ℝ)| < 1 := by
        simpa [dR] using habs_lt_one
      have hint : |(a k₀ : ℤ) - (a' k₀ : ℤ)| < 1 := by exact_mod_cast hcast
      have hzero : (a k₀ : ℤ) - (a' k₀ : ℤ) = 0 := Int.abs_lt_one_iff.1 hint
      exact Fin.ext (by omega)
    funext k
    by_cases hk : k = k₀
    · subst hk; exact hk₀_eq
    · exact congrFun hπ ⟨k, hk⟩
  have hcard_le : B.card ≤ Fintype.card ({k : Fin n // k ≠ k₀} → Fin L) :=
    Finset.card_le_card_of_injOn πOff (fun _ _ ↦ Finset.mem_univ _) hinj
  refine hcard_le.trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

/-- **Quadratic Almgren bi-Lipschitz distortion bound** (for `n ≥ 1` and `m ≥ 1`):
`MeasureTheory.almgrenGridEmbed n m` is `1`-Lipschitz and satisfies the lower bound
`dist p q / (4 * Real.sqrt 2 * n * m ^ 2) ≤ ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖`. -/
theorem almgrenGridEmbed_bounds {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p q : UnorderedTuple m (EuclideanSpace ℝ (Fin n))) :
    dist p q / (4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2) ≤
        ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖ ∧
      ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖ ≤ dist p q := by
  classical
  set L : ℕ := 2 * m ^ 2
  set δ : ℝ := 1 / (2 * (n : ℝ) * (L : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hLn_pos : (0 : ℝ) < (L : ℝ) ^ n := pow_pos hL_pos n
  have hδ_pos : 0 < δ := by positivity
  have hupper : ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖ ≤ dist p q := by
    have hsq : ‖almgrenGridEmbed n m p - almgrenGridEmbed n m q‖ ^ 2 ≤ dist p q ^ 2 := by
      rw [almgrenGridEmbed_norm_sub_sq]
      calc
        (1 / ((L : ℝ) ^ n)) * ∑ a : Fin n → Fin L,
            ‖sortEmbed (p.map fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
              sortEmbed (q.map fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2
            ≤ (1 / ((L : ℝ) ^ n)) * ∑ _a : Fin n → Fin L, dist p q ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
              have hproj_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
                  inner ℝ x (almgrenGridVec n m a)) :=
                LipschitzWith.of_dist_le_mul fun x y ↦ by
                  rw [Real.dist_eq, ← inner_sub_left, NNReal.coe_one, one_mul, dist_eq_norm]
                  exact (abs_real_inner_le_norm (x - y) (almgrenGridVec n m a)).trans
                    (mul_le_of_le_one_right (norm_nonneg _) (norm_almgrenGridVec_le_one hn hm a))
              have hmap_le : dist (p.map fun x ↦ inner ℝ x (almgrenGridVec n m a))
                  (q.map fun x ↦ inner ℝ x (almgrenGridVec n m a)) ≤ dist p q := by
                simpa using (UnorderedTuple.lipschitzWith_map (m := m) hproj_lip).dist_le_mul p q
              have hsort_eq : ‖sortEmbed (p.map fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
                    sortEmbed (q.map fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ =
                  dist (p.map fun x ↦ inner ℝ x (almgrenGridVec n m a))
                    (q.map fun x ↦ inner ℝ x (almgrenGridVec n m a)) := by
                rw [← dist_eq_norm]
                exact isometry_sortEmbed.dist_eq _ _
              rw [hsort_eq]
              exact pow_le_pow_left₀ dist_nonneg hmap_le 2
        _ = dist p q ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, hLn_pos.ne']
    exact (abs_le_of_sq_le_sq' hsq dist_nonneg).2
  refine ⟨?_, hupper⟩
  induction p using UnorderedTuple.ind with
  | h pt =>
    induction q using UnorderedTuple.ind with
    | h qt =>
      let B : Fin m → Fin m → Finset (Fin n → Fin L) := fun i j ↦
        Finset.univ.filter fun a ↦
          |inner ℝ (pt i - qt j) (almgrenGridVec n m a)| < δ * ‖pt i - qt j‖
      let Bad : Finset (Fin n → Fin L) :=
        Finset.univ.biUnion fun ij : Fin m × Fin m ↦ B ij.1 ij.2
      let Good : Finset (Fin n → Fin L) := Finset.univ \ Bad
      have hBad_card : Bad.card ≤ m ^ 2 * L ^ (n - 1) := by
        calc
          Bad.card ≤ ∑ ij : Fin m × Fin m, (B ij.1 ij.2).card := Finset.card_biUnion_le
          _ ≤ ∑ _ij : Fin m × Fin m, L ^ (n - 1) :=
                Finset.sum_le_sum fun ij _ ↦ almgren_bad_grid_card_le hn hm (pt ij.1 - qt ij.2)
          _ = m ^ 2 * L ^ (n - 1) := by
                simp [Finset.sum_const, sq]
      have hLn_split : L ^ n = 2 * m ^ 2 * L ^ (n - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
        rw [Nat.succ_sub_one, pow_succ', mul_assoc]
      have hBad_le_Ln : Bad.card ≤ L ^ n := by
        have hle := Finset.card_le_univ Bad
        simpa using hle
      have hGood_card : ((L : ℝ) ^ n) / 2 ≤ (Good.card : ℝ) := by
        have hGood_nat : Good.card = L ^ n - Bad.card := by
          rw [Finset.card_sdiff]
          simp [Finset.card_univ]
        rw [hGood_nat, Nat.cast_sub hBad_le_Ln, Nat.cast_pow]
        have hBad_real : (Bad.card : ℝ) ≤ (m : ℝ) ^ 2 * (L : ℝ) ^ (n - 1) := by
          exact_mod_cast hBad_card
        have hLn_real : (L : ℝ) ^ n = 2 * (m : ℝ) ^ 2 * (L : ℝ) ^ (n - 1) := by
          exact_mod_cast hLn_split
        linarith
      set Dsq : ℝ := dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) ^ 2
      have hGood_bound : ∀ a ∈ Good,
          δ ^ 2 * Dsq ≤
            ‖sortEmbed ((UnorderedTuple.ofTuple pt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
              sortEmbed ((UnorderedTuple.ofTuple qt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2 := by
        intro a ha
        have ha_not_bad : a ∉ Bad := (Finset.mem_sdiff.1 ha).2
        have ha_good : ∀ i j : Fin m,
            δ * ‖pt i - qt j‖ ≤ |inner ℝ (pt i - qt j) (almgrenGridVec n m a)| := by
          intro i j
          by_contra hlt
          push Not at hlt
          exact ha_not_bad (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩⟩)
        rw [← dist_eq_norm, isometry_sortEmbed.dist_eq, UnorderedTuple.map_ofTuple,
          UnorderedTuple.map_ofTuple]
        obtain ⟨σ, hσ⟩ := UnorderedTuple.exists_perm_dist_ofTuple_sq
          ((fun x ↦ inner ℝ x (almgrenGridVec n m a)) ∘ pt)
          ((fun x ↦ inner ℝ x (almgrenGridVec n m a)) ∘ qt)
        rw [hσ]
        calc
          δ ^ 2 * Dsq
              ≤ δ ^ 2 * ∑ i : Fin m, dist (pt i) (qt (σ i)) ^ 2 :=
                mul_le_mul_of_nonneg_left (UnorderedTuple.dist_ofTuple_sq_le_sum pt qt σ)
                  (sq_nonneg δ)
          _ = ∑ i : Fin m, (δ * ‖pt i - qt (σ i)‖) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [dist_eq_norm, mul_pow]
          _ ≤ ∑ i : Fin m,
                dist (inner ℝ (pt i) (almgrenGridVec n m a))
                  (inner ℝ (qt (σ i)) (almgrenGridVec n m a)) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.dist_eq, sq_abs, ← inner_sub_left]
                simpa [sq_abs] using pow_le_pow_left₀ (by positivity) (ha_good i (σ i)) 2
      have hlow_sq : (dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) /
            (4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2)) ^ 2 ≤
          ‖almgrenGridEmbed n m (UnorderedTuple.ofTuple pt) -
            almgrenGridEmbed n m (UnorderedTuple.ofTuple qt)‖ ^ 2 := by
        rw [almgrenGridEmbed_norm_sub_sq]
        have hsub_sum :
            ∑ a ∈ Good, ‖sortEmbed ((UnorderedTuple.ofTuple pt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
              sortEmbed ((UnorderedTuple.ofTuple qt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2 ≤
            ∑ a : Fin n → Fin L, ‖sortEmbed ((UnorderedTuple.ofTuple pt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
              sortEmbed ((UnorderedTuple.ofTuple qt).map
                fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        have hsum_good :
            (Good.card : ℝ) * (δ ^ 2 * Dsq) ≤
              ∑ a ∈ Good, ‖sortEmbed ((UnorderedTuple.ofTuple pt).map
                  fun x ↦ inner ℝ x (almgrenGridVec n m a)) -
                sortEmbed ((UnorderedTuple.ofTuple qt).map
                  fun x ↦ inner ℝ x (almgrenGridVec n m a))‖ ^ 2 := by
          calc
            (Good.card : ℝ) * (δ ^ 2 * Dsq)
                = ∑ _a ∈ Good, (δ ^ 2 * Dsq) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum hGood_bound
        have hden : (1 / 2 : ℝ) * δ ^ 2 * Dsq ≤
            (1 / ((L : ℝ) ^ n)) * ((Good.card : ℝ) * (δ ^ 2 * Dsq)) := by
          have hnonneg : 0 ≤ δ ^ 2 * Dsq := by positivity
          calc
            (1 / 2 : ℝ) * δ ^ 2 * Dsq
                = (1 / ((L : ℝ) ^ n)) * (((L : ℝ) ^ n / 2) * (δ ^ 2 * Dsq)) := by
                  field_simp [hLn_pos.ne']
            _ ≤ (1 / ((L : ℝ) ^ n)) * ((Good.card : ℝ) * (δ ^ 2 * Dsq)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGood_card hnonneg)
                    (by positivity)
        have hcoef : (dist (UnorderedTuple.ofTuple pt) (UnorderedTuple.ofTuple qt) /
              (4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2)) ^ 2 =
            (1 / 2 : ℝ) * δ ^ 2 * Dsq := by
          have hL_eq : (L : ℝ) = 2 * (m : ℝ) ^ 2 := by push_cast [L]; ring
          dsimp [δ, Dsq]
          rw [hL_eq, div_pow, mul_pow, mul_pow, mul_pow]
          norm_num
          ring
        rw [hcoef]
        exact hden.trans (mul_le_mul_of_nonneg_left (hsum_good.trans hsub_sum) (by positivity))
      exact (abs_le_of_sq_le_sq' hlow_sq (norm_nonneg _)).2

/-- **Quadratic-distortion Almgren bi-Lipschitz embedding** for `n ≥ 1` and `m ≥ 1`. -/
theorem exists_almgrenEmbedding_quadratic (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (N : ℕ) (ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin N)),
      ξ 0 = 0 ∧ ∀ p q,
        dist p q / (4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2) ≤ ‖ξ p - ξ q‖ ∧
          ‖ξ p - ξ q‖ ≤ dist p q :=
  ⟨(2 * m ^ 2) ^ n * m, almgrenGridEmbed n m, almgrenGridEmbed_zero n m,
    almgrenGridEmbed_bounds hn hm⟩

/-- **Almgren's Bi-Lipschitz Embedding Theorem**: for every dimension `n : ℕ`, there exists a
constant `c ≥ 1` depending only on `n` such that for every `m : ℕ` there exist `N : ℕ` and an
embedding `ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin N)` with
`ξ 0 = 0` and
`dist p q / (c * (m : ℝ) ^ (n + 1)) ≤ ‖ξ p - ξ q‖ ≤ dist p q` for all `p, q`. -/
theorem exists_almgrenEmbedding (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ m : ℕ, ∃ (N : ℕ)
      (ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin N)),
      ξ 0 = 0 ∧ ∀ p q,
        dist p q / (c * (m : ℝ) ^ (n + 1)) ≤ ‖ξ p - ξ q‖ ∧ ‖ξ p - ξ q‖ ≤ dist p q := by
  refine ⟨max 1 (4 * Real.sqrt 2 * (n : ℝ)), le_max_left _ _, fun m ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun _ ↦ 0, rfl, fun p q ↦ ?_⟩
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    simp
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, fun _ ↦ 0, rfl, fun p q ↦ ?_⟩
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    simp
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
  obtain ⟨N, ξ, hξ0, hξ_bounds⟩ := exists_almgrenEmbedding_quadratic n m hn1 hm1
  refine ⟨N, ξ, hξ0, fun p q ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hξ_bounds p q
  refine ⟨?_, hup⟩
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hc_ge : 4 * Real.sqrt 2 * (n : ℝ) ≤ max 1 (4 * Real.sqrt 2 * (n : ℝ)) := le_max_right _ _
  have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (n + 1) :=
    pow_le_pow_right₀ hm_ge (by omega : 2 ≤ n + 1)
  have hden_le : 4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2 ≤
      max 1 (4 * Real.sqrt 2 * (n : ℝ)) * (m : ℝ) ^ (n + 1) := by
    calc
      4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2
          ≤ max 1 (4 * Real.sqrt 2 * (n : ℝ)) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc_ge (sq_nonneg _)
      _ ≤ max 1 (4 * Real.sqrt 2 * (n : ℝ)) * (m : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow (le_trans zero_le_one (le_max_left _ _))
  have hden_pos : 0 < 4 * Real.sqrt 2 * (n : ℝ) * (m : ℝ) ^ 2 := by positivity
  exact (div_le_div_of_nonneg_left dist_nonneg hden_pos hden_le).trans hlow

end AlmgrenGrid

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 1D sorting and `W₂` witness for `m = 2`: `sortEmbed` sorts `![3, 1]` to `![1, 3]`,
and the optimal matching between `![3, 1]` and `![0, 4]` attains `dist = √2` and matches
`TauCeti.wassersteinEDist 2 p.toMeasure q.toMeasure`. -/
theorem unorderedTuple_finTwo_real_sortEmbed_witness :
    let p : UnorderedTuple 2 ℝ := UnorderedTuple.ofTuple ![3, 1]
    let q : UnorderedTuple 2 ℝ := UnorderedTuple.ofTuple ![0, 4]
    sortEmbed p = !₂[(1 : ℝ), 3] ∧
      dist p q = Real.sqrt 2 ∧
      TauCeti.wassersteinEDist 2 p.toMeasure q.toMeasure = ENNReal.ofReal (Real.sqrt 2) := by
  intro p q
  have hp_sort : sortEmbed p = !₂[(1 : ℝ), 3] := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).injective ?_
    have hsorted : Tuple.sort (![3, 1] : Fin 2 → ℝ) = Equiv.swap 0 1 := by
      rw [eq_comm, Tuple.eq_sort_iff]
      refine ⟨?_, fun i j hij h ↦ ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · fin_cases i <;> fin_cases j <;> simp at hij h ⊢
    ext i
    fin_cases i <;> simp [p, hsorted]
  have hq_sort : sortEmbed q = !₂[(0 : ℝ), 4] := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).injective ?_
    have hsorted : Tuple.sort (![0, 4] : Fin 2 → ℝ) = Equiv.refl (Fin 2) := by
      rw [Tuple.sort_eq_refl_iff_monotone]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    ext i
    fin_cases i <;> simp [q, hsorted]
  have hdist : dist p q = Real.sqrt 2 := by
    rw [← isometry_sortEmbed.dist_eq p q, hp_sort, hq_sort, EuclideanSpace.dist_eq,
      Fin.sum_univ_two]
    simp [Real.dist_eq]
    norm_num
  refine ⟨hp_sort, hdist, ?_⟩
  rw [← UnorderedTuple.edist_eq_wassersteinEDist, edist_dist, hdist]

/-- Concrete nontrivial non-vacuity witness for `m = 2, n = 2`: two distinct unordered `2`-tuples
in `ℝ²` (`![(0, 0), (3, 0)]` and `![(3, 1), (0, 0)]`) have positive distance `dist p q = 1`
(attained strictly by the transposition rather than the identity permutation) and are separated with
explicit positive norm by `MeasureTheory.almgrenGridEmbed 2 2`. -/
theorem unorderedTuple_finTwo_euclidean_witness :
    let p : UnorderedTuple 2 (EuclideanSpace ℝ (Fin 2)) :=
      UnorderedTuple.ofTuple ![!₂[0, 0], !₂[3, 0]]
    let q : UnorderedTuple 2 (EuclideanSpace ℝ (Fin 2)) :=
      UnorderedTuple.ofTuple ![!₂[3, 1], !₂[0, 0]]
    p ≠ q ∧ dist p q = 1 ∧ 0 < dist p q ∧
      1 / (32 * Real.sqrt 2) ≤ ‖almgrenGridEmbed 2 2 p - almgrenGridEmbed 2 2 q‖ ∧
      ‖almgrenGridEmbed 2 2 p - almgrenGridEmbed 2 2 q‖ ≤ 1 := by
  intro p q
  have hdist : dist p q = 1 := by
    refine le_antisymm ?_ ?_
    · refine (UnorderedTuple.dist_ofTuple_le_sqrt_sum _ _ (Equiv.swap 0 1)).trans_eq ?_
      rw [Fin.sum_univ_two]
      simp [EuclideanSpace.dist_sq_eq]
    · rw [UnorderedTuple.dist_ofTuple]
      refine (Real.sqrt_one.symm).trans_le (Real.sqrt_le_sqrt (Finset.le_inf' _ _ fun σ _ ↦ ?_))
      have hσ0 : σ 0 = 0 ∨ σ 0 = 1 := by
        have hlt := (σ 0).isLt
        rcases σ 0 with ⟨k, hk⟩
        interval_cases k <;> simp
      rcases hσ0 with h0 | h0
      · have h1 : σ 1 = 1 := by
          have h1_or : σ 1 = 0 ∨ σ 1 = 1 := by
            rcases σ 1 with ⟨k, hk⟩
            interval_cases k <;> simp
          exact h1_or.resolve_left fun h10 ↦ by
            have := σ.injective (h10.trans h0.symm)
            exact absurd this (by decide)
        rw [Fin.sum_univ_two, h0, h1]
        simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        norm_num
      · have h1 : σ 1 = 0 := by
          have h1_or : σ 1 = 0 ∨ σ 1 = 1 := by
            rcases σ 1 with ⟨k, hk⟩
            interval_cases k <;> simp
          exact h1_or.resolve_right fun h11 ↦ by
            have := σ.injective (h11.trans h0.symm)
            exact absurd this (by decide)
        rw [Fin.sum_univ_two, h0, h1]
        simp [EuclideanSpace.dist_sq_eq]
  have hne : p ≠ q := dist_ne_zero.1 (hdist.symm ▸ one_ne_zero)
  obtain ⟨hlow, hup⟩ := almgrenGridEmbed_bounds (n := 2) (m := 2) (by decide) (by decide) p q
  rw [hdist] at hlow hup
  have hlow' : 1 / (32 * Real.sqrt 2) ≤ ‖almgrenGridEmbed 2 2 p - almgrenGridEmbed 2 2 q‖ := by
    simpa [show (4 : ℝ) * Real.sqrt 2 * 2 * 2 ^ 2 = 32 * Real.sqrt 2 by ring] using hlow
  exact ⟨hne, hdist, hdist.symm ▸ zero_lt_one, hlow', hup⟩

end Witnesses

end MeasureTheory
