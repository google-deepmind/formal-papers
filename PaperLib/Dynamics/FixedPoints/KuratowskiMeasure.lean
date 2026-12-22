module

public import PaperLib.Analysis.Noncompactness.Kuratowski
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Kuratowski Measure of Noncompactness and Condensing Operators

This module bridges the finite-cover characterization `Dynamics.IsFiniteDiamCover` (factored onto
`Metric.HasDiamCover`) to the canonical Kuratowski measure of noncompactness
`Dynamics.kuratowskiMeasure` (an abbreviation for `Metric.kuratowskiMeasure` from
`PaperLib.Analysis.Noncompactness.Kuratowski`) on pseudometric, metric, and real seminormed spaces,
develops the calculus of compact maps (`Dynamics.IsCompactMapOn`), Kuratowski $k$-set-contractions
(`Dynamics.IsAlphaContraction`), and Sadovskii condensing operators (`Dynamics.IsCondensingOn`),
proves the straight-line homotopy bound, properness, compact fixed-point locus, and closed-range
theorem for condensing perturbations $I - f$ on closed bounded subsets of complete normed additive
commutative groups, and gives concrete witnesses on Euclidean space and
$\ell^\infty(\mathbb{N}) = (\mathbb{N} \to_b \mathbb{R})$.

## Main declarations

- `Dynamics.IsFiniteDiamCover`, `Dynamics.kuratowskiMeasure`: finite bounded diameter-$d$ covers
  (factored onto `Metric.HasDiamCover`) and compatibility abbreviation for
  `Metric.kuratowskiMeasure` on pseudometric spaces.
- `Dynamics.kuratowskiMeasure_mono`, `Dynamics.kuratowskiMeasure_closure`,
  `Dynamics.kuratowskiMeasure_union`, `Dynamics.kuratowskiMeasure_eq_zero_iff_totallyBounded`,
  `Dynamics.kuratowskiMeasure_eq_zero_iff_isCompact_closure`: compatibility lemmas factored onto
  `Metric.kuratowskiMeasure`.
- `LipschitzOnWith.kuratowskiMeasure_image_le`, `Dynamics.kuratowskiMeasure_add_le`,
  `Dynamics.kuratowskiMeasure_smul`, `Dynamics.kuratowskiMeasure_straightLineHomotopy_image_le`:
  Lipschitz image bound, Minkowski sum subadditivity, scalar homogeneity, and straight-line homotopy
  bound on real seminormed spaces.
- `Dynamics.IsCompactMapOn`, `Dynamics.IsAlphaContraction`, `Dynamics.IsCondensingOn`: compact maps,
  $k$-set-contractions, and Sadovskii condensing maps, with perturbation closure
  (`Dynamics.IsAlphaContraction.add`, `Dynamics.IsAlphaContraction.isCondensingOn_add_compact`).
- `Dynamics.IsCondensingOn.isCompact_preimage_id_sub`,
  `Dynamics.IsCondensingOn.isCompact_fixedPoints`, `Dynamics.IsCondensingOn.isClosed_image_id_sub`:
  properness of $I - f$, compactness of fixed-point loci, and closedness of $(I - f)(C)$.
- `Dynamics.unitIndicator`, `Dynamics.kuratowskiMeasure_range_unitIndicator`,
  `Dynamics.isCondensingOn_half_smul_bcf`, `Dynamics.not_isCompactMapOn_half_smul_bcf`: exact
  $\alpha(\{e_n\}) = 1$ evaluation on `ℕ →ᵇ ℝ` separating condensing operators from compact maps.

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

section KuratowskiMeasureBasic
variable {X : Type*} [PseudoMetricSpace X]

/-- Let `X` be a pseudometric space. A subset `s : Set X` admits a finite bounded cover of diameter
at most `d : ℝ` if `0 ≤ d` and `s` admits a finite diameter-`d` covering
(`Metric.HasDiamCover`). -/
@[expose]
def IsFiniteDiamCover (s : Set X) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ n : ℕ, Metric.HasDiamCover d s n

/-- Characterization of `Dynamics.IsFiniteDiamCover` via a finite bounded cover of diameter at most
`d`. -/
@[grind =]
theorem isFiniteDiamCover_iff (s : Set X) (d : ℝ) :
    IsFiniteDiamCover s d ↔ 0 ≤ d ∧ ∃ t : Finset (Set X), s ⊆ ⋃ u ∈ t, u ∧
      ∀ u ∈ t, Bornology.IsBounded u ∧ Metric.diam u ≤ d := by
  classical
  constructor
  · rintro ⟨hd, n, U, hcov, hU⟩
    refine ⟨hd, Finset.univ.image U, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
      exact Set.mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hi⟩
    · intro u hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
      exact hU i
  · rintro ⟨hd, t, hcov, ht⟩
    let e := t.equivFin
    refine ⟨hd, t.card, fun i ↦ (e.symm i).val, ?_, fun i ↦ ht _ (e.symm i).property⟩
    intro x hx
    obtain ⟨u, hut, hxu⟩ := Set.mem_iUnion₂.mp (hcov hx)
    refine Set.mem_iUnion.mpr ⟨e ⟨u, hut⟩, ?_⟩
    simpa using hxu

/-- Definitional equality for `Dynamics.IsFiniteDiamCover`. -/
theorem isFiniteDiamCover_def (s : Set X) (d : ℝ) :
    IsFiniteDiamCover s d = (0 ≤ d ∧ ∃ t : Finset (Set X), s ⊆ ⋃ u ∈ t, u ∧
      ∀ u ∈ t, Bornology.IsBounded u ∧ Metric.diam u ≤ d) :=
  propext (isFiniteDiamCover_iff s d)

/-- Kuratowski measure of noncompactness $\alpha(s)$ of a subset `s : Set X` in a pseudometric
space, consolidated onto `Metric.kuratowskiMeasure`. -/
noncomputable abbrev kuratowskiMeasure (s : Set X) : ℝ :=
  Metric.kuratowskiMeasure s

/-- Every bounded subset `s : Set X` admits the singleton cover `{s}` of diameter `Metric.diam s`.
-/
theorem isFiniteDiamCover_diam {s : Set X} (hs : Bornology.IsBounded s) :
    IsFiniteDiamCover s (Metric.diam s) :=
  ⟨Metric.diam_nonneg, 1, fun _ ↦ s, fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩,
    fun _ ↦ ⟨hs, le_rfl⟩⟩

/-- For any bounded subset `s : Set X`, the set of admissible cover diameters is nonempty. -/
theorem nonempty_isFiniteDiamCover {s : Set X} (hs : Bornology.IsBounded s) :
    {d : ℝ | IsFiniteDiamCover s d}.Nonempty :=
  ⟨Metric.diam s, isFiniteDiamCover_diam hs⟩

/-- The set of admissible cover diameters of any subset `s : Set X` is bounded below by `0`. -/
theorem bddBelow_isFiniteDiamCover (s : Set X) : BddBelow {d : ℝ | IsFiniteDiamCover s d} :=
  ⟨0, fun _ hd ↦ hd.1⟩

/-- Any subset admitting a finite bounded diameter cover is itself bounded. -/
theorem isBounded_of_isFiniteDiamCover {s : Set X} {d : ℝ} (h : IsFiniteDiamCover s d) :
    Bornology.IsBounded s := by
  rcases h with ⟨_, _, U, hcov, hU⟩
  exact (Bornology.isBounded_iUnion.mpr fun i ↦ (hU i).1).subset hcov

/-- Finite bounded diameter covers restrict to subsets. -/
theorem isFiniteDiamCover_mono {s₁ s₂ : Set X} {d : ℝ} (hsub : s₁ ⊆ s₂)
    (h : IsFiniteDiamCover s₂ d) : IsFiniteDiamCover s₁ d :=
  ⟨h.1, h.2.choose, h.2.choose_spec.mono_set hsub⟩

/-- Finite bounded diameter covers persist when increasing the diameter threshold. -/
theorem isFiniteDiamCover_of_le {s : Set X} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (h : IsFiniteDiamCover s d₁) : IsFiniteDiamCover s d₂ :=
  ⟨h.1.trans hd, h.2.choose, h.2.choose_spec.mono_scale hd⟩

/-- Any admissible finite bounded cover diameter bounds `kuratowskiMeasure s` from above. -/
theorem kuratowskiMeasure_le_of_isFiniteDiamCover {s : Set X} {d : ℝ} (h : IsFiniteDiamCover s d) :
    kuratowskiMeasure s ≤ d :=
  Metric.kuratowskiMeasure_le_of_hasDiamCover h.1 h.2.choose_spec

/-- Characterization of `Dynamics.kuratowskiMeasure` as the infimum of admissible finite bounded
cover diameters. -/
theorem kuratowskiMeasure_def (s : Set X) :
    kuratowskiMeasure s = sInf {d : ℝ | IsFiniteDiamCover s d} := by
  by_cases hs : Bornology.IsBounded s
  · refine le_antisymm (le_csInf (nonempty_isFiniteDiamCover hs) fun _ hd ↦
      kuratowskiMeasure_le_of_isFiniteDiamCover hd) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨n, hcov⟩ := Metric.exists_hasDiamCover_of_kuratowskiMeasure_lt hs
      (lt_add_of_pos_right _ hε)
    have hnn : 0 ≤ kuratowskiMeasure s + ε :=
      add_nonneg (Metric.kuratowskiMeasure_nonneg s) hε.le
    exact csInf_le (bddBelow_isFiniteDiamCover s) ⟨hnn, n, hcov⟩
  · have hemp : {d : ℝ | IsFiniteDiamCover s d} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hd ↦ hs (isBounded_of_isFiniteDiamCover hd)
    have htop : Metric.eKuratowskiMeasure s = ⊤ :=
      not_lt_top_iff.mp (mt Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mp hs)
    rw [hemp, Real.sInf_empty]
    dsimp [kuratowskiMeasure]
    rw [Metric.kuratowskiMeasure_def, htop, ENNReal.toReal_top]

/-- The Kuratowski measure of noncompactness of any bounded subset is nonnegative. -/
theorem kuratowskiMeasure_nonneg {s : Set X} (hs : Bornology.IsBounded s) :
    0 ≤ kuratowskiMeasure s := by
  rw [kuratowskiMeasure_def]
  exact le_csInf (nonempty_isFiniteDiamCover hs) fun _ hd ↦ hd.1

/-- The Kuratowski measure of noncompactness of a bounded subset never exceeds its diameter. -/
theorem kuratowskiMeasure_le_diam {s : Set X} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure s ≤ Metric.diam s := by
  rw [kuratowskiMeasure_def]
  exact csInf_le (bddBelow_isFiniteDiamCover s) (isFiniteDiamCover_diam hs)

/-- Every bounded subset admits a finite bounded diameter cover within any `ε > 0` of
`kuratowskiMeasure s`. -/
theorem exists_isFiniteDiamCover_lt {s : Set X} (hs : Bornology.IsBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, IsFiniteDiamCover s d ∧ d < kuratowskiMeasure s + ε := by
  rw [kuratowskiMeasure_def]
  exact (csInf_lt_iff (bddBelow_isFiniteDiamCover s) (nonempty_isFiniteDiamCover hs)).mp
    (lt_add_of_pos_right _ hε)

/-- Monotonicity of the Kuratowski measure of noncompactness on bounded subsets. -/
theorem kuratowskiMeasure_mono {s t : Set X} (hst : s ⊆ t) (ht : Bornology.IsBounded t) :
    kuratowskiMeasure s ≤ kuratowskiMeasure t :=
  Metric.kuratowskiMeasure_mono hst ht

/-- The Kuratowski measure of noncompactness of the empty set is `0`. -/
theorem kuratowskiMeasure_empty : kuratowskiMeasure (∅ : Set X) = 0 :=
  Metric.kuratowskiMeasure_empty

/-- Any subsingleton subset of a pseudometric space has Kuratowski measure of noncompactness `0`. -/
theorem _root_.Set.Subsingleton.kuratowskiMeasure_eq_zero {s : Set X} (hs : s.Subsingleton) :
    kuratowskiMeasure s = 0 :=
  hs.finite.kuratowskiMeasure_eq_zero

/-- Every singleton subset of a pseudometric space has Kuratowski measure of noncompactness `0`. -/
theorem kuratowskiMeasure_singleton (x : X) : kuratowskiMeasure ({x} : Set X) = 0 :=
  Metric.kuratowskiMeasure_singleton x

/-- Closure invariance of the Kuratowski measure of noncompactness on bounded subsets:
`kuratowskiMeasure (closure s) = kuratowskiMeasure s`. -/
theorem kuratowskiMeasure_closure {s : Set X} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure (closure s) = kuratowskiMeasure s :=
  le_antisymm (Metric.kuratowskiMeasure_closure s).le
    (Metric.kuratowskiMeasure_mono subset_closure (Metric.isBounded_closure_iff.mpr hs))

/-- Binary union law for the Kuratowski measure of noncompactness on bounded subsets:
`kuratowskiMeasure (s₁ ∪ s₂) = max (kuratowskiMeasure s₁) (kuratowskiMeasure s₂)`. -/
theorem kuratowskiMeasure_union {s₁ s₂ : Set X} (hs₁ : Bornology.IsBounded s₁)
    (hs₂ : Bornology.IsBounded s₂) :
    kuratowskiMeasure (s₁ ∪ s₂) = max (kuratowskiMeasure s₁) (kuratowskiMeasure s₂) :=
  Metric.kuratowskiMeasure_union hs₁ hs₂

/-- Finite indexed union bound for the Kuratowski measure of noncompactness on bounded subsets. -/
theorem kuratowskiMeasure_biUnion_le {ι : Type*} (t : Finset ι) {F : ι → Set X} {m : ℝ}
    (hm : 0 ≤ m) (hF : ∀ i ∈ t, Bornology.IsBounded (F i) ∧ kuratowskiMeasure (F i) ≤ m) :
    kuratowskiMeasure (⋃ i ∈ t, F i) ≤ m := by
  classical
  induction t using Finset.induction with
  | empty => simpa using hm
  | insert a s _ ih =>
    have ha' := hF a (Finset.mem_insert_self a s)
    have hs_bdd : Bornology.IsBounded (⋃ i ∈ s, F i) :=
      (Bornology.isBounded_biUnion_finset s).mpr fun i hi ↦ (hF i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.set_biUnion_insert, kuratowskiMeasure_union ha'.1 hs_bdd]
    exact max_le ha'.2 (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Every finite subset of a pseudometric space has Kuratowski measure of noncompactness `0`. -/
theorem kuratowskiMeasure_eq_zero_of_finite {s : Set X} (hs : s.Finite) :
    kuratowskiMeasure s = 0 :=
  hs.kuratowskiMeasure_eq_zero

end KuratowskiMeasureBasic

section KuratowskiMeasurePrecompact

/-- Every totally bounded subset of a pseudometric space has Kuratowski measure of noncompactness
`0`. -/
theorem kuratowskiMeasure_eq_zero_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : TotallyBounded s) :
    kuratowskiMeasure s = 0 :=
  (Metric.kuratowskiMeasure_eq_zero_iff_of_isBounded hs.isBounded).mpr hs

/-- Any bounded subset of a pseudometric space with Kuratowski measure of noncompactness `0` is
totally bounded. -/
theorem totallyBounded_of_kuratowskiMeasure_eq_zero {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : Bornology.IsBounded s) (hα : kuratowskiMeasure s = 0) :
    TotallyBounded s :=
  (Metric.kuratowskiMeasure_eq_zero_iff_of_isBounded hs).mp hα

/-- On bounded subsets of a pseudometric space, vanishing Kuratowski measure of noncompactness is
equivalent to total boundedness. -/
theorem kuratowskiMeasure_eq_zero_iff_totallyBounded {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure s = 0 ↔ TotallyBounded s :=
  Metric.kuratowskiMeasure_eq_zero_iff_of_isBounded hs

/-- A subset of a pseudometric space is totally bounded if and only if it is bounded and has
Kuratowski measure of noncompactness `0`. -/
theorem totallyBounded_iff_isBounded_and_kuratowskiMeasure_eq_zero {X : Type*}
    [PseudoMetricSpace X] (s : Set X) :
    TotallyBounded s ↔ Bornology.IsBounded s ∧ kuratowskiMeasure s = 0 :=
  ⟨fun h ↦ ⟨h.isBounded, kuratowskiMeasure_eq_zero_of_totallyBounded h⟩,
    fun ⟨hs, h0⟩ ↦ totallyBounded_of_kuratowskiMeasure_eq_zero hs h0⟩

/-- In a complete metric space, a bounded subset has Kuratowski measure of noncompactness `0` if
and only if its closure is compact. -/
theorem kuratowskiMeasure_eq_zero_iff_isCompact_closure {X : Type*} [MetricSpace X]
    [CompleteSpace X] {s : Set X} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure s = 0 ↔ IsCompact (closure s) :=
  Metric.kuratowskiMeasure_eq_zero_iff_isCompact_closure_of_isBounded hs

/-- Every compact subset of a pseudometric space has Kuratowski measure of noncompactness `0`. -/
theorem _root_.IsCompact.kuratowskiMeasure_eq_zero {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsCompact s) : kuratowskiMeasure s = 0 :=
  kuratowskiMeasure_eq_zero_of_totallyBounded hs.totallyBounded

/-- In a proper pseudometric space, every bounded subset has Kuratowski measure of noncompactness
`0`. -/
theorem kuratowskiMeasure_eq_zero_of_properSpace {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] {s : Set X} (hs : Bornology.IsBounded s) : kuratowskiMeasure s = 0 := by
  rw [← kuratowskiMeasure_closure hs]
  exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_closure_iff.mpr hs)).kuratowskiMeasure_eq_zero

end KuratowskiMeasurePrecompact

section KuratowskiMeasureNormed
open scoped Pointwise

/-- Every `LipschitzOnWith` map between pseudometric spaces sends bounded subsets to bounded
subsets. -/
theorem _root_.LipschitzOnWith.isBounded_image {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : NNReal} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith k f s) (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (f '' s) := by
  rcases Metric.isBounded_iff.mp hs with ⟨C, hC⟩
  refine Metric.isBounded_iff.mpr ⟨(k : ℝ) * max C 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  calc dist (f x) (f y) ≤ (k : ℝ) * dist x y := hf.dist_le_mul x hx y hy
    _ ≤ (k : ℝ) * max C 0 :=
      mul_le_mul_of_nonneg_left ((hC hx hy).trans (le_max_left C 0)) k.coe_nonneg

/-- Diameter bound under a `LipschitzOnWith` map on a bounded subset:
`Metric.diam (f '' s) ≤ k * Metric.diam s`. -/
theorem _root_.LipschitzOnWith.diam_image_le_mul {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : NNReal} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith k f s) (hs : Bornology.IsBounded s) :
    Metric.diam (f '' s) ≤ (k : ℝ) * Metric.diam s := by
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg k.coe_nonneg Metric.diam_nonneg) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  calc dist (f x) (f y) ≤ (k : ℝ) * dist x y := hf.dist_le_mul x hx y hy
    _ ≤ (k : ℝ) * Metric.diam s :=
      mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hs hx hy) k.coe_nonneg

/-- Lipschitz image bound for the Kuratowski measure of noncompactness: if `f` is `k`-Lipschitz on
a bounded subset `s`, then `kuratowskiMeasure (f '' s) ≤ k * kuratowskiMeasure s`. -/
theorem _root_.LipschitzOnWith.kuratowskiMeasure_image_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : NNReal} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith k f s) (hs : Bornology.IsBounded s) :
    kuratowskiMeasure (f '' s) ≤ (k : ℝ) * kuratowskiMeasure s := by
  let g : s → Y := fun x ↦ f x.val
  have h_img_eq : g '' Set.univ = f '' s := by
    ext y; simp [g]
  have h_coe_eq : (Subtype.val : s → X) '' Set.univ = s := Subtype.coe_image_univ s
  have h_univ_bdd : Bornology.IsBounded (Set.univ : Set s) := by
    rcases Metric.isBounded_iff.mp hs with ⟨C, hC⟩
    exact Metric.isBounded_iff.mpr ⟨C, fun x _ y _ ↦ hC x.property y.property⟩
  have h_lip : LipschitzWith k g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ hf.dist_le_mul x.val x.property y.val y.property
  calc kuratowskiMeasure (f '' s)
    _ = Metric.kuratowskiMeasure (g '' Set.univ) := by rw [h_img_eq]
    _ ≤ (k : ℝ) * Metric.kuratowskiMeasure (Set.univ : Set s) :=
      h_lip.kuratowskiMeasure_image_le h_univ_bdd
    _ = (k : ℝ) * Metric.kuratowskiMeasure ((Subtype.val : s → X) '' Set.univ) := by
      rw [isometry_subtypeVal.kuratowskiMeasure_image]
    _ = (k : ℝ) * kuratowskiMeasure s := by rw [h_coe_eq]

/-- Minkowski sum subadditivity of the Kuratowski measure of noncompactness on seminormed additive
commutative groups: `kuratowskiMeasure (s₁ + s₂) ≤ kuratowskiMeasure s₁ + kuratowskiMeasure s₂`. -/
theorem kuratowskiMeasure_add_le {E : Type*} [SeminormedAddCommGroup E] {s₁ s₂ : Set E}
    (hs₁ : Bornology.IsBounded s₁) (hs₂ : Bornology.IsBounded s₂) :
    kuratowskiMeasure (s₁ + s₂) ≤ kuratowskiMeasure s₁ + kuratowskiMeasure s₂ :=
  Metric.kuratowskiMeasure_add_le hs₁ hs₂

/-- Scalar multiples of bounded subsets in a real seminormed space are bounded. -/
theorem isBounded_smul_set {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {s : Set E} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (c • s) :=
  Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mp <| by
    rw [Metric.eKuratowskiMeasure_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Metric.eKuratowskiMeasure_lt_top_iff_isBounded.mpr hs)

/-- Homogeneous scaling of the Kuratowski measure of noncompactness on real seminormed spaces:
`kuratowskiMeasure (c • s) = |c| * kuratowskiMeasure s`. -/
theorem kuratowskiMeasure_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {s : Set E} (hs : Bornology.IsBounded s) :
    kuratowskiMeasure (c • s) = |c| * kuratowskiMeasure s := by
  have h : ENNReal.ofReal (kuratowskiMeasure (c • s)) =
      ENNReal.ofReal (|c| * kuratowskiMeasure s) := by
    rw [Metric.ofReal_kuratowskiMeasure (isBounded_smul_set c hs),
      Metric.eKuratowskiMeasure_smul, ← Metric.ofReal_kuratowskiMeasure hs,
      ENNReal.ofReal_mul (abs_nonneg c)]
  exact (ENNReal.ofReal_eq_ofReal_iff (Metric.kuratowskiMeasure_nonneg _)
    (mul_nonneg (abs_nonneg c) (Metric.kuratowskiMeasure_nonneg _))).mp h

/-- Collective boundedness of the straight-line homotopy `(t, x) ↦ (1 - t) • f x + t • g x` over
`Set.Icc 0 1 ×ˢ b` when `f '' b` and `g '' b` are bounded in a real seminormed space. -/
theorem isBounded_straightLineHomotopy_image {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {b : Set E} (hf : Bornology.IsBounded (f '' b))
    (hg : Bornology.IsBounded (g '' b)) :
    Bornology.IsBounded
      (Function.uncurry (fun (t : ℝ) (x : E) ↦ (1 - t) • f x + t • g x) ''
        (Set.Icc 0 1 ×ˢ b)) := by
  rcases isBounded_iff_forall_norm_le.mp (hf.union hg) with ⟨M, hM⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨max M 0, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨⟨ht0, ht1⟩, hxb⟩, rfl⟩
  have hfx : ‖f x‖ ≤ max M 0 :=
    (hM _ (Set.mem_union_left _ (Set.mem_image_of_mem f hxb))).trans (le_max_left M 0)
  have hgx : ‖g x‖ ≤ max M 0 :=
    (hM _ (Set.mem_union_right _ (Set.mem_image_of_mem g hxb))).trans (le_max_left M 0)
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc ‖(1 - t) • f x + t • g x‖
    _ ≤ ‖(1 - t) • f x‖ + ‖t • g x‖ := norm_add_le _ _
    _ = (1 - t) * ‖f x‖ + t * ‖g x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ ≤ (1 - t) * max M 0 + t * max M 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hfx h1t) (mul_le_mul_of_nonneg_left hgx ht0)
    _ = max M 0 := by ring

private lemma kuratowskiMeasure_straightLineHomotopy_slice_le {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → E} {b : Set E}
    (hf : Bornology.IsBounded (f '' b)) (hg : Bornology.IsBounded (g '' b))
    {M : ℝ} (hM0 : 0 ≤ M) (hMf : ∀ x ∈ b, ‖f x‖ ≤ M) (hMg : ∀ x ∈ b, ‖g x‖ ≤ M)
    {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : 0 ≤ r) :
    kuratowskiMeasure
      (Function.uncurry (fun (t : ℝ) (x : E) ↦ (1 - t) • f x + t • g x) ''
        ((Set.Icc 0 1 ∩ Metric.ball s r) ×ˢ b)) ≤
      max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) + 4 * M * r := by
  set S₁ := (1 - s) • (f '' b) + s • (g '' b)
  set S₂ := Metric.closedBall (0 : E) (2 * M * r)
  have hS₁_bdd : Bornology.IsBounded S₁ :=
    (isBounded_smul_set (1 - s) hf).add (isBounded_smul_set s hg)
  have hsub : Function.uncurry (fun (t : ℝ) (x : E) ↦ (1 - t) • f x + t • g x) ''
      ((Set.Icc 0 1 ∩ Metric.ball s r) ×ˢ b) ⊆ S₁ + S₂ := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨_, hts⟩, hxb⟩, rfl⟩
    refine ⟨(1 - s) • f x + s • g x, Set.add_mem_add
      (Set.smul_mem_smul_set (Set.mem_image_of_mem f hxb))
      (Set.smul_mem_smul_set (Set.mem_image_of_mem g hxb)),
      (t - s) • (g x - f x), mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · have hts_le : |t - s| ≤ r := (Real.dist_eq t s ▸ Metric.mem_ball.mp hts).le
      have hgf : ‖g x - f x‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith [hMf x hxb, hMg x hxb])
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hts_le hgf (norm_nonneg _) hr).trans_eq (by ring)
    · simp only [Function.uncurry]; module
  have hS₁_le : kuratowskiMeasure S₁ ≤
      max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) := by
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    calc kuratowskiMeasure S₁
      _ ≤ kuratowskiMeasure ((1 - s) • (f '' b)) + kuratowskiMeasure (s • (g '' b)) :=
        kuratowskiMeasure_add_le (isBounded_smul_set (1 - s) hf) (isBounded_smul_set s hg)
      _ = (1 - s) * kuratowskiMeasure (f '' b) + s * kuratowskiMeasure (g '' b) := by
        rw [kuratowskiMeasure_smul _ hf, kuratowskiMeasure_smul _ hg,
          abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) +
          s * max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1s)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
      _ = max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) := by ring
  have hS₂_le : kuratowskiMeasure S₂ ≤ 4 * M * r :=
    (kuratowskiMeasure_le_diam Metric.isBounded_closedBall).trans
      ((Metric.diam_closedBall (by positivity)).trans_eq (by ring))
  exact (kuratowskiMeasure_mono hsub (hS₁_bdd.add Metric.isBounded_closedBall)).trans
    ((kuratowskiMeasure_add_le hS₁_bdd Metric.isBounded_closedBall).trans
      (add_le_add hS₁_le hS₂_le))

/-- Collective Kuratowski measure bound for the straight-line homotopy
`(t, x) ↦ (1 - t) • f x + t • g x` over `Set.Icc 0 1 ×ˢ b` in a real seminormed space: its image
has Kuratowski measure of noncompactness at most
`max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b))`. -/
theorem kuratowskiMeasure_straightLineHomotopy_image_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → E} {b : Set E} (hf : Bornology.IsBounded (f '' b))
    (hg : Bornology.IsBounded (g '' b)) :
    kuratowskiMeasure
      (Function.uncurry (fun (t : ℝ) (x : E) ↦ (1 - t) • f x + t • g x) ''
        (Set.Icc 0 1 ×ˢ b)) ≤
      max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases isBounded_iff_forall_norm_le.mp (hf.union hg) with ⟨M₀, hM₀⟩
  set M := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hMf : ∀ x ∈ b, ‖f x‖ ≤ M := fun x hx ↦
    ((hM₀ _ (Set.mem_union_left _ (Set.mem_image_of_mem f hx))).trans (le_max_left M₀ 0)).trans
      (by linarith)
  have hMg : ∀ x ∈ b, ‖g x‖ ≤ M := fun x hx ↦
    ((hM₀ _ (Set.mem_union_right _ (Set.mem_image_of_mem g hx))).trans (le_max_left M₀ 0)).trans
      (by linarith)
  set r := ε / (4 * M)
  have hr_pos : 0 < r := div_pos hε (by positivity)
  rcases isCompact_Icc.elim_finite_subcover_image
    (c := fun s : ℝ ↦ Metric.ball s r) (fun _ _ ↦ Metric.isOpen_ball)
    (fun s hs ↦ Set.mem_iUnion₂.mpr ⟨s, hs, Metric.mem_ball_self hr_pos⟩) with
    ⟨T, hT_sub, hT_fin, hT_cov⟩
  classical
  let Tf := hT_fin.toFinset
  let H : ℝ × E → E := Function.uncurry (fun (t : ℝ) (x : E) ↦ (1 - t) • f x + t • g x)
  have hcov_prod : H '' (Set.Icc 0 1 ×ˢ b) ⊆
      ⋃ s ∈ Tf, H '' ((Set.Icc 0 1 ∩ Metric.ball s r) ×ˢ b) := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hxb⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp (hT_cov ht) with ⟨s, hsT, hts⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hT_fin.mem_toFinset.mpr hsT, ⟨(t, x), ⟨⟨ht, hts⟩, hxb⟩, rfl⟩⟩
  have hU_bdd : ∀ s ∈ Tf, Bornology.IsBounded (H '' ((Set.Icc 0 1 ∩ Metric.ball s r) ×ˢ b)) :=
    fun _ _ ↦ (isBounded_straightLineHomotopy_image hf hg).subset
      (Set.image_mono (Set.prod_mono Set.inter_subset_left Set.Subset.rfl))
  have hm0 : 0 ≤ max (kuratowskiMeasure (f '' b)) (kuratowskiMeasure (g '' b)) + ε :=
    add_nonneg (le_max_of_le_left (kuratowskiMeasure_nonneg hf)) hε.le
  refine (kuratowskiMeasure_mono hcov_prod
    ((Bornology.isBounded_biUnion_finset Tf).mpr hU_bdd)).trans ?_
  refine kuratowskiMeasure_biUnion_le Tf hm0 fun s hsTf ↦ ⟨hU_bdd s hsTf, ?_⟩
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := hT_sub (hT_fin.mem_toFinset.mp hsTf)
  have hslice :=
    kuratowskiMeasure_straightLineHomotopy_slice_le hf hg hM_pos.le hMf hMg hs_mem hr_pos.le
  have h4Mr : 4 * M * r = ε := by dsimp [r]; field_simp [hM_pos.ne']
  linarith

end KuratowskiMeasureNormed

section CondensingMaps
open scoped Pointwise

/-- Let `X` and `Y` be pseudometric spaces. A map `f : X → Y` is a compact map on `s : Set X` if
for every bounded subset `b ⊆ s`, the closure `closure (f '' b)` is compact in `Y`. -/
@[expose]
def IsCompactMapOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) : Prop :=
  ∀ b ⊆ s, Bornology.IsBounded b → IsCompact (closure (f '' b))

/-- Definitional equality for `Dynamics.IsCompactMapOn`. -/
theorem isCompactMapOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) :
    IsCompactMapOn f s = ∀ b ⊆ s, Bornology.IsBounded b → IsCompact (closure (f '' b)) := rfl

/-- Characterization of `Dynamics.IsCompactMapOn` via compact closures of images of bounded subsets.
-/
@[grind =]
theorem isCompactMapOn_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) :
    IsCompactMapOn f s ↔ ∀ b ⊆ s, Bornology.IsBounded b → IsCompact (closure (f '' b)) := Iff.rfl

/-- Let `X` and `Y` be pseudometric spaces. A map `f : X → Y` is a Kuratowski $k$-set-contraction
(`IsAlphaContraction`) on `s : Set X` with modulus `k : ℝ` if `0 ≤ k`, `f` maps bounded subsets of
`s` to bounded subsets of `Y`, and `kuratowskiMeasure (f '' b) ≤ k * kuratowskiMeasure b` for every
bounded `b ⊆ s`. -/
@[expose]
def IsAlphaContraction {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (k : ℝ) (f : X → Y) (s : Set X) : Prop :=
  0 ≤ k ∧ ∀ b ⊆ s, Bornology.IsBounded b →
    Bornology.IsBounded (f '' b) ∧ kuratowskiMeasure (f '' b) ≤ k * kuratowskiMeasure b

/-- Definitional equality for `Dynamics.IsAlphaContraction`. -/
theorem isAlphaContraction_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (k : ℝ) (f : X → Y) (s : Set X) :
    IsAlphaContraction k f s = (0 ≤ k ∧ ∀ b ⊆ s, Bornology.IsBounded b →
      Bornology.IsBounded (f '' b) ∧ kuratowskiMeasure (f '' b) ≤ k * kuratowskiMeasure b) := rfl

/-- Characterization of `Dynamics.IsAlphaContraction` via contraction of `kuratowskiMeasure` by
factor `k ≥ 0`. -/
@[grind =]
theorem isAlphaContraction_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (k : ℝ) (f : X → Y) (s : Set X) :
    IsAlphaContraction k f s ↔ 0 ≤ k ∧ ∀ b ⊆ s, Bornology.IsBounded b →
      Bornology.IsBounded (f '' b) ∧ kuratowskiMeasure (f '' b) ≤ k * kuratowskiMeasure b := Iff.rfl

/-- Let `X` and `Y` be pseudometric spaces. A map `f : X → Y` is condensing (`IsCondensingOn`) on
`s : Set X` in the sense of Sadovskii if `f` maps bounded subsets `b ⊆ s` to bounded subsets of `Y`
and strictly decreases positive Kuratowski measure of noncompactness:
`0 < kuratowskiMeasure b → kuratowskiMeasure (f '' b) < kuratowskiMeasure b`. -/
@[expose]
def IsCondensingOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) : Prop :=
  ∀ b ⊆ s, Bornology.IsBounded b → Bornology.IsBounded (f '' b) ∧
    (0 < kuratowskiMeasure b → kuratowskiMeasure (f '' b) < kuratowskiMeasure b)

/-- Definitional equality for `Dynamics.IsCondensingOn`. -/
theorem isCondensingOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) :
    IsCondensingOn f s = ∀ b ⊆ s, Bornology.IsBounded b → Bornology.IsBounded (f '' b) ∧
      (0 < kuratowskiMeasure b → kuratowskiMeasure (f '' b) < kuratowskiMeasure b) := rfl

/-- Characterization of `Dynamics.IsCondensingOn` via strict decrease of positive
`kuratowskiMeasure`. -/
@[grind =]
theorem isCondensingOn_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (s : Set X) :
    IsCondensingOn f s ↔ ∀ b ⊆ s, Bornology.IsBounded b → Bornology.IsBounded (f '' b) ∧
      (0 < kuratowskiMeasure b → kuratowskiMeasure (f '' b) < kuratowskiMeasure b) := Iff.rfl

/-- Restriction monotonicity of `IsCompactMapOn`. -/
theorem IsCompactMapOn.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s t : Set X} (hf : IsCompactMapOn f t) (hst : s ⊆ t) : IsCompactMapOn f s :=
  fun b hbs hb ↦ hf b (hbs.trans hst) hb

/-- Every compact map on `s` is a $0$-set-contraction on `s`. -/
theorem IsCompactMapOn.isAlphaContraction_zero {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s : Set X} (hf : IsCompactMapOn f s) :
    IsAlphaContraction 0 f s := by
  refine ⟨le_rfl, fun b hbs hb ↦ ?_⟩
  have htb : TotallyBounded (f '' b) := (hf b hbs hb).totallyBounded.subset subset_closure
  rw [zero_mul, kuratowskiMeasure_eq_zero_of_totallyBounded htb]
  exact ⟨htb.isBounded, le_rfl⟩

/-- Every `LipschitzOnWith k` map on `s` is a Kuratowski $k$-set-contraction on `s`. -/
theorem _root_.LipschitzOnWith.isAlphaContraction {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : NNReal} {f : X → Y} {s : Set X} (hf : LipschitzOnWith k f s) :
    IsAlphaContraction (k : ℝ) f s :=
  ⟨k.coe_nonneg, fun _ hbs hb ↦
    ⟨(hf.mono hbs).isBounded_image hb, (hf.mono hbs).kuratowskiMeasure_image_le hb⟩⟩

/-- Restriction monotonicity of `IsAlphaContraction`. -/
theorem IsAlphaContraction.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {k : ℝ} {f : X → Y} {s t : Set X} (hf : IsAlphaContraction k f t) (hst : s ⊆ t) :
    IsAlphaContraction k f s :=
  ⟨hf.1, fun b hbs hb ↦ hf.2 b (hbs.trans hst) hb⟩

/-- Restriction monotonicity of `IsCondensingOn`. -/
theorem IsCondensingOn.mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s t : Set X} (hf : IsCondensingOn f t) (hst : s ⊆ t) : IsCondensingOn f s :=
  fun b hbs hb ↦ hf b (hbs.trans hst) hb

/-- Every $k$-set-contraction with strict contraction modulus `k < 1` is condensing. -/
theorem IsAlphaContraction.isCondensingOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : ℝ} {f : X → Y} {s : Set X}
    (hf : IsAlphaContraction k f s) (hk : k < 1) : IsCondensingOn f s := by
  intro b hbs hb
  rcases hf.2 b hbs hb with ⟨hfb_bdd, hfb_le⟩
  exact ⟨hfb_bdd, fun hpos ↦ hfb_le.trans_lt (by nlinarith)⟩

/-- Every compact map on `s` is condensing on `s`. -/
theorem IsCompactMapOn.isCondensingOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} (hf : IsCompactMapOn f s) : IsCondensingOn f s :=
  hf.isAlphaContraction_zero.isCondensingOn zero_lt_one

/-- Every strict Lipschitz contraction (`k < 1`) on `s` is condensing on `s`. -/
theorem _root_.LipschitzOnWith.isCondensingOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {k : NNReal} {f : X → Y} {s : Set X}
    (hf : LipschitzOnWith k f s) (hk : (k : ℝ) < 1) : IsCondensingOn f s :=
  hf.isAlphaContraction.isCondensingOn hk

/-- Sum rule for Kuratowski set-contractions into a seminormed additive commutative group: the sum
of a $k_1$-set-contraction and a $k_2$-set-contraction is a $(k_1 + k_2)$-set-contraction. -/
theorem IsAlphaContraction.add {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {k₁ k₂ : ℝ} {f g : X → E} {s : Set X}
    (hf : IsAlphaContraction k₁ f s) (hg : IsAlphaContraction k₂ g s) :
    IsAlphaContraction (k₁ + k₂) (fun x ↦ f x + g x) s := by
  refine ⟨add_nonneg hf.1 hg.1, fun b hbs hb ↦ ?_⟩
  rcases hf.2 b hbs hb with ⟨hf_bdd, hf_le⟩
  rcases hg.2 b hbs hb with ⟨hg_bdd, hg_le⟩
  have hsub : (fun x ↦ f x + g x) '' b ⊆ f '' b + g '' b := by
    rintro _ ⟨x, hxb, rfl⟩
    exact Set.add_mem_add (Set.mem_image_of_mem f hxb) (Set.mem_image_of_mem g hxb)
  have hsum_bdd : Bornology.IsBounded (f '' b + g '' b) := hf_bdd.add hg_bdd
  refine ⟨hsum_bdd.subset hsub, (kuratowskiMeasure_mono hsub hsum_bdd).trans ?_⟩
  calc kuratowskiMeasure (f '' b + g '' b)
    _ ≤ kuratowskiMeasure (f '' b) + kuratowskiMeasure (g '' b) :=
      kuratowskiMeasure_add_le hf_bdd hg_bdd
    _ ≤ k₁ * kuratowskiMeasure b + k₂ * kuratowskiMeasure b := add_le_add hf_le hg_le
    _ = (k₁ + k₂) * kuratowskiMeasure b := (add_mul k₁ k₂ _).symm

/-- Perturbation theorem: into a seminormed additive commutative group, the sum of a
$k$-set-contraction (`k < 1`) and a compact map is a $k$-set-contraction, hence condensing. -/
theorem IsAlphaContraction.isCondensingOn_add_compact {X E : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup E] {k : ℝ} {f g : X → E} {s : Set X}
    (hf : IsAlphaContraction k f s) (hk : k < 1) (hg : IsCompactMapOn g s) :
    IsCondensingOn (fun x ↦ f x + g x) s := by
  have hsum := hf.add hg.isAlphaContraction_zero
  rw [add_zero] at hsum
  exact hsum.isCondensingOn hk

/-- Adding a constant vector in a seminormed additive commutative group preserves
`IsCondensingOn`. -/
theorem IsCondensingOn.add_const {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {f : X → E} {s : Set X} (hf : IsCondensingOn f s) (p : E) :
    IsCondensingOn (fun x ↦ f x + p) s := by
  intro b hbs hb
  rcases hf b hbs hb with ⟨hfb_bdd, hfb_lt⟩
  have hsub : (fun x ↦ f x + p) '' b ⊆ f '' b + ({p} : Set E) := by
    rintro _ ⟨x, hxb, rfl⟩
    exact Set.add_mem_add (Set.mem_image_of_mem f hxb) (Set.mem_singleton p)
  have hp_bdd : Bornology.IsBounded ({p} : Set E) := (Set.finite_singleton p).isBounded
  have hsum_bdd : Bornology.IsBounded (f '' b + ({p} : Set E)) := hfb_bdd.add hp_bdd
  have hle : kuratowskiMeasure ((fun x ↦ f x + p) '' b) ≤ kuratowskiMeasure (f '' b) := by
    calc kuratowskiMeasure ((fun x ↦ f x + p) '' b)
      _ ≤ kuratowskiMeasure (f '' b + ({p} : Set E)) := kuratowskiMeasure_mono hsub hsum_bdd
      _ ≤ kuratowskiMeasure (f '' b) + kuratowskiMeasure ({p} : Set E) :=
        kuratowskiMeasure_add_le hfb_bdd hp_bdd
      _ = kuratowskiMeasure (f '' b) := by rw [kuratowskiMeasure_singleton, add_zero]
  exact ⟨hsum_bdd.subset hsub, fun hpos ↦ hle.trans_lt (hfb_lt hpos)⟩

/-- Every constant map into a metric space is condensing on any subset of a pseudometric space. -/
theorem isCondensingOn_const {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] (c : Y)
    (s : Set X) : IsCondensingOn (fun _ ↦ c) s :=
  IsCompactMapOn.isCondensingOn fun b _ _ ↦ by
    rcases b.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.Nonempty.image_const hne, closure_singleton]
      exact isCompact_singleton

/-- Precompactness criterion for condensing maps: if `f` is condensing on `s` and `b ⊆ s` is a
bounded subset satisfying `kuratowskiMeasure b ≤ kuratowskiMeasure (f '' b)`, then
`kuratowskiMeasure b = 0`. -/
theorem IsCondensingOn.kuratowskiMeasure_eq_zero_of_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {s b : Set X} (hf : IsCondensingOn f s)
    (hbs : b ⊆ s) (hb : Bornology.IsBounded b)
    (hle : kuratowskiMeasure b ≤ kuratowskiMeasure (f '' b)) :
    kuratowskiMeasure b = 0 := by
  by_contra hne
  have hpos : 0 < kuratowskiMeasure b :=
    lt_of_le_of_ne (kuratowskiMeasure_nonneg hb) (Ne.symm hne)
  exact (hle.trans_lt ((hf b hbs hb).2 hpos)).false

end CondensingMaps

section CondensingProperness
open scoped Pointwise

/-- Properness of condensing perturbations $I - f$: if `E` is a complete normed additive
commutative group, `C ⊆ E` is closed and bounded, `f : E → E` is continuous and condensing on `C`,
and `K ⊆ E` is compact, then `C ∩ (fun x ↦ x - f x) ⁻¹' K` is compact. -/
theorem IsCondensingOn.isCompact_preimage_id_sub {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : E → E} {C K : Set E}
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (hf_cont : ContinuousOn f C) (hf_cond : IsCondensingOn f C) (hK : IsCompact K) :
    IsCompact (C ∩ (fun x ↦ x - f x) ⁻¹' K) := by
  set S := C ∩ (fun x ↦ x - f x) ⁻¹' K
  have hS_closed : IsClosed S :=
    (continuousOn_id.sub hf_cont).preimage_isClosed_of_isClosed hC_closed hK.isClosed
  have hS_sub : S ⊆ C := Set.inter_subset_left
  have hS_bdd : Bornology.IsBounded S := hC_bdd.subset hS_sub
  have hsub : S ⊆ f '' S + K := fun x hx ↦
    ⟨f x, Set.mem_image_of_mem f hx, x - f x, hx.2, add_sub_cancel (f x) x⟩
  have hfS_bdd : Bornology.IsBounded (f '' S) := (hf_cond S hS_sub hS_bdd).1
  have hle : kuratowskiMeasure S ≤ kuratowskiMeasure (f '' S) :=
    (kuratowskiMeasure_mono hsub (hfS_bdd.add hK.isBounded)).trans
      ((kuratowskiMeasure_add_le hfS_bdd hK.isBounded).trans_eq
        (by rw [hK.kuratowskiMeasure_eq_zero, add_zero]))
  have hα0 : kuratowskiMeasure S = 0 :=
    hf_cond.kuratowskiMeasure_eq_zero_of_le hS_sub hS_bdd hle
  exact isCompact_iff_totallyBounded_isComplete.mpr
    ⟨totallyBounded_of_kuratowskiMeasure_eq_zero hS_bdd hα0, hS_closed.isComplete⟩

/-- Compactness of the fixed-point locus of a continuous condensing map on a closed bounded subset
of a complete normed additive commutative group. -/
theorem IsCondensingOn.isCompact_fixedPoints {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : E → E} {C : Set E}
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (hf_cont : ContinuousOn f C) (hf_cond : IsCondensingOn f C) :
    IsCompact {x : E | x ∈ C ∧ f x = x} := by
  have heq : {x : E | x ∈ C ∧ f x = x} = C ∩ (fun x ↦ x - f x) ⁻¹' ({0} : Set E) := by
    ext x; simp [sub_eq_zero, eq_comm]
  rw [heq]
  exact hf_cond.isCompact_preimage_id_sub hC_closed hC_bdd hf_cont isCompact_singleton

/-- Closedness of the image $(I - f)(C)$ for any continuous condensing map `f` on a closed bounded
subset `C` of a complete normed additive commutative group `E`. -/
theorem IsCondensingOn.isClosed_image_id_sub {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : E → E} {C : Set E}
    (hC_closed : IsClosed C) (hC_bdd : Bornology.IsBounded C)
    (hf_cont : ContinuousOn f C) (hf_cond : IsCondensingOn f C) :
    IsClosed ((fun x ↦ x - f x) '' C) := by
  refine IsSeqClosed.isClosed fun u y hu hy ↦ ?_
  choose x hxC hxu using hu
  let K : Set E := insert y (Set.range u)
  have hK : IsCompact K := hy.isCompact_insert_range
  have hxS : ∀ n, x n ∈ C ∩ (fun z ↦ z - f z) ⁻¹' K := fun n ↦
    ⟨hxC n, Set.mem_insert_of_mem y ⟨n, (hxu n).symm⟩⟩
  have hcomp : IsCompact (C ∩ (fun z ↦ z - f z) ⁻¹' K) :=
    hf_cond.isCompact_preimage_id_sub hC_closed hC_bdd hf_cont hK
  rcases hcomp.tendsto_subseq hxS with ⟨z, ⟨hzC, _⟩, φ, hφ, hz_lim⟩
  have hcont_sub : ContinuousOn (fun w ↦ w - f w) C := continuousOn_id.sub hf_cont
  have hz_within : Filter.Tendsto (x ∘ φ) Filter.atTop (nhdsWithin z C) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (x ∘ φ) hz_lim
      (Filter.Eventually.of_forall fun n ↦ hxC (φ n))
  have hlim2 : Filter.Tendsto (fun n ↦ x (φ n) - f (x (φ n))) Filter.atTop (nhds (z - f z)) :=
    (hcont_sub z hzC).tendsto.comp hz_within
  have hlim3 : Filter.Tendsto (fun n ↦ x (φ n) - f (x (φ n))) Filter.atTop (nhds y) := by
    simpa only [Function.comp_def, hxu] using hy.comp hφ.tendsto_atTop
  exact ⟨z, hzC, tendsto_nhds_unique hlim2 hlim3⟩

end CondensingProperness

section CondensingModelsAndWitnesses
open scoped Pointwise
open BoundedContinuousFunction

/-- On a closed subset `s` of a proper pseudometric space `X`, every continuous map into a metric
space `Y` is a compact map (`IsCompactMapOn`). -/
theorem isCompactMapOn_of_continuousOn_properSpace {X Y : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MetricSpace Y] {s : Set X} (hs : IsClosed s) {f : X → Y}
    (hf : ContinuousOn f s) : IsCompactMapOn f s := by
  intro b hbs hb
  have hcl_sub : closure b ⊆ s := closure_minimal hbs hs
  have hcomp_cl : IsCompact (closure b) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (Metric.isBounded_closure_iff.mpr hb)
  have hcomp_img : IsCompact (f '' closure b) := hcomp_cl.image_of_continuousOn (hf.mono hcl_sub)
  exact hcomp_img.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.image_mono subset_closure) hcomp_img.isClosed)

/-- On a closed subset `s` of a proper pseudometric space `X`, every continuous map into a metric
space `Y` is condensing (`IsCondensingOn`). -/
theorem isCondensingOn_of_continuousOn_properSpace {X Y : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MetricSpace Y] {s : Set X} (hs : IsClosed s) {f : X → Y}
    (hf : ContinuousOn f s) : IsCondensingOn f s :=
  (isCompactMapOn_of_continuousOn_properSpace hs hf).isCondensingOn

/-- In finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`, every open metric ball has
Kuratowski measure of noncompactness `0`. -/
theorem kuratowskiMeasure_ball_euclideanSpace_eq_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : kuratowskiMeasure (Metric.ball x r) = 0 :=
  kuratowskiMeasure_eq_zero_of_properSpace Metric.isBounded_ball

/-- The `n`-th coordinate unit indicator function in the infinite-dimensional real Banach space
`ℕ →ᵇ ℝ` of bounded real sequences, taking value `1` at `n` and `0` elsewhere. -/
@[expose] noncomputable def unitIndicator (n : ℕ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun k ↦ if k = n then 1 else 0) 1
    (fun k ↦ by split_ifs <;> norm_num)

/-- Definitional equality for `Dynamics.unitIndicator`. -/
theorem unitIndicator_def (n : ℕ) :
    unitIndicator n = ofNormedAddCommGroupDiscrete (fun k ↦ if k = n then 1 else 0) 1
      (fun k ↦ by split_ifs <;> norm_num) := rfl

/-- Pointwise evaluation of `Dynamics.unitIndicator n` at coordinate `k`. -/
@[simp, grind =]
theorem unitIndicator_apply (n k : ℕ) : unitIndicator n k = if k = n then 1 else 0 := rfl

/-- Any two distinct coordinate unit indicators in `ℕ →ᵇ ℝ` lie at uniform distance `1`. -/
theorem dist_unitIndicator_of_ne {m n : ℕ} (hmn : m ≠ n) :
    dist (unitIndicator m) (unitIndicator n) = 1 := by
  rw [dist_eq_norm]
  apply le_antisymm
  · refine (norm_le zero_le_one).mpr fun k ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, unitIndicator_apply]
    by_cases hkm : k = m
    · subst hkm; simp [hmn]
    · by_cases hkn : k = n
      · subst hkn; simp [hmn.symm]
      · simp [hkm, hkn]
  · calc (1 : ℝ) = ‖(unitIndicator m - unitIndicator n) m‖ := by simp [hmn]
      _ ≤ ‖unitIndicator m - unitIndicator n‖ := norm_coe_le_norm _ m

/-- The countable family `Set.range unitIndicator` in `ℕ →ᵇ ℝ` is metrically bounded. -/
theorem isBounded_range_unitIndicator : Bornology.IsBounded (Set.range unitIndicator) := by
  refine Metric.isBounded_iff.mpr ⟨1, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · rw [dist_unitIndicator_of_ne hmn]

/-- Exact evaluation on the infinite-dimensional Banach space `ℕ →ᵇ ℝ`: the countable family
`Set.range unitIndicator` has Kuratowski measure of noncompactness `1`. -/
theorem kuratowskiMeasure_range_unitIndicator :
    kuratowskiMeasure (Set.range unitIndicator) = 1 := by
  apply le_antisymm
  · refine (kuratowskiMeasure_le_diam isBounded_range_unitIndicator).trans
      (Metric.diam_le_of_forall_dist_le zero_le_one ?_)
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rcases eq_or_ne m n with rfl | hmn
    · simp
    · rw [dist_unitIndicator_of_ne hmn]
  · rw [kuratowskiMeasure_def]
    refine le_csInf (nonempty_isFiniteDiamCover isBounded_range_unitIndicator) ?_
    rintro d ⟨_, n, U, hcov, hU⟩
    by_contra! hd
    have hmap : ∀ i : Fin (n + 1), ∃ j : Fin n, unitIndicator i.val ∈ U j := fun i ↦
      Set.mem_iUnion.mp (hcov ⟨i.val, rfl⟩)
    choose f hf using hmap
    rcases Fintype.exists_ne_map_eq_of_card_lt f (by simp) with ⟨i, j, hij, hfg⟩
    have hfj : unitIndicator j.val ∈ U (f i) := hfg ▸ hf j
    have hdist : dist (unitIndicator i.val) (unitIndicator j.val) ≤ d :=
      (Metric.dist_le_diam_of_mem (hU (f i)).1 (hf i) hfj).trans (hU (f i)).2
    rw [dist_unitIndicator_of_ne (Fin.val_ne_of_ne hij)] at hdist
    linarith

/-- On `ℕ →ᵇ ℝ`, scalar multiplication by `1 / 2` is a `(1 / 2)`-set-contraction on every subset. -/
theorem isAlphaContraction_half_smul_bcf (s : Set (ℕ →ᵇ ℝ)) :
    IsAlphaContraction (1 / 2 : ℝ) (fun x : ℕ →ᵇ ℝ ↦ (1 / 2 : ℝ) • x) s := by
  refine ⟨by norm_num, fun b _ hb ↦ ?_⟩
  rw [Set.image_smul]
  refine ⟨isBounded_smul_set (1 / 2 : ℝ) hb, ?_⟩
  rw [kuratowskiMeasure_smul (1 / 2 : ℝ) hb, abs_of_nonneg (by norm_num)]

/-- On `ℕ →ᵇ ℝ`, scalar multiplication by `1 / 2` is condensing on every subset. -/
theorem isCondensingOn_half_smul_bcf (s : Set (ℕ →ᵇ ℝ)) :
    IsCondensingOn (fun x : ℕ →ᵇ ℝ ↦ (1 / 2 : ℝ) • x) s :=
  (isAlphaContraction_half_smul_bcf s).isCondensingOn (by norm_num)

/-- On the infinite-dimensional Banach space `ℕ →ᵇ ℝ`, the condensing `(1 / 2)`-set-contraction
`x ↦ (1 / 2) • x` is not a compact map on `Set.univ`. -/
theorem not_isCompactMapOn_half_smul_bcf :
    ¬ IsCompactMapOn (fun x : ℕ →ᵇ ℝ ↦ (1 / 2 : ℝ) • x) Set.univ := by
  intro hcomp
  have hzero := (hcomp (Set.range unitIndicator) (Set.subset_univ _)
    isBounded_range_unitIndicator).kuratowskiMeasure_eq_zero
  have himg : (fun x : ℕ →ᵇ ℝ ↦ (1 / 2 : ℝ) • x) '' Set.range unitIndicator =
      (1 / 2 : ℝ) • Set.range unitIndicator := Set.image_smul
  rw [himg, kuratowskiMeasure_closure (isBounded_smul_set _ isBounded_range_unitIndicator),
    kuratowskiMeasure_smul _ isBounded_range_unitIndicator,
    kuratowskiMeasure_range_unitIndicator] at hzero
  norm_num at hzero

/-- On the infinite-dimensional Banach space `ℕ →ᵇ ℝ`, the identity map is not condensing on
`Set.univ`. -/
theorem not_isCondensingOn_id_bcf : ¬ IsCondensingOn (id : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) Set.univ := by
  intro hcond
  have hlt := (hcond (Set.range unitIndicator) (Set.subset_univ _)
    isBounded_range_unitIndicator).2 (by rw [kuratowskiMeasure_range_unitIndicator]; norm_num)
  rw [Set.image_id] at hlt
  exact lt_irrefl _ hlt

/-- Positive non-vacuity witness for `IsFiniteDiamCover` on `ℝ`. -/
theorem exists_isFiniteDiamCover : ∃ (s : Set ℝ) (d : ℝ), s.Nonempty ∧ IsFiniteDiamCover s d :=
  ⟨{0}, Metric.diam {(0 : ℝ)}, Set.singleton_nonempty 0,
    isFiniteDiamCover_diam Bornology.isBounded_singleton⟩

/-- Negative non-tautology witness for `IsFiniteDiamCover` on `ℝ`. -/
theorem exists_not_isFiniteDiamCover : ∃ (s : Set ℝ) (d : ℝ), 0 ≤ d ∧ ¬ IsFiniteDiamCover s d := by
  refine ⟨Set.univ, 1, zero_le_one, fun h ↦ ?_⟩
  rcases Metric.isBounded_iff.mp (isBounded_of_isFiniteDiamCover h) with ⟨C, hC⟩
  have hdist := hC (Set.mem_univ (max C 0 + 1)) (Set.mem_univ (0 : ℝ))
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < max C 0 + 1)] at hdist
  linarith [le_max_left C 0]

/-- Positive non-vacuity witness for `IsCompactMapOn` on `ℝ`. -/
theorem exists_isCompactMapOn : ∃ (f : ℝ → ℝ) (s : Set ℝ), s.Nonempty ∧ IsCompactMapOn f s :=
  ⟨fun x ↦ x / 2, Set.Icc (-1) 1, ⟨0, by norm_num⟩,
    isCompactMapOn_of_continuousOn_properSpace isClosed_Icc
      (continuous_id'.div_const 2).continuousOn⟩

/-- Negative non-tautology witness for `IsCompactMapOn` on `ℕ →ᵇ ℝ`. -/
theorem exists_not_isCompactMapOn :
    ∃ (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (s : Set (ℕ →ᵇ ℝ)), ¬ IsCompactMapOn f s :=
  ⟨fun x ↦ (1 / 2 : ℝ) • x, Set.univ, not_isCompactMapOn_half_smul_bcf⟩

/-- Positive non-vacuity witness for `IsAlphaContraction` with modulus `k < 1` on `ℕ →ᵇ ℝ`. -/
theorem exists_isAlphaContraction :
    ∃ (k : ℝ) (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (s : Set (ℕ →ᵇ ℝ)), k < 1 ∧ IsAlphaContraction k f s :=
  ⟨1 / 2, fun x ↦ (1 / 2 : ℝ) • x, Set.univ, by norm_num, isAlphaContraction_half_smul_bcf _⟩

/-- Negative non-tautology witness for `IsAlphaContraction` on `ℕ →ᵇ ℝ`. -/
theorem exists_not_isAlphaContraction :
    ∃ (k : ℝ) (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (s : Set (ℕ →ᵇ ℝ)), 0 ≤ k ∧ ¬ IsAlphaContraction k f s := by
  refine ⟨1 / 2, id, Set.univ, by norm_num, fun h ↦ ?_⟩
  have hle := (h.2 (Set.range unitIndicator) (Set.subset_univ _) isBounded_range_unitIndicator).2
  rw [Set.image_id, kuratowskiMeasure_range_unitIndicator] at hle
  linarith

/-- Positive non-vacuity witness for `IsCondensingOn` on `ℕ →ᵇ ℝ` with a bounded subset of
strictly positive Kuratowski measure of noncompactness. -/
theorem exists_isCondensingOn :
    ∃ (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (s : Set (ℕ →ᵇ ℝ)),
      (∃ b ⊆ s, Bornology.IsBounded b ∧ 0 < kuratowskiMeasure b) ∧ IsCondensingOn f s :=
  ⟨fun x ↦ (1 / 2 : ℝ) • x, Set.univ,
    ⟨Set.range unitIndicator, Set.subset_univ _, isBounded_range_unitIndicator,
      by rw [kuratowskiMeasure_range_unitIndicator]; norm_num⟩,
    isCondensingOn_half_smul_bcf Set.univ⟩

/-- Negative non-tautology witness for `IsCondensingOn` on `ℕ →ᵇ ℝ`. -/
theorem exists_not_isCondensingOn :
    ∃ (f : (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ)) (s : Set (ℕ →ᵇ ℝ)), ¬ IsCondensingOn f s :=
  ⟨id, Set.univ, not_isCondensingOn_id_bcf⟩

end CondensingModelsAndWitnesses

end Dynamics
