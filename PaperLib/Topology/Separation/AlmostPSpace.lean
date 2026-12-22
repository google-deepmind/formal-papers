module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Almost $P$-Spaces, Middle $P$-Spaces, and $z^\circ$-Ideals of Intermediate Rings

This module develops the topological theory of almost $P$-spaces and middle $P$-spaces together
with their ring-theoretic characterizations in $C(X, \mathbb{R})$ and intermediate rings
$A \in \Sigma(X)$:

1. **Almost $P$-spaces (`TopologicalSpace.IsAlmostPSpace`)**: spaces in which every nonempty
   $G_\delta$ set has nonempty interior, closure under homeomorphisms, the implication
   `IsPSpace → IsAlmostPSpace`, the zero-set characterization on completely regular spaces
   (via `TopologicalSpace.exists_zeroSet_mem_subset_of_isGδ`), and nontrivial witnesses including
   the one-point Lindelöfication $L(\mathbb{R})$, the one-point compactification of an uncountable
   discrete space (separating almost $P$-spaces from $P$-spaces), and the negative witness
   $\mathbb{R}$.
2. **Azarpanah--Karamzadeh--Aliabad theorem (`ContinuousMap.isAlmostPSpace_tfae`)**: for a
   completely regular space $X$, equivalence between $X$ being an almost $P$-space, every maximal
   ideal of $C(X, \mathbb{R})$ being a $z^\circ$-ideal, and every ring $z$-ideal of
   $C(X, \mathbb{R})$ being a $z^\circ$-ideal.
3. **Bag--Acharyya--Mandal theorems (`ContinuousMap.IsIntermediateRing`)**: characterization of
   almost $P$-spaces via fixed maximal $z^\circ$-ideals of any intermediate ring $A \in \Sigma(X)$,
   existence of a maximal ideal failing to be a $z^\circ$-ideal in every proper intermediate ring
   $A \neq C(X, \mathbb{R})$ on any topological space $X$, and characterization of
   $A = C(X, \mathbb{R})$ among intermediate rings on completely regular almost $P$-spaces.
4. **Middle $P$-spaces (`TopologicalSpace.IsMiddlePSpace`)**: spaces in which every nonempty
   intersection of two proper zero sets covering $X$ has nonempty interior, the implication
   `IsAlmostPSpace → IsMiddlePSpace`, zero-product and disconnected-complement characterizations,
   homeomorphism invariance, and nontrivial witnesses on `Fin 2` and $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.IsAlmostPSpace`, `TopologicalSpace.isAlmostPSpace_iff`,
  `TopologicalSpace.IsAlmostPSpace.of_isPSpace`,
  `TopologicalSpace.IsAlmostPSpace.nonempty_interior_zeroSet`,
  `TopologicalSpace.exists_zeroSet_mem_subset_of_isGδ`,
  `TopologicalSpace.isAlmostPSpace_iff_forall_zeroSet_interior_nonempty`,
  `Homeomorph.isAlmostPSpace_iff`, `OnePoint.isAlmostPSpace_of_not_countable`,
  `TopologicalSpace.exists_compact_t2_isAlmostPSpace_not_isPSpace`, `Real.not_isAlmostPSpace`.
- `ContinuousMap.isAlmostPSpace_tfae`: Azarpanah--Karamzadeh--Aliabad three-way theorem.
- `ContinuousMap.IsIntermediateRing.isAlmostPSpace_iff_forall_fixedMaximalIdeal_isZZeroIdeal`,
  `ContinuousMap.IsIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_ne_top`,
  `ContinuousMap.IsIntermediateRing.eq_top_iff_forall_isMaximal_isZZeroIdeal`,
  `ContinuousMap.IsIntermediateRing.eq_top_iff_forall_isZIdeal_isZZeroIdeal`:
  Bag--Acharyya--Mandal theorems for intermediate rings.
- `TopologicalSpace.IsMiddlePSpace`, `TopologicalSpace.isMiddlePSpace_iff`,
  `TopologicalSpace.IsMiddlePSpace.of_isAlmostPSpace`,
  `TopologicalSpace.isMiddlePSpace_iff_forall_mul_eq_zero`,
  `TopologicalSpace.isMiddlePSpace_iff_forall_zeroSet_compl_disjoint_open`,
  `Homeomorph.isMiddlePSpace_iff`, `TopologicalSpace.isMiddlePSpace_fin_two`,
  `Real.not_isMiddlePSpace`.

## References

* Sagarmoy Bag, Sudip Kumar Acharyya, Dhananjoy Mandal, *$z^\circ$-ideals in intermediate rings
  of ordered field valued continuous functions*, arXiv:1712.08312 (2017) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Set Topology
open scoped OnePoint

/-! ### 1. Almost $P$-spaces -/

namespace TopologicalSpace

section AlmostPSpace

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space $X$ is an *almost $P$-space* if every nonempty $G_\delta$ subset of $X$
has nonempty interior. -/
class IsAlmostPSpace : Prop where
  /-- Every nonempty $G_\delta$ subset of an almost $P$-space has nonempty interior. -/
  nonempty_interior_of_isGδ : ∀ ⦃S : Set X⦄, IsGδ S → S.Nonempty → (interior S).Nonempty

/-- Equivalence characterization of `TopologicalSpace.IsAlmostPSpace`. -/
@[grind =]
theorem isAlmostPSpace_iff :
    IsAlmostPSpace X ↔ ∀ ⦃S : Set X⦄, IsGδ S → S.Nonempty → (interior S).Nonempty :=
  ⟨fun h ↦ h.nonempty_interior_of_isGδ, fun h ↦ ⟨h⟩⟩

/-- Every $P$-space is an almost $P$-space. -/
instance IsAlmostPSpace.of_isPSpace [IsPSpace X] : IsAlmostPSpace X where
  nonempty_interior_of_isGδ _ hS hne := by
    rwa [(IsPSpace.isOpen_of_isGδ hS).interior_eq]

/-- In an almost $P$-space, every nonempty zero set $Z(f)$ of $f \in C(X, \mathbb{R})$ has
nonempty interior. -/
theorem IsAlmostPSpace.nonempty_interior_zeroSet [IsAlmostPSpace X] (f : C(X, ℝ))
    (hf : f.zeroSet.Nonempty) : (interior f.zeroSet).Nonempty :=
  IsAlmostPSpace.nonempty_interior_of_isGδ f.isGδ_zeroSet hf

/-- In an almost $P$-space, every nonempty member of $\mathcal{Z}(X)$ has nonempty interior. -/
theorem IsAlmostPSpace.nonempty_interior_of_mem_zeroSets [IsAlmostPSpace X] {Z : Set X}
    (hZ : Z ∈ zeroSets X) (hne : Z.Nonempty) : (interior Z).Nonempty :=
  IsAlmostPSpace.nonempty_interior_of_isGδ (isGδ_of_mem_zeroSets hZ) hne

/-- In a completely regular space $X$, every point $x$ of a $G_\delta$ set $S \subseteq X$ belongs
to a zero set $Z(f)$ contained in $S$. -/
theorem exists_zeroSet_mem_subset_of_isGδ [CompletelyRegularSpace X] {S : Set X} (hS : IsGδ S)
    {x : X} (hx : x ∈ S) : ∃ f : C(X, ℝ), x ∈ f.zeroSet ∧ f.zeroSet ⊆ S := by
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hS
  choose g hg_cont hgx hg_compl using fun n ↦
    CompletelyRegularSpace.completely_regular_isOpen x (U n) (hUo n) (Set.mem_iInter.mp hx n)
  let φ : ℕ → C(X, ℝ) :=
    fun n ↦ ⟨fun y ↦ (g n y : ℝ), continuous_subtypeVal.comp (hg_cont n)⟩
  have hφ0 : ∀ n y, 0 ≤ φ n y := fun n y ↦ (g n y).property.1
  have hφ1 : ∀ n y, φ n y ≤ 1 := fun n y ↦ (g n y).property.2
  have hbound : ∀ n y, ‖φ n y * (1 / 2 / 2 ^ n : ℝ)‖ ≤ 1 / 2 / 2 ^ n := fun n y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hφ0 n y) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) (hφ1 n y)
  let F : C(X, ℝ) :=
    ⟨fun y ↦ ∑' n, φ n y * (1 / 2 / 2 ^ n : ℝ),
      continuous_tsum (fun n ↦ (φ n).continuous.mul continuous_const)
        (summable_geometric_two' 1) hbound⟩
  refine ⟨F, ?_, fun y hy ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
  · have h0 : ∀ n, φ n x = 0 := fun n ↦ congrArg Subtype.val (hgx n)
    change F x = 0
    simp [F, h0]
  · by_contra hyU
    have hyn : φ n y = 1 := congrArg Subtype.val (hg_compl n hyU)
    have hsum : Summable (fun k ↦ φ k y * (1 / 2 / 2 ^ k : ℝ)) :=
      (summable_geometric_two' 1).of_norm_bounded fun k ↦ hbound k y
    have hpos : 0 < F y := calc
      (0 : ℝ) < 1 / 2 / 2 ^ n := by positivity
      _ = φ n y * (1 / 2 / 2 ^ n) := by rw [hyn, one_mul]
      _ ≤ ∑' k, φ k y * (1 / 2 / 2 ^ k : ℝ) :=
        hsum.le_tsum n fun k _ ↦ mul_nonneg (hφ0 k y) (by positivity)
    exact hpos.ne' (ContinuousMap.mem_zeroSet_iff.mp hy)

/-- A completely regular space $X$ is an almost $P$-space if and only if every nonempty zero set
$Z(f)$ ($f \in C(X, \mathbb{R})$) has nonempty interior. -/
theorem isAlmostPSpace_iff_forall_zeroSet_interior_nonempty [CompletelyRegularSpace X] :
    IsAlmostPSpace X ↔
      ∀ f : C(X, ℝ), f.zeroSet.Nonempty → (interior f.zeroSet).Nonempty := by
  refine ⟨fun _ f hf ↦ IsAlmostPSpace.nonempty_interior_zeroSet f hf,
    fun h ↦ ⟨fun S hS hne ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hxf, hfS⟩ := exists_zeroSet_mem_subset_of_isGδ hS hx
  exact (h f ⟨x, hxf⟩).mono (interior_mono hfS)

/-- A completely regular space $X$ is an almost $P$-space if and only if every nonempty member of
$\mathcal{Z}(X)$ has nonempty interior. -/
theorem isAlmostPSpace_iff_forall_mem_zeroSets_interior_nonempty [CompletelyRegularSpace X] :
    IsAlmostPSpace X ↔ ∀ Z ∈ zeroSets X, Z.Nonempty → (interior Z).Nonempty := by
  rw [isAlmostPSpace_iff_forall_zeroSet_interior_nonempty]
  refine ⟨fun h Z hZ ↦ ?_, fun h f ↦ h f.zeroSet ⟨f, rfl⟩⟩
  rcases hZ with ⟨f, rfl⟩
  exact h f

end AlmostPSpace

end TopologicalSpace

private lemma isAlmostPSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : TopologicalSpace.IsAlmostPSpace X) :
    TopologicalSpace.IsAlmostPSpace Y := by
  refine ⟨fun S hS ⟨y, hy⟩ ↦ ?_⟩
  have hpreG : IsGδ (e ⁻¹' S) := hS.preimage e.continuous
  obtain ⟨x, hx⟩ := hX.nonempty_interior_of_isGδ hpreG ⟨e.symm y, by simpa using hy⟩
  refine ⟨e x, ?_⟩
  have hmem : e x ∈ e '' interior (e ⁻¹' S) := Set.mem_image_of_mem e hx
  rwa [e.image_interior, Set.image_preimage_eq _ e.surjective] at hmem

/-- Homeomorphisms preserve the almost $P$-space property. -/
theorem Homeomorph.isAlmostPSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsAlmostPSpace X ↔ TopologicalSpace.IsAlmostPSpace Y :=
  ⟨isAlmostPSpace_of_homeomorph e, isAlmostPSpace_of_homeomorph e.symm⟩

section AlmostPSpaceWitnesses

/-- Positive nontrivial witness: the one-point Lindelöfication $L(\mathbb{R})$ is an almost
$P$-space. -/
theorem TopologicalSpace.isAlmostPSpace_onePointLindelof_real :
    TopologicalSpace.IsAlmostPSpace (TopologicalSpace.OnePointLindelof ℝ) :=
  inferInstance

/-- The one-point compactification `OnePoint D` of an uncountable discrete space $D$ is an almost
$P$-space. -/
theorem OnePoint.isAlmostPSpace_of_not_countable {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (hD : ¬ (Set.univ : Set D).Countable) :
    TopologicalSpace.IsAlmostPSpace (OnePoint D) := by
  refine ⟨fun S hS hne ↦ ?_⟩
  by_cases hcoe : ∃ d : D, (d : OnePoint D) ∈ S
  · obtain ⟨d, hd⟩ := hcoe
    have hopen : IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) := by
      rw [← Set.image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete {d}
    exact ⟨d, interior_maximal (Set.singleton_subset_iff.mpr hd) hopen rfl⟩
  · push Not at hcoe
    have hinf : (∞ : OnePoint D) ∈ S := by
      obtain ⟨x, hx⟩ := hne
      cases x with
      | infty => exact hx
      | coe d => exact False.elim (hcoe d hx)
    obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.mp hS
    have hfin : ∀ n : ℕ, (((↑) ⁻¹' U n : Set D)ᶜ).Finite := fun n ↦
      (((OnePoint.isOpen_iff_of_mem (Set.mem_iInter.mp hinf n)).mp (hUo n)).2).finite_of_discrete
    have hcov : (Set.univ : Set D) ⊆ ⋃ n : ℕ, ((↑) ⁻¹' U n : Set D)ᶜ := fun d _ ↦ by
      have hd : (d : OnePoint D) ∉ ⋂ n : ℕ, U n := hcoe d
      rw [Set.mem_iInter, not_forall] at hd
      obtain ⟨n, hn⟩ := hd
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact False.elim (hD ((Set.countable_iUnion fun n ↦ (hfin n).countable).mono hcov))

private lemma exists_compact_t2_of_not_countable (D : Type) [TopologicalSpace D]
    [DiscreteTopology D] (hD : ¬ (Set.univ : Set D).Countable) :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @CompactSpace X tX ∧ @T2Space X tX ∧
        @TopologicalSpace.IsAlmostPSpace X tX ∧ ¬ @TopologicalSpace.IsPSpace X tX := by
  have : Infinite D := not_finite_iff_infinite.mp fun _ ↦ hD (Set.to_countable _)
  have : LocallyCompactSpace D :=
    { local_compact_nhds := fun x _ hn ↦
        ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl,
          Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩ }
  exact ⟨OnePoint D, inferInstance, inferInstance, inferInstance,
    OnePoint.isAlmostPSpace_of_not_countable hD, fun hP ↦
      OnePoint.not_isPPoint_infty_of_infinite
        (TopologicalSpace.IsPSpace.isPPoint (∞ : OnePoint D))⟩

/-- Explicit separation of almost $P$-spaces from $P$-spaces: there exists a compact Hausdorff
almost $P$-space that is not a $P$-space (namely the one-point compactification of an uncountable
discrete space). -/
theorem TopologicalSpace.exists_compact_t2_isAlmostPSpace_not_isPSpace :
    ∃ (X : Type) (tX : TopologicalSpace X),
      @CompactSpace X tX ∧ @T2Space X tX ∧
        @TopologicalSpace.IsAlmostPSpace X tX ∧ ¬ @TopologicalSpace.IsPSpace X tX :=
  @exists_compact_t2_of_not_countable ℝ ⊥ (@DiscreteTopology.mk ℝ ⊥ rfl)
    Cardinal.not_countable_real

private lemma interior_singleton_zero_real : interior ({(0 : ℝ)} : Set ℝ) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx0 : x = 0 := Set.mem_singleton_iff.mp (interior_subset hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + ε / 2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  have h0 : x + ε / 2 = 0 := Set.mem_singleton_iff.mp (interior_subset (hball hmem))
  linarith

/-- Negative witness: the Euclidean real line $\mathbb{R}$ is not an almost $P$-space, because
$\{0\}$ is a nonempty $G_\delta$ subset with empty interior. -/
theorem Real.not_isAlmostPSpace : ¬ TopologicalSpace.IsAlmostPSpace ℝ := by
  intro h
  obtain ⟨x, hx⟩ :=
    h.nonempty_interior_of_isGδ (IsGδ.singleton (0 : ℝ)) (Set.singleton_nonempty 0)
  rw [interior_singleton_zero_real] at hx
  exact hx

end AlmostPSpaceWitnesses

/-! ### 2. Azarpanah--Karamzadeh--Aliabad theorem and Bag--Acharyya--Mandal theorems -/

namespace ContinuousMap

section AlmostPSpaceAndZZeroIdeals

variable {X : Type*} [TopologicalSpace X]

private lemma isReduced_subring (A : Subring C(X, ℝ)) : IsReduced A :=
  ⟨fun f ⟨n, hn⟩ ↦
    Subtype.ext (eq_zero_of_pow_eq_zero (by simpa using congrArg Subtype.val hn))⟩

private lemma zeroSet_subset_of_annihilator_le [CompletelyRegularSpace X]
    [TopologicalSpace.IsAlmostPSpace X] {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A]
    {f g : A} (hann : ∀ r : A, r * f = 0 → r * g = 0) :
    f.val.zeroSet ⊆ g.val.zeroSet := by
  intro x hfx
  by_contra hgx
  let S : Set X := f.val.zeroSet ∩ {y : X | g.val y ≠ 0}
  have hSG : IsGδ S := f.val.isGδ_zeroSet.inter (isOpen_ne.preimage g.val.continuous).isGδ
  obtain ⟨p, hp⟩ :=
    TopologicalSpace.IsAlmostPSpace.nonempty_interior_of_isGδ hSG ⟨x, hfx, hgx⟩
  obtain ⟨rC, hr_bdd, hrp, _, hr_zero⟩ :=
    exists_mem_eq_one_cozeroSet_subset isOpen_interior hp
  let r : A := ⟨rC, hA.boundedSubring_le hr_bdd⟩
  have hrf : r * f = 0 := Subtype.ext <| ContinuousMap.ext fun y ↦ by
    change rC y * f.val y = 0
    by_cases hy : y ∈ interior S
    · have hfy : f.val y = 0 := (interior_subset hy).1
      simp [hfy]
    · simp [hr_zero y hy]
  have hrg : r * g = 0 := hann r hrf
  have hgp : rC p * g.val p = 0 := congrArg (fun k : A ↦ k.val p) hrg
  rw [hrp, one_mul] at hgp
  exact (interior_subset hp).2 hgp

variable (X) in
/-- **Azarpanah--Karamzadeh--Aliabad theorem**: for a completely regular space $X$, the following
are equivalent:
1. $X$ is an almost $P$-space;
2. every maximal ideal of $C(X, \mathbb{R})$ is a $z^\circ$-ideal;
3. every ring $z$-ideal of $C(X, \mathbb{R})$ is a $z^\circ$-ideal. -/
theorem isAlmostPSpace_tfae [CompletelyRegularSpace X] :
    List.TFAE
      [TopologicalSpace.IsAlmostPSpace X,
       ∀ M : Ideal C(X, ℝ), M.IsMaximal → M.IsZZeroIdeal,
       ∀ I : Ideal C(X, ℝ), I.IsZIdeal → I.IsZZeroIdeal] := by
  tfae_have 3 → 2 := fun h M hM ↦ h M hM.isZIdeal
  tfae_have 2 → 1 := fun h ↦
    TopologicalSpace.isAlmostPSpace_iff_forall_zeroSet_interior_nonempty.mpr
      fun f ⟨x, hfx⟩ ↦ by
      let ev : C(X, ℝ) →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
      have hM : (RingHom.ker ev).IsMaximal :=
        RingHom.ker_isMaximal_of_surjective ev fun r ↦ ⟨ContinuousMap.const X r, rfl⟩
      obtain ⟨r, hr0, hrf⟩ :=
        (h (RingHom.ker ev) hM).subset_zeroDivisors_of_ne_top hM.ne_top hfx
      exact (IsIntermediateRing.mem_zeroDivisors_iff (A := ⊤) (f := ⟨f, trivial⟩)).mp <|
        Ring.mem_zeroDivisors_iff.mpr ⟨⟨r, trivial⟩, fun h0 ↦ hr0 (congrArg Subtype.val h0),
          Subtype.ext (by rw [mul_comm]; exact hrf)⟩
  tfae_have 1 → 3 := fun hAP I hI ↦ by
    have : TopologicalSpace.IsAlmostPSpace X := hAP
    rw [Ideal.isZZeroIdeal_iff_annihilator_le]
    intro f g hfI hann
    have hsub : f.zeroSet ⊆ g.zeroSet :=
      zeroSet_subset_of_annihilator_le (A := ⊤) (f := ⟨f, trivial⟩) (g := ⟨g, trivial⟩)
        fun r hrf ↦ Subtype.ext (hann r.val (congrArg Subtype.val hrf))
    exact (isZIdeal_iff_isZeroSetZIdeal.mp hI) hsub hfI
  tfae_finish

namespace IsIntermediateRing

/-- **Bag--Acharyya--Mandal fixed maximal $z^\circ$-ideal characterization**: for a completely
regular space $X$ and any intermediate ring $A \in \Sigma(X)$, $X$ is an almost $P$-space if and
only if every fixed maximal ideal $M_x^A$ ($x \in X$) is a $z^\circ$-ideal of $A$. -/
theorem isAlmostPSpace_iff_forall_fixedMaximalIdeal_isZZeroIdeal [CompletelyRegularSpace X]
    (A : Subring C(X, ℝ)) [hA : IsIntermediateRing A] :
    TopologicalSpace.IsAlmostPSpace X ↔ ∀ x : X, (fixedMaximalIdeal A x).IsZZeroIdeal := by
  have : IsReduced A := isReduced_subring A
  constructor
  · intro hAP x
    have : TopologicalSpace.IsAlmostPSpace X := hAP
    rw [Ideal.isZZeroIdeal_iff_annihilator_le]
    intro f g hf hann
    exact zeroSet_subset_of_annihilator_le hann hf
  · intro h
    rw [TopologicalSpace.isAlmostPSpace_iff_forall_zeroSet_interior_nonempty]
    intro f ⟨x, hfx⟩
    let fB : C(X, ℝ) :=
      ⟨fun y ↦ f y / (1 + |f y|),
        f.continuous.div (continuous_const.add f.continuous.abs)
          fun y ↦ (by positivity : (0 : ℝ) < 1 + |f y|).ne'⟩
    have hfB_mem : fB ∈ A := by
      refine hA.boundedSubring_le (mem_boundedSubring_iff.mpr ⟨1, fun y ↦ ?_⟩)
      have hpos : (0 : ℝ) < 1 + |f y| := by positivity
      rw [ContinuousMap.coe_mk, abs_div, abs_of_pos hpos, div_le_one hpos]
      linarith
    have hfB_zeroSet : fB.zeroSet = f.zeroSet := by
      ext y
      simp only [mem_zeroSet_iff, fB, ContinuousMap.coe_mk,
        div_eq_zero_iff, (by positivity : (0 : ℝ) < 1 + |f y|).ne', or_false]
    let fA : A := ⟨fB, hfB_mem⟩
    have hfA_mem : fA ∈ fixedMaximalIdeal A x := by
      rw [mem_fixedMaximalIdeal_iff, ← mem_zeroSet_iff, hfB_zeroSet]
      exact hfx
    have hM_max : (fixedMaximalIdeal A x).IsMaximal := isMaximal_fixedMaximalIdeal A x
    obtain ⟨r, hr0, hrf⟩ := (h x).subset_zeroDivisors_of_ne_top hM_max.ne_top hfA_mem
    have hzd : fA ∈ Ring.zeroDivisors A :=
      Ring.mem_zeroDivisors_iff.mpr ⟨r, hr0, mul_comm r fA ▸ hrf⟩
    have hint : (interior fB.zeroSet).Nonempty := mem_zeroDivisors_iff.mp hzd
    rwa [hfB_zeroSet] at hint

/-- **Bag--Acharyya--Mandal theorem on proper intermediate rings**: for any topological space $X$
and any proper intermediate ring $A \subsetneq C(X, \mathbb{R})$, there exists a maximal ideal of
$A$ that is not a $z^\circ$-ideal. -/
theorem exists_isMaximal_not_isZZeroIdeal_of_ne_top {A : Subring C(X, ℝ)}
    [IsIntermediateRing A] (hA_ne : A ≠ ⊤) :
    ∃ M : Ideal A, M.IsMaximal ∧ ¬ M.IsZZeroIdeal := by
  have : IsReduced A := isReduced_subring A
  have hex : ∃ f : C(X, ℝ), f ∉ A := by
    by_contra h
    push Not at h
    exact hA_ne ((Subring.eq_top_iff' A).mpr h)
  obtain ⟨f, hfA⟩ := hex
  let gC : C(X, ℝ) :=
    ⟨fun x ↦ (1 + (f x) ^ 2)⁻¹,
      (continuous_const.add (f.continuous.pow 2)).inv₀
        fun x ↦ (by positivity : (0 : ℝ) < 1 + (f x) ^ 2).ne'⟩
  let g : A := ⟨gC, inv_one_add_sq_mem f⟩
  have hg_not_unit : ¬ IsUnit g := by
    rintro ⟨u, hu⟩
    let h : A := ↑u⁻¹
    have hgh : g * h = 1 := by
      change g * ↑u⁻¹ = 1
      rw [← hu]
      exact Units.mul_inv u
    have hh_eq : ∀ x : X, h.val x = 1 + (f x) ^ 2 := fun x ↦ by
      have hpos : (0 : ℝ) < 1 + (f x) ^ 2 := by positivity
      have hx : (1 + (f x) ^ 2)⁻¹ * h.val x = 1 := congrArg (fun k : A ↦ k.val x) hgh
      calc h.val x = (1 + (f x) ^ 2) * ((1 + (f x) ^ 2)⁻¹ * h.val x) := by
            rw [mul_inv_cancel_left₀ hpos.ne']
        _ = 1 + (f x) ^ 2 := by rw [hx, mul_one]
    have hf_mem : f ∈ A := by
      refine mem_of_forall_abs_le h.property fun x ↦ ?_
      rw [hh_eq x, abs_of_pos (by positivity : (0 : ℝ) < 1 + (f x) ^ 2)]
      have h0 : 0 ≤ (|f x| - 1) ^ 2 := sq_nonneg _
      have habs_sq : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
      nlinarith
    exact hfA hf_mem
  have hspan_ne : Ideal.span {g} ≠ ⊤ := fun htop ↦
    hg_not_unit (Ideal.span_singleton_eq_top.mp htop)
  obtain ⟨M, hM_max, hle⟩ := (Ideal.span {g}).exists_le_maximal hspan_ne
  refine ⟨M, hM_max, fun hM_z0 ↦ ?_⟩
  have hgM : g ∈ M := hle (Ideal.subset_span (Set.mem_singleton g))
  obtain ⟨r, hr0, hrg⟩ := hM_z0.subset_zeroDivisors_of_ne_top hM_max.ne_top hgM
  apply hr0
  ext x
  have hx : r.val x * gC x = 0 := congrArg (fun k : A ↦ k.val x) hrg
  have hgx_ne : gC x ≠ 0 := inv_ne_zero (by positivity : (0 : ℝ) < 1 + (f x) ^ 2).ne'
  exact (mul_eq_zero.mp hx).resolve_right hgx_ne

/-- On a completely regular almost $P$-space $X$, an intermediate ring $A \in \Sigma(X)$ equals
$C(X, \mathbb{R})$ if and only if every maximal ideal of $A$ is a $z^\circ$-ideal. -/
theorem eq_top_iff_forall_isMaximal_isZZeroIdeal [CompletelyRegularSpace X]
    [TopologicalSpace.IsAlmostPSpace X] {A : Subring C(X, ℝ)} [IsIntermediateRing A] :
    A = ⊤ ↔ ∀ M : Ideal A, M.IsMaximal → M.IsZZeroIdeal := by
  refine ⟨?_, fun h ↦ by_contra fun hne ↦ ?_⟩
  · rintro rfl M hM
    let e : (⊤ : Subring C(X, ℝ)) ≃+* C(X, ℝ) := Subring.topEquiv
    have hMe : (M.map (e : (⊤ : Subring C(X, ℝ)) →+* C(X, ℝ))).IsZIdeal :=
      (e.isZIdeal_map_iff).mpr hM.isZIdeal
    have hMz0 : (M.map (e : (⊤ : Subring C(X, ℝ)) →+* C(X, ℝ))).IsZZeroIdeal :=
      ((isAlmostPSpace_tfae X).out 1 3 rfl rfl).mp ‹_› _ hMe
    exact (e.isZZeroIdeal_map_iff).mp hMz0
  · obtain ⟨M, hM_max, hM_not⟩ := exists_isMaximal_not_isZZeroIdeal_of_ne_top hne
    exact hM_not (h M hM_max)

/-- On a completely regular almost $P$-space $X$, an intermediate ring $A \in \Sigma(X)$ equals
$C(X, \mathbb{R})$ if and only if every ring $z$-ideal of $A$ is a $z^\circ$-ideal. -/
theorem eq_top_iff_forall_isZIdeal_isZZeroIdeal [CompletelyRegularSpace X]
    [TopologicalSpace.IsAlmostPSpace X] {A : Subring C(X, ℝ)} [IsIntermediateRing A] :
    A = ⊤ ↔ ∀ I : Ideal A, I.IsZIdeal → I.IsZZeroIdeal := by
  refine ⟨?_,
    fun h ↦ eq_top_iff_forall_isMaximal_isZZeroIdeal.mpr fun M hM ↦ h M hM.isZIdeal⟩
  rintro rfl I hI
  let e : (⊤ : Subring C(X, ℝ)) ≃+* C(X, ℝ) := Subring.topEquiv
  have hIe : (I.map (e : (⊤ : Subring C(X, ℝ)) →+* C(X, ℝ))).IsZIdeal :=
    (e.isZIdeal_map_iff).mpr hI
  have hIz0 : (I.map (e : (⊤ : Subring C(X, ℝ)) →+* C(X, ℝ))).IsZZeroIdeal :=
    ((isAlmostPSpace_tfae X).out 1 3 rfl rfl).mp ‹_› _ hIe
  exact (e.isZZeroIdeal_map_iff).mp hIz0

end IsIntermediateRing

/-- Concrete witness on $\mathbb{R}$: the bounded subring $C^*(\mathbb{R})$ has a maximal ideal
that is not a $z^\circ$-ideal. -/
theorem exists_isMaximal_not_isZZeroIdeal_boundedSubring_real :
    ∃ M : Ideal (boundedSubring ℝ), M.IsMaximal ∧ ¬ M.IsZZeroIdeal :=
  IsIntermediateRing.exists_isMaximal_not_isZZeroIdeal_of_ne_top boundedSubring_real_ne_top

end AlmostPSpaceAndZZeroIdeals

end ContinuousMap

/-! ### 3. Middle $P$-spaces -/

namespace ContinuousMap

/-- The zero set of $f^2 + g^2$ in $C(X, \mathbb{R})$ is the intersection $Z(f) \cap Z(g)$. -/
@[simp, grind =]
theorem zeroSet_sq_add_sq {X : Type*} [TopologicalSpace X] (f g : C(X, ℝ)) :
    (f ^ 2 + g ^ 2).zeroSet = f.zeroSet ∩ g.zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, add_apply, pow_apply, Set.mem_inter_iff]
  constructor
  · intro h
    have hfx : f x = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    have hgx : g x = 0 := by nlinarith [sq_nonneg (f x), sq_nonneg (g x)]
    exact ⟨hfx, hgx⟩
  · rintro ⟨hfx, hgx⟩
    simp [hfx, hgx]

end ContinuousMap

namespace TopologicalSpace

section MiddlePSpace

variable {X : Type*} [TopologicalSpace X]

private lemma inter_mem_zeroSets_aux {Z₁ Z₂ : Set X} (hZ₁ : Z₁ ∈ zeroSets X)
    (hZ₂ : Z₂ ∈ zeroSets X) : Z₁ ∩ Z₂ ∈ zeroSets X := by
  rcases hZ₁ with ⟨f, rfl⟩
  rcases hZ₂ with ⟨g, rfl⟩
  exact ⟨f ^ 2 + g ^ 2, ContinuousMap.zeroSet_sq_add_sq f g⟩

variable (X) in
/-- A topological space $X$ is a *middle $P$-space* if for any two proper zero sets
$Z_1, Z_2 \in \mathcal{Z}(X)$ with $Z_1 \cup Z_2 = X$ and $Z_1 \cap Z_2 \neq \emptyset$, the
intersection $Z_1 \cap Z_2$ has nonempty interior. -/
class IsMiddlePSpace : Prop where
  /-- Every nonempty intersection of two proper zero sets covering $X$ has nonempty interior. -/
  nonempty_interior_inter_of_zeroSets :
    ∀ ⦃Z₁ Z₂ : Set X⦄, Z₁ ∈ zeroSets X → Z₂ ∈ zeroSets X →
      Z₁ ∪ Z₂ = Set.univ → Z₁ ≠ Set.univ → Z₂ ≠ Set.univ →
      (Z₁ ∩ Z₂).Nonempty → (interior (Z₁ ∩ Z₂)).Nonempty

/-- Equivalence characterization of `TopologicalSpace.IsMiddlePSpace`. -/
@[grind =]
theorem isMiddlePSpace_iff :
    IsMiddlePSpace X ↔
      ∀ ⦃Z₁ Z₂ : Set X⦄, Z₁ ∈ zeroSets X → Z₂ ∈ zeroSets X →
        Z₁ ∪ Z₂ = Set.univ → Z₁ ≠ Set.univ → Z₂ ≠ Set.univ →
        (Z₁ ∩ Z₂).Nonempty → (interior (Z₁ ∩ Z₂)).Nonempty :=
  ⟨fun h ↦ h.nonempty_interior_inter_of_zeroSets, fun h ↦ ⟨h⟩⟩

/-- Every almost $P$-space is a middle $P$-space. -/
instance IsMiddlePSpace.of_isAlmostPSpace [IsAlmostPSpace X] : IsMiddlePSpace X where
  nonempty_interior_inter_of_zeroSets _ _ hZ₁ hZ₂ _ _ _ hne :=
    IsAlmostPSpace.nonempty_interior_of_mem_zeroSets (inter_mem_zeroSets_aux hZ₁ hZ₂) hne

/-- Ring-theoretic zero-product characterization of middle $P$-spaces: $X$ is a middle $P$-space
if and only if for any nonzero $f, g \in C(X, \mathbb{R})$ with $f g = 0$ and
$Z(f) \cap Z(g) \neq \emptyset$, the intersection $Z(f) \cap Z(g)$ has nonempty interior. -/
theorem isMiddlePSpace_iff_forall_mul_eq_zero :
    IsMiddlePSpace X ↔
      ∀ f g : C(X, ℝ), f ≠ 0 → g ≠ 0 → f * g = 0 →
        (f.zeroSet ∩ g.zeroSet).Nonempty → (interior (f.zeroSet ∩ g.zeroSet)).Nonempty := by
  rw [isMiddlePSpace_iff]
  constructor
  · intro h f g hf hg hfg hne
    have huniv : f.zeroSet ∪ g.zeroSet = Set.univ := by
      rw [← ContinuousMap.zeroSet_mul, hfg]
      ext x; simp
    have h1 : f.zeroSet ≠ Set.univ := fun heq ↦ hf <| ContinuousMap.ext fun x ↦ by
      have : x ∈ f.zeroSet := heq.symm ▸ Set.mem_univ x
      exact this
    have h2 : g.zeroSet ≠ Set.univ := fun heq ↦ hg <| ContinuousMap.ext fun x ↦ by
      have : x ∈ g.zeroSet := heq.symm ▸ Set.mem_univ x
      exact this
    exact h ⟨f, rfl⟩ ⟨g, rfl⟩ huniv h1 h2 hne
  · intro h Z₁ Z₂ hZ₁ hZ₂ huniv h1 h2 hne
    rcases hZ₁ with ⟨f, rfl⟩
    rcases hZ₂ with ⟨g, rfl⟩
    have hf : f ≠ 0 := fun hf0 ↦ h1 (by subst hf0; ext x; simp)
    have hg : g ≠ 0 := fun hg0 ↦ h2 (by subst hg0; ext x; simp)
    have hfg : f * g = 0 := ContinuousMap.ext fun x ↦ by
      have hx : x ∈ f.zeroSet ∪ g.zeroSet := huniv.symm ▸ Set.mem_univ x
      rcases hx with hfx | hgx
      · simp [ContinuousMap.mem_zeroSet_iff.mp hfx]
      · simp [ContinuousMap.mem_zeroSet_iff.mp hgx]
    exact h f g hf hg hfg hne

private lemma continuous_indicator_abs_of_disjoint_open {h : C(X, ℝ)} {U V : Set X}
    (hUo : IsOpen U) (hVo : IsOpen V) (hUV : Disjoint U V) (hcov : U ∪ V = h.zeroSetᶜ)
    [DecidablePred (· ∈ U)] :
    Continuous (fun x : X ↦ if x ∈ U then |h x| else 0) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀U : x₀ ∈ U
  · exact (h.continuous.abs.continuousAt (x := x₀)).congr <|
      Filter.eventuallyEq_of_mem (hUo.mem_nhds hx₀U) fun y hy ↦ by simp [hy]
  · by_cases hx₀V : x₀ ∈ V
    · exact (continuousAt_const (y := (0 : ℝ))).congr <|
        Filter.eventuallyEq_of_mem (hVo.mem_nhds hx₀V) fun y hy ↦ by
          simp [Set.disjoint_right.mp hUV hy]
    · have hx₀Z : h x₀ = 0 := by
        by_contra hne
        have : x₀ ∈ U ∪ V := hcov.symm ▸ hne
        exact this.elim hx₀U hx₀V
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have h_tend : Tendsto (fun x ↦ |h x|) (𝓝 x₀) (𝓝 0) := by
        simpa [hx₀Z] using (h.continuous.abs.continuousAt (x := x₀)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp h_tend ε hε] with x hx
      have hlt : |h x| < ε := by simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg _)] using hx
      have hval : (if x₀ ∈ U then |h x₀| else 0) = 0 := by simp [hx₀U]
      rw [hval, Real.dist_eq, sub_zero]
      split_ifs
      · simpa [abs_abs] using hlt
      · simpa using hε

/-- Separation characterization of middle $P$-spaces: $X$ is a middle $P$-space if and only if
every nonempty zero set $Z \in \mathcal{Z}(X)$ whose complement splits into two disjoint nonempty
open sets has nonempty interior. -/
theorem isMiddlePSpace_iff_forall_zeroSet_compl_disjoint_open :
    IsMiddlePSpace X ↔
      ∀ Z ∈ zeroSets X, Z.Nonempty →
        (∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
          Disjoint U V ∧ U ∪ V = Zᶜ) → (interior Z).Nonempty := by
  rw [isMiddlePSpace_iff]
  constructor
  · intro hMid Z hZ hne ⟨U, V, hUo, hVo, hUne, hVne, hUV, hcov⟩
    rcases hZ with ⟨h, rfl⟩
    classical
    let f : C(X, ℝ) :=
      ⟨fun x ↦ if x ∈ U then |h x| else 0,
        continuous_indicator_abs_of_disjoint_open hUo hVo hUV hcov⟩
    let g : C(X, ℝ) :=
      ⟨fun x ↦ if x ∈ V then |h x| else 0,
        continuous_indicator_abs_of_disjoint_open hVo hUo hUV.symm (Set.union_comm U V ▸ hcov)⟩
    have hfZ : f.zeroSet = Uᶜ := by
      ext x
      simp only [ContinuousMap.mem_zeroSet_iff, f, ContinuousMap.coe_mk, Set.mem_compl_iff]
      split_ifs with hxU
      · have hxZ : h x ≠ 0 := by
          have : x ∈ h.zeroSetᶜ := hcov ▸ Or.inl hxU
          exact this
        simp [hxU, hxZ]
      · simp [hxU]
    have hgZ : g.zeroSet = Vᶜ := by
      ext x
      simp only [ContinuousMap.mem_zeroSet_iff, g, ContinuousMap.coe_mk, Set.mem_compl_iff]
      split_ifs with hxV
      · have hxZ : h x ≠ 0 := by
          have : x ∈ h.zeroSetᶜ := hcov ▸ Or.inr hxV
          exact this
        simp [hxV, hxZ]
      · simp [hxV]
    have hZ₁_mem : Uᶜ ∈ zeroSets X := ⟨f, hfZ⟩
    have hZ₂_mem : Vᶜ ∈ zeroSets X := ⟨g, hgZ⟩
    have huniv : Uᶜ ∪ Vᶜ = Set.univ := by
      rw [← Set.compl_inter, hUV.inter_eq, Set.compl_empty]
    have h1 : Uᶜ ≠ Set.univ := fun heq ↦ by
      obtain ⟨u, hu⟩ := hUne
      have : u ∈ Uᶜ := heq.symm ▸ Set.mem_univ u
      exact this hu
    have h2 : Vᶜ ≠ Set.univ := fun heq ↦ by
      obtain ⟨v, hv⟩ := hVne
      have : v ∈ Vᶜ := heq.symm ▸ Set.mem_univ v
      exact this hv
    have hinter : Uᶜ ∩ Vᶜ = h.zeroSet := by
      rw [← Set.compl_union, hcov, compl_compl]
    have hint := hMid hZ₁_mem hZ₂_mem huniv h1 h2 (hinter.symm ▸ hne)
    rwa [hinter] at hint
  · intro h Z₁ Z₂ hZ₁ hZ₂ huniv h1 h2 hne
    refine h (Z₁ ∩ Z₂) (inter_mem_zeroSets_aux hZ₁ hZ₂) hne
      ⟨Z₁ᶜ, Z₂ᶜ, (isClosed_of_mem_zeroSets hZ₁).isOpen_compl,
        (isClosed_of_mem_zeroSets hZ₂).isOpen_compl, ?_, ?_, ?_, ?_⟩
    · exact Set.nonempty_compl.mpr h1
    · exact Set.nonempty_compl.mpr h2
    · rw [Set.disjoint_iff_inter_eq_empty, ← Set.compl_union, huniv, Set.compl_univ]
    · rw [← Set.compl_inter]

end MiddlePSpace

end TopologicalSpace

private lemma mem_zeroSets_preimage_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {Z : Set Y} (hZ : Z ∈ TopologicalSpace.zeroSets Y) :
    e ⁻¹' Z ∈ TopologicalSpace.zeroSets X := by
  rcases hZ with ⟨f, rfl⟩
  exact ⟨f.comp ⟨e, e.continuous⟩, by ext x; rfl⟩

private lemma isMiddlePSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : TopologicalSpace.IsMiddlePSpace X) :
    TopologicalSpace.IsMiddlePSpace Y := by
  refine ⟨fun Z₁ Z₂ hZ₁ hZ₂ huniv h1 h2 ⟨y, hy⟩ ↦ ?_⟩
  have h1' : e ⁻¹' Z₁ ≠ Set.univ := fun heq ↦ h1 <| by
    rw [← Set.image_preimage_eq Z₁ e.surjective, heq, Set.image_univ, e.range_coe]
  have h2' : e ⁻¹' Z₂ ≠ Set.univ := fun heq ↦ h2 <| by
    rw [← Set.image_preimage_eq Z₂ e.surjective, heq, Set.image_univ, e.range_coe]
  have huniv' : e ⁻¹' Z₁ ∪ e ⁻¹' Z₂ = Set.univ := by
    rw [← Set.preimage_union, huniv, Set.preimage_univ]
  obtain ⟨x, hx⟩ := hX.nonempty_interior_inter_of_zeroSets
    (mem_zeroSets_preimage_homeomorph e hZ₁) (mem_zeroSets_preimage_homeomorph e hZ₂)
    huniv' h1' h2' ⟨e.symm y, by simpa using hy⟩
  refine ⟨e x, ?_⟩
  have hmem : e x ∈ e '' interior (e ⁻¹' (Z₁ ∩ Z₂)) := Set.mem_image_of_mem e hx
  rwa [e.image_interior, Set.image_preimage_eq _ e.surjective] at hmem

/-- Homeomorphisms preserve the middle $P$-space property. -/
theorem Homeomorph.isMiddlePSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TopologicalSpace.IsMiddlePSpace X ↔ TopologicalSpace.IsMiddlePSpace Y :=
  ⟨isMiddlePSpace_of_homeomorph e, isMiddlePSpace_of_homeomorph e.symm⟩

section MiddlePSpaceWitnesses

/-- Positive nontrivial witness: the discrete two-point space `Fin 2` is a middle $P$-space. -/
theorem TopologicalSpace.isMiddlePSpace_fin_two : TopologicalSpace.IsMiddlePSpace (Fin 2) :=
  inferInstance

/-- Negative witness: the Euclidean real line $\mathbb{R}$ is not a middle $P$-space, witnessed
by $f(x) = \max(-x, 0)$ and $g(x) = \max(x, 0)$ whose zero sets intersect in $\{0\}$. -/
theorem Real.not_isMiddlePSpace : ¬ TopologicalSpace.IsMiddlePSpace ℝ := by
  rw [TopologicalSpace.isMiddlePSpace_iff_forall_mul_eq_zero]
  intro h
  let f : C(ℝ, ℝ) := ⟨fun x ↦ max (-x) 0, continuous_neg.max continuous_const⟩
  let g : C(ℝ, ℝ) := ⟨fun x ↦ max x 0, continuous_id.max continuous_const⟩
  have hf : f ≠ 0 := fun hf0 ↦ by
    have := DFunLike.congr_fun hf0 (-1)
    simp [f] at this
  have hg : g ≠ 0 := fun hg0 ↦ by
    have := DFunLike.congr_fun hg0 1
    simp [g] at this
  have hfg : f * g = 0 := ContinuousMap.ext fun x ↦ by
    change max (-x) 0 * max x 0 = 0
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, mul_zero]
    · rw [max_eq_right (neg_nonpos.mpr hx), zero_mul]
  have hinter : f.zeroSet ∩ g.zeroSet = {(0 : ℝ)} := by
    ext x
    simp only [Set.mem_inter_iff, ContinuousMap.mem_zeroSet_iff, Set.mem_singleton_iff,
      f, g, ContinuousMap.coe_mk, max_eq_right_iff]
    constructor
    · rintro ⟨h1, h2⟩; linarith
    · rintro rfl; simp
  obtain ⟨x, hx⟩ := h f g hf hg hfg (hinter.symm ▸ Set.singleton_nonempty 0)
  rw [hinter, interior_singleton_zero_real] at hx
  exact hx

end MiddlePSpaceWitnesses
