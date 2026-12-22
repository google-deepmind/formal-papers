module

public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.Topology.Separation.GDelta

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Small Images, Irreducible Maps, and Preservation of Cardinal Invariants

This module defines the *small image* (or fiber interior)
$f^\#(U) = (f(U^{\mathrm{c}}))^{\mathrm{c}}$ (`TopologicalSpace.smallImage`) of a subset
$U \subseteq K$ along a map $f : K \to X$ and *irreducible continuous surjections*
(`TopologicalSpace.IsIrreducibleMap`), constructs the non-injective irreducible gluing witness
`TopologicalSpace.gluedIntervalMap` on $[0, 1] \sqcup [1, 2] \to [0, 2]$ alongside non-tautology
witnesses on $[0, 1]$, proves that irreducible continuous surjections from compact spaces onto
Hausdorff spaces preserve cellularity $c$, $\hat{c}$, $\pi$-weight $\pi w$, $\sigma$-disjoint
$\pi$-bases, and perfect normality, proves closure of irreducible maps under binary and arbitrary
indexed products, and establishes the Suslin property $c(K) \le \aleph_0$ for compact perfectly
normal spaces.

## Main declarations

- `TopologicalSpace.smallImage`, `TopologicalSpace.mem_smallImage_iff`,
  `TopologicalSpace.smallImage_univ`, `TopologicalSpace.smallImage_inter`,
  `TopologicalSpace.smallImage_mono`, `TopologicalSpace.preimage_smallImage_subset`,
  `TopologicalSpace.disjoint_smallImage_of_surjective`: the small image (fiber interior) $f^\#(U)$
  and its set-theoretic calculus.
- `TopologicalSpace.IsIrreducibleMap`, `Homeomorph.isIrreducibleMap`,
  `TopologicalSpace.isIrreducibleMap_id`, `TopologicalSpace.gluedIntervalMap`,
  `TopologicalSpace.not_injective_gluedIntervalMap`,
  `TopologicalSpace.isIrreducibleMap_gluedIntervalMap`,
  `TopologicalSpace.not_isIrreducibleMap_const_Icc`,
  `TopologicalSpace.not_isIrreducibleMap_fst_Icc`: irreducible continuous surjections, the
  non-injective glued interval witness, and non-tautology counterexamples.
- `IsClosedMap.isOpen_smallImage`, `TopologicalSpace.IsIrreducibleMap.isOpen_smallImage`,
  `TopologicalSpace.IsIrreducibleMap.nonempty_smallImage`,
  `TopologicalSpace.IsIrreducibleMap.isCellularFamily_smallImage`,
  `TopologicalSpace.IsIrreducibleMap.isPiBase_smallImage`,
  `TopologicalSpace.IsIrreducibleMap.isPiBase_preimage`,
  `TopologicalSpace.IsIrreducibleMap.hasSigmaDisjointPiBase_iff`,
  `TopologicalSpace.IsIrreducibleMap.cellularity_eq`,
  `TopologicalSpace.IsIrreducibleMap.cellularityHat_eq`,
  `TopologicalSpace.IsIrreducibleMap.piWeight_eq`: preservation of $\pi$-bases, $\sigma$-disjoint
  $\pi$-bases, cellularity, $\hat{c}$, and $\pi$-weight under irreducible maps from compact spaces
  onto Hausdorff spaces.
- `TopologicalSpace.IsIrreducibleMap.prodMap`, `TopologicalSpace.isIrreducibleMap_piMap`,
  `TopologicalSpace.IsIrreducibleMap.piMap`: closure of irreducible continuous surjections under
  binary Cartesian products, arbitrary dependent indexed products, and indexed powers.
- `TopologicalSpace.perfectlyNormalSpace_of_continuous_surjective`,
  `TopologicalSpace.IsIrreducibleMap.perfectlyNormalSpace`,
  `TopologicalSpace.cellularity_le_aleph0_of_compactSpace_perfectlyNormalSpace`,
  `TopologicalSpace.hasSuslinProperty_of_compactSpace_perfectlyNormalSpace`: transfer of perfect
  normality along continuous surjections from compact spaces onto Hausdorff spaces and the Suslin
  property for compact perfectly normal spaces.
-/

@[expose] public section

namespace TopologicalSpace

section SmallImage

open Set Function

variable {K X : Type*}

/-- The *small image* (or fiber interior) $f^\#(U) = (f(U^{\mathrm{c}}))^{\mathrm{c}} =
\{x \in X \mid f^{-1}(\{x\}) \subseteq U\}$ of a subset $U \subseteq K$ under a map
$f : K \to X$. -/
def smallImage (f : K → X) (U : Set K) : Set X :=
  (f '' Uᶜ)ᶜ

/-- Definitional unfolding of `TopologicalSpace.smallImage`. -/
lemma smallImage_def (f : K → X) (U : Set K) :
    smallImage f U = (f '' Uᶜ)ᶜ :=
  rfl

/-- Membership characterization for `TopologicalSpace.smallImage`: $x \in f^\#(U)$ if and only if
every $k \in K$ with $f(k) = x$ belongs to $U$. -/
@[simp, grind =]
lemma mem_smallImage_iff {f : K → X} {U : Set K} {x : X} :
    x ∈ smallImage f U ↔ ∀ k : K, f k = x → k ∈ U := by
  simp only [smallImage_def, mem_compl_iff, mem_image, not_exists, not_and]
  exact ⟨fun h k hfk ↦ by_contra fun hkU ↦ h k hkU hfk, fun h k hkU hfk ↦ hkU (h k hfk)⟩

/-- The small image of the whole domain `Set.univ` under any map $f : K \to X$ is `Set.univ`. -/
@[simp, grind =]
lemma smallImage_univ (f : K → X) :
    smallImage f Set.univ = Set.univ := by
  ext x
  simp

/-- The small image operator `TopologicalSpace.smallImage` commutes with binary intersections. -/
@[simp, grind =]
lemma smallImage_inter (f : K → X) (U₁ U₂ : Set K) :
    smallImage f (U₁ ∩ U₂) = smallImage f U₁ ∩ smallImage f U₂ := by
  ext x
  simp [forall_and]

/-- For any map $f : K \to X$, `TopologicalSpace.smallImage` is monotone with respect to subset
inclusion. -/
lemma smallImage_mono {f : K → X} :
    Monotone (smallImage f) :=
  fun _ _ hUV ↦ compl_subset_compl.mpr (image_mono (compl_subset_compl.mpr hUV))

/-- For any map $f : K \to X$ and subset $U \subseteq K$, the preimage $f^{-1}(f^\#(U))$ is
contained in $U$. -/
lemma preimage_smallImage_subset (f : K → X) (U : Set K) :
    f ⁻¹' smallImage f U ⊆ U :=
  fun k hk ↦ mem_smallImage_iff.mp hk k rfl

/-- If $f : K \to X$ is surjective and $U_1, U_2 \subseteq K$ are disjoint, then $f^\#(U_1)$ and
$f^\#(U_2)$ are disjoint in $X$. -/
lemma disjoint_smallImage_of_surjective {f : K → X} (hf : Surjective f) {U₁ U₂ : Set K}
    (hdisj : Disjoint U₁ U₂) :
    Disjoint (smallImage f U₁) (smallImage f U₂) := by
  rw [disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx₁ hx₂
  obtain ⟨k, rfl⟩ := hf x
  exact disjoint_left.mp hdisj (mem_smallImage_iff.mp hx₁ k rfl) (mem_smallImage_iff.mp hx₂ k rfl)

private lemma isSigmaDisjointFamily_image_of_disjoint {α β : Type*} {Φ : Set α → Set β}
    (hdisj : ∀ ⦃U₁ U₂ : Set α⦄, Disjoint U₁ U₂ → Disjoint (Φ U₁) (Φ U₂)) {P : Set (Set α)}
    (hP : P.IsSigmaDisjointFamily) :
    (Φ '' P).IsSigmaDisjointFamily := by
  obtain ⟨F, rfl, hF⟩ := isSigmaDisjointFamily_iff.mp hP
  refine isSigmaDisjointFamily_iff.mpr
    ⟨fun n ↦ Φ '' F n, image_iUnion, fun n V₁ hV₁ V₂ hV₂ hne ↦ ?_⟩
  rcases hV₁ with ⟨U₁, hU₁, rfl⟩
  rcases hV₂ with ⟨U₂, hU₂, rfl⟩
  exact hdisj (hF n hU₁ hU₂ fun h ↦ hne (congrArg Φ h))

end SmallImage

section IrreducibleMaps

open Set Function

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]

/-- A map $f : K \to X$ between topological spaces is an *irreducible continuous surjection* if $f$
is continuous, surjective, and no proper closed subset $F \subsetneq K$ satisfies $f(F) = X$. -/
def IsIrreducibleMap (f : K → X) : Prop :=
  Continuous f ∧ Surjective f ∧ ∀ F : Set K, IsClosed F → f '' F = Set.univ → F = Set.univ

/-- Unfolding characterization of `TopologicalSpace.IsIrreducibleMap`. -/
@[simp, grind =]
theorem isIrreducibleMap_iff {f : K → X} :
    IsIrreducibleMap f ↔
      Continuous f ∧ Surjective f ∧
        ∀ F : Set K, IsClosed F → f '' F = Set.univ → F = Set.univ :=
  Iff.rfl

/-- Every irreducible continuous surjection is continuous. -/
lemma IsIrreducibleMap.continuous {f : K → X} (hf : IsIrreducibleMap f) : Continuous f :=
  hf.1

/-- Every irreducible continuous surjection is surjective. -/
lemma IsIrreducibleMap.surjective {f : K → X} (hf : IsIrreducibleMap f) : Surjective f :=
  hf.2.1

/-- If $f : K \to X$ is an irreducible continuous surjection and $F \subseteq K$ is closed with
$f(F) = X$, then $F = K$. -/
lemma IsIrreducibleMap.eq_univ_of_isClosed_of_image_eq_univ {f : K → X} (hf : IsIrreducibleMap f)
    {F : Set K} (hF : IsClosed F) (him : f '' F = Set.univ) : F = Set.univ :=
  hf.2.2 F hF him

/-- Every homeomorphism $e : K \simeq_t X$ between topological spaces is an irreducible continuous
surjection. -/
theorem _root_.Homeomorph.isIrreducibleMap (e : K ≃ₜ X) : IsIrreducibleMap e := by
  refine ⟨e.continuous, e.surjective, fun F _ him ↦ ?_⟩
  rw [← e.injective.preimage_image F, him, preimage_univ]

/-- The identity map on any topological space $X$ is an irreducible continuous surjection. -/
theorem isIrreducibleMap_id :
    IsIrreducibleMap (id : X → X) :=
  (Homeomorph.refl X).isIrreducibleMap

/-- Canonical gluing map from $[0, 1] \sqcup [1, 2]$ onto $[0, 2]$ sending each summand point to
its underlying real coordinate. -/
def gluedIntervalMap : Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (1 : ℝ) 2 → Set.Icc (0 : ℝ) 2
  | Sum.inl x => ⟨x.val, Set.mem_Icc.mpr ⟨x.property.1, x.property.2.trans (by norm_num)⟩⟩
  | Sum.inr y => ⟨y.val, Set.mem_Icc.mpr ⟨(by norm_num : (0 : ℝ) ≤
      1).trans y.property.1, y.property.2⟩⟩

/-- Definitional unfolding of `TopologicalSpace.gluedIntervalMap`. -/
lemma gluedIntervalMap_def (p : Set.Icc (0 : ℝ) 1 ⊕ Set.Icc (1 : ℝ) 2) :
    gluedIntervalMap p =
      match p with
      | Sum.inl x => ⟨x.val, Set.mem_Icc.mpr ⟨x.property.1, x.property.2.trans (by norm_num)⟩⟩
      | Sum.inr y => ⟨y.val, Set.mem_Icc.mpr ⟨(by norm_num : (0 : ℝ) ≤
          1).trans y.property.1, y.property.2⟩⟩ :=
  rfl

/-- Coordinate evaluation of `TopologicalSpace.gluedIntervalMap` on the left summand $[0, 1]$. -/
@[simp, grind =]
lemma gluedIntervalMap_inl_val (x : Set.Icc (0 : ℝ) 1) :
    (gluedIntervalMap (Sum.inl x)).val = x.val :=
  rfl

/-- Coordinate evaluation of `TopologicalSpace.gluedIntervalMap` on the right summand $[1, 2]$. -/
@[simp, grind =]
lemma gluedIntervalMap_inr_val (y : Set.Icc (1 : ℝ) 2) :
    (gluedIntervalMap (Sum.inr y)).val = y.val :=
  rfl

/-- The glued interval map $[0, 1] \sqcup [1, 2] \to [0, 2]$ is not injective, since both copies of
$1$ map to $1 \in [0, 2]$. -/
theorem not_injective_gluedIntervalMap : ¬ Function.Injective gluedIntervalMap := by
  intro hinj
  have heq :
      gluedIntervalMap (Sum.inl ⟨1, Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩⟩) =
        gluedIntervalMap (Sum.inr ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩) := by
    ext
    simp
  exact Sum.inl_ne_inr (hinj heq)

/-- Non-vacuity witness for `TopologicalSpace.IsIrreducibleMap`: `TopologicalSpace.gluedIntervalMap`
is a non-injective irreducible continuous surjection from a compact space onto a Hausdorff
space. -/
theorem isIrreducibleMap_gluedIntervalMap : IsIrreducibleMap gluedIntervalMap := by
  refine ⟨continuous_sum_dom.mpr ⟨Continuous.subtype_mk continuous_subtypeVal _,
    Continuous.subtype_mk continuous_subtypeVal _⟩, ?_, fun F hF him ↦ ?_⟩
  · rintro ⟨z, hz⟩
    rcases le_or_gt z 1 with hz1 | hz1
    · exact ⟨Sum.inl ⟨z, Set.mem_Icc.mpr ⟨hz.1, hz1⟩⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨z, Set.mem_Icc.mpr ⟨hz1.le, hz.2⟩⟩, Subtype.ext rfl⟩
  · have hpre_inl : {u : Set.Icc (0 : ℝ) 1 | u.val < 1} ⊆ Sum.inl ⁻¹' F := fun u hu ↦ by
      obtain ⟨v | v, hwF, hwu⟩ := him.symm ▸ mem_univ (gluedIntervalMap (Sum.inl u))
      · exact Subtype.ext (by simpa using congrArg Subtype.val hwu) ▸ hwF
      · exact absurd ((by simpa using congrArg Subtype.val hwu : v.val =
          u.val) ▸ v.property.1) hu.not_ge
    have hpre_inr : {v : Set.Icc (1 : ℝ) 2 | 1 < v.val} ⊆ Sum.inr ⁻¹' F := fun v hv ↦ by
      obtain ⟨u | u, hwF, hwv⟩ := him.symm ▸ mem_univ (gluedIntervalMap (Sum.inr v))
      · exact absurd ((by simpa using congrArg Subtype.val hwv : u.val =
          v.val) ▸ u.property.2) hv.not_ge
      · exact Subtype.ext (by simpa using congrArg Subtype.val hwv) ▸ hwF
    ext (u | v)
    · refine ⟨fun _ ↦ trivial, fun _ ↦ (hF.preimage continuous_inl).closure_subset ?_⟩
      rcases lt_or_eq_of_le u.property.2 with hu | hu
      · exact subset_closure (hpre_inl hu)
      · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
        have hw : max 0 (1 - ε / 2) ≤ 1 := max_le (by norm_num) (by linarith)
        refine ⟨⟨max 0 (1 - ε / 2), Set.mem_Icc.mpr ⟨le_max_left _ _, hw⟩⟩,
          hpre_inl (max_lt (by norm_num : (0 : ℝ) < 1) (by linarith)), ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hu]
        exact abs_lt.mpr ⟨by linarith, by linarith [le_max_right (0 : ℝ) (1 - ε / 2)]⟩
    · refine ⟨fun _ ↦ trivial, fun _ ↦ (hF.preimage continuous_inr).closure_subset ?_⟩
      rcases lt_or_eq_of_le v.property.1 with hv | hv
      · exact subset_closure (hpre_inr hv)
      · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
        have hw : 1 ≤ min 2 (1 + ε / 2) := le_min (by norm_num) (by linarith)
        refine ⟨⟨min 2 (1 + ε / 2), Set.mem_Icc.mpr ⟨hw, min_le_left _ _⟩⟩,
          hpre_inr (lt_min (by norm_num : (1 : ℝ) < 2) (by linarith)), ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, ← hv]
        exact abs_lt.mpr ⟨by linarith [min_le_right (2 : ℝ) (1 + ε / 2)], by linarith⟩

/-- Non-tautology witness for `TopologicalSpace.IsIrreducibleMap` on $[0, 1]$: the constant map to
$0$ is not surjective and therefore not an irreducible continuous surjection. -/
theorem not_isIrreducibleMap_const_Icc :
    ¬ IsIrreducibleMap
      (Function.const (Set.Icc (0 : ℝ) 1)
        (⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1)) :=
  fun hf ↦ by
    obtain ⟨_, hx⟩ := hf.surjective ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩⟩
    exact zero_ne_one (congrArg Subtype.val hx)

/-- Non-tautology witness for `TopologicalSpace.IsIrreducibleMap` among continuous surjections: the
first projection $[0, 1] \times [0, 1] \to [0, 1]$ is not irreducible. -/
theorem not_isIrreducibleMap_fst_Icc :
    ¬ IsIrreducibleMap (Prod.fst : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) := by
  intro hf
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩⟩
  let F : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    Set.univ ×ˢ ({p0} : Set (Set.Icc (0 : ℝ) 1))
  have hF_closed : IsClosed F := isClosed_univ.prod isClosed_singleton
  have him : Prod.fst '' F = Set.univ := by
    ext x
    simp [F]
  have heq : F = Set.univ := hf.eq_univ_of_isClosed_of_image_eq_univ hF_closed him
  have hmem : (p0, p1) ∈ F := heq.symm ▸ mem_univ (p0, p1)
  have hp : p1 = p0 := by simpa [F] using hmem
  exact one_ne_zero (congrArg Subtype.val hp)

/-- If $f : K \to X$ is a closed map and $U \subseteq K$ is open, then $f^\#(U)$ is open in
$X$. -/
lemma _root_.IsClosedMap.isOpen_smallImage {f : K → X} (hf : IsClosedMap f) {U : Set K}
    (hU : IsOpen U) :
    IsOpen (smallImage f U) :=
  (hf Uᶜ hU.isClosed_compl).isOpen_compl

/-- If $f : K \to X$ is an irreducible map from a compact space $K$ onto a Hausdorff space $X$,
then $f^\#(U)$ is open in $X$ for every open set $U \subseteq K$. -/
lemma IsIrreducibleMap.isOpen_smallImage [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) {U : Set K} (hU : IsOpen U) :
    IsOpen (smallImage f U) :=
  hf.continuous.isClosedMap.isOpen_smallImage hU

/-- If $f : K \to X$ is an irreducible map and $U \subseteq K$ is a nonempty open set, then
$f^\#(U)$ is nonempty. -/
lemma IsIrreducibleMap.nonempty_smallImage {f : K → X} (hf : IsIrreducibleMap f) {U : Set K}
    (hU : IsOpen U) (hne : U.Nonempty) :
    (smallImage f U).Nonempty := by
  rw [smallImage_def, nonempty_compl]
  intro him
  have hUc : Uᶜ = Set.univ := hf.eq_univ_of_isClosed_of_image_eq_univ hU.isClosed_compl him
  exact hne.ne_empty (compl_univ_iff.mp hUc)

/-- If $f : K \to X$ is an irreducible map from a compact space $K$ onto a Hausdorff space $X$,
then `TopologicalSpace.smallImage` maps any cellular family in $K$ to a cellular family in $X$. -/
theorem IsIrreducibleMap.isCellularFamily_smallImage [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) {C : Set (Set K)} (hC : IsCellularFamily C) :
    IsCellularFamily ((smallImage f) '' C) := by
  refine isCellularFamily_iff.mpr ⟨fun V hV ↦ ?_, fun V₁ hV₁ V₂ hV₂ hne ↦ ?_⟩
  · rcases hV with ⟨U, hU, rfl⟩
    exact ⟨hf.isOpen_smallImage (hC.isOpen hU),
      hf.nonempty_smallImage (hC.isOpen hU) (hC.nonempty hU)⟩
  · rcases hV₁ with ⟨U₁, hU₁, rfl⟩
    rcases hV₂ with ⟨U₂, hU₂, rfl⟩
    exact disjoint_smallImage_of_surjective hf.surjective
      (hC.pairwiseDisjoint hU₁ hU₂ fun h ↦ hne (congrArg (smallImage f) h))

/-- If $f : K \to X$ is an irreducible map from a compact space $K$ onto a Hausdorff space $X$,
then `TopologicalSpace.smallImage` maps any $\pi$-base of $K$ to a $\pi$-base of $X$. -/
theorem IsIrreducibleMap.isPiBase_smallImage [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) {P : Set (Set K)} (hP : IsPiBase P) :
    IsPiBase ((smallImage f) '' P) := by
  refine isPiBase_iff.mpr ⟨fun V hV ↦ ?_, fun W hWopen hWne ↦ ?_⟩
  · rcases hV with ⟨U, hU, rfl⟩
    exact ⟨hf.isOpen_smallImage (hP.isOpen hU),
      hf.nonempty_smallImage (hP.isOpen hU) (hP.nonempty hU)⟩
  · obtain ⟨U, hUP, hUW⟩ :=
      hP.exists_subset (hWopen.preimage hf.continuous) (hWne.preimage hf.surjective)
    refine ⟨smallImage f U, mem_image_of_mem _ hUP, fun x hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hf.surjective x
    exact hUW (mem_smallImage_iff.mp hx k rfl)

/-- If $f : K \to X$ is an irreducible map from a compact space $K$ onto a Hausdorff space $X$,
then preimage under $f$ maps any $\pi$-base of $X$ to a $\pi$-base of $K$. -/
theorem IsIrreducibleMap.isPiBase_preimage [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) {Q : Set (Set X)} (hQ : IsPiBase Q) :
    IsPiBase ((Set.preimage f) '' Q) := by
  refine isPiBase_iff.mpr ⟨fun U hU ↦ ?_, fun W hWopen hWne ↦ ?_⟩
  · rcases hU with ⟨V, hV, rfl⟩
    exact ⟨(hQ.isOpen hV).preimage hf.continuous, (hQ.nonempty hV).preimage hf.surjective⟩
  · obtain ⟨V, hVQ, hVW⟩ :=
      hQ.exists_subset (hf.isOpen_smallImage hWopen) (hf.nonempty_smallImage hWopen hWne)
    exact ⟨f ⁻¹' V, mem_image_of_mem _ hVQ,
      (preimage_mono hVW).trans (preimage_smallImage_subset f W)⟩

/-- If $f : K \to X$ is an irreducible map from a compact space $K$ onto a Hausdorff space $X$,
then $K$ has a $\sigma$-disjoint $\pi$-base if and only if $X$ has a $\sigma$-disjoint
$\pi$-base. -/
theorem IsIrreducibleMap.hasSigmaDisjointPiBase_iff [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) :
    HasSigmaDisjointPiBase K ↔ HasSigmaDisjointPiBase X := by
  simp only [TopologicalSpace.hasSigmaDisjointPiBase_iff, isSigmaDisjointPiBase_iff]
  exact ⟨fun ⟨P, hPpi, hPsd⟩ ↦ ⟨(smallImage f) '' P, hf.isPiBase_smallImage hPpi,
      isSigmaDisjointFamily_image_of_disjoint
        (fun _ _ ↦ disjoint_smallImage_of_surjective hf.surjective) hPsd⟩,
    fun ⟨Q, hQpi, hQsd⟩ ↦ ⟨(Set.preimage f) '' Q, hf.isPiBase_preimage hQpi,
      isSigmaDisjointFamily_image_of_disjoint (fun _ _ h ↦ h.preimage f) hQsd⟩⟩

/-- The Cartesian product `Prod.map f g` of two irreducible continuous surjections is an
irreducible continuous surjection. -/
theorem IsIrreducibleMap.prodMap {K₁ K₂ X₁ X₂ : Type*} [TopologicalSpace K₁] [TopologicalSpace K₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] {f : K₁ → X₁} {g : K₂ → X₂}
    (hf : IsIrreducibleMap f) (hg : IsIrreducibleMap g) :
    IsIrreducibleMap (Prod.map f g) := by
  refine ⟨hf.continuous.prodMap hg.continuous, hf.surjective.prodMap hg.surjective,
    fun F hF him ↦ ?_⟩
  rw [← compl_empty_iff]
  by_contra hne
  obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.mp hne
  obtain ⟨U₁, U₂, hU₁open, hU₂open, hp₁, hp₂, hsub⟩ :=
    isOpen_prod_iff.mp hF.isOpen_compl p.1 p.2 hp
  obtain ⟨x₁, hx₁⟩ := hf.nonempty_smallImage hU₁open ⟨p.1, hp₁⟩
  obtain ⟨x₂, hx₂⟩ := hg.nonempty_smallImage hU₂open ⟨p.2, hp₂⟩
  have hmem : (x₁, x₂) ∈ Prod.map f g '' F := him.symm ▸ mem_univ (x₁, x₂)
  rcases hmem with ⟨⟨k₁, k₂⟩, hkF, hfk⟩
  have hkU₁ : k₁ ∈ U₁ := mem_smallImage_iff.mp hx₁ k₁ (congrArg Prod.fst hfk)
  have hkU₂ : k₂ ∈ U₂ := mem_smallImage_iff.mp hx₂ k₂ (congrArg Prod.snd hfk)
  exact hsub ⟨hkU₁, hkU₂⟩ hkF

/-- For any indexed family $(f_i : K_i \to X_i)_{i \in \iota}$ of irreducible continuous
surjections, the dependent product map `Pi.map f` is an irreducible continuous surjection. -/
theorem isIrreducibleMap_piMap {ι : Type*} {K X : ι → Type*} [∀ i, TopologicalSpace (K i)]
    [∀ i, TopologicalSpace (X i)] {f : ∀ i, K i → X i} (hf : ∀ i, IsIrreducibleMap (f i)) :
    IsIrreducibleMap (Pi.map f) := by
  classical
  refine ⟨continuous_pi fun i ↦ (hf i).continuous.comp (continuous_apply i),
    fun x ↦ ⟨fun i ↦ ((hf i).surjective (x i)).choose,
      funext fun i ↦ ((hf i).surjective (x i)).choose_spec⟩,
    fun F hF him ↦ ?_⟩
  rw [← compl_empty_iff]
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := ne_empty_iff_nonempty.mp hne
  obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hF.isOpen_compl g₀ hg₀
  have hUne : ∀ i : ι, (if i ∈ I then U i else Set.univ).Nonempty := fun i ↦ by
    split_ifs with hi
    · exact ⟨g₀ i, (hU i hi).2⟩
    · exact ⟨g₀ i, trivial⟩
  have hUopen : ∀ i : ι, IsOpen (if i ∈ I then U i else Set.univ) := fun i ↦ by
    split_ifs with hi
    · exact (hU i hi).1
    · exact isOpen_univ
  choose x hx using fun i : ι ↦ (hf i).nonempty_smallImage (hUopen i) (hUne i)
  have hmem : x ∈ Pi.map f '' F := him.symm ▸ mem_univ x
  rcases hmem with ⟨g, hgF, hfg⟩
  have hgI : g ∈ Set.pi (↑I) U := fun i hi ↦ by
    have hxi := hx i
    have hi' : i ∈ I := Finset.mem_coe.mp hi
    simp only [hi', ↓reduceIte] at hxi
    exact mem_smallImage_iff.mp hxi (g i) (congrFun hfg i)
  exact hsub hgI hgF

/-- For any index type $\iota$, the coordinatewise power map `fun g i ↦ f (g i)` of an irreducible
continuous surjection $f : K \to X$ is an irreducible continuous surjection. -/
theorem IsIrreducibleMap.piMap {ι : Type*} {f : K → X} (hf : IsIrreducibleMap f) :
    IsIrreducibleMap (fun (g : ι → K) (i : ι) ↦ f (g i)) :=
  isIrreducibleMap_piMap fun _ ↦ hf

/-- Any continuous surjection $f : K \to X$ from a compact perfectly normal space $K$ onto a
Hausdorff space $X$ transfers `PerfectlyNormalSpace` to $X$. -/
theorem perfectlyNormalSpace_of_continuous_surjective [CompactSpace K] [PerfectlyNormalSpace K]
    [T2Space X] {f : K → X} (hf_cont : Continuous f) (hf_surj : Surjective f) :
    PerfectlyNormalSpace X := by
  have : CompactSpace X := hf_surj.compactSpace hf_cont
  have hf_closed : IsClosedMap f := hf_cont.isClosedMap
  refine ⟨fun A hA ↦ ?_⟩
  obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp (hA.preimage hf_cont).isGδ
  rw [isGδ_iff_eq_iInter_nat]
  refine ⟨fun n ↦ smallImage f (U n), fun n ↦ hf_closed.isOpen_smallImage (hUopen n), ?_⟩
  ext x
  refine ⟨fun hx ↦ mem_iInter.mpr fun n ↦ mem_smallImage_iff.mpr fun k hfk ↦ ?_, fun hx ↦ ?_⟩
  · have hk : k ∈ f ⁻¹' A := mem_preimage.mpr (hfk.symm ▸ hx)
    rw [hUeq, mem_iInter] at hk
    exact hk n
  · obtain ⟨k, rfl⟩ := hf_surj x
    have hk : k ∈ ⋂ n : ℕ, U n :=
      mem_iInter.mpr fun n ↦ mem_smallImage_iff.mp (mem_iInter.mp hx n) k rfl
    rwa [← hUeq, mem_preimage] at hk

/-- Any irreducible continuous surjection $f : K \to X$ from a compact perfectly normal space $K$
onto a Hausdorff space $X$ transfers `PerfectlyNormalSpace` to $X$. -/
theorem IsIrreducibleMap.perfectlyNormalSpace [CompactSpace K] [PerfectlyNormalSpace K] [T2Space X]
    {f : K → X} (hf : IsIrreducibleMap f) :
    PerfectlyNormalSpace X :=
  perfectlyNormalSpace_of_continuous_surjective hf.continuous hf.surjective

end IrreducibleMaps

section IrreducibleMapCardinalInvariants

open Set Cardinal Function

universe u

variable {K X : Type u} [TopologicalSpace K] [TopologicalSpace X]

/-- On any cellular family $\mathcal{C}$ in $K$, `TopologicalSpace.smallImage` along an irreducible
continuous surjection $f : K \to X$ is injective and preserves cardinality. -/
theorem IsIrreducibleMap.card_smallImage_eq_of_isCellularFamily {f : K → X}
    (hf : IsIrreducibleMap f) {C : Set (Set K)} (hC : IsCellularFamily C) :
    #((smallImage f) '' C) = #C := by
  refine Cardinal.mk_image_eq_of_injOn _ _ fun U₁ hU₁ U₂ hU₂ heq ↦ ?_
  by_contra hne
  have hdisj : Disjoint (smallImage f U₁) (smallImage f U₂) :=
    disjoint_smallImage_of_surjective hf.surjective (hC.pairwiseDisjoint hU₁ hU₂ hne)
  rw [heq, disjoint_self] at hdisj
  exact (hf.nonempty_smallImage (hC.isOpen hU₂) (hC.nonempty hU₂)).ne_empty hdisj

/-- An irreducible continuous surjection $f : K \to X$ from a compact space $K$ onto a Hausdorff
space $X$ in the same universe preserves cellularity: $c(K) = c(X)$. -/
theorem IsIrreducibleMap.cellularity_eq [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) :
    cellularity K = cellularity X := by
  refine le_antisymm ?_ (cellularity_le_of_continuous_surjective hf.continuous hf.surjective)
  rw [cellularity_def K]
  refine csSup_le (nonempty_cellularity_set K) ?_
  rintro κ ⟨C, hC, rfl⟩
  exact hf.card_smallImage_eq_of_isCellularFamily hC ▸
    card_le_cellularity_of_isCellularFamily (hf.isCellularFamily_smallImage hC)

/-- An irreducible continuous surjection $f : K \to X$ from a compact space $K$ onto a Hausdorff
space $X$ in the same universe preserves $\hat{c}$: $\hat{c}(K) = \hat{c}(X)$. -/
theorem IsIrreducibleMap.cellularityHat_eq [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) :
    cellularityHat K = cellularityHat X := by
  refine le_antisymm ?_ (cellularityHat_le_of_continuous_surjective hf.continuous hf.surjective)
  rw [cellularityHat_def K, cellularityHat_def X]
  refine le_csInf (nonempty_cellularityHat_set X) fun κ hno ↦
    csInf_le (bddBelow_cellularityHat_set K) ?_
  rintro ⟨C, hC, rfl⟩
  exact hno ⟨(smallImage f) '' C, hf.isCellularFamily_smallImage hC,
    hf.card_smallImage_eq_of_isCellularFamily hC⟩

/-- An irreducible continuous surjection $f : K \to X$ from a compact space $K$ onto a Hausdorff
space $X$ in the same universe preserves $\pi$-weight: $\pi w(K) = \pi w(X)$. -/
theorem IsIrreducibleMap.piWeight_eq [CompactSpace K] [T2Space X] {f : K → X}
    (hf : IsIrreducibleMap f) :
    piWeight K = piWeight X := by
  refine le_antisymm ?_ ?_
  · rw [piWeight_def X]
    refine le_csInf (nonempty_piWeight_set X) ?_
    rintro κ ⟨Q, hQ, rfl⟩
    exact Cardinal.mk_image_eq hf.surjective.preimage_injective ▸
      piWeight_le_card_of_isPiBase (hf.isPiBase_preimage hQ)
  · rw [piWeight_def K]
    refine le_csInf (nonempty_piWeight_set K) ?_
    rintro κ ⟨P, hP, rfl⟩
    exact (piWeight_le_card_of_isPiBase (hf.isPiBase_smallImage hP)).trans Cardinal.mk_image_le

/-- Every compact perfectly normal topological space $K$ satisfies $c(K) \le \aleph_0$. -/
theorem cellularity_le_aleph0_of_compactSpace_perfectlyNormalSpace [CompactSpace K]
    [PerfectlyNormalSpace K] :
    cellularity K ≤ Cardinal.aleph0 := by
  rw [cellularity_def K]
  refine csSup_le (nonempty_cellularity_set K) ?_
  rintro κ ⟨C, hC, rfl⟩
  let W : Set K := ⋃₀ C
  have hWopen : IsOpen W := isOpen_sUnion fun U hU ↦ hC.isOpen hU
  obtain ⟨G, hGopen, hGeq⟩ := isGδ_iff_eq_iInter_nat.mp hWopen.isClosed_compl.isGδ
  let F : ℕ → Set K := fun n ↦ (G n)ᶜ
  have hFcomp : ∀ n : ℕ, IsCompact (F n) := fun n ↦ (hGopen n).isClosed_compl.isCompact
  have hWeq : W = ⋃ n : ℕ, F n := by
    rw [← compl_compl W, hGeq, compl_iInter]
  have hcov : ∀ n : ℕ, F n ⊆ ⋃ U : ↥C, U.val := fun n x hx ↦ by
    rcases mem_sUnion.mp (hWeq ▸ mem_iUnion.mpr ⟨n, hx⟩) with ⟨U, hUC, hxU⟩
    exact mem_iUnion.mpr ⟨⟨U, hUC⟩, hxU⟩
  choose S hS using fun n : ℕ ↦
    (hFcomp n).elim_finite_subcover (fun U : ↥C ↦ U.val) (fun U ↦ hC.isOpen U.property) (hcov n)
  have hsub : (Set.univ : Set ↥C) ⊆ ⋃ n : ℕ, (↑(S n) : Set ↥C) := by
    rintro ⟨U, hUC⟩ -
    obtain ⟨x, hxU⟩ := hC.nonempty hUC
    have hxW : x ∈ W := subset_sUnion_of_mem hUC hxU
    rw [hWeq, mem_iUnion] at hxW
    rcases hxW with ⟨n, hxFn⟩
    have hxS := hS n hxFn
    rw [mem_iUnion₂] at hxS
    rcases hxS with ⟨V, hVS, hxV⟩
    have hUV : U = V.val := by
      by_contra hne
      exact disjoint_left.mp (hC.pairwiseDisjoint hUC V.property hne) hxU hxV
    have hUV' : (⟨U, hUC⟩ : ↥C) = V := Subtype.ext hUV
    exact mem_iUnion.mpr ⟨n, hUV' ▸ hVS⟩
  have hC_cnt : (Set.univ : Set ↥C).Countable :=
    (countable_iUnion fun n ↦ (S n).countable_toSet).mono hsub
  have : Countable ↥C := countable_univ_iff.mp hC_cnt
  exact Cardinal.mk_le_aleph0

/-- Every compact perfectly normal topological space $K$ satisfies
`TopologicalSpace.HasSuslinProperty`. -/
theorem hasSuslinProperty_of_compactSpace_perfectlyNormalSpace [CompactSpace K]
    [PerfectlyNormalSpace K] :
    HasSuslinProperty K :=
  hasSuslinProperty_iff.mpr cellularity_le_aleph0_of_compactSpace_perfectlyNormalSpace

end IrreducibleMapCardinalInvariants

end TopologicalSpace
