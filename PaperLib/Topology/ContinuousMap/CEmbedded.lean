module

public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Separation.ZEmbedded
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Topology.Compactness.Pseudocompact
import PaperLib.Topology.Maps.ClosedCover
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.TietzeExtension

/-!
# $C$-Embedded and $C^*$-Embedded Subsets, Countable-Factor Product Factorization, and
# Closed Copies of $\mathbb{N}$

This module develops the topological theory of $C$-embedded subsets
(`TopologicalSpace.IsCEmbedded`), further API for $C^*$-embedded subsets
(`TopologicalSpace.IsCStarEmbedded`, defined in `PaperLib.Topology.Separation.ZEmbedded`),
closed copies of $\mathbb{N}$ (`TopologicalSpace.IsClosedCopyOfNat`), the Gleason--Mazur
countable-factor factorization theorem for continuous real-valued functions on arbitrary Cartesian
powers $\mathbb{R}^\kappa$, and structural theorems on closed copies of $\mathbb{N}$ in
realcompact and Tychonoff spaces:

- **Definitions and basic properties**: $C$-embedding (`TopologicalSpace.IsCEmbedded`) and closed
  copies of $\mathbb{N}$ (`TopologicalSpace.IsClosedCopyOfNat`), together with $[0, 1]$ and
  bounded-continuous characterizations of `TopologicalSpace.IsCStarEmbedded`, transitivity of
  $C$-embedding, embedding and homeomorphism invariance, Tietze extension on closed subsets of
  normal spaces, inheritance of pseudocompactness, Hewitt--Nachbin closed evaluation embedding into
  $\mathbb{R}^{C(X, \mathbb{R})}$, and closedness/$C$-embedding of $C^*$-embedded discrete
  subsets of metrizable spaces.
- **Gleason--Mazur countable-factor factorization**: every continuous map
  $f \in C(\mathbb{R}^\kappa, \mathbb{R})$ factors continuously through a countable coordinate
  subset $I \subseteq \kappa$.
- **Closed copies of $\mathbb{N}$ in realcompact and Tychonoff spaces**: every subset of a
  realcompact space with non-compact closure contains a closed $C$-embedded copy of $\mathbb{N}$;
  unions of closed copies of $\mathbb{N}$ preserve $C^*$-embedding and $C$-embedding under complete
  regularity; and concrete positive and negative witnesses on $\mathbb{R}$ via $\mathbb{N}$ and
  $\{(n + 1)^{-1} \mid n \in \mathbb{N}\}$.

## Main declarations

- `TopologicalSpace.IsCEmbedded`, `TopologicalSpace.isCEmbedded_def`,
  `TopologicalSpace.isCEmbedded_iff`, `TopologicalSpace.IsClosedCopyOfNat`,
  `TopologicalSpace.isClosedCopyOfNat_def`, `TopologicalSpace.isClosedCopyOfNat_iff`,
  `TopologicalSpace.isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite`: definitions and
  basic characterizations.
- `TopologicalSpace.IsCEmbedded.isCStarEmbedded`,
  `TopologicalSpace.isCStarEmbedded_iff_unitInterval`,
  `TopologicalSpace.isCStarEmbedded_iff_continuous_bounded`, `TopologicalSpace.IsCEmbedded.trans`,
  `TopologicalSpace.IsCEmbedded.image_of_isEmbedding`,
  `TopologicalSpace.IsCStarEmbedded.image_of_isEmbedding`,
  `TopologicalSpace.IsCEmbedded.of_image_of_isEmbedding`,
  `TopologicalSpace.IsCStarEmbedded.of_image_of_isEmbedding`,
  `Homeomorph.isCEmbedded_image_iff`, `Homeomorph.isClosedCopyOfNat_image_iff`,
  `IsClosed.isCEmbedded`, `TopologicalSpace.IsCEmbedded.isPseudocompact`,
  `TopologicalSpace.not_isCEmbedded_of_isPseudocompact_of_isClosedCopyOfNat`,
  `TopologicalSpace.isClosedEmbedding_eval_of_isRealcompactSpace`,
  `TopologicalSpace.isCEmbedded_range_eval_of_isRealcompactSpace`,
  `TopologicalSpace.IsCStarEmbedded.isClosed_of_discreteTopology_of_metrizableSpace`,
  `TopologicalSpace.IsCStarEmbedded.isCEmbedded_of_discreteTopology_of_metrizableSpace`,
  `TopologicalSpace.isCEmbedded_empty`, `TopologicalSpace.isCEmbedded_univ`: basic properties of
  $C$-embedding and $C^*$-embedding.
- `TopologicalSpace.exists_countable_factor_pi_real`: Gleason--Mazur countable-factor
  factorization theorem on arbitrary powers $\mathbb{R}^\kappa$.
- `TopologicalSpace.exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure`:
  existence of closed $C$-embedded copies of $\mathbb{N}$ inside subsets of realcompact spaces
  with non-compact closure.
- `TopologicalSpace.isCStarEmbedded_union_of_isCEmbedded_isCStarEmbedded`,
  `TopologicalSpace.isCEmbedded_union_of_isCEmbedded`: union theorems for closed copies of
  $\mathbb{N}$ in completely regular spaces.
- `TopologicalSpace.isCEmbedded_range_natCast_real`,
  `TopologicalSpace.isClosedCopyOfNat_range_natCast_real`,
  `TopologicalSpace.not_isCStarEmbedded_invSucc_real`,
  `TopologicalSpace.exists_isCEmbedded_and_not_isCStarEmbedded_real`: concrete positive and
  negative witnesses on $\mathbb{R}$.

## References

* Alan Dow, Jan van Mill, Klaas Pieter Hart, Hans Vermeer, *Some realcompact spaces*,
  arXiv:2211.16545 (2022) (source licensed under CC BY 4.0).
-/

open Filter Function Set Topology unitInterval
open scoped BoundedContinuousFunction

universe u v

@[expose] public section

namespace TopologicalSpace

/-! ### 1. Definitions: `IsCEmbedded`, `IsCStarEmbedded`, and `IsClosedCopyOfNat` -/

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is *$C$-embedded* in $X$ if every continuous real-valued function
$f \in C(A, \mathbb{R})$ extends to a continuous function $g \in C(X, \mathbb{R})$. -/
def IsCEmbedded (A : Set X) : Prop :=
  ∀ f : C(A, ℝ), ∃ g : C(X, ℝ), ∀ a : A, g a = f a

/-- Definitional unfolding of `TopologicalSpace.IsCEmbedded`. -/
lemma isCEmbedded_def (A : Set X) :
    IsCEmbedded A = ∀ f : C(A, ℝ), ∃ g : C(X, ℝ), ∀ a : A, g a = f a :=
  rfl

/-- Logical unfolding characterization for `TopologicalSpace.IsCEmbedded`. -/
theorem isCEmbedded_iff {A : Set X} :
    IsCEmbedded A ↔ ∀ f : C(A, ℝ), ∃ g : C(X, ℝ), ∀ a : A, g a = f a :=
  Iff.rfl

/-- A subset $A \subseteq X$ is a *closed copy of $\mathbb{N}$* in $X$ if $A$ is closed in $X$ and
the subspace $A$ is homeomorphic to $\mathbb{N}$. -/
def IsClosedCopyOfNat (A : Set X) : Prop :=
  IsClosed A ∧ Nonempty (A ≃ₜ ℕ)

/-- Definitional unfolding of `TopologicalSpace.IsClosedCopyOfNat`. -/
lemma isClosedCopyOfNat_def (A : Set X) :
    IsClosedCopyOfNat A = (IsClosed A ∧ Nonempty (A ≃ₜ ℕ)) :=
  rfl

/-- Logical unfolding characterization for `TopologicalSpace.IsClosedCopyOfNat`. -/
theorem isClosedCopyOfNat_iff {A : Set X} :
    IsClosedCopyOfNat A ↔ IsClosed A ∧ Nonempty (A ≃ₜ ℕ) :=
  Iff.rfl

/-- A subset $A \subseteq X$ is a closed copy of $\mathbb{N}$ in $X$ if and only if $A$ is closed
in $X$, discrete in the subspace topology, countable, and infinite. -/
theorem isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite {A : Set X} :
    IsClosedCopyOfNat A ↔ IsClosed A ∧ DiscreteTopology A ∧ A.Countable ∧ A.Infinite := by
  rw [isClosedCopyOfNat_iff]
  refine ⟨fun ⟨hclosed, ⟨e⟩⟩ ↦ ?_, fun ⟨hclosed, hdisc, hcnt, hinf⟩ ↦ ?_⟩
  · have hdisc : DiscreteTopology A := e.isEmbedding.discreteTopology
    have hcnt : Countable A := Countable.of_equiv ℕ e.symm.toEquiv
    have hinf : Infinite A := Infinite.of_injective e.symm e.symm.injective
    exact ⟨hclosed, hdisc, countable_coe_iff.mp hcnt, Set.infinite_coe_iff.mp hinf⟩
  · classical
    have : Countable A := hcnt.to_subtype
    have : Infinite A := hinf.to_subtype
    obtain ⟨d⟩ := nonempty_denumerable A
    let eNat : A ≃ ℕ := @Denumerable.eqv A d
    exact ⟨hclosed, ⟨Equiv.toHomeomorphOfDiscrete eNat⟩⟩

end Definitions

/-! ### 2. Basic properties of $C$-embedding and $C^*$-embedding -/

section BasicProperties

section Ambient

variable {X : Type*} [TopologicalSpace X]

/-- Every $C$-embedded subset $A \subseteq X$ is $C^*$-embedded in $X$. -/
theorem IsCEmbedded.isCStarEmbedded {A : Set X} (hA : IsCEmbedded A) : IsCStarEmbedded A := by
  intro f
  obtain ⟨g, hg⟩ := hA f.toContinuousMap
  rcases isEmpty_or_nonempty A with hne | ⟨⟨a₀⟩⟩
  · exact ⟨BoundedContinuousFunction.const X 0, DFunLike.ext _ _ fun a ↦ isEmptyElim a⟩
  · obtain ⟨C, hC⟩ := f.bounded
    let a : ℝ := f a₀ - C
    let b : ℝ := f a₀ + C
    have hab : a ≤ b := by
      have hC0 : 0 ≤ C := dist_self (f a₀) ▸ hC a₀ a₀
      linarith
    let clamped : C(X, ℝ) :=
      ⟨fun x ↦ max a (min b (g x)), continuous_const.max (continuous_const.min g.continuous)⟩
    have hclamped_mem : ∀ x : X, clamped x ∈ Set.Icc a b := fun x ↦
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    let G : X →ᵇ ℝ :=
      { toFun := clamped
        continuous_toFun := clamped.continuous
        map_bounded' := ⟨b - a, fun x y ↦ by
          rw [Real.dist_eq, abs_sub_le_iff]
          have hx := hclamped_mem x
          have hy := hclamped_mem y
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]⟩ }
    refine ⟨G, DFunLike.ext _ _ fun x ↦ ?_⟩
    have hdist : dist (f x) (f a₀) ≤ C := hC x a₀
    rw [Real.dist_eq, abs_sub_le_iff] at hdist
    have hfx_mem : f x ∈ Set.Icc a b := ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
    change max a (min b (g x)) = f x
    rw [hg x, f.coe_toContinuousMap, min_eq_right hfx_mem.2, max_eq_right hfx_mem.1]

/-- A subset $A \subseteq X$ is $C^*$-embedded in $X$ if and only if every continuous map
$f \in C(A, [0, 1])$ extends to a continuous map $g \in C(X, [0, 1])$. -/
theorem isCStarEmbedded_iff_unitInterval {A : Set X} :
    IsCStarEmbedded A ↔ ∀ f : C(A, unitInterval), ∃ g : C(X, unitInterval), ∀ a : A, g a = f a := by
  rw [isCStarEmbedded_iff]
  refine ⟨fun hA f ↦ ?_, fun h f ↦ ?_⟩
  · let fb : A →ᵇ ℝ :=
      { toFun := fun a ↦ (f a : ℝ)
        continuous_toFun := continuous_subtypeVal.comp f.continuous
        map_bounded' := ⟨1, fun x y ↦ Real.dist_le_of_mem_Icc_01 (f x).property (f y).property⟩ }
    obtain ⟨g, hg⟩ := hA fb
    refine ⟨⟨fun x ↦ Set.projIcc 0 1 zero_le_one (g x),
      continuous_projIcc.comp g.continuous⟩, fun a ↦ Subtype.ext ?_⟩
    change (Set.projIcc 0 1 zero_le_one (g a) : ℝ) = (f a : ℝ)
    have hga : g a = f a := DFunLike.congr_fun hg a
    rw [hga]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (f a).property)
  · rcases isEmpty_or_nonempty A with hne | ⟨⟨a₀⟩⟩
    · exact ⟨BoundedContinuousFunction.const X 0, DFunLike.ext _ _ fun a ↦ isEmptyElim a⟩
    · obtain ⟨C, hC⟩ := f.bounded
      let M : ℝ := max C 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
      have hf_bound : ∀ a : A, |f a - f a₀| ≤ M := fun a ↦ by
        rw [← Real.dist_eq]
        exact (hC a a₀).trans (le_max_left C 1)
      have hf01_mem : ∀ a : A, (f a - f a₀ + M) / (2 * M) ∈ unitInterval := fun a ↦ by
        have hab := abs_le.mp (hf_bound a)
        constructor
        · exact div_nonneg (by linarith [hab.1]) (by linarith)
        · rw [div_le_one (by linarith)]
          linarith [hab.2]
      let f01 : C(A, unitInterval) :=
        ⟨fun a ↦ ⟨(f a - f a₀ + M) / (2 * M), hf01_mem a⟩,
          Continuous.subtype_mk
            (((f.continuous.sub continuous_const).add continuous_const).div_const (2 * M))
            hf01_mem⟩
      obtain ⟨g01, hg01⟩ := h f01
      let g : X →ᵇ ℝ :=
        { toFun := fun x ↦ 2 * M * (g01 x : ℝ) - M + f a₀
          continuous_toFun :=
            ((continuous_const.mul (continuous_subtypeVal.comp g01.continuous)).sub
              continuous_const).add continuous_const
          map_bounded' := ⟨2 * M, fun x y ↦ by
            rw [Real.dist_eq]
            have hsub :
                (2 * M * (g01 x : ℝ) - M + f a₀) - (2 * M * (g01 y : ℝ) - M + f a₀) =
                  (2 * M) * ((g01 x : ℝ) - (g01 y : ℝ)) := by
              ring
            rw [hsub, abs_mul, abs_of_pos (by linarith : 0 < 2 * M)]
            have h01 : |(g01 x : ℝ) - (g01 y : ℝ)| ≤ 1 := by
              rw [← Real.dist_eq]
              exact Real.dist_le_of_mem_Icc_01 (g01 x).property (g01 y).property
            nlinarith⟩ }
      refine ⟨g, DFunLike.ext _ _ fun a ↦ ?_⟩
      change 2 * M * (g01 a : ℝ) - M + f a₀ = f a
      rw [hg01 a]
      change 2 * M * ((f a - f a₀ + M) / (2 * M)) - M + f a₀ = f a
      have h2M : 2 * M ≠ 0 := by linarith
      field_simp [h2M]
      ring

/-- A subset $A \subseteq X$ is $C^*$-embedded in $X$ if and only if every continuous map
$f \in C(A, \mathbb{R})$ with bounded range admits a continuous extension $g \in C(X, \mathbb{R})$
with bounded range. -/
theorem isCStarEmbedded_iff_continuous_bounded {A : Set X} :
    IsCStarEmbedded A ↔
      ∀ f : C(A, ℝ), Bornology.IsBounded (Set.range f) →
        ∃ g : C(X, ℝ), Bornology.IsBounded (Set.range g) ∧ ∀ a : A, g a = f a := by
  rw [isCStarEmbedded_iff]
  refine ⟨fun h f hf ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h ⟨f, Metric.isBounded_range_iff.mp hf⟩
    exact ⟨g.toContinuousMap, g.isBounded_range, fun a ↦ DFunLike.congr_fun hg a⟩
  · obtain ⟨g, hg_bdd, hg⟩ := h f.toContinuousMap f.isBounded_range
    exact ⟨⟨g, Metric.isBounded_range_iff.mp hg_bdd⟩, DFunLike.ext _ _ hg⟩

/-- Transitivity of $C$-embedding: if $A \subseteq B \subseteq X$, $A$ is $C$-embedded in $B$, and
$B$ is $C$-embedded in $X$, then $A$ is $C$-embedded in $X$. -/
theorem IsCEmbedded.trans {A B : Set X} (hAB : A ⊆ B)
    (hA_in_B : IsCEmbedded ((Subtype.val : B → X) ⁻¹' A)) (hB : IsCEmbedded B) :
    IsCEmbedded A := by
  intro f
  let e : A ≃ₜ ((Subtype.val : B → X) ⁻¹' A) :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange (f := (Subtype.val : B → X))
      (by simpa [Subtype.range_coe] using hAB)).symm
  obtain ⟨gB, hgB⟩ := hA_in_B (f.comp ⟨e.symm, e.symm.continuous⟩)
  obtain ⟨g, hg⟩ := hB gB
  refine ⟨g, fun a ↦ ?_⟩
  let aB := e a
  have ha_val : (aB.val : B).val = a.val :=
    (IsEmbedding.subtypeVal.homeomorphOfSubsetRange_apply_coe
      (f := (Subtype.val : B → X)) (by simpa [Subtype.range_coe] using hAB) aB).symm.trans
      (congrArg Subtype.val (e.symm_apply_apply a))
  exact (congrArg g ha_val.symm).trans
    ((hg aB.val).trans ((hgB aB).trans (congrArg f (e.symm_apply_apply a))))

/-- Closed subsets of normal spaces are $C$-embedded. -/
theorem _root_.IsClosed.isCEmbedded [NormalSpace X] {A : Set X} (hA : IsClosed A) :
    IsCEmbedded A := fun f ↦
  let ⟨g, hg⟩ := f.exists_restrict_eq hA
  ⟨g, fun a ↦ DFunLike.congr_fun hg a⟩

/-- A $C$-embedded subset of a pseudocompact space is pseudocompact. -/
theorem IsCEmbedded.isPseudocompact [IsPseudocompact X] {A : Set X} (hA : IsCEmbedded A) :
    IsPseudocompact A := by
  rw [isPseudocompact_iff]
  intro f
  obtain ⟨g, hg⟩ := hA f
  exact (IsPseudocompact.isBounded_range g).subset fun _ ⟨a, ha⟩ ↦ ⟨a.val, ha ▸ hg a⟩

/-- No closed copy of $\mathbb{N}$ in a pseudocompact space is $C$-embedded. -/
theorem not_isCEmbedded_of_isPseudocompact_of_isClosedCopyOfNat [IsPseudocompact X] {A : Set X}
    (hA : IsClosedCopyOfNat A) : ¬ IsCEmbedded A := fun hC ↦ by
  obtain ⟨_, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp hA
  have hpsA : IsPseudocompact A := hC.isPseudocompact
  have hfin : Finite ℕ :=
    isPseudocompact_iff_finite_of_discreteTopology.mp ((Homeomorph.isPseudocompact_iff e).mp hpsA)
  exact not_finite_iff_infinite.mpr inferInstance hfin

/-- The empty subset of any topological space is $C$-embedded. -/
theorem isCEmbedded_empty : IsCEmbedded (∅ : Set X) :=
  fun _ ↦ ⟨ContinuousMap.const X 0, fun a ↦ isEmptyElim a⟩

/-- The whole space `Set.univ` is $C$-embedded in $X$. -/
theorem isCEmbedded_univ : IsCEmbedded (Set.univ : Set X) := fun f ↦
  ⟨f.comp ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩, fun _ ↦ rfl⟩

/-- In a metrizable space $X$, every $C^*$-embedded discrete subset $A \subseteq X$ is closed. -/
theorem IsCStarEmbedded.isClosed_of_discreteTopology_of_metrizableSpace [MetrizableSpace X]
    {A : Set X} [DiscreteTopology A] (hA : IsCStarEmbedded A) : IsClosed A := by
  classical
  rw [← closure_subset_iff_isClosed]; intro x hx; by_contra hxA
  have hsub : x ∈ closure (A \ {x}) := by rwa [Set.sdiff_singleton_eq_self hxA]
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hsub
  have hu_inj_aux : ∀ n : ℕ, ∃ k ≥ n, u k ∉ Set.range (fun i : Fin n ↦ u i) := fun n ↦ by
    let S : Set X := Set.range (fun i : Fin n ↦ u i)
    have hxS : x ∉ S := by rintro ⟨i, rfl⟩; exact (hu_mem i).2 rfl
    have hSc : Sᶜ ∈ 𝓝 x :=
      (Set.finite_range (fun i : Fin n ↦ u i)).isClosed.isOpen_compl.mem_nhds hxS
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp hu_tend Sᶜ hSc
    exact ⟨max n N, le_max_left n N, hN (max n N) (le_max_right n N)⟩
  let idx : ℕ → ℕ := Nat.rec 0 fun n prev ↦
    Classical.choose (hu_inj_aux (max (n + 1) (prev + 1)))
  have hidx_strictMono : StrictMono idx := strictMono_nat_of_lt_succ fun n ↦ by
    have hge := (Classical.choose_spec (hu_inj_aux (max (n + 1) (idx n + 1)))).1
    exact lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self (idx n)) (le_max_right _ _)) hge
  let v : ℕ → X := u ∘ idx
  have hv_mem : ∀ n, v n ∈ A := fun n ↦ (hu_mem (idx n)).1
  have hv_inj : Function.Injective v := by
    suffices ∀ m n : ℕ, m < n → v m ≠ v n from fun m n hmn ↦ by
      rcases lt_trichotomy m n with h | rfl | h
      · exact False.elim (this m n h hmn)
      · rfl
      · exact False.elim (this n m h hmn.symm)
    intro m n hlt heq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.zero_lt_of_lt hlt).ne'
    have hnot := (Classical.choose_spec (hu_inj_aux (max (k + 1) (idx k + 1)))).2
    have hm_lt : idx m < max (k + 1) (idx k + 1) :=
      lt_of_le_of_lt (hidx_strictMono.monotone (Nat.lt_succ_iff.mp hlt))
        (lt_of_lt_of_le (Nat.lt_succ_self (idx k)) (le_max_right _ _))
    exact hnot ⟨⟨idx m, hm_lt⟩, heq⟩
  have hv_tend : Tendsto v atTop (𝓝 x) := hu_tend.comp hidx_strictMono.tendsto_atTop
  let f : A →ᵇ ℝ :=
    { toFun := fun a ↦ if ∃ n : ℕ, v (2 * n) = a.val then 0 else 1
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨1, fun a b ↦ by
        by_cases ha : ∃ n : ℕ, v (2 * n) = a.val <;>
          by_cases hb : ∃ n : ℕ, v (2 * n) = b.val <;> simp [ha, hb]⟩ }
  obtain ⟨g, hg⟩ := hA f
  have h0 : Tendsto (fun n ↦ g (v (2 * n))) atTop (𝓝 0) := by
    have hconst : (fun n : ℕ ↦ g (v (2 * n))) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      have hex : ∃ m : ℕ, v (2 * m) = v (2 * n) := ⟨n, rfl⟩
      simpa [f, hex] using DFunLike.congr_fun hg ⟨v (2 * n), hv_mem (2 * n)⟩
    rw [hconst]; exact tendsto_const_nhds
  have h1 : Tendsto (fun n ↦ g (v (2 * n + 1))) atTop (𝓝 1) := by
    have hconst : (fun n : ℕ ↦ g (v (2 * n + 1))) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
      have hnex : ¬ ∃ m : ℕ, v (2 * m) = v (2 * n + 1) := fun ⟨m, hm⟩ ↦ by
        have := hv_inj hm; omega
      simpa [f, hnex] using DFunLike.congr_fun hg ⟨v (2 * n + 1), hv_mem (2 * n + 1)⟩
    rw [hconst]; exact tendsto_const_nhds
  have hlim0 : Tendsto (fun n ↦ g (v (2 * n))) atTop (𝓝 (g x)) :=
    g.continuous.continuousAt.tendsto.comp (hv_tend.comp
      (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n zero_lt_two) tendsto_id))
  have hlim1 : Tendsto (fun n ↦ g (v (2 * n + 1))) atTop (𝓝 (g x)) :=
    g.continuous.continuousAt.tendsto.comp (hv_tend.comp
      (tendsto_atTop_mono (fun n ↦ le_trans (Nat.le_mul_of_pos_left n zero_lt_two)
        (Nat.le_succ (2 * n))) tendsto_id))
  exact zero_ne_one ((tendsto_nhds_unique h0 hlim0).trans (tendsto_nhds_unique hlim1 h1))

/-- In a metrizable space $X$, every $C^*$-embedded discrete subset $A \subseteq X$ is
$C$-embedded. -/
theorem IsCStarEmbedded.isCEmbedded_of_discreteTopology_of_metrizableSpace [MetrizableSpace X]
    {A : Set X} [DiscreteTopology A] (hA : IsCStarEmbedded A) : IsCEmbedded A :=
  (hA.isClosed_of_discreteTopology_of_metrizableSpace).isCEmbedded

end Ambient

section EmbeddingsAndHomeomorphisms

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pushforward of $C$-embedding along a topological embedding whose range is $C$-embedded. -/
theorem IsCEmbedded.image_of_isEmbedding {e : Y → X} (he : IsEmbedding e)
    (hRange : IsCEmbedded (Set.range e)) {A : Set Y} (hA : IsCEmbedded A) :
    IsCEmbedded (e '' A) := by
  intro f
  let eA : A ≃ₜ e '' A := he.homeomorphImage A
  obtain ⟨gY, hgY⟩ := hA (f.comp ⟨eA, eA.continuous⟩)
  let eR : Y ≃ₜ Set.range e := he.toHomeomorph
  obtain ⟨g, hg⟩ := hRange (gY.comp ⟨eR.symm, eR.symm.continuous⟩)
  refine ⟨g, fun ⟨_, y, hyA, hyx⟩ ↦ ?_⟩; subst hyx
  exact (hg (eR y)).trans ((congrArg gY (eR.symm_apply_apply y)).trans (hgY ⟨y, hyA⟩))

/-- Pushforward of $C^*$-embedding along a topological embedding whose range is $C^*$-embedded. -/
theorem IsCStarEmbedded.image_of_isEmbedding {e : Y → X} (he : IsEmbedding e)
    (hRange : IsCStarEmbedded (Set.range e)) {A : Set Y} (hA : IsCStarEmbedded A) :
    IsCStarEmbedded (e '' A) := by
  rw [isCStarEmbedded_iff] at hRange hA ⊢
  intro f
  let eA : A ≃ₜ e '' A := he.homeomorphImage A
  obtain ⟨gY, hgY⟩ := hA (f.compContinuous ⟨eA, eA.continuous⟩)
  let eR : Y ≃ₜ Set.range e := he.toHomeomorph
  obtain ⟨g, hg⟩ := hRange (gY.compContinuous ⟨eR.symm, eR.symm.continuous⟩)
  refine ⟨g, DFunLike.ext _ _ fun ⟨_, y, hyA, hyx⟩ ↦ ?_⟩; subst hyx
  exact (DFunLike.congr_fun hg (eR y)).trans
    ((congrArg gY (eR.symm_apply_apply y)).trans (DFunLike.congr_fun hgY ⟨y, hyA⟩))

/-- Reflection of $C$-embedding along any topological embedding. -/
theorem IsCEmbedded.of_image_of_isEmbedding {e : Y → X} (he : IsEmbedding e) {A : Set Y}
    (heA : IsCEmbedded (e '' A)) : IsCEmbedded A := by
  intro f
  let eA : A ≃ₜ e '' A := he.homeomorphImage A
  obtain ⟨g, hg⟩ := heA (f.comp ⟨eA.symm, eA.symm.continuous⟩)
  exact ⟨g.comp ⟨e, he.continuous⟩, fun a ↦ (hg (eA a)).trans (congrArg f (eA.symm_apply_apply a))⟩

/-- Reflection of $C^*$-embedding along any topological embedding. -/
theorem IsCStarEmbedded.of_image_of_isEmbedding {e : Y → X} (he : IsEmbedding e) {A : Set Y}
    (heA : IsCStarEmbedded (e '' A)) : IsCStarEmbedded A := by
  rw [isCStarEmbedded_iff] at heA ⊢
  intro f
  let eA : A ≃ₜ e '' A := he.homeomorphImage A
  obtain ⟨g, hg⟩ := heA (f.compContinuous ⟨eA.symm, eA.symm.continuous⟩)
  exact ⟨g.compContinuous ⟨e, he.continuous⟩, DFunLike.ext _ _ fun a ↦
    (DFunLike.congr_fun hg (eA a)).trans (congrArg f (eA.symm_apply_apply a))⟩

/-- Homeomorphisms preserve $C$-embedding of subsets. -/
theorem _root_.Homeomorph.isCEmbedded_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsCEmbedded (e '' A) ↔ IsCEmbedded A :=
  ⟨IsCEmbedded.of_image_of_isEmbedding e.isEmbedding, fun hA ↦
    IsCEmbedded.image_of_isEmbedding e.isEmbedding (by rw [e.range_coe]; exact isCEmbedded_univ) hA⟩

/-- Homeomorphisms preserve closed copies of $\mathbb{N}$. -/
theorem _root_.Homeomorph.isClosedCopyOfNat_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsClosedCopyOfNat (e '' A) ↔ IsClosedCopyOfNat A := by
  rw [isClosedCopyOfNat_iff, isClosedCopyOfNat_iff]
  exact ⟨fun ⟨hc, ⟨hnat⟩⟩ ↦
      ⟨e.isClosed_image.mp hc, ⟨(e.isEmbedding.homeomorphImage A).trans hnat⟩⟩,
    fun ⟨hc, ⟨hnat⟩⟩ ↦
      ⟨e.isClosed_image.mpr hc, ⟨(e.isEmbedding.homeomorphImage A).symm.trans hnat⟩⟩⟩

end EmbeddingsAndHomeomorphisms

section RealcompactEval

/-- Every realcompact space $X$ admits a closed topological embedding into
$\mathbb{R}^{C(X, \mathbb{R})}$ via the canonical evaluation map $x \mapsto (f \mapsto f(x))$. -/
theorem isClosedEmbedding_eval_of_isRealcompactSpace {X : Type u} [TopologicalSpace X]
    (hX : IsRealcompactSpace X) :
    IsClosedEmbedding (fun (x : X) (f : C(X, ℝ)) ↦ f x) := by
  have : T35Space X := hX.t35Space
  have hzero := (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mp hX
  let ι : Type u := C(X, ℝ)
  let f : X → (ι → ℝ) := fun x φ ↦ φ x
  have hf_cont : Continuous f := continuous_pi fun φ ↦ φ.continuous
  have hf_ind : IsInducing f := by
    rw [isInducing_iff_nhds]; intro x
    refine le_antisymm hf_cont.continuousAt.tendsto.le_comap (le_nhds_iff.mpr fun U hxU hUo ↦ ?_)
    obtain ⟨g, hgc, hgx, hgU⟩ := CompletelyRegularSpace.completely_regular_isOpen x U hUo hxU
    let φ : C(X, ℝ) := ⟨fun y ↦ (g y : ℝ), continuous_subtypeVal.comp hgc⟩
    refine mem_comap.mpr ⟨{z : ι → ℝ | z φ < 1},
      (isOpen_lt (continuous_apply φ) continuous_const).mem_nhds
        (by change (g x : ℝ) < 1; rw [hgx]; norm_num), fun y hyW ↦ ?_⟩
    by_contra hyU
    have hg1 : (g y : ℝ) = 1 := congrArg Subtype.val (hgU hyU)
    change (g y : ℝ) < 1 at hyW; rw [hg1] at hyW; exact lt_irrefl (1 : ℝ) hyW
  refine ⟨hf_ind.isEmbedding, ?_⟩
  rw [← closure_subset_iff_isClosed]; intro y hy; by_contra hy_not
  let K : C(X, ℝ) × ℕ → Set (StoneCech X) := fun q ↦
    closure (stoneCechUnit '' {x : X | |q.1 x - y q.1| ≤ (1 : ℝ) / ((q.2 : ℝ) + 1)})
  have h_inter : (⋂ q, K q).Nonempty := by
    by_contra h_ne
    have h_disj : Disjoint (Set.univ : Set (StoneCech X)) (⋂ q, K q) :=
      Set.disjoint_iff_inter_eq_empty.mpr
        (by rw [Set.univ_inter]; exact Set.not_nonempty_iff_eq_empty.mp h_ne)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed K
      (fun _ ↦ isClosed_closure) h_disj
    let U : Set (ι → ℝ) := ⋂ q ∈ F, {z : ι → ℝ | |z q.1 - y q.1| < (1 : ℝ) / ((q.2 : ℝ) + 1)}
    have hUo : IsOpen U := isOpen_biInter_finset fun q _ ↦
      isOpen_lt ((continuous_apply q.1).sub continuous_const).abs continuous_const
    have hyU : y ∈ U := Set.mem_iInter₂.mpr fun q _ ↦ by
      change |y q.1 - y q.1| < (1 : ℝ) / ((q.2 : ℝ) + 1); rw [sub_self, abs_zero]; positivity
    obtain ⟨_, ⟨hxU, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp hy U hUo hyU
    have hx_mem : stoneCechUnit x ∈ Set.univ ∩ ⋂ q ∈ F, K q :=
      ⟨trivial, Set.mem_iInter₂.mpr fun q hq ↦ by
        have hqx : |q.1 x - y q.1| < (1 : ℝ) / ((q.2 : ℝ) + 1) := Set.mem_iInter₂.mp hxU q hq
        exact subset_closure ⟨x, hqx.le, rfl⟩⟩
    exact Set.disjoint_left.mp hF hx_mem.1 hx_mem.2
  obtain ⟨p, hpK⟩ := h_inter
  by_cases hp_range : p ∈ Set.range (stoneCechUnit (α := X))
  · obtain ⟨x₀, rfl⟩ := hp_range
    refine hy_not ⟨x₀, funext fun φ ↦ ?_⟩
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let C : Set X := {x : X | |φ x - y φ| ≤ (1 : ℝ) / ((n : ℝ) + 1)}
    have hCc : IsClosed C := isClosed_le (φ.continuous.sub continuous_const).abs continuous_const
    have hx₀C : x₀ ∈ C := by
      by_contra hx₀_not
      obtain ⟨W, hWo, hW⟩ := isInducing_stoneCechUnit.isOpen_iff.mp hCc.isOpen_compl
      have hx₀W : stoneCechUnit x₀ ∈ W := by change x₀ ∈ stoneCechUnit ⁻¹' W; rw [hW]; exact hx₀_not
      obtain ⟨_, ⟨hqW, ⟨x, hxC, rfl⟩⟩⟩ :=
        mem_closure_iff.mp (Set.mem_iInter.mp hpK (φ, n)) W hWo hx₀W
      have h_not : x ∈ Cᶜ := hW ▸ (hqW : x ∈ stoneCechUnit ⁻¹' W)
      exact h_not hxC
    exact le_trans hx₀C (hn.le.trans (by simp))
  · obtain ⟨Z, hZ, hpZ, hdisj⟩ := hzero p hp_range
    obtain ⟨Φ, rfl⟩ := mem_zeroSets_iff_exists_preimage_singleton.mp hZ
    have hΦ_ne : ∀ x : X, Φ (stoneCechUnit x) ≠ 0 := fun x hx ↦
      disjoint_left.mp hdisj hx ⟨x, rfl⟩
    let ψ : C(X, ℝ) := ⟨fun x ↦ (Φ (stoneCechUnit x))⁻¹,
      (Φ.continuous.comp continuous_stoneCechUnit).inv₀ hΦ_ne⟩
    let M : ℝ := |y ψ| + 1
    have hM_pos : 0 < M := by positivity
    have h_bound : K (ψ, 0) ⊆ {q : StoneCech X | M⁻¹ ≤ |Φ q|} := by
      refine closure_minimal ?_ (isClosed_le continuous_const Φ.continuous.abs)
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq, Nat.cast_zero, zero_add, div_one] at hx
      have hψ_le : |ψ x| ≤ M := calc
        |ψ x| = |(ψ x - y ψ) + y ψ| := by ring_nf
        _ ≤ |ψ x - y ψ| + |y ψ| := abs_add_le _ _
        _ ≤ 1 + |y ψ| := add_le_add_left hx _
        _ = M := by ring
      change M⁻¹ ≤ |Φ (stoneCechUnit x)|
      rw [← inv_inv |Φ (stoneCechUnit x)|,
        inv_le_inv₀ hM_pos (inv_pos.mpr (abs_pos.mpr (hΦ_ne x)))]
      simpa [ψ, abs_inv] using hψ_le
    have hp_le : M⁻¹ ≤ |Φ p| := h_bound (Set.mem_iInter.mp hpK (ψ, 0))
    rw [show Φ p = 0 from hpZ, abs_zero] at hp_le
    exact (inv_pos.mpr hM_pos).not_ge hp_le

/-- The image of a realcompact space $X$ under the canonical evaluation embedding
$x \mapsto (f \mapsto f(x))$ is $C$-embedded in $\mathbb{R}^{C(X, \mathbb{R})}$. -/
theorem isCEmbedded_range_eval_of_isRealcompactSpace {X : Type u} [TopologicalSpace X]
    (hX : IsRealcompactSpace X) :
    IsCEmbedded (Set.range (fun (x : X) (f : C(X, ℝ)) ↦ f x)) := by
  intro φ
  let ev : X → (C(X, ℝ) → ℝ) := fun x f ↦ f x
  have hev : IsClosedEmbedding ev := isClosedEmbedding_eval_of_isRealcompactSpace hX
  let e : X ≃ₜ Set.range ev := hev.isEmbedding.toHomeomorph
  let f : C(X, ℝ) := φ.comp ⟨e, e.continuous⟩
  refine ⟨⟨fun z ↦ z f, continuous_apply f⟩, fun ⟨z, x, hx⟩ ↦ ?_⟩
  subst hx; rfl

end RealcompactEval

end BasicProperties

/-! ### 3. Gleason--Mazur countable-factor factorization on powers of $\mathbb{R}$ -/

end TopologicalSpace
end

namespace TopologicalSpace

section GleasonMazur

private structure GleasonStage (κ : Type*) (f : C(κ → ℝ, ℝ)) where
  coords : Set κ
  countable : coords.Countable

private lemma exists_pi_box_lt {κ : Type*} (f : C(κ → ℝ, ℝ)) (z : κ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : κ → ℝ, (∀ i ∈ F, |y i - z i| < δ) → |f y - f z| < ε := by
  classical
  have hopen : IsOpen {y : κ → ℝ | |f y - f z| < ε} :=
    isOpen_lt (f.continuous.sub continuous_const).abs continuous_const
  have hmem : z ∈ {y : κ → ℝ | |f y - f z| < ε} := by
    simp only [Set.mem_ofPred_eq, sub_self, abs_zero]
    exact hε
  obtain ⟨F, V, hV, hFV⟩ := isOpen_pi_iff.mp hopen z hmem
  have hV_ball : ∀ i ∈ F, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (z i) δ ⊆ V i := fun i hi ↦
    Metric.isOpen_iff.mp (hV i hi).1 (z i) (hV i hi).2
  choose δ hδ_pos hδ_sub using hV_ball
  by_cases hF : F.Nonempty
  · let δ₀ : ℝ := F.inf' hF fun i ↦ if hi : i ∈ F then δ i hi else 1
    have hδ₀_pos : 0 < δ₀ := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      simp only [hi, ↓reduceDIte]
      exact hδ_pos i hi
    refine ⟨F, δ₀, hδ₀_pos, fun y hy ↦ hFV fun i hi ↦ hδ_sub i hi ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hle : δ₀ ≤ δ i hi := by
      have h1 : δ₀ ≤ if hi' : i ∈ F then δ i hi' else 1 :=
        Finset.inf'_le (f := fun j ↦ if hj : j ∈ F then δ j hj else 1) hi
      split_ifs at h1 with hi'
      · exact h1
      · exact False.elim (hi' hi)
    exact (hy i hi).trans_le hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    refine ⟨∅, 1, zero_lt_one, fun y _ ↦ hFV fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩

private noncomputable def gleasonNext {κ : Type*} (f : C(κ → ℝ, ℝ)) (st : GleasonStage κ f) :
    GleasonStage κ f :=
  let : Countable st.coords := st.countable.to_subtype
  let : DecidablePred (· ∈ st.coords) := Classical.decPred _
  let D : Set (st.coords → ℝ) := Classical.choose (exists_countable_dense (st.coords → ℝ))
  let hD : D.Countable ∧ Dense D :=
    Classical.choose_spec (exists_countable_dense (st.coords → ℝ))
  let pad : (st.coords → ℝ) → (κ → ℝ) := fun d i ↦ if h : i ∈ st.coords then d ⟨i, h⟩ else 0
  let hbox : ∀ (d : D) (m : ℕ), ∃ F : Finset κ, ∃ δ : ℝ, 0 < δ ∧
      ∀ y : κ → ℝ, (∀ i ∈ F, |y i - pad d.val i| < δ) →
        |f y - f (pad d.val)| < (1 : ℝ) / 2 ^ m :=
    fun d m ↦ exists_pi_box_lt f (pad d.val) ((1 : ℝ) / 2 ^ m) (by positivity)
  let F : D → ℕ → Finset κ := fun d m ↦ Classical.choose (hbox d m)
  let : Countable D := hD.1.to_subtype
  { coords := st.coords ∪ ⋃ (d : D) (m : ℕ), (F d m : Set κ)
    countable := st.countable.union
      (Set.countable_iUnion fun d ↦ Set.countable_iUnion fun m ↦ (F d m).countable_toSet) }

private lemma gleasonStage_subset_gleasonNext {κ : Type*} (f : C(κ → ℝ, ℝ))
    (st : GleasonStage κ f) : st.coords ⊆ (gleasonNext f st).coords :=
  Set.subset_union_left

private lemma gleasonNext_spec {κ : Type*} (f : C(κ → ℝ, ℝ)) (st : GleasonStage κ f)
    {E : Finset κ} {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (x : κ → ℝ) :
    ∃ d : st.coords → ℝ,
      (∀ i ∈ E, ∀ hi : i ∈ st.coords, |d ⟨i, hi⟩ - x i| < δ) ∧
      ∃ F : Finset κ, (F : Set κ) ⊆ (gleasonNext f st).coords ∧
        ∃ η : ℝ, 0 < η ∧
          ∀ y : κ → ℝ,
            (∀ i ∈ F,
              |y i - (@dite _ (i ∈ st.coords) (Classical.propDecidable _)
                (fun h ↦ d ⟨i, h⟩) (fun _ ↦ 0))| < η) →
            |f y - f (fun i ↦ @dite _ (i ∈ st.coords) (Classical.propDecidable _)
              (fun h ↦ d ⟨i, h⟩) (fun _ ↦ 0))| < (1 : ℝ) / 2 ^ m := by
  classical
  have : Countable st.coords := st.countable.to_subtype
  let D : Set (st.coords → ℝ) := Classical.choose (exists_countable_dense (st.coords → ℝ))
  let hD : D.Countable ∧ Dense D :=
    Classical.choose_spec (exists_countable_dense (st.coords → ℝ))
  let pad : (st.coords → ℝ) → (κ → ℝ) := fun d i ↦ if h : i ∈ st.coords then d ⟨i, h⟩ else 0
  let xJ : st.coords → ℝ := fun i ↦ x i.val
  let U : Set (st.coords → ℝ) :=
    {u : st.coords → ℝ |
      ∀ i : κ, ∀ _ : i ∈ E, ∀ hiJ : i ∈ st.coords, |u ⟨i, hiJ⟩ - xJ ⟨i, hiJ⟩| < δ}
  have hUo : IsOpen U := by
    let Fsub : Finset st.coords := E.subtype (· ∈ st.coords)
    have hU_eq : U = ⋂ p ∈ Fsub, {u : st.coords → ℝ | |u p - xJ p| < δ} := by
      ext u
      simp only [U, Set.mem_ofPred_eq, Set.mem_iInter, Fsub, Finset.mem_subtype]
      exact ⟨fun h p hpE ↦ h p.val hpE p.property, fun h i hiE hiJ ↦ h ⟨i, hiJ⟩ hiE⟩
    rw [hU_eq]
    refine isOpen_biInter_finset fun p _ ↦ ?_
    exact isOpen_lt ((continuous_apply p).sub continuous_const).abs continuous_const
  have hxJU : xJ ∈ U := fun i _ hiJ ↦ by simpa [xJ] using hδ
  obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.mp (hD.2 xJ) U hUo hxJU
  have hbox : ∀ (d' : D) (m' : ℕ), ∃ F : Finset κ, ∃ η : ℝ, 0 < η ∧
      ∀ y : κ → ℝ, (∀ i ∈ F, |y i - pad d'.val i| < η) →
        |f y - f (pad d'.val)| < (1 : ℝ) / 2 ^ m' :=
    fun d' m' ↦ exists_pi_box_lt f (pad d'.val) ((1 : ℝ) / 2 ^ m') (by positivity)
  let dSub : D := ⟨d, hdD⟩
  let F : Finset κ := Classical.choose (hbox dSub m)
  have hFη := Classical.choose_spec (Classical.choose_spec (hbox dSub m))
  refine ⟨d, fun i hiE hiJ ↦ hdU i hiE hiJ, F, ?_,
    Classical.choose (Classical.choose_spec (hbox dSub m)), hFη.1, hFη.2⟩
  intro i hiF
  refine Set.mem_union_right _ ?_
  refine Set.mem_iUnion.mpr ⟨dSub, Set.mem_iUnion.mpr ⟨m, hiF⟩⟩

end GleasonMazur

end TopologicalSpace

@[expose] public section

namespace TopologicalSpace

section GleasonMazur

/-- **Gleason--Mazur factorization theorem**: every continuous real-valued function on an arbitrary
Cartesian power $\mathbb{R}^\kappa$ factors continuously through a countable subset $I \subseteq
\kappa$ of coordinates. -/
theorem exists_countable_factor_pi_real {κ : Type u} (f : C(κ → ℝ, ℝ)) :
    ∃ (S : Set κ), S.Countable ∧ ∃ (g : C(S → ℝ, ℝ)),
      ∀ x : κ → ℝ, f x = g (fun i ↦ x i.val) := by
  classical
  let st : ℕ → GleasonStage κ f :=
    Nat.rec ⟨∅, Set.countable_empty⟩ fun _ prev ↦ gleasonNext f prev
  have hst_mono : ∀ {m n : ℕ}, m ≤ n → (st m).coords ⊆ (st n).coords := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact ih.trans (gleasonStage_subset_gleasonNext f (st k))
  let J : Set κ := ⋃ n : ℕ, (st n).coords
  have hJ_cnt : J.Countable := Set.countable_iUnion fun n ↦ (st n).countable
  have hagree : ∀ x y : κ → ℝ, (∀ i ∈ J, x i = y i) → f x = f y := by
    intro x y hxy
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℝ) / 2 ^ m < ε / 6 := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 6))
        (by norm_num : (1 : ℝ) / 2 < 1)
      refine ⟨m, ?_⟩
      simpa [one_div, inv_pow] using hm
    obtain ⟨Fx, δx, hδx_pos, hδx⟩ := exists_pi_box_lt f x (ε / 3) (by positivity)
    obtain ⟨Fy, δy, hδy_pos, hδy⟩ := exists_pi_box_lt f y (ε / 3) (by positivity)
    let E : Finset κ := Fx ∪ Fy
    let δ : ℝ := min δx δy
    have hδ_pos : 0 < δ := lt_min hδx_pos hδy_pos
    have hex_n : ∃ n : ℕ, ∀ i ∈ E, i ∈ J → i ∈ (st n).coords := by
      let EJ : Finset κ := E.filter (· ∈ J)
      have hchoose' : ∀ i ∈ EJ, ∃ n : ℕ, i ∈ (st n).coords := fun i hi ↦
        Set.mem_iUnion.mp (Finset.mem_filter.mp hi).2
      let idx_of : κ → ℕ := fun i ↦ if hi : i ∈ EJ then Classical.choose (hchoose' i hi) else 0
      refine ⟨EJ.sup idx_of, fun i hiE hiJ ↦ ?_⟩
      have hiEJ : i ∈ EJ := Finset.mem_filter.mpr ⟨hiE, hiJ⟩
      have hmem : i ∈ (st (idx_of i)).coords := by
        simp only [idx_of, hiEJ, ↓reduceDIte]
        exact Classical.choose_spec (hchoose' i hiEJ)
      exact hst_mono (Finset.le_sup (f := idx_of) hiEJ) hmem
    obtain ⟨n, hn_cov⟩ := hex_n
    obtain ⟨d, hd_approx, F, hF_sub, η, hη_pos, hFη⟩ :=
      gleasonNext_spec f (st n) hδ_pos m x
    let dpad : κ → ℝ := fun i ↦ if h : i ∈ (st n).coords then d ⟨i, h⟩ else 0
    let wx : κ → ℝ := fun i ↦ if i ∈ E ∧ i ∉ J then x i else dpad i
    let wy : κ → ℝ := fun i ↦ if i ∈ E ∧ i ∉ J then y i else dpad i
    have hwx_d : ∀ i ∈ F, |wx i - dpad i| < η := fun i hiF ↦ by
      have hi_next : i ∈ (st (n + 1)).coords := hF_sub hiF
      have hiJ : i ∈ J := Set.mem_iUnion.mpr ⟨n + 1, hi_next⟩
      simp only [wx, hiJ, not_true_eq_false, and_false, ↓reduceIte, sub_self, abs_zero]
      exact hη_pos
    have hwy_d : ∀ i ∈ F, |wy i - dpad i| < η := fun i hiF ↦ by
      have hi_next : i ∈ (st (n + 1)).coords := hF_sub hiF
      have hiJ : i ∈ J := Set.mem_iUnion.mpr ⟨n + 1, hi_next⟩
      simp only [wy, hiJ, not_true_eq_false, and_false, ↓reduceIte, sub_self, abs_zero]
      exact hη_pos
    have hwx_x : ∀ i ∈ Fx, |wx i - x i| < δx := fun i hiFx ↦ by
      have hiE : i ∈ E := Finset.mem_union_left Fy hiFx
      by_cases hiJ : i ∈ J
      · have hi_st : i ∈ (st n).coords := hn_cov i hiE hiJ
        have hwx_eq : wx i = d ⟨i, hi_st⟩ := by simp [wx, hiJ, dpad, hi_st]
        rw [hwx_eq]
        exact (hd_approx i hiE hi_st).trans_le (min_le_left _ _)
      · simp [wx, hiE, hiJ, hδx_pos]
    have hwy_y : ∀ i ∈ Fy, |wy i - y i| < δy := fun i hiFy ↦ by
      have hiE : i ∈ E := Finset.mem_union_right Fx hiFy
      by_cases hiJ : i ∈ J
      · have hi_st : i ∈ (st n).coords := hn_cov i hiE hiJ
        have hwy_eq : wy i = d ⟨i, hi_st⟩ := by simp [wy, hiJ, dpad, hi_st]
        rw [hwy_eq, ← hxy i hiJ]
        exact (hd_approx i hiE hi_st).trans_le (min_le_right _ _)
      · simp [wy, hiE, hiJ, hδy_pos]
    have h1 : |f wx - f x| < ε / 3 := hδx wx hwx_x
    have h2 : |f wx - f dpad| < (1 : ℝ) / 2 ^ m := hFη wx hwx_d
    have h3 : |f wy - f dpad| < (1 : ℝ) / 2 ^ m := hFη wy hwy_d
    have h4 : |f wy - f y| < ε / 3 := hδy wy hwy_y
    have htri : |f x - f y| ≤
        |f wx - f x| + |f wx - f dpad| + |f wy - f dpad| + |f wy - f y| := by
      have heq : f x - f y =
          -(f wx - f x) + (f wx - f dpad) - (f wy - f dpad) + (f wy - f y) := by
        ring
      rw [heq]
      calc
        |-(f wx - f x) + (f wx - f dpad) - (f wy - f dpad) + (f wy - f y)|
            ≤ |-(f wx - f x) + (f wx - f dpad) - (f wy - f dpad)| + |f wy - f y| :=
              abs_add_le _ _
        _ ≤ (|-(f wx - f x) + (f wx - f dpad)| + |-(f wy - f dpad)|) + |f wy - f y| := by
            gcongr; rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ ≤ ((|-(f wx - f x)| + |f wx - f dpad|) + |-(f wy - f dpad)|) + |f wy - f y| := by
            gcongr; exact abs_add_le _ _
        _ = |f wx - f x| + |f wx - f dpad| + |f wy - f dpad| + |f wy - f y| := by
            rw [abs_neg, abs_neg]
    have hsum_lt : |f x - f y| < ε := by linarith
    have hle_zero : |f x - f y| ≤ 0 + ε := by linarith
    exact hle_zero
  let ι : (J → ℝ) → (κ → ℝ) := fun u i ↦ if h : i ∈ J then u ⟨i, h⟩ else 0
  have hι_cont : Continuous ι := continuous_pi fun i ↦ by
    by_cases hi : i ∈ J
    · have heq : (fun u : J → ℝ ↦ ι u i) = fun u ↦ u ⟨i, hi⟩ := funext fun u ↦ by simp [ι, hi]
      rw [heq]; exact continuous_apply (⟨i, hi⟩ : J)
    · have heq : (fun u : J → ℝ ↦ ι u i) = fun _ ↦ (0 : ℝ) := funext fun u ↦ by simp [ι, hi]
      rw [heq]; exact continuous_const
  let g : C(J → ℝ, ℝ) := f.comp ⟨ι, hι_cont⟩
  refine ⟨J, hJ_cnt, g, fun x ↦ hagree x (ι fun i ↦ x i.val) fun i hi ↦ ?_⟩
  simp [ι, hi]

end GleasonMazur

/-! ### 4. Closed $C$-embedded copies of $\mathbb{N}$ in realcompact spaces -/

end TopologicalSpace
end

namespace TopologicalSpace

private noncomputable def pwInterp (t : ℕ → ℝ) (v : ℕ → ℝ) (y : ℝ) : ℝ :=
  @ite _ (t 0 ≤ y) (Classical.propDecidable _) (v 0)
    (@dite _ (∃ n : ℕ, t (n + 1) ≤ y) (Classical.propDecidable _)
      (fun hy_pos ↦
        let n : ℕ := @Nat.find _ (Classical.decPred _) hy_pos
        v n + (v (n + 1) - v n) * (t n - y) / (t n - t (n + 1)))
      (fun _ ↦ 0))

private lemma continuousOn_pwInterp (t : ℕ → ℝ) (v : ℕ → ℝ) (ht_anti : StrictAnti t)
    (ht_pos : ∀ n : ℕ, 0 < t n) (ht_tend : Tendsto t atTop (𝓝 0)) :
    ContinuousOn (pwInterp t v) (Set.Ioi 0) := by
  classical
  let f : ℝ → ℝ := pwInterp t v
  have hf_eq : ∀ y : ℝ, f y = if t 0 ≤ y then v 0
      else if hy_pos : ∃ n : ℕ, t (n + 1) ≤ y then
        let n : ℕ := Nat.find hy_pos
        v n + (v (n + 1) - v n) * (t n - y) / (t n - t (n + 1))
      else 0 := fun y ↦ by
    dsimp only [f, pwInterp]
  change ContinuousOn f (Set.Ioi 0)
  have hf_eq_of_Icc : ∀ n : ℕ, ∀ y ∈ Set.Icc (t (n + 1)) (t n),
      f y = v n + (v (n + 1) - v n) * (t n - y) / (t n - t (n + 1)) := by
    intro n y ⟨hy_lo, hy_hi⟩
    have hf_find (hy_ex : ∃ k : ℕ, t (k + 1) ≤ y) :
        Nat.find hy_ex = n ∨ (y = t n ∧ 0 < n ∧ Nat.find hy_ex = n - 1) := by
      have hle : Nat.find hy_ex ≤ n := Nat.find_min' hy_ex hy_lo
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl heq
      · have hspec : t (Nat.find hy_ex + 1) ≤ y := Nat.find_spec hy_ex
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hprev | hlt2
        · exact Or.inr ⟨le_antisymm hy_hi (hprev ▸ hspec), Nat.zero_lt_of_lt hlt, by omega⟩
        · exact False.elim ((ht_anti hlt2).not_ge (hspec.trans hy_hi))
    by_cases ht0 : t 0 ≤ y
    · have hn0 : n = 0 := by
        by_contra hnpos
        exact (ht_anti (Nat.pos_of_ne_zero hnpos)).not_ge (ht0.trans hy_hi)
      subst hn0
      have hy_eq : y = t 0 := le_antisymm hy_hi ht0
      subst hy_eq
      rw [hf_eq]; simp
    · have hy_ex : ∃ k : ℕ, t (k + 1) ≤ y := ⟨n, hy_lo⟩
      have hspec_val : f y =
          v (Nat.find hy_ex) + (v (Nat.find hy_ex + 1) - v (Nat.find hy_ex)) *
            (t (Nat.find hy_ex) - y) / (t (Nat.find hy_ex) - t (Nat.find hy_ex + 1)) := by
        rw [hf_eq]; split_ifs; rfl
      rw [hspec_val]
      rcases hf_find hy_ex with heq | ⟨rfl, hn_pos, hprev⟩
      · rw [heq]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        have hk : Nat.find hy_ex = k := by omega
        have hne : t k - t (k + 1) ≠ 0 := (sub_pos.mpr (ht_anti (Nat.lt_succ_self k))).ne'
        rw [hk]
        change v k + (v (k + 1) - v k) * (t k - t (k + 1)) / (t k - t (k + 1)) =
          v (k + 1) + (v (k + 2) - v (k + 1)) * (t (k + 1) - t (k + 1)) /
            (t (k + 1) - t (k + 2))
        rw [sub_self, mul_zero, zero_div, add_zero, mul_div_cancel_right₀ _ hne, add_sub_cancel]
  have hf_ge : ∀ y : ℝ, t 0 ≤ y → f y = v 0 := fun y hy ↦ by rw [hf_eq]; simp [hy]
  intro y hy_pos
  by_cases hy_gt : t 0 < y
  · refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := v 0)).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hy_gt] with z hz using (hf_ge z (le_of_lt hz)).symm
  · have hy_le0 : y ≤ t 0 := not_lt.mp hy_gt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_tend y hy_pos
    have htN_lt : t N < y := by
      have hdist := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_pos (ht_pos N)] at hdist
    have hex_min : ∃ k : ℕ, t (k + 1) ≤ y :=
      ⟨N, (ht_anti (Nat.lt_succ_self N)).le.trans htN_lt.le⟩
    let k₀ : ℕ := Nat.find hex_min
    have hk₀_le : t (k₀ + 1) ≤ y := Nat.find_spec hex_min
    have hy_le_k₀ : y ≤ t k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hk0
      · rwa [hk0]
      · by_contra! hgt
        have hlt_k₀ : k₀ - 1 < k₀ := Nat.sub_lt hk0 zero_lt_one
        have hle_prev : t (k₀ - 1 + 1) ≤ y := by
          rw [Nat.sub_add_cancel hk0]
          exact hgt.le
        exact Nat.find_min hex_min hlt_k₀ hle_prev
    let S0 : Set ℝ := Set.Ici (t 0)
    let S : ℕ → Set ℝ := fun m ↦ Set.Icc (t (m + 1)) (t m)
    have hS_cont : ∀ m : ℕ, ContinuousOn f (S m) := fun m ↦ by
      have hcont_lin : Continuous fun z : ℝ ↦
          v m + (v (m + 1) - v m) * (t m - z) / (t m - t (m + 1)) :=
        continuous_const.add
          ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _)
      exact hcont_lin.continuousOn.congr (fun z hz ↦ hf_eq_of_Icc m z hz)
    have hS0_cont : ContinuousOn f S0 :=
      continuousOn_const.congr fun z hz ↦ hf_ge z hz
    have hcont_at : ContinuousAt f y := by
      rcases eq_or_lt_of_le hk₀_le with heq_k | hy_gt_k1
      · have hmem_nhds : S k₀ ∪ S (k₀ + 1) ∈ 𝓝 y := by
          have hsub : Set.Ioo (t (k₀ + 2)) (t k₀) ⊆ S k₀ ∪ S (k₀ + 1) := fun z ⟨hz1, hz2⟩ ↦ by
            rcases le_or_gt (t (k₀ + 1)) z with hle | hlt
            · exact Or.inl ⟨hle, hz2.le⟩
            · exact Or.inr ⟨hz1.le, hlt.le⟩
          refine mem_of_superset (isOpen_Ioo.mem_nhds ?_) hsub
          rw [← heq_k]
          exact ⟨ht_anti (Nat.lt_succ_self (k₀ + 1)), ht_anti (Nat.lt_succ_self k₀)⟩
        exact PaperLib.continuousAt_of_isClosed_of_union_mem_nhds isClosed_Icc isClosed_Icc
          hmem_nhds
          (fun hy0 ↦ (hS_cont k₀).continuousWithinAt hy0)
          (fun hy1 ↦ (hS_cont (k₀ + 1)).continuousWithinAt hy1)
      · rcases eq_or_lt_of_le hy_le_k₀ with heq_y | hy_lt_k₀
        · rcases k₀ with _ | k'
          · have hmem_nhds : S 0 ∪ S0 ∈ 𝓝 (t 0) := by
              have hsub : Set.Ioi (t 1) ⊆ S 0 ∪ S0 := fun z hz ↦ by
                rcases le_or_gt z (t 0) with hle | hlt
                · exact Or.inl ⟨hz.le, hle⟩
                · exact Or.inr hlt.le
              exact mem_of_superset (isOpen_Ioi.mem_nhds (ht_anti zero_lt_one)) hsub
            rw [heq_y]
            exact PaperLib.continuousAt_of_isClosed_of_union_mem_nhds isClosed_Icc isClosed_Ici
              hmem_nhds
              (fun hy0 ↦ (hS_cont 0).continuousWithinAt hy0)
              (fun hyS0 ↦ hS0_cont.continuousWithinAt hyS0)
          · have hmem_nhds : S (k' + 1) ∪ S k' ∈ 𝓝 (t (k' + 1)) := by
              have hsub : Set.Ioo (t (k' + 2)) (t k') ⊆ S (k' + 1) ∪ S k' := fun z ⟨hz1, hz2⟩ ↦ by
                rcases le_or_gt (t (k' + 1)) z with hle | hlt
                · exact Or.inr ⟨hle, hz2.le⟩
                · exact Or.inl ⟨hz1.le, hlt.le⟩
              exact mem_of_superset
                (isOpen_Ioo.mem_nhds ⟨ht_anti (Nat.lt_succ_self (k' + 1)),
                  ht_anti (Nat.lt_succ_self k')⟩) hsub
            rw [heq_y]
            exact PaperLib.continuousAt_of_isClosed_of_union_mem_nhds isClosed_Icc isClosed_Icc
              hmem_nhds
              (fun hy1 ↦ (hS_cont (k' + 1)).continuousWithinAt hy1)
              (fun hy0 ↦ (hS_cont k').continuousWithinAt hy0)
        · exact (hS_cont k₀).continuousAt (mem_of_superset
            (isOpen_Ioo.mem_nhds ⟨hy_gt_k1, hy_lt_k₀⟩) Set.Ioo_subset_Icc_self)
    exact hcont_at.continuousWithinAt

end TopologicalSpace

@[expose] public section

namespace TopologicalSpace

section RealcompactCopyOfNat

/-- Every subset $A \subseteq X$ of a realcompact space $X$ whose closure $\overline{A}$ is not
compact contains a subset $N \subseteq A$ that is a closed, $C$-embedded copy of $\mathbb{N}$ in
$X$. -/
theorem exists_isClosedCopyOfNat_isCEmbedded_subset_of_not_isCompact_closure
    {X : Type u} [TopologicalSpace X] (hX : IsRealcompactSpace X) {A : Set X}
    (hA : ¬ IsCompact (closure A)) :
    ∃ N ⊆ A, IsClosedCopyOfNat N ∧ IsCEmbedded N := by
  classical
  have : T35Space X := hX.t35Space
  have hnot_sub : ¬ closure (stoneCechUnit '' A) ⊆ Set.range (stoneCechUnit (α := X)) := by
    intro hsub
    refine hA ?_
    have hcomp : IsCompact (closure (stoneCechUnit '' A)) := isClosed_closure.isCompact
    have hpre_eq : stoneCechUnit ⁻¹' closure (stoneCechUnit '' A) = closure A :=
      (isEmbedding_stoneCechUnit.isInducing.closure_eq_preimage_closure_image A).symm
    have himg : stoneCechUnit '' closure A = closure (stoneCechUnit '' A) := by
      rw [← hpre_eq]; exact Set.image_preimage_eq_iff.mpr hsub
    rw [isEmbedding_stoneCechUnit.isCompact_iff, himg]; exact hcomp
  rw [Set.not_subset] at hnot_sub
  obtain ⟨p, hp_cl, hp_not⟩ := hnot_sub
  obtain ⟨Z, hZ, hpZ, hdisj⟩ :=
    (isRealcompactSpace_iff_forall_zeroSet_disjoint_range X).mp hX p hp_not
  obtain ⟨f, hfZ⟩ := mem_zeroSets_iff_exists_unitInterval.mp hZ
  have hfp0 : f p = 0 := by
    have hmem : p ∈ f ⁻¹' {0} := hfZ ▸ hpZ
    exact hmem
  have hf_pos : ∀ x : X, (0 : ℝ) < (f (stoneCechUnit x) : ℝ) := fun x ↦ by
    have hne : f (stoneCechUnit x) ≠ 0 := fun hx0 ↦
      Set.disjoint_left.mp hdisj (hfZ ▸ (hx0 : stoneCechUnit x ∈ f ⁻¹' {0})) ⟨x, rfl⟩
    exact lt_of_le_of_ne (f (stoneCechUnit x)).property.1 (unitInterval.coe_ne_zero.mpr hne).symm
  have hex_step : ∀ (r : ℝ), 0 < r → ∃ a ∈ A, (f (stoneCechUnit a) : ℝ) < r := fun r hr ↦ by
    let U : Set (StoneCech X) := {q : StoneCech X | (f q : ℝ) < r}
    have hUo : IsOpen U := isOpen_lt (continuous_subtypeVal.comp f.continuous) continuous_const
    have hpU : p ∈ U := by change (f p : ℝ) < r; rw [hfp0]; exact hr
    obtain ⟨_, ⟨hqU, ⟨a, haA, rfl⟩⟩⟩ := mem_closure_iff.mp hp_cl U hUo hpU
    exact ⟨a, haA, hqU⟩
  let seq : ℕ → {a : X // a ∈ A} :=
    Nat.rec
      (let h := hex_step 1 zero_lt_one; ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
      (fun n prev ↦
        let r : ℝ := min (1 / ((n : ℝ) + 2)) (f (stoneCechUnit prev.val) : ℝ)
        let h := hex_step r (lt_min (by positivity) (hf_pos prev.val))
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩)
  let a : ℕ → X := fun n ↦ (seq n).val
  let t : ℕ → ℝ := fun n ↦ (f (stoneCechUnit (a n)) : ℝ)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ hf_pos (a n)
  have ht_step : ∀ n : ℕ, t (n + 1) < min (1 / ((n : ℝ) + 2)) (t n) := fun n ↦ by
    let r : ℝ := min (1 / ((n : ℝ) + 2)) (f (stoneCechUnit (seq n).val) : ℝ)
    have hr : 0 < r := lt_min (by positivity) (hf_pos (seq n).val)
    exact (Classical.choose_spec (hex_step r hr)).2
  have ht_anti : StrictAnti t := strictAnti_nat_of_succ_lt fun n ↦
    (ht_step n).trans_le (min_le_right _ _)
  have ht_lt_inv : ∀ n : ℕ, t n < 1 / ((n : ℝ) + 1) := by
    rintro (_ | n)
    · simpa [t, a, seq] using (Classical.choose_spec (hex_step 1 zero_lt_one)).2
    · exact (ht_step n).trans_le ((min_le_left _ _).trans (by
        have h : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [h]))
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt_inv n).le)
  have ha_inj : Function.Injective a := fun m n hmn ↦
    ht_anti.injective (show t m = t n by simp [t, hmn])
  let N : Set X := Set.range a
  have hN_lf : LocallyFinite (fun n : ℕ ↦ ({a n} : Set X)) := fun x ↦ by
    let c : ℝ := (f (stoneCechUnit x) : ℝ)
    let V : Set X := {y : X | c / 2 < (f (stoneCechUnit y) : ℝ)}
    have hVo : IsOpen V :=
      isOpen_lt continuous_const ((continuous_subtypeVal.comp f.continuous).comp
        continuous_stoneCechUnit)
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos (hf_pos x))
    refine ⟨V, hVo.mem_nhds (by change c / 2 < c; linarith [hf_pos x]),
      (Set.finite_le_nat M).subset fun n ⟨y, hy_eq, hyV⟩ ↦ ?_⟩
    subst hy_eq
    by_contra hgt
    have hle : M ≤ n := Nat.le_of_not_le fun hMn ↦ hgt hMn
    have hle_real : (M : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hle_real
    have hM' : (1 : ℝ) / ((M : ℝ) + 1) < c / 2 := by simpa [one_div] using hM
    have htn_lt : t n < c / 2 := (ht_lt_inv n).trans (hdiv_le.trans_lt hM')
    exact htn_lt.not_gt hyV
  have hN_closed : IsClosed N := by
    have hN_eq : N = ⋃ n : ℕ, ({a n} : Set X) := by ext x; simp [N]
    rw [hN_eq]; exact hN_lf.isClosed_iUnion fun _ ↦ isClosed_singleton
  have hN_disc : DiscreteTopology N := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, n, rfl⟩
    let r_lo : ℝ := (t n + t (n + 1)) / 2
    have hlt_n : t (n + 1) < t n := ht_anti (Nat.lt_succ_self n)
    rcases n with _ | k
    · let W : Set X := {y : X | r_lo < (f (stoneCechUnit y) : ℝ)}
      have hWo : IsOpen W := isOpen_lt continuous_const
        ((continuous_subtypeVal.comp f.continuous).comp continuous_stoneCechUnit)
      refine isOpen_induced_iff.mpr ⟨W, hWo, Set.ext fun ⟨_, m, rfl⟩ ↦ ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, W]
      refine ⟨fun hm ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hne
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ hne (by simp [h0])
        have htm : t m ≤ t 1 := ht_anti.antitone hm_pos
        have hlt_01 : t 1 < t 0 := hlt_n
        have hr : t 1 < r_lo := by dsimp [r_lo]; linarith
        exact (htm.trans_lt hr).not_gt hm
      · have hm0 : m = 0 := ha_inj hy; subst hm0
        change r_lo < t 0
        have hlt_01 : t 1 < t 0 := hlt_n
        dsimp [r_lo]; linarith
    · let r_hi : ℝ := (t k + t (k + 1)) / 2
      have hlt_k : t (k + 1) < t k := ht_anti (Nat.lt_succ_self k)
      let W : Set X := {y : X | r_lo < (f (stoneCechUnit y) : ℝ) ∧ (f (stoneCechUnit y) : ℝ) < r_hi}
      have hWo : IsOpen W :=
        (isOpen_lt continuous_const ((continuous_subtypeVal.comp f.continuous).comp
          continuous_stoneCechUnit)).inter
        (isOpen_lt ((continuous_subtypeVal.comp f.continuous).comp continuous_stoneCechUnit)
          continuous_const)
      refine isOpen_induced_iff.mpr ⟨W, hWo, Set.ext fun ⟨_, m, rfl⟩ ↦ ?_⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, W]
      refine ⟨fun ⟨hm_lo, hm_hi⟩ ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hne
        have hmn : m ≠ k + 1 := fun heq ↦ hne (congrArg a heq)
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · have hle : t k ≤ t m := ht_anti.antitone (Nat.lt_succ_iff.mp hlt)
          have hr : r_hi < t k := by dsimp [r_hi]; linarith [hlt_k]
          exact (hr.trans_le hle).not_gt hm_hi
        · have hle : t m ≤ t (k + 2) := ht_anti.antitone hgt
          have hr : t (k + 2) < r_lo := by dsimp [r_lo]; linarith [hlt_n]
          exact (hle.trans_lt hr).not_gt hm_lo
      · have hmk : m = k + 1 := ha_inj hy; subst hmk
        change r_lo < t (k + 1) ∧ t (k + 1) < r_hi
        exact ⟨by dsimp [r_lo]; linarith [hlt_n], by dsimp [r_hi]; linarith [hlt_k]⟩
  have hN_copy : IsClosedCopyOfNat N := by
    rw [isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite]
    exact ⟨hN_closed, hN_disc, Set.countable_range a, Set.infinite_range_of_injective ha_inj⟩
  have hN_cemb : IsCEmbedded N := by
    intro g
    let v : ℕ → ℝ := fun n ↦ g ⟨a n, n, rfl⟩
    let H_fun : ℝ → ℝ := pwInterp t v
    have hH_cont : ContinuousOn H_fun (Set.Ioi 0) :=
      continuousOn_pwInterp t v ht_anti ht_pos ht_tend
    let G_fun : X → ℝ := fun x ↦ H_fun (f (stoneCechUnit x) : ℝ)
    have hG_cont : Continuous G_fun := hH_cont.comp_continuous
      ((continuous_subtypeVal.comp f.continuous).comp continuous_stoneCechUnit) fun x ↦ hf_pos x
    refine ⟨⟨G_fun, hG_cont⟩, fun ⟨_, n, rfl⟩ ↦ ?_⟩
    change pwInterp t v (t n) = v n
    rcases n with _ | k
    · dsimp only [pwInterp]; simp
    · have hnot : ¬ t 0 ≤ t (k + 1) := (ht_anti (Nat.zero_lt_succ k)).not_ge
      have hex : ∃ m : ℕ, t (m + 1) ≤ t (k + 1) := ⟨k, le_rfl⟩
      have hfind : @Nat.find (fun m ↦ t (m + 1) ≤ t (k + 1)) (Classical.decPred _) hex = k := by
        refine le_antisymm (Nat.find_min' hex le_rfl) ?_
        by_contra! hlt
        exact (ht_anti (Nat.succ_lt_succ hlt)).not_ge (Nat.find_spec hex)
      have hne : t k - t (k + 1) ≠ 0 := (sub_pos.mpr (ht_anti (Nat.lt_succ_self k))).ne'
      have hdiv : v k + (v (k + 1) - v k) * (t k - t (k + 1)) / (t k - t (k + 1)) = v (k + 1) := by
        rw [mul_div_cancel_right₀ _ hne, add_sub_cancel]
      dsimp only [pwInterp]
      simp only [hnot, ↓reduceIte, hex, ↓reduceDIte]
      rw [hfind]
      exact hdiv
  exact ⟨N, Set.range_subset_iff.mpr (fun n ↦ (seq n).property), hN_copy, hN_cemb⟩

end RealcompactCopyOfNat

/-! ### 5. Unions of closed copies of $\mathbb{N}$ in completely regular spaces -/

section UnionClosedCopiesNat

private lemma exists_discrete_open_sep_of_isClosedCopyOfNat {X : Type*} [TopologicalSpace X]
    {N₁ N₂ : Set X} (h₁ : IsClosedCopyOfNat N₁) (h₂ : IsClosedCopyOfNat N₂)
    (hC₁ : IsCEmbedded N₁) :
    ∃ (O : ↥(N₁ \ N₂) → Set X),
      (∀ x, IsOpen (O x)) ∧ (∀ x, x.val ∈ O x) ∧
      (∀ x, Disjoint (O x) N₂) ∧ IsDiscreteFamily O := by
  obtain ⟨_, ⟨e₁⟩⟩ := isClosedCopyOfNat_iff.mp h₁
  obtain ⟨hN₂_closed, -⟩ := isClosedCopyOfNat_iff.mp h₂
  have : DiscreteTopology N₁ := e₁.isEmbedding.discreteTopology
  let φ₁ : C(N₁, ℝ) := ⟨fun x ↦ (e₁ x : ℝ), continuous_of_discreteTopology⟩
  obtain ⟨f₁, hf₁⟩ := hC₁ φ₁
  let O : ↥(N₁ \ N₂) → Set X := fun x ↦
    (f₁ ⁻¹' Set.Ioo ((e₁ ⟨x.val, x.property.1⟩ : ℝ) - 1 / 5)
      ((e₁ ⟨x.val, x.property.1⟩ : ℝ) + 1 / 5)) ∩ N₂ᶜ
  refine ⟨O, fun x ↦ (isOpen_Ioo.preimage f₁.continuous).inter hN₂_closed.isOpen_compl,
    fun x ↦ ⟨?_, x.property.2⟩, fun x ↦ Set.disjoint_left.mpr fun _ hy ↦ hy.2, fun y ↦ ?_⟩
  · have hval : f₁ x.val = (e₁ ⟨x.val, x.property.1⟩ : ℝ) := hf₁ ⟨x.val, x.property.1⟩
    change f₁ x.val ∈ Set.Ioo _ _; rw [hval]; exact ⟨by linarith, by linarith⟩
  · refine ⟨f₁ ⁻¹' Set.Ioo (f₁ y - 1 / 5) (f₁ y + 1 / 5),
      isOpen_Ioo.preimage f₁.continuous, by simp, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    obtain ⟨z₁, hz₁_V, hz₁_O⟩ := hx₁
    obtain ⟨z₂, hz₂_V, hz₂_O⟩ := hx₂
    have h1 : |f₁ z₁ - f₁ y| < 1 / 5 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hz₁_V.2], by linarith [hz₁_V.1]⟩
    have h2 : |f₁ z₁ - (e₁ ⟨x₁.val, x₁.property.1⟩ : ℝ)| < 1 / 5 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hz₁_O.1.2], by linarith [hz₁_O.1.1]⟩
    have h3 : |f₁ z₂ - f₁ y| < 1 / 5 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hz₂_V.2], by linarith [hz₂_V.1]⟩
    have h4 : |f₁ z₂ - (e₁ ⟨x₂.val, x₂.property.1⟩ : ℝ)| < 1 / 5 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hz₂_O.1.2], by linarith [hz₂_O.1.1]⟩
    let k₁ : ℕ := e₁ ⟨x₁.val, x₁.property.1⟩
    let k₂ : ℕ := e₁ ⟨x₂.val, x₂.property.1⟩
    have hdiff : |(k₁ : ℝ) - k₂| < 4 / 5 := by
      have htri :
          (k₁ : ℝ) - k₂ = -((f₁ z₁ - k₁)) + (f₁ z₁ - f₁ y) - (f₁ z₂ - f₁ y) + (f₁ z₂ - k₂) := by
        ring
      rw [htri]
      calc
        |-(f₁ z₁ - k₁) + (f₁ z₁ - f₁ y) - (f₁ z₂ - f₁ y) + (f₁ z₂ - k₂)|
            ≤ |-(f₁ z₁ - k₁) + (f₁ z₁ - f₁ y) - (f₁ z₂ - f₁ y)| + |f₁ z₂ - k₂| := abs_add_le _ _
        _ ≤ (|-(f₁ z₁ - k₁) + (f₁ z₁ - f₁ y)| + |-(f₁ z₂ - f₁ y)|) + |f₁ z₂ - k₂| := by
            gcongr; rw [sub_eq_add_neg]; exact abs_add_le _ _
        _ ≤ ((|-(f₁ z₁ - k₁)| + |f₁ z₁ - f₁ y|) + |-(f₁ z₂ - f₁ y)|) + |f₁ z₂ - k₂| := by
            gcongr; exact abs_add_le _ _
        _ < 4 / 5 := by rw [abs_neg, abs_neg]; linarith
    have heq_nat : k₁ = k₂ := by
      by_contra h12
      rcases lt_or_gt_of_ne h12 with hlt | hlt
      · have hle : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hlt
        have habs : |(k₁ : ℝ) - k₂| = (k₂ : ℝ) - k₁ := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        rw [habs] at hdiff
        linarith
      · have hle : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast Nat.succ_le_of_lt hlt
        have habs : |(k₁ : ℝ) - k₂| = (k₁ : ℝ) - k₂ := abs_of_nonneg (by linarith)
        rw [habs] at hdiff
        linarith
    exact Subtype.ext (congrArg (Subtype.val : N₁ → X) (e₁.injective heq_nat))

private lemma continuous_union_bump_extension {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {N₁ N₂ : Set X} (h₁ : IsClosedCopyOfNat N₁)
    (h₂ : IsClosedCopyOfNat N₂) (hC₁ : IsCEmbedded N₁) (g : C(↥(N₁ ∪ N₂), ℝ))
    (gbar : C(X, ℝ))
    (hgbar : ∀ y : N₂, gbar y = g ⟨y.val, Set.mem_union_right N₁ y.property⟩)
    (hne : Nonempty ↥(N₁ \ N₂)) :
    ∃ G : C(X, ℝ), (∀ y : ↥(N₁ ∪ N₂), G y = g y) ∧
      ∀ z : X, ∃ (x : ↥(N₁ \ N₂)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
        (G z = (1 - t) * gbar z + t * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ ∨
          G z = gbar z) := by
  classical
  obtain ⟨O, hOo, hxO, hON₂, hOdisc⟩ :=
    exists_discrete_open_sep_of_isClosedCopyOfNat h₁ h₂ hC₁
  have hχ : ∀ x : ↥(N₁ \ N₂), ∃ χ : C(X, unitInterval),
      χ x.val = 1 ∧ ∀ z ∉ O x, χ z = 0 := fun x ↦ by
    obtain ⟨φ, hφ_cont, hφx, hφO⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen x.val (O x) (hOo x) (hxO x)
    refine ⟨⟨fun z ↦ unitInterval.symm (φ z), unitInterval.continuous_symm.comp hφ_cont⟩,
      by simp [hφx], fun z hz ↦ by simp [hφO hz]⟩
  choose χ hχx hχ_out using hχ
  let Gfun : X → ℝ := fun z ↦
    if hz : ∃ x : ↥(N₁ \ N₂), z ∈ O x then
      let x := Classical.choose hz
      (1 - (χ x z : ℝ)) * gbar z +
        (χ x z : ℝ) * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩
    else gbar z
  have hG_eq_of_mem : ∀ (x : ↥(N₁ \ N₂)) (z : X), z ∈ O x →
      Gfun z = (1 - (χ x z : ℝ)) * gbar z +
        (χ x z : ℝ) * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ :=
    fun x z hz ↦ by
      have hex : ∃ x' : ↥(N₁ \ N₂), z ∈ O x' := ⟨x, hz⟩
      have huniq : Classical.choose hex = x := by
        have hspec := Classical.choose_spec hex
        by_contra hne'
        exact Set.disjoint_left.mp (hOdisc.pairwise_disjoint hne') hspec hz
      dsimp only [Gfun]; simp only [hex, ↓reduceDIte, huniq]
  have hG_notMem : ∀ z : X, (¬ ∃ x : ↥(N₁ \ N₂), z ∈ O x) → Gfun z = gbar z := fun z hnot ↦ by
    dsimp only [Gfun]; simp only [hnot, ↓reduceDIte]
  have hG_cont : Continuous Gfun := continuous_iff_continuousAt.mpr fun z ↦ by
    obtain ⟨V, hVo, hzV, hVsub⟩ := hOdisc z
    by_cases hex : ∃ x : ↥(N₁ \ N₂), (V ∩ O x).Nonempty
    · obtain ⟨x, w, hwV, hwOx⟩ := hex
      have hV_sub : ∀ y ∈ V, ∀ x' : ↥(N₁ \ N₂), y ∈ O x' → x' = x := fun y hyV x' hyOx' ↦
        hVsub ⟨y, hyV, hyOx'⟩ ⟨w, hwV, hwOx⟩
      let loc : X → ℝ := fun y ↦
        (1 - (χ x y : ℝ)) * gbar y +
          (χ x y : ℝ) * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩
      have hloc_cont : Continuous loc :=
        ((continuous_const.sub (continuous_subtypeVal.comp (χ x).continuous)).mul
          gbar.continuous).add
          ((continuous_subtypeVal.comp (χ x).continuous).mul continuous_const)
      refine hloc_cont.continuousAt.congr (Filter.eventuallyEq_of_mem (hVo.mem_nhds hzV) ?_)
      intro y hyV
      by_cases hyOx : y ∈ O x
      · exact (hG_eq_of_mem x y hyOx).symm
      · have hnot : ¬ ∃ x' : ↥(N₁ \ N₂), y ∈ O x' := fun ⟨x', hyOx'⟩ ↦
          hyOx ((hV_sub y hyV x' hyOx') ▸ hyOx')
        have hχ0 : (χ x y : ℝ) = 0 := congrArg Subtype.val (hχ_out x y hyOx)
        rw [hG_notMem y hnot]; simp only [loc, hχ0, sub_zero, one_mul, zero_mul, add_zero]
    · push Not at hex
      refine gbar.continuous.continuousAt.congr (Filter.eventuallyEq_of_mem (hVo.mem_nhds hzV) ?_)
      intro y hyV
      exact (hG_notMem y fun ⟨x, hyOx⟩ ↦
        (Set.not_nonempty_iff_eq_empty.mpr (hex x)) ⟨y, hyV, hyOx⟩).symm
  refine ⟨⟨Gfun, hG_cont⟩, fun ⟨y, hy⟩ ↦ ?_, fun z ↦ ?_⟩
  · by_cases hy₂ : y ∈ N₂
    · have hnot : ¬ ∃ x : ↥(N₁ \ N₂), y ∈ O x := fun ⟨x, hyOx⟩ ↦
        Set.disjoint_left.mp (hON₂ x) hyOx hy₂
      exact (hG_notMem y hnot).trans (hgbar ⟨y, hy₂⟩)
    · have hy₁ : y ∈ N₁ := hy.resolve_right hy₂
      let x : ↥(N₁ \ N₂) := ⟨y, hy₁, hy₂⟩
      change Gfun x.val = g ⟨y, hy⟩
      rw [hG_eq_of_mem x x.val (hxO x)]
      have h1 : (χ x x.val : ℝ) = 1 := congrArg Subtype.val (hχx x)
      simp only [h1, sub_self, zero_mul, one_mul, zero_add]; rfl
  · by_cases hz : ∃ x : ↥(N₁ \ N₂), z ∈ O x
    · obtain ⟨x, hzOx⟩ := hz
      exact ⟨x, (χ x z : ℝ), (χ x z).property.1, (χ x z).property.2,
        Or.inl (hG_eq_of_mem x z hzOx)⟩
    · obtain ⟨x⟩ := hne
      exact ⟨x, 0, le_rfl, zero_le_one, Or.inr (hG_notMem z hz)⟩

/-- In a completely regular space $X$, if $N_1$ and $N_2$ are closed copies of $\mathbb{N}$ with
$N_1$ $C$-embedded and $N_2$ $C^*$-embedded in $X$, then $N_1 \cup N_2$ is $C^*$-embedded in $X$. -/
theorem isCStarEmbedded_union_of_isCEmbedded_isCStarEmbedded {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {N₁ N₂ : Set X} (h₁ : IsClosedCopyOfNat N₁)
    (h₂ : IsClosedCopyOfNat N₂) (hC₁ : IsCEmbedded N₁) (hCs₂ : IsCStarEmbedded N₂) :
    IsCStarEmbedded (N₁ ∪ N₂) := by
  rw [isCStarEmbedded_iff] at hCs₂ ⊢
  intro g
  rcases isEmpty_or_nonempty ↥(N₁ \ N₂) with hempty | hne
  · have hsub : N₁ ⊆ N₂ := fun x hx ↦ by by_contra hx₂; exact hempty.elim ⟨x, hx, hx₂⟩
    have hunion : N₁ ∪ N₂ = N₂ := Set.union_eq_self_of_subset_left hsub
    obtain ⟨gbar, hgbar⟩ := hCs₂ (g.compContinuous
      ⟨fun y ↦ ⟨y.val, Set.mem_union_right N₁ y.property⟩, continuous_subtypeVal.subtype_mk _⟩)
    exact ⟨gbar, DFunLike.ext _ _ fun ⟨y, hy⟩ ↦ DFunLike.congr_fun hgbar ⟨y, hunion ▸ hy⟩⟩
  · rcases isEmpty_or_nonempty N₂ with hN₂e | ⟨⟨y₀, hy₀⟩⟩
    · have hunion : N₁ ∪ N₂ = N₁ := by
        rw [Set.eq_empty_of_isEmpty (s := N₂), Set.union_empty]
      have hCs₁ := hC₁.isCStarEmbedded
      rw [isCStarEmbedded_iff] at hCs₁
      obtain ⟨G, hG⟩ := hCs₁ (g.compContinuous
        ⟨fun x ↦ ⟨x.val, Set.mem_union_left N₂ x.property⟩, continuous_subtypeVal.subtype_mk _⟩)
      exact ⟨G, DFunLike.ext _ _ fun ⟨y, hy⟩ ↦ DFunLike.congr_fun hG ⟨y, hunion ▸ hy⟩⟩
    · obtain ⟨gbar, hgbar⟩ := hCs₂ (g.compContinuous
        ⟨fun y ↦ ⟨y.val, Set.mem_union_right N₁ y.property⟩, continuous_subtypeVal.subtype_mk _⟩)
      obtain ⟨C, hC⟩ := g.bounded
      let c₀ : ℝ := g ⟨y₀, Set.mem_union_right N₁ hy₀⟩
      let a : ℝ := c₀ - C
      let b : ℝ := c₀ + C
      have hab : a ≤ b := by
        have hC0 : 0 ≤ C := (dist_self (g ⟨y₀, Set.mem_union_right N₁ hy₀⟩)) ▸
          hC ⟨y₀, Set.mem_union_right N₁ hy₀⟩ ⟨y₀, Set.mem_union_right N₁ hy₀⟩
        linarith
      let gbar_clamp : C(X, ℝ) :=
        ⟨fun z ↦ max a (min b (gbar z)),
          continuous_const.max (continuous_const.min gbar.continuous)⟩
      have hclamp_bd : ∀ z : X, gbar_clamp z ∈ Set.Icc a b := fun z ↦
        ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
      have hval_in_Icc : ∀ w : ↥(N₁ ∪ N₂), g w ∈ Set.Icc a b := fun w ↦ by
        have hdist := hC w ⟨y₀, Set.mem_union_right N₁ hy₀⟩
        rw [Real.dist_eq, abs_sub_le_iff] at hdist
        exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
      have hclamp_ext :
          ∀ y : N₂, gbar_clamp y = g ⟨y.val, Set.mem_union_right N₁ y.property⟩ := fun y ↦ by
        have hgy : gbar y = g ⟨y.val, Set.mem_union_right N₁ y.property⟩ :=
          DFunLike.congr_fun hgbar y
        change max a (min b (gbar y)) = _; rw [hgy]
        have hmem := hval_in_Icc ⟨y.val, Set.mem_union_right N₁ y.property⟩
        exact (congrArg (max a) (min_eq_right hmem.2)).trans (max_eq_right hmem.1)
      obtain ⟨G, hG_ext, hG_conv⟩ :=
        continuous_union_bump_extension h₁ h₂ hC₁ g.toContinuousMap gbar_clamp hclamp_ext hne
      have hG_bd : ∀ z : X, G z ∈ Set.Icc a b := fun z ↦ by
        obtain ⟨x, t, ht0, ht1, hGz | hGz⟩ := hG_conv z
        · rw [hGz]
          have hb1 := hclamp_bd z
          have hb2 := hval_in_Icc ⟨x.val, Set.mem_union_left N₂ x.property.1⟩
          have hlo : a ≤ (1 - t) * gbar_clamp z +
              t * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ := by
            have h1 : (1 - t) * a ≤ (1 - t) * gbar_clamp z :=
              mul_le_mul_of_nonneg_left hb1.1 (sub_nonneg.mpr ht1)
            have h2 : t * a ≤ t * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ :=
              mul_le_mul_of_nonneg_left hb2.1 ht0
            linarith
          have hhi : (1 - t) * gbar_clamp z +
              t * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ ≤ b := by
            have h1 : (1 - t) * gbar_clamp z ≤ (1 - t) * b :=
              mul_le_mul_of_nonneg_left hb1.2 (sub_nonneg.mpr ht1)
            have h2 : t * g ⟨x.val, Set.mem_union_left N₂ x.property.1⟩ ≤ t * b :=
              mul_le_mul_of_nonneg_left hb2.2 ht0
            linarith
          exact ⟨hlo, hhi⟩
        · rw [hGz]; exact hclamp_bd z
      let Gb : X →ᵇ ℝ :=
        { toFun := G
          continuous_toFun := G.continuous
          map_bounded' := ⟨b - a, fun z₁ z₂ ↦ by
            rw [Real.dist_eq, abs_sub_le_iff]
            have h1 := hG_bd z₁; have h2 := hG_bd z₂
            constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩ }
      exact ⟨Gb, DFunLike.ext _ _ hG_ext⟩

/-- In a completely regular space $X$, if $N_1$ and $N_2$ are closed, $C$-embedded copies of
$\mathbb{N}$ in $X$, then $N_1 \cup N_2$ is $C$-embedded in $X$. -/
theorem isCEmbedded_union_of_isCEmbedded {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] {N₁ N₂ : Set X} (h₁ : IsClosedCopyOfNat N₁)
    (h₂ : IsClosedCopyOfNat N₂) (hC₁ : IsCEmbedded N₁) (hC₂ : IsCEmbedded N₂) :
    IsCEmbedded (N₁ ∪ N₂) := by
  intro g
  rcases isEmpty_or_nonempty ↥(N₁ \ N₂) with hempty | hne
  · have hsub : N₁ ⊆ N₂ := fun x hx ↦ by by_contra hx₂; exact hempty.elim ⟨x, hx, hx₂⟩
    have hunion : N₁ ∪ N₂ = N₂ := Set.union_eq_self_of_subset_left hsub
    obtain ⟨G, hG⟩ := hC₂ (g.comp
      ⟨fun y ↦ ⟨y.val, Set.mem_union_right N₁ y.property⟩, continuous_subtypeVal.subtype_mk _⟩)
    exact ⟨G, fun ⟨y, hy⟩ ↦ hG ⟨y, hunion ▸ hy⟩⟩
  · obtain ⟨gbar, hgbar⟩ := hC₂ (g.comp
      ⟨fun y ↦ ⟨y.val, Set.mem_union_right N₁ y.property⟩, continuous_subtypeVal.subtype_mk _⟩)
    obtain ⟨G, hG, -⟩ := continuous_union_bump_extension h₁ h₂ hC₁ g gbar hgbar hne
    exact ⟨G, hG⟩

end UnionClosedCopiesNat

/-! ### 6. Concrete positive and negative witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- The subset $\mathbb{N} \subseteq \mathbb{R}$ is $C$-embedded in $\mathbb{R}$. -/
theorem isCEmbedded_range_natCast_real : IsCEmbedded (Set.range ((↑) : ℕ → ℝ)) :=
  Nat.isClosedEmbedding_coe_real.isClosed_range.isCEmbedded

/-- The subset $\mathbb{N} \subseteq \mathbb{R}$ is a closed copy of $\mathbb{N}$ in
$\mathbb{R}$. -/
theorem isClosedCopyOfNat_range_natCast_real :
    IsClosedCopyOfNat (Set.range ((↑) : ℕ → ℝ)) :=
  ⟨Nat.isClosedEmbedding_coe_real.isClosed_range,
    ⟨Nat.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm⟩⟩

/-- The discrete subset $\{(n + 1)^{-1} \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$ is not
$C^*$-embedded in $\mathbb{R}$. -/
theorem not_isCStarEmbedded_invSucc_real :
    ¬ IsCStarEmbedded (Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) := by
  intro hcs
  let S : Set ℝ := Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_inj : Function.Injective seq := fun m n hmn ↦ by
    have h1 : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective hmn
    exact_mod_cast (add_right_cancel h1)
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, n, rfl⟩
    let lo : ℝ := ((n : ℝ) + 2)⁻¹
    let hi : ℝ := if n = 0 then 2 else (n : ℝ)⁻¹
    have hlo_lt : lo < seq n := inv_strictAnti₀ (by positivity) (by linarith)
    have hlt_hi : seq n < hi := by
      rcases n with _ | k
      · simp [seq, hi]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi, seq,
          Nat.cast_add, Nat.cast_one]
        exact inv_strictAnti₀ (by positivity) (by linarith)
    refine isOpen_induced_iff.mpr ⟨Set.Ioo lo hi, isOpen_Ioo, Set.ext fun ⟨_, m, rfl⟩ ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    refine ⟨fun ⟨hm_lo, hm_hi⟩ ↦ ?_, fun hy ↦ ?_⟩
    · by_contra hne
      have hm_ne : m ≠ n := fun hmn ↦ hne (congrArg seq hmn)
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · rcases n with _ | k
        · omega
        · have hhi_le : hi ≤ seq m := by
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hi, seq,
              Nat.cast_add, Nat.cast_one]
            exact inv_anti₀ (by positivity)
              (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp hlt))
          exact hhi_le.not_gt hm_hi
      · have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hgt
        exact (inv_anti₀ (by positivity) hle).not_gt hm_lo
    · have hmn : m = n := hseq_inj hy; subst hmn; exact ⟨hlo_lt, hlt_hi⟩
  have hclosed : IsClosed S := hcs.isClosed_of_discreteTopology_of_metrizableSpace
  have h0_cl : (0 : ℝ) ∈ closure S :=
    mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n ↦ ⟨n, by simp [one_div]⟩)
  obtain ⟨n, hn⟩ := hclosed.closure_eq ▸ h0_cl
  have hpos : (0 : ℝ) < seq n := inv_pos.mpr (by positivity)
  linarith

/-- Concrete positive and negative witnesses on $\mathbb{R}$: $\mathbb{N} \subseteq \mathbb{R}$ is
a $C$-embedded closed copy of $\mathbb{N}$, whereas $\{(n + 1)^{-1} \mid n \in \mathbb{N}\}
\subseteq \mathbb{R}$ is not $C^*$-embedded. -/
theorem exists_isCEmbedded_and_not_isCStarEmbedded_real :
    ∃ A B : Set ℝ,
      IsClosedCopyOfNat A ∧ IsCEmbedded A ∧ ¬ IsCStarEmbedded B :=
  ⟨Set.range ((↑) : ℕ → ℝ), Set.range (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹),
    isClosedCopyOfNat_range_natCast_real, isCEmbedded_range_natCast_real,
    not_isCStarEmbedded_invSucc_real⟩

end RealWitnesses

end TopologicalSpace
