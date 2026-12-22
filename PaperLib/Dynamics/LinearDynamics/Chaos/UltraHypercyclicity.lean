module

public import PaperLib.Dynamics.Topological.SubsystemSpace

import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity

/-!
# Strong Hypercyclicity, Ultra Hypercyclicity, Hypermixing, and Supermixing

This module develops return-set characterizations of topological transitivity, mixing, and weak
mixing (including Furstenberg's $2$-implies-$k$ transitivity theorem and the long return interval
characterization for continuous linear operators on $T_1$ topological vector spaces), together with
strong hypercyclicity, ultra hypercyclicity, hypermixing, and supermixing, their implication
hierarchy, the kernel-convergence characterization of ultra hypercyclicity, non-injectivity of
ultra hypercyclic operators, and concrete realizations on $\mathbb{R}^{\mathbb{N}}$ and
$\mathbb{R}$.

## Main declarations

- `Dynamics.returnSet`, `Dynamics.returnSet_def`, `Dynamics.mem_returnSet_iff`,
  `Dynamics.returnSet_clm_eq`, `Dynamics.isTopologicallyTransitive_iff_returnSet_nonempty`,
  `Dynamics.isTopologicallyMixing_iff_cofinite_returnSet`: return-time sets and characterizations.
- `Dynamics.ContainsArbitrarilyLongIntervals`, `Dynamics.HasLongReturnIntervals`,
  `Dynamics.IsTopologicallyWeaklyMixing.of_hasLongReturnIntervals`,
  `Dynamics.IsTopologicallyWeaklyMixing.isTopologicallyTransitive_pi`,
  `Dynamics.IsTopologicallyWeaklyMixing.hasLongReturnIntervals_of_dense_range`,
  `Dynamics.IsTopologicallyWeaklyMixing.hasLongReturnIntervals_clm`,
  `Dynamics.isTopologicallyWeaklyMixing_clm_iff_hasLongReturnIntervals`: Furstenberg's
  $2$-implies-$k$ theorem and long return interval characterization of weak mixing.
- `Dynamics.IsStronglyHypercyclic`, `Dynamics.IsUltraHypercyclicFor`,
  `Dynamics.isUltraHypercyclicFor_iff_iUnion_iInter`, `Dynamics.IsUltraHypercyclic`,
  `Dynamics.IsHypermixing`, `Dynamics.isHypermixing_iff_forall`, `Dynamics.IsSupermixing`,
  `Dynamics.isSupermixing_iff_closure_eq_univ`: hypercyclicity and mixing hierarchy.
- `Dynamics.IsHypermixing.isUltraHypercyclic`, `Dynamics.IsHypermixing.isSupermixing`,
  `Dynamics.IsSupermixing.isTopologicallyMixing`, `Dynamics.IsUltraHypercyclicFor.surjective`,
  `Dynamics.IsUltraHypercyclic.surjective`, `Dynamics.IsUltraHypercyclicFor.isStronglyHypercyclic`,
  `Dynamics.IsUltraHypercyclic.isStronglyHypercyclic`, `Dynamics.IsStronglyHypercyclic.surjective`,
  `Dynamics.IsStronglyHypercyclic.isTopologicallyTransitive`,
  `Dynamics.IsStronglyHypercyclic.isHypercyclic`,
  `Dynamics.IsUltraHypercyclicFor.isTopologicallyWeaklyMixing`,
  `Dynamics.IsUltraHypercyclic.isTopologicallyWeaklyMixing`,
  `Dynamics.IsUltraHypercyclicFor.hasLongReturnIntervals`,
  `Dynamics.IsUltraHypercyclic.hasLongReturnIntervals`: diagram implications and surjectivity.
- `Dynamics.isUltraHypercyclicFor_iff_exists_ker_tendsto`,
  `Dynamics.IsUltraHypercyclicFor.not_injective`, `Dynamics.IsUltraHypercyclic.not_injective`:
  kernel-convergence criterion and non-injectivity obstruction.
- `Dynamics.exists_nontrivial_isHypermixing_clm`, `Dynamics.exists_isHypermixing`,
  `Dynamics.exists_not_isHypermixing`, `Dynamics.exists_isUltraHypercyclic`,
  `Dynamics.exists_not_isUltraHypercyclic`, `Dynamics.exists_isSupermixing`,
  `Dynamics.exists_not_isSupermixing`, `Dynamics.exists_isStronglyHypercyclic`,
  `Dynamics.exists_not_isStronglyHypercyclic`, `Dynamics.exists_hasLongReturnIntervals`,
  `Dynamics.exists_not_hasLongReturnIntervals`,
  `Dynamics.exists_isUltraHypercyclicFor_exists_pos_not_surjective`: nontrivial witnesses.

## References

* Martin Liu, David Walmsley, James Xue, *Ultra hypercyclicity and its connections to mixing
  properties*, arXiv:2312.02899 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

section ReturnSetsAndWeakMixing

/-- The return-time set $\{n \in \mathbb{N} \mid f^{[n]}(U) \cap V \neq \emptyset\}$ for a map
$f : X \to X$ and subsets $U, V \subseteq X$. -/
def returnSet {X : Type*} (f : X → X) (U V : Set X) : Set ℕ := {n : ℕ | (f^[n] '' U ∩ V).Nonempty}

/-- Definitional equality for `Dynamics.returnSet`. -/
lemma returnSet_def {X : Type*} (f : X → X) (U V : Set X) :
    returnSet f U V = {n : ℕ | (f^[n] '' U ∩ V).Nonempty} := rfl

/-- Equivalence characterizing membership in `Dynamics.returnSet`. -/
@[simp, grind =]
lemma mem_returnSet_iff {X : Type*} {f : X → X} {U V : Set X} {n : ℕ} :
    n ∈ returnSet f U V ↔ (f^[n] '' U ∩ V).Nonempty := Iff.rfl

/-- For a continuous linear operator $T : X \to_L[\mathbb{K}] X$, membership $n \in
\mathrm{returnSet}\ T\ U\ V$ holds if and only if $(T^n)(U) \cap V$ is nonempty. -/
lemma returnSet_clm_eq {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) (U V : Set X) (n : ℕ) :
    n ∈ returnSet (⇑T) U V ↔ ((T ^ n) '' U ∩ V).Nonempty := by
  simp only [mem_returnSet_iff, FunLike.coe_pow_eq_iterate T n]

/-- A subset $S \subseteq \mathbb{N}$ contains arbitrarily long intervals if for every
$L \in \mathbb{N}$ there exists $a \in \mathbb{N}$ such that $a + j \in S$ for all $j \le L$. -/
def ContainsArbitrarilyLongIntervals (S : Set ℕ) : Prop :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ j ≤ L, a + j ∈ S

/-- Definitional equality for `Dynamics.ContainsArbitrarilyLongIntervals`. -/
lemma containsArbitrarilyLongIntervals_def (S : Set ℕ) :
    ContainsArbitrarilyLongIntervals S = (∀ L : ℕ, ∃ a : ℕ, ∀ j ≤ L, a + j ∈ S) := rfl

/-- Equivalence characterizing `Dynamics.ContainsArbitrarilyLongIntervals`. -/
@[simp, grind =]
lemma containsArbitrarilyLongIntervals_iff {S : Set ℕ} :
    ContainsArbitrarilyLongIntervals S ↔ ∀ L : ℕ, ∃ a : ℕ, ∀ j ≤ L, a + j ∈ S := Iff.rfl

private lemma prodMap_iterate_self {X : Type*} (f : X → X) (n : ℕ) :
    (Prod.map f f)^[n] = Prod.map (f^[n]) (f^[n]) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ', ih, Function.iterate_succ', Prod.map_comp_map]

private lemma piMap_iterate_apply {X : Type*} {k : ℕ} (f : X → X) (n : ℕ)
    (x : Fin k → X) (i : Fin k) :
    ((fun (y : Fin k → X) (j : Fin k) ↦ f (y j))^[n] x) i = f^[n] (x i) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

section TopologicalReturnSets

variable {X : Type*} [TopologicalSpace X]

/-- Topological transitivity of $f : X \to X$ is equivalent to nonemptiness of `Dynamics.returnSet
f U V` for every pair of nonempty open subsets $U, V \subseteq X$. -/
theorem isTopologicallyTransitive_iff_returnSet_nonempty (f : X → X) :
    IsTopologicallyTransitive f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        (returnSet f U V).Nonempty := by
  simp only [isTopologicallyTransitive_iff, Set.Nonempty, mem_returnSet_iff]

/-- Topological mixing of $f : X \to X$ is equivalent to cofiniteness of `Dynamics.returnSet f U V`
for every pair of nonempty open subsets $U, V \subseteq X$. -/
theorem isTopologicallyMixing_iff_cofinite_returnSet (f : X → X) :
    IsTopologicallyMixing f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        (returnSet f U V)ᶜ.Finite := by
  rw [isTopologicallyMixing_iff]
  refine ⟨fun h U V hU hUne hV hVne ↦ ?_, fun h U V hU hUne hV hVne ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h U V hU hUne hV hVne
    exact (Set.finite_lt_nat N).subset fun n hn ↦ by
      by_contra hge; exact hn (mem_returnSet_iff.mpr (hN n (Nat.le_of_not_lt hge)))
  · by_cases hemp : (returnSet f U V)ᶜ.Nonempty
    · obtain ⟨N, hN⟩ := (h U V hU hUne hV hVne).bddAbove
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      by_contra hnot; exact absurd (hN (show n ∈ _ from hnot)) (by omega)
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      exact ⟨0, fun n _ ↦ mem_returnSet_iff.mp (hemp.symm ▸ Set.mem_univ n)⟩

/-- A discrete dynamical system $f : X \to X$ has long return intervals if `Dynamics.returnSet f
U V` contains arbitrarily long intervals for all nonempty open subsets $U, V \subseteq X$. -/
def HasLongReturnIntervals (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ContainsArbitrarilyLongIntervals (returnSet f U V)

/-- Definitional equality for `Dynamics.HasLongReturnIntervals`. -/
lemma hasLongReturnIntervals_def (f : X → X) :
    HasLongReturnIntervals f =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ContainsArbitrarilyLongIntervals (returnSet f U V)) := rfl

/-- Equivalence characterizing `Dynamics.HasLongReturnIntervals`. -/
@[simp, grind =]
lemma hasLongReturnIntervals_iff {f : X → X} :
    HasLongReturnIntervals f ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ContainsArbitrarilyLongIntervals (returnSet f U V) := Iff.rfl

/-- Every continuous map $f : X \to X$ whose return sets contain arbitrarily long intervals is
topologically weakly mixing. -/
theorem IsTopologicallyWeaklyMixing.of_hasLongReturnIntervals {f : X → X}
    (hf_cont : Continuous f) (hf : HasLongReturnIntervals f) :
    IsTopologicallyWeaklyMixing f := by
  rw [isTopologicallyWeaklyMixing_iff, isTopologicallyTransitive_iff]
  intro W₁ W₂ hW₁ ⟨⟨u₁, u₂⟩, hu₁₂⟩ hW₂ ⟨⟨v₁, v₂⟩, hv₁₂⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₁, hu₂, hsub₁⟩ := isOpen_prod_iff.mp hW₁ u₁ u₂ hu₁₂
  obtain ⟨V₁, V₂, hV₁, hV₂, hv₁, hv₂, hsub₂⟩ := isOpen_prod_iff.mp hW₂ v₁ v₂ hv₁₂
  obtain ⟨r, hr⟩ := hf U₁ U₂ hU₁ ⟨u₁, hu₁⟩ hU₂ ⟨u₂, hu₂⟩ 0
  obtain ⟨x₀, hx₀⟩ := Set.image_inter_nonempty_iff.mp (mem_returnSet_iff.mp (hr 0 le_rfl))
  obtain ⟨s, hs⟩ := hf V₁ V₂ hV₁ ⟨v₁, hv₁⟩ hV₂ ⟨v₂, hv₂⟩ 0
  obtain ⟨y₀, hy₀⟩ := Set.image_inter_nonempty_iff.mp (mem_returnSet_iff.mp (hs 0 le_rfl))
  let U' := U₁ ∩ f^[r] ⁻¹' U₂
  let V' := V₁ ∩ f^[s] ⁻¹' V₂
  have hU' : IsOpen U' := hU₁.inter (hU₂.preimage (hf_cont.iterate r))
  have hV' : IsOpen V' := hV₁.inter (hV₂.preimage (hf_cont.iterate s))
  rcases le_or_gt r s with hrs | hsr
  · obtain ⟨a, ha⟩ := hf U' V' hU' ⟨x₀, hx₀⟩ hV' ⟨y₀, hy₀⟩ (s - r)
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hp₁⟩ := mem_returnSet_iff.mp (ha (s - r) le_rfl)
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hp₂⟩ := mem_returnSet_iff.mp (ha 0 (Nat.zero_le _))
    refine ⟨a + (s - r), (f^[a + (s - r)] x₁, f^[a + (s - r)] (f^[r] x₂)),
      ⟨(x₁, f^[r] x₂), hsub₁ ⟨hx₁.1, hx₂.2⟩, by rw [prodMap_iterate_self, Prod.map_apply]⟩,
      hsub₂ ⟨hp₁.1, ?_⟩⟩
    have hp₂' : f^[s] (f^[a + 0] x₂) ∈ V₂ := hp₂.2
    have heq : a + (s - r) + r = s + (a + 0) := by omega
    dsimp only; rw [← Function.iterate_add_apply, heq, Function.iterate_add_apply]; exact hp₂'
  · obtain ⟨a, ha⟩ := hf U' V' hU' ⟨x₀, hx₀⟩ hV' ⟨y₀, hy₀⟩ (r - s)
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hp₁⟩ := mem_returnSet_iff.mp (ha 0 (Nat.zero_le _))
    obtain ⟨_, ⟨x₂, hx₂, rfl⟩, hp₂⟩ := mem_returnSet_iff.mp (ha (r - s) le_rfl)
    refine ⟨a, (f^[a] x₁, f^[a] (f^[r] x₂)),
      ⟨(x₁, f^[r] x₂), hsub₁ ⟨hx₁.1, hx₂.2⟩, by rw [prodMap_iterate_self, Prod.map_apply]⟩,
      hsub₂ ⟨hp₁.1, ?_⟩⟩
    have hp₂' : f^[s] (f^[a + (r - s)] x₂) ∈ V₂ := hp₂.2
    have heq : a + r = s + (a + (r - s)) := by omega
    dsimp only; rw [← Function.iterate_add_apply, heq, Function.iterate_add_apply]; exact hp₂'

private lemma isTopologicallyWeaklyMixing_pi_box {f : X → X}
    (hf : IsTopologicallyWeaklyMixing f) (hf_cont : Continuous f) :
    ∀ (m : ℕ) (U V : Fin (m + 1) → Set X),
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → (∀ i, IsOpen (V i) ∧ (V i).Nonempty) →
      ∃ n : ℕ, ∀ i : Fin (m + 1), (f^[n] '' U i ∩ V i).Nonempty := by
  intro m
  induction m with
  | zero =>
    intro U V hU hV
    obtain ⟨n, hn⟩ := isTopologicallyTransitive_iff.mp hf.isTopologicallyTransitive
      (U 0) (V 0) (hU 0).1 (hU 0).2 (hV 0).1 (hV 0).2
    exact ⟨n, fun i ↦ (Fin.eq_zero i).symm ▸ hn⟩
  | succ m ih =>
    intro U V hU hV
    let j1 : Fin (m + 2) := (0 : Fin (m + 1)).succ
    obtain ⟨r, ⟨x₁, y₁⟩, ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmap⟩, hx₁, hy₁⟩ :=
      (isTopologicallyTransitive_iff.mp (isTopologicallyWeaklyMixing_iff.mp hf))
        (U 0 ×ˢ V 0) (U j1 ×ˢ V j1)
        ((hU 0).1.prod (hV 0).1) ((hU 0).2.prod (hV 0).2)
        ((hU j1).1.prod (hV j1).1) ((hU j1).2.prod (hV j1).2)
    rw [prodMap_iterate_self, Prod.map_apply, Prod.mk.injEq] at hmap
    let U' := U 0 ∩ f^[r] ⁻¹' U j1
    let V' := V 0 ∩ f^[r] ⁻¹' V j1
    have hU' : IsOpen U' ∧ U'.Nonempty :=
      ⟨(hU 0).1.inter ((hU j1).1.preimage (hf_cont.iterate r)), ⟨u₀, hu₀, by simpa [hmap.1]⟩⟩
    have hV' : IsOpen V' ∧ V'.Nonempty :=
      ⟨(hV 0).1.inter ((hV j1).1.preimage (hf_cont.iterate r)), ⟨v₀, hv₀, by simpa [hmap.2]⟩⟩
    obtain ⟨n, hn⟩ := ih (Fin.cases U' fun j ↦ U j.succ.succ) (Fin.cases V' fun j ↦ V j.succ.succ)
      (Fin.cases hU' fun j ↦ hU j.succ.succ) (Fin.cases hV' fun j ↦ hV j.succ.succ)
    refine ⟨n, fun i ↦ Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun j ↦ hn j.succ) a) i⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hn 0; exact ⟨f^[n] x, ⟨x, hx.1, rfl⟩, hy.1⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hn 0
      refine ⟨f^[n] (f^[r] x), ⟨f^[r] x, hx.2, rfl⟩, ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_comm n r, Function.iterate_add_apply]; exact hy.2

/-- **Furstenberg's $2$-implies-$k$ transitivity theorem**: if a continuous map $f : X \to X$ is
topologically weakly mixing, then for every $k \ge 1$ the $k$-fold diagonal product map on
$\mathrm{Fin}\ k \to X$ is topologically transitive. -/
theorem IsTopologicallyWeaklyMixing.isTopologicallyTransitive_pi {f : X → X}
    (hf : IsTopologicallyWeaklyMixing f) (hf_cont : Continuous f) (k : ℕ) (hk : 1 ≤ k) :
    IsTopologicallyTransitive (fun (x : Fin k → X) (i : Fin k) ↦ f (x i)) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [isTopologicallyTransitive_iff]
  intro W₁ W₂ hW₁ ⟨u, hu⟩ hW₂ ⟨v, hv⟩
  obtain ⟨IU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hW₁ u hu
  obtain ⟨IV, tV, htV, hsubV⟩ := isOpen_pi_iff.mp hW₂ v hv
  let U : Fin (m + 1) → Set X := fun i ↦ if i ∈ IU then tU i else Set.univ
  let V : Fin (m + 1) → Set X := fun i ↦ if i ∈ IV then tV i else Set.univ
  have hU : ∀ i, IsOpen (U i) ∧ (U i).Nonempty := fun i ↦ by
    dsimp only [U]; split_ifs with hi
    exacts [⟨(htU i hi).1, ⟨u i, (htU i hi).2⟩⟩, ⟨isOpen_univ, ⟨u i, Set.mem_univ _⟩⟩]
  have hV : ∀ i, IsOpen (V i) ∧ (V i).Nonempty := fun i ↦ by
    dsimp only [V]; split_ifs with hi
    exacts [⟨(htV i hi).1, ⟨v i, (htV i hi).2⟩⟩, ⟨isOpen_univ, ⟨v i, Set.mem_univ _⟩⟩]
  obtain ⟨n, hn⟩ := isTopologicallyWeaklyMixing_pi_box hf hf_cont m U V hU hV
  choose x hx using fun i ↦ Set.image_inter_nonempty_iff.mp (hn i)
  refine ⟨n, _, ⟨x, hsubU fun i hi ↦ ?_, rfl⟩, hsubV fun i hi ↦ ?_⟩
  · have hxi := (hx i).1; simp only [U, Finset.mem_coe.mp hi, ↓reduceIte] at hxi; exact hxi
  · rw [piMap_iterate_apply]
    have hxi : f^[n] (x i) ∈ V i := (hx i).2
    simp only [V, Finset.mem_coe.mp hi, ↓reduceIte] at hxi; exact hxi

private lemma denseRange_iterate_of_continuous {f : X → X}
    (hf_cont : Continuous f) (hf_dense : DenseRange f) (j : ℕ) : DenseRange (f^[j]) := by
  induction j with
  | zero => simpa using denseRange_id
  | succ j ih => rw [Function.iterate_succ']; exact hf_dense.comp ih hf_cont

/-- Every continuous, topologically weakly mixing map $f : X \to X$ with dense range has long
return intervals. -/
theorem IsTopologicallyWeaklyMixing.hasLongReturnIntervals_of_dense_range {f : X → X}
    (hf : IsTopologicallyWeaklyMixing f) (hf_cont : Continuous f) (hf_dense : DenseRange f) :
    HasLongReturnIntervals f := by
  rw [hasLongReturnIntervals_iff]
  intro U V hU ⟨u₀, hu₀⟩ hV hVne L
  let W₁ : Set (Fin (L + 1) → X) := Set.pi Set.univ fun _ ↦ U
  let W₂ : Set (Fin (L + 1) → X) := Set.pi Set.univ fun j ↦ f^[j.val] ⁻¹' V
  have hW₂_ne : W₂.Nonempty := by
    choose y hy using fun j : Fin (L + 1) ↦
      (denseRange_iterate_of_continuous hf_cont hf_dense j.val).inter_open_nonempty V hV hVne
    choose w hw using fun j : Fin (L + 1) ↦ (hy j).2
    exact ⟨w, fun j _ ↦ show f^[j.val] (w j) ∈ V from hw j ▸ (hy j).1⟩
  obtain ⟨a, _, ⟨x, hxW₁, rfl⟩, hxW₂⟩ :=
    isTopologicallyTransitive_iff.mp (hf.isTopologicallyTransitive_pi hf_cont (L + 1)
      (Nat.succ_pos L)) W₁ W₂ (isOpen_set_pi Set.finite_univ fun _ _ ↦ hU)
      ⟨fun _ ↦ u₀, fun _ _ ↦ hu₀⟩
      (isOpen_set_pi Set.finite_univ fun j _ ↦ hV.preimage (hf_cont.iterate j.val)) hW₂_ne
  refine ⟨a, fun j hj ↦ mem_returnSet_iff.mpr ?_⟩
  let i : Fin (L + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hm : f^[j] (f^[a] (x i)) ∈ V := by simpa [piMap_iterate_apply] using hxW₂ i (Set.mem_univ i)
  refine ⟨f^[a + j] (x i), ⟨x i, hxW₁ i (Set.mem_univ i), rfl⟩, ?_⟩
  rwa [Nat.add_comm, Function.iterate_add_apply]

end TopologicalReturnSets

section CLMWeakMixing

private lemma denseRange_of_isTopologicallyTransitive_clm {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsTopologicallyTransitive (⇑T)) :
    DenseRange (⇑T) := by
  by_cases hnt : Nontrivial X
  · have : PerfectSpace X := perfectSpace_of_module 𝕜 X
    have hneg : (fun a : X ↦ -a) = fun a : X ↦ (-1 : 𝕜) • a :=
      funext fun a ↦ (neg_one_smul 𝕜 a).symm
    have : ContinuousNeg X := ⟨by rw [hneg]; exact continuous_const.smul continuous_id⟩
    have : IsTopologicalAddGroup X := ⟨⟩
    have : T2Space X := IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr isClosed_singleton
    refine dense_iff_inter_open.mpr fun W hW ⟨w₁, hw₁⟩ ↦ ?_
    obtain ⟨w₂, ⟨hw₂W, _⟩, hw₂_ne⟩ :=
      preperfect_iff_nhds.mp hW.preperfect w₁ hw₁ W (hW.mem_nhds hw₁)
    obtain ⟨U₀, V₀, hU₀, hV₀, hw₁U₀, hw₂V₀, hdisj⟩ := t2_separation hw₂_ne.symm
    obtain ⟨n, y, ⟨u, hu, heq⟩, hv⟩ :=
      isTopologicallyTransitive_iff.mp hT (W ∩ U₀) (W ∩ V₀)
        (hW.inter hU₀) ⟨w₁, hw₁, hw₁U₀⟩ (hW.inter hV₀) ⟨w₂, hw₂W, hw₂V₀⟩
    cases n with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at heq
      exact absurd (heq ▸ hv.2) (Set.disjoint_left.mp hdisj hu.2)
    | succ m =>
      rw [Function.iterate_succ_apply'] at heq
      exact ⟨y, hv.1, ⟨(⇑T)^[m] u, heq⟩⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    exact fun x ↦ subset_closure ⟨x, Subsingleton.elim _ _⟩

/-- Every topologically weakly mixing continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a
$T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$ has long return
intervals. -/
theorem IsTopologicallyWeaklyMixing.hasLongReturnIntervals_clm {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsTopologicallyWeaklyMixing (⇑T)) :
    HasLongReturnIntervals (⇑T) :=
  hT.hasLongReturnIntervals_of_dense_range T.continuous
    (denseRange_of_isTopologicallyTransitive_clm hT.isTopologicallyTransitive)

/-- On any $T_1$ topological vector space $X$ over a nontrivially normed field $\mathbb{K}$, a
continuous linear operator $T : X \to_L[\mathbb{K}] X$ is topologically weakly mixing if and only
if its return sets contain arbitrarily long intervals. -/
theorem isTopologicallyWeaklyMixing_clm_iff_hasLongReturnIntervals {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] (T : X →L[𝕜] X) :
    IsTopologicallyWeaklyMixing (⇑T) ↔ HasLongReturnIntervals (⇑T) :=
  ⟨IsTopologicallyWeaklyMixing.hasLongReturnIntervals_clm,
    IsTopologicallyWeaklyMixing.of_hasLongReturnIntervals T.continuous⟩

end CLMWeakMixing

end ReturnSetsAndWeakMixing

section StrongAndUltraHypercyclicity

section Definitions

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
strongly hypercyclic if for every nonempty open subset $U \subseteq X$ and every nonzero vector
$x \in X \setminus \{0\}$, there exists $n \in \mathbb{N}$ such that $x \in T^n(U)$. -/
def IsStronglyHypercyclic (T : X →L[𝕜] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, x ≠ 0 → ∃ n : ℕ, x ∈ (T ^ n) '' U

/-- Definitional equality for `Dynamics.IsStronglyHypercyclic`. -/
lemma isStronglyHypercyclic_def (T : X →L[𝕜] X) :
    IsStronglyHypercyclic T =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, x ≠ 0 → ∃ n : ℕ, x ∈ (T ^ n) '' U) := rfl

/-- Equivalence characterizing `Dynamics.IsStronglyHypercyclic`. -/
@[simp, grind =]
lemma isStronglyHypercyclic_iff {T : X →L[𝕜] X} :
    IsStronglyHypercyclic T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, x ≠ 0 → ∃ n : ℕ, x ∈ (T ^ n) '' U := Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
ultra hypercyclic with respect to a sequence $n : \mathbb{N} \to \mathbb{N}$ if for every
nonempty open subset $U \subseteq X$ and every vector $x \in X$, there exists $i \in \mathbb{N}$
such that $x \in T^{n_k}(U)$ for all $k \ge i$. -/
def IsUltraHypercyclicFor (T : X →L[𝕜] X) (n : ℕ → ℕ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, ∃ i : ℕ, ∀ k ≥ i, x ∈ (T ^ n k) '' U

/-- Definitional equality for `Dynamics.IsUltraHypercyclicFor`. -/
lemma isUltraHypercyclicFor_def (T : X →L[𝕜] X) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n =
      (∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X,
        ∃ i : ℕ, ∀ k ≥ i, x ∈ (T ^ n k) '' U) := rfl

/-- Equivalence characterizing `Dynamics.IsUltraHypercyclicFor`. -/
@[simp, grind =]
lemma isUltraHypercyclicFor_iff {T : X →L[𝕜] X} {n : ℕ → ℕ} :
    IsUltraHypercyclicFor T n ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, ∃ i : ℕ, ∀ k ≥ i, x ∈ (T ^ n k) '' U :=
  Iff.rfl

/-- Set-theoretic characterization of `Dynamics.IsUltraHypercyclicFor` via $\bigcup_i \bigcap_{k
\ge i} T^{n_k}(U) = X$. -/
theorem isUltraHypercyclicFor_iff_iUnion_iInter (T : X →L[𝕜] X) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → (⋃ i : ℕ, ⋂ k ≥ i, (T ^ n k) '' U) = Set.univ := by
  simp only [isUltraHypercyclicFor_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, Set.mem_iInter]

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
ultra hypercyclic if there exists a strictly increasing sequence of positive integers
$n : \mathbb{N} \to \mathbb{N}$ such that `Dynamics.IsUltraHypercyclicFor T n`. -/
def IsUltraHypercyclic (T : X →L[𝕜] X) : Prop :=
  ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧ IsUltraHypercyclicFor T n

/-- Definitional equality for `Dynamics.IsUltraHypercyclic`. -/
lemma isUltraHypercyclic_def (T : X →L[𝕜] X) :
    IsUltraHypercyclic T =
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧ IsUltraHypercyclicFor T n) := rfl

/-- Equivalence characterizing `Dynamics.IsUltraHypercyclic`. -/
@[simp, grind =]
lemma isUltraHypercyclic_iff {T : X →L[𝕜] X} :
    IsUltraHypercyclic T ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧ IsUltraHypercyclicFor T n := Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
hypermixing if it is ultra hypercyclic with respect to the full positive sequence
$k \mapsto k + 1$. -/
def IsHypermixing (T : X →L[𝕜] X) : Prop :=
  IsUltraHypercyclicFor T (fun k ↦ k + 1)

/-- Definitional equality for `Dynamics.IsHypermixing`. -/
lemma isHypermixing_def (T : X →L[𝕜] X) :
    IsHypermixing T = IsUltraHypercyclicFor T (fun k ↦ k + 1) := rfl

/-- Equivalence characterizing `Dynamics.IsHypermixing`. -/
@[simp, grind =]
lemma isHypermixing_iff {T : X →L[𝕜] X} :
    IsHypermixing T ↔ IsUltraHypercyclicFor T (fun k ↦ k + 1) := Iff.rfl

/-- Characterization of `Dynamics.IsHypermixing` in terms of eventual inclusion in $T^k(U)$ for
all sufficiently large $k \in \mathbb{N}$. -/
theorem isHypermixing_iff_forall (T : X →L[𝕜] X) :
    IsHypermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → ∀ x : X, ∃ i : ℕ, ∀ k ≥ i, x ∈ (T ^ k) '' U := by
  rw [isHypermixing_iff, isUltraHypercyclicFor_iff]
  refine forall₄_congr fun _ _ _ _ ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, fun k hk ↦ ?_⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, fun k hk ↦ hi (k + 1) (by omega)⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show i + 1 + m = (i + m) + 1 by omega]; exact hi (i + m) (by omega)

/-- A continuous linear operator $T : X \to_L[\mathbb{K}] X$ on a topological module $X$ is
supermixing if for every nonempty open subset $U \subseteq X$, the eventual-image set
$\bigcup_{i \in \mathbb{N}} \bigcap_{n \ge i} T^n(U)$ is dense in $X$. -/
def IsSupermixing (T : X →L[𝕜] X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → Dense (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U)

/-- Definitional equality for `Dynamics.IsSupermixing`. -/
lemma isSupermixing_def (T : X →L[𝕜] X) :
    IsSupermixing T =
      (∀ U : Set X, IsOpen U → U.Nonempty → Dense (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U)) := rfl

/-- Equivalence characterizing `Dynamics.IsSupermixing`. -/
@[simp, grind =]
lemma isSupermixing_iff {T : X →L[𝕜] X} :
    IsSupermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty → Dense (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U) := Iff.rfl

/-- Closure characterization of `Dynamics.IsSupermixing`. -/
theorem isSupermixing_iff_closure_eq_univ (T : X →L[𝕜] X) :
    IsSupermixing T ↔
      ∀ U : Set X, IsOpen U → U.Nonempty →
        closure (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U) = Set.univ := by
  simp only [isSupermixing_iff, dense_iff_closure_eq]

end Definitions

section Implications

section MonoidModule

variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]

/-- Every hypermixing continuous linear operator is ultra hypercyclic. -/
theorem IsHypermixing.isUltraHypercyclic {T : X →L[𝕜] X} (hT : IsHypermixing T) :
    IsUltraHypercyclic T :=
  isUltraHypercyclic_iff.mpr
    ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, Nat.succ_pos, isHypermixing_iff.mp hT⟩

/-- Every hypermixing continuous linear operator is supermixing. -/
theorem IsHypermixing.isSupermixing {T : X →L[𝕜] X} (hT : IsHypermixing T) :
    IsSupermixing T := by
  rw [isSupermixing_iff]
  intro U hU hUne
  have huniv : (⋃ i : ℕ, ⋂ n ≥ i, (T ^ n) '' U) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_univ, iff_true]
    exact (isHypermixing_iff_forall T).mp hT U hU hUne x
  rw [huniv]; exact dense_univ

/-- Every hypermixing continuous linear operator has long return intervals. -/
theorem IsHypermixing.hasLongReturnIntervals {T : X →L[𝕜] X} (hT : IsHypermixing T) :
    HasLongReturnIntervals (⇑T) := by
  rw [hasLongReturnIntervals_iff]
  intro U V hU hUne _ ⟨v, hv⟩ L
  obtain ⟨i, hi⟩ := (isHypermixing_iff_forall T).mp hT U hU hUne v
  exact ⟨i, fun j _ ↦ (returnSet_clm_eq T U V (i + j)).mpr
    ⟨v, hi (i + j) (Nat.le_add_right i j), hv⟩⟩

/-- Every supermixing continuous linear operator is topologically mixing. -/
theorem IsSupermixing.isTopologicallyMixing {T : X →L[𝕜] X} (hT : IsSupermixing T) :
    IsTopologicallyMixing (⇑T) := by
  rw [isTopologicallyMixing_clm_iff]
  intro U V hU hUne hV hVne
  obtain ⟨v, hvV, hvU⟩ := (isSupermixing_iff.mp hT U hU hUne).inter_open_nonempty V hV hVne
  simp only [Set.mem_iUnion, Set.mem_iInter] at hvU
  obtain ⟨N, hN⟩ := hvU
  exact ⟨N, fun n hn ↦ ⟨v, hN n hn, hvV⟩⟩

/-- If $T : X \to_L[\mathbb{K}] X$ is ultra hypercyclic with respect to $n : \mathbb{N} \to
\mathbb{N}$ and $n_k > 0$ for infinitely many $k$, then $T$ is surjective. -/
theorem IsUltraHypercyclicFor.surjective {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) (hn : ∃ᶠ k : ℕ in Filter.atTop, 0 < n k) :
    Function.Surjective T := by
  intro y
  obtain ⟨i, hi⟩ := isUltraHypercyclicFor_iff.mp hT Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩ y
  obtain ⟨k, hki, hkpos⟩ := Filter.frequently_atTop.mp hn i
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  obtain ⟨u, _, hu⟩ := hi k hki
  rw [hm, clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate] at hu
  exact ⟨(T ^ m) u, hu⟩

/-- Every ultra hypercyclic continuous linear operator is surjective. -/
theorem IsUltraHypercyclic.surjective {T : X →L[𝕜] X} (hT : IsUltraHypercyclic T) :
    Function.Surjective T :=
  let ⟨_, _, hpos, hn⟩ := isUltraHypercyclic_iff.mp hT
  hn.surjective (Filter.Eventually.of_forall hpos).frequently

/-- Every operator satisfying `Dynamics.IsUltraHypercyclicFor T n` is strongly hypercyclic. -/
theorem IsUltraHypercyclicFor.isStronglyHypercyclic {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) : IsStronglyHypercyclic T := fun U hU hUne x _ ↦
  let ⟨i, hi⟩ := isUltraHypercyclicFor_iff.mp hT U hU hUne x; ⟨n i, hi i le_rfl⟩

/-- Every ultra hypercyclic continuous linear operator is strongly hypercyclic. -/
theorem IsUltraHypercyclic.isStronglyHypercyclic {T : X →L[𝕜] X} (hT : IsUltraHypercyclic T) :
    IsStronglyHypercyclic T :=
  let ⟨_, _, _, hn⟩ := isUltraHypercyclic_iff.mp hT; hn.isStronglyHypercyclic

/-- On any $T_1$ topological module $X$, every strongly hypercyclic continuous linear operator
$T : X \to_L[\mathbb{K}] X$ is surjective. -/
theorem IsStronglyHypercyclic.surjective [T1Space X] {T : X →L[𝕜] X}
    (hT : IsStronglyHypercyclic T) : Function.Surjective T := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, hy ▸ map_zero T⟩
  · obtain ⟨n, u, hu, heq⟩ := isStronglyHypercyclic_iff.mp hT ({y}ᶜ)
      isClosed_singleton.isOpen_compl ⟨0, by simp [Ne.symm hy]⟩ y hy
    cases n with
    | zero => simp only [pow_zero, one_apply_eq_self] at heq; exact absurd heq hu
    | succ m =>
      rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply', ← clm_pow_apply_eq_iterate]
        at heq
      exact ⟨(T ^ m) u, heq⟩

/-- On any $T_1$ topological module $X$, every operator satisfying
`Dynamics.IsUltraHypercyclicFor T n` is surjective without assumptions on $n$. -/
theorem IsUltraHypercyclicFor.surjective_of_t1 [T1Space X] {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) : Function.Surjective T :=
  hT.isStronglyHypercyclic.surjective

/-- Every operator satisfying `Dynamics.IsUltraHypercyclicFor T n` is topologically weakly
mixing. -/
theorem IsUltraHypercyclicFor.isTopologicallyWeaklyMixing {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) : IsTopologicallyWeaklyMixing (⇑T) := by
  rw [isTopologicallyWeaklyMixing_iff, isTopologicallyTransitive_iff]
  intro W₁ W₂ hW₁ ⟨⟨u₁, u₂⟩, hu₁₂⟩ hW₂ ⟨⟨v₁, v₂⟩, hv₁₂⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₁, hu₂, hsub₁⟩ := isOpen_prod_iff.mp hW₁ u₁ u₂ hu₁₂
  obtain ⟨V₁, V₂, hV₁, hV₂, hv₁, hv₂, hsub₂⟩ := isOpen_prod_iff.mp hW₂ v₁ v₂ hv₁₂
  obtain ⟨i₁, hi₁⟩ := isUltraHypercyclicFor_iff.mp hT U₁ hU₁ ⟨u₁, hu₁⟩ v₁
  obtain ⟨i₂, hi₂⟩ := isUltraHypercyclicFor_iff.mp hT U₂ hU₂ ⟨u₂, hu₂⟩ v₂
  obtain ⟨a₁, ha₁U, ha₁eq⟩ := hi₁ (max i₁ i₂) (le_max_left _ _)
  obtain ⟨a₂, ha₂U, ha₂eq⟩ := hi₂ (max i₁ i₂) (le_max_right _ _)
  refine ⟨n (max i₁ i₂), (v₁, v₂), ⟨(a₁, a₂), hsub₁ ⟨ha₁U, ha₂U⟩, ?_⟩, hsub₂ ⟨hv₁, hv₂⟩⟩
  rw [prodMap_iterate_self, Prod.map_apply, ← clm_pow_apply_eq_iterate,
    ← clm_pow_apply_eq_iterate, ha₁eq, ha₂eq]

/-- Every ultra hypercyclic continuous linear operator is topologically weakly mixing. -/
theorem IsUltraHypercyclic.isTopologicallyWeaklyMixing {T : X →L[𝕜] X}
    (hT : IsUltraHypercyclic T) : IsTopologicallyWeaklyMixing (⇑T) :=
  let ⟨_, _, _, hn⟩ := isUltraHypercyclic_iff.mp hT; hn.isTopologicallyWeaklyMixing

end MonoidModule

section StronglyHypercyclicTransitive

/-- On a topological vector space over a nontrivially normed field $\mathbb{K}$ with continuous
scalar multiplication, every strongly hypercyclic continuous linear operator is topologically
transitive. -/
theorem IsStronglyHypercyclic.isTopologicallyTransitive {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommMonoid X] [Module 𝕜 X] [TopologicalSpace X]
    [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} (hT : IsStronglyHypercyclic T) :
    IsTopologicallyTransitive (⇑T) := by
  rw [isTopologicallyTransitive_clm_iff]
  intro U V hU hUne hV ⟨v, hv⟩
  by_cases hnt : Nontrivial X
  · by_cases hv0 : v = 0
    · subst hv0
      obtain ⟨w, hw0⟩ := exists_ne (0 : X)
      obtain ⟨r, hr0, hr1⟩ := NormedField.exists_norm_lt_one 𝕜
      have hlim : Filter.Tendsto (fun k : ℕ ↦ r ^ k • w) Filter.atTop (nhds 0) := by
        simpa only [zero_smul] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr1).smul_const w
      obtain ⟨k, hkV⟩ := (hlim.eventually (hV.mem_nhds hv)).exists
      have hne0 : r ^ k • w ≠ 0 := smul_ne_zero (pow_ne_zero k (norm_pos_iff.mp hr0)) hw0
      obtain ⟨n, hn⟩ := isStronglyHypercyclic_iff.mp hT U hU hUne (r ^ k • w) hne0
      exact ⟨n, r ^ k • w, hn, hkV⟩
    · exact let ⟨n, hn⟩ := isStronglyHypercyclic_iff.mp hT U hU hUne v hv0; ⟨n, v, hn, hv⟩
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨u, hu⟩ := hUne; exact ⟨0, v, ⟨u, hu, Subsingleton.elim _ _⟩, hv⟩

/-- On a second-countable Baire topological vector space over a nontrivially normed field
$\mathbb{K}$ with continuous scalar multiplication, every strongly hypercyclic continuous linear
operator is hypercyclic. -/
theorem IsStronglyHypercyclic.isHypercyclic {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [ContinuousSMul 𝕜 X] [SecondCountableTopology X] [BaireSpace X]
    {T : X →L[𝕜] X} (hT : IsStronglyHypercyclic T) :
    IsHypercyclic T :=
  hT.isTopologicallyTransitive.isHypercyclic

/-- On any $T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$, every
operator satisfying `Dynamics.IsUltraHypercyclicFor T n` has long return intervals. -/
theorem IsUltraHypercyclicFor.hasLongReturnIntervals {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) :
    HasLongReturnIntervals (⇑T) :=
  hT.isTopologicallyWeaklyMixing.hasLongReturnIntervals_clm

/-- On any $T_1$ topological vector space over a nontrivially normed field $\mathbb{K}$, every
ultra hypercyclic continuous linear operator has long return intervals. -/
theorem IsUltraHypercyclic.hasLongReturnIntervals {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [T1Space X] [ContinuousAdd X] [ContinuousSMul 𝕜 X] {T : X →L[𝕜] X}
    (hT : IsUltraHypercyclic T) :
    HasLongReturnIntervals (⇑T) :=
  hT.isTopologicallyWeaklyMixing.hasLongReturnIntervals_clm

end StronglyHypercyclicTransitive

end Implications

end StrongAndUltraHypercyclicity

section KernelCriterionAndNonInjectivity

private lemma clm_pow_iterate_rightInverse {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] {T : X →L[𝕜] X} {S : X → X}
    (hS : Function.RightInverse S T) (m : ℕ) (x : X) :
    (T ^ m) (S^[m] x) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, Function.iterate_succ_apply',
      hS _, ← clm_pow_apply_eq_iterate, ih]

private def lastLeIdx (M : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if M (r + 1) ≤ k then r + 1 else lastLeIdx M k r

private lemma apply_lastLeIdx_le {M : ℕ → ℕ} {k : ℕ} (h0 : M 0 ≤ k) (r : ℕ) :
    M (lastLeIdx M k r) ≤ k := by
  induction r with
  | zero => exact h0
  | succ r ih => dsimp only [lastLeIdx]; split_ifs with h <;> [exact h; exact ih]

private lemma le_lastLeIdx {M : ℕ → ℕ} {k j r : ℕ} (hj : j ≤ r) (hM : M j ≤ k) :
    j ≤ lastLeIdx M k r := by
  induction r with
  | zero => exact (Nat.le_zero.mp hj).symm ▸ le_rfl
  | succ r ih =>
    dsimp only [lastLeIdx]; split_ifs with h
    · exact hj
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact absurd hM h
      · exact ih (Nat.lt_succ_iff.mp hlt)

private def threshSeq (i : ℕ → ℕ) : ℕ → ℕ
  | 0 => i 0
  | j + 1 => max (threshSeq i j + 1) (i (j + 1))

private lemma le_threshSeq (i : ℕ → ℕ) (j : ℕ) : i j ≤ threshSeq i j := by
  cases j with | zero => exact le_rfl | succ j => exact le_max_right _ _

private lemma id_le_threshSeq (i : ℕ → ℕ) (j : ℕ) : j ≤ threshSeq i j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_max_left _ _)))

private lemma monotone_threshSeq (i : ℕ → ℕ) : Monotone (threshSeq i) :=
  monotone_nat_of_le_succ fun _ ↦ le_trans (Nat.le_succ _) (le_max_left _ _)

private lemma isUltraHypercyclicFor_mp_ker_tendsto {𝕜 X : Type*} [Semiring 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [FirstCountableTopology X] {T : X →L[𝕜] X}
    {S : X → X} (hS : Function.RightInverse S T) {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) (x y : X) :
    ∃ u : ℕ → X, (∀ k : ℕ, u k ∈ LinearMap.ker ((T ^ n k).toLinearMap)) ∧
      Filter.Tendsto (fun k : ℕ ↦ (S^[n k]) x + u k) Filter.atTop (nhds y) := by
  classical
  obtain ⟨B, hB⟩ := (nhds y).exists_antitone_basis
  let U : ℕ → Set X := fun j ↦ interior (B j)
  have hU_anti : Antitone U := fun _ _ hij ↦ interior_mono (hB.antitone hij)
  choose i hi using fun j : ℕ ↦ isUltraHypercyclicFor_iff.mp hT (U j) isOpen_interior
    ⟨y, mem_interior_iff_mem_nhds.mpr (hB.mem j)⟩ x
  let M : ℕ → ℕ := threshSeq i
  have hu_ex : ∀ k : ℕ, ∃ u_k : X, u_k ∈ LinearMap.ker ((T ^ n k).toLinearMap) ∧
      (M 0 ≤ k → (S^[n k]) x + u_k ∈ U (lastLeIdx M k k)) := fun k ↦ by
    rcases le_or_gt (M 0) k with hk | hk
    · obtain ⟨v, hvU, hTv⟩ :=
        hi (lastLeIdx M k k) k (le_trans (le_threshSeq i _) (apply_lastLeIdx_le hk k))
      refine ⟨v - (S^[n k]) x, ?_, fun _ ↦ by simpa using hvU⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      rw [hTv, clm_pow_iterate_rightInverse hS (n k) x, sub_self]
    · exact ⟨0, by simp, fun h ↦ absurd h (not_le_of_gt hk)⟩
  choose u hu_ker hu_mem using hu_ex
  refine ⟨u, hu_ker, hB.toHasBasis.tendsto_right_iff.mpr fun j₀ _ ↦
    Filter.eventually_atTop.mpr ⟨M j₀, fun k hk ↦ ?_⟩⟩
  exact interior_subset (hU_anti (le_lastLeIdx (le_trans (id_le_threshSeq i j₀) hk) hk)
    (hu_mem k (le_trans (monotone_threshSeq i (Nat.zero_le j₀)) hk)))

/-- **Kernel-convergence characterization of ultra hypercyclicity**: on a first-countable
topological vector space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, if $S : X \to X$
is a right inverse of $T : X \to_L[\mathbb{K}] X$, then $T$ is ultra hypercyclic along
$(n_k)_{k \in \mathbb{N}}$ if and only if for every nonzero $x \in X \setminus \{0\}$ and every
$y \in X$, there exists a sequence $(u_k)_{k \in \mathbb{N}}$ with $u_k \in \ker(T^{n_k})$ such
that $S^{[n_k]}(x) + u_k \to y$ as $k \to \infty$. -/
theorem isUltraHypercyclicFor_iff_exists_ker_tendsto {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
    [FirstCountableTopology X] {T : X →L[𝕜] X} {S : X → X}
    (hS : Function.RightInverse S T) (n : ℕ → ℕ) :
    IsUltraHypercyclicFor T n ↔
      ∀ x : X, x ≠ 0 → ∀ y : X,
        ∃ u : ℕ → X, (∀ k : ℕ, u k ∈ LinearMap.ker ((T ^ n k).toLinearMap)) ∧
          Filter.Tendsto (fun k : ℕ ↦ (S^[n k]) x + u k) Filter.atTop (nhds y) := by
  refine ⟨fun hT x _ y ↦ isUltraHypercyclicFor_mp_ker_tendsto hS hT x y, fun h ↦ ?_⟩
  rw [isUltraHypercyclicFor_iff]; intro U hU ⟨y, hyU⟩ x
  by_cases hx : x = 0
  · subst hx; by_cases hnt : Nontrivial X
    · obtain ⟨z, hz⟩ := exists_ne (0 : X)
      obtain ⟨u₁, hu₁_ker, hlim₁⟩ := h z hz y
      obtain ⟨u₂, hu₂_ker, hlim₂⟩ := h (-z) (neg_ne_zero.mpr hz) y
      have hlim : Filter.Tendsto
          (fun k : ℕ ↦ (2 : 𝕜)⁻¹ • (((S^[n k]) z + u₁ k) + ((S^[n k]) (-z) + u₂ k)))
          Filter.atTop (nhds y) := by
        simpa only [← two_smul 𝕜 y, inv_smul_smul₀ (two_ne_zero : (2 : 𝕜) ≠ 0) y] using
          (hlim₁.add hlim₂).const_smul (2 : 𝕜)⁻¹
      obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp (hlim.eventually (hU.mem_nhds hyU))
      refine ⟨i, fun k hk ↦ ⟨_, hi k hk, ?_⟩⟩
      have hk1 : (T ^ n k) (u₁ k) = 0 := LinearMap.mem_ker.mp (hu₁_ker k)
      have hk2 : (T ^ n k) (u₂ k) = 0 := LinearMap.mem_ker.mp (hu₂_ker k)
      rw [map_smul, map_add, map_add, map_add, hk1, hk2, add_zero, add_zero,
        clm_pow_iterate_rightInverse hS (n k) z,
        clm_pow_iterate_rightInverse hS (n k) (-z), add_neg_cancel, smul_zero]
    · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨0, fun _ _ ↦ ⟨y, hyU, Subsingleton.elim _ _⟩⟩
  · obtain ⟨u, hu_ker, hlim⟩ := h x hx y
    obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp (hlim.eventually (hU.mem_nhds hyU))
    refine ⟨i, fun k hk ↦ ⟨(S^[n k]) x + u k, hi k hk, ?_⟩⟩
    have hker : (T ^ n k) (u k) = 0 := LinearMap.mem_ker.mp (hu_ker k)
    rw [map_add, hker, add_zero, clm_pow_iterate_rightInverse hS (n k) x]

/-- No injective continuous linear operator on a nontrivial $T_1$ topological module satisfies
`Dynamics.IsUltraHypercyclicFor T n`. -/
theorem IsUltraHypercyclicFor.not_injective {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [Nontrivial X] [T1Space X] {T : X →L[𝕜] X} {n : ℕ → ℕ}
    (hT : IsUltraHypercyclicFor T n) : ¬ Function.Injective T := by
  intro hinj; obtain ⟨z, hz⟩ := exists_ne (0 : X)
  obtain ⟨i, hi⟩ :=
    isUltraHypercyclicFor_iff.mp hT ({0}ᶜ) isClosed_singleton.isOpen_compl ⟨z, hz⟩ 0
  obtain ⟨u, hu, hu0⟩ := hi i le_rfl
  have hinj_iter : Function.Injective (T ^ n i) := fun a b hab ↦ by
    rw [clm_pow_apply_eq_iterate, clm_pow_apply_eq_iterate] at hab; exact hinj.iterate (n i) hab
  exact hu (hinj_iter (hu0.trans (map_zero (T ^ n i)).symm))

/-- No ultra hypercyclic continuous linear operator on a nontrivial $T_1$ topological module is
injective. -/
theorem IsUltraHypercyclic.not_injective {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] [TopologicalSpace X] [Nontrivial X] [T1Space X] {T : X →L[𝕜] X}
    (hT : IsUltraHypercyclic T) : ¬ Function.Injective T :=
  let ⟨_, _, _, hn⟩ := isUltraHypercyclic_iff.mp hT; hn.not_injective

end KernelCriterionAndNonInjectivity

section Witnesses

private def seqLeftShift : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (j + 1)

private lemma seqLeftShift_pow_apply (k : ℕ) (x : ℕ → ℝ) (j : ℕ) :
    (seqLeftShift ^ k) x j = x (j + k) := by
  induction k generalizing x j with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [seqLeftShift, Nat.add_assoc]

private lemma isHypermixing_seqLeftShift : IsHypermixing seqLeftShift := by
  rw [isHypermixing_iff, isUltraHypercyclicFor_iff]
  intro U hU ⟨u, hu⟩ x
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hU u hu
  refine ⟨I.sup id + 1, fun k hk ↦ ?_⟩
  let w : ℕ → ℝ := fun j ↦ if j < k + 1 then u j else x (j - (k + 1))
  refine ⟨w, hsub fun j hj ↦ ?_, ?_⟩
  · have hlt : j < k + 1 := by have hle : j ≤ I.sup id := Finset.le_sup (f := id) hj; omega
    dsimp only [w]; rw [ite_eq_left hlt]; exact (ht j hj).2
  · ext j; have hge : ¬ j + (k + 1) < k + 1 := by omega
    rw [seqLeftShift_pow_apply]; dsimp only [w]; rw [ite_eq_right hge, Nat.add_sub_cancel]

private def twoSmulId : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma twoSmulId_pow_apply (k : ℕ) (x : ℝ) : (twoSmulId ^ k) x = (2 : ℝ) ^ k * x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [clm_pow_apply_eq_iterate, Function.iterate_succ_apply, ← clm_pow_apply_eq_iterate, ih]
    simp [twoSmulId, pow_succ, mul_assoc]

private lemma twoSmulId_ne_zero : twoSmulId ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) h0; simp [twoSmulId] at h1

private lemma twoSmulId_ne_id : twoSmulId ≠ ContinuousLinearMap.id ℝ ℝ := fun hid ↦ by
  have h1 := congrArg (fun S : ℝ →L[ℝ] ℝ ↦ S 1) hid; simp [twoSmulId] at h1

private lemma not_isStronglyHypercyclic_twoSmulId : ¬ IsStronglyHypercyclic twoSmulId := by
  rw [isStronglyHypercyclic_iff]; intro h
  obtain ⟨n, u, hu, heq⟩ :=
    h (Set.Ioi (0 : ℝ)) isOpen_Ioi ⟨1, by norm_num⟩ (-1 : ℝ) (by norm_num)
  rw [twoSmulId_pow_apply] at heq
  have hpos : 0 < (2 : ℝ) ^ n * u := mul_pos (by positivity) hu; linarith

private lemma not_isTopologicallyTransitive_twoSmulId :
    ¬ IsTopologicallyTransitive (⇑twoSmulId) := by
  rw [isTopologicallyTransitive_clm_iff]; intro h
  obtain ⟨n, _, ⟨x, hx, rfl⟩, hy⟩ :=
    h (Set.Iio (0 : ℝ)) (Set.Ioi (0 : ℝ)) isOpen_Iio ⟨-1, by norm_num⟩ isOpen_Ioi ⟨1, by norm_num⟩
  simp only [Set.mem_Iio, Set.mem_Ioi, twoSmulId_pow_apply] at hx hy
  exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le) hy

/-- Joint `[Nontrivial]` realization of hypermixing, ultra hypercyclicity, supermixing,
weak mixing with long return intervals, and strong hypercyclicity on $\mathbb{R}^{\mathbb{N}}$. -/
theorem exists_nontrivial_isHypermixing_clm :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (_ : T1Space X) (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X)
      (_ : SecondCountableTopology X) (_ : BaireSpace X) (T : X →L[ℝ] X),
      IsHypermixing T ∧ IsUltraHypercyclic T ∧ IsSupermixing T ∧
        IsTopologicallyWeaklyMixing (⇑T) ∧ HasLongReturnIntervals (⇑T) ∧
        IsStronglyHypercyclic T ∧ ¬ Function.Injective T ∧ Function.Surjective T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (by
      have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace ℝ :=
        PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace
      have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (ℕ → ℝ) :=
        TopologicalSpace.IsCompletelyPseudoMetrizableSpace.pi_countable
      exact BaireSpace.of_completelyPseudoMetrizable),
    seqLeftShift,
    isHypermixing_seqLeftShift, isHypermixing_seqLeftShift.isUltraHypercyclic,
    isHypermixing_seqLeftShift.isSupermixing,
    isHypermixing_seqLeftShift.isUltraHypercyclic.isTopologicallyWeaklyMixing,
    isHypermixing_seqLeftShift.hasLongReturnIntervals,
    isHypermixing_seqLeftShift.isUltraHypercyclic.isStronglyHypercyclic,
    isHypermixing_seqLeftShift.isUltraHypercyclic.not_injective,
    isHypermixing_seqLeftShift.isUltraHypercyclic.surjective⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsHypermixing`. -/
theorem exists_isHypermixing : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
    (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsHypermixing T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isHypermixing_seqLeftShift⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsHypermixing`. -/
theorem exists_not_isHypermixing : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
    (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsHypermixing T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, twoSmulId, twoSmulId_ne_zero,
    twoSmulId_ne_id,
    fun h ↦ not_isStronglyHypercyclic_twoSmulId h.isUltraHypercyclic.isStronglyHypercyclic⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsUltraHypercyclic`. -/
theorem exists_isUltraHypercyclic : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsUltraHypercyclic T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isHypermixing_seqLeftShift.isUltraHypercyclic⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsUltraHypercyclic`. -/
theorem exists_not_isUltraHypercyclic : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
    (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsUltraHypercyclic T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, twoSmulId, twoSmulId_ne_zero,
    twoSmulId_ne_id, fun h ↦ not_isStronglyHypercyclic_twoSmulId h.isStronglyHypercyclic⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsSupermixing`. -/
theorem exists_isSupermixing : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
    (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsSupermixing T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isHypermixing_seqLeftShift.isSupermixing⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsSupermixing`. -/
theorem exists_not_isSupermixing : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
    (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsSupermixing T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, twoSmulId, twoSmulId_ne_zero,
    twoSmulId_ne_id, fun h ↦ not_isTopologicallyTransitive_twoSmulId
      h.isTopologicallyMixing.isTopologicallyTransitive⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.IsStronglyHypercyclic`. -/
theorem exists_isStronglyHypercyclic : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X), IsStronglyHypercyclic T :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, seqLeftShift,
    isHypermixing_seqLeftShift.isUltraHypercyclic.isStronglyHypercyclic⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.IsStronglyHypercyclic`. -/
theorem exists_not_isStronglyHypercyclic : ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X)
    (_ : Module ℝ X) (_ : TopologicalSpace X) (T : X →L[ℝ] X) (_ : T ≠ 0)
    (_ : T ≠ ContinuousLinearMap.id ℝ X), ¬ IsStronglyHypercyclic T :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, twoSmulId, twoSmulId_ne_zero,
    twoSmulId_ne_id, not_isStronglyHypercyclic_twoSmulId⟩

/-- Positive `[Nontrivial]` witness for `Dynamics.HasLongReturnIntervals`. -/
theorem exists_hasLongReturnIntervals : ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X)
    (f : X → X), HasLongReturnIntervals f :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, ⇑seqLeftShift,
    isHypermixing_seqLeftShift.hasLongReturnIntervals⟩

/-- Negative `[Nontrivial]` witness for `Dynamics.HasLongReturnIntervals`. -/
theorem exists_not_hasLongReturnIntervals : ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X)
    (f : X → X) (_ : f ≠ id), ¬ HasLongReturnIntervals f :=
  ⟨ℝ, inferInstance, inferInstance, ⇑twoSmulId,
    fun h ↦ twoSmulId_ne_id (DFunLike.ext _ _ (congrFun h)),
    fun h ↦ not_isTopologicallyTransitive_twoSmulId
      (IsTopologicallyWeaklyMixing.of_hasLongReturnIntervals
        twoSmulId.continuous h).isTopologicallyTransitive⟩

/-- Boundary counterexample showing that without a $T_1$ separation assumption or infinitely many
positive indices $n_k > 0$, `Dynamics.IsUltraHypercyclicFor T n` with $\exists k,\ 0 < n_k$ does
not imply surjectivity: on $\mathbb{R}$ with the indiscrete topology, $0$ works along $n_0 = 1$,
$n_{k+1} = 0$. -/
theorem exists_isUltraHypercyclicFor_exists_pos_not_surjective :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X) (T : X →L[ℝ] X) (n : ℕ → ℕ),
      IsUltraHypercyclicFor T n ∧ (∃ k : ℕ, 0 < n k) ∧ ¬ Function.Surjective T := by
  let _top : TopologicalSpace ℝ := ⊤
  let T0 : ℝ →L[ℝ] ℝ := { toLinearMap := 0, cont := continuous_top }
  let n : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 0
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, _top, T0, n, ?_, ⟨0, by simp [n]⟩, ?_⟩
  · rw [isUltraHypercyclicFor_iff]
    intro U hU ⟨x, hx⟩ _
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with rfl | rfl
    · exact False.elim hx
    · exact ⟨1, fun k hk ↦ by simp [n, show k ≠ 0 by omega]⟩
  · intro hsurj; obtain ⟨x, hx⟩ := hsurj 1; simp [T0] at hx

end Witnesses

end Dynamics

