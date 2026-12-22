module

public import PaperLib.Topology.Compactness.CountablyParacompact
public import PaperLib.Topology.Compactness.FeeblyCompact
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Nth

/-!
# Near Sequential Compactness, Selective ω-Boundedness, and Fréchet–Urysohn Fans

This module introduces near sequential compactness
(`TopologicalSpace.NearSequentiallyCompactSpace`), selective $\omega$-boundedness
(`TopologicalSpace.SelectivelyOmegaBoundedSpace`), and the Fréchet--Urysohn fan $V(\iota)$
(`TopologicalSpace.FrechetUrysohnFan`), establishes their placement in the classical compactness
hierarchy between sequential compactness, $\omega$-boundedness, total countable compactness,
countable compactness, feeble compactness, and pseudocompactness, proves invariance under
homeomorphisms, continuous surjections, and finite unions $S \cup K$, and verifies that $V(\iota)$
is a zero-dimensional Tychonoff ($T_{3.5}$) Fréchet--Urysohn space whose compact subsets meet only
finitely many fibers.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `TopologicalSpace.NearSequentiallyCompactSpace`,
  `TopologicalSpace.nearSequentiallyCompactSpace_def`,
  `TopologicalSpace.nearSequentiallyCompactSpace_iff`,
  `Homeomorph.nearSequentiallyCompactSpace_iff`,
  `TopologicalSpace.NearSequentiallyCompactSpace.of_surjective`: near sequential compactness and its
  permanence properties.
- `TopologicalSpace.SelectivelyOmegaBoundedSpace`,
  `TopologicalSpace.selectivelyOmegaBoundedSpace_def`,
  `TopologicalSpace.selectivelyOmegaBoundedSpace_iff`,
  `Homeomorph.selectivelyOmegaBoundedSpace_iff`: selective $\omega$-boundedness and its
  homeomorphism invariance.
- `TopologicalSpace.CountablyCompactSpace.toIsPseudocompact`,
  `TopologicalSpace.SeqCompactSpace.toNearSequentiallyCompactSpace`,
  `TopologicalSpace.NearSequentiallyCompactSpace.toSelectivelyOmegaBoundedSpace`,
  `TopologicalSpace.SelectivelyOmegaBoundedSpace.toFeeblyCompactSpace`,
  `TopologicalSpace.SelectivelyOmegaBoundedSpace.toIsPseudocompact`: compactness hierarchy.
- `TopologicalSpace.OmegaBoundedSpace.union`,
  `TopologicalSpace.TotallyCountablyCompactSpace.union`,
  `TopologicalSpace.NearSequentiallyCompactSpace.union`,
  `TopologicalSpace.NearSequentiallyCompactSpace.union_of_seqCompactSpace`,
  `TopologicalSpace.SelectivelyOmegaBoundedSpace.union_of_seqCompactSpace`,
  `TopologicalSpace.SeqCompactSpace.union`,
  `TopologicalSpace.CountablyCompactSpace.union`: preservation under unions $S \cup K$.
- `TopologicalSpace.FrechetUrysohnFan`,
  `TopologicalSpace.instTopologicalSpaceFrechetUrysohnFan`,
  `TopologicalSpace.FrechetUrysohnFan.isOpen_iff`,
  `TopologicalSpace.FrechetUrysohnFan.instZeroDimensionalSpace`,
  `TopologicalSpace.FrechetUrysohnFan.instT2Space`,
  `TopologicalSpace.FrechetUrysohnFan.instT35Space`,
  `TopologicalSpace.FrechetUrysohnFan.instFrechetUrysohnSpace`,
  `TopologicalSpace.FrechetUrysohnFan.isCompact_finite_fibers`: construction and properties of the
  Fréchet--Urysohn fan $V(\iota)$, together with separation witnesses on `unitInterval`, `ℝ`, and
  `FrechetUrysohnFan ι`.

## References

* Saak Gabriyelyan, Evgenii Reznichenko, *Functions on products $X \times Y$ with applications
  to Ascoli spaces, $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces*, arXiv:2507.09670
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology

universe u

namespace TopologicalSpace

private lemma exists_strictMono_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, φ k ∈ S := by
  classical
  have hpred : (Set.ofPred (· ∈ S)).Infinite :=
    (show Set.ofPred (· ∈ S) = S by ext n; exact iff_of_eq Set.mem_ofPred_eq).symm ▸ hS
  exact ⟨Nat.nth (· ∈ S), Nat.nth_strictMono hpred, fun k ↦ Nat.nth_mem_of_infinite hpred k⟩

private lemma infinite_or_infinite_of_union_univ {A B : Set ℕ} (hAB : A ∪ B = univ) :
    A.Infinite ∨ B.Infinite := by
  by_contra h
  push Not at h
  exact infinite_univ (hAB ▸ h.1.union h.2)

/-! ### Near sequential compactness and selective $\omega$-boundedness -/

section Definitions

/-- A topological space $X$ is *near sequentially compact* if every sequence
$(U_n)_{n \in \mathbb{N}}$ of nonempty open subsets of $X$ admits a selection
$x_n \in U_n$ having a convergent subsequence in $X$. -/
@[expose] def NearSequentiallyCompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
    ∃ (x : ℕ → X), (∀ n, x n ∈ U n) ∧
      ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y)

/-- Definitional unfolding of `TopologicalSpace.NearSequentiallyCompactSpace`. -/
theorem nearSequentiallyCompactSpace_def (X : Type*) [TopologicalSpace X] :
    NearSequentiallyCompactSpace X =
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ (x : ℕ → X), (∀ n, x n ∈ U n) ∧
          ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) :=
  rfl

/-- Characterization of `TopologicalSpace.NearSequentiallyCompactSpace`. -/
@[simp, grind =] theorem nearSequentiallyCompactSpace_iff {X : Type*} [TopologicalSpace X] :
    NearSequentiallyCompactSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) →
        ∃ (x : ℕ → X), (∀ n, x n ∈ U n) ∧
          ∃ (y : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) :=
  Iff.rfl

/-- Near sequential compactness coincides with `SelectivelySequentiallyFeeblyCompactSpace`. -/
theorem nearSequentiallyCompactSpace_iff_selectivelySequentiallyFeeblyCompactSpace
    {X : Type*} [TopologicalSpace X] :
    NearSequentiallyCompactSpace X ↔ SelectivelySequentiallyFeeblyCompactSpace X :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_strictMono_tendsto⟩

/-- A topological space $X$ is *selectively $\omega$-bounded* if every pairwise disjoint sequence
$(U_n)_{n \in \mathbb{N}}$ of nonempty open subsets of $X$ admits a strictly increasing subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ and a compact subset $K \subseteq X$ such that
$K \cap U_{\varphi(k)} \neq \emptyset$ for all $k \in \mathbb{N}$. -/
@[expose] def SelectivelyOmegaBoundedSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → Pairwise (Disjoint on U) →
    ∃ (φ : ℕ → ℕ) (K : Set X), StrictMono φ ∧ IsCompact K ∧ ∀ k, (K ∩ U (φ k)).Nonempty

/-- Definitional unfolding of `TopologicalSpace.SelectivelyOmegaBoundedSpace`. -/
theorem selectivelyOmegaBoundedSpace_def (X : Type*) [TopologicalSpace X] :
    SelectivelyOmegaBoundedSpace X =
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → Pairwise (Disjoint on U) →
        ∃ (φ : ℕ → ℕ) (K : Set X), StrictMono φ ∧ IsCompact K ∧ ∀ k, (K ∩ U (φ k)).Nonempty :=
  rfl

/-- Characterization of `TopologicalSpace.SelectivelyOmegaBoundedSpace`. -/
@[simp, grind =] theorem selectivelyOmegaBoundedSpace_iff {X : Type*} [TopologicalSpace X] :
    SelectivelyOmegaBoundedSpace X ↔
      ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) → (∀ n, (U n).Nonempty) → Pairwise (Disjoint on U) →
        ∃ (φ : ℕ → ℕ) (K : Set X), StrictMono φ ∧ IsCompact K ∧ ∀ k, (K ∩ U (φ k)).Nonempty :=
  Iff.rfl

end Definitions

end TopologicalSpace

namespace Homeomorph

private lemma nearSequentiallyCompactSpace_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : TopologicalSpace.NearSequentiallyCompactSpace X) :
    TopologicalSpace.NearSequentiallyCompactSpace Y := by
  intro U hUo hUne
  obtain ⟨x, hxU, y, φ, hφ, hlim⟩ := hX (fun n ↦ e ⁻¹' U n)
    (fun n ↦ (hUo n).preimage e.continuous)
    (fun n ↦ let ⟨z, hz⟩ := hUne n; ⟨e.symm z, by simpa using hz⟩)
  exact ⟨e ∘ x, hxU, e y, φ, hφ, (e.continuous.tendsto y).comp hlim⟩

/-- Near sequential compactness is invariant under homeomorphisms. -/
theorem nearSequentiallyCompactSpace_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.NearSequentiallyCompactSpace X ↔
      TopologicalSpace.NearSequentiallyCompactSpace Y :=
  ⟨nearSequentiallyCompactSpace_of_homeomorph e,
    nearSequentiallyCompactSpace_of_homeomorph e.symm⟩

private lemma selectivelyOmegaBoundedSpace_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (hX : TopologicalSpace.SelectivelyOmegaBoundedSpace X) :
    TopologicalSpace.SelectivelyOmegaBoundedSpace Y := by
  intro U hUo hUne hdisj
  obtain ⟨φ, K, hφ, hK, hKU⟩ := hX (fun n ↦ e ⁻¹' U n)
    (fun n ↦ (hUo n).preimage e.continuous)
    (fun n ↦ let ⟨z, hz⟩ := hUne n; ⟨e.symm z, by simpa using hz⟩)
    (fun i j hij ↦ (hdisj hij).preimage (e : X → Y))
  refine ⟨φ, e '' K, hφ, hK.image e.continuous, fun k ↦ ?_⟩
  obtain ⟨x, hxK, hxU⟩ := hKU k
  exact ⟨e x, Set.mem_image_of_mem e hxK, hxU⟩

/-- Selective $\omega$-boundedness is invariant under homeomorphisms. -/
theorem selectivelyOmegaBoundedSpace_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.SelectivelyOmegaBoundedSpace X ↔
      TopologicalSpace.SelectivelyOmegaBoundedSpace Y :=
  ⟨selectivelyOmegaBoundedSpace_of_homeomorph e,
    selectivelyOmegaBoundedSpace_of_homeomorph e.symm⟩

end Homeomorph

namespace TopologicalSpace

/-- Continuous surjections preserve near sequential compactness (with no separation axioms). -/
theorem NearSequentiallyCompactSpace.of_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : NearSequentiallyCompactSpace X) {f : X → Y} (hcont : Continuous f)
    (hf : Function.Surjective f) : NearSequentiallyCompactSpace Y := by
  intro U hUo hUne
  obtain ⟨x, hxU, a, φ, hφ, hlim⟩ := hX (fun n ↦ f ⁻¹' U n)
    (fun n ↦ (hUo n).preimage hcont)
    (fun n ↦ let ⟨y, hyU⟩ := hUne n; let ⟨x₀, hx₀⟩ := hf y
      ⟨x₀, show f x₀ ∈ U n from hx₀.symm ▸ hyU⟩)
  exact ⟨f ∘ x, hxU, f a, φ, hφ, (hcont.tendsto a).comp hlim⟩

/-! ### Compactness hierarchy -/

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every countably compact space is pseudocompact. -/
theorem CountablyCompactSpace.toIsPseudocompact [CountablyCompactSpace X] : IsPseudocompact X :=
  FeeblyCompactSpace.toIsPseudocompact

/-- Every sequentially compact space is near sequentially compact. -/
theorem SeqCompactSpace.toNearSequentiallyCompactSpace [SeqCompactSpace X] :
    NearSequentiallyCompactSpace X := fun U _ hUne ↦ by
  choose x hx using hUne
  obtain ⟨y, -, φ, hφ, hlim⟩ := isSeqCompact_univ (fun n ↦ mem_univ (x n))
  exact ⟨x, hx, y, φ, hφ, hlim⟩

/-- Every near sequentially compact space is selectively $\omega$-bounded (with no separation
axioms). -/
theorem NearSequentiallyCompactSpace.toSelectivelyOmegaBoundedSpace
    (h : NearSequentiallyCompactSpace X) : SelectivelyOmegaBoundedSpace X :=
  fun U hUo hUne _ ↦ by
    obtain ⟨x, hxU, y, φ, hφ, hlim⟩ := h U hUo hUne
    refine ⟨φ, insert y (range (x ∘ φ)), hφ, hlim.isCompact_insert_range, fun k ↦ ?_⟩
    exact ⟨x (φ k), Or.inr (mem_range_self k), hxU (φ k)⟩

/-- Every selectively $\omega$-bounded space is feebly compact (with no separation axioms). -/
theorem SelectivelyOmegaBoundedSpace.toFeeblyCompactSpace
    (h : SelectivelyOmegaBoundedSpace X) : FeeblyCompactSpace X := by
  classical
  refine ⟨fun U hUo hUlf ↦ ?_⟩
  by_contra hinf
  change {n : ℕ | (U n).Nonempty}.Infinite at hinf
  obtain ⟨ψ, hψ_mono, hψ_ne⟩ := exists_strictMono_of_infinite hinf
  let V : ℕ → Set X := U ∘ ψ
  have hVo : ∀ n, IsOpen (V n) := fun n ↦ hUo (ψ n)
  have hVlf : LocallyFinite V := hUlf.comp_injective hψ_mono.injective
  have hstep : ∀ n : ℕ, ∃ (W : Set X) (m : ℕ),
      IsOpen W ∧ W.Nonempty ∧ W ⊆ V n ∧ n < m ∧ ∀ k ≥ m, Disjoint W (V k) := fun n ↦ by
    obtain ⟨x, hxn⟩ := hψ_ne n
    obtain ⟨t, htx, htfin⟩ := hVlf x
    obtain ⟨O, hOt, hOo, hxO⟩ := mem_nhds_iff.mp htx
    have hOfin : {k : ℕ | (V k ∩ O).Nonempty}.Finite :=
      htfin.subset fun k hk ↦ hk.mono (inter_subset_inter_right _ hOt)
    obtain ⟨B, hB⟩ := hOfin.bddAbove
    refine ⟨O ∩ V n, max (n + 1) (B + 1), hOo.inter (hVo n), ⟨x, hxO, hxn⟩, inter_subset_right,
      lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), fun k hk ↦ ?_⟩
    refine disjoint_iff_inter_eq_empty.mpr (eq_empty_of_forall_notMem fun y hy ↦ ?_)
    have hkB : k ≤ B := hB ⟨y, hy.2, hy.1.1⟩
    have : B + 1 ≤ k := (le_max_right (n + 1) (B + 1)).trans hk
    omega
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose_spec.choose
  have hidx_mono : StrictMono idx :=
    strictMono_nat_of_lt_succ fun k ↦ (hstep (idx k)).choose_spec.choose_spec.2.2.2.1
  let W : ℕ → Set X := fun k ↦ (hstep (idx k)).choose
  have hWo : ∀ k, IsOpen (W k) := fun k ↦ (hstep (idx k)).choose_spec.choose_spec.1
  have hWne : ∀ k, (W k).Nonempty := fun k ↦ (hstep (idx k)).choose_spec.choose_spec.2.1
  have hWV : ∀ k, W k ⊆ V (idx k) := fun k ↦ (hstep (idx k)).choose_spec.choose_spec.2.2.1
  have hWdisj_ge : ∀ k m, idx (k + 1) ≤ m → Disjoint (W k) (V m) := fun k m hm ↦
    (hstep (idx k)).choose_spec.choose_spec.2.2.2.2 m hm
  have hW_disj : Pairwise (Disjoint on W) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hWdisj_ge i (idx j) (hidx_mono.monotone (Nat.succ_le_of_lt hlt))).mono_right (hWV j)
    · exact ((hWdisj_ge j (idx i) (hidx_mono.monotone (Nat.succ_le_of_lt hgt))).mono_right
        (hWV i)).symm
  obtain ⟨φ, K, hφ, hK, hKW⟩ := h W hWo hWne hW_disj
  choose y hyK hyW using hKW
  obtain ⟨z, -, hz⟩ := hK.isCountablyCompact.seq_clusterPt y (Eventually.of_forall hyK)
  obtain ⟨t, htz, htfin⟩ := hVlf z
  have hfreq := mapClusterPt_iff_frequently.mp hz t htz
  have hinf_k : {k : ℕ | y k ∈ t}.Infinite := fun hfin ↦ by
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨k, hkN, hkt⟩ := frequently_atTop.mp hfreq (N + 1)
    exact Nat.not_le.mpr hkN (hN hkt)
  have hsub_V : ((idx ∘ φ) '' {k : ℕ | y k ∈ t}) ⊆ {m : ℕ | (V m ∩ t).Nonempty} := by
    rintro _ ⟨k, hkt, rfl⟩
    exact ⟨y k, hWV (φ k) (hyW k), hkt⟩
  exact (hinf_k.image (hidx_mono.comp hφ).injective.injOn) (htfin.subset hsub_V)

/-- Every selectively $\omega$-bounded space is pseudocompact (with no separation axioms). -/
theorem SelectivelyOmegaBoundedSpace.toIsPseudocompact
    (h : SelectivelyOmegaBoundedSpace X) : IsPseudocompact X :=
  have : FeeblyCompactSpace X := h.toFeeblyCompactSpace
  FeeblyCompactSpace.toIsPseudocompact

end Hierarchy

/-! ### Preservation under finite unions $S \cup K$ -/

section FiniteUnions

variable {X : Type*} [TopologicalSpace X]

private lemma isCompact_preimage_subtypeVal_of_isCompact_image
    {A : Set X} {L : Set A} (hL : IsCompact ((Subtype.val : A → X) '' L)) : IsCompact L :=
  Topology.IsInducing.subtypeVal.isCompact_iff.mpr hL

/-- In a Hausdorff space, the union of two $\omega$-bounded subsets is $\omega$-bounded. -/
theorem OmegaBoundedSpace.union [T2Space X] (S K : Set X)
    [OmegaBoundedSpace S] [OmegaBoundedSpace K] : OmegaBoundedSpace ↥(S ∪ K) := ⟨fun A hA ↦ by
  let ι : ↥(S ∪ K) → X := Subtype.val
  let ιS : S → X := Subtype.val
  let ιK : K → X := Subtype.val
  let AS : Set S := ιS ⁻¹' (ι '' A)
  let AK : Set K := ιK ⁻¹' (ι '' A)
  have hAS : AS.Countable := (hA.image ι).preimage Subtype.val_injective
  have hAK : AK.Countable := (hA.image ι).preimage Subtype.val_injective
  have hCS : IsCompact (ιS '' closure AS) :=
    (OmegaBoundedSpace.isCompact_closure_of_countable AS hAS).image continuous_subtypeVal
  have hCK : IsCompact (ιK '' closure AK) :=
    (OmegaBoundedSpace.isCompact_closure_of_countable AK hAK).image continuous_subtypeVal
  let F : Set X := (ιS '' closure AS) ∪ (ιK '' closure AK)
  have hF_comp : IsCompact F := hCS.union hCK
  have hF_sub : F ⊆ S ∪ K := union_subset
    ((image_subset_range _ _).trans (by simp [ιS]))
    ((image_subset_range _ _).trans (by simp [ιK]))
  let L : Set ↥(S ∪ K) := ι ⁻¹' F
  have hL_closed : IsClosed L := hF_comp.isClosed.preimage continuous_subtypeVal
  have hL_comp : IsCompact L := isCompact_preimage_subtypeVal_of_isCompact_image
    (by rw [Subtype.image_preimage_coe, inter_eq_right.mpr hF_sub]; exact hF_comp)
  have hAL : A ⊆ L := by
    intro x hx
    rcases x.property with hxS | hxK
    · exact Or.inl ⟨⟨x.val, hxS⟩, subset_closure ⟨x, hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨x.val, hxK⟩, subset_closure ⟨x, hx, rfl⟩, rfl⟩
  exact hL_comp.of_isClosed_subset isClosed_closure (closure_minimal hAL hL_closed)⟩

/-- In a Hausdorff space, the union of two totally countably compact subsets is totally countably
compact. -/
theorem TotallyCountablyCompactSpace.union [T2Space X] (S K : Set X)
    [TotallyCountablyCompactSpace S] [TotallyCountablyCompactSpace K] :
    TotallyCountablyCompactSpace ↥(S ∪ K) := ⟨fun u ↦ by
  have huniv : {n : ℕ | (u n).val ∈ S} ∪ {n : ℕ | (u n).val ∈ K} = univ :=
    eq_univ_iff_forall.mpr fun n ↦ (u n).property
  rcases infinite_or_infinite_of_union_univ huniv with hSinf | hKinf
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hSinf
    let v : ℕ → S := fun k ↦ ⟨(u (ψ k)).val, hψ_mem k⟩
    obtain ⟨ρ, hρ_mono, hC⟩ := TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure v
    have hC_img : IsCompact ((Subtype.val : S → X) '' closure (range (v ∘ ρ))) :=
      hC.image continuous_subtypeVal
    let L : Set ↥(S ∪ K) := Subtype.val ⁻¹' ((Subtype.val : S → X) '' closure (range (v ∘ ρ)))
    have hL_sub : ((Subtype.val : S → X) '' closure (range (v ∘ ρ))) ⊆ S ∪ K :=
      (image_subset_range _ _).trans (by simp)
    have hL_comp : IsCompact L := isCompact_preimage_subtypeVal_of_isCompact_image
      (by rw [Subtype.image_preimage_coe, inter_eq_right.mpr hL_sub]; exact hC_img)
    have hL_closed : IsClosed L := hC_img.isClosed.preimage continuous_subtypeVal
    have hrng : range (u ∘ (ψ ∘ ρ)) ⊆ L := by
      rintro _ ⟨j, rfl⟩
      exact ⟨(v ∘ ρ) j, subset_closure (mem_range_self j), rfl⟩
    exact ⟨ψ ∘ ρ, hψ_mono.comp hρ_mono,
      hL_comp.of_isClosed_subset isClosed_closure (closure_minimal hrng hL_closed)⟩
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hKinf
    let v : ℕ → K := fun k ↦ ⟨(u (ψ k)).val, hψ_mem k⟩
    obtain ⟨ρ, hρ_mono, hC⟩ := TotallyCountablyCompactSpace.exists_strictMono_isCompact_closure v
    have hC_img : IsCompact ((Subtype.val : K → X) '' closure (range (v ∘ ρ))) :=
      hC.image continuous_subtypeVal
    let L : Set ↥(S ∪ K) := Subtype.val ⁻¹' ((Subtype.val : K → X) '' closure (range (v ∘ ρ)))
    have hL_sub : ((Subtype.val : K → X) '' closure (range (v ∘ ρ))) ⊆ S ∪ K :=
      (image_subset_range _ _).trans (by simp)
    have hL_comp : IsCompact L := isCompact_preimage_subtypeVal_of_isCompact_image
      (by rw [Subtype.image_preimage_coe, inter_eq_right.mpr hL_sub]; exact hC_img)
    have hL_closed : IsClosed L := hC_img.isClosed.preimage continuous_subtypeVal
    have hrng : range (u ∘ (ψ ∘ ρ)) ⊆ L := by
      rintro _ ⟨j, rfl⟩
      exact ⟨(v ∘ ρ) j, subset_closure (mem_range_self j), rfl⟩
    exact ⟨ψ ∘ ρ, hψ_mono.comp hρ_mono,
      hL_comp.of_isClosed_subset isClosed_closure (closure_minimal hrng hL_closed)⟩⟩

/-- The union of two near sequentially compact subsets is near sequentially compact. -/
theorem NearSequentiallyCompactSpace.union {S K : Set X}
    (hS : NearSequentiallyCompactSpace S) (hK : NearSequentiallyCompactSpace K) :
    NearSequentiallyCompactSpace ↥(S ∪ K) := by
  classical
  intro U hUo hUne
  let ιS : S → ↥(S ∪ K) := fun s ↦ ⟨s.val, Or.inl s.property⟩
  let ιK : K → ↥(S ∪ K) := fun k ↦ ⟨k.val, Or.inr k.property⟩
  have hιS_cont : Continuous ιS := continuous_subtypeVal.subtype_mk _
  have hιK_cont : Continuous ιK := continuous_subtypeVal.subtype_mk _
  have huniv : {n : ℕ | (ιS ⁻¹' U n).Nonempty} ∪ {n : ℕ | (ιK ⁻¹' U n).Nonempty} = univ := by
    refine eq_univ_iff_forall.mpr fun n ↦ ?_
    obtain ⟨x, hxU⟩ := hUne n
    rcases x.property with hxS | hxK
    · exact Or.inl ⟨⟨x.val, hxS⟩, hxU⟩
    · exact Or.inr ⟨⟨x.val, hxK⟩, hxU⟩
  rcases infinite_or_infinite_of_union_univ huniv with hSinf | hKinf
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hSinf
    obtain ⟨z, hzV, y, ρ, hρ_mono, hlim⟩ := hS (fun k ↦ ιS ⁻¹' U (ψ k))
      (fun k ↦ (hUo (ψ k)).preimage hιS_cont) hψ_mem
    let x : ℕ → ↥(S ∪ K) := fun n ↦
      if h : ∃ k, ψ k = n then ιS (z h.choose) else (hUne n).some
    refine ⟨x, fun n ↦ ?_, ιS y, ψ ∘ ρ, hψ_mono.comp hρ_mono, ?_⟩
    · dsimp only [x]
      split_ifs with h
      · simpa [h.choose_spec] using hzV h.choose
      · exact (hUne n).some_mem
    · have hcomp : x ∘ (ψ ∘ ρ) = ιS ∘ (z ∘ ρ) := funext fun j ↦ by
        have hex : ∃ k, ψ k = ψ (ρ j) := ⟨ρ j, rfl⟩
        have hch : hex.choose = ρ j := hψ_mono.injective hex.choose_spec
        simp [x, hex, hch]
      rw [hcomp]
      exact (hιS_cont.tendsto y).comp hlim
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hKinf
    obtain ⟨z, hzV, y, ρ, hρ_mono, hlim⟩ := hK (fun k ↦ ιK ⁻¹' U (ψ k))
      (fun k ↦ (hUo (ψ k)).preimage hιK_cont) hψ_mem
    let x : ℕ → ↥(S ∪ K) := fun n ↦
      if h : ∃ k, ψ k = n then ιK (z h.choose) else (hUne n).some
    refine ⟨x, fun n ↦ ?_, ιK y, ψ ∘ ρ, hψ_mono.comp hρ_mono, ?_⟩
    · dsimp only [x]
      split_ifs with h
      · simpa [h.choose_spec] using hzV h.choose
      · exact (hUne n).some_mem
    · have hcomp : x ∘ (ψ ∘ ρ) = ιK ∘ (z ∘ ρ) := funext fun j ↦ by
        have hex : ∃ k, ψ k = ψ (ρ j) := ⟨ρ j, rfl⟩
        have hch : hex.choose = ρ j := hψ_mono.injective hex.choose_spec
        simp [x, hex, hch]
      rw [hcomp]
      exact (hιK_cont.tendsto y).comp hlim

/-- The union of a sequentially compact subset and a near sequentially compact subset is near
sequentially compact. -/
theorem NearSequentiallyCompactSpace.union_of_seqCompactSpace {S K : Set X}
    [SeqCompactSpace S] (hK : NearSequentiallyCompactSpace K) :
    NearSequentiallyCompactSpace ↥(S ∪ K) :=
  NearSequentiallyCompactSpace.union SeqCompactSpace.toNearSequentiallyCompactSpace hK

/-- The union of a sequentially compact subset and a selectively $\omega$-bounded subset is
selectively $\omega$-bounded. -/
theorem SelectivelyOmegaBoundedSpace.union_of_seqCompactSpace {S K : Set X}
    [SeqCompactSpace S] (hK : SelectivelyOmegaBoundedSpace K) :
    SelectivelyOmegaBoundedSpace ↥(S ∪ K) := by
  intro U hUo hUne hdisj
  let ιS : S → ↥(S ∪ K) := fun s ↦ ⟨s.val, Or.inl s.property⟩
  let ιK : K → ↥(S ∪ K) := fun k ↦ ⟨k.val, Or.inr k.property⟩
  have hιS_cont : Continuous ιS := continuous_subtypeVal.subtype_mk _
  have hιK_cont : Continuous ιK := continuous_subtypeVal.subtype_mk _
  have huniv : {n : ℕ | (ιS ⁻¹' U n).Nonempty} ∪ {n : ℕ | (ιK ⁻¹' U n).Nonempty} = univ := by
    refine eq_univ_iff_forall.mpr fun n ↦ ?_
    obtain ⟨x, hxU⟩ := hUne n
    rcases x.property with hxS | hxK
    · exact Or.inl ⟨⟨x.val, hxS⟩, hxU⟩
    · exact Or.inr ⟨⟨x.val, hxK⟩, hxU⟩
  rcases infinite_or_infinite_of_union_univ huniv with hSinf | hKinf
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hSinf
    choose s hs using hψ_mem
    obtain ⟨y, -, ρ, hρ_mono, hlim⟩ := isSeqCompact_univ (fun k ↦ mem_univ (s k))
    have hL : IsCompact (ιS '' insert y (range (s ∘ ρ))) :=
      hlim.isCompact_insert_range.image hιS_cont
    refine ⟨ψ ∘ ρ, ιS '' insert y (range (s ∘ ρ)), hψ_mono.comp hρ_mono, hL, fun j ↦ ?_⟩
    exact ⟨ιS (s (ρ j)), mem_image_of_mem ιS (Or.inr (mem_range_self j)), hs (ρ j)⟩
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hKinf
    obtain ⟨ρ, L, hρ_mono, hL, hLU⟩ := hK (fun k ↦ ιK ⁻¹' U (ψ k))
      (fun k ↦ (hUo (ψ k)).preimage hιK_cont) hψ_mem
      (fun i j hij ↦ (hdisj (hψ_mono.injective.ne hij)).preimage ιK)
    refine ⟨ψ ∘ ρ, ιK '' L, hψ_mono.comp hρ_mono, hL.image hιK_cont, fun j ↦ ?_⟩
    obtain ⟨z, hzL, hzU⟩ := hLU j
    exact ⟨ιK z, mem_image_of_mem ιK hzL, hzU⟩

/-- The union of two sequentially compact subsets is sequentially compact. -/
theorem SeqCompactSpace.union {S K : Set X} [SeqCompactSpace S] [SeqCompactSpace K] :
    SeqCompactSpace ↥(S ∪ K) := ⟨fun u _ ↦ by
  let ιS : S → ↥(S ∪ K) := fun s ↦ ⟨s.val, Or.inl s.property⟩
  let ιK : K → ↥(S ∪ K) := fun k ↦ ⟨k.val, Or.inr k.property⟩
  have hιS_cont : Continuous ιS := continuous_subtypeVal.subtype_mk _
  have hιK_cont : Continuous ιK := continuous_subtypeVal.subtype_mk _
  have huniv : {n : ℕ | (u n).val ∈ S} ∪ {n : ℕ | (u n).val ∈ K} = univ :=
    eq_univ_iff_forall.mpr fun n ↦ (u n).property
  rcases infinite_or_infinite_of_union_univ huniv with hSinf | hKinf
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hSinf
    let v : ℕ → S := fun k ↦ ⟨(u (ψ k)).val, hψ_mem k⟩
    obtain ⟨y, -, ρ, hρ_mono, hlim⟩ := isSeqCompact_univ (fun k ↦ mem_univ (v k))
    have hcomp : u ∘ (ψ ∘ ρ) = ιS ∘ (v ∘ ρ) := funext fun j ↦ Subtype.ext rfl
    exact ⟨ιS y, mem_univ _, ψ ∘ ρ, hψ_mono.comp hρ_mono,
      hcomp ▸ (hιS_cont.tendsto y).comp hlim⟩
  · obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hKinf
    let v : ℕ → K := fun k ↦ ⟨(u (ψ k)).val, hψ_mem k⟩
    obtain ⟨y, -, ρ, hρ_mono, hlim⟩ := isSeqCompact_univ (fun k ↦ mem_univ (v k))
    have hcomp : u ∘ (ψ ∘ ρ) = ιK ∘ (v ∘ ρ) := funext fun j ↦ Subtype.ext rfl
    exact ⟨ιK y, mem_univ _, ψ ∘ ρ, hψ_mono.comp hρ_mono,
      hcomp ▸ (hιK_cont.tendsto y).comp hlim⟩⟩

/-- The union of two countably compact subsets is countably compact. -/
theorem CountablyCompactSpace.union {S K : Set X}
    [CountablyCompactSpace S] [CountablyCompactSpace K] : CountablyCompactSpace ↥(S ∪ K) := by
  have hS : IsCountablyCompact S := by
    simpa using (CountablyCompactSpace.isCountablyCompact_univ (E := S)).image
      continuous_subtypeVal
  have hK : IsCountablyCompact K := by
    simpa using (CountablyCompactSpace.isCountablyCompact_univ (E := K)).image
      continuous_subtypeVal
  exact isCountablyCompact_univ_iff.mp (isCountablyCompact_iff_isCountablyCompact_univ.mp
    (hS.union hK))

end FiniteUnions

/-! ### The Fréchet–Urysohn fan $V(\iota)$ and separation witnesses -/

section FrechetUrysohnFanSection

/-- The Fréchet--Urysohn fan $V(\iota)$ over an index type $\iota$, obtained by identifying the
basepoints of $\iota$-many convergent sequences at the apex `apex` while leaving every leaf
`leaf i n` isolated. -/
inductive FrechetUrysohnFan (ι : Type u) : Type u
  | apex : FrechetUrysohnFan ι
  | leaf : ι → ℕ → FrechetUrysohnFan ι

instance instInhabitedFrechetUrysohnFan (ι : Type u) : Inhabited (FrechetUrysohnFan ι) :=
  ⟨.apex⟩

/-- Canonical topology on `FrechetUrysohnFan ι`: every `leaf i n` is isolated, and a set $W$
containing `apex` is open iff there exists $\varphi : \iota \to \mathbb{N}$ such that
`leaf i n ∈ W` whenever $\varphi(i) \le n$. -/
instance instTopologicalSpaceFrechetUrysohnFan (ι : Type u) :
    TopologicalSpace (FrechetUrysohnFan ι) where
  IsOpen W := .apex ∈ W → ∃ φ : ι → ℕ, ∀ i n, φ i ≤ n → .leaf i n ∈ W
  isOpen_univ _ := ⟨fun _ ↦ 0, fun _ _ _ ↦ mem_univ _⟩
  isOpen_inter U V hU hV h := by
    obtain ⟨φ₁, hφ₁⟩ := hU h.1
    obtain ⟨φ₂, hφ₂⟩ := hV h.2
    exact ⟨fun i ↦ max (φ₁ i) (φ₂ i), fun i n hn ↦
      ⟨hφ₁ i n ((le_max_left _ _).trans hn), hφ₂ i n ((le_max_right _ _).trans hn)⟩⟩
  isOpen_sUnion 𝒮 h𝒮 h := by
    obtain ⟨W, hW𝒮, hapex⟩ := mem_sUnion.mp h
    obtain ⟨φ, hφ⟩ := h𝒮 W hW𝒮 hapex
    exact ⟨φ, fun i n hn ↦ mem_sUnion.mpr ⟨W, hW𝒮, hφ i n hn⟩⟩

namespace FrechetUrysohnFan

/-- Characterization of open sets in `FrechetUrysohnFan ι`. -/
theorem isOpen_iff {ι : Type u} (W : Set (FrechetUrysohnFan ι)) :
    IsOpen W ↔ (.apex ∈ W → ∃ φ : ι → ℕ, ∀ i n, φ i ≤ n → .leaf i n ∈ W) :=
  Iff.rfl

/-- Every leaf singleton `{leaf i n}` in `FrechetUrysohnFan ι` is open. -/
theorem isOpen_singleton {ι : Type u} (i : ι) (n : ℕ) :
    IsOpen ({.leaf i n} : Set (FrechetUrysohnFan ι)) := by
  rw [isOpen_iff]
  intro h
  exact absurd (mem_singleton_iff.mp h) (by simp)

/-- Every leaf singleton `{leaf i n}` in `FrechetUrysohnFan ι` is clopen. -/
theorem isClopen_singleton {ι : Type u} (i : ι) (n : ℕ) :
    IsClopen ({.leaf i n} : Set (FrechetUrysohnFan ι)) := by
  classical
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_singleton i n⟩
  rw [isOpen_iff]
  intro _
  refine ⟨fun j ↦ if j = i then n + 1 else 0, fun j m hm heq ↦ ?_⟩
  rw [mem_singleton_iff, FrechetUrysohnFan.leaf.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  simp at hm

/-- The basic clopen neighborhood of `apex` in `FrechetUrysohnFan ι` determined by a bounding
function $\varphi : \iota \to \mathbb{N}$. -/
def tailSet {ι : Type u} (φ : ι → ℕ) : Set (FrechetUrysohnFan ι) :=
  insert .apex {x | ∃ i n, x = .leaf i n ∧ φ i ≤ n}

/-- Every basic neighborhood `tailSet φ` of `apex` in `FrechetUrysohnFan ι` is clopen. -/
theorem isClopen_tailSet {ι : Type u} (φ : ι → ℕ) :
    IsClopen (tailSet φ) :=
  ⟨isOpen_compl_iff.mp (by rw [isOpen_iff]; intro h; exact absurd h (by simp [tailSet])),
    fun _ ↦ ⟨φ, fun i n hn ↦ Or.inr ⟨i, n, rfl, hn⟩⟩⟩

/-- `FrechetUrysohnFan ι` is zero-dimensional. -/
instance instZeroDimensionalSpace (ι : Type*) : ZeroDimensionalSpace (FrechetUrysohnFan ι) := by
  refine zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hK ↦ hK.isOpen) fun x W hxW hWo ↦ ?_)
  cases x with
  | apex =>
    obtain ⟨φ, hφ⟩ := (isOpen_iff W).mp hWo hxW
    refine ⟨tailSet φ, isClopen_tailSet φ, Or.inl rfl, ?_⟩
    rintro _ (rfl | ⟨i, n, rfl, hn⟩)
    · exact hxW
    · exact hφ i n hn
  | leaf i n =>
    exact ⟨{.leaf i n}, isClopen_singleton i n, mem_singleton _, singleton_subset_iff.mpr hxW⟩

/-- `FrechetUrysohnFan ι` is Hausdorff (`T2Space`). -/
instance instT2Space (ι : Type*) : T2Space (FrechetUrysohnFan ι) where
  t2 x y hne := by
    cases x with
    | apex =>
      cases y with
      | apex => exact absurd rfl hne
      | leaf i n =>
        exact ⟨{.leaf i n}ᶜ, {.leaf i n}, (isClopen_singleton i n).isClosed.isOpen_compl,
          isOpen_singleton i n, by simp, mem_singleton _, disjoint_compl_left⟩
    | leaf i n =>
      exact ⟨{.leaf i n}, {.leaf i n}ᶜ, isOpen_singleton i n,
        (isClopen_singleton i n).isClosed.isOpen_compl, mem_singleton _,
        by simp [hne.symm], disjoint_compl_right⟩

/-- `FrechetUrysohnFan ι` is a Tychonoff (`T35Space`) space. -/
instance instT35Space (ι : Type*) : T35Space (FrechetUrysohnFan ι) :=
  inferInstance

/-- `FrechetUrysohnFan ι` is a Fréchet--Urysohn space. -/
instance instFrechetUrysohnSpace (ι : Type*) : FrechetUrysohnSpace (FrechetUrysohnFan ι) where
  closure_subset_seqClosure A x hxA := by
    classical
    by_cases hx_mem : x ∈ A
    · exact ⟨fun _ ↦ x, fun _ ↦ hx_mem, tendsto_const_nhds⟩
    · cases x with
      | leaf i n =>
        obtain ⟨z, hz1, hzA⟩ :=
          mem_closure_iff.mp hxA {.leaf i n} (isOpen_singleton i n) (mem_singleton _)
        exact absurd ((mem_singleton_iff.mp hz1).symm ▸ hzA) hx_mem
      | apex =>
        have hex_inf : ∃ i : ι, {n : ℕ | .leaf i n ∈ A}.Infinite := by
          by_contra hfin
          push Not at hfin
          choose B hB using fun i : ι ↦ (hfin i).bddAbove
          obtain ⟨z, hzW, hzA⟩ := mem_closure_iff.mp hxA
            (tailSet fun i ↦ B i + 1) (isClopen_tailSet _).isOpen (Or.inl rfl)
          rcases hzW with rfl | ⟨i, n, rfl, hle⟩
          · exact hx_mem hzA
          · dsimp only at hle
            have hnB : n ≤ B i := hB i hzA
            omega
        obtain ⟨i, hi_inf⟩ := hex_inf
        obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_of_infinite hi_inf
        refine ⟨fun k ↦ .leaf i (ψ k), fun k ↦ hψ_mem k,
          tendsto_nhds.mpr fun W hWo hapexW ↦ ?_⟩
        obtain ⟨φ, hφ⟩ := (isOpen_iff W).mp hWo hapexW
        exact eventually_atTop.mpr ⟨φ i, fun k hk ↦ hφ i (ψ k) (hk.trans (hψ_mono.id_le k))⟩

/-- Every compact subset of `FrechetUrysohnFan ι` meets only finitely many fibers `{i} × ℕ`. -/
theorem isCompact_finite_fibers {ι : Type*} {L : Set (FrechetUrysohnFan ι)} (hL : IsCompact L) :
    {i : ι | ∃ n : ℕ, .leaf i n ∈ L}.Finite := by
  classical
  let F : Set ι := {i : ι | ∃ n : ℕ, .leaf i n ∈ L}
  choose n_of hn_of using fun i : F ↦ i.property
  let E : Set (FrechetUrysohnFan ι) := {x | ∃ i : F, x = .leaf i.val (n_of i)}
  have hEL : E ⊆ L := by
    rintro _ ⟨i, rfl⟩
    exact hn_of i
  have hEc_open : IsOpen Eᶜ := by
    rw [isOpen_iff]
    intro _
    refine ⟨fun i ↦ if h : i ∈ F then n_of ⟨i, h⟩ + 1 else 0, fun i n hn hE ↦ ?_⟩
    obtain ⟨j, hj⟩ := hE
    have hij : i = j.val := (FrechetUrysohnFan.leaf.inj hj).1
    have hnj : n = n_of j := (FrechetUrysohnFan.leaf.inj hj).2
    have hiF : i ∈ F := hij ▸ j.property
    have hsub : (⟨i, hiF⟩ : F) = j := Subtype.ext hij
    dsimp only at hn
    split_ifs at hn
    rw [hsub] at hn
    omega
  have hE_comp : IsCompact E := hL.of_isClosed_subset (isOpen_compl_iff.mp hEc_open) hEL
  obtain ⟨t, ht⟩ := hE_comp.elim_finite_subcover
    (fun i : F ↦ ({.leaf i.val (n_of i)} : Set (FrechetUrysohnFan ι)))
    (fun i ↦ isOpen_singleton i.val (n_of i))
    (by rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i, mem_singleton _⟩)
  refine (t.image Subtype.val).finite_toSet.subset fun i hi ↦ ?_
  obtain ⟨j, hjt, hj_eq⟩ := mem_iUnion₂.mp (ht ⟨⟨i, hi⟩, rfl⟩)
  have hij : i = j.val := (FrechetUrysohnFan.leaf.inj (mem_singleton_iff.mp hj_eq)).1
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hjt, hij.symm⟩)

/-- For any infinite index type $\iota$, `FrechetUrysohnFan ι` is not selectively
$\omega$-bounded. -/
theorem not_selectivelyOmegaBoundedSpace {ι : Type*} [Infinite ι] :
    ¬ SelectivelyOmegaBoundedSpace (FrechetUrysohnFan ι) := by
  intro h
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  obtain ⟨φ, L, hφ, hL, hLU⟩ := h (fun k ↦ ({.leaf (e k) 0} : Set (FrechetUrysohnFan ι)))
    (fun k ↦ isOpen_singleton (e k) 0)
    (fun k ↦ singleton_nonempty _)
    (fun i j hij ↦ disjoint_singleton.mpr fun heq ↦
      hij (e.injective (FrechetUrysohnFan.leaf.inj heq).1))
  have hsub : range (e ∘ φ) ⊆ {i : ι | ∃ n : ℕ, .leaf i n ∈ L} := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨z, hzL, hzU⟩ := hLU k
    exact ⟨0, mem_singleton_iff.mp hzU ▸ hzL⟩
  exact (infinite_range_of_injective (e.injective.comp hφ.injective))
    ((isCompact_finite_fibers hL).subset hsub)

/-- For any infinite index type $\iota$, `FrechetUrysohnFan ι` is not near sequentially
compact. -/
theorem not_nearSequentiallyCompactSpace {ι : Type*} [Infinite ι] :
    ¬ NearSequentiallyCompactSpace (FrechetUrysohnFan ι) := fun h ↦
  not_selectivelyOmegaBoundedSpace h.toSelectivelyOmegaBoundedSpace

end FrechetUrysohnFan

/-- `unitInterval` is near sequentially compact. -/
theorem nearSequentiallyCompactSpace_unitInterval : NearSequentiallyCompactSpace unitInterval :=
  SeqCompactSpace.toNearSequentiallyCompactSpace

/-- `unitInterval` is selectively $\omega$-bounded. -/
theorem selectivelyOmegaBoundedSpace_unitInterval : SelectivelyOmegaBoundedSpace unitInterval :=
  nearSequentiallyCompactSpace_unitInterval.toSelectivelyOmegaBoundedSpace

/-- $\mathbb{R}$ is not selectively $\omega$-bounded. -/
theorem not_selectivelyOmegaBoundedSpace_real : ¬ SelectivelyOmegaBoundedSpace ℝ := fun h ↦
  Real.not_feeblyCompactSpace h.toFeeblyCompactSpace

/-- $\mathbb{R}$ is not near sequentially compact. -/
theorem not_nearSequentiallyCompactSpace_real : ¬ NearSequentiallyCompactSpace ℝ := fun h ↦
  not_selectivelyOmegaBoundedSpace_real h.toSelectivelyOmegaBoundedSpace

end FrechetUrysohnFanSection

end TopologicalSpace
