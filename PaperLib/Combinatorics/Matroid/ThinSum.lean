module

public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import PaperLib.Combinatorics.Matroid.Representable

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Thin-Sum Matroids and Cofinitary Duality

This module formalizes **thin-sum matroids** over an arbitrary field `K`, establishing that thin
linear independence in any thin family of functions defines a cofinitary matroid whose dual is a
`K`-representable vector matroid (Bruhn and Diestel 2011; Afzali Borujeni and Bowler 2015).

1. **Thin families and thin independence**: `Matroid.IsThinOn` requires every coordinate `x : X`
   to have finite support `{e ∈ E | f e x ≠ 0}` inside `E`, ensuring that finite sums
   `∑ᶠ e : I, c e * f e.1 x` are well-behaved for arbitrary coefficient functions `c : I → K`.
   `Matroid.ThinIndep` defines thin independence of `I ⊆ E` by the absence of nontrivial
   solutions to `∀ x : X, ∑ᶠ e : I, c e * f e.1 x = 0`.
2. **Quotient-dual construction and representable duality**: Given `hf : IsThinOn f E` over a
   field `K`, the row functions `fun e : E ↦ f e.1 x` (`x : X`) form elements of `E →₀ K` and
   span a submodule `W ≤ E →₀ K`. Projecting standard basis vectors modulo `W` defines the vector
   matroid `Matroid.thinDualMatroid f E hf`, whose dual `Matroid.thinSumMatroid f E hf` is
   cofinitary and has independent sets precisely `Matroid.ThinIndep f E I`.
3. **Witness**: `Matroid.exists_thinSumMatroid_cofinitary_not_finitary` exhibits the one-way ray
   thin family over `ℚ` on `ℕ`, producing a cofinitary thin-sum matroid that is not finitary.

## Main declarations
- `Matroid.IsThinOn`, `Matroid.isThinOn_def`, `Matroid.isThinOn_iff`, `Matroid.IsThinOn.mono`,
  `Matroid.IsThinOn.finite_support_mul`: thin families of functions and finite-support lemmas.
- `Matroid.ThinIndep`, `Matroid.thinIndep_def`, `Matroid.thinIndep_iff`,
  `Matroid.thinIndep_iff_forall_fun`, `Matroid.thinIndep_iff_smul`, `Matroid.thinIndep_empty`,
  `Matroid.ThinIndep.subset`, `Matroid.ThinIndep.subset_ground`: thin linear independence.
- `Matroid.thinDualMatroid`, `Matroid.thinDualMatroid_ground`,
  `Matroid.instFinitaryThinDualMatroid`, `Matroid.thinDualMatroid_isRepresentableOver`,
  `Matroid.thinSumMatroid`, `Matroid.thinSumMatroid_ground`,
  `Matroid.instCofinitaryThinSumMatroid`, `Matroid.thinSumMatroid_dual_eq_vectorMatroid`,
  `Matroid.thinSumMatroid_dual_isRepresentableOver`, `Matroid.thinSumMatroid_indep_iff`:
  quotient-dual construction, cofinitarity, representability of the dual, and thin-independence
  characterization.
- `Matroid.exists_thinSumMatroid_cofinitary_not_finitary`: witness of a cofinitary thin-sum
  matroid on `ℕ` over `ℚ` that is not finitary.

## References

* Attila Joó, *A Note on Matching Variables to Equations*, arXiv:2401.00724 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Matroid

/-! ### 1. Thin Families and Thin Linear Independence -/

section ThinFamily

variable {α X K : Type*}

/-- A family of functions `f : α → X → K` is *thin* on `E : Set α` if for every coordinate
`x : X`, only finitely many `e ∈ E` satisfy `f e x ≠ 0`. -/
def IsThinOn [Zero K] (f : α → X → K) (E : Set α) : Prop :=
  ∀ x : X, {e ∈ E | f e x ≠ 0}.Finite

/-- Unfolded definition of `Matroid.IsThinOn`. -/
theorem isThinOn_def [Zero K] (f : α → X → K) (E : Set α) :
    IsThinOn f E = ∀ x : X, {e ∈ E | f e x ≠ 0}.Finite := by
  rfl

/-- Characterization of `Matroid.IsThinOn`. -/
theorem isThinOn_iff [Zero K] {f : α → X → K} {E : Set α} :
    IsThinOn f E ↔ ∀ x : X, {e ∈ E | f e x ≠ 0}.Finite :=
  Iff.rfl

/-- Thinness is downward monotone in the ground set `E`. -/
theorem IsThinOn.mono [Zero K] {f : α → X → K} {E E' : Set α}
    (hf : IsThinOn f E') (hEE' : E ⊆ E') : IsThinOn f E :=
  fun x ↦ (hf x).subset fun _ ⟨heE, hne⟩ ↦ ⟨hEE' heE, hne⟩

/-- If `f` is thin on `E`, then for every `c : E → K` and `x : X`, the function
`e ↦ c e * f e.1 x` has finite support on `E`. -/
theorem IsThinOn.finite_support_mul [MulZeroClass K] {f : α → X → K} {E : Set α}
    (hf : IsThinOn f E) (c : E → K) (x : X) :
    (Function.support fun e : E ↦ c e * f e.val x).Finite := by
  refine ((hf x).preimage Subtype.coe_injective.injOn).subset ?_
  rintro ⟨e, heE⟩ he
  exact ⟨heE, right_ne_zero_of_mul he⟩

/-- A subset `I` is *thin-independent* in `f` on `E` if `I ⊆ E` and the only family `c : I → K`
satisfying `∑ᶠ e : I, c e * f e.1 x = 0` for all `x : X` is the zero family `c = 0`. -/
def ThinIndep [Semiring K] (f : α → X → K) (E I : Set α) : Prop :=
  I ⊆ E ∧ ∀ c : I → K, (∀ x : X, ∑ᶠ e : I, c e * f e.val x = 0) → ∀ e : I, c e = 0

/-- Unfolded definition of `Matroid.ThinIndep`. -/
theorem thinIndep_def [Semiring K] (f : α → X → K) (E I : Set α) :
    ThinIndep f E I =
      (I ⊆ E ∧ ∀ c : I → K, (∀ x : X, ∑ᶠ e : I, c e * f e.val x = 0) → ∀ e : I, c e = 0) := by
  rfl

/-- Characterization of `Matroid.ThinIndep`. -/
theorem thinIndep_iff [Semiring K] {f : α → X → K} {E I : Set α} :
    ThinIndep f E I ↔
      I ⊆ E ∧ ∀ c : I → K, (∀ x : X, ∑ᶠ e : I, c e * f e.val x = 0) → ∀ e : I, c e = 0 :=
  Iff.rfl

private theorem finsum_subtype_mul_eq_finsum_of_support_subset [Semiring K]
    {f : α → X → K} {I : Set α} {c : α → K} (hc : Function.support c ⊆ I) (x : X) :
    (∑ᶠ e : I, c e.val * f e.val x) = ∑ᶠ e : α, c e * f e x := by
  rw [finsum_set_coe_eq_finsum_mem (f := fun y ↦ c y * f y x) I, ← finsum_mem_inter_support]
  have hsub : Function.support (fun e : α ↦ c e * f e x) ⊆ I :=
    fun e he ↦ hc (left_ne_zero_of_mul he)
  rw [inter_eq_self_of_subset_right hsub, finsum_mem_support]

/-- Reformulation of `Matroid.ThinIndep` using coefficient functions `c : α → K` supported on
`I`. -/
theorem thinIndep_iff_forall_fun [Semiring K] {f : α → X → K} {E I : Set α} :
    ThinIndep f E I ↔
      I ⊆ E ∧ ∀ c : α → K, Function.support c ⊆ I →
        (∀ x : X, ∑ᶠ e : α, c e * f e x = 0) → ∀ e, c e = 0 := by
  classical
  refine ⟨fun ⟨hIE, hI⟩ ↦ ⟨hIE, fun c hc hsum e ↦ ?_⟩, fun ⟨hIE, hfun⟩ ↦ ⟨hIE, fun c hsum e ↦ ?_⟩⟩
  · have hzero : ∀ y : I, c y.val = 0 := hI (fun y : I ↦ c y.val) fun x ↦ by
      rw [finsum_subtype_mul_eq_finsum_of_support_subset hc x, hsum x]
    by_cases he : e ∈ I
    · exact hzero ⟨e, he⟩
    · by_contra hne
      exact he (hc hne)
  · let c' : α → K := fun y ↦ if hy : y ∈ I then c ⟨y, hy⟩ else 0
    have hc' : Function.support c' ⊆ I := fun y hy ↦ by
      by_contra hyI
      exact hy (dite_eq_right_iff.mpr fun h ↦ (hyI h).elim)
    have hzero : ∀ y : α, c' y = 0 := hfun c' hc' fun x ↦ by
      rw [← finsum_subtype_mul_eq_finsum_of_support_subset hc' x]
      have hcongr : (fun y : I ↦ c' y.val * f y.val x) = fun y : I ↦ c y * f y.val x :=
        funext fun y ↦ by simp [c', y.property]
      rw [hcongr, hsum x]
    simpa [c', e.property] using hzero e.val

/-- Scalar-multiplication reformulation of `Matroid.ThinIndep`. -/
theorem thinIndep_iff_smul [Semiring K] {f : α → X → K} {E I : Set α} :
    ThinIndep f E I ↔
      I ⊆ E ∧ ∀ c : I → K, (∀ x : X, ∑ᶠ e : I, c e • f e.val x = 0) → ∀ e : I, c e = 0 := by
  simp only [thinIndep_iff, smul_eq_mul]

/-- The empty set is always thin-independent. -/
theorem thinIndep_empty [Semiring K] (f : α → X → K) (E : Set α) : ThinIndep f E ∅ :=
  ⟨empty_subset E, fun _ _ e ↦ (notMem_empty e.val e.property).elim⟩

/-- Subsets of thin-independent sets are thin-independent. -/
theorem ThinIndep.subset [Semiring K] {f : α → X → K} {E I J : Set α}
    (hJ : ThinIndep f E J) (hIJ : I ⊆ J) : ThinIndep f E I := by
  rw [thinIndep_iff_forall_fun] at hJ ⊢
  exact ⟨hIJ.trans hJ.1, fun c hcI hsum e ↦ hJ.2 c (hcI.trans hIJ) hsum e⟩

/-- Every thin-independent set `I` in `f` on `E` is a subset of `E`. -/
theorem ThinIndep.subset_ground [Semiring K] {f : α → X → K} {E I : Set α}
    (hI : ThinIndep f E I) : I ⊆ E :=
  hI.1

end ThinFamily

/-! ### 2. Quotient-Dual Representation and Thin-Sum Matroids -/

section ThinSumMatroid

variable {α X K : Type*} [Field K]

private noncomputable def thinRowFinsupp (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) (x : X) : E →₀ K := by
  classical
  have hfin : {e : E | f e.val x ≠ 0}.Finite :=
    ((hf x).preimage Subtype.coe_injective.injOn).subset fun e he ↦ ⟨e.property, he⟩
  exact Finsupp.onFinset hfin.toFinset (fun e ↦ f e.val x) fun e he ↦ hfin.mem_toFinset.mpr he

private theorem thinRowFinsupp_apply (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) (x : X) (e : E) :
    thinRowFinsupp f E hf x e = f e.val x := by
  classical
  simp [thinRowFinsupp]

private noncomputable def thinRowSubmodule (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) : Submodule K (E →₀ K) :=
  Submodule.span K (Set.range (thinRowFinsupp f E hf))

private noncomputable def thinDualVec (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) (e : α) : (E →₀ K) ⧸ thinRowSubmodule f E hf := by
  classical
  exact if he : e ∈ E then Submodule.mkQ (thinRowSubmodule f E hf) (Finsupp.single ⟨e, he⟩ 1)
    else 0

/-- The vector matroid over `K` on `E` obtained by projecting the standard basis vectors of
`E →₀ K` modulo the `K`-span of the coordinate rows `x ↦ (e ↦ f e.1 x)`. -/
noncomputable def thinDualMatroid (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) : Matroid α :=
  vectorMatroid K (thinDualVec f E hf) E

/-- The ground set of `thinDualMatroid f E hf` is `E`. -/
@[simp, grind =]
theorem thinDualMatroid_ground (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinDualMatroid f E hf).E = E := by
  rfl

/-- Every `thinDualMatroid f E hf` is finitary. -/
instance instFinitaryThinDualMatroid (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinDualMatroid f E hf).Finitary := by
  change (vectorMatroid K (thinDualVec f E hf) E).Finitary
  infer_instance

/-- `thinDualMatroid f E hf` is linearly representable over `K`. -/
theorem thinDualMatroid_isRepresentableOver (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinDualMatroid f E hf).IsRepresentableOver K :=
  vectorMatroid_isRepresentableOver K (thinDualVec f E hf) E

/-- The thin-sum matroid associated with a thin family `f : α → X → K` on `E`, defined as the dual
of `thinDualMatroid f E hf`. -/
noncomputable def thinSumMatroid (f : α → X → K) (E : Set α)
    (hf : IsThinOn f E) : Matroid α :=
  (thinDualMatroid f E hf)✶

/-- The ground set of `thinSumMatroid f E hf` is `E`. -/
@[simp, grind =]
theorem thinSumMatroid_ground (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinSumMatroid f E hf).E = E := by
  rfl

/-- Every thin-sum matroid over a field is cofinitary. -/
instance instCofinitaryThinSumMatroid (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinSumMatroid f E hf).Cofinitary := by
  change (thinDualMatroid f E hf)✶.Cofinitary
  infer_instance

/-- Dualizing `thinSumMatroid f E hf` recovers the vector matroid `thinDualMatroid f E hf`. -/
theorem thinSumMatroid_dual_eq_vectorMatroid (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    (thinSumMatroid f E hf)✶ = thinDualMatroid f E hf := by
  rw [thinSumMatroid, dual_dual]

/-- The dual of any thin-sum matroid over `K` is linearly representable over `K`. -/
theorem thinSumMatroid_dual_isRepresentableOver (f : α → X → K) (E : Set α) (hf : IsThinOn f E) :
    ((thinSumMatroid f E hf)✶).IsRepresentableOver K := by
  rw [thinSumMatroid_dual_eq_vectorMatroid]
  exact thinDualMatroid_isRepresentableOver f E hf

private theorem ker_lcomapDomain_eq_span_sdiff {E I : Set α} (hIE : I ⊆ E) :
    LinearMap.ker (Finsupp.lcomapDomain (R := K) (M := K) (Set.inclusion hIE)
      (Set.inclusion_injective hIE)) =
      Submodule.span K ((fun s : E ↦ Finsupp.single s (1 : K)) '' {s : E | s.val ∉ I}) := by
  let π : (E →₀ K) →ₗ[K] (I →₀ K) :=
    Finsupp.lcomapDomain (R := K) (M := K) (Set.inclusion hIE) (Set.inclusion_injective hIE)
  let U : Submodule K (E →₀ K) :=
    Submodule.span K ((fun s : E ↦ Finsupp.single s (1 : K)) '' {s : E | s.val ∉ I})
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro g hg
    have hsum : g = ∑ s ∈ g.support, g s • Finsupp.single s (1 : K) := by
      conv_lhs => rw [← Finsupp.sum_single g]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum]
    refine Submodule.sum_mem U fun s hs ↦ Submodule.smul_mem U (g s) (Submodule.subset_span ?_)
    refine ⟨s, ?_, rfl⟩
    intro hsI
    have hzero : π g ⟨s.val, hsI⟩ = 0 := by rw [LinearMap.mem_ker.mp hg, zero_apply]
    have hgs : π g ⟨s.val, hsI⟩ = g s := by simp [π, Set.inclusion]
    exact (Finsupp.mem_support_iff.mp hs) (hgs.symm.trans hzero)
  · rintro _ ⟨s, hsI, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext ⟨e, heI⟩
    have hne : Set.inclusion hIE ⟨e, heI⟩ ≠ s := fun h ↦ hsI (h ▸ heI)
    simp [Finsupp.single_eq_of_ne hne]

private theorem map_mkQ_eq_top_iff_sup_eq_top {V : Type*} [AddCommGroup V] [Module K V]
    (U W : Submodule K V) :
    U.map W.mkQ = ⊤ ↔ U ⊔ W = ⊤ := by
  rw [eq_top_iff, eq_top_iff]
  refine ⟨fun h v _ ↦ ?_, fun h y _ ↦ ?_⟩
  · obtain ⟨u, huU, huq⟩ := h Submodule.mem_top
    have hsub : v - u ∈ W := by
      rw [← Submodule.ker_mkQ W, LinearMap.mem_ker, map_sub, huq, sub_self]
    exact Submodule.mem_sup.mpr ⟨u, huU, v - u, hsub, add_sub_cancel u v⟩
  · obtain ⟨v, rfl⟩ := W.mkQ_surjective y
    obtain ⟨u, huU, w, hwW, hvuw⟩ := Submodule.mem_sup.mp (h (x := v) Submodule.mem_top)
    refine ⟨u, huU, ?_⟩
    have hqw : W.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hwW
    rw [← hvuw, map_add, hqw, add_zero]

private theorem thinDualVec_span_iff_sup_eq_top (f : α → X → K) (E : Set α) (hf : IsThinOn f E)
    (I : Set α) :
    (∀ e ∈ E, thinDualVec f E hf e ∈
      Submodule.span K (thinDualVec f E hf '' (E \ I))) ↔
      Submodule.span K ((fun s : E ↦ Finsupp.single s (1 : K)) '' {s : E | s.val ∉ I}) ⊔
        thinRowSubmodule f E hf = ⊤ := by
  let W := thinRowSubmodule f E hf
  let U : Submodule K (E →₀ K) :=
    Submodule.span K ((fun s : E ↦ Finsupp.single s (1 : K)) '' {s : E | s.val ∉ I})
  have himg : thinDualVec f E hf '' (E \ I) =
      W.mkQ '' ((fun s : E ↦ Finsupp.single s (1 : K)) '' {s : E | s.val ∉ I}) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨heE, heI⟩, rfl⟩
      refine ⟨Finsupp.single ⟨e, heE⟩ (1 : K), ⟨⟨e, heE⟩, heI, rfl⟩, ?_⟩
      simp [thinDualVec, heE, W]
    · rintro ⟨_, ⟨⟨e, heE⟩, heI, rfl⟩, rfl⟩
      refine ⟨e, ⟨heE, heI⟩, ?_⟩
      simp [thinDualVec, heE, W]
  have hspan_eq : Submodule.span K (thinDualVec f E hf '' (E \ I)) = U.map W.mkQ := by
    rw [himg, ← LinearMap.map_span]
  rw [hspan_eq, ← map_mkQ_eq_top_iff_sup_eq_top U W]
  refine ⟨fun h ↦ eq_top_iff.mpr fun y _ ↦ ?_, fun h e heE ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := W.mkQ_surjective y
    have hsum : g = ∑ s ∈ g.support, g s • Finsupp.single s (1 : K) := by
      conv_lhs => rw [← Finsupp.sum_single g]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsum, map_sum]
    refine Submodule.sum_mem (U.map W.mkQ) fun s _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem (U.map W.mkQ) (g s) ?_
    have hs := h s.val s.property
    simpa [thinDualVec, s.property, W] using hs
  · rw [h]
    exact Submodule.mem_top

private theorem sup_ker_eq_top_iff_surjective {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (π : V₁ →ₗ[K] V₂) (hπ : Function.Surjective π)
    (W : Submodule K V₁) :
    LinearMap.ker π ⊔ W = ⊤ ↔ Function.Surjective (π.comp W.subtype) := by
  refine ⟨fun h y ↦ ?_, fun h ↦ eq_top_iff.mpr fun v _ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hπ y
    obtain ⟨u, hu, w, hw, hvuw⟩ := Submodule.mem_sup.mp (h.symm ▸ Submodule.mem_top : v ∈ _)
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, ← hvuw, map_add,
      LinearMap.mem_ker.mp hu, zero_add]
  · obtain ⟨⟨w, hw⟩, hpw⟩ := h (π v)
    have hsub : v - w ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub]
      change π v - (π.comp W.subtype) ⟨w, hw⟩ = 0
      rw [hpw, sub_self]
    exact Submodule.mem_sup.mpr ⟨v - w, hsub, w, hw, sub_add_cancel v w⟩

private theorem dual_eval_lcomapDomain_row (f : α → X → K) (E : Set α) (hf : IsThinOn f E)
    {I : Set α} (hIE : I ⊆ E) (Λ : (I →₀ K) →ₗ[K] K) (x : X) :
    Λ (Finsupp.lcomapDomain (R := K) (M := K) (Set.inclusion hIE)
      (Set.inclusion_injective hIE) (thinRowFinsupp f E hf x)) =
      ∑ᶠ e : I, Λ (Finsupp.single e 1) * f e.val x := by
  let g : I →₀ K :=
    Finsupp.lcomapDomain (R := K) (M := K) (Set.inclusion hIE)
      (Set.inclusion_injective hIE) (thinRowFinsupp f E hf x)
  have hg_apply (e : I) : g e = f e.val x := by
    simp [g, thinRowFinsupp_apply, Set.inclusion]
  have hsum : g = ∑ e ∈ g.support, g e • Finsupp.single e (1 : K) := by
    conv_lhs => rw [← Finsupp.sum_single g]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hΛ : Λ g = ∑ e ∈ g.support, Λ (Finsupp.single e 1) * f e.val x := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, smul_eq_mul, hg_apply e, mul_comm]
  have hsupp : Function.support (fun e : I ↦ Λ (Finsupp.single e 1) * f e.val x) ⊆ g.support := by
    intro e he
    rw [Finset.mem_coe, Finsupp.mem_support_iff, hg_apply e]
    exact right_ne_zero_of_mul he
  rw [hΛ, finsum_eq_finsetSum_of_support_subset _ hsupp]

/-- **Afzali Borujeni--Bowler Thin-Sum Representation Theorem**: for any thin family
`f : α → X → K` on `E` over a field `K`, a subset `I` is independent in `thinSumMatroid f E hf`
if and only if `I` is thin-independent in `f` on `E`. -/
@[simp, grind =]
theorem thinSumMatroid_indep_iff (f : α → X → K) (E : Set α) (hf : IsThinOn f E) {I : Set α} :
    (thinSumMatroid f E hf).Indep I ↔ ThinIndep f E I := by
  by_cases hIE : I ⊆ E
  · let M := thinDualMatroid f E hf
    have hM_ind : (thinSumMatroid f E hf).Indep I ↔ M.Spanning (E \ I) := by
      rw [thinSumMatroid, ← coindep_def, coindep_iff_compl_spanning (by simpa [M] using hIE),
        thinDualMatroid_ground]
    have hspan : M.Spanning (E \ I) ↔
        ∀ e ∈ E, thinDualVec f E hf e ∈
          Submodule.span K (thinDualVec f E hf '' (E \ I)) := by
      have hsdiff_sub : E \ I ⊆ M.E := by
        rw [thinDualMatroid_ground]
        exact sdiff_subset
      rw [spanning_iff_ground_subset_closure hsdiff_sub, thinDualMatroid_ground]
      refine ⟨fun h e heE ↦ ?_, fun h e heE ↦ ?_⟩
      · have hmem := mem_vectorMatroid_closure_iff.mp (h heE)
        rw [inter_eq_self_of_subset_left sdiff_subset] at hmem
        exact hmem.2
      · change e ∈ (vectorMatroid K (thinDualVec f E hf) E).closure (E \ I)
        rw [mem_vectorMatroid_closure_iff, inter_eq_self_of_subset_left sdiff_subset]
        exact ⟨heE, h e heE⟩
    let π : (E →₀ K) →ₗ[K] (I →₀ K) :=
      Finsupp.lcomapDomain (R := K) (M := K) (Set.inclusion hIE) (Set.inclusion_injective hIE)
    have hπ_surj : Function.Surjective π := fun y ↦
      ⟨Finsupp.mapDomain (Set.inclusion hIE) y,
        Finsupp.leftInverse_lcomapDomain_mapDomain _ (Set.inclusion_injective hIE) y⟩
    let resI : thinRowSubmodule f E hf →ₗ[K] (I →₀ K) := π.comp (thinRowSubmodule f E hf).subtype
    have hsurj : (∀ e ∈ E, thinDualVec f E hf e ∈
          Submodule.span K (thinDualVec f E hf '' (E \ I))) ↔
        Function.Surjective resI := by
      rw [thinDualVec_span_iff_sup_eq_top f E hf I, ← ker_lcomapDomain_eq_span_sdiff hIE]
      exact sup_ker_eq_top_iff_surjective π hπ_surj (thinRowSubmodule f E hf)
    rw [hM_ind, hspan, hsurj, thinIndep_iff, and_iff_right hIE]
    refine ⟨fun hres c hsum e ↦ ?_, fun hcI ↦ ?_⟩
    · let Λ : (I →₀ K) →ₗ[K] K := Finsupp.linearCombination K c
      have hcΛ : ∀ y : I, Λ (Finsupp.single y 1) = c y := fun y ↦ by
        simp [Λ, Finsupp.linearCombination_single]
      have hΛ_ker : ∀ x : X, Λ (π (thinRowFinsupp f E hf x)) = 0 := fun x ↦ by
        rw [dual_eval_lcomapDomain_row]
        simp_rw [hcΛ]
        exact hsum x
      have hΛ_res : ∀ w ∈ thinRowSubmodule f E hf, Λ (π w) = 0 := fun w hw ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
          (fun _ _ _ h1 ↦ by simp [h1]) hw
        rintro _ ⟨x, rfl⟩
        exact hΛ_ker x
      have hΛ_zero : Λ = 0 := by
        refine LinearMap.ext fun z ↦ ?_
        obtain ⟨w, rfl⟩ := hres z
        exact hΛ_res w.val w.property
      rw [← hcΛ e, hΛ_zero, LinearMap.zero_apply]
    · by_contra hnot_surj
      have hlt : LinearMap.range resI < ⊤ :=
        lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp hnot_surj)
      obtain ⟨Λ, hΛ_ne, hΛ_le⟩ := (LinearMap.range resI).exists_le_ker_of_lt_top hlt
      let c : I → K := fun e ↦ Λ (Finsupp.single e 1)
      have hsum : ∀ x : X, ∑ᶠ e : I, c e * f e.val x = 0 := fun x ↦ by
        rw [← dual_eval_lcomapDomain_row f E hf hIE Λ x]
        exact hΛ_le ⟨⟨thinRowFinsupp f E hf x, Submodule.subset_span ⟨x, rfl⟩⟩, rfl⟩
      have hczero : ∀ e : I, c e = 0 := hcI c hsum
      have hΛ_zero : Λ = 0 := by
        apply Finsupp.lhom_ext
        intro e a
        have ha : Finsupp.single e a = a • Finsupp.single e (1 : K) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [ha, map_smul, show Λ (Finsupp.single e 1) = c e from rfl, hczero e, smul_zero,
          LinearMap.zero_apply]
      exact hΛ_ne hΛ_zero
  · refine iff_of_false (fun h ↦ hIE ?_) (fun h ↦ hIE h.1)
    simpa [thinSumMatroid_ground] using h.subset_ground

end ThinSumMatroid

/-! ### 3. Cofinitary Not-Finitary Separation Witness -/

section SeparationWitness

private def rayFamily (n k : ℕ) : ℚ :=
  if n = k then 1 else if n = k + 1 then -1 else 0

private theorem rayFamily_isThinOn : IsThinOn rayFamily Set.univ := by
  intro k
  refine ((finite_singleton k).union (finite_singleton (k + 1))).subset fun n ⟨_, hn⟩ ↦ ?_
  by_cases hnk : n = k
  · exact Or.inl hnk
  · by_cases hnk1 : n = k + 1
    · exact Or.inr hnk1
    · exfalso
      exact hn (by simp [rayFamily, hnk, hnk1])

private theorem rayFamily_eval_finsum (c : ℕ → ℚ) (k : ℕ) :
    (∑ᶠ n : ℕ, c n * rayFamily n k) = c k - c (k + 1) := by
  have hsupp : Function.support (fun n : ℕ ↦ c n * rayFamily n k) ⊆ ({k, k + 1} : Finset ℕ) := by
    intro n hn
    have hr := right_ne_zero_of_mul hn
    by_cases hnk : n = k
    · simp [hnk]
    · by_cases hnk1 : n = k + 1
      · simp [hnk1]
      · exfalso
        exact hr (by simp [rayFamily, hnk, hnk1])
  rw [finsum_eq_finsetSum_of_support_subset _ hsupp]
  have hne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
  rw [Finset.sum_pair hne]
  simp [rayFamily]
  ring

private theorem rayFamily_thinIndep_of_finite {F : Set ℕ} (hF : F.Finite) :
    ThinIndep rayFamily Set.univ F := by
  rw [thinIndep_iff_forall_fun]
  refine ⟨subset_univ F, fun c hcF hsum n ↦ ?_⟩
  have hstep : ∀ k : ℕ, c (k + 1) = c k := fun k ↦ by
    have hk := hsum k
    rw [rayFamily_eval_finsum] at hk
    linarith
  have hconst : ∀ k : ℕ, c k = c 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep k, ih]
  obtain ⟨N, -, hNF⟩ := (infinite_univ.sdiff hF).nonempty
  have hcN : c N = 0 := by
    by_contra hne
    exact hNF (hcF hne)
  rw [hconst n, ← hconst N, hcN]

private theorem rayFamily_not_thinIndep_univ : ¬ ThinIndep rayFamily Set.univ Set.univ := by
  intro h
  have hzero : ∀ n : (Set.univ : Set ℕ), (1 : ℚ) = 0 :=
    h.2 (fun _ ↦ 1) fun k ↦ by
      rw [finsum_set_coe_eq_finsum_mem (f := fun x ↦ (1 : ℚ) * rayFamily x k) Set.univ,
        finsum_mem_univ]
      have hval := rayFamily_eval_finsum (fun _ ↦ (1 : ℚ)) k
      simpa using hval
  exact one_ne_zero (hzero ⟨0, mem_univ 0⟩)

/-- **Cofinitary Not-Finitary Thin-Sum Witness**: over `ℚ` on `ℕ`, the one-way ray thin family
`n, k ↦ (if n = k then 1 else if n = k + 1 then -1 else 0)` produces a cofinitary thin-sum
matroid that is not finitary (every finite subset is independent, yet `Set.univ` is dependent). -/
theorem exists_thinSumMatroid_cofinitary_not_finitary :
    ∃ (f : ℕ → ℕ → ℚ) (hf : IsThinOn f Set.univ),
      (thinSumMatroid f Set.univ hf).Cofinitary ∧ ¬ (thinSumMatroid f Set.univ hf).Finitary := by
  refine ⟨rayFamily, rayFamily_isThinOn, inferInstance, fun hfin ↦ ?_⟩
  have hind : (thinSumMatroid rayFamily Set.univ rayFamily_isThinOn).Indep Set.univ := by
    refine indep_of_forall_finite_subset_indep Set.univ fun F _ hFfin ↦ ?_
    exact (thinSumMatroid_indep_iff rayFamily Set.univ rayFamily_isThinOn).mpr
      (rayFamily_thinIndep_of_finite hFfin)
  exact rayFamily_not_thinIndep_univ
    ((thinSumMatroid_indep_iff rayFamily Set.univ rayFamily_isThinOn).mp hind)

end SeparationWitness

end Matroid
