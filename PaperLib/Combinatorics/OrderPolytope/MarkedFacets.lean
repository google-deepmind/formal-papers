module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Combinatorics.OrderPolytope.MarkedSatChain

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Facets of Marked Chain-Order Polytopes

Minimal defining inequality systems, partial-transfer telescoping bounds along marked saturated
chains, exact facet classification and bijection, and single-element decomposition transfers for
marked chain-order polytopes $\mathcal{CO}_{U_1, U_2}(\lambda)$ of regular marked posets
$(P, A, \lambda)$.

## Main declarations

- `Order.MarkedFacetIdx`, `Order.instFiniteMarkedFacetIdx`, `Order.markedMinimalDefining`,
  `Order.markedMinimalDefining_zero`, `Order.markedMinimalDefining_cov`,
  `Order.markedMinimalDefining_chain`, `Order.markedCoZeroFacet`, `Order.markedCoCovFacet`,
  `Order.markedCoChainFacet`, `Order.markedChainOrderPolytope_eq_minimal_defining`: minimal
  defining system and facet slices.
- `Order.markedTransfer_sum_markedSatChain_le`, `Order.markedTransfer_sum_markedSatChain_eq`:
  partial-transfer sum inequality and cover-sequence telescoping identity along a marked saturated
  chain.
- `Order.isFacet_markedCoZeroFacet`, `Order.isFacet_markedCoCovFacet`,
  `Order.isFacet_markedCoChainFacet`, `Order.isFacet_markedChainOrderPolytope_iff`,
  `Order.markedChainOrderPolytopeFacetEquiv`: exact facet classification and canonical bijection.
- `Order.isAdmissibleDecomposition_insert_sdiff`, `Order.isFacet_markedCoCovFacet_fin_five`:
  single-element decomposition transfer and concrete interior-marked facet witness.

## References

* Ghislain Fourier, *On facet gaps of order and chain polytopes*, arXiv:2608.19989 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

/-! ### Private polyhedral slice and marked-extension helpers -/

private abbrev unmarkedProj {P : Type*} (A : Set P) (u : {p : P // p ∉ A}) :
    StrongDual ℝ ({p : P // p ∉ A} → ℝ) := ContinuousLinearMap.proj (R := ℝ) u

private noncomputable def markedExtendDual {P : Type*} (A : Set P) (r : P) :
    StrongDual ℝ ({p : P // p ∉ A} → ℝ) :=
  @dite _ (r ∈ A) (Classical.propDecidable _) (fun _ ↦ 0) (fun hr ↦ unmarkedProj A ⟨r, hr⟩)

private noncomputable def markedExtendConst {P : Type*} (A : Set P) (lam : A → ℝ) (r : P) : ℝ :=
  @dite ℝ (r ∈ A) (Classical.propDecidable _) (fun hr ↦ lam ⟨r, hr⟩) (fun _ ↦ 0)

private lemma markedExtend_eq_dual_add_const {P : Type*} (A : Set P) (lam : A → ℝ)
    (x : {p : P // p ∉ A} → ℝ) (r : P) :
    markedExtend A lam x r = markedExtendDual A r x + markedExtendConst A lam r := by
  by_cases hr : r ∈ A <;> simp [markedExtendDual, markedExtendConst, unmarkedProj, hr]

private def clmAddConstMarked {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : StrongDual ℝ V) (c : ℝ) : V →ᴬ[ℝ] ℝ where
  toFun x := f x + c
  linear := f.toLinearMap
  map_vadd' _ _ := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.add continuous_const

private lemma isFace_hyperplane_slice {ι : Type*} {Q : Set (ι → ℝ)}
    (f : StrongDual ℝ (ι → ℝ)) (c : ℝ) (hle : ∀ x ∈ Q, f x ≤ c) :
    Convex.IsFace Q {x ∈ Q | f x = c} := fun ⟨x₀, hx₀Q, hx₀eq⟩ ↦
  ⟨f, by ext x; exact and_congr_right fun hxQ ↦
    ⟨fun hfx y hyQ ↦ hfx ▸ hle y hyQ, fun hmax ↦ le_antisymm (hle x hxQ) (hx₀eq ▸ hmax x₀ hx₀Q)⟩⟩

private lemma exists_tight_defining {ι κ : Type*} [Finite ι] [Finite κ]
    (g : κ → (ι → ℝ) →ᴬ[ℝ] ℝ) {Q F : Set (ι → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hF : Convex.IsFacet Q F) : ∃ i, ∀ y ∈ F, g i y = 0 := by
  have := Fintype.ofFinite ι; have htight := Convex.isFace_eq_inter_tight_defining g hQ hF.1 hF.2.1
  by_contra hnone; push Not at hnone; apply hF.2.2.1; rw [htight]; ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun i hi ↦ ?_⟩⟩
  obtain ⟨y, hyF, hyne⟩ := hnone i; exact absurd (hi y hyF) hyne

private lemma isFacet_of_slice_defining {ι κ : Type*} [Fintype ι] [Finite κ]
    (g : κ → (ι → ℝ) →ᴬ[ℝ] ℝ) {Q : Set (ι → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hQdim : Convex.affineDim Q = Fintype.card ι) (f : StrongDual ℝ (ι → ℝ)) (c : ℝ)
    (hf : f ≠ 0) (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c)
    {x₀ : ι → ℝ} (hx₀Q : x₀ ∈ Q) (hx₀eq : f x₀ = c)
    (hactive : ∀ i, g i x₀ = 0 → ∀ v : ι → ℝ, f v = 0 → (g i).linear v = 0) :
    Convex.IsFacet Q {x ∈ Q | f x = c} := by
  classical
  have := Fintype.ofFinite κ; have hgx₀ : ∀ i, g i x₀ ≤ 0 := fun i ↦ (hQ ▸ hx₀Q) i
  have hcont_g (i : κ) (v : ι → ℝ) : g i (x₀ + v) = g i x₀ + (g i).linear v := by
    have h := (g i).toAffineMap.linear_apply_vsub (x₀ + v) x₀
    change (g i).linear (x₀ + v - x₀) = g i (x₀ + v) - g i x₀ at h
    rw [add_sub_cancel_left] at h; linarith
  have hnhds : ∀ᶠ v : ι → ℝ in nhds (0 : ι → ℝ), ∀ i : κ, g i x₀ < 0 → g i (x₀ + v) ≤ 0 := by
    have hlt_all : ∀ᶠ v : ι → ℝ in nhds (0 : ι → ℝ),
        ∀ i ∈ Finset.univ.filter (fun i : κ ↦ g i x₀ < 0), g i (x₀ + v) < 0 :=
      (Filter.eventually_all_finset _).mpr fun i hi ↦
        ((g i).continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually_lt
          continuousAt_const (by simpa using (Finset.mem_filter.mp hi).2)
    exact hlt_all.mono fun v hv i hi ↦ (hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hspan : vectorSpan ℝ {x ∈ Q | f x = c} = LinearMap.ker f.toLinearMap := by
    refine le_antisymm ?_ fun v hv ↦ ?_
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
        map_sub, ha.2, hb.2, sub_self]
    · have hfv : f v = 0 := LinearMap.mem_ker.mp hv
      let t : ℝ := (ε / 2) / (‖v‖ + 1); have htp : 0 < t := div_pos (half_pos hε) (by positivity)
      have hnorm : ‖t • v‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg htp.le]
        have : t * ‖v‖ ≤ ε / 2 := by
          dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]; nlinarith
        linarith
      have hmem : x₀ + t • v ∈ {x ∈ Q | f x = c} := by
        refine ⟨?_, by rw [map_add, map_smul, hx₀eq, hfv, smul_zero, add_zero]⟩
        rw [hQ]; intro i; by_cases hi : g i x₀ = 0
        · rw [hcont_g i (t • v), hi, hactive i hi (t • v) (by rw [map_smul, hfv, smul_zero]),
            add_zero]
        · exact hball (by rwa [Metric.mem_ball, dist_zero_right]) i (lt_of_le_of_ne (hgx₀ i) hi)
      have htv : t • v ∈ vectorSpan ℝ {x ∈ Q | f x = c} := by
        simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem ⟨hx₀Q, hx₀eq⟩
      simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ {x ∈ Q | f x = c}).smul_mem t⁻¹ htv
  refine ⟨isFace_hyperplane_slice f c hle, ⟨x₀, hx₀Q, hx₀eq⟩, fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2, ?_⟩
  rw [Convex.affineDim_def, hspan, hQdim]; simpa [Module.finrank_pi] using
    Module.Dual.finrank_ker_add_one_of_ne_zero
      (show f.toLinearMap ≠ 0 from fun h ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h)))

private lemma facet_eq_slice_of_subset {ι : Type*} [Fintype ι] {Q F : Set (ι → ℝ)}
    (hQconv : Convex ℝ Q) (hQdim : Convex.affineDim Q = Fintype.card ι)
    (hF : Convex.IsFacet Q F) (f : StrongDual ℝ (ι → ℝ)) (c : ℝ)
    (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c) (hFeq : ∀ x ∈ F, f x = c) :
    F = {x ∈ Q | f x = c} := by
  set H : Set (ι → ℝ) := {x ∈ Q | f x = c}
  have hHface : Convex.IsFace Q H := isFace_hyperplane_slice f c hle
  have hFH : F ⊆ H := fun x hx ↦ ⟨hF.1.subset hx, hFeq x hx⟩
  have hHdim := Convex.affineDim_lt_of_isFace_ne hQconv hHface (hF.2.1.mono hFH) fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2
  by_contra hne
  have hFlt := Convex.affineDim_lt_of_isFace_ne (hHface.convex hQconv)
    (hF.1.mono hHface.subset hFH) hF.2.1 hne
  have := hF.2.2.2; rw [hQdim] at this hHdim; omega

/-! ### Minimal defining system of `markedChainOrderPolytope` -/

section MinimalSystem

/-- Index type for the minimal defining inequality system of `Order.markedChainOrderPolytope`. -/
inductive MarkedFacetIdx (P : Type*) [PartialOrder P] (A U₁ U₂ : Set P) : Type _
  | zero (q : {p : P // p ∉ A}) (hq : q.val ∈ U₂) : MarkedFacetIdx P A U₁ U₂
  | cov (p r : P) (hp : p ∈ U₁ ∪ A) (hr : r ∈ U₁ ∪ A) (hcov : p ⋖ r) :
      MarkedFacetIdx P A U₁ U₂
  | chain (q : {p : P // p ∉ A}) (hq : q.val ∈ U₂) (r : P) (hr : r ∈ U₁ ∪ A) (hqr : q.val ⋖ r)
      (a : A) (C : Finset {p : P // p ∉ A}) (hC : IsMarkedSatChain P A q a C) :
      MarkedFacetIdx P A U₁ U₂

private def markedFacetIdxEquivSum {P : Type*} [PartialOrder P] (A U₁ U₂ : Set P) :
    MarkedFacetIdx P A U₁ U₂ ≃
      {q : {p : P // p ∉ A} // q.val ∈ U₂} ⊕
        {pr : P × P // pr.1 ∈ U₁ ∪ A ∧ pr.2 ∈ U₁ ∪ A ∧ pr.1 ⋖ pr.2} ⊕
        (Σ q : {q : {p : P // p ∉ A} // q.val ∈ U₂},
          {r : P // r ∈ U₁ ∪ A ∧ q.val.val ⋖ r} ×
          {ac : A × Finset {p : P // p ∉ A} // IsMarkedSatChain P A q.val ac.1 ac.2}) where
  toFun
    | .zero q hq => Sum.inl ⟨q, hq⟩
    | .cov p r hp hr hcov => Sum.inr (Sum.inl ⟨(p, r), hp, hr, hcov⟩)
    | .chain q hq r hr hqr a C hC => Sum.inr (Sum.inr ⟨⟨q, hq⟩, ⟨r, hr, hqr⟩, ⟨(a, C), hC⟩⟩)
  invFun
    | Sum.inl ⟨q, hq⟩ => .zero q hq
    | Sum.inr (Sum.inl ⟨⟨p, r⟩, hp, hr, hcov⟩) => .cov p r hp hr hcov
    | Sum.inr (Sum.inr ⟨⟨q, hq⟩, ⟨r, hr, hqr⟩, ⟨⟨a, C⟩, hC⟩⟩) => .chain q hq r hr hqr a C hC
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

/-- On a finite poset `P`, the minimal-system index type `Order.MarkedFacetIdx` is finite. -/
instance instFiniteMarkedFacetIdx {P : Type*} [PartialOrder P] [Finite P]
    (A U₁ U₂ : Set P) : Finite (MarkedFacetIdx P A U₁ U₂) :=
  Finite.of_equiv _ (markedFacetIdxEquivSum A U₁ U₂).symm

/-- Affine defining functional associated with each index `k : Order.MarkedFacetIdx`. -/
noncomputable def markedMinimalDefining (P : Type*) [PartialOrder P] (A : Set P) (lam : A → ℝ)
    (U₁ U₂ : Set P) : MarkedFacetIdx P A U₁ U₂ → (({p : P // p ∉ A} → ℝ) →ᴬ[ℝ] ℝ)
  | .zero q _ => clmAddConstMarked (-unmarkedProj A q) 0
  | .cov p r _ _ _ => clmAddConstMarked (markedExtendDual A p - markedExtendDual A r)
      (markedExtendConst A lam p - markedExtendConst A lam r)
  | .chain _ _ r _ _ a C _ =>
      clmAddConstMarked ((∑ u ∈ C, unmarkedProj A u) - markedExtendDual A r)
        (lam a - markedExtendConst A lam r)

private lemma markedMinimalDefining_apply {P : Type*} [PartialOrder P] {A U₁ U₂ : Set P}
    {lam : A → ℝ} (k : MarkedFacetIdx P A U₁ U₂) (x : {p : P // p ∉ A} → ℝ) :
    markedMinimalDefining P A lam U₁ U₂ k x = match k with
      | .zero q _ => -x q
      | .cov p r _ _ _ => markedExtend A lam x p - markedExtend A lam x r
      | .chain _ _ r _ _ a C _ => lam a + ∑ u ∈ C, x u - markedExtend A lam x r := by
  cases k <;> simp only [markedMinimalDefining, clmAddConstMarked, AffineMap.coe_mk,
    ContinuousAffineMap.coe_mk, neg_apply, sub_apply, add_zero, FunLike.coe_sum,
    Finset.sum_apply, unmarkedProj, ContinuousLinearMap.proj_apply,
    markedExtend_eq_dual_add_const] <;> ring

@[simp, grind =] lemma markedMinimalDefining_zero {P : Type*} [PartialOrder P] {A U₁ U₂ : Set P}
    {lam : A → ℝ} (q : {p : P // p ∉ A}) (hq : q.val ∈ U₂) (x : {p : P // p ∉ A} → ℝ) :
    markedMinimalDefining P A lam U₁ U₂ (.zero q hq) x = -x q :=
  markedMinimalDefining_apply (.zero q hq) x

@[simp, grind =] lemma markedMinimalDefining_cov {P : Type*} [PartialOrder P] {A U₁ U₂ : Set P}
    {lam : A → ℝ} (p r : P) (hp : p ∈ U₁ ∪ A) (hr : r ∈ U₁ ∪ A) (hcov : p ⋖ r)
    (x : {p : P // p ∉ A} → ℝ) :
    markedMinimalDefining P A lam U₁ U₂ (.cov p r hp hr hcov) x =
      markedExtend A lam x p - markedExtend A lam x r :=
  markedMinimalDefining_apply (.cov p r hp hr hcov) x

@[simp, grind =] lemma markedMinimalDefining_chain {P : Type*} [PartialOrder P] {A U₁ U₂ : Set P}
    {lam : A → ℝ} (q : {p : P // p ∉ A}) (hq : q.val ∈ U₂) (r : P) (hr : r ∈ U₁ ∪ A)
    (hqr : q.val ⋖ r) (a : A) (C : Finset {p : P // p ∉ A}) (hC : IsMarkedSatChain P A q a C)
    (x : {p : P // p ∉ A} → ℝ) :
    markedMinimalDefining P A lam U₁ U₂ (.chain q hq r hr hqr a C hC) x =
      lam a + ∑ u ∈ C, x u - markedExtend A lam x r :=
  markedMinimalDefining_apply (.chain q hq r hr hqr a C hC) x

variable (P : Type*) [PartialOrder P] (A : Set P) (lam : A → ℝ) (U₁ U₂ : Set P)

/-- The slice of `Order.markedChainOrderPolytope P A lam U₁ U₂` where `x q = 0` (`q ∈ U₂`). -/
def markedCoZeroFacet (q : {p : P // p ∉ A}) : Set ({p : P // p ∉ A} → ℝ) :=
  {x ∈ markedChainOrderPolytope P A lam U₁ U₂ | x q = 0}

/-- The slice of `Order.markedChainOrderPolytope P A lam U₁ U₂` where `markedExtend` agrees on
`p` and `r` (`p ⋖ r` in `U₁ ∪ A`). -/
def markedCoCovFacet (p r : P) : Set ({p : P // p ∉ A} → ℝ) :=
  {x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
    markedExtend A lam x p = markedExtend A lam x r}

/-- The slice of `Order.markedChainOrderPolytope P A lam U₁ U₂` where `lam a + ∑ u ∈ C, x u`
equals `markedExtend A lam x r` for a marked saturated chain `(a, C)` ending at `q ⋖ r`. -/
def markedCoChainFacet (a : A) (C : Finset {p : P // p ∉ A}) (r : P) :
    Set ({p : P // p ∉ A} → ℝ) :=
  {x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
    lam a + ∑ u ∈ C, x u = markedExtend A lam x r}

theorem markedCoZeroFacet_def (q : {p : P // p ∉ A}) :
    markedCoZeroFacet P A lam U₁ U₂ q =
      {x ∈ markedChainOrderPolytope P A lam U₁ U₂ | x q = 0} := by rfl

theorem markedCoCovFacet_def (p r : P) :
    markedCoCovFacet P A lam U₁ U₂ p r =
      {x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
        markedExtend A lam x p = markedExtend A lam x r} := by rfl

theorem markedCoChainFacet_def (a : A) (C : Finset {p : P // p ∉ A}) (r : P) :
    markedCoChainFacet P A lam U₁ U₂ a C r =
      {x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
        lam a + ∑ u ∈ C, x u = markedExtend A lam x r} := by rfl

variable {P A lam U₁ U₂}
@[simp, grind =] lemma mem_markedCoZeroFacet {q : {p : P // p ∉ A}} {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedCoZeroFacet P A lam U₁ U₂ q ↔
      x ∈ markedChainOrderPolytope P A lam U₁ U₂ ∧ x q = 0 := by rfl

@[simp, grind =] lemma mem_markedCoCovFacet {p r : P} {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedCoCovFacet P A lam U₁ U₂ p r ↔
      x ∈ markedChainOrderPolytope P A lam U₁ U₂ ∧
        markedExtend A lam x p = markedExtend A lam x r := by rfl

@[simp, grind =] lemma mem_markedCoChainFacet {a : A} {C : Finset {p : P // p ∉ A}} {r : P}
    {x : {p : P // p ∉ A} → ℝ} :
    x ∈ markedCoChainFacet P A lam U₁ U₂ a C r ↔
      x ∈ markedChainOrderPolytope P A lam U₁ U₂ ∧
        lam a + ∑ u ∈ C, x u = markedExtend A lam x r := by rfl

end MinimalSystem

section EqMinimalDefining

private lemma exists_max_chain_Icc {P : Type*} [PartialOrder P] [Finite P] {r₁ r₂ : P}
    (S₀ : Finset P) (hS₀_sub : ∀ y ∈ S₀, r₁ ≤ y ∧ y ≤ r₂)
    (hS₀_chain : IsChain (· ≤ ·) (S₀ : Set P)) :
    ∃ M : Finset P, S₀ ⊆ M ∧ (∀ m ∈ M, r₁ ≤ m ∧ m ≤ r₂) ∧ IsChain (· ≤ ·) (M : Set P) ∧
      ∀ z : P, r₁ ≤ z → z ≤ r₂ → (∀ m ∈ M, z ≤ m ∨ m ≤ z) → z ∈ M := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨M, hMF, hMmax⟩ := (Finset.univ.filter fun S : Finset P ↦
      S₀ ⊆ S ∧ (∀ y ∈ S, r₁ ≤ y ∧ y ≤ r₂) ∧ IsChain (· ≤ ·) (S : Set P)).exists_maximal
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hS₀_sub, hS₀_chain⟩⟩
  obtain ⟨_, hSM, hMI, hMch⟩ := Finset.mem_filter.mp hMF
  refine ⟨M, hSM, hMI, hMch, fun z hz₁ hz₂ hcomp ↦ by_contra fun hzM ↦ hzM <|
    hMmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSM.trans (Finset.subset_insert z M),
      fun y hy ↦ (Finset.mem_insert.mp hy).elim (· ▸ ⟨hz₁, hz₂⟩) (hMI y),
      by rw [Finset.coe_insert]; exact hMch.insert fun m hm _ ↦ hcomp m hm⟩)
      (Finset.subset_insert z M) (Finset.mem_insert_self z M)⟩

private lemma exists_extremum_of_chain {Q : Type*} [PartialOrder Q] {K : Finset Q}
    (hK : IsChain (· ≤ ·) (K : Set Q)) (hKne : K.Nonempty) :
    (∃ m ∈ K, ∀ r ∈ K, r ≤ m) ∧ (∃ m ∈ K, ∀ r ∈ K, m ≤ r) := by
  classical
  obtain ⟨hi, hhiK, hhimax⟩ := K.exists_maximal hKne
  obtain ⟨lo, hloK, hlomin⟩ := K.exists_minimal hKne
  exact ⟨⟨hi, hhiK, fun r hr ↦ if h : r = hi then h.le else (hK hr hhiK h).elim id (hhimax hr)⟩,
    ⟨lo, hloK, fun r hr ↦ if h : lo = r then h.le else (hK hloK hr h).elim id (hlomin hr)⟩⟩

/-- Minimal-defining-system characterization of `Order.markedChainOrderPolytope` on a finite
poset with an admissible decomposition. -/
theorem markedChainOrderPolytope_eq_minimal_defining {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    markedChainOrderPolytope P A lam U₁ U₂ =
      {x | ∀ k, markedMinimalDefining P A lam U₁ U₂ k x ≤ 0} := by
  classical
  have := Fintype.ofFinite P; ext x; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx k ↦ ?_, fun hmin ↦ ?_⟩
  · cases k with
    | zero q hq =>
      rw [markedMinimalDefining_apply]; linarith [(mem_markedChainOrderPolytope.mp hx).1 q hq]
    | cov p r hp hr hcov =>
      rw [markedMinimalDefining_apply]
      have h := (mem_markedChainOrderPolytope.mp hx).2 hp hr hcov.le ∅ (by simp) (by simp)
      linarith [Finset.sum_empty (f := x)]
    | chain q hq r hr hqr a C hC =>
      rw [markedMinimalDefining_apply]
      have h := (mem_markedChainOrderPolytope.mp hx).2 (Or.inr a.property) hr
        (hC.lt.trans hqr.lt).le C
        (fun u hu ↦ ⟨hC.mem_u₂ hadm hq u hu, (hC.mem_bounds hu).1,
          lt_of_le_of_lt (hC.mem_bounds hu).2 hqr.lt⟩) hC.isChain
      rw [markedExtend_of_mem a.property] at h; linarith
  · have hnn : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → 0 ≤ x u := fun u hu ↦ by
      have h := hmin (.zero u hu); rw [markedMinimalDefining_apply] at h; linarith
    refine mem_markedChainOrderPolytope.mpr ⟨hnn, ?_⟩
    let iccCard : P → P → ℕ := fun r₁ r₂ ↦ (Finset.univ.filter fun y : P ↦ r₁ ≤ y ∧ y ≤ r₂).card
    suffices main : ∀ (n : ℕ) (r₁ r₂ : P), iccCard r₁ r₂ = n → r₁ ∈ U₁ ∪ A → r₂ ∈ U₁ ∪ A →
        r₁ ≤ r₂ → ∀ K : Finset {p : P // p ∉ A}, (∀ u ∈ K, u.val ∈ U₂ ∧ r₁ < u.val ∧ u.val < r₂) →
        IsChain (· ≤ ·) (K : Set {p : P // p ∉ A}) →
        ∑ u ∈ K, x u ≤ markedExtend A lam x r₂ - markedExtend A lam x r₁ from
      fun r₁ r₂ hr₁ hr₂ hle K hK hch ↦ main _ r₁ r₂ rfl hr₁ hr₂ hle K hK hch
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro r₁ r₂ hn hr₁ hr₂ hle K hK hchain
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [Finset.eq_empty_of_forall_notMem fun u hu ↦
          ((hK u hu).2.1.trans (hK u hu).2.2).ne rfl, Finset.sum_empty, sub_self]
      · have hS₀_ch : IsChain (· ≤ ·) ((K.image Subtype.val : Finset P) : Set P) := by
          intro y₁ hy₁ y₂ hy₂ hne
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
          exact hchain hu₁ hu₂ fun h ↦ hne (congrArg Subtype.val h)
        obtain ⟨M, hKM, hM_Icc, hM_ch, hM_max⟩ := exists_max_chain_Icc (K.image Subtype.val)
          (fun y hy ↦ by obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hy
                         exact ⟨(hK u huK).2.1.le, (hK u huK).2.2.le⟩) hS₀_ch
        have hr₂M : r₂ ∈ M := hM_max r₂ hle le_rfl fun m hm ↦ Or.inr (hM_Icc m hm).2
        obtain ⟨y₀, hy₀Y, hy₀_min⟩ := (exists_extremum_of_chain
          (hM_ch.mono (Finset.filter_subset (fun y ↦ r₁ < y ∧ y ∈ U₁ ∪ A) M))
          ⟨r₂, Finset.mem_filter.mpr ⟨hr₂M, hlt, hr₂⟩⟩).2
        obtain ⟨hy₀M, hr₁y₀, hy₀U⟩ := Finset.mem_filter.mp hy₀Y
        have hy₀_le_r₂ : y₀ ≤ r₂ := (hM_Icc y₀ hy₀M).2
        have hnotU : ∀ m ∈ M, r₁ < m → m < y₀ → m ∉ U₁ ∪ A := fun m hm h1 h2 hmU ↦
          h2.not_ge (hy₀_min m (Finset.mem_filter.mpr ⟨hm, h1, hmU⟩))
        let C₀ : Finset {p : P // p ∉ A} :=
          Finset.univ.filter fun u : {p : P // p ∉ A} ↦ u.val ∈ M ∧ r₁ < u.val ∧ u.val < y₀
        have hC₀_U₂ : ∀ u ∈ C₀, u.val ∈ U₂ := fun u hu ↦
          (hadm.mem_u₁_or_mem_u₂_of_notMem u.property).resolve_left fun h ↦
            hnotU u.val (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hu).2.2.1
              (Finset.mem_filter.mp hu).2.2.2 (Or.inl h)
        let K₁ := K.filter fun u ↦ u.val < y₀; let K₂ := K.filter fun u ↦ y₀ < u.val
        have hK_split : ∀ u ∈ K, u.val < y₀ ∨ y₀ < u.val := fun u huK ↦ by
          have hne : u.val ≠ y₀ := fun heq ↦ by
            have hu₂ := (hK u huK).1; rw [heq] at hu₂
            exact hy₀U.elim (hadm.notMem_u₁_of_mem_u₂ hu₂) (hadm.u₂_subset_compl hu₂)
          exact (hM_ch (hKM (Finset.mem_image_of_mem _ huK)) hy₀M hne).elim
            (fun h ↦ Or.inl (lt_of_le_of_ne h hne)) (fun h ↦ Or.inr (lt_of_le_of_ne h hne.symm))
        have hsum_split : ∑ u ∈ K, x u = ∑ u ∈ K₁, x u + ∑ u ∈ K₂, x u := by
          have hKU : K = K₁ ∪ K₂ := by
            ext u; simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun hu ↦ (hK_split u hu).elim (fun h ↦ Or.inl ⟨hu, h⟩)
              (fun h ↦ Or.inr ⟨hu, h⟩), fun h ↦ h.elim And.left And.left⟩
          rw [hKU, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.not_gt h2)]
        have hK₁_le : ∑ u ∈ K₁, x u ≤ ∑ u ∈ C₀, x u :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, hKM (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hu).1),
              (hK u (Finset.mem_filter.mp hu).1).2.1, (Finset.mem_filter.mp hu).2⟩)
            fun u hu _ ↦ hnn u (hC₀_U₂ u hu)
        have hIcc_lt : iccCard y₀ r₂ < n := by
          rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr₁y₀.le.trans (Finset.mem_filter.mp hz).2.1,
              (Finset.mem_filter.mp hz).2.2⟩, fun hEq ↦ ?_⟩)
          have hmem : r₁ ∈ Finset.univ.filter fun y : P ↦ y₀ ≤ y ∧ y ≤ r₂ := by
            rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, le_rfl, hlt.le⟩
          exact hr₁y₀.not_ge (Finset.mem_filter.mp hmem).2.1
        have hK₂_le : ∑ u ∈ K₂, x u ≤ markedExtend A lam x r₂ - markedExtend A lam x y₀ :=
          ih _ hIcc_lt y₀ r₂ rfl hy₀U hr₂ hy₀_le_r₂ K₂
            (fun u hu ↦ ⟨(hK u (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2,
              (hK u (Finset.mem_filter.mp hu).1).2.2⟩) (hchain.mono (Finset.filter_subset _ _))
        have hmem_C₀ : ∀ z : P, r₁ < z → z < y₀ →
            (∀ u ∈ C₀, z ≤ u.val ∨ u.val ≤ z) → ∃ u ∈ C₀, u.val = z := fun z hz1 hz2 hcomp ↦ by
          have hzM : z ∈ M := hM_max z hz1.le (hz2.le.trans hy₀_le_r₂) fun m hm ↦ by
            by_cases hm_lt : m < y₀
            · by_cases hmr : m = r₁
              · exact Or.inr (hmr ▸ hz1.le)
              · have hm_gt : r₁ < m := lt_of_le_of_ne (hM_Icc m hm).1 fun h ↦ hmr h.symm
                exact hcomp ⟨m, fun hmA ↦ hnotU m hm hm_gt hm_lt (Or.inr hmA)⟩
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hm_gt, hm_lt⟩)
            · have hy₀m : y₀ ≤ m := if hmeq : y₀ = m then hmeq.le else
                (hM_ch hy₀M hm hmeq).elim id fun hle' ↦
                  False.elim (hm_lt (lt_of_le_of_ne hle' (Ne.symm hmeq)))
              exact Or.inl (hz2.le.trans hy₀m)
          exact ⟨⟨z, fun hzA ↦ hnotU z hzM hz1 hz2 (Or.inr hzA)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzM, hz1, hz2⟩, rfl⟩
        have hC₀_le : ∑ u ∈ C₀, x u ≤ markedExtend A lam x y₀ - markedExtend A lam x r₁ := by
          rcases C₀.eq_empty_or_nonempty with hC₀e | hC₀ne
          · rw [hC₀e, Finset.sum_empty]
            have hcov : r₁ ⋖ y₀ := ⟨hr₁y₀, fun z hz1 hz2 ↦ by
              obtain ⟨u, hu, _⟩ := hmem_C₀ z hz1 hz2 fun u hu ↦ by simp [hC₀e] at hu
              simp [hC₀e] at hu⟩
            have h := hmin (.cov r₁ y₀ hr₁ hy₀U hcov)
            rw [markedMinimalDefining_apply] at h; linarith
          · have hC₀_ch : IsChain (· ≤ ·) (C₀ : Set {p : P // p ∉ A}) := fun u₁ hu₁ u₂ hu₂ hne ↦
              hM_ch (Finset.mem_filter.mp hu₁).2.1 (Finset.mem_filter.mp hu₂).2.1
                fun h ↦ hne (Subtype.ext h)
            obtain ⟨q, hqC₀, hle_q⟩ := (exists_extremum_of_chain hC₀_ch hC₀ne).1
            have hr₁q : r₁ < q.val := (Finset.mem_filter.mp hqC₀).2.2.1
            have hqy₀ : q.val < y₀ := (Finset.mem_filter.mp hqC₀).2.2.2
            have hr₁A : r₁ ∈ A := by
              by_contra hr₁nA
              have hr₁u₂ := hadm.2.2 hr₁nA (hC₀_U₂ q hqC₀) hr₁q.le
              exact hr₁.elim (hadm.notMem_u₁_of_mem_u₂ hr₁u₂) (hadm.u₂_subset_compl hr₁u₂)
            have hqr : q.val ⋖ y₀ := ⟨hqy₀, fun z hqz hzy ↦ by
              obtain ⟨u, hu, rfl⟩ := hmem_C₀ z (hr₁q.trans hqz) hzy fun u hu ↦
                Or.inr (le_trans (hle_q u hu) hqz.le)
              exact hqz.not_ge (hle_q u hu)⟩
            have hsat : IsMarkedSatChain P A q ⟨r₁, hr₁A⟩ C₀ := isMarkedSatChain_iff.mpr
              ⟨hr₁q, hqC₀, fun z hz ↦ ⟨(Finset.mem_filter.mp hz).2.2.1, hle_q z hz⟩, hC₀_ch,
                fun w hw1 hw2 hcomp ↦ by
                  obtain ⟨u, hu, rfl⟩ := hmem_C₀ w hw1 (hw2.trans hqy₀) hcomp; exact ⟨u, hu, rfl⟩⟩
            have h := hmin (.chain q (hC₀_U₂ q hqC₀) y₀ hy₀U hqr ⟨r₁, hr₁A⟩ C₀ hsat)
            have ha₁ := markedExtend_of_mem (lam := lam) (x := x) hr₁A
            rw [markedMinimalDefining_apply] at h; linarith
        linarith

end EqMinimalDefining

/-! ### Direct facet witnesses and exact facet classification -/

section DirectFacets

private lemma lower_markedExtend_nonempty {P : Type*} [PartialOrder P] [Finite P] {A : Set P}
    {lam : A → ℝ} (hmark : IsMarkedPoset P A lam) (v : {p : P // p ∉ A} → ℝ)
    (u : {p : P // p ∉ A}) : (markedExtend A lam v '' {s : P | s < u.val}).Nonempty := by
  obtain ⟨a, ha⟩ :=
    (Finite.to_wellFoundedLT (α := P)).exists_minimal (Set.Iic u.val) ⟨u.val, le_rfl⟩
  have haA : a ∈ A := hmark.1 a fun z hza ↦ ha.le_of_le (hza.trans ha.prop) hza
  exact ⟨markedExtend A lam v a, a, lt_of_le_of_ne ha.prop fun h ↦ u.property (h ▸ haA), rfl⟩

private lemma csSup_mem_of_finite_real {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  have hne' : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hm : hfin.toFinset.max' hne' ∈ s := hfin.mem_toFinset.mp (Finset.max'_mem _ hne')
  exact (le_antisymm (csSup_le hne fun y hy ↦ Finset.le_max' _ y (hfin.mem_toFinset.mpr hy))
    (le_csSup hfin.bddAbove hm)) ▸ hm

private lemma markedExtend_markedTransfer_union {P : Type*} [PartialOrder P] {A U₁ U₂ : Set P}
    {lam : A → ℝ} (hadm : IsAdmissibleDecomposition P A U₁ U₂) (v : {p : P // p ∉ A} → ℝ)
    {r : P} (hr : r ∈ U₁ ∪ A) :
    markedExtend A lam (markedTransfer A lam U₂ v) r = markedExtend A lam v r := by
  by_cases hrA : r ∈ A
  · simp [hrA]
  · simp [hrA, markedTransfer_of_notMem_u₂ (u := ⟨r, hrA⟩)
      (Set.disjoint_left.mp hadm.1 (hr.resolve_right hrA))]

private lemma sum_fin_succ_sub {m : ℕ} (f : Fin (m + 2) → ℝ) :
    ∑ i : Fin (m + 1), (f i.succ - f i.castSucc) = f (Fin.last (m + 1)) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin (m + 1), (f i.castSucc.succ - f i.castSucc.castSucc) =
      ∑ i : Fin (m + 1), (f i.succ.castSucc - f i.castSucc.castSucc) from rfl,
      ih (fun k : Fin (m + 2) ↦ f k.castSucc)]
    have h1 : (Fin.last (m + 1)).succ = Fin.last (m + 2) := rfl
    have h2 : (0 : Fin (m + 2)).castSucc = 0 := rfl
    rw [h1, h2]; ring

private lemma markedTransfer_sum_chain_le_and_lt {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    {a : A} {C : Finset {p : P // p ∉ A}} (hC : IsMarkedSatChain P A q a C)
    {v : {p : P // p ∉ A} → ℝ} :
    lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u ≤ markedExtend A lam v q.val ∧
      (∀ (m : ℕ) (z : Fin (m + 2) → P), z 0 = a.val → z (Fin.last (m + 1)) = q.val →
        (∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) →
        (∀ i : Fin (m + 1), ∃ u ∈ C, u.val = z i.succ) →
        (∀ u ∈ C, ∃ i : Fin (m + 1), z i.succ = u.val) →
        (∀ (i : Fin (m + 1)) (s : P), s < z i.succ → s ≠ z i.castSucc →
          markedExtend A lam v s ≤ markedExtend A lam v (z i.castSucc)) →
        lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u = markedExtend A lam v q.val) ∧
      ((∃ (m : ℕ) (z : Fin (m + 2) → P), z 0 = a.val ∧ z (Fin.last (m + 1)) = q.val ∧
        (∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) ∧
        (∀ i : Fin (m + 1), ∃ u ∈ C, u.val = z i.succ) ∧
        (∀ u ∈ C, ∃ i : Fin (m + 1), z i.succ = u.val) ∧
        ∃ (i : Fin (m + 1)) (s : P), s < z i.succ ∧ s ≠ z i.castSucc ∧
          markedExtend A lam v (z i.castSucc) < markedExtend A lam v s) →
        lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u < markedExtend A lam v q.val) := by
  classical
  have step_aux : ∀ (m : ℕ) (z : Fin (m + 2) → P),
      z 0 = a.val → z (Fin.last (m + 1)) = q.val →
      (∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) →
      (∀ i : Fin (m + 1), ∃ u ∈ C, u.val = z i.succ) →
      (∀ u ∈ C, ∃ i : Fin (m + 1), z i.succ = u.val) →
      lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u ≤ markedExtend A lam v q.val ∧
        ((∀ (i : Fin (m + 1)) (s : P), s < z i.succ → s ≠ z i.castSucc →
          markedExtend A lam v s ≤ markedExtend A lam v (z i.castSucc)) →
          lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u = markedExtend A lam v q.val) ∧
        ((∃ (i : Fin (m + 1)) (s : P), s < z i.succ ∧ s ≠ z i.castSucc ∧
          markedExtend A lam v (z i.castSucc) < markedExtend A lam v s) →
          lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u < markedExtend A lam v q.val) := by
    intro m z hz0 hzlast hcov hmemC hCmem
    have hz_strict : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hcov i).lt
    have hnotA : ∀ i : Fin (m + 1), z i.succ ∉ A := fun i ↦
      let ⟨u, _, huEq⟩ := hmemC i; huEq ▸ u.property
    let seqU : Fin (m + 1) → {p : P // p ∉ A} := fun i ↦ ⟨z i.succ, hnotA i⟩
    have hseqU₂ : ∀ i : Fin (m + 1), (seqU i).val ∈ U₂ := fun i ↦ by
      obtain ⟨u, huC, huEq⟩ := hmemC i
      change z i.succ ∈ U₂; rw [← huEq]; exact hC.mem_u₂ hadm hq u huC
    let e : Fin (m + 1) ≃ C := Equiv.ofBijective
      (fun i ↦ ⟨seqU i, by obtain ⟨u, huC, huEq⟩ := hmemC i
                           exact (Subtype.ext huEq.symm : seqU i = u) ▸ huC⟩)
      ⟨fun _ _ h ↦ Fin.succ_inj.mp (hz_strict.injective (congrArg (fun w : C ↦ w.val.val) h)),
       fun ⟨u, huC⟩ ↦ let ⟨i, hi⟩ := hCmem u huC; ⟨i, Subtype.ext (Subtype.ext hi)⟩⟩
    have hsum_eq : ∑ u ∈ C, markedTransfer A lam U₂ v u =
        ∑ i : Fin (m + 1), markedTransfer A lam U₂ v (seqU i) := by
      rw [← Finset.sum_coe_sort C, ← Equiv.sum_comp e]; rfl
    have hbdd (i : Fin (m + 1)) : BddAbove (markedExtend A lam v '' {s : P | s < z i.succ}) :=
      ((Set.toFinite {s : P | s < z i.succ}).image _).bddAbove
    have hstep_le (i : Fin (m + 1)) :
        markedTransfer A lam U₂ v (seqU i) ≤
          markedExtend A lam v (z i.succ) - markedExtend A lam v (z i.castSucc) := by
      rw [markedTransfer_of_mem_u₂ (hseqU₂ i), markedExtend_of_notMem (hnotA i)]
      linarith [le_csSup (hbdd i) ⟨z i.castSucc, (hcov i).lt, rfl⟩]
    have htele : ∑ i : Fin (m + 1),
        (markedExtend A lam v (z i.succ) - markedExtend A lam v (z i.castSucc)) =
        markedExtend A lam v q.val - lam a := by
      rw [sum_fin_succ_sub (fun j ↦ markedExtend A lam v (z j)), hzlast, hz0,
        markedExtend_of_mem a.property]
    refine ⟨by rw [hsum_eq]; linarith [Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hstep_le i],
      fun hall ↦ ?_, ?_⟩
    · have hstep_eq (i : Fin (m + 1)) :
          markedTransfer A lam U₂ v (seqU i) =
            markedExtend A lam v (z i.succ) - markedExtend A lam v (z i.castSucc) := by
        rw [markedTransfer_of_mem_u₂ (hseqU₂ i), markedExtend_of_notMem (hnotA i)]
        have hsup : sSup (markedExtend A lam v '' {s : P | s < z i.succ}) =
            markedExtend A lam v (z i.castSucc) :=
          le_antisymm (csSup_le (lower_markedExtend_nonempty hmark v ⟨z i.succ, hnotA i⟩) <| by
            rintro _ ⟨s, hsz, rfl⟩; by_cases hs : s = z i.castSucc
            · subst hs; exact le_rfl
            · exact hall i s hsz hs) (le_csSup (hbdd i) ⟨z i.castSucc, (hcov i).lt, rfl⟩)
        rw [hsup]
      rw [hsum_eq, Finset.sum_congr rfl fun i _ ↦ hstep_eq i, htele]; ring
    · rintro ⟨i₀, s, hsz, _, hstrict⟩
      have hstep_lt : markedTransfer A lam U₂ v (seqU i₀) <
          markedExtend A lam v (z i₀.succ) - markedExtend A lam v (z i₀.castSucc) := by
        rw [markedTransfer_of_mem_u₂ (hseqU₂ i₀), markedExtend_of_notMem (hnotA i₀)]
        linarith [le_csSup (hbdd i₀) ⟨s, hsz, rfl⟩]
      have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hstep_le i) ⟨i₀, Finset.mem_univ i₀, hstep_lt⟩
      rw [hsum_eq]; linarith
  obtain ⟨m, z, hz0, hzlast, hcov, hmemC, hCmem⟩ := hC.exists_covBy_seq
  exact ⟨(step_aux m z hz0 hzlast hcov hmemC hCmem).1,
    fun m' z' hz'0 hz'last hcov' hmemC' hCmem' ↦
      (step_aux m' z' hz'0 hz'last hcov' hmemC' hCmem').2.1,
    fun ⟨m', z', hz'0, hz'last, hcov', hmemC', hCmem', hex⟩ ↦
      (step_aux m' z' hz'0 hz'last hcov' hmemC' hCmem').2.2 hex⟩

private structure SplicedCarrier (Q : Type*) (m : ℕ) (q₀ r₀ : Q) (z : Fin (m + 2) → Q) where
  val : Q

private def splicedRel {Q : Type*} [PartialOrder Q] {m : ℕ} (q₀ r₀ : Q) (z : Fin (m + 2) → Q)
    (u v : Q) : Prop :=
  u ≤ v ∨ (u ≤ r₀ ∧ q₀ ≤ v) ∨ ∃ j : Fin (m + 1), u < z j.succ ∧ u ≠ z j.castSucc ∧ z j.castSucc ≤ v

private lemma cov_eq_left_of_le_of_lt {Q : Type*} [PartialOrder Q] {a b x : Q}
    (hab : a ⋖ b) (hax : a ≤ x) (hxb : x < b) : x = a :=
  (eq_or_lt_of_le hax).elim Eq.symm fun hlt ↦ False.elim (hab.2 hlt hxb)

private lemma splicedRel_trans {Q : Type*} [PartialOrder Q] {m : ℕ} {q₀ r₀ : Q}
    {z : Fin (m + 2) → Q} (hq₀r₀ : q₀ ⋖ r₀) (hz_last : z (Fin.last (m + 1)) = q₀)
    (hz_cov : ∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) {u v w : Q}
    (huv : splicedRel q₀ r₀ z u v) (hvw : splicedRel q₀ r₀ z v w) : splicedRel q₀ r₀ z u w := by
  have hz_strict : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hz_cov i).lt
  have hz_le_q₀ (k : Fin (m + 2)) : z k ≤ q₀ := hz_last ▸ hz_strict.monotone (Fin.le_last k)
  rcases huv with huv | ⟨hur, hqv⟩ | ⟨j₁, huj₁, hne₁, hj₁v⟩ <;>
    rcases hvw with hvw | ⟨hvr, hqw⟩ | ⟨j₂, hvj₂, hne₂, hj₂w⟩
  · exact Or.inl (huv.trans hvw)
  · exact Or.inr (Or.inl ⟨huv.trans hvr, hqw⟩)
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · exact Or.inr (Or.inr ⟨j₂, hvj₂, hne₂, hj₂w⟩)
    · exact Or.inr (Or.inr ⟨j₂, hlt.trans hvj₂,
        fun h ↦ hne₂ (cov_eq_left_of_le_of_lt (hz_cov j₂) (h ▸ hlt.le) hvj₂), hj₂w⟩)
  · exact Or.inr (Or.inl ⟨hur, hqv.trans hvw⟩)
  · exact Or.inr (Or.inl ⟨hur, hqw⟩)
  · exact False.elim ((hqv.trans_lt hvj₂).not_ge (hz_le_q₀ j₂.succ))
  · exact Or.inr (Or.inr ⟨j₁, huj₁, hne₁, hj₁v.trans hvw⟩)
  · exact Or.inr (Or.inl ⟨(huj₁.le.trans (hz_le_q₀ j₁.succ)).trans hq₀r₀.le, hqw⟩)
  · have hlt_j : j₁ < j₂ :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (hz_strict.lt_iff_lt.mp (hj₁v.trans_lt hvj₂))) fun h ↦
        hne₂ (cov_eq_left_of_le_of_lt (hz_cov j₂) (h ▸ hj₁v) hvj₂)
    exact Or.inr (Or.inr ⟨j₁, huj₁, hne₁, (hz_cov j₁).lt.le.trans
      ((hz_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt_j)).trans hj₂w)⟩)

private lemma splicedRel_antisymm {Q : Type*} [PartialOrder Q] {m : ℕ} {q₀ r₀ : Q}
    {z : Fin (m + 2) → Q} (hq₀r₀ : q₀ ⋖ r₀) (hz_last : z (Fin.last (m + 1)) = q₀)
    (hz_cov : ∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ) {u v : Q}
    (huv : splicedRel q₀ r₀ z u v) (hvu : splicedRel q₀ r₀ z v u) :
    u = v ∨ ((u = q₀ ∨ u = r₀) ∧ (v = q₀ ∨ v = r₀)) := by
  have hz_mono : Monotone z := (Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hz_cov i).lt).monotone
  have hz_le_q₀ (k : Fin (m + 2)) : z k ≤ q₀ := hz_last ▸ hz_mono (Fin.le_last k)
  have mem_ivl {x : Q} (hqx : q₀ ≤ x) (hxr : x ≤ r₀) : x = q₀ ∨ x = r₀ :=
    (eq_or_lt_of_le hqx).elim (Or.inl ∘ Eq.symm) fun h1 ↦
      (eq_or_lt_of_le hxr).elim Or.inr fun h2 ↦ False.elim (hq₀r₀.2 h1 h2)
  have noC {a b : Q} (hab : splicedRel q₀ r₀ z a b) (j : Fin (m + 1))
      (hbj : b < z j.succ) (hbne : b ≠ z j.castSucc) (hja : z j.castSucc ≤ a) : False := by
    rcases hab with hab | ⟨_, hqb⟩ | ⟨j', haj', hne', hj'b⟩
    · exact hbne (cov_eq_left_of_le_of_lt (hz_cov j) (hja.trans hab) hbj)
    · exact (hqb.trans_lt hbj).not_ge (hz_le_q₀ j.succ)
    · rcases le_total j j' with hjj' | hj'j
      · exact hbne (cov_eq_left_of_le_of_lt (hz_cov j)
          ((hz_mono (Fin.castSucc_le_castSucc_iff.mpr hjj')).trans hj'b) hbj)
      · exact hne' (cov_eq_left_of_le_of_lt (hz_cov j')
          ((hz_mono (Fin.castSucc_le_castSucc_iff.mpr hj'j)).trans hja) haj')
  rcases huv with huv | ⟨hur, hqv⟩ | ⟨j, huj, hne, hjv⟩
  · rcases hvu with hvu | ⟨hvr, hqu⟩ | ⟨j, hvj, hne, hju⟩
    · exact Or.inl (le_antisymm huv hvu)
    · exact Or.inr ⟨mem_ivl hqu (huv.trans hvr), mem_ivl (hqu.trans huv) hvr⟩
    · exact False.elim (noC (Or.inl huv) j hvj hne hju)
  · rcases hvu with hvu | ⟨hvr, hqu⟩ | ⟨j, hvj, hne, hju⟩
    · exact Or.inr ⟨mem_ivl (hqv.trans hvu) hur, mem_ivl hqv (hvu.trans hur)⟩
    · exact Or.inr ⟨mem_ivl hqu hur, mem_ivl hqv hvr⟩
    · exact False.elim (noC (Or.inr (Or.inl ⟨hur, hqv⟩)) j hvj hne hju)
  · exact False.elim (noC hvu j huj hne hjv)

private lemma exists_mismatch_covBy_seq {P : Type*} [PartialOrder P] {A : Set P}
    {q : {p : P // p ∉ A}} {a₁ a₂ : A} {C₁ C₂ : Finset {p : P // p ∉ A}}
    (hC₁ : IsMarkedSatChain P A q a₁ C₁) {m₂ : ℕ} {z₂ : Fin (m₂ + 2) → P}
    (hz₂0 : z₂ 0 = a₂.val) (hz₂last : z₂ (Fin.last (m₂ + 1)) = q.val)
    (hcov₂ : ∀ i : Fin (m₂ + 1), z₂ i.castSucc ⋖ z₂ i.succ)
    (hmem₂ : ∀ i : Fin (m₂ + 1), ∃ u ∈ C₂, u.val = z₂ i.succ)
    (hCmem₂ : ∀ u ∈ C₂, ∃ i : Fin (m₂ + 1), z₂ i.succ = u.val)
    (hne : (a₁, C₁) ≠ (a₂, C₂)) :
    ∃ (m₁ : ℕ) (z₁ : Fin (m₁ + 2) → P),
      z₁ 0 = a₁.val ∧ z₁ (Fin.last (m₁ + 1)) = q.val ∧
      (∀ i : Fin (m₁ + 1), z₁ i.castSucc ⋖ z₁ i.succ) ∧
      (∀ i : Fin (m₁ + 1), ∃ u ∈ C₁, u.val = z₁ i.succ) ∧
      (∀ u ∈ C₁, ∃ i : Fin (m₁ + 1), z₁ i.succ = u.val) ∧
      ∃ (i : Fin (m₁ + 1)) (j : Fin (m₂ + 1)),
        z₁ i.succ = z₂ j.succ ∧ z₁ i.castSucc ≠ z₂ j.castSucc := by
  obtain ⟨m₁, z₁, hz₁0, hz₁last, hcov₁, hmem₁, hCmem₁⟩ := hC₁.exists_covBy_seq
  refine ⟨m₁, z₁, hz₁0, hz₁last, hcov₁, hmem₁, hCmem₁, ?_⟩
  by_contra hnone; push Not at hnone
  have hagree : ∀ t : ℕ, (ht₁ : t ≤ m₁ + 1) → (ht₂ : t ≤ m₂ + 1) →
      z₁ ⟨m₁ + 1 - t, by omega⟩ = z₂ ⟨m₂ + 1 - t, by omega⟩ := by
    intro t; induction t with
    | zero => intro _ _; simpa [Fin.last] using hz₁last.trans hz₂last.symm
    | succ t ih =>
      intro ht₁ ht₂
      let i : Fin (m₁ + 1) := ⟨m₁ - t, by omega⟩; let j : Fin (m₂ + 1) := ⟨m₂ - t, by omega⟩
      have hi1 : (⟨m₁ + 1 - (t + 1), by omega⟩ : Fin (m₁ + 2)) = i.castSucc :=
        Fin.ext (by dsimp [i]; omega)
      have hj1 : (⟨m₂ + 1 - (t + 1), by omega⟩ : Fin (m₂ + 2)) = j.castSucc :=
        Fin.ext (by dsimp [j]; omega)
      have hi2 : i.succ = ⟨m₁ + 1 - t, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      have hj2 : j.succ = ⟨m₂ + 1 - t, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hi1, hj1]; exact hnone i j (by rw [hi2, hj2]; exact ih (by omega) (by omega))
  by_cases hlt : m₁ < m₂
  · have hEq := hagree (m₁ + 1) le_rfl (by omega)
    let j : Fin (m₂ + 1) := ⟨m₂ - m₁ - 1, by omega⟩
    rw [show (⟨m₁ + 1 - (m₁ + 1), by omega⟩ : Fin (m₁ + 2)) = 0 from Fin.ext (by dsimp; omega),
      hz₁0, show (⟨m₂ + 1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 2)) = j.succ from
        Fin.ext (by dsimp [j]; omega)] at hEq
    obtain ⟨u, _, huEq⟩ := hmem₂ j; exact u.property (huEq ▸ hEq ▸ a₁.property)
  · by_cases hgt : m₂ < m₁
    · have hEq := hagree (m₂ + 1) (by omega) le_rfl
      let i : Fin (m₁ + 1) := ⟨m₁ - m₂ - 1, by omega⟩
      rw [show (⟨m₂ + 1 - (m₂ + 1), by omega⟩ : Fin (m₂ + 2)) = 0 from Fin.ext (by dsimp; omega),
        hz₂0, show (⟨m₁ + 1 - (m₂ + 1), by omega⟩ : Fin (m₁ + 2)) = i.succ from
          Fin.ext (by dsimp [i]; omega)] at hEq
      obtain ⟨u, _, huEq⟩ := hmem₁ i; exact u.property (huEq ▸ hEq.symm ▸ a₂.property)
    · have hm : m₁ = m₂ := by omega
      subst hm
      have ha_eq : a₁ = a₂ := Subtype.ext <| by
        have hEq := hagree (m₁ + 1) le_rfl le_rfl
        rwa [show (⟨m₁ + 1 - (m₁ + 1), by omega⟩ : Fin (m₁ + 2)) = 0 from Fin.ext (by dsimp; omega),
          hz₁0, hz₂0] at hEq
      have hC_eq : C₁ = C₂ := by
        ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
        · obtain ⟨i, hi⟩ := hCmem₁ u hu; have hEq := hagree (m₁ - i.val) (by omega) (by omega)
          have hidx : (⟨m₁ + 1 - (m₁ - i.val), by omega⟩ : Fin (m₁ + 2)) = i.succ :=
            Fin.ext (by dsimp; omega)
          obtain ⟨w, hwC₂, hwEq⟩ := hmem₂ i
          exact (Subtype.ext (by rw [← hi, ← hidx, hEq, hidx, hwEq]) : u = w) ▸ hwC₂
        · obtain ⟨i, hi⟩ := hCmem₂ u hu; have hEq := hagree (m₁ - i.val) (by omega) (by omega)
          have hidx : (⟨m₁ + 1 - (m₁ - i.val), by omega⟩ : Fin (m₁ + 2)) = i.succ :=
            Fin.ext (by dsimp; omega)
          obtain ⟨w, hwC₁, hwEq⟩ := hmem₁ i
          exact (Subtype.ext (by rw [← hi, ← hidx, ← hEq, hidx, hwEq]) : u = w) ▸ hwC₁
      exact hne (Prod.ext ha_eq hC_eq)

private lemma markedMinimalDefining_linear_ne_zero {P : Type*} [PartialOrder P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (k : MarkedFacetIdx P A U₁ U₂) :
    (markedMinimalDefining P A lam U₁ U₂ k).linear ≠ 0 := by
  classical
  intro hlin; cases k with
  | zero q _ =>
    have h1 := LinearMap.congr_fun hlin (Pi.single q (1 : ℝ))
    simp [markedMinimalDefining, clmAddConstMarked, unmarkedProj] at h1
  | cov p r _ _ hcov =>
    by_cases hpA : p ∈ A
    · have hrA : r ∉ A := fun hrA ↦ hreg.not_mem_and_mem_of_covBy hcov ⟨hpA, hrA⟩
      have h1 := LinearMap.congr_fun hlin (Pi.single ⟨r, hrA⟩ (1 : ℝ))
      simp [markedMinimalDefining, clmAddConstMarked, markedExtendDual, unmarkedProj,
        hpA, hrA] at h1
    · have h1 := LinearMap.congr_fun hlin (Pi.single ⟨p, hpA⟩ (1 : ℝ))
      by_cases hrA : r ∈ A
      · simp [markedMinimalDefining, clmAddConstMarked, markedExtendDual, unmarkedProj,
          hpA, hrA] at h1
      · have hne : (⟨r, hrA⟩ : {x : P // x ∉ A}) ≠ ⟨p, hpA⟩ :=
          fun h ↦ hcov.ne (congrArg Subtype.val h).symm
        simp [markedMinimalDefining, clmAddConstMarked, markedExtendDual, unmarkedProj,
          hpA, hrA, hne] at h1
  | chain q hq r hr _ _ C hC =>
    have hrq : r ≠ q.val := fun heq ↦ (heq ▸ hr).elim
      (hadm.notMem_u₁_of_mem_u₂ hq) (hadm.u₂_subset_compl hq)
    have h1 := LinearMap.congr_fun hlin (Pi.single q (1 : ℝ))
    change ((∑ u ∈ C, unmarkedProj A u) - markedExtendDual A r) (Pi.single q (1 : ℝ)) = 0 at h1
    simp only [sub_apply, sum_apply, unmarkedProj, ContinuousLinearMap.proj_apply] at h1
    rw [Finset.sum_eq_single q (fun u _ huq ↦ Pi.single_eq_of_ne huq _)
      (fun hqC ↦ absurd hC.mem_self hqC), Pi.single_eq_same] at h1
    by_cases hrA : r ∈ A
    · simp [markedExtendDual, hrA] at h1
    · have hne : (⟨r, hrA⟩ : {x : P // x ∉ A}) ≠ q := fun h ↦ hrq (congrArg Subtype.val h)
      simp [markedExtendDual, unmarkedProj, hrA, hne] at h1

private lemma interior_minimalDefining_lt {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {x₁ : {p : P // p ∉ A} → ℝ}
    (hx₁ : x₁ ∈ interior (markedChainOrderPolytope P A lam U₁ U₂))
    (k : MarkedFacetIdx P A U₁ U₂) :
    markedMinimalDefining P A lam U₁ U₂ k x₁ < 0 := by
  have := Fintype.ofFinite {p : P // p ∉ A}
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₁)
  set g := markedMinimalDefining P A lam U₁ U₂ k
  have hne : g.linear ≠ 0 := markedMinimalDefining_linear_ne_zero hreg hadm k
  obtain ⟨v, hv⟩ : ∃ v, g.linear v ≠ 0 := by by_contra h; push Not at h; exact hne (LinearMap.ext h)
  let w : {p : P // p ∉ A} → ℝ := if 0 < g.linear v then v else -v
  have hLw : 0 < g.linear w := by
    dsimp [w]; split_ifs with hp
    · exact hp
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hv)
  let t : ℝ := (ε / 2) / (‖w‖ + 1); have htp : 0 < t := div_pos (half_pos hε) (by positivity)
  have hnorm : ‖t • w‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg htp.le]
    have : t * ‖w‖ ≤ ε / 2 := by
      dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖w‖ + 1)]; nlinarith
    linarith
  have hmem : x₁ + t • w ∈ markedChainOrderPolytope P A lam U₁ U₂ :=
    hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
  have hle : g (x₁ + t • w) ≤ 0 :=
    ((Set.ext_iff.mp (markedChainOrderPolytope_eq_minimal_defining hadm) _).mp hmem) k
  have hstep : g (x₁ + t • w) = g x₁ + t * g.linear w := by
    have h := g.toAffineMap.linear_apply_vsub (x₁ + t • w) x₁
    change g.linear (x₁ + t • w - x₁) = g (x₁ + t • w) - g x₁ at h
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h; linarith
  nlinarith

private lemma exists_strict_witness_minimalDefining {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (k₀ : MarkedFacetIdx P A U₁ U₂) :
    ∃ x₀ : {p : P // p ∉ A} → ℝ,
      (∀ k, markedMinimalDefining P A lam U₁ U₂ k x₀ ≤ 0) ∧
      markedMinimalDefining P A lam U₁ U₂ k₀ x₀ = 0 ∧
      ∀ k, k ≠ k₀ → markedMinimalDefining P A lam U₁ U₂ k x₀ < 0 := by
  classical
  have := Fintype.ofFinite P; have := Fintype.ofFinite {p : P // p ∉ A}
  cases k₀ with
  | zero q hq =>
    obtain ⟨x₁, hx₁_int⟩ := exists_mem_interior_markedChainOrderPolytope hreg.1 hreg.2.1 hadm
    have hlt₁ := interior_minimalDefining_lt hreg hadm hx₁_int
    let x₀ : {p : P // p ∉ A} → ℝ := Function.update x₁ q 0
    have hx₀_le : ∀ u : {p : P // p ∉ A}, x₀ u ≤ x₁ u := fun u ↦ by
      by_cases huq : u = q
      · subst huq; have hqpos := hlt₁ (.zero u hq); rw [markedMinimalDefining_apply] at hqpos
        simp [x₀]; linarith
      · simp [x₀, huq]
    have hext_eq : ∀ r : P, r ∈ U₁ ∪ A → markedExtend A lam x₀ r = markedExtend A lam x₁ r :=
      fun r hr ↦ by
        by_cases hrA : r ∈ A
        · simp [hrA]
        · have hrq : (⟨r, hrA⟩ : {p : P // p ∉ A}) ≠ q := fun h ↦ by
            have hval : r = q.val := congrArg Subtype.val h
            exact hadm.notMem_u₁_of_mem_u₂ (hval ▸ hq) (hr.resolve_right hrA)
          simp [markedExtend_of_notMem hrA, x₀, hrq]
    have hstrict : ∀ k, k ≠ .zero q hq → markedMinimalDefining P A lam U₁ U₂ k x₀ < 0 :=
      fun k hkne ↦ by
        cases k with
        | zero u hu =>
          have huq : u ≠ q := fun h ↦ hkne (by subst h; rfl)
          have h := hlt₁ (.zero u hu)
          simp only [markedMinimalDefining_apply, x₀, Function.update_of_ne huq] at h ⊢; exact h
        | cov p r hp hr hcov =>
          have h := hlt₁ (.cov p r hp hr hcov)
          simp only [markedMinimalDefining_apply, hext_eq p hp, hext_eq r hr] at h ⊢; exact h
        | chain u hu r hr hqr a C hC =>
          have h := hlt₁ (.chain u hu r hr hqr a C hC)
          simp only [markedMinimalDefining_apply, hext_eq r hr] at h ⊢
          linarith [Finset.sum_le_sum (s := C) fun w _ ↦ hx₀_le w]
    exact ⟨x₀, fun k ↦ if hk : k = .zero q hq then by
      subst hk; simp [markedMinimalDefining_apply, x₀] else (hstrict k hk).le,
      by simp [markedMinimalDefining_apply, x₀], hstrict⟩
  | cov p r hp hr hcov =>
    obtain ⟨v, hvP, hveq, hvlt⟩ := hreg.exists_markedOrderPolytope_eq_and_lt hcov
    let x₀ := markedTransfer A lam U₂ v
    have hx₀_min := ((Set.ext_iff.mp (markedChainOrderPolytope_eq_minimal_defining hadm) _).mp
      (markedTransfer_mem_markedChainOrderPolytope hreg.1 hadm hvP))
    have hext_x₀ : ∀ y ∈ U₁ ∪ A, markedExtend A lam x₀ y = markedExtend A lam v y :=
      fun y hy ↦ markedExtend_markedTransfer_union hadm v hy
    refine ⟨x₀, hx₀_min,
      by simp [markedMinimalDefining_apply, hext_x₀ p hp, hext_x₀ r hr, hveq], fun k hkne ↦ ?_⟩
    cases k with
    | zero u hu =>
      rw [markedMinimalDefining_apply]; dsimp only [x₀]
      rw [neg_lt_zero, markedTransfer_of_mem_u₂ hu, sub_pos]
      obtain ⟨s, hsu, hsEq⟩ := csSup_mem_of_finite_real
        ((Set.toFinite {s : P | s < u.val}).image (markedExtend A lam v))
        (lower_markedExtend_nonempty hreg.1 v u)
      have hur : u.val ≠ r := fun h ↦ (h ▸ hr).elim
        (hadm.notMem_u₁_of_mem_u₂ hu) (hadm.u₂_subset_compl hu)
      have hlt := hvlt hsu fun hpair ↦ hur (Prod.mk.inj hpair).2
      rw [← hsEq]; simpa [u.property] using hlt
    | cov p' r' hp' hr' hcov' =>
      rw [markedMinimalDefining_apply]; dsimp only; rw [hext_x₀ p' hp', hext_x₀ r' hr', sub_neg]
      exact hvlt hcov'.lt fun hpair ↦ by rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact hkne rfl
    | chain u hu r' hr' hur' a C hC =>
      rw [markedMinimalDefining_apply]; dsimp only; rw [hext_x₀ r' hr']
      have hsum := (markedTransfer_sum_chain_le_and_lt hreg.1 hadm hu hC (v := v)).1
      have hup : u.val ≠ p := fun h ↦ (h ▸ hp).elim
        (hadm.notMem_u₁_of_mem_u₂ hu) (hadm.u₂_subset_compl hu)
      have hlt := hvlt hur'.lt fun hpair ↦ hup (Prod.mk.inj hpair).1
      dsimp only [x₀]; linarith
  | chain q hq r₀ hr₀ hqr₀ a₀ C₀ hC₀ =>
    obtain ⟨m, z, hz0, hzlast, hcov_z, hmemC, hCmem⟩ := hC₀.exists_covBy_seq
    have hz_strict : StrictMono z := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hcov_z i).lt
    let _ : Preorder (SplicedCarrier P m q.val r₀ z) :=
      { le := fun u v ↦ splicedRel q.val r₀ z u.val v.val, le_refl := fun _ ↦ Or.inl le_rfl
        le_trans := fun _ _ _ ↦ splicedRel_trans hqr₀ hzlast hcov_z }
    have : Finite (SplicedCarrier P m q.val r₀ z) :=
      Finite.of_equiv P ⟨SplicedCarrier.mk, SplicedCarrier.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let Q := Antisymmetrization (SplicedCarrier P m q.val r₀ z) (· ≤ ·)
    have : Finite Q := Finite.of_surjective _ Quot.mk_surjective
    let π : P → Q := fun p ↦ toAntisymmetrization (· ≤ ·) ⟨p⟩
    have hπ_le_iff : ∀ u v : P, π u ≤ π v ↔ splicedRel q.val r₀ z u v := fun _ _ ↦
      toAntisymmetrization_le_toAntisymmetrization_iff
    have hπ_eq_iff : ∀ u v : P,
        π u = π v ↔ u = v ∨ ((u = q.val ∨ u = r₀) ∧ (v = q.val ∨ v = r₀)) := fun u v ↦
      ⟨fun h ↦ splicedRel_antisymm hqr₀ hzlast hcov_z
        ((hπ_le_iff u v).mp h.le) ((hπ_le_iff v u).mp h.ge),
       fun h ↦ le_antisymm ((hπ_le_iff u v).mpr <| by
          rcases h with rfl | ⟨hu, hv⟩
          · exact Or.inl le_rfl
          · exact Or.inr (Or.inl ⟨hu.elim (· ▸ hqr₀.le) (fun h ↦ h ▸ le_rfl),
              hv.elim (fun h ↦ h ▸ le_rfl) (· ▸ hqr₀.le)⟩))
        ((hπ_le_iff v u).mpr <| by
          rcases h with rfl | ⟨hu, hv⟩
          · exact Or.inl le_rfl
          · exact Or.inr (Or.inl ⟨hv.elim (· ▸ hqr₀.le) (fun h ↦ h ▸ le_rfl),
              hu.elim (fun h ↦ h ▸ le_rfl) (· ▸ hqr₀.le)⟩))⟩
    have hπ_inj_A : ∀ {a b : A}, π a.val = π b.val → a = b := fun {a b} hπ ↦ by
      rcases (hπ_eq_iff a.val b.val).mp hπ with hab | ⟨ha, hb⟩
      · exact Subtype.ext hab
      · rcases ha with ha | ha <;> rcases hb with hb | hb
        exacts [False.elim (q.property (ha ▸ a.property)),
          False.elim (q.property (ha ▸ a.property)),
          False.elim (q.property (hb ▸ b.property)), Subtype.ext (ha.trans hb.symm)]
    let B : Set Q := π '' A
    let eAB : A ≃ B := Equiv.ofBijective (fun a ↦ ⟨π a.val, a.val, a.property, rfl⟩)
      ⟨fun _ _ h ↦ hπ_inj_A (congrArg Subtype.val h),
       fun ⟨_, r, hrA, hrEq⟩ ↦ ⟨⟨r, hrA⟩, Subtype.ext hrEq⟩⟩
    let μ : B → ℝ := fun b ↦ lam (eAB.symm b)
    have hμ_apply : ∀ a : A, μ ⟨π a.val, a.val, a.property, rfl⟩ = lam a := fun a ↦ by
      change lam (eAB.symm (eAB a)) = lam a; rw [Equiv.symm_apply_apply]
    have hminQ : ∀ c : Q, IsMin c → c ∈ B := fun c hc ↦ by
      obtain ⟨u, hu_rep⟩ := Quot.exists_rep c; subst hu_rep
      obtain ⟨a, ha⟩ := (Finite.to_wellFoundedLT (α := P)).exists_minimal (Set.Iic u.val)
        ⟨u.val, le_rfl⟩
      have haA : a ∈ A := hreg.1.1 a fun z hza ↦ ha.le_of_le (hza.trans ha.prop) hza
      have hle : π a ≤ π u.val := (hπ_le_iff a u.val).mpr (Or.inl ha.prop)
      change π u.val ∈ B; rw [← le_antisymm hle (hc hle)]; exact ⟨a, haA, rfl⟩
    have hmaxQ : ∀ c : Q, IsMax c → c ∈ B := fun c hc ↦ by
      obtain ⟨u, hu_rep⟩ := Quot.exists_rep c; subst hu_rep
      obtain ⟨b, hb⟩ := (Finite.to_wellFoundedGT (α := P)).exists_maximal (Set.Ici u.val)
        ⟨u.val, le_rfl⟩
      have hbA : b ∈ A := hreg.1.2.1 b fun z hbz ↦ hb.le_of_ge (hb.prop.trans hbz) hbz
      have hle : π u.val ≤ π b := (hπ_le_iff u.val b).mpr (Or.inl hb.prop)
      change π u.val ∈ B; rw [le_antisymm hle (hc hle)]; exact ⟨b, hbA, rfl⟩
    have hμ_strict : StrictMono μ := fun b₁ b₂ hlt ↦ by
      obtain ⟨a₁, rfl⟩ := eAB.surjective b₁; obtain ⟨a₂, rfl⟩ := eAB.surjective b₂
      simp only [μ, Equiv.symm_apply_apply]
      have hne : a₁ ≠ a₂ := fun h ↦ hlt.ne (congrArg eAB h)
      rcases (hπ_le_iff a₁.val a₂.val).mp hlt.le with hleP | ⟨ha₁r, hqa₂⟩ | ⟨j, ha₁j, _, hja₂⟩
      · exact hreg.2.1 (lt_of_le_of_ne hleP fun h ↦ hne (Subtype.ext (congrArg Subtype.val h)))
      · exact (isRegularMarkedPoset_iff_combinatorial.mp hreg).2.2 hqr₀ a₁ a₂ ha₁r hqa₂ hne
      · exact (isRegularMarkedPoset_iff_combinatorial.mp hreg).2.2 (hcov_z j) a₁ a₂
          ha₁j.le hja₂ hne
    obtain ⟨w, _, hw_strict⟩ :=
      exists_strictMono_markedOrderPolytope ⟨hminQ, hmaxQ, hμ_strict.monotone⟩ hμ_strict
    let v : {p : P // p ∉ A} → ℝ := fun u ↦ markedExtend B μ w (π u.val)
    have hext : ∀ p : P, markedExtend A lam v p = markedExtend B μ w (π p) := fun p ↦ by
      by_cases hp : p ∈ A
      · exact (markedExtend_of_mem hp).trans
          ((markedExtend_of_mem (A := B) (lam := μ) (x := w) ⟨p, hp, rfl⟩).trans
            (hμ_apply ⟨p, hp⟩)).symm
      · exact markedExtend_of_notMem hp
    have hvP : v ∈ markedOrderPolytope P A lam := fun r s hrs ↦ by
      rw [hext r, hext s]; by_cases hEq : π r = π s
      · rw [hEq]
      · exact (hw_strict (lt_of_le_of_ne ((hπ_le_iff r s).mpr (Or.inl hrs)) hEq)).le
    have hπ_lt_of_ne : ∀ {u₁ u₂ : P}, u₁ < u₂ →
        ¬ ((u₁ = q.val ∨ u₁ = r₀) ∧ (u₂ = q.val ∨ u₂ = r₀)) → π u₁ < π u₂ := fun {u₁ u₂} huw hnot ↦
      lt_of_le_of_ne ((hπ_le_iff u₁ u₂).mpr (Or.inl huw.le)) fun hEq ↦
        ((hπ_eq_iff u₁ u₂).mp hEq).elim huw.ne hnot
    let x₀ := markedTransfer A lam U₂ v
    have hx₀_min := ((Set.ext_iff.mp (markedChainOrderPolytope_eq_minimal_defining hadm) _).mp
      (markedTransfer_mem_markedChainOrderPolytope hreg.1 hadm hvP))
    have hext_x₀ : ∀ y ∈ U₁ ∪ A, markedExtend A lam x₀ y = markedExtend A lam v y :=
      fun y hy ↦ markedExtend_markedTransfer_union hadm v hy
    have hπ_qr₀ : π q.val = π r₀ := (hπ_eq_iff q.val r₀).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
    have hprops₀ := markedTransfer_sum_chain_le_and_lt hreg.1 hadm hq hC₀ (v := v)
    have htight : markedMinimalDefining P A lam U₁ U₂
        (.chain q hq r₀ hr₀ hqr₀ a₀ C₀ hC₀) x₀ = 0 := by
      rw [markedMinimalDefining_apply]; dsimp only; rw [hext_x₀ r₀ hr₀]
      have hsum_eq := hprops₀.2.1 m z hz0 hzlast hcov_z hmemC hCmem fun j s hsz hs ↦ by
        have hz_lt_r₀ : z j.castSucc < r₀ :=
          lt_of_le_of_lt (hzlast ▸ hz_strict.monotone (Fin.le_last _)) hqr₀.lt
        have hz_lt_q : z j.castSucc < q.val :=
          hzlast ▸ hz_strict (Fin.castSucc_lt_succ.trans_le (Fin.le_last j.succ))
        have hlt : π s < π (z j.castSucc) :=
          lt_of_le_of_ne ((hπ_le_iff s (z j.castSucc)).mpr (Or.inr (Or.inr ⟨j, hsz, hs, le_rfl⟩)))
            fun hEq ↦ ((hπ_eq_iff s (z j.castSucc)).mp hEq).elim hs fun ⟨_, h2⟩ ↦
              h2.elim hz_lt_q.ne hz_lt_r₀.ne
        rw [hext s, hext (z j.castSucc)]; exact (hw_strict hlt).le
      rw [hsum_eq, hext q.val, hext r₀, hπ_qr₀, sub_self]
    refine ⟨x₀, hx₀_min, htight, fun k hkne ↦ ?_⟩
    cases k with
    | zero u hu =>
      rw [markedMinimalDefining_apply]; dsimp only [x₀]
      rw [neg_lt_zero, markedTransfer_of_mem_u₂ hu, sub_pos]
      obtain ⟨s, hsu, hsEq⟩ := csSup_mem_of_finite_real
        ((Set.toFinite {s : P | s < u.val}).image (markedExtend A lam v))
        (lower_markedExtend_nonempty hreg.1 v u)
      have hur₀ : u.val ≠ r₀ := fun h ↦ (h ▸ hr₀).elim
        (hadm.notMem_u₁_of_mem_u₂ hu) (hadm.u₂_subset_compl hu)
      have hlt := hπ_lt_of_ne hsu fun ⟨h1, h2⟩ ↦ h2.elim
        (fun h ↦ hsu.ne (by simp [h1.resolve_right fun hsr ↦
          (hsr ▸ h ▸ hsu).not_ge hqr₀.le, h])) hur₀
      rw [← hsEq]; simpa [u.property, hext s, hext u.val] using hw_strict hlt
    | cov p' r' hp' hr' hcov' =>
      rw [markedMinimalDefining_apply]; dsimp only
      rw [hext_x₀ p' hp', hext_x₀ r' hr', sub_neg, hext p', hext r']
      have hpq : p' ≠ q.val := fun h ↦ (h ▸ hp').elim
        (hadm.notMem_u₁_of_mem_u₂ hq) (hadm.u₂_subset_compl hq)
      have hrq : r' ≠ q.val := fun h ↦ (h ▸ hr').elim
        (hadm.notMem_u₁_of_mem_u₂ hq) (hadm.u₂_subset_compl hq)
      exact hw_strict (hπ_lt_of_ne hcov'.lt fun ⟨h1, h2⟩ ↦
        hcov'.ne ((h1.resolve_left hpq).trans (h2.resolve_left hrq).symm))
    | chain u hu r' hr' hur' a C hC =>
      rw [markedMinimalDefining_apply]; dsimp only; rw [hext_x₀ r' hr']
      by_cases hur_pair : (u, r') = (q, r₀)
      · obtain ⟨hu_eq, hr_eq⟩ := Prod.mk.inj hur_pair; subst hu_eq; cases hr_eq
        have hac_ne : (a, C) ≠ (a₀, C₀) := fun h ↦
          hkne (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl)
        obtain ⟨m₁, z₁, hz₁0, hz₁last, hcov₁, hmem₁, hCmem₁, i, j, hij_succ, hij_cast⟩ :=
          exists_mismatch_covBy_seq hC hz0 hzlast hcov_z hmemC hCmem hac_ne
        have hlt := (markedTransfer_sum_chain_le_and_lt hreg.1 hadm hu hC (v := v)).2.2
          ⟨m₁, z₁, hz₁0, hz₁last, hcov₁, hmem₁, hCmem₁,
            i, z j.castSucc, hij_succ.symm ▸ (hcov_z j).lt, hij_cast.symm, ?_⟩
        · dsimp only [x₀]; rw [hext u.val] at hlt; rw [hext r₀, ← hπ_qr₀]; linarith
        · have hz_lt_r₀ : z j.castSucc < r₀ :=
            lt_of_le_of_lt (hzlast ▸ hz_strict.monotone (Fin.le_last _)) hqr₀.lt
          have hz_lt_u : z j.castSucc < u.val :=
            hzlast ▸ hz_strict (Fin.castSucc_lt_succ.trans_le (Fin.le_last j.succ))
          have hltπ : π (z₁ i.castSucc) < π (z j.castSucc) :=
            lt_of_le_of_ne ((hπ_le_iff (z₁ i.castSucc) (z j.castSucc)).mpr
              (Or.inr (Or.inr ⟨j, hij_succ ▸ (hcov₁ i).lt, hij_cast, le_rfl⟩))) fun hEq ↦
                ((hπ_eq_iff _ _).mp hEq).elim hij_cast fun ⟨_, h2⟩ ↦
                  h2.elim hz_lt_u.ne hz_lt_r₀.ne
          rw [hext _, hext _]; exact hw_strict hltπ
      · have hsum := (markedTransfer_sum_chain_le_and_lt hreg.1 hadm hu hC (v := v)).1
        have hur₀ : u.val ≠ r₀ := fun h ↦ (h ▸ hr₀).elim
          (hadm.notMem_u₁_of_mem_u₂ hu) (hadm.u₂_subset_compl hu)
        have hr'q : r' ≠ q.val := fun h ↦ (h ▸ hr').elim
          (hadm.notMem_u₁_of_mem_u₂ hq) (hadm.u₂_subset_compl hq)
        have hlt := hπ_lt_of_ne hur'.lt fun ⟨h1, h2⟩ ↦
          hur_pair (Prod.ext (Subtype.ext (h1.resolve_right hur₀)) (h2.resolve_left hr'q))
        dsimp only [x₀] at *; rw [hext u.val, hext r'] at *; have := hw_strict hlt; linarith

private lemma isFacet_of_minimalDefining {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ}
    (hreg : IsRegularMarkedPoset P A lam) (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    (k₀ : MarkedFacetIdx P A U₁ U₂) :
    Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂)
      {x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
        markedMinimalDefining P A lam U₁ U₂ k₀ x = 0} := by
  have := Fintype.ofFinite {p : P // p ∉ A}
  obtain ⟨x₁, hx₁_int⟩ := exists_mem_interior_markedChainOrderPolytope hreg.1 hreg.2.1 hadm
  obtain ⟨x₀, hx₀_all, hx₀_eq, hx₀_strict⟩ := exists_strict_witness_minimalDefining hreg hadm k₀
  have hQeq := markedChainOrderPolytope_eq_minimal_defining (lam := lam) hadm
  have hx₀Q : x₀ ∈ markedChainOrderPolytope P A lam U₁ U₂ := by rw [hQeq]; exact hx₀_all
  set g₀ := markedMinimalDefining P A lam U₁ U₂ k₀
  let f : StrongDual ℝ ({p : P // p ∉ A} → ℝ) := g₀.linear.toContinuousLinearMap
  have hf_ne : f ≠ 0 := fun h ↦ markedMinimalDefining_linear_ne_zero hreg hadm k₀
    (LinearMap.ext fun v ↦ DFunLike.congr_fun h v)
  have hfg : ∀ x, f x + g₀ 0 = g₀ x := fun x ↦ by
    have h := g₀.toAffineMap.linear_apply_vsub x 0
    change g₀.linear (x - 0) = g₀ x - g₀ 0 at h; rw [sub_zero] at h
    change g₀.linear x + g₀ 0 = g₀ x; linarith
  have hslice : {x ∈ markedChainOrderPolytope P A lam U₁ U₂ | g₀ x = 0} =
      {x ∈ markedChainOrderPolytope P A lam U₁ U₂ | f x = -g₀ 0} := by
    ext x; refine and_congr_right fun _ ↦ ?_; rw [← hfg x]; constructor <;> intro h <;> linarith
  rw [hslice]
  exact isFacet_of_slice_defining (markedMinimalDefining P A lam U₁ U₂) hQeq
    (affineDim_markedChainOrderPolytope hreg.1 hreg.2.1 hadm) f (-g₀ 0) hf_ne
    (fun x hx ↦ by have h := ((Set.ext_iff.mp hQeq x).mp hx) k₀; rw [← hfg x] at h; linarith)
    ⟨x₁, interior_subset hx₁_int, by
      have h := interior_minimalDefining_lt hreg hadm hx₁_int k₀; rw [← hfg x₁] at h; linarith⟩
    hx₀Q (by rw [← hfg x₀] at hx₀_eq; linarith) fun k hkx₀ v hfv ↦ by
      have hkk₀ : k = k₀ := by_contra fun hne ↦ (hx₀_strict k hne).ne hkx₀
      subst hkk₀; exact hfv

/-- For a finite regular marked poset and admissible decomposition `(U₁, U₂)`, every zero slice
`x q = 0` (`q ∈ U₂`) is a facet of `Order.markedChainOrderPolytope P A lam U₁ U₂`. -/
theorem isFacet_markedCoZeroFacet {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂) :
    Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂)
      (markedCoZeroFacet P A lam U₁ U₂ q) := by
  convert isFacet_of_minimalDefining hreg hadm (.zero q hq) using 1
  ext x; simp [markedCoZeroFacet_def, markedMinimalDefining_apply]

/-- For a finite regular marked poset and admissible decomposition `(U₁, U₂)`, every cover slice
`markedExtend A lam x p = markedExtend A lam x r` (`p ⋖ r` in `U₁ ∪ A`) is a facet of
`Order.markedChainOrderPolytope P A lam U₁ U₂`. -/
theorem isFacet_markedCoCovFacet {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {p r : P}
    (hp : p ∈ U₁ ∪ A) (hr : r ∈ U₁ ∪ A) (hcov : p ⋖ r) :
    Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂)
      (markedCoCovFacet P A lam U₁ U₂ p r) := by
  convert isFacet_of_minimalDefining hreg hadm (.cov p r hp hr hcov) using 1
  ext x; simp [markedCoCovFacet_def, markedMinimalDefining_apply, sub_eq_zero]

/-- For a finite regular marked poset and admissible decomposition `(U₁, U₂)`, every saturated-chain
slice `lam a + ∑ u ∈ C, x u = markedExtend A lam x r` (`q ∈ U₂`, `q.1 ⋖ r ∈ U₁ ∪ A`) is a facet
of `Order.markedChainOrderPolytope P A lam U₁ U₂`. -/
theorem isFacet_markedCoChainFacet {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    {r : P} (hr : r ∈ U₁ ∪ A) (hqr : q.val ⋖ r) {a : A} {C : Finset {p : P // p ∉ A}}
    (hC : IsMarkedSatChain P A q a C) :
    Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂)
      (markedCoChainFacet P A lam U₁ U₂ a C r) := by
  convert isFacet_of_minimalDefining hreg hadm (.chain q hq r hr hqr a C hC) using 1
  ext x; simp [markedCoChainFacet_def, markedMinimalDefining_apply, sub_eq_zero]

/-- **Facet Classification of Marked Chain-Order Polytopes**: the facets of
`Order.markedChainOrderPolytope P A lam U₁ U₂` are precisely the zero slices on `U₂`, the cover
slices on `U₁ ∪ A`, and the saturated-chain slices across cover boundaries `U₂ ⋖ U₁ ∪ A`. -/
theorem isFacet_markedChainOrderPolytope_iff {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) (F : Set ({p : P // p ∉ A} → ℝ)) :
    Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂) F ↔
      (∃ (q : {p : P // p ∉ A}), q.val ∈ U₂ ∧ F = markedCoZeroFacet P A lam U₁ U₂ q) ∨
      (∃ (p r : P), p ∈ U₁ ∪ A ∧ r ∈ U₁ ∪ A ∧ p ⋖ r ∧
        F = markedCoCovFacet P A lam U₁ U₂ p r) ∨
      (∃ (q : {p : P // p ∉ A}) (r : P) (a : A) (C : Finset {p : P // p ∉ A}),
        q.val ∈ U₂ ∧ r ∈ U₁ ∪ A ∧ q.val ⋖ r ∧ IsMarkedSatChain P A q a C ∧
        F = markedCoChainFacet P A lam U₁ U₂ a C r) := by
  have := Fintype.ofFinite {p : P // p ∉ A}
  refine ⟨fun hF ↦ ?_, ?_⟩
  · obtain ⟨k, htight⟩ := exists_tight_defining (markedMinimalDefining P A lam U₁ U₂)
      (markedChainOrderPolytope_eq_minimal_defining hadm) hF
    obtain ⟨x₁, hx₁_int⟩ := exists_mem_interior_markedChainOrderPolytope hreg.1 hreg.2.1 hadm
    set g := markedMinimalDefining P A lam U₁ U₂ k
    let f : StrongDual ℝ ({p : P // p ∉ A} → ℝ) := g.linear.toContinuousLinearMap
    have hfg : ∀ x, f x + g 0 = g x := fun x ↦ by
      have h := g.toAffineMap.linear_apply_vsub x 0
      change g.linear (x - 0) = g x - g 0 at h; rw [sub_zero] at h
      change g.linear x + g 0 = g x; linarith
    have hQeq := markedChainOrderPolytope_eq_minimal_defining (lam := lam) hadm
    have hFeq := facet_eq_slice_of_subset (convex_markedChainOrderPolytope P A lam U₁ U₂)
      (affineDim_markedChainOrderPolytope hreg.1 hreg.2.1 hadm) hF f (-g 0)
      (fun x hx ↦ by have h := ((Set.ext_iff.mp hQeq x).mp hx) k; rw [← hfg x] at h; linarith)
      ⟨x₁, interior_subset hx₁_int, by
        have h := interior_minimalDefining_lt hreg hadm hx₁_int k; rw [← hfg x₁] at h; linarith⟩
      fun y hy ↦ by have h := htight y hy; rw [← hfg y] at h; linarith
    have hFslice : F = {x ∈ markedChainOrderPolytope P A lam U₁ U₂ | g x = 0} := by
      rw [hFeq]; ext x; refine and_congr_right fun _ ↦ ?_
      rw [← hfg x]; constructor <;> intro h <;> linarith
    cases k with
    | zero q hq =>
      refine Or.inl ⟨q, hq, ?_⟩; rw [hFslice]; ext x
      simp [markedCoZeroFacet_def, g, markedMinimalDefining_apply]
    | cov p r hp hr hcov =>
      refine Or.inr (Or.inl ⟨p, r, hp, hr, hcov, ?_⟩); rw [hFslice]; ext x
      simp [markedCoCovFacet_def, g, markedMinimalDefining_apply, sub_eq_zero]
    | chain q hq r hr hqr a C hC =>
      refine Or.inr (Or.inr ⟨q, r, a, C, hq, hr, hqr, hC, ?_⟩); rw [hFslice]; ext x
      simp [markedCoChainFacet_def, g, markedMinimalDefining_apply, sub_eq_zero]
  · rintro (⟨q, hq, rfl⟩ | ⟨p, r, hp, hr, hcov, rfl⟩ | ⟨q, r, a, C, hq, hr, hqr, hC, rfl⟩)
    exacts [isFacet_markedCoZeroFacet hreg hadm hq,
      isFacet_markedCoCovFacet hreg hadm hp hr hcov,
      isFacet_markedCoChainFacet hreg hadm hq hr hqr hC]

/-- Canonical bijection between `Order.MarkedFacetIdx P A U₁ U₂` and the facets of
`Order.markedChainOrderPolytope P A lam U₁ U₂`. -/
noncomputable def markedChainOrderPolytopeFacetEquiv {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hreg : IsRegularMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) :
    MarkedFacetIdx P A U₁ U₂ ≃
      {F : Set ({p : P // p ∉ A} → ℝ) //
        Convex.IsFacet (markedChainOrderPolytope P A lam U₁ U₂) F} :=
  Equiv.ofBijective
    (fun k ↦ ⟨{x ∈ markedChainOrderPolytope P A lam U₁ U₂ |
        markedMinimalDefining P A lam U₁ U₂ k x = 0},
      isFacet_of_minimalDefining hreg hadm k⟩)
    ⟨fun k₁ k₂ hEq ↦ by
      obtain ⟨x₀, hx₀_all, hx₀_eq, hx₀_strict⟩ :=
        exists_strict_witness_minimalDefining hreg hadm k₁
      have hx₀Q : x₀ ∈ markedChainOrderPolytope P A lam U₁ U₂ := by
        rw [markedChainOrderPolytope_eq_minimal_defining hadm]; exact hx₀_all
      have hmem₂ : markedMinimalDefining P A lam U₁ U₂ k₂ x₀ = 0 :=
        ((Set.ext_iff.mp (congrArg Subtype.val hEq) x₀).mp ⟨hx₀Q, hx₀_eq⟩).2
      exact by_contra fun hne ↦ (hx₀_strict k₂ (Ne.symm hne)).ne hmem₂,
     fun ⟨F, hF⟩ ↦ by
      rcases (isFacet_markedChainOrderPolytope_iff hreg hadm F).mp hF with
        ⟨q, hq, rfl⟩ | ⟨p, r, hp, hr, hcov, rfl⟩ | ⟨q, r, a, C, hq, hr, hqr, hC, rfl⟩
      · refine ⟨.zero q hq, Subtype.ext ?_⟩; ext x
        simp [markedCoZeroFacet_def, markedMinimalDefining_apply]
      · refine ⟨.cov p r hp hr hcov, Subtype.ext ?_⟩; ext x
        simp [markedCoCovFacet_def, markedMinimalDefining_apply, sub_eq_zero]
      · refine ⟨.chain q hq r hr hqr a C hC, Subtype.ext ?_⟩; ext x
        simp [markedCoChainFacet_def, markedMinimalDefining_apply, sub_eq_zero]⟩

/-- Along any marked saturated chain `(a, C)` ending at `q ∈ U₂`, the partial-transfer sum
`lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u` is bounded above by `markedExtend A lam v q.1`. -/
theorem markedTransfer_sum_markedSatChain_le {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    {a : A} {C : Finset {p : P // p ∉ A}} (hC : IsMarkedSatChain P A q a C)
    (v : {p : P // p ∉ A} → ℝ) :
    lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u ≤ markedExtend A lam v q.val :=
  (markedTransfer_sum_chain_le_and_lt hmark hadm hq hC (v := v)).1

/-- Telescoping equality for `markedTransfer` along the cover enumeration of a marked saturated
chain `(a, C)` when every alternative strict predecessor at each step has no larger `markedExtend`
value. -/
theorem markedTransfer_sum_markedSatChain_eq {P : Type*} [PartialOrder P] [Finite P]
    {A U₁ U₂ : Set P} {lam : A → ℝ} (hmark : IsMarkedPoset P A lam)
    (hadm : IsAdmissibleDecomposition P A U₁ U₂) {q : {p : P // p ∉ A}} (hq : q.val ∈ U₂)
    {a : A} {C : Finset {p : P // p ∉ A}} (hC : IsMarkedSatChain P A q a C)
    (v : {p : P // p ∉ A} → ℝ) (m : ℕ) (z : Fin (m + 2) → P) (hz0 : z 0 = a.val)
    (hzlast : z (Fin.last (m + 1)) = q.val) (hcov : ∀ i : Fin (m + 1), z i.castSucc ⋖ z i.succ)
    (hmemC : ∀ i : Fin (m + 1), ∃ u ∈ C, u.val = z i.succ)
    (hCmem : ∀ u ∈ C, ∃ i : Fin (m + 1), z i.succ = u.val)
    (hall : ∀ (i : Fin (m + 1)) (s : P), s < z i.succ → s ≠ z i.castSucc →
      markedExtend A lam v s ≤ markedExtend A lam v (z i.castSucc)) :
    lam a + ∑ u ∈ C, markedTransfer A lam U₂ v u = markedExtend A lam v q.val :=
  (markedTransfer_sum_chain_le_and_lt hmark hadm hq hC (v := v)).2.1 m z hz0 hzlast hcov hmemC
    hCmem hall

/-- Moving an unmarked element `q` that has no strict upper bounds in `U₂` into `U₁` preserves
admissibility of `(U₁, U₂)`. -/
theorem isAdmissibleDecomposition_insert_sdiff {P : Type*} [PartialOrder P]
    {A U₁ U₂ : Set P} (hadm : IsAdmissibleDecomposition P A U₁ U₂)
    {q : {p : P // p ∉ A}} (hqmax : ∀ u : {p : P // p ∉ A}, u.val ∈ U₂ → q ≤ u → u = q) :
    IsAdmissibleDecomposition P A (insert q.val U₁) (U₂ \ {q.val}) := by
  refine ⟨Set.disjoint_left.mpr fun p hp1 hp2 ↦
      hp1.elim hp2.2 fun hp1' ↦ Set.disjoint_left.mp hadm.1 hp1' hp2.1, ?_, ?_⟩
  · ext p; constructor
    · rintro ((rfl | hp1) | ⟨hp2, _⟩)
      exacts [q.property, hadm.u₁_subset_compl hp1, hadm.u₂_subset_compl hp2]
    · intro hpA; by_cases hpq : p = q.val
      · exact Or.inl (Or.inl hpq)
      · exact (hadm.mem_u₁_or_mem_u₂_of_notMem hpA).elim (Or.inl ∘ Or.inr)
          fun hp2 ↦ Or.inr ⟨hp2, hpq⟩
  · intro p r hpA ⟨hr2, hrne⟩ hpr
    refine ⟨hadm.2.2 hpA hr2 hpr, fun hpq ↦ hrne ?_⟩
    exact congrArg Subtype.val
      (hqmax ⟨r, hadm.u₂_subset_compl hr2⟩ hr2 (Subtype.mk_le_mk.mpr (hpq.symm.trans_le hpr)))

/-- Concrete facet witness on `(Fin 5, {0, 2, 4}, a ↦ a)` with decomposition `({3}, {1})`: the
cover slice `2 ⋖ 3` is a facet of the mixed marked chain-order polytope. -/
theorem isFacet_markedCoCovFacet_fin_five :
    Convex.IsFacet
      (markedChainOrderPolytope (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking {3} {1})
      (markedCoCovFacet (Fin 5) finFiveInteriorMarkedSet finFiveInteriorMarking {3} {1} 2 3) :=
  isFacet_markedCoCovFacet isRegularMarkedPoset_fin_five isAdmissibleDecomposition_fin_five
    (Or.inr (by simp [finFiveInteriorMarkedSet_def])) (Or.inl (Set.mem_singleton 3))
    ⟨by decide, fun z hz2 hz3 ↦ by fin_cases z <;> simp_all⟩

end DirectFacets

end Order
