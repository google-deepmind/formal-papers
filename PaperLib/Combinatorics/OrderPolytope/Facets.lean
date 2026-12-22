module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope
public import Mathlib.Order.Cover

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Facets of Order and Chain Polytopes and Hibi–Li Unimodular Equivalence

This module develops the exact facet characterizations of Stanley's order polytope $\mathcal{O}(P)$
and chain polytope $\mathcal{C}(P)$ for a finite partial order $P$, evaluates their facet counts on
the five-element poset $X$ to show $\mathcal{O}(X)$ and $\mathcal{C}(X)$ are not unimodularly
equivalent, and constructs the explicit unimodular affine equivalence between $\mathcal{O}(P)$ and
$\mathcal{C}(P)$ whenever $P$ does not contain $X$ as an induced subposet.

## Main declarations

- `Order.orderMinFacet`, `Order.orderMaxFacet`, `Order.orderCovFacet`,
  `Order.isFacet_orderMinFacet`, `Order.isFacet_orderMaxFacet`, `Order.isFacet_orderCovFacet`,
  `Order.isFacet_orderPolytope_iff`, `Order.orderPolytopeFacetEquiv`,
  `Order.faceCount_orderPolytope_facets`: exact facet classification and facet count of
  $\mathcal{O}(P)$ via minimal elements, maximal elements, and cover relations of $P$.
- `Order.chainZeroFacet`, `Order.chainMaxChainFacet`, `Order.isFacet_chainZeroFacet`,
  `Order.isFacet_chainMaxChainFacet`, `Order.isFacet_chainPolytope_iff`,
  `Order.chainPolytopeFacetEquiv`, `Order.faceCount_chainPolytope_facets`: exact facet
  classification and facet count of $\mathcal{C}(P)$ via elements and nonempty maximal chains
  of $P$.
- `Order.faceCount_orderPolytope_posetX_four`, `Order.faceCount_chainPolytope_posetX_four`,
  `Order.not_unimodularlyEquivalent_orderPolytope_chainPolytope_posetX`: facet counts $8$ and $9$
  of $\mathcal{O}(X)$ and $\mathcal{C}(X)$ and failure of unimodular equivalence on `Order.PosetX`.
- `Order.unimodularlyEquivalent_orderPolytope_chainPolytope_of_not_containsPosetX`: explicit
  unimodular equivalence $\mathcal{O}(P) \simeq_{\mathrm{unim}} \mathcal{C}(P)$ for every finite
  poset $P$ avoiding `Order.PosetX`.
-/

@[expose] public section

open Set Finset

namespace Order

/-! ### Shared hyperplane, affine-dimension, and linear-extension helpers -/

private def coordDual {P : Type*} (p : P) : StrongDual ℝ (P → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) p

private def clmSubConst {P : Type*} (f : StrongDual ℝ (P → ℝ)) (c : ℝ) : (P → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := f x - c
  linear := f.toLinearMap
  map_vadd' _ _ := by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := f.continuous.sub continuous_const

private lemma clmSubConst_apply {P : Type*} (f : StrongDual ℝ (P → ℝ)) (c : ℝ) (x : P → ℝ) :
    clmSubConst f c x = f x - c := rfl

private lemma coordDual_ne_zero {P : Type*} (p : P) : (coordDual p : StrongDual ℝ (P → ℝ)) ≠ 0 := by
  classical
  intro h; have := DFunLike.congr_fun h (Pi.single p (1 : ℝ)); simp [coordDual] at this

private lemma coordDual_sub_ne_zero {P : Type*} {p q : P} (hpq : p ≠ q) :
    (coordDual p - coordDual q : StrongDual ℝ (P → ℝ)) ≠ 0 := by
  classical
  intro h; have := DFunLike.congr_fun h (Pi.single p (1 : ℝ)); simp [coordDual, hpq] at this

private lemma sum_coordDual_ne_zero {P : Type*} {K : Finset P} (hKne : K.Nonempty) :
    (∑ p ∈ K, coordDual p : StrongDual ℝ (P → ℝ)) ≠ 0 := by
  classical
  obtain ⟨p, hpK⟩ := hKne
  intro h
  have h1 := DFunLike.congr_fun h (Pi.single p (1 : ℝ))
  simp only [FunLike.coe_sum, Finset.sum_apply, coordDual, ContinuousLinearMap.proj_apply,
    zero_apply] at h1
  rw [Finset.sum_eq_single p (fun q _ hqp ↦ Pi.single_eq_of_ne hqp _) (fun hp ↦ absurd hpK hp),
    Pi.single_eq_same] at h1
  exact one_ne_zero h1

private lemma isFace_hyperplane_slice {P : Type*} {Q : Set (P → ℝ)}
    (f : StrongDual ℝ (P → ℝ)) (c : ℝ) (hle : ∀ x ∈ Q, f x ≤ c) :
    Convex.IsFace Q {x ∈ Q | f x = c} := fun ⟨x₀, hx₀Q, hx₀eq⟩ ↦
  ⟨f, by ext x; exact and_congr_right fun hxQ ↦
    ⟨fun hfx y hyQ ↦ hfx ▸ hle y hyQ, fun hmax ↦ le_antisymm (hle x hxQ) (hx₀eq ▸ hmax x₀ hx₀Q)⟩⟩

private lemma vectorSpan_le_ker {P : Type*} {F : Set (P → ℝ)} (f : StrongDual ℝ (P → ℝ)) (c : ℝ)
    (hF : ∀ x ∈ F, f x = c) : vectorSpan ℝ F ≤ LinearMap.ker f.toLinearMap := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
    map_sub, hF a ha, hF b hb, sub_self]

private lemma affineDim_le_card_sub_two_of_two_eqs {P : Type*} [Fintype P] {F : Set (P → ℝ)}
    {f₁ f₂ : StrongDual ℝ (P → ℝ)} {c₁ c₂ : ℝ}
    (hF₁ : ∀ x ∈ F, f₁ x = c₁) (hF₂ : ∀ x ∈ F, f₂ x = c₂)
    (hf₁ : f₁ ≠ 0) (hv : ∃ v : P → ℝ, f₁ v = 0 ∧ f₂ v ≠ 0) :
    Convex.affineDim F + 2 ≤ Fintype.card P := by
  have hdim_le : Convex.affineDim F ≤
      Module.finrank ℝ (↥(LinearMap.ker f₁.toLinearMap ⊓ LinearMap.ker f₂.toLinearMap)) :=
    Submodule.finrank_mono (le_inf (vectorSpan_le_ker f₁ c₁ hF₁) (vectorSpan_le_ker f₂ c₂ hF₂))
  have hker₁ : Module.finrank ℝ (LinearMap.ker f₁.toLinearMap) + 1 = Fintype.card P := by
    simpa [Module.finrank_pi] using Module.Dual.finrank_ker_add_one_of_ne_zero
      (show f₁.toLinearMap ≠ 0 from fun h ↦ hf₁ (ContinuousLinearMap.ext (LinearMap.congr_fun h)))
  obtain ⟨v, hv₁, hv₂⟩ := hv
  have hlt : LinearMap.ker f₁.toLinearMap ⊓ LinearMap.ker f₂.toLinearMap <
      LinearMap.ker f₁.toLinearMap :=
    lt_of_le_of_ne inf_le_left fun heq ↦ hv₂ <| by
      have hvmem : v ∈ LinearMap.ker f₁.toLinearMap ⊓ LinearMap.ker f₂.toLinearMap := by
        rw [heq]; exact LinearMap.mem_ker.mpr hv₁
      exact LinearMap.mem_ker.mp hvmem.2
  have hstrict := Submodule.finrank_lt_finrank_of_lt hlt; omega

private lemma exists_tight_defining {P ι : Type*} [Finite P] [Finite ι]
    (g : ι → (P → ℝ) →ᴬ[ℝ] ℝ) {Q F : Set (P → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hF : Convex.IsFacet Q F) : ∃ i, ∀ y ∈ F, g i y = 0 := by
  have := Fintype.ofFinite P
  have htight := Convex.isFace_eq_inter_tight_defining g hQ hF.1 hF.2.1
  by_contra hnone; push Not at hnone
  apply hF.2.2.1; rw [htight]; ext x
  refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun i hi ↦ ?_⟩⟩
  obtain ⟨y, hyF, hyne⟩ := hnone i; exact absurd (hi y hyF) hyne

private lemma isFacet_of_slice_defining {P ι : Type*} [Fintype P] [Finite ι]
    (g : ι → (P → ℝ) →ᴬ[ℝ] ℝ) {Q : Set (P → ℝ)} (hQ : Q = {x | ∀ i, g i x ≤ 0})
    (hQdim : Convex.affineDim Q = Fintype.card P)
    (f : StrongDual ℝ (P → ℝ)) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c)
    {x₀ : P → ℝ} (hx₀Q : x₀ ∈ Q) (hx₀eq : f x₀ = c)
    (hactive : ∀ i, g i x₀ = 0 → ∀ v : P → ℝ, f v = 0 → (g i).linear v = 0) :
    Convex.IsFacet Q {x ∈ Q | f x = c} := by
  classical
  have := Fintype.ofFinite ι
  have hgx₀ : ∀ i, g i x₀ ≤ 0 := fun i ↦ (hQ ▸ hx₀Q) i
  have hcont_g (i : ι) (v : P → ℝ) : g i (x₀ + v) = g i x₀ + (g i).linear v := by
    have h := (g i).toAffineMap.linear_apply_vsub (x₀ + v) x₀
    change (g i).linear (x₀ + v - x₀) = g i (x₀ + v) - g i x₀ at h
    rw [add_sub_cancel_left] at h; linarith
  have hnhds : ∀ᶠ v : P → ℝ in nhds (0 : P → ℝ), ∀ i : ι, g i x₀ < 0 → g i (x₀ + v) ≤ 0 := by
    have hlt_all : ∀ᶠ v : P → ℝ in nhds (0 : P → ℝ),
        ∀ i ∈ Finset.univ.filter (fun i : ι ↦ g i x₀ < 0), g i (x₀ + v) < 0 :=
      (Filter.eventually_all_finset _).mpr fun i hi ↦
        ((g i).continuous.comp (continuous_const.add continuous_id)).continuousAt.eventually_lt
          continuousAt_const (by simpa using (Finset.mem_filter.mp hi).2)
    exact hlt_all.mono fun v hv i hi ↦ (hv i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)).le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hspan : vectorSpan ℝ {x ∈ Q | f x = c} = LinearMap.ker f.toLinearMap := by
    refine le_antisymm (vectorSpan_le_ker f c fun _ hx ↦ hx.2) fun v hv ↦ ?_
    have hfv : f v = 0 := LinearMap.mem_ker.mp hv
    let t : ℝ := (ε / 2) / (‖v‖ + 1); have htp : 0 < t := div_pos (half_pos hε) (by positivity)
    have hnorm : ‖t • v‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg htp.le]
      have : t * ‖v‖ ≤ ε / 2 := by
        dsimp [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖v‖ + 1)]; nlinarith
      linarith
    have hmem : x₀ + t • v ∈ {x ∈ Q | f x = c} := by
      refine ⟨?_, by rw [map_add, map_smul, hx₀eq, hfv, smul_zero, add_zero]⟩
      rw [hQ]; intro i
      by_cases hi : g i x₀ = 0
      · rw [hcont_g i (t • v), hi, hactive i hi (t • v) (by rw [map_smul, hfv, smul_zero]),
          add_zero]
      · exact hball (by rwa [Metric.mem_ball, dist_zero_right]) i (lt_of_le_of_ne (hgx₀ i) hi)
    have htv : t • v ∈ vectorSpan ℝ {x ∈ Q | f x = c} := by
      simpa [vsub_eq_sub, add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem ⟨hx₀Q, hx₀eq⟩
    simpa [inv_smul_smul₀ htp.ne'] using (vectorSpan ℝ {x ∈ Q | f x = c}).smul_mem t⁻¹ htv
  refine ⟨isFace_hyperplane_slice f c hle, ⟨x₀, hx₀Q, hx₀eq⟩, fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2, ?_⟩
  rw [Convex.affineDim_def, hspan, hQdim]
  simpa [Module.finrank_pi] using Module.Dual.finrank_ker_add_one_of_ne_zero
    (show f.toLinearMap ≠ 0 from fun h ↦ hf (ContinuousLinearMap.ext (LinearMap.congr_fun h)))

private lemma facet_eq_slice_of_subset {P : Type*} [Fintype P] {Q F : Set (P → ℝ)}
    (hQconv : Convex ℝ Q) (hQdim : Convex.affineDim Q = Fintype.card P)
    (hF : Convex.IsFacet Q F) (f : StrongDual ℝ (P → ℝ)) (c : ℝ)
    (hle : ∀ x ∈ Q, f x ≤ c) (hstrict : ∃ y ∈ Q, f y < c) (hFeq : ∀ x ∈ F, f x = c) :
    F = {x ∈ Q | f x = c} := by
  set H : Set (P → ℝ) := {x ∈ Q | f x = c}
  have hHface : Convex.IsFace Q H := isFace_hyperplane_slice f c hle
  have hFH : F ⊆ H := fun x hx ↦ ⟨hF.1.subset hx, hFeq x hx⟩
  have hHdim := Convex.affineDim_lt_of_isFace_ne hQconv hHface (hF.2.1.mono hFH) fun hEq ↦ by
    obtain ⟨y, hyQ, hylt⟩ := hstrict; exact hylt.ne (hEq ▸ hyQ).2
  by_contra hne
  have hFlt := Convex.affineDim_lt_of_isFace_ne (hHface.convex hQconv)
    (hF.1.mono hHface.subset hFH) hF.2.1 hne
  have := hF.2.2.2; rw [hQdim] at this hHdim; omega

private lemma exists_linearExtension_last {P : Type*} [PartialOrder P] [Fintype P]
    {p : P} (hp : IsMax p) :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension ∧
      (e.symm p : ℕ) = Fintype.card P - 1 := by
  classical
  obtain ⟨e', he'⟩ := Equiv.exists_isLinearExtension {q : P // q ≠ p}
  let f := (linearExtensionLastFiberEquiv (Fintype.card_pos_iff.mpr ⟨p⟩) hp).symm ⟨e', he'⟩
  exact ⟨f.val.val, f.val.property, by rw [f.val.val.symm_apply_eq.mpr f.property.symm]⟩

private lemma exists_linearExtension_first {P : Type*} [PartialOrder P] [Fintype P]
    {p : P} (hp : IsMin p) :
    ∃ e : Fin (Fintype.card P) ≃ P, e.IsLinearExtension ∧ (e.symm p : ℕ) = 0 := by
  obtain ⟨e, he, hlast⟩ := exists_linearExtension_last (P := Pᵒᵈ) (p := OrderDual.toDual p)
    (isMax_toDual_iff.mpr hp)
  let e' := ((linearExtensionOrderDualEquiv P).symm ⟨e, he⟩)
  refine ⟨e'.val, e'.property, ?_⟩
  have hpos : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨p⟩
  have h0 : e'.val ⟨0, hpos⟩ = p := by
    change OrderDual.ofDual (e (⟨0, hpos⟩ : Fin (Fintype.card P)).rev) = p
    rw [show (⟨0, hpos⟩ : Fin (Fintype.card P)).rev = e.symm (OrderDual.toDual p) from
      Fin.ext (by simp only [Fin.val_rev]; exact hlast.symm), Equiv.apply_symm_apply]; rfl
  rw [e'.val.symm_apply_eq.mpr h0.symm]

private lemma exists_strictMono_covBy {P : Type*} [PartialOrder P] [Fintype P]
    {p q : P} (hpq : p ⋖ q) :
    ∃ f : P → ℕ, f p = f q ∧ (∀ r, f r < Fintype.card P) ∧
      ∀ r s, r < s → (r, s) ≠ (p, q) → f r < f s := by
  classical
  let L := {r : P // r ≤ q ∧ r ≠ p ∧ r ≠ q}
  let U := {r : P // ¬ r ≤ q}
  obtain ⟨eL, heL⟩ := Equiv.exists_isLinearExtension L
  obtain ⟨eU, heU⟩ := Equiv.exists_isLinearExtension U
  let nL := Fintype.card L; let nU := Fintype.card U
  have hsum : nL + 2 + nU = Fintype.card P := by
    let FL := Finset.univ.filter fun r : P ↦ r ≤ q ∧ r ≠ p ∧ r ≠ q
    let FU := Finset.univ.filter fun r : P ↦ ¬ r ≤ q
    have hdisj : Disjoint FL (insert p (insert q FU)) := Finset.disjoint_left.mpr fun r hr ↦ by
      simp only [FL, FU, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        not_or] at hr ⊢
      exact ⟨hr.2.1, hr.2.2, fun h ↦ h hr.1⟩
    have hunion : FL ∪ insert p (insert q FU) = Finset.univ := by
      ext r
      simp only [FL, FU, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, iff_true]; tauto
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Finset.card_insert_of_notMem (by simp [FU, hpq.ne, hpq.le]),
      Finset.card_insert_of_notMem (by simp [FU])] at hcard
    have hL : nL = FL.card := Fintype.card_subtype _
    have hU : nU = FU.card := Fintype.card_subtype _
    omega
  let f : P → ℕ := fun r ↦
    if hrq : r ≤ q then
      if hrpq : r = p ∨ r = q then nL
      else (eL.symm ⟨r, hrq, (not_or.mp hrpq).1, (not_or.mp hrpq).2⟩ : ℕ)
    else nL + 1 + (eU.symm ⟨r, hrq⟩ : ℕ)
  have hf_p : f p = nL := by simp [f, hpq.le]
  have hf_q : f q = nL := by simp [f]
  refine ⟨f, hf_p.trans hf_q.symm, fun r ↦ ?_, fun r s hrs hne ↦ ?_⟩
  · dsimp only [f]; split_ifs with hrq hrpq
    · omega
    · have := (eL.symm ⟨r, hrq, (not_or.mp hrpq).1, (not_or.mp hrpq).2⟩).isLt; omega
    · have := (eU.symm ⟨r, hrq⟩).isLt; omega
  · by_cases hrq : r ≤ q
    · by_cases hrpq : r = p ∨ r = q
      · have hsU : ¬ s ≤ q := fun hsq ↦ by
          rcases hrpq with rfl | rfl
          · exact hpq.2 hrs (lt_of_le_of_ne hsq fun h ↦ hne (Prod.ext rfl h))
          · exact hrs.not_ge hsq
        simp only [f, hrq, hrpq, hsU, ↓reduceDIte]; omega
      · have hfr : f r = (eL.symm ⟨r, hrq, (not_or.mp hrpq).1, (not_or.mp hrpq).2⟩ : ℕ) := by
          simp [f, hrq, hrpq]
        have hrlt : f r < nL := hfr ▸ (eL.symm _).isLt
        by_cases hsq : s ≤ q
        · by_cases hspq : s = p ∨ s = q
          · simp [f, hsq, hspq, hrlt]
          · simp only [f, hrq, hrpq, hsq, hspq, ↓reduceDIte]
            exact heL.symm_lt_of_lt (show (⟨r, _⟩ : L) < ⟨s, _⟩ from hrs)
        · simp only [f, hrq, hrpq, hsq, ↓reduceDIte]
          have := (eL.symm ⟨r, hrq, (not_or.mp hrpq).1, (not_or.mp hrpq).2⟩).isLt; omega
    · have hsU : ¬ s ≤ q := fun hsq ↦ hrq (hrs.le.trans hsq)
      simp only [f, hrq, hsU, ↓reduceDIte]
      exact Nat.add_lt_add_left (heU.symm_lt_of_lt (show (⟨r, hrq⟩ : U) < ⟨s, hsU⟩ from hrs)) _

/-! ### Facets of $\mathcal{O}(P)$ -/

section OrderPolytopeFacets

variable (P : Type*) [PartialOrder P]

/-- The slice of `Order.orderPolytope P` where coordinate `p` equals `0` (a facet when `IsMin p`).
-/
def orderMinFacet (p : P) : Set (P → ℝ) := {x ∈ orderPolytope P | x p = 0}

/-- The slice of `Order.orderPolytope P` where coordinate `p` equals `1` (a facet when `IsMax p`).
-/
def orderMaxFacet (p : P) : Set (P → ℝ) := {x ∈ orderPolytope P | x p = 1}

/-- The slice of `Order.orderPolytope P` where coordinates `p` and `q` coincide (a facet when
`p ⋖ q`). -/
def orderCovFacet (p q : P) : Set (P → ℝ) := {x ∈ orderPolytope P | x p = x q}

theorem orderMinFacet_def (p : P) : orderMinFacet P p = {x ∈ orderPolytope P | x p = 0} := rfl

theorem orderMaxFacet_def (p : P) : orderMaxFacet P p = {x ∈ orderPolytope P | x p = 1} := rfl

theorem orderCovFacet_def (p q : P) : orderCovFacet P p q = {x ∈ orderPolytope P | x p = x q} := rfl

variable {P}

@[simp, grind =] lemma mem_orderMinFacet {p : P} {x : P → ℝ} :
    x ∈ orderMinFacet P p ↔ x ∈ orderPolytope P ∧ x p = 0 := Iff.rfl

@[simp, grind =] lemma mem_orderMaxFacet {p : P} {x : P → ℝ} :
    x ∈ orderMaxFacet P p ↔ x ∈ orderPolytope P ∧ x p = 1 := Iff.rfl

@[simp, grind =] lemma mem_orderCovFacet {p q : P} {x : P → ℝ} :
    x ∈ orderCovFacet P p q ↔ x ∈ orderPolytope P ∧ x p = x q := Iff.rfl

private def orderDefining (i : P ⊕ P ⊕ {pq : P × P // pq.1 < pq.2}) : (P → ℝ) →ᴬ[ℝ] ℝ :=
  match i with
  | Sum.inl p => clmSubConst (-coordDual p) 0
  | Sum.inr (Sum.inl p) => clmSubConst (coordDual p) 1
  | Sum.inr (Sum.inr pq) => clmSubConst (coordDual pq.val.1 - coordDual pq.val.2) 0

private lemma orderPolytope_eq_defining :
    orderPolytope P = {x : P → ℝ | ∀ i, orderDefining i x ≤ 0} := by
  ext x
  simp only [mem_orderPolytope, Set.mem_ofPred_eq, orderDefining, Sum.forall, Subtype.forall,
    Prod.forall, clmSubConst_apply, coordDual, neg_apply, sub_apply, ContinuousLinearMap.proj_apply,
    sub_zero, neg_nonpos, sub_nonpos]
  exact ⟨fun ⟨h01, hle⟩ ↦ ⟨fun p ↦ (h01 p).1, fun p ↦ (h01 p).2, fun _ _ hlt ↦ hle hlt.le⟩,
    fun ⟨h0, h1, hlt⟩ ↦ ⟨fun p ↦ ⟨h0 p, h1 p⟩, fun p q hpq ↦
      (eq_or_lt_of_le hpq).elim (· ▸ le_rfl) (hlt p q)⟩⟩

variable [Finite P]

private lemma exists_interior_orderMinFacet {p : P} (hp : IsMin p) :
    ∃ x₀ ∈ orderMinFacet P p, (∀ r, r ≠ p → 0 < x₀ r) ∧ (∀ r, x₀ r < 1) ∧
      (∀ r s, r < s → x₀ r < x₀ s) := by
  have := Fintype.ofFinite P
  obtain ⟨e, he, hsp⟩ := exists_linearExtension_first hp
  let n : ℕ := Fintype.card P
  let x₀ : P → ℝ := fun r ↦ ((e.symm r : ℕ) : ℝ) / (n + 1 : ℝ)
  have hx₀_lt1 : ∀ r, x₀ r < 1 := fun r ↦ by
    dsimp [x₀]; rw [div_lt_one (by positivity)]
    have : ((e.symm r : ℕ) : ℝ) < n := by exact_mod_cast (e.symm r).isLt
    linarith
  have hx₀_strict : ∀ r s, r < s → x₀ r < x₀ s := fun r s hrs ↦
    div_lt_div_of_pos_right (by exact_mod_cast he.symm_lt_of_lt hrs) (by positivity)
  have hx₀_pos : ∀ r, r ≠ p → 0 < x₀ r := fun r hrp ↦ by
    dsimp [x₀]; refine div_pos ?_ (by positivity)
    exact_mod_cast Nat.pos_of_ne_zero fun h0 ↦ hrp (e.symm.injective (Fin.ext (by omega)))
  exact ⟨x₀, ⟨⟨fun r ↦ ⟨by dsimp [x₀]; positivity, (hx₀_lt1 r).le⟩,
    fun r s hrs ↦ (eq_or_lt_of_le hrs).elim (· ▸ le_rfl) fun hlt ↦ (hx₀_strict r s hlt).le⟩,
    by simp [x₀, hsp]⟩, hx₀_pos, hx₀_lt1, hx₀_strict⟩

private lemma exists_interior_orderMaxFacet {p : P} (hp : IsMax p) :
    ∃ x₀ ∈ orderMaxFacet P p, (∀ r, 0 < x₀ r) ∧ (∀ r, r ≠ p → x₀ r < 1) ∧
      (∀ r s, r < s → x₀ r < x₀ s) := by
  classical
  have := Fintype.ofFinite P
  obtain ⟨e, he, hsp⟩ := exists_linearExtension_last hp
  let n : ℕ := Fintype.card P
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨p⟩
  let x₀ : P → ℝ := fun r ↦ (((e.symm r : ℕ) : ℝ) + 1) / (n : ℝ)
  have hx₀_p : x₀ p = 1 := by
    dsimp [x₀]; rw [hsp, Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel,
      div_self (Nat.cast_ne_zero.mpr hn_pos.ne')]
  have hx₀_pos : ∀ r, 0 < x₀ r := fun r ↦ div_pos (by positivity) (Nat.cast_pos.mpr hn_pos)
  have hx₀_strict : ∀ r s, r < s → x₀ r < x₀ s := fun r s hrs ↦
    div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ (he.symm_lt_of_lt hrs))
      (Nat.cast_pos.mpr hn_pos)
  have hx₀_lt1 : ∀ r, r ≠ p → x₀ r < 1 := fun r hrp ↦ by
    dsimp [x₀]; rw [div_lt_one (Nat.cast_pos.mpr hn_pos)]
    have hlt : (e.symm r : ℕ) < n - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt (e.symm r).isLt)
      fun heq ↦ hrp (e.symm.injective (Fin.ext (by omega)))
    exact_mod_cast (by omega : (e.symm r : ℕ) + 1 < n)
  exact ⟨x₀, ⟨⟨fun r ↦ ⟨(hx₀_pos r).le, if hrp : r = p then hrp ▸ hx₀_p.le else (hx₀_lt1 r hrp).le⟩,
    fun r s hrs ↦ (eq_or_lt_of_le hrs).elim (· ▸ le_rfl) fun hlt ↦ (hx₀_strict r s hlt).le⟩,
    hx₀_p⟩, hx₀_pos, hx₀_lt1, hx₀_strict⟩

private lemma exists_interior_orderCovFacet {p q : P} (hpq : p ⋖ q) :
    ∃ x₀ ∈ orderCovFacet P p q, (∀ r, 0 < x₀ r ∧ x₀ r < 1) ∧
      (∀ r s, r < s → (r, s) ≠ (p, q) → x₀ r < x₀ s) := by
  have := Fintype.ofFinite P
  obtain ⟨f, hfpq, hflt, hfstrict⟩ := exists_strictMono_covBy hpq
  let n : ℕ := Fintype.card P
  let x₀ : P → ℝ := fun r ↦ ((f r : ℝ) + 1) / (n + 1 : ℝ)
  have hx₀_01 : ∀ r, 0 < x₀ r ∧ x₀ r < 1 := fun r ↦
    ⟨div_pos (by positivity) (by positivity), by
      dsimp [x₀]; rw [div_lt_one (by positivity)]; exact_mod_cast Nat.succ_lt_succ (hflt r)⟩
  have hx₀_lt : ∀ r s, r < s → (r, s) ≠ (p, q) → x₀ r < x₀ s := fun r s hrs hne ↦
    div_lt_div_of_pos_right (by exact_mod_cast Nat.succ_lt_succ (hfstrict r s hrs hne))
      (by positivity)
  have hx₀_pq : x₀ p = x₀ q := by simp [x₀, hfpq]
  refine ⟨x₀, ⟨⟨fun r ↦ ⟨(hx₀_01 r).1.le, (hx₀_01 r).2.le⟩, fun r s hrs ↦ ?_⟩, hx₀_pq⟩,
    hx₀_01, hx₀_lt⟩
  rcases eq_or_lt_of_le hrs with rfl | hlt
  · exact le_rfl
  · by_cases hpair : (r, s) = (p, q)
    · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩; exact hx₀_pq.le
    · exact (hx₀_lt r s hlt hpair).le

/-- For a minimal element `p` of a finite poset `P`, `Order.orderMinFacet P p` is a facet of
`Order.orderPolytope P`. -/
theorem isFacet_orderMinFacet {p : P} (hp : IsMin p) :
    Convex.IsFacet (orderPolytope P) (orderMinFacet P p) := by
  have := Fintype.ofFinite P
  obtain ⟨x₀, hx₀, hpos, hlt1, hstrict⟩ := exists_interior_orderMinFacet hp
  rw [show orderMinFacet P p = {x ∈ orderPolytope P | (-coordDual p) x = 0} by
    ext x; simp [orderMinFacet, coordDual]]
  refine isFacet_of_slice_defining orderDefining orderPolytope_eq_defining
    (affineDim_orderPolytope P) (-coordDual p) 0 (neg_ne_zero.mpr (coordDual_ne_zero p))
    (fun x hx ↦ by simp [coordDual, (hx.1 p).1])
    ⟨1, one_mem_orderPolytope P, by simp [coordDual]⟩ hx₀.1 (by simp [coordDual, hx₀.2]) ?_
  rintro (r | r | ⟨⟨r, s⟩, hrs⟩) hact v hv
  · have hxr : x₀ r = 0 := by simpa [orderDefining, clmSubConst_apply, coordDual] using hact
    obtain rfl : r = p := by_contra fun hne ↦ (hpos r hne).ne' hxr
    exact hv
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact)
      (hlt1 r).ne
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact)
      (hstrict r s hrs).ne

/-- For a maximal element `p` of a finite poset `P`, `Order.orderMaxFacet P p` is a facet of
`Order.orderPolytope P`. -/
theorem isFacet_orderMaxFacet {p : P} (hp : IsMax p) :
    Convex.IsFacet (orderPolytope P) (orderMaxFacet P p) := by
  have := Fintype.ofFinite P
  obtain ⟨x₀, hx₀, hpos, hlt1, hstrict⟩ := exists_interior_orderMaxFacet hp
  rw [show orderMaxFacet P p = {x ∈ orderPolytope P | (coordDual p) x = 1} by
    ext x; simp [orderMaxFacet, coordDual]]
  refine isFacet_of_slice_defining orderDefining orderPolytope_eq_defining
    (affineDim_orderPolytope P) (coordDual p) 1 (coordDual_ne_zero p)
    (fun x hx ↦ (hx.1 p).2) ⟨0, zero_mem_orderPolytope P, by simp [coordDual]⟩ hx₀.1 hx₀.2 ?_
  rintro (r | r | ⟨⟨r, s⟩, hrs⟩) hact v hv
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual] using hact) (hpos r).ne'
  · have hxr : x₀ r = 1 := by
      simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact
    obtain rfl : r = p := by_contra fun hne ↦ (hlt1 r hne).ne hxr
    exact hv
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact)
      (hstrict r s hrs).ne

/-- For a covering pair `p ⋖ q` in a finite poset `P`, `Order.orderCovFacet P p q` is a facet of
`Order.orderPolytope P`. -/
theorem isFacet_orderCovFacet {p q : P} (hpq : p ⋖ q) :
    Convex.IsFacet (orderPolytope P) (orderCovFacet P p q) := by
  have := Fintype.ofFinite P
  obtain ⟨x₀, hx₀, h01, hstrict⟩ := exists_interior_orderCovFacet hpq
  let U : UpperSet P := ⟨{r : P | ¬ r ≤ p}, fun _ _ hrs hr hsp ↦ hr (hrs.trans hsp)⟩
  have hqU : q ∈ U := fun hqp ↦ hpq.lt.not_ge hqp
  have hpU : p ∉ U := fun h ↦ h le_rfl
  rw [show orderCovFacet P p q = {x ∈ orderPolytope P | (coordDual p - coordDual q) x = 0} by
    ext x; simp [orderCovFacet, coordDual, sub_eq_zero]]
  refine isFacet_of_slice_defining orderDefining orderPolytope_eq_defining
    (affineDim_orderPolytope P) (coordDual p - coordDual q) 0 (coordDual_sub_ne_zero hpq.ne)
    (fun x hx ↦ sub_nonpos.mpr (hx.2 hpq.le))
    ⟨U.charVec, U.charVec_mem_orderPolytope, by simp [coordDual, hpU, hqU]⟩
    hx₀.1 (by simp [coordDual, hx₀.2]) ?_
  rintro (r | r | ⟨⟨r, s⟩, hrs⟩) hact v hv
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual] using hact) (h01 r).1.ne'
  · exact absurd (by simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact)
      (h01 r).2.ne
  · have hxrs : x₀ r = x₀ s := by
      simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact
    rcases Prod.mk.inj (by_contra fun hne ↦ (hstrict r s hrs hne).ne hxrs) with ⟨rfl, rfl⟩
    exact hv

/-- Exact facet classification for `Order.orderPolytope P`: a subset `F ⊆ (P → ℝ)` is a facet of
`Order.orderPolytope P` if and only if `F` is `Order.orderMinFacet P p` for a minimal element `p`,
`Order.orderMaxFacet P p` for a maximal element `p`, or `Order.orderCovFacet P p q` for a cover
relation `p ⋖ q`. -/
theorem isFacet_orderPolytope_iff {F : Set (P → ℝ)} :
    Convex.IsFacet (orderPolytope P) F ↔
      (∃ p : P, IsMin p ∧ F = orderMinFacet P p) ∨
      (∃ p : P, IsMax p ∧ F = orderMaxFacet P p) ∨
      (∃ p q : P, p ⋖ q ∧ F = orderCovFacet P p q) := by
  classical
  have := Fintype.ofFinite P
  refine ⟨fun hF ↦ ?_, fun h ↦ by
    rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, q, hpq, rfl⟩
    exacts [isFacet_orderMinFacet hp, isFacet_orderMaxFacet hp, isFacet_orderCovFacet hpq]⟩
  have hdimF : Convex.affineDim F + 1 = Fintype.card P := by
    rw [← affineDim_orderPolytope P]; exact hF.2.2.2
  rcases exists_tight_defining orderDefining orderPolytope_eq_defining hF with
    ⟨p | p | ⟨⟨p, q⟩, hpq⟩, hact⟩
  · have hF0 : ∀ y ∈ F, y p = 0 := fun y hy ↦ by
      simpa [orderDefining, clmSubConst_apply, coordDual] using hact y hy
    have hpmin : IsMin p := fun r hrp ↦ by
      by_contra hnot
      have hlt : r < p := lt_of_le_of_ne hrp fun heq ↦ hnot (heq ▸ le_rfl)
      have hcodim := affineDim_le_card_sub_two_of_two_eqs (f₁ := coordDual p) (f₂ := coordDual r)
        (c₁ := 0) (c₂ := 0) hF0 (fun y hy ↦ le_antisymm
          ((hF.1.subset hy).2 hlt.le |>.trans (hF0 y hy).le) ((hF.1.subset hy).1 r).1)
        (coordDual_ne_zero p) ⟨Pi.single r 1, by simp [coordDual, hlt.ne'], by simp [coordDual]⟩
      omega
    have hEq := facet_eq_slice_of_subset (convex_orderPolytope P) (affineDim_orderPolytope P) hF
      (-coordDual p) 0 (fun x hx ↦ by simp [coordDual, (hx.1 p).1])
      ⟨1, one_mem_orderPolytope P, by simp [coordDual]⟩ (fun y hy ↦ by simp [coordDual, hF0 y hy])
    exact Or.inl ⟨p, hpmin, by rw [hEq]; ext x; simp [orderMinFacet, coordDual]⟩
  · have hF1 : ∀ y ∈ F, y p = 1 := fun y hy ↦ by
      simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact y hy
    have hpmax : IsMax p := fun r hpr ↦ by
      by_contra hnot
      have hlt : p < r := lt_of_le_of_ne hpr fun heq ↦ hnot (heq ▸ le_rfl)
      have hcodim := affineDim_le_card_sub_two_of_two_eqs (f₁ := coordDual p) (f₂ := coordDual r)
        (c₁ := 1) (c₂ := 1) hF1 (fun y hy ↦ le_antisymm ((hF.1.subset hy).1 r).2
          ((hF1 y hy).ge.trans ((hF.1.subset hy).2 hlt.le)))
        (coordDual_ne_zero p) ⟨Pi.single r 1, by simp [coordDual, hlt.ne], by simp [coordDual]⟩
      omega
    have hEq := facet_eq_slice_of_subset (convex_orderPolytope P) (affineDim_orderPolytope P) hF
      (coordDual p) 1 (fun x hx ↦ (hx.1 p).2)
      ⟨0, zero_mem_orderPolytope P, by simp [coordDual]⟩ hF1
    exact Or.inr (Or.inl ⟨p, hpmax, by rw [hEq]; ext x; simp [orderMaxFacet, coordDual]⟩)
  · have hFpq : ∀ y ∈ F, y p = y q := fun y hy ↦ by
      simpa [orderDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact y hy
    have hcov : p ⋖ q := ⟨hpq, fun r hpr hrq ↦ by
      have hcodim := affineDim_le_card_sub_two_of_two_eqs
        (f₁ := coordDual p - coordDual q) (f₂ := coordDual p - coordDual r) (c₁ := 0) (c₂ := 0)
        (fun y hy ↦ sub_eq_zero.mpr (hFpq y hy))
        (fun y hy ↦ sub_eq_zero.mpr (le_antisymm ((hF.1.subset hy).2 hpr.le)
          (((hF.1.subset hy).2 hrq.le).trans (hFpq y hy).ge)))
        (coordDual_sub_ne_zero hpq.ne)
        ⟨Pi.single r 1, by simp [coordDual, hpr.ne, hrq.ne'], by simp [coordDual, hpr.ne]⟩
      omega⟩
    let U : UpperSet P := ⟨{r : P | ¬ r ≤ p}, fun _ _ hrs hr hsp ↦ hr (hrs.trans hsp)⟩
    have hqU : q ∈ U := fun hqp ↦ hpq.not_ge hqp
    have hpU : p ∉ U := fun h ↦ h le_rfl
    have hEq := facet_eq_slice_of_subset (convex_orderPolytope P) (affineDim_orderPolytope P) hF
      (coordDual p - coordDual q) 0 (fun x hx ↦ sub_nonpos.mpr (hx.2 hpq.le))
      ⟨U.charVec, U.charVec_mem_orderPolytope, by simp [coordDual, hpU, hqU]⟩
      (fun y hy ↦ sub_eq_zero.mpr (hFpq y hy))
    exact Or.inr (Or.inr ⟨p, q, hcov, by
      rw [hEq]; ext x; simp [orderCovFacet, coordDual, sub_eq_zero]⟩)

end OrderPolytopeFacets

/-- Canonical bijection between the facets of `Order.orderPolytope P` and the disjoint union of
minimal elements, maximal elements, and cover relations of `P`. -/
noncomputable def orderPolytopeFacetEquiv (P : Type*) [PartialOrder P] [Finite P] :
    ({p : P // IsMin p} ⊕ {p : P // IsMax p} ⊕ {pq : P × P // pq.1 ⋖ pq.2}) ≃
      {F : Set (P → ℝ) // Convex.IsFacet (orderPolytope P) F} :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl p => ⟨orderMinFacet P p.val, isFacet_orderMinFacet p.property⟩
      | Sum.inr (Sum.inl p) => ⟨orderMaxFacet P p.val, isFacet_orderMaxFacet p.property⟩
      | Sum.inr (Sum.inr pq) => ⟨orderCovFacet P pq.val.1 pq.val.2, isFacet_orderCovFacet
          pq.property⟩)
    ⟨by
      rintro (⟨p₁, hp₁⟩ | ⟨p₁, hp₁⟩ | ⟨⟨p₁, q₁⟩, h₁⟩)
        (⟨p₂, hp₂⟩ | ⟨p₂, hp₂⟩ | ⟨⟨p₂, q₂⟩, h₂⟩) h
      all_goals have hEq := congrArg Subtype.val h; dsimp only at hEq
      · obtain ⟨x₀, hx₀, hpos, _, _⟩ := exists_interior_orderMinFacet hp₁
        by_contra hne
        exact (hpos p₂ fun heq ↦ hne (congrArg Sum.inl (Subtype.ext heq.symm))).ne' (hEq ▸ hx₀).2
      · obtain ⟨x₀, hx₀, _, hlt1, _⟩ := exists_interior_orderMinFacet hp₁
        exact ((hlt1 p₂).ne (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, _, _, hstrict⟩ := exists_interior_orderMinFacet hp₁
        exact ((hstrict p₂ q₂ h₂.lt).ne (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, hpos, _, _⟩ := exists_interior_orderMaxFacet hp₁
        exact ((hpos p₂).ne' (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, _, hlt1, _⟩ := exists_interior_orderMaxFacet hp₁
        by_contra hne
        exact (hlt1 p₂ fun heq ↦
          hne (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext heq.symm))).ne (hEq ▸ hx₀).2
      · obtain ⟨x₀, hx₀, _, _, hstrict⟩ := exists_interior_orderMaxFacet hp₁
        exact ((hstrict p₂ q₂ h₂.lt).ne (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, h01, _⟩ := exists_interior_orderCovFacet h₁
        exact ((h01 p₂).1.ne' (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, h01, _⟩ := exists_interior_orderCovFacet h₁
        exact ((h01 p₂).2.ne (hEq ▸ hx₀).2).elim
      · obtain ⟨x₀, hx₀, _, hstrict⟩ := exists_interior_orderCovFacet h₁
        by_contra hne
        exact (hstrict p₂ q₂ h₂.lt fun heq ↦
          hne (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext heq.symm))).ne (hEq ▸ hx₀).2,
     fun ⟨F, hF⟩ ↦ by
       rcases isFacet_orderPolytope_iff.mp hF with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, q, hpq, rfl⟩
       · exact ⟨Sum.inl ⟨p, hp⟩, rfl⟩
       · exact ⟨Sum.inr (Sum.inl ⟨p, hp⟩), rfl⟩
       · exact ⟨Sum.inr (Sum.inr ⟨(p, q), hpq⟩), rfl⟩⟩

/-- For any nonempty finite poset `P`, the number of `(|P| - 1)`-faces (facets) of
`Order.orderPolytope P` equals the sum of the numbers of minimal elements, maximal elements, and
cover relations of `P`. -/
theorem faceCount_orderPolytope_facets (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    Convex.faceCount (orderPolytope P) (Fintype.card P - 1) =
      Nat.card {p : P // IsMin p} + Nat.card {p : P // IsMax p} +
        Nat.card {pq : P × P // pq.1 ⋖ pq.2} := by
  have hdim : 1 ≤ Convex.affineDim (orderPolytope P) := by
    rw [affineDim_orderPolytope]; exact Fintype.card_pos
  have heq : {F : Set (P → ℝ) // Convex.IsKFace (orderPolytope P) (Fintype.card P - 1) F} ≃
      {F : Set (P → ℝ) // Convex.IsFacet (orderPolytope P) F} :=
    Equiv.subtypeEquivRight fun F ↦ by
      rw [← affineDim_orderPolytope P, Convex.isFacet_iff_isKFace_sub_one hdim]
  rw [Convex.faceCount_def, Nat.card_congr heq, ← Nat.card_congr (orderPolytopeFacetEquiv P)]
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]; omega

/-! ### Facets of $\mathcal{C}(P)$ -/

section ChainPolytopeFacets

variable (P : Type*) [PartialOrder P]

/-- The slice of `Order.chainPolytope P` where coordinate `p` equals `0` (always a facet). -/
def chainZeroFacet (p : P) : Set (P → ℝ) := {x ∈ chainPolytope P | x p = 0}

/-- The slice of `Order.chainPolytope P` where the sum over a chain `K` equals `1` (a facet when
`K` is a nonempty maximal chain). -/
def chainMaxChainFacet (K : Finset P) : Set (P → ℝ) :=
  {x ∈ chainPolytope P | ∑ p ∈ K, x p = 1}

theorem chainZeroFacet_def (p : P) : chainZeroFacet P p = {x ∈ chainPolytope P | x p = 0} := rfl

theorem chainMaxChainFacet_def (K : Finset P) :
    chainMaxChainFacet P K = {x ∈ chainPolytope P | ∑ p ∈ K, x p = 1} := rfl

variable {P}

@[simp, grind =] lemma mem_chainZeroFacet {p : P} {x : P → ℝ} :
    x ∈ chainZeroFacet P p ↔ x ∈ chainPolytope P ∧ x p = 0 := Iff.rfl

@[simp, grind =] lemma mem_chainMaxChainFacet {K : Finset P} {x : P → ℝ} :
    x ∈ chainMaxChainFacet P K ↔ x ∈ chainPolytope P ∧ ∑ p ∈ K, x p = 1 := Iff.rfl

private def chainDefining (i : P ⊕ {K : Finset P // IsChain (· ≤ ·) (K : Set P)}) :
    (P → ℝ) →ᴬ[ℝ] ℝ :=
  match i with
  | Sum.inl p => clmSubConst (-coordDual p) 0
  | Sum.inr K => clmSubConst (∑ p ∈ K.val, coordDual p) 1

private lemma chainPolytope_eq_defining :
    chainPolytope P = {x : P → ℝ | ∀ i, chainDefining i x ≤ 0} := by
  ext x
  simp only [mem_chainPolytope, Set.mem_ofPred_eq, chainDefining, Sum.forall, Subtype.forall,
    clmSubConst_apply, coordDual, neg_apply, ContinuousLinearMap.proj_apply, sub_zero, neg_nonpos,
    sub_nonpos, FunLike.coe_sum, Finset.sum_apply]

variable [Finite P]

private lemma exists_interior_chainZeroFacet (p : P) :
    ∃ x₀ ∈ chainZeroFacet P p, (∀ q, q ≠ p → 0 < x₀ q) ∧
      (∀ K : Finset P, IsChain (· ≤ ·) (K : Set P) → ∑ q ∈ K, x₀ q < 1) := by
  classical
  have := Fintype.ofFinite P
  let n : ℕ := Fintype.card P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  let x₀ : P → ℝ := fun q ↦ if q = p then 0 else 1 / (2 * (n : ℝ))
  have hx₀_sum : ∀ K : Finset P, ∑ q ∈ K, x₀ q < 1 := fun K ↦ calc
    ∑ q ∈ K, x₀ q ≤ ∑ _q ∈ K, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum fun q _ ↦ by
      dsimp [x₀]; split_ifs <;> [positivity; exact le_rfl]
    _ = (K.card : ℝ) * (1 / (2 * (n : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_univ K) (by positivity)
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num
  refine ⟨x₀, ⟨⟨fun q ↦ by dsimp [x₀]; split_ifs <;> positivity, fun K _ ↦ (hx₀_sum K).le⟩,
    by simp [x₀]⟩, fun q hqp ↦ by
      have : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
      simpa [x₀, hqp] using this, fun K _ ↦ hx₀_sum K⟩

private lemma exists_interior_chainMaxChainFacet {K : Finset P}
    (hKmax : IsMaxChain (· ≤ ·) (K : Set P)) (hKne : K.Nonempty) :
    ∃ x₀ ∈ chainMaxChainFacet P K, (∀ p, 0 < x₀ p) ∧
      (∀ K' : Finset P, IsChain (· ≤ ·) (K' : Set P) → K' ≠ K → ∑ p ∈ K', x₀ p < 1) := by
  classical
  have := Fintype.ofFinite P
  let n : ℕ := Fintype.card P; let k : ℕ := K.card
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hKne.card_pos
  obtain ⟨p₀, _⟩ := hKne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  let ε : ℝ := 1 / (2 * (k : ℝ) * (n : ℝ)); have hε_pos : 0 < ε := by positivity
  let x₀ : P → ℝ := fun p ↦ if p ∈ K then 1 / (k : ℝ) else ε
  have hx₀_pos : ∀ p, 0 < x₀ p := fun p ↦ by dsimp [x₀]; split_ifs <;> positivity
  have hx₀_K : ∑ p ∈ K, x₀ p = 1 := by
    have : ∑ p ∈ K, x₀ p = ∑ _p ∈ K, (1 / (k : ℝ)) :=
      Finset.sum_congr rfl fun p hp ↦ by simp [x₀, hp]
    rw [this, Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hk_pos.ne'
  have hx₀_lt : ∀ K' : Finset P, IsChain (· ≤ ·) (K' : Set P) → K' ≠ K → ∑ p ∈ K', x₀ p < 1 := by
    intro K' hK' hne
    have hnot_sub : ¬ K ⊆ K' := fun hsub ↦ hne <|
      (Finset.coe_inj.mp (hKmax.2 hK' (Finset.coe_subset.mpr hsub))).symm
    have hinter_lt : (K' ∩ K).card < k := Finset.card_lt_card <|
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun hEq ↦
        hnot_sub (hEq ▸ Finset.inter_subset_left)⟩
    have hinter_le : ((K' ∩ K).card : ℝ) ≤ (k : ℝ) - 1 := by
      have : ((K' ∩ K).card : ℝ) + 1 ≤ k := by exact_mod_cast (hinter_lt : (K' ∩ K).card + 1 ≤ k)
      linarith
    have hsplit : ∑ p ∈ K', x₀ p = ∑ p ∈ K' ∩ K, x₀ p + ∑ p ∈ K' \ K, x₀ p := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
        show (K' ∩ K) ∪ (K' \ K) = K' by
          ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
    have hsum1 : ∑ p ∈ K' ∩ K, x₀ p = ((K' ∩ K).card : ℝ) * (1 / (k : ℝ)) := by
      rw [show ∑ p ∈ K' ∩ K, x₀ p = ∑ _p ∈ K' ∩ K, (1 / (k : ℝ)) from
        Finset.sum_congr rfl fun p hp ↦ by simp [x₀, (Finset.mem_inter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ p ∈ K' \ K, x₀ p = ((K' \ K).card : ℝ) * ε := by
      rw [show ∑ p ∈ K' \ K, x₀ p = ∑ _p ∈ K' \ K, ε from
        Finset.sum_congr rfl fun p hp ↦ by simp [x₀, (Finset.mem_sdiff.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hsum1, hsum2]
    have h1 : ((K' ∩ K).card : ℝ) * (1 / (k : ℝ)) ≤ ((k : ℝ) - 1) * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hinter_le (by positivity)
    have h2 : ((K' \ K).card : ℝ) * ε ≤ (n : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ (K' \ K)) hε_pos.le
    have h3 : ((k : ℝ) - 1) * (1 / (k : ℝ)) + (n : ℝ) * ε = 1 - 1 / (2 * (k : ℝ)) := by
      dsimp [ε]; field_simp; ring
    have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
    linarith
  exact ⟨x₀, ⟨⟨fun p ↦ (hx₀_pos p).le, fun K' hK' ↦
    if hEq : K' = K then hEq ▸ hx₀_K.le else (hx₀_lt K' hK' hEq).le⟩, hx₀_K⟩, hx₀_pos, hx₀_lt⟩

/-- For every element `p` of a finite poset `P`, `Order.chainZeroFacet P p` is a facet of
`Order.chainPolytope P`. -/
theorem isFacet_chainZeroFacet (p : P) :
    Convex.IsFacet (chainPolytope P) (chainZeroFacet P p) := by
  have := Fintype.ofFinite P
  obtain ⟨x₀, hx₀, hpos, hsum_lt⟩ := exists_interior_chainZeroFacet p
  let A : Antichain P := ⟨{p}, by simp⟩
  rw [show chainZeroFacet P p = {x ∈ chainPolytope P | (-coordDual p) x = 0} by
    ext x; simp [chainZeroFacet, coordDual]]
  refine isFacet_of_slice_defining chainDefining chainPolytope_eq_defining
    (affineDim_chainPolytope P) (-coordDual p) 0 (neg_ne_zero.mpr (coordDual_ne_zero p))
    (fun x hx ↦ by simp [coordDual, hx.1 p])
    ⟨A.charVec, A.charVec_mem_chainPolytope, by simp [A, coordDual]⟩
    hx₀.1 (by simp [coordDual, hx₀.2]) ?_
  rintro (q | ⟨K, hK⟩) hact v hv
  · have hxq : x₀ q = 0 := by simpa [chainDefining, clmSubConst_apply, coordDual] using hact
    obtain rfl : q = p := by_contra fun hne ↦ (hpos q hne).ne' hxq
    exact hv
  · exact absurd (by simpa [chainDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact)
      (hsum_lt K hK).ne

/-- For every nonempty maximal chain `K` of a finite poset `P`, `Order.chainMaxChainFacet P K` is a
facet of `Order.chainPolytope P`. -/
theorem isFacet_chainMaxChainFacet {K : Finset P}
    (hKmax : IsMaxChain (· ≤ ·) (K : Set P)) (hKne : K.Nonempty) :
    Convex.IsFacet (chainPolytope P) (chainMaxChainFacet P K) := by
  have := Fintype.ofFinite P
  obtain ⟨x₀, hx₀, hpos, hsum_lt⟩ := exists_interior_chainMaxChainFacet hKmax hKne
  let f : StrongDual ℝ (P → ℝ) := ∑ p ∈ K, coordDual p
  have hf_apply : ∀ x : P → ℝ, f x = ∑ p ∈ K, x p := fun x ↦ by simp [f, coordDual]
  rw [show chainMaxChainFacet P K = {x ∈ chainPolytope P | f x = 1} by
    ext x; simp [chainMaxChainFacet, hf_apply]]
  refine isFacet_of_slice_defining chainDefining chainPolytope_eq_defining
    (affineDim_chainPolytope P) f 1 (sum_coordDual_ne_zero hKne)
    (fun x hx ↦ hf_apply x ▸ hx.2 K hKmax.1)
    ⟨0, zero_mem_chainPolytope P, by simp [hf_apply]⟩ hx₀.1 (hf_apply x₀ ▸ hx₀.2) ?_
  rintro (p | ⟨K', hK'⟩) hact v hv
  · exact absurd (by simpa [chainDefining, clmSubConst_apply, coordDual] using hact) (hpos p).ne'
  · have hxK' : ∑ p ∈ K', x₀ p = 1 := by
      simpa [chainDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact
    obtain rfl : K' = K := by_contra fun hne ↦ (hsum_lt K' hK' hne).ne hxK'
    exact hv

/-- Exact facet classification for `Order.chainPolytope P`: a subset `F ⊆ (P → ℝ)` is a facet of
`Order.chainPolytope P` if and only if `F` is `Order.chainZeroFacet P p` for an element `p : P` or
`Order.chainMaxChainFacet P K` for a nonempty maximal chain `K` of `P`. -/
theorem isFacet_chainPolytope_iff {F : Set (P → ℝ)} :
    Convex.IsFacet (chainPolytope P) F ↔
      (∃ p : P, F = chainZeroFacet P p) ∨
      (∃ K : Finset P, IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty ∧
        F = chainMaxChainFacet P K) := by
  classical
  have := Fintype.ofFinite P
  refine ⟨fun hF ↦ ?_, fun h ↦ by
    rcases h with ⟨p, rfl⟩ | ⟨K, hKmax, hKne, rfl⟩
    exacts [isFacet_chainZeroFacet p, isFacet_chainMaxChainFacet hKmax hKne]⟩
  have hdimF : Convex.affineDim F + 1 = Fintype.card P := by
    rw [← affineDim_chainPolytope P]; exact hF.2.2.2
  rcases exists_tight_defining chainDefining chainPolytope_eq_defining hF with
    ⟨p | ⟨K, hK⟩, hact⟩
  · have hF0 : ∀ y ∈ F, y p = 0 := fun y hy ↦ by
      simpa [chainDefining, clmSubConst_apply, coordDual] using hact y hy
    let A : Antichain P := ⟨{p}, by simp⟩
    have hEq := facet_eq_slice_of_subset (convex_chainPolytope P) (affineDim_chainPolytope P) hF
      (-coordDual p) 0 (fun x hx ↦ by simp [coordDual, hx.1 p])
      ⟨A.charVec, A.charVec_mem_chainPolytope, by simp [A, coordDual]⟩
      (fun y hy ↦ by simp [coordDual, hF0 y hy])
    exact Or.inl ⟨p, by rw [hEq]; ext x; simp [chainZeroFacet, coordDual]⟩
  · have hFK : ∀ y ∈ F, ∑ p ∈ K, y p = 1 := fun y hy ↦ by
      simpa [chainDefining, clmSubConst_apply, coordDual, sub_eq_zero] using hact y hy
    have hKne : K.Nonempty := by
      obtain ⟨y, hyF⟩ := hF.2.1; by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp; have := hFK y hyF; simp [hemp] at this
    let f : StrongDual ℝ (P → ℝ) := ∑ p ∈ K, coordDual p
    have hKmax : IsMaxChain (· ≤ ·) (K : Set P) := ⟨hK, fun T hT hKT ↦ by
      by_contra hne
      obtain ⟨r, hrT, hrK⟩ : ∃ r ∈ T, r ∉ K := by
        by_contra hall; push Not at hall
        exact hne (Set.Subset.antisymm hKT fun r hr ↦ Finset.mem_coe.mpr (hall r hr))
      have hK'_chain : IsChain (· ≤ ·) ((insert r K : Finset P) : Set P) := by
        rw [Finset.coe_insert]; exact hT.mono (Set.insert_subset hrT hKT)
      have hFr0 : ∀ y ∈ F, y r = 0 := fun y hy ↦ by
        have hyP := hF.1.subset hy
        have hsum_le := hyP.2 (insert r K) hK'_chain
        rw [Finset.sum_insert hrK, hFK y hy] at hsum_le; linarith [hyP.1 r]
      have hcodim := affineDim_le_card_sub_two_of_two_eqs (f₁ := f) (f₂ := coordDual r)
        (c₁ := 1) (c₂ := 0) (fun y hy ↦ by simpa [f, coordDual] using hFK y hy)
        hFr0 (sum_coordDual_ne_zero hKne)
        ⟨Pi.single r 1, by
            simp only [f, FunLike.coe_sum, Finset.sum_apply, coordDual,
              ContinuousLinearMap.proj_apply]
            exact Finset.sum_eq_zero fun p hp ↦ Pi.single_eq_of_ne (fun h : p = r ↦ hrK (h ▸ hp)) _,
         by simp [coordDual]⟩
      omega⟩
    have hEq := facet_eq_slice_of_subset (convex_chainPolytope P) (affineDim_chainPolytope P) hF
      f 1 (fun x hx ↦ by simpa [f, coordDual] using hx.2 K hK)
      ⟨0, zero_mem_chainPolytope P, by simp [f, coordDual]⟩
      (fun y hy ↦ by simpa [f, coordDual] using hFK y hy)
    exact Or.inr ⟨K, hKmax, hKne, by rw [hEq]; ext x; simp [chainMaxChainFacet, f, coordDual]⟩

end ChainPolytopeFacets

/-- Canonical bijection between the facets of `Order.chainPolytope P` and the disjoint union of
elements of `P` and nonempty maximal chains of `P`. -/
noncomputable def chainPolytopeFacetEquiv (P : Type*) [PartialOrder P] [Finite P] :
    (P ⊕ {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty}) ≃
      {F : Set (P → ℝ) // Convex.IsFacet (chainPolytope P) F} :=
  Equiv.ofBijective
    (fun s ↦ match s with
      | Sum.inl p => ⟨chainZeroFacet P p, isFacet_chainZeroFacet p⟩
      | Sum.inr K => ⟨chainMaxChainFacet P K.val, isFacet_chainMaxChainFacet K.property.1
          K.property.2⟩)
    ⟨by
      rintro (p₁ | ⟨K₁, hK₁, hK₁ne⟩) (p₂ | ⟨K₂, hK₂, hK₂ne⟩) h
      all_goals have hEq := congrArg Subtype.val h; dsimp only at hEq
      · obtain ⟨x₀, hx₀, hpos, _⟩ := exists_interior_chainZeroFacet p₁
        by_contra hne
        exact (hpos p₂ fun heq ↦ hne (congrArg Sum.inl heq.symm)).ne' (hEq ▸ hx₀).2
      · have h0 : (0 : P → ℝ) ∈ chainZeroFacet P p₁ := ⟨zero_mem_chainPolytope P, rfl⟩
        have h0' : ∑ p ∈ K₂, (0 : P → ℝ) p = 1 := (hEq ▸ h0).2
        simp at h0'
      · have h0 : (0 : P → ℝ) ∈ chainZeroFacet P p₂ := ⟨zero_mem_chainPolytope P, rfl⟩
        have h0' : ∑ p ∈ K₁, (0 : P → ℝ) p = 1 := (hEq.symm ▸ h0).2
        simp at h0'
      · obtain ⟨x₀, hx₀, _, hsum_lt⟩ := exists_interior_chainMaxChainFacet hK₁ hK₁ne
        by_contra hne
        exact (hsum_lt K₂ hK₂.1 fun heq ↦
          hne (congrArg Sum.inr (Subtype.ext heq.symm))).ne (hEq ▸ hx₀).2,
     fun ⟨F, hF⟩ ↦ by
       rcases isFacet_chainPolytope_iff.mp hF with ⟨p, rfl⟩ | ⟨K, hKmax, hKne, rfl⟩
       · exact ⟨Sum.inl p, rfl⟩
       · exact ⟨Sum.inr ⟨K, hKmax, hKne⟩, rfl⟩⟩

/-- For any nonempty finite poset `P`, the number of `(|P| - 1)`-faces (facets) of
`Order.chainPolytope P` equals `|P|` plus the number of maximal chains of `P`. -/
theorem faceCount_chainPolytope_facets (P : Type*) [PartialOrder P] [Fintype P] [Nonempty P] :
    Convex.faceCount (chainPolytope P) (Fintype.card P - 1) =
      Fintype.card P + Nat.card {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P)} := by
  have hdim : 1 ≤ Convex.affineDim (chainPolytope P) := by
    rw [affineDim_chainPolytope]; exact Fintype.card_pos
  have heq : {F : Set (P → ℝ) // Convex.IsKFace (chainPolytope P) (Fintype.card P - 1) F} ≃
      {F : Set (P → ℝ) // Convex.IsFacet (chainPolytope P) F} :=
    Equiv.subtypeEquivRight fun F ↦ by
      rw [← affineDim_chainPolytope P, Convex.isFacet_iff_isKFace_sub_one hdim]
  have hmax_ne : {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P) ∧ K.Nonempty} ≃
      {K : Finset P // IsMaxChain (· ≤ ·) (K : Set P)} :=
    Equiv.subtypeEquivRight fun K ↦
      ⟨And.left, fun hKmax ↦ ⟨hKmax, by
        obtain ⟨p⟩ := ‹Nonempty P›
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hEq := hKmax.2 (t := {p}) (by simp) (by simp [hemp])
        have : p ∈ (∅ : Set P) := by rw [← Finset.coe_empty, ← hemp, hEq]; exact Set.mem_singleton p
        exact this⟩⟩
  rw [Convex.faceCount_def, Nat.card_congr heq, ← Nat.card_congr (chainPolytopeFacetEquiv P)]
  classical
  rw [Nat.card_congr (Equiv.sumCongr (Equiv.refl P) hmax_ne)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum]

/-! ### Concrete facet counts and non-equivalence on `Order.PosetX` -/

section PosetXFacets

private lemma card_isMin_posetX : Nat.card {p : PosetX // IsMin p} = 2 := by
  classical
  have hiff : ∀ p : PosetX, IsMin p ↔ ∀ q : PosetX, q ≤ p → p ≤ q := fun _ ↦ Iff.rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]; decide

private lemma card_isMax_posetX : Nat.card {p : PosetX // IsMax p} = 2 := by
  classical
  have hiff : ∀ p : PosetX, IsMax p ↔ ∀ q : PosetX, p ≤ q → q ≤ p := fun _ ↦ Iff.rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]; decide

private lemma card_covBy_posetX : Nat.card {pq : PosetX × PosetX // pq.1 ⋖ pq.2} = 4 := by
  classical
  have hiff : ∀ pq : PosetX × PosetX, pq.1 ⋖ pq.2 ↔
      pq.1 < pq.2 ∧ ∀ r : PosetX, ¬ (pq.1 < r ∧ r < pq.2) := fun _ ↦ by
    simp only [CovBy, not_and]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]; decide

private lemma card_isMaxChain_posetX :
    Nat.card {K : Finset PosetX // IsMaxChain (· ≤ ·) (K : Set PosetX)} = 4 := by
  classical
  have hchain : ∀ K : Finset PosetX, IsChain (· ≤ ·) (K : Set PosetX) ↔
      ∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x := fun K ↦
    ⟨fun h x hx y hy ↦ if hxy : x = y then Or.inl hxy.le else h hx hy hxy,
     fun h x hx y hy _ ↦ h x hx y hy⟩
  have hiff : ∀ K : Finset PosetX, IsMaxChain (· ≤ ·) (K : Set PosetX) ↔
      (∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x) ∧
      ∀ K' : Finset PosetX, (∀ x ∈ K', ∀ y ∈ K', x ≤ y ∨ y ≤ x) → K ⊆ K' → K = K' := fun K ↦ by
    rw [IsMaxChain, hchain]
    refine and_congr_right fun _ ↦ ⟨fun h K' hK' hsub ↦ Finset.coe_inj.mp
        (h ((hchain K').mpr hK') (Finset.coe_subset.mpr hsub)),
      fun h T hT hKT ↦ ?_⟩
    let K' : Finset PosetX := T.toFinite.toFinset
    have hK'coe : (K' : Set PosetX) = T := Set.Finite.coe_toFinset _
    have hEq := h K' ((hchain K').mp (hK'coe.symm ▸ hT)) (Finset.coe_subset.mp (hK'coe.symm ▸ hKT))
    rw [← hK'coe, ← hEq]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card]; decide

/-- The order polytope of `Order.PosetX` has exactly `8` facets (`4`-faces): `2` minimal elements,
`2` maximal elements, and `4` cover relations. -/
theorem faceCount_orderPolytope_posetX_four :
    Convex.faceCount (orderPolytope PosetX) 4 = 8 := by
  have h := faceCount_orderPolytope_facets PosetX
  rw [PosetX.card_eq_five, card_isMin_posetX, card_isMax_posetX, card_covBy_posetX] at h
  exact h

/-- The chain polytope of `Order.PosetX` has exactly `9` facets (`4`-faces): `5` elements and `4`
maximal chains. -/
theorem faceCount_chainPolytope_posetX_four :
    Convex.faceCount (chainPolytope PosetX) 4 = 9 := by
  have h := faceCount_chainPolytope_facets PosetX
  rw [PosetX.card_eq_five, card_isMaxChain_posetX] at h
  exact h

/-- `Order.orderPolytope PosetX` and `Order.chainPolytope PosetX` are not unimodularly equivalent,
since they have `8` and `9` facets respectively. -/
theorem not_unimodularlyEquivalent_orderPolytope_chainPolytope_posetX :
    ¬ Convex.UnimodularlyEquivalent (orderPolytope PosetX) (chainPolytope PosetX) := fun h ↦ by
  have h4 := h.faceCount_eq 4
  rw [faceCount_orderPolytope_posetX_four, faceCount_chainPolytope_posetX_four] at h4
  norm_num at h4

end PosetXFacets

/-! ### Unimodular equivalence for $X$-free posets -/

section HibiLiUnimodular

variable {P : Type*} [PartialOrder P]

private lemma isChain_Iio_of_le {p' p : P} (h : p' ≤ p)
    (hp : IsChain (· ≤ ·) {q : P | q < p}) : IsChain (· ≤ ·) {q : P | q < p'} :=
  hp.mono fun _ hq ↦ lt_of_lt_of_le hq h

private lemma isChain_Ioi_of_not_isChain_Iio (hX : ¬ ContainsPosetX P) {r : P}
    (hr : ¬ IsChain (· ≤ ·) {q : P | q < r}) : IsChain (· ≤ ·) {s : P | r < s} := by
  by_contra hnot
  rw [IsChain, Set.Pairwise] at hr hnot; push Not at hr hnot
  obtain ⟨a, har, b, hbr, _, hab, hba⟩ := hr
  obtain ⟨g, hrg, h, hrh, _, hgh, hhg⟩ := hnot
  exact hX (containsPosetX_iff_exists.mpr ⟨a, b, r, g, h, har, hbr, hrg, hrh, hab, hba, hgh, hhg⟩)

private lemma exists_unique_max_lt [Finite P] {p : P} (hchain : IsChain (· ≤ ·) {q : P | q < p})
    (hne : ∃ q, q < p) : ∃ m : P, m < p ∧ ∀ q, q < p → q ≤ m := by
  classical
  have := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter (· < p)
  have hSne : S.Nonempty := by
    obtain ⟨q, hqp⟩ := hne; exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩⟩
  obtain ⟨m, hmS, hmmax⟩ := S.exists_maximal hSne
  have hmp : m < p := (Finset.mem_filter.mp hmS).2
  exact ⟨m, hmp, fun q hqp ↦
    if hqm : q = m then hqm ▸ le_rfl
    else (hchain hqp hmp hqm).elim id (hmmax (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqp⟩))⟩

private lemma exists_unique_min_gt [Finite P] {r : P} (hchain : IsChain (· ≤ ·) {s : P | r < s})
    (hne : ∃ s, r < s) : ∃ m : P, r < m ∧ ∀ s, r < s → m ≤ s := by
  classical
  have := Fintype.ofFinite P
  let S : Finset P := Finset.univ.filter (r < ·)
  have hSne : S.Nonempty := by
    obtain ⟨s, hrs⟩ := hne; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩⟩
  obtain ⟨m, hmS, hmmin⟩ := S.exists_minimal hSne
  have hrm : r < m := (Finset.mem_filter.mp hmS).2
  exact ⟨m, hrm, fun s hrs ↦
    if hms : m = s then hms ▸ le_rfl
    else (hchain hrm hrs hms).elim id (hmmin (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩))⟩

variable [Fintype P]

private noncomputable def hibiLiLinearFun {R : Type*} [Ring R] (hX : ¬ ContainsPosetX P)
    (v : P → R) (p : P) : R := by
  classical
  exact if hI : IsChain (· ≤ ·) {q : P | q < p} then
    if hne : ∃ q, q < p then v p - v (exists_unique_max_lt hI hne).choose else v p
  else
    let hJ := isChain_Ioi_of_not_isChain_Iio hX hI
    if hne : ∃ s, p < s then v (exists_unique_min_gt hJ hne).choose - v p else -v p

private noncomputable def hibiLiInvFun {R : Type*} [Ring R] (v : P → R) (p : P) : R := by
  classical
  exact if IsChain (· ≤ ·) {q : P | q < p} then
    ∑ q ∈ Finset.univ.filter (· ≤ p), v q
  else
    -∑ s ∈ Finset.univ.filter (p ≤ ·), v s

private noncomputable def hibiLiShift {R : Type*} [Ring R] (p : P) : R := by
  classical
  exact if IsChain (· ≤ ·) {q : P | q < p} then 0
  else if ∃ s, p < s then 0 else 1

private lemma filter_Iic_eq_insert [DecidableEq P] [DecidableLE P] {p q₀ : P}
    (hq₀ : q₀ < p ∧ ∀ q, q < p → q ≤ q₀) :
    Finset.univ.filter (· ≤ p) = insert p (Finset.univ.filter (· ≤ q₀)) ∧
      p ∉ Finset.univ.filter (· ≤ q₀) := by
  refine ⟨?_, by simp [hq₀.1.not_ge]⟩
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp id (hq₀.2 q),
    fun h ↦ h.elim (· ▸ le_rfl) (·.trans hq₀.1.le)⟩

private lemma filter_Iic_eq_singleton [DecidableLE P] {p : P} (hne : ¬ ∃ q, q < p) :
    Finset.univ.filter (· ≤ p) = {p} := by
  ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).elim id fun hlt ↦ absurd ⟨q, hlt⟩ hne, fun h ↦ h ▸ le_rfl⟩

private lemma filter_Ici_eq_insert [DecidableEq P] [DecidableLE P] {p s₀ : P}
    (hs₀ : p < s₀ ∧ ∀ s, p < s → s₀ ≤ s) :
    Finset.univ.filter (p ≤ ·) = insert p (Finset.univ.filter (s₀ ≤ ·)) ∧
      p ∉ Finset.univ.filter (s₀ ≤ ·) := by
  refine ⟨?_, by simp [hs₀.1.not_ge]⟩
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm (hs₀.2 s),
    fun h ↦ h.elim (· ▸ le_rfl) (hs₀.1.le.trans ·)⟩

private lemma filter_Ici_eq_singleton [DecidableLE P] {p : P} (hne : ¬ ∃ s, p < s) :
    Finset.univ.filter (p ≤ ·) = {p} := by
  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).elim Eq.symm fun hlt ↦ absurd ⟨s, hlt⟩ hne, fun h ↦ h ▸ le_rfl⟩

private lemma isChain_filter_Iic [DecidableLE P] {p : P} (hI : IsChain (· ≤ ·) {q : P | q < p}) :
    IsChain (· ≤ ·) ((Finset.univ.filter (· ≤ p) : Finset P) : Set P) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Finset.mem_filter.mp ha).2 with rfl | hlt_a
  · exact Or.inr (Finset.mem_filter.mp hb).2
  · rcases eq_or_lt_of_le (Finset.mem_filter.mp hb).2 with rfl | hlt_b
    · exact Or.inl hlt_a.le
    · exact hI hlt_a hlt_b hab

private lemma isChain_filter_Ici [DecidableLE P] (hX : ¬ ContainsPosetX P) {r : P}
    (hrJ : ¬ IsChain (· ≤ ·) {q : P | q < r}) :
    IsChain (· ≤ ·) ((Finset.univ.filter (r ≤ ·) : Finset P) : Set P) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Finset.mem_filter.mp ha).2 with rfl | hlt_a
  · exact Or.inl (Finset.mem_filter.mp hb).2
  · rcases eq_or_lt_of_le (Finset.mem_filter.mp hb).2 with rfl | hlt_b
    · exact Or.inr hlt_a.le
    · exact isChain_Ioi_of_not_isChain_Iio hX hrJ hlt_a hlt_b hab

private lemma hibiLiLinearFun_invFun {R : Type*} [Ring R] (hX : ¬ ContainsPosetX P)
    (y : P → R) : hibiLiLinearFun hX (hibiLiInvFun y) = y := by
  classical
  funext p; dsimp only [hibiLiLinearFun]
  split_ifs with hI hne hne'
  · have hq₀ := (exists_unique_max_lt hI hne).choose_spec
    simp only [hibiLiInvFun, hI, isChain_Iio_of_le hq₀.1.le hI, ↓reduceIte]
    have ⟨hf, hn⟩ := filter_Iic_eq_insert hq₀
    rw [hf, Finset.sum_insert hn, add_sub_cancel_right]
  · simp only [hibiLiInvFun, hI, ↓reduceIte, filter_Iic_eq_singleton hne, Finset.sum_singleton]
  · have hs₀ := (exists_unique_min_gt (isChain_Ioi_of_not_isChain_Iio hX hI) hne').choose_spec
    have hs₀J : ¬ IsChain (· ≤ ·) {q : P | q < _} := fun h ↦ hI (isChain_Iio_of_le hs₀.1.le h)
    simp only [hibiLiInvFun, hI, hs₀J, ↓reduceIte]
    have ⟨hf, hn⟩ := filter_Ici_eq_insert hs₀
    rw [hf, Finset.sum_insert hn]; abel
  · simp only [hibiLiInvFun, hI, ↓reduceIte, filter_Ici_eq_singleton hne', Finset.sum_singleton,
      neg_neg]

private lemma hibiLiInvFun_linearFun {R : Type*} [Ring R] (hX : ¬ ContainsPosetX P)
    (v : P → R) : hibiLiInvFun (hibiLiLinearFun hX v) = v := by
  classical
  funext p; dsimp only [hibiLiInvFun]
  split_ifs with hI
  · refine WellFoundedLT.induction
      (motive := fun p ↦ IsChain (· ≤ ·) {q : P | q < p} →
        ∑ q ∈ Finset.univ.filter (· ≤ p), hibiLiLinearFun hX v q = v p) p (fun p ih hI ↦ ?_) hI
    by_cases hne : ∃ q, q < p
    · have hq₀ := (exists_unique_max_lt hI hne).choose_spec
      have ⟨hf, hn⟩ := filter_Iic_eq_insert hq₀
      rw [hf, Finset.sum_insert hn, ih _ hq₀.1 (isChain_Iio_of_le hq₀.1.le hI)]
      simp only [hibiLiLinearFun, hI, hne, ↓reduceDIte, sub_add_cancel]
    · simp only [filter_Iic_eq_singleton hne, Finset.sum_singleton, hibiLiLinearFun, hI, hne,
        ↓reduceDIte]
  · refine WellFoundedGT.induction
      (motive := fun p ↦ ¬ IsChain (· ≤ ·) {q : P | q < p} →
        -∑ s ∈ Finset.univ.filter (p ≤ ·), hibiLiLinearFun hX v s = v p) p (fun p ih hI ↦ ?_) hI
    by_cases hne : ∃ s, p < s
    · have hs₀ := (exists_unique_min_gt (isChain_Ioi_of_not_isChain_Iio hX hI) hne).choose_spec
      have ⟨hf, hn⟩ := filter_Ici_eq_insert hs₀
      rw [hf, Finset.sum_insert hn, neg_add, ih _ hs₀.1 (fun h ↦ hI (isChain_Iio_of_le hs₀.1.le h))]
      simp only [hibiLiLinearFun, hI, hne, ↓reduceDIte]; abel
    · simp only [filter_Ici_eq_singleton hne, Finset.sum_singleton, hibiLiLinearFun, hI, hne,
        ↓reduceDIte, neg_neg]

private lemma sum_hibiLiShift_Ici [DecidableLE P] (hX : ¬ ContainsPosetX P) {r : P}
    (hrJ : ¬ IsChain (· ≤ ·) {q : P | q < r}) :
    ∑ s ∈ Finset.univ.filter (r ≤ ·), hibiLiShift (R := ℝ) s = 1 := by
  classical
  have hS_chain := isChain_filter_Ici hX hrJ
  obtain ⟨m, hmS, hmmax⟩ := (Finset.univ.filter (r ≤ ·)).exists_maximal
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_rfl⟩⟩
  have hm_ge : ∀ s ∈ Finset.univ.filter (r ≤ ·), s ≤ m := fun s hs ↦
    if hsm : s = m then hsm ▸ le_rfl else (hS_chain hs hmS hsm).elim id (hmmax hs)
  have hm_not : ¬ ∃ s, m < s := fun ⟨s, hms⟩ ↦ hms.not_ge <|
    hm_ge s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hmS).2.trans hms.le⟩)
  rw [Finset.sum_eq_single m]
  · simp [hibiLiShift, show ¬ IsChain (· ≤ ·) {q : P | q < m} from
      fun h ↦ hrJ (isChain_Iio_of_le (Finset.mem_filter.mp hmS).2 h), hm_not]
  · intro s hs hsm
    simp [hibiLiShift, show ¬ IsChain (· ≤ ·) {q : P | q < s} from
      fun h ↦ hrJ (isChain_Iio_of_le (Finset.mem_filter.mp hs).2 h),
      show ∃ t, s < t from ⟨m, lt_of_le_of_ne (hm_ge s hs) hsm⟩]
  · exact fun hm_not' ↦ absurd hmS hm_not'

private lemma hibiLi_mem_chainPolytope (hX : ¬ ContainsPosetX P) {v : P → ℝ}
    (hv : v ∈ orderPolytope P) :
    hibiLiLinearFun hX v + hibiLiShift (R := ℝ) ∈ chainPolytope P := by
  classical
  set x : P → ℝ := hibiLiLinearFun hX v + hibiLiShift (R := ℝ)
  have hx_nonneg : ∀ p, 0 ≤ x p := fun p ↦ by
    dsimp only [x, Pi.add_apply, hibiLiLinearFun, hibiLiShift]; split_ifs with hI hne hne'
    · linarith [hv.2 (exists_unique_max_lt hI hne).choose_spec.1.le]
    · linarith [(hv.1 p).1]
    · linarith [hv.2 (exists_unique_min_gt
        (isChain_Ioi_of_not_isChain_Iio hX hI) hne').choose_spec.1.le]
    · linarith [(hv.1 p).2]
  have hsum_I : ∀ (K : Finset P), IsChain (· ≤ ·) (K : Set P) →
      (∀ p ∈ K, IsChain (· ≤ ·) {q : P | q < p}) →
      ∀ m : P, (∀ p ∈ K, p ≤ m) → ∑ p ∈ K, x p ≤ v m := fun K hK hKI m hm ↦ by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [(hv.1 m).1]
    · obtain ⟨k, hkK, hK_le_k⟩ := K.exists_maximal hKne
      have hkI := hKI k hkK
      calc ∑ p ∈ K, x p
          ≤ ∑ p ∈ Finset.univ.filter (· ≤ k), x p :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ p, if h : p = k then h ▸ le_rfl else (hK hp hkK h).elim id
                (hK_le_k hp)⟩) fun p _ _ ↦ hx_nonneg p
        _ = ∑ p ∈ Finset.univ.filter (· ≤ k), hibiLiLinearFun hX v p :=
            Finset.sum_congr rfl fun p hp ↦ by
              simp [x, hibiLiShift, isChain_Iio_of_le (Finset.mem_filter.mp hp).2 hkI]
        _ = v k := by simpa [hibiLiInvFun, hkI] using congrFun (hibiLiInvFun_linearFun hX v) k
        _ ≤ v m := hv.2 (hm k hkK)
  refine ⟨hx_nonneg, fun K hK ↦ ?_⟩
  let KI := K.filter fun p ↦ IsChain (· ≤ ·) {q : P | q < p}
  let KJ := K.filter fun p ↦ ¬ IsChain (· ≤ ·) {q : P | q < p}
  rw [show ∑ p ∈ K, x p = ∑ p ∈ KI, x p + ∑ p ∈ KJ, x p by
    simpa [KI, KJ] using (Finset.sum_filter_add_sum_filter_not K _ x).symm]
  rcases KJ.eq_empty_or_nonempty with hKJe | hKJne
  · rw [hKJe, Finset.sum_empty, add_zero]
    rcases KI.eq_empty_or_nonempty with hKIe | hKIne
    · rw [hKIe, Finset.sum_empty]; exact zero_le_one
    · obtain ⟨m, hmKI, hmmax⟩ := KI.exists_maximal hKIne
      exact (hsum_I KI (hK.mono (Finset.filter_subset _ _))
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) m fun p hp ↦
          if h : p = m then h ▸ le_rfl
          else (hK (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hmKI).1 h).elim id
            (hmmax hp)).trans (hv.1 m).2
  · obtain ⟨r₀, hr₀KJ, hr₀min⟩ := KJ.exists_minimal hKJne
    have hr₀J : ¬ IsChain (· ≤ ·) {q : P | q < r₀} := (Finset.mem_filter.mp hr₀KJ).2
    have h1 := hsum_I KI (hK.mono (Finset.filter_subset _ _))
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) r₀ fun p hp ↦
        (hK (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hr₀KJ).1
          fun h ↦ hr₀J (h ▸ (Finset.mem_filter.mp hp).2)).elim id
          fun hge ↦ absurd (isChain_Iio_of_le hge (Finset.mem_filter.mp hp).2) hr₀J
    have hinv : -∑ s ∈ Finset.univ.filter (r₀ ≤ ·), hibiLiLinearFun hX v s = v r₀ := by
      simpa [hibiLiInvFun, hr₀J] using congrFun (hibiLiInvFun_linearFun hX v) r₀
    have h2 : ∑ r ∈ KJ, x r ≤ 1 - v r₀ := calc
      ∑ r ∈ KJ, x r ≤ ∑ s ∈ Finset.univ.filter (r₀ ≤ ·), x s :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ r, if h : r₀ = r then h ▸ le_rfl
            else (hK (Finset.mem_filter.mp hr₀KJ).1 (Finset.mem_filter.mp hr).1 h).elim id
              (hr₀min hr)⟩) fun s _ _ ↦ hx_nonneg s
      _ = ∑ s ∈ Finset.univ.filter (r₀ ≤ ·), hibiLiLinearFun hX v s +
          ∑ s ∈ Finset.univ.filter (r₀ ≤ ·), hibiLiShift (R := ℝ) s := Finset.sum_add_distrib
      _ = 1 - v r₀ := by rw [sum_hibiLiShift_Ici hX hr₀J]; linarith
    linarith

private lemma hibiLi_mem_orderPolytope (hX : ¬ ContainsPosetX P) {x : P → ℝ}
    (hx : x ∈ chainPolytope P) :
    hibiLiInvFun (x - hibiLiShift (R := ℝ)) ∈ orderPolytope P := by
  classical
  set v : P → ℝ := hibiLiInvFun (x - hibiLiShift (R := ℝ))
  have hv_I : ∀ p, IsChain (· ≤ ·) {q : P | q < p} →
      v p = ∑ q ∈ Finset.univ.filter (· ≤ p), x q := fun p hI ↦ by
    simp only [v, hibiLiInvFun, hI, ↓reduceIte, Pi.sub_apply]
    exact Finset.sum_congr rfl fun q hq ↦ by
      simp [hibiLiShift, isChain_Iio_of_le (Finset.mem_filter.mp hq).2 hI]
  have hv_J : ∀ r, ¬ IsChain (· ≤ ·) {q : P | q < r} →
      v r = 1 - ∑ s ∈ Finset.univ.filter (r ≤ ·), x s := fun r hrJ ↦ by
    simp only [v, hibiLiInvFun, hrJ, ↓reduceIte, Pi.sub_apply]
    rw [Finset.sum_sub_distrib, sum_hibiLiShift_Ici hX hrJ]; ring
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · by_cases hI : IsChain (· ≤ ·) {q : P | q < p}
    · rw [hv_I p hI]
      exact ⟨Finset.sum_nonneg fun q _ ↦ hx.1 q, hx.2 _ (isChain_filter_Iic hI)⟩
    · rw [hv_J p hI]
      have h1 := hx.2 _ (isChain_filter_Ici hX hI)
      have h2 := Finset.sum_nonneg (s := Finset.univ.filter (p ≤ ·)) fun s _ ↦ hx.1 s
      exact ⟨by linarith, by linarith⟩
  · by_cases hpI : IsChain (· ≤ ·) {r : P | r < p} <;>
      by_cases hqI : IsChain (· ≤ ·) {r : P | r < q}
    · rw [hv_I p hpI, hv_I q hqI]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.trans hpq⟩) fun r _ _ ↦ hx.1 r
    · rw [hv_I p hpI, hv_J q hqI]
      have hdisj : Disjoint (Finset.univ.filter (· ≤ p)) (Finset.univ.filter (q ≤ ·)) :=
        Finset.disjoint_left.mpr fun r hrp hrq ↦ hqI (isChain_Iio_of_le
          ((Finset.mem_filter.mp hrq).2.trans (Finset.mem_filter.mp hrp).2) hpI)
      have hunion_chain : IsChain (· ≤ ·)
          (((Finset.univ.filter (· ≤ p) ∪ Finset.univ.filter (q ≤ ·)) : Finset P) : Set P) := by
        rw [Finset.coe_union, isChain_union]
        exact ⟨isChain_filter_Iic hpI, isChain_filter_Ici hX hqI, fun a ha b hb _ ↦
          Or.inl (((Finset.mem_filter.mp ha).2.trans hpq).trans (Finset.mem_filter.mp hb).2)⟩
      have hsum := hx.2 _ hunion_chain
      rw [Finset.sum_union hdisj] at hsum; linarith
    · exact absurd (isChain_Iio_of_le hpq hqI) hpI
    · rw [hv_J p hpI, hv_J q hqI]
      have hle : ∑ s ∈ Finset.univ.filter (q ≤ ·), x s ≤ ∑ s ∈ Finset.univ.filter (p ≤ ·), x s :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ s, hpq.trans (Finset.mem_filter.mp hs).2⟩) fun s _ _ ↦ hx.1 s
      linarith

end HibiLiUnimodular

/-- If a finite partial order `P` does not contain `Order.PosetX` as an induced subposet, then
`Order.orderPolytope P` and `Order.chainPolytope P` are unimodularly equivalent. -/
theorem unimodularlyEquivalent_orderPolytope_chainPolytope_of_not_containsPosetX
    (P : Type*) [PartialOrder P] [Finite P] (hX : ¬ ContainsPosetX P) :
    Convex.UnimodularlyEquivalent (orderPolytope P) (chainPolytope P) := by
  have := Fintype.ofFinite P
  let L : (P → ℤ) ≃+ (P → ℤ) :=
    { toFun := hibiLiLinearFun hX
      invFun := hibiLiInvFun
      left_inv := hibiLiInvFun_linearFun hX
      right_inv := hibiLiLinearFun_invFun hX
      map_add' := fun u v ↦ by
        classical
        funext p; dsimp only [hibiLiLinearFun, Pi.add_apply]; split_ifs <;> abel }
  let lin : (P → ℝ) ≃ₗ[ℝ] (P → ℝ) :=
    { toFun := hibiLiLinearFun hX
      invFun := hibiLiInvFun
      left_inv := hibiLiInvFun_linearFun hX
      right_inv := hibiLiLinearFun_invFun hX
      map_add' := fun u v ↦ by
        classical
        funext p; dsimp only [hibiLiLinearFun, Pi.add_apply]; split_ifs <;> abel
      map_smul' := fun c v ↦ by
        classical
        funext p
        simp only [hibiLiLinearFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let w : P → ℤ := hibiLiShift (R := ℤ)
  let e : (P → ℝ) ≃ᵃ[ℝ] (P → ℝ) :=
    lin.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (P → ℝ) (hibiLiShift (R := ℝ)))
  have hw_cast : ∀ p : P, (w p : ℝ) = hibiLiShift (R := ℝ) p := fun p ↦ by
    classical
    dsimp only [w, hibiLiShift]; split_ifs <;> simp
  have hL_cast : ∀ z : P → ℤ, e.linear (fun p ↦ (z p : ℝ)) = fun p ↦ (L z p : ℝ) := fun z ↦ by
    classical
    funext p
    change hibiLiLinearFun (R := ℝ) hX (fun q ↦ (z q : ℝ)) p = (hibiLiLinearFun (R := ℤ) hX z p : ℝ)
    dsimp only [hibiLiLinearFun]; split_ifs <;> simp
  have he0 : e 0 = fun p ↦ (w p : ℝ) := by
    funext p; change hibiLiShift (R := ℝ) p + lin 0 p = (w p : ℝ)
    rw [map_zero, Pi.zero_apply, add_zero, hw_cast p]
  have himg : e '' orderPolytope P = chainPolytope P := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hval : e v = hibiLiLinearFun hX v + hibiLiShift (R := ℝ) := by
        change hibiLiShift (R := ℝ) + hibiLiLinearFun hX v = _; exact add_comm _ _
      rw [hval]; exact hibiLi_mem_chainPolytope hX hv
    · intro hx
      refine ⟨hibiLiInvFun (x - hibiLiShift (R := ℝ)), hibiLi_mem_orderPolytope hX hx, ?_⟩
      change hibiLiShift (R := ℝ) + hibiLiLinearFun hX (hibiLiInvFun (x - hibiLiShift (R := ℝ))) = x
      rw [hibiLiLinearFun_invFun hX, add_sub_cancel]
  exact ⟨e, L, w, hL_cast, he0, himg⟩

end Order
