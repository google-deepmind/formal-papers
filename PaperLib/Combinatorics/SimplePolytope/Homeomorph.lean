module

public import PaperLib.Combinatorics.SimplePolytope.Basic
public import PaperLib.Combinatorics.SimplePolytope.NormalFan
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.Lattice

/-!
# Standard Simplices, Products of Simplices, and Facet-Preserving Polytope Homeomorphisms

Constructs the standard geometric $n$-simplex `stdSimplex` and finite Cartesian products
`prodSimplex` as compact simple facet $H$-polytopes (`GeomHPolytope`), establishes their facet
nerves and product homeomorphism, and proves by conical radial induction on face codimension that
any two combinatorially equivalent compact simple $H$-polytopes in $\mathbb{R}^n$ are related by a
facet-preserving homeomorphism.

## Main declarations

- `stdSimplex`, `mem_stdSimplex_carrier_iff`, `mem_stdSimplex_facet_castSucc_iff`,
  `mem_stdSimplex_facet_last_iff`, `mem_geomNerve_stdSimplex_iff`, `geomNerve_stdSimplex`,
  `isCompactSimpleHPolytope_stdSimplex` (in `GeomHPolytope`): standard geometric $n$-simplex.
- `prodSimplex`, `prodSimplexCoord`, `prodSimplexCarrierHomeomorph`,
  `prodSimplexCarrierHomeomorph_mem_facet_iff`, `mem_geomNerve_prodSimplex_iff`,
  `isCompactSimpleHPolytope_prodSimplex`: Cartesian products of standard simplices.
- `IsCompactSimpleHPolytope.exists_activeFacets_eq`,
  `exists_facetPreserving_homeomorph_of_geomNerve_equiv`: relative interior points and
  facet-preserving homeomorphisms of combinatorially equivalent compact simple $H$-polytopes.
- `nontrivial_stdSimplex_one_carrier`, `nontrivial_prodSimplex_one_two_carrier`,
  `exists_facetPreserving_homeomorph_stdSimplex_two_rescale`,
  `not_isCompactSimpleHPolytope_stdSimplex_zero`,
  `exists_not_facetPreserving_homeomorph_prodSimplex_one_one`: concrete witnesses.
-/

@[expose] public section

open scoped Matrix

namespace GeomHPolytope

/-! ### 1. Standard geometric simplex `stdSimplex` -/

section StdSimplex

/-- The standard geometric $n$-simplex $\{x \in \mathbb{R}^n \mid (\forall j,\, 0 \le x_j) \land
\sum_j x_j \le 1\}$ as a `GeomHPolytope (Fin (n + 1)) n`. Facet `j.castSucc` has outer normal
`-Pi.single j 1` and bound `0`; facet `Fin.last n` has outer normal `fun _ ↦ 1` and bound `1`. -/
def stdSimplex (n : ℕ) : GeomHPolytope (Fin (n + 1)) n where
  normal := Fin.lastCases (fun _ ↦ 1) (fun j ↦ -Pi.single j 1)
  bound := Fin.lastCases 1 (fun _ ↦ 0)

lemma stdSimplex_def (n : ℕ) : stdSimplex n =
    ⟨Fin.lastCases (fun _ ↦ 1) (fun j ↦ -Pi.single j 1), Fin.lastCases 1 (fun _ ↦ 0)⟩ := rfl

@[simp, grind =] lemma stdSimplex_normal_castSucc (n : ℕ) (j : Fin n) :
    (stdSimplex n).normal j.castSucc = -Pi.single j 1 := by simp [stdSimplex]

@[simp, grind =] lemma stdSimplex_normal_last (n : ℕ) :
    (stdSimplex n).normal (Fin.last n) = fun _ ↦ 1 := by simp [stdSimplex]

@[simp, grind =] lemma stdSimplex_bound_castSucc (n : ℕ) (j : Fin n) :
    (stdSimplex n).bound j.castSucc = 0 := by simp [stdSimplex]

@[simp, grind =] lemma stdSimplex_bound_last (n : ℕ) :
    (stdSimplex n).bound (Fin.last n) = 1 := by simp [stdSimplex]

private lemma stdSimplex_dot_castSucc (n : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    (stdSimplex n).normal j.castSucc ⬝ᵥ x = -x j := by simp [dotProduct, Pi.single_apply]

private lemma stdSimplex_dot_last (n : ℕ) (x : Fin n → ℝ) :
    (stdSimplex n).normal (Fin.last n) ⬝ᵥ x = ∑ j : Fin n, x j := by simp [dotProduct]

/-- Membership in the carrier of `stdSimplex n`. -/
@[grind =] theorem mem_stdSimplex_carrier_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (stdSimplex n).carrier ↔ (∀ j : Fin n, 0 ≤ x j) ∧ ∑ j : Fin n, x j ≤ 1 := by
  rw [mem_carrier_iff, Fin.forall_fin_succ']
  simp only [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc, stdSimplex_dot_last,
    stdSimplex_bound_last, neg_nonpos, and_comm]

/-- Membership in the `j.castSucc`-th coordinate facet of `stdSimplex n`. -/
@[grind =] theorem mem_stdSimplex_facet_castSucc_iff {n : ℕ} {j : Fin n} {x : Fin n → ℝ} :
    x ∈ (stdSimplex n).facet j.castSucc ↔ x ∈ (stdSimplex n).carrier ∧ x j = 0 := by
  rw [mem_facet_iff, stdSimplex_dot_castSucc, stdSimplex_bound_castSucc, neg_eq_zero]

/-- Membership in the `Fin.last n`-th sum-one facet of `stdSimplex n`. -/
@[grind =] theorem mem_stdSimplex_facet_last_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (stdSimplex n).facet (Fin.last n) ↔ x ∈ (stdSimplex n).carrier ∧ ∑ j : Fin n, x j = 1 := by
  rw [mem_facet_iff, stdSimplex_dot_last, stdSimplex_bound_last]

/-- A facet subset `σ` belongs to `(stdSimplex n).geomNerve` if and only if `σ ≠ Finset.univ`. -/
@[grind =] theorem mem_geomNerve_stdSimplex_iff {n : ℕ} {σ : Finset (Fin (n + 1))} :
    σ ∈ (stdSimplex n).geomNerve ↔ σ ≠ Finset.univ := by
  rw [mem_geomNerve_iff]; refine ⟨fun ⟨x, hx⟩ huniv ↦ ?_, fun hne ↦ ?_⟩
  · have hzero : ∀ j : Fin n, x j = 0 := fun j ↦ by
      have h := (mem_faceSet_iff.mp hx).2 j.castSucc (huniv ▸ Finset.mem_univ _)
      rwa [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc, neg_eq_zero] at h
    have hsum := (mem_faceSet_iff.mp hx).2 (Fin.last n) (huniv ▸ Finset.mem_univ _)
    rw [stdSimplex_dot_last, stdSimplex_bound_last] at hsum; simp [hzero] at hsum
  · obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r ∉ σ := by
      by_contra! hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
    cases r using Fin.lastCases with
    | last => exact ⟨0, mem_faceSet_iff.mpr ⟨mem_stdSimplex_carrier_iff.mpr
        ⟨fun _ ↦ le_rfl, by simp⟩, fun f hf ↦ by cases f using Fin.lastCases with
          | last => exact absurd hf hr
          | cast j => rw [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc]; simp⟩⟩
    | cast j₀ => exact ⟨Pi.single j₀ 1, mem_faceSet_iff.mpr ⟨mem_stdSimplex_carrier_iff.mpr
        ⟨fun j ↦ by by_cases h : j = j₀ <;> simp [h], by simp⟩, fun f hf ↦ by
          cases f using Fin.lastCases with
          | last => rw [stdSimplex_dot_last, stdSimplex_bound_last]; simp
          | cast j => rw [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc]
                      simp [show j ≠ j₀ from fun heq ↦ hr (heq ▸ hf)]⟩⟩

/-- Equivalently, `σ ∈ (stdSimplex n).geomNerve` if and only if `σ.card ≤ n`. -/
theorem mem_geomNerve_stdSimplex_iff_card_le {n : ℕ} {σ : Finset (Fin (n + 1))} :
    σ ∈ (stdSimplex n).geomNerve ↔ σ.card ≤ n := by
  rw [mem_geomNerve_stdSimplex_iff]
  refine ⟨fun hne ↦ ?_, fun hle heq ↦ by rw [heq, Finset.card_univ, Fintype.card_fin] at hle; omega⟩
  have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  simp only [Finset.card_univ, Fintype.card_fin] at hlt; omega

/-- For every positive dimension `n + 1`, the geometric nerve of `stdSimplex (n + 1)` equals the
combinatorial nerve of `CombPolytope.simplexCombPolytope (n + 1)`. -/
theorem geomNerve_stdSimplex (n : ℕ) :
    (stdSimplex (n + 1)).geomNerve = (CombPolytope.simplexCombPolytope (n + 1)).nerve := by
  ext σ; rw [mem_geomNerve_stdSimplex_iff_card_le]
  exact (CombPolytope.mem_nerve_simplexCombPolytope_iff (n := n + 1) (σ := σ)).symm

private lemma linearIndependent_stdSimplex_of_ne_univ {n : ℕ} {σ : Finset (Fin (n + 1))}
    (hne : σ ≠ Finset.univ) : LinearIndependent ℝ (fun f : σ ↦ (stdSimplex n).normal f.val) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), r ∉ σ := by
    by_contra! hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rw [Fintype.linearIndependent_iff]; intro g hg
  let G : Fin (n + 1) → ℝ := fun f ↦ if hf : f ∈ σ then g ⟨f, hf⟩ else 0
  have hGsum : ∑ f : Fin (n + 1), G f • (stdSimplex n).normal f = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ σ) (fun f _ hf ↦ by simp [G, hf]),
      ← Finset.sum_coe_sort σ]; simpa [G] using hg
  have hcoord : ∀ k : Fin n, G k.castSucc = G (Fin.last n) := fun k ↦ by
    have hk := congr_fun hGsum k; rw [Finset.sum_apply, Fin.sum_univ_castSucc] at hk
    simp only [Pi.smul_apply, smul_eq_mul, stdSimplex_normal_castSucc, stdSimplex_normal_last,
      Pi.neg_apply, Pi.single_apply, mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hk; linarith
  have hGlast : G (Fin.last n) = 0 := by cases r using Fin.lastCases with
    | last => simp [G, hr] | cast j₀ => rw [← hcoord j₀]; simp [G, hr]
  rintro ⟨f, hf⟩
  have hGf : G f = 0 := by cases f using Fin.lastCases with
    | last => exact hGlast | cast k => rw [hcoord k, hGlast]
  simpa [G, hf] using hGf

/-- For every positive dimension `n > 0`, `stdSimplex n` is a compact simple $H$-polytope. -/
theorem isCompactSimpleHPolytope_stdSimplex (n : ℕ) (hn : 0 < n) :
    (stdSimplex n).IsCompactSimpleHPolytope := by
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum_inv : ∑ _j : Fin n, (1 / (n + 1 : ℝ)) < 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_lt_one hn1]; linarith
  refine ⟨Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx ↦ ?_⟩,
    ⟨fun _ ↦ 1 / (n + 1 : ℝ), mem_strictInterior_iff.mpr fun f ↦ ?_⟩, fun f ↦ ?_,
    fun σ hσ ↦ linearIndependent_stdSimplex_of_ne_univ
      (mem_geomNerve_stdSimplex_iff.mp (mem_geomNerve_iff.mpr hσ))⟩
  · obtain ⟨hnn, hsum⟩ := mem_stdSimplex_carrier_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; rw [Real.norm_eq_abs, abs_of_nonneg (hnn j)]
    exact (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)).trans hsum
  · cases f using Fin.lastCases with
    | last => rwa [stdSimplex_dot_last, stdSimplex_bound_last]
    | cast j =>
      rw [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc]; linarith [div_pos one_pos hn1]
  · cases f using Fin.lastCases with
    | last =>
      have hxs : ∑ _j : Fin n, (1 / (n : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hn0.ne']
      refine ⟨fun _ ↦ 1 / (n : ℝ), mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ by positivity, hxs.le⟩,
        Finset.ext fun g ↦ ?_⟩
      rw [mem_activeFacets_iff, Finset.mem_singleton]; cases g using Fin.lastCases with
      | last => rw [stdSimplex_dot_last, stdSimplex_bound_last, hxs]; simp
      | cast j => rw [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc]
                  simp [Fin.castSucc_ne_last, hn.ne']
    | cast j₀ =>
      let x : Fin n → ℝ := fun j ↦ if j = j₀ then 0 else 1 / (n + 1 : ℝ)
      have hxlt : ∑ j : Fin n, x j < 1 := (Finset.sum_le_sum fun j _ ↦ by
        dsimp only [x]; split_ifs <;> [positivity; exact le_rfl]).trans_lt hsum_inv
      refine ⟨x, mem_stdSimplex_carrier_iff.mpr
        ⟨fun j ↦ by dsimp only [x]; split_ifs <;> positivity, hxlt.le⟩, Finset.ext fun g ↦ ?_⟩
      rw [mem_activeFacets_iff, Finset.mem_singleton]; cases g using Fin.lastCases with
      | last => rw [stdSimplex_dot_last, stdSimplex_bound_last]
                simp [(Fin.castSucc_ne_last j₀).symm, hxlt.ne]
      | cast j => rw [stdSimplex_dot_castSucc, stdSimplex_bound_castSucc, neg_eq_zero,
                    Fin.castSucc_inj]; by_cases h : j = j₀ <;> simp [x, h, hn1.ne']

end StdSimplex

/-! ### 2. Cartesian product of standard simplices `prodSimplex` -/

section ProdSimplex

/-- The Cartesian product $\prod_{i : \mathrm{Fin}\, h} \Delta^{n_i}$ realized as a
`GeomHPolytope` in $\mathbb{R}^{\sum_i n_i}$ via `finSigmaFinEquiv`. -/
def prodSimplex {h : ℕ} (n : Fin h → ℕ) :
    GeomHPolytope (Σ i : Fin h, Fin (n i + 1)) (∑ i, n i) where
  normal f k :=
    let p := finSigmaFinEquiv.symm k
    if hEq : p.1 = f.1 then (stdSimplex (n f.1)).normal f.2 (hEq ▸ p.2) else 0
  bound f := (stdSimplex (n f.1)).bound f.2

@[simp, grind =] lemma prodSimplex_normal {h : ℕ} (n : Fin h → ℕ)
    (f : Σ i : Fin h, Fin (n i + 1)) (k : Fin (∑ i, n i)) :
    (prodSimplex n).normal f k = if hEq : (finSigmaFinEquiv.symm k).1 = f.1 then
      (stdSimplex (n f.1)).normal f.2 (hEq ▸ (finSigmaFinEquiv.symm k).2) else 0 := rfl

@[simp, grind =] lemma prodSimplex_bound {h : ℕ} (n : Fin h → ℕ) (f : Σ i : Fin h, Fin (n i + 1)) :
    (prodSimplex n).bound f = (stdSimplex (n f.1)).bound f.2 := rfl

private lemma prodSimplex_normal_finSigmaFinEquiv {h : ℕ} (n : Fin h → ℕ)
    (f : Σ i : Fin h, Fin (n i + 1)) (i : Fin h) (j : Fin (n i)) :
    (prodSimplex n).normal f (finSigmaFinEquiv ⟨i, j⟩) =
      if hEq : i = f.1 then (stdSimplex (n f.1)).normal f.2 (hEq ▸ j) else 0 := by
  simp only [prodSimplex_normal]; have hp := (@finSigmaFinEquiv h n).symm_apply_apply ⟨i, j⟩
  revert hp; generalize finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩) = p; rintro rfl; rfl

/-- Coordinate splitting homeomorphism
`(Fin (∑ i, n i) → ℝ) ≃ₜ (∀ i : Fin h, Fin (n i) → ℝ)` induced by `finSigmaFinEquiv`. -/
def prodSimplexCoord {h : ℕ} (n : Fin h → ℕ) :
    (Fin (∑ i, n i) → ℝ) ≃ₜ (∀ i : Fin h, Fin (n i) → ℝ) where
  toFun x i j := x (finSigmaFinEquiv ⟨i, j⟩)
  invFun y k := y (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  left_inv x := by ext k; simp
  right_inv y := by
    ext i j; change y (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = y i j
    have hp := (@finSigmaFinEquiv h n).symm_apply_apply ⟨i, j⟩
    revert hp; generalize finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩) = p; rintro rfl; rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply _
  continuous_invFun := continuous_pi fun k ↦ (continuous_apply _).comp (continuous_apply _)

@[simp, grind =] lemma prodSimplexCoord_apply {h : ℕ} (n : Fin h → ℕ) (x : Fin (∑ i, n i) → ℝ)
    (i : Fin h) (j : Fin (n i)) : prodSimplexCoord n x i j = x (finSigmaFinEquiv ⟨i, j⟩) := rfl

@[simp, grind =] lemma prodSimplexCoord_symm_apply {h : ℕ} (n : Fin h → ℕ)
    (y : ∀ i : Fin h, Fin (n i) → ℝ) (k : Fin (∑ i, n i)) :
    (prodSimplexCoord n).symm y k = y (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := rfl

/-- Every facet functional of `prodSimplex n` evaluates as the corresponding factor functional
of `stdSimplex (n i)` on the `i`-th coordinate block. -/
lemma prodSimplex_dotProduct {h : ℕ} (n : Fin h → ℕ) (i : Fin h) (r : Fin (n i + 1))
    (x : Fin (∑ i, n i) → ℝ) :
    (prodSimplex n).normal ⟨i, r⟩ ⬝ᵥ x = (stdSimplex (n i)).normal r ⬝ᵥ prodSimplexCoord n x i := by
  unfold dotProduct
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [prodSimplex_normal_finSigmaFinEquiv, dite_eq_left rfl, prodSimplexCoord_apply]
  · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ ↦ by
      rw [prodSimplex_normal_finSigmaFinEquiv, dite_eq_right hi', zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Membership in `(prodSimplex n).carrier` factors coordinatewise across the simplex factors. -/
theorem mem_prodSimplex_carrier_iff {h : ℕ} {n : Fin h → ℕ} {x : Fin (∑ i, n i) → ℝ} :
    x ∈ (prodSimplex n).carrier ↔
      ∀ i : Fin h, prodSimplexCoord n x i ∈ (stdSimplex (n i)).carrier := by
  simp_rw [mem_carrier_iff]
  exact ⟨fun hx i r ↦ by rw [← prodSimplex_dotProduct]; exact hx ⟨i, r⟩,
    fun hx ⟨i, r⟩ ↦ by rw [prodSimplex_dotProduct, prodSimplex_bound]; exact hx i r⟩

/-- Facet-preserving homeomorphism between `(prodSimplex n).carrier` and the product of the
carriers `∀ i : Fin h, (stdSimplex (n i)).carrier`. -/
def prodSimplexCarrierHomeomorph {h : ℕ} (n : Fin h → ℕ) :
    (prodSimplex n).carrier ≃ₜ ∀ i : Fin h, (stdSimplex (n i)).carrier where
  toFun x i := ⟨prodSimplexCoord n x.val i, mem_prodSimplex_carrier_iff.mp x.property i⟩
  invFun y := ⟨(prodSimplexCoord n).symm (fun i ↦ (y i).val),
    mem_prodSimplex_carrier_iff.mpr fun i ↦ by simp [(y i).property]⟩
  left_inv x := Subtype.ext ((prodSimplexCoord n).symm_apply_apply x.val)
  right_inv y := by
    ext i j; exact congr_fun (congr_fun ((prodSimplexCoord n).apply_symm_apply fun i ↦
        (y i).val) i) j
  continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
    ((continuous_apply i).comp ((prodSimplexCoord n).continuous.comp continuous_subtypeVal)) _
  continuous_invFun := Continuous.subtype_mk ((prodSimplexCoord n).symm.continuous.comp
    (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i))) _

@[simp, grind =] lemma prodSimplexCarrierHomeomorph_apply {h : ℕ} (n : Fin h → ℕ)
    (x : (prodSimplex n).carrier) (i : Fin h) :
    (prodSimplexCarrierHomeomorph n x i).val = prodSimplexCoord n x.val i := rfl

@[simp, grind =] lemma prodSimplexCarrierHomeomorph_symm_apply {h : ℕ} (n : Fin h → ℕ)
    (y : ∀ i : Fin h, (stdSimplex (n i)).carrier) :
    ((prodSimplexCarrierHomeomorph n).symm y).val =
        (prodSimplexCoord n).symm (fun i ↦ (y i).val) := rfl

/-- `prodSimplexCarrierHomeomorph` preserves and reflects every facet `⟨i, r⟩`. -/
theorem prodSimplexCarrierHomeomorph_mem_facet_iff {h : ℕ} (n : Fin h → ℕ)
    (x : (prodSimplex n).carrier) (i : Fin h) (r : Fin (n i + 1)) :
    x.val ∈ (prodSimplex n).facet ⟨i, r⟩ ↔
      (prodSimplexCarrierHomeomorph n x i).val ∈ (stdSimplex (n i)).facet r := by
  rw [mem_facet_iff, mem_facet_iff, prodSimplex_dotProduct, prodSimplex_bound,
    prodSimplexCarrierHomeomorph_apply]
  exact ⟨fun ⟨_, heq⟩ ↦ ⟨mem_prodSimplex_carrier_iff.mp x.property i, heq⟩, fun ⟨_, heq⟩ ↦
      ⟨x.property, heq⟩⟩

private lemma mem_prodSimplex_faceSet_iff {h : ℕ} (n : Fin h → ℕ)
    (σ : Finset (Σ i : Fin h, Fin (n i + 1))) (x : Fin (∑ i, n i) → ℝ) :
    x ∈ (prodSimplex n).faceSet σ ↔ ∀ i : Fin h, prodSimplexCoord n x i ∈
      (stdSimplex (n i)).faceSet
        (Finset.univ.filter fun r ↦ (⟨i, r⟩ : Σ i, Fin (n i + 1)) ∈ σ) := by
  rw [mem_faceSet_iff, mem_prodSimplex_carrier_iff]
  refine ⟨fun ⟨hcar, hact⟩ i ↦ mem_faceSet_iff.mpr ⟨hcar i, fun r hr ↦ by
    simpa [prodSimplex_dotProduct] using hact ⟨i, r⟩ (Finset.mem_filter.mp hr).2⟩,
    fun h ↦ ⟨fun i ↦ (mem_faceSet_iff.mp (h i)).1, fun ⟨i, r⟩ hmem ↦ by
      rw [prodSimplex_dotProduct, prodSimplex_bound]
      exact (mem_faceSet_iff.mp (h i)).2 r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)⟩⟩

/-- Facet nerve of `prodSimplex n`: a facet subset `σ` has nonempty intersection if and only if
no factor `i` has all of its `n i + 1` facets contained in `σ`. -/
@[grind =] theorem mem_geomNerve_prodSimplex_iff {h : ℕ} (n : Fin h → ℕ)
    (σ : Finset (Σ i : Fin h, Fin (n i + 1))) :
    σ ∈ (prodSimplex n).geomNerve ↔ ∀ i : Fin h, ¬ ∀ r : Fin (n i + 1), ⟨i, r⟩ ∈ σ := by
  rw [mem_geomNerve_iff]; refine ⟨fun ⟨x, hx⟩ i hall ↦ ?_, fun hall ↦ ?_⟩
  · exact mem_geomNerve_stdSimplex_iff.mp
      (mem_geomNerve_iff.mpr ⟨prodSimplexCoord n x i, (mem_prodSimplex_faceSet_iff n σ x).mp hx i⟩)
      (Finset.eq_univ_iff_forall.mpr fun r ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hall r⟩)
  · have hne_i : ∀ i : Fin h, ((stdSimplex (n i)).faceSet
        (Finset.univ.filter fun r ↦ (⟨i, r⟩ : Σ i, Fin (n i + 1)) ∈ σ)).Nonempty := fun i ↦ by
      rw [← mem_geomNerve_iff, mem_geomNerve_stdSimplex_iff]; intro huniv
      refine hall i fun r ↦ (Finset.mem_filter.mp
        (show r ∈ Finset.univ.filter _ from huniv.symm ▸ Finset.mem_univ r)).2
    choose y hy using hne_i
    exact ⟨(prodSimplexCoord n).symm y,
      (mem_prodSimplex_faceSet_iff n σ _).mpr fun i ↦ by simpa using hy i⟩

/-- Every product of positive-dimensional standard simplices is a compact simple $H$-polytope. -/
theorem isCompactSimpleHPolytope_prodSimplex {h : ℕ} (n : Fin h → ℕ) (hn : ∀ i, 0 < n i) :
    (prodSimplex n).IsCompactSimpleHPolytope := by
  have hS := fun i : Fin h ↦ isCompactSimpleHPolytope_stdSimplex (n i) (hn i)
  choose x₀ hx₀ using fun i ↦ (hS i).interior_nonempty
  refine ⟨Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun x hx ↦ ?_⟩,
    ⟨(prodSimplexCoord n).symm x₀, mem_strictInterior_iff.mpr fun ⟨i, r⟩ ↦ by
      rw [prodSimplex_dotProduct, prodSimplex_bound]
      simpa using mem_strictInterior_iff.mp (hx₀ i) r⟩, fun ⟨i₀, r₀⟩ ↦ ?_, fun σ ⟨x, hx⟩ ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; set p := finSigmaFinEquiv.symm k
    obtain ⟨hnn, hsum⟩ := mem_stdSimplex_carrier_iff.mp (mem_prodSimplex_carrier_iff.mp hx p.1)
    rw [show x k = prodSimplexCoord n x p.1 p.2 by simp [p], Real.norm_eq_abs,
      abs_of_nonneg (hnn p.2)]
    exact (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ p.2)).trans hsum
  · obtain ⟨xr, hxrP, hxract⟩ := (hS i₀).irredundant r₀
    let y : ∀ i : Fin h, Fin (n i) → ℝ := fun i ↦ if hEq : i = i₀ then hEq ▸ xr else x₀ i
    refine ⟨(prodSimplexCoord n).symm y, mem_prodSimplex_carrier_iff.mpr fun i ↦ ?_,
      Finset.ext fun ⟨i, r⟩ ↦ ?_⟩
    · simp only [Homeomorph.apply_symm_apply]; dsimp only [y]; split_ifs with hEq
      · subst hEq; exact hxrP
      · exact (stdSimplex (n i)).strictInterior_subset_carrier (hx₀ i)
    · rw [mem_activeFacets_iff, Finset.mem_singleton, prodSimplex_dotProduct, prodSimplex_bound]
      simp only [Homeomorph.apply_symm_apply]; dsimp only [y]; split_ifs with hEq
      · subst hEq; simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
        rw [← mem_activeFacets_iff, hxract, Finset.mem_singleton]
      · simp [(mem_strictInterior_iff.mp (hx₀ i) r).ne, hEq]
  · rw [Fintype.linearIndependent_iff]; intro g hg ⟨⟨i₀, r₀⟩, hmem⟩
    let slice₀ := Finset.univ.filter fun r ↦ (⟨i₀, r⟩ : Σ i, Fin (n i + 1)) ∈ σ
    let G : (Σ i : Fin h, Fin (n i + 1)) → ℝ := fun f ↦ if hf : f ∈ σ then g ⟨f, hf⟩ else 0
    have hGsum : ∑ f : (Σ i : Fin h, Fin (n i + 1)), G f • (prodSimplex n).normal f = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ σ) (fun f _ hf ↦ by simp [G, hf]),
        ← Finset.sum_coe_sort σ]; simpa [G] using hg
    let g₀ : slice₀ → ℝ := fun r ↦ g ⟨⟨i₀, r.val⟩, (Finset.mem_filter.mp r.property).2⟩
    have hg₀ : ∑ r : slice₀, g₀ r • (stdSimplex (n i₀)).normal r.val = 0 := by
      ext j; have hgj := congr_fun hGsum (finSigmaFinEquiv ⟨i₀, j⟩)
      rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i₀] at hgj
      · simp only [Pi.smul_apply, smul_eq_mul, prodSimplex_normal_finSigmaFinEquiv,
          Pi.zero_apply] at hgj
        rw [← Finset.sum_subset (Finset.subset_univ slice₀) (fun r _ hr ↦ by
            simp [G, show (⟨i₀, r⟩ : Σ i, Fin (n i + 1)) ∉ σ from fun hm ↦
              hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hm⟩)]), ← Finset.sum_coe_sort slice₀]
          at hgj
        simpa [Finset.sum_apply, g₀, G, fun r : slice₀ ↦
            (Finset.mem_filter.mp r.property).2] using hgj
      · intro i' _ hi'; exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hi']
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    exact Fintype.linearIndependent_iff.mp ((hS i₀).geomSimple slice₀
      ⟨prodSimplexCoord n x i₀, (mem_prodSimplex_faceSet_iff n σ x).mp hx i₀⟩) g₀ hg₀
      ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hmem⟩⟩

end ProdSimplex

/-! ### 3. Relative interior points, radial extension, and facet-preserving homeomorphism -/

section RelativeInterior

/-- Every nonempty face `P.faceSet τ` of a compact simple $H$-polytope `P` contains a relative
interior point `v ∈ P.carrier` whose exact active facet set is `τ`. -/
theorem IsCompactSimpleHPolytope.exists_activeFacets_eq {F : Type*} [Fintype F] {n : ℕ}
    {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) {τ : Finset F}
    (hτ : (P.faceSet τ).Nonempty) : ∃ v ∈ P.carrier, P.activeFacets v = τ := by
  classical
  obtain ⟨w, hwv, _, hτsub⟩ := hP.exists_vertex_superset hτ
  obtain ⟨hwP, hwcard⟩ := mem_vertices_iff.mp hwv; set ρ := P.activeFacets w
  obtain ⟨u, hu⟩ := hP.exists_dual_vectors_of_card_eq
    ⟨w, (subset_activeFacets_iff_mem_faceSet hwP).mp Finset.Subset.rfl⟩ hwcard
  set d : Fin n → ℝ := -∑ f : ρ, if f.val ∉ τ then u f else 0
  have hd_dot : ∀ g : ρ, P.normal g.val ⬝ᵥ d = if g.val ∉ τ then -1 else 0 := fun g ↦ by
    simp only [d, dotProduct_neg, dotProduct_sum]
    rw [show ∑ f : ρ, P.normal g.val ⬝ᵥ (if f.val ∉ τ then u f else 0) =
        if g.val ∉ τ then 1 else 0 by
      rw [Finset.sum_eq_single g]
      · by_cases hg : g.val ∉ τ <;> simp [hg, hu g g]
      · intro b _ hne; by_cases hb : b.val ∉ τ <;> simp [hb, hu b g, Ne.symm hne]
      · exact fun h ↦ absurd (Finset.mem_univ g) h]
    split_ifs <;> simp
  have hstep : ∃ δ : ℝ, 0 < δ ∧ ∀ f ∉ ρ, P.normal f ⬝ᵥ (w + δ • d) < P.bound f := by
    by_cases hc : (Finset.univ \ ρ).Nonempty
    · set M := ∑ f : F, |P.normal f ⬝ᵥ d| + 1
      have hM : 0 < M := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun f _ ↦ abs_nonneg (P.normal f ⬝ᵥ d)]
      set m := (Finset.univ \ ρ).inf' hc fun f ↦ P.bound f - P.normal f ⬝ᵥ w
      have hm : 0 < m := (Finset.lt_inf'_iff hc).mpr fun f hf ↦ sub_pos.mpr <|
        (mem_carrier_iff.mp hwP f).lt_of_ne fun h ↦
          (Finset.mem_sdiff.mp hf).2 (mem_activeFacets_iff.mpr h)
      refine ⟨m / (2 * M), by positivity, fun f hf ↦ ?_⟩
      have hfm := Finset.inf'_le (f := fun g ↦ P.bound g - P.normal g ⬝ᵥ w)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩)
      have hfM : P.normal f ⬝ᵥ d ≤ M := (le_abs_self _).trans <| by
        linarith [Finset.single_le_sum (f := fun g ↦ |P.normal g ⬝ᵥ d|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ f)]
      have h1 : m / (2 * M) * (P.normal f ⬝ᵥ d) ≤ m / 2 :=
        (mul_le_mul_of_nonneg_left hfM (by positivity)).trans_eq (by field_simp)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hc; exact ⟨1, one_pos, fun f hf ↦
        (Finset.notMem_empty f (hc ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩)).elim⟩
  obtain ⟨δ, hδpos, hδ⟩ := hstep; set v := w + δ • d
  have hv_lt : ∀ f ∉ τ, P.normal f ⬝ᵥ v < P.bound f := fun f hf ↦ by
    by_cases hfρ : f ∈ ρ
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mem_activeFacets_iff.mp hfρ,
        hd_dot ⟨f, hfρ⟩, ite_eq_left hf]; linarith
    · exact hδ f hfρ
  have hv_eq : ∀ f ∈ τ, P.normal f ⬝ᵥ v = P.bound f := fun f hf ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, mem_activeFacets_iff.mp (hτsub hf),
      hd_dot ⟨f, hτsub hf⟩, ite_eq_right (not_not.mpr hf)]; ring
  exact ⟨v, mem_carrier_iff.mpr fun f ↦
      by by_cases hf : f ∈ τ <;> [exact (hv_eq f hf).le; exact (hv_lt f hf).le],
    Finset.ext fun f ↦ by rw [mem_activeFacets_iff]
                          exact ⟨fun heq ↦ by by_contra hf; exact (hv_lt f hf).ne heq, hv_eq f⟩⟩

end RelativeInterior

section RadialGauge

variable {F : Type*} [Fintype F] [DecidableEq F] {n : ℕ} {P : GeomHPolytope F n}

/-- Relative boundary of `P.faceSet τ`: points of `P.faceSet τ` active on some facet outside `τ`. -/
private def faceBoundary (P : GeomHPolytope F n) (τ : Finset F) : Set (Fin n → ℝ) :=
  {x ∈ P.faceSet τ | ∃ f ∉ τ, P.normal f ⬝ᵥ x = P.bound f}

omit [Fintype F] [DecidableEq F] in
private noncomputable def faceRatio (P : GeomHPolytope F n) (v x : Fin n → ℝ) (f : F) : ℝ :=
  (P.normal f ⬝ᵥ (x - v)) / (P.bound f - P.normal f ⬝ᵥ v)

private lemma compl_nonempty_of_card_lt (hP : P.IsCompactSimpleHPolytope) {τ : Finset F}
    (hτ : (P.faceSet τ).Nonempty) (hlt : τ.card < n) : (Finset.univ \ τ).Nonempty := by
  obtain ⟨w, hwv, _, _⟩ := hP.exists_vertex_superset hτ
  obtain ⟨f, _, hfnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := τ) (t := P.activeFacets w) (by rw [(mem_vertices_iff.mp hwv).2]; exact hlt)
  exact ⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfnot⟩⟩

/-- Closed-form radial gauge on `P.faceSet τ` centered at a relative interior point `v`. -/
private noncomputable def faceGauge (P : GeomHPolytope F n) (τ : Finset F)
    (hcomp : (Finset.univ \ τ).Nonempty) (v x : Fin n → ℝ) : ℝ :=
  (Finset.univ \ τ).sup' hcomp (faceRatio P v x)

private lemma continuous_faceGauge (P : GeomHPolytope F n) (τ : Finset F)
    (hcomp : (Finset.univ \ τ).Nonempty) (v : Fin n → ℝ) : Continuous (faceGauge P τ hcomp v) :=
  Continuous.finset_sup'_apply hcomp fun f _ ↦
    (({ toFun := fun x ↦ P.normal f ⬝ᵥ x, map_add' := dotProduct_add _,
        map_smul' := fun a x ↦ by simp [dotProduct_smul] } : (Fin n → ℝ) →ₗ[ℝ] ℝ
      ).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)).div_const _

private lemma faceGauge_self (P : GeomHPolytope F n) (τ : Finset F)
    (hcomp : (Finset.univ \ τ).Nonempty) (v : Fin n → ℝ) : faceGauge P τ hcomp v v = 0 := by
  rw [faceGauge, show faceRatio P v v = fun _ ↦ 0 by ext f; simp [faceRatio], Finset.sup'_const]

private lemma faceGauge_add_smul (P : GeomHPolytope F n) (τ : Finset F)
    (hcomp : (Finset.univ \ τ).Nonempty) (v x : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    faceGauge P τ hcomp v (v + a • (x - v)) = a * faceGauge P τ hcomp v x := by
  rw [faceGauge, faceGauge, Finset.mul₀_sup' ha]; congr 1; ext f
  simp only [faceRatio, add_sub_cancel_left, dotProduct_smul, smul_eq_mul, mul_div_assoc]

omit [DecidableEq F] in
private lemma slack_pos_of_notMem {τ : Finset F} {v : Fin n → ℝ} (hvP : v ∈ P.carrier)
    (hvact : P.activeFacets v = τ) {f : F} (hf : f ∉ τ) : 0 < P.bound f - P.normal f ⬝ᵥ v :=
  sub_pos.mpr <| (mem_carrier_iff.mp hvP f).lt_of_ne fun h ↦ hf (hvact ▸ mem_activeFacets_iff.mpr h)

omit [DecidableEq F] in
private lemma mem_faceSet_of_activeFacets_eq {τ : Finset F} {v : Fin n → ℝ}
    (hvP : v ∈ P.carrier) (hvact : P.activeFacets v = τ) : v ∈ P.faceSet τ :=
  (subset_activeFacets_iff_mem_faceSet hvP).mp (by rw [hvact])

section GaugeProps
variable {τ : Finset F} (hcomp : (Finset.univ \ τ).Nonempty) {v x : Fin n → ℝ}
variable (hvP : v ∈ P.carrier) (hvact : P.activeFacets v = τ)
include hvP hvact

private lemma faceGauge_pos_of_ne (hP : P.IsCompactSimpleHPolytope) (hx : x ∈ P.faceSet τ)
    (hne : x ≠ v) : 0 < faceGauge P τ hcomp v x := by
  have hex : ∃ f ∈ Finset.univ \ τ, 0 < P.normal f ⬝ᵥ (x - v) := by
    by_contra! hle
    have hall : ∀ f : F, P.normal f ⬝ᵥ (x - v) ≤ 0 := fun f ↦ by
      by_cases hf : f ∈ τ
      · rw [dotProduct_sub, (mem_faceSet_iff.mp hx).2 f hf,
          (mem_faceSet_iff.mp (mem_faceSet_of_activeFacets_eq hvP hvact)).2 f hf, sub_self]
      · exact hle f (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hP.isBounded
    have hnp : 0 < ‖x - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set t : ℝ := (|R| + ‖v‖ + 1) / ‖x - v‖; have ht : 0 < t := by positivity
    have hbd : ‖v + t • (x - v)‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_carrier_iff.mpr fun f ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith [mem_carrier_iff.mp hvP f, mul_nonpos_of_nonneg_of_nonpos ht.le (hall f)])
    have htri : ‖t • (x - v)‖ ≤ ‖v + t • (x - v)‖ + ‖v‖ := by
      simpa [add_sub_cancel_left] using norm_sub_le (v + t • (x - v)) v
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ hnp.ne'] at htri
    linarith [le_abs_self R]
  obtain ⟨f, hf, hfpos⟩ := hex
  exact (div_pos hfpos (slack_pos_of_notMem hvP hvact (Finset.mem_sdiff.mp hf).2)).trans_le
    (Finset.le_sup' (faceRatio P v x) hf)

private lemma faceGauge_le_one (hx : x ∈ P.faceSet τ) : faceGauge P τ hcomp v x ≤ 1 :=
  Finset.sup'_le hcomp _ fun f hf ↦ by
    rw [faceRatio, div_le_one (slack_pos_of_notMem hvP hvact (Finset.mem_sdiff.mp hf).2),
      dotProduct_sub]; linarith [mem_carrier_iff.mp (mem_faceSet_iff.mp hx).1 f]

private lemma faceGauge_eq_one_iff (hx : x ∈ P.faceSet τ) :
    faceGauge P τ hcomp v x = 1 ↔ x ∈ faceBoundary P τ := by
  refine ⟨fun heq ↦ ?_, fun ⟨_, f, hfnot, hfeq⟩ ↦
    le_antisymm (faceGauge_le_one hcomp hvP hvact hx) ?_⟩
  · obtain ⟨f, hf, hfeq⟩ := Finset.exists_mem_eq_sup' hcomp (faceRatio P v x)
    have hfnot : f ∉ τ := (Finset.mem_sdiff.mp hf).2; have hq1 := hfeq.symm.trans heq
    rw [faceRatio, div_eq_one_iff_eq (slack_pos_of_notMem hvP hvact hfnot).ne',
      dotProduct_sub] at hq1; exact ⟨hx, f, hfnot, by linarith⟩
  · rw [← show faceRatio P v x f = 1 by
      rw [faceRatio, dotProduct_sub, hfeq, div_self (slack_pos_of_notMem hvP hvact hfnot).ne']]
    exact Finset.le_sup' (faceRatio P v x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfnot⟩)

private lemma radialProj_mem_faceBoundary (hP : P.IsCompactSimpleHPolytope)
    (hx : x ∈ P.faceSet τ) (hne : x ≠ v) :
    v + (faceGauge P τ hcomp v x)⁻¹ • (x - v) ∈ faceBoundary P τ := by
  set ρ := faceGauge P τ hcomp v x
  have hρpos : 0 < ρ := faceGauge_pos_of_ne hcomp hvP hvact hP hx hne
  have heq_τ : ∀ f ∈ τ, P.normal f ⬝ᵥ (v + ρ⁻¹ • (x - v)) = P.bound f := fun f hf ↦ by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_sub,
      (mem_faceSet_iff.mp hx).2 f hf, mem_activeFacets_iff.mp (hvact.symm ▸ hf)]; ring
  have hmem : v + ρ⁻¹ • (x - v) ∈ P.faceSet τ := mem_faceSet_iff.mpr
    ⟨mem_carrier_iff.mpr fun f ↦ by
      by_cases hfτ : f ∈ τ
      · exact (heq_τ f hfτ).le
      · have hle : faceRatio P v x f ≤ ρ :=
          Finset.le_sup' (faceRatio P v x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfτ⟩)
        rw [faceRatio, div_le_iff₀ (slack_pos_of_notMem hvP hvact hfτ)] at hle
        have h1 := (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hρpos.le)).trans_eq
          (by rw [← mul_assoc, inv_mul_cancel₀ hρpos.ne', one_mul])
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith, heq_τ⟩
  exact (faceGauge_eq_one_iff hcomp hvP hvact hmem).mp <| by
    rw [faceGauge_add_smul P τ hcomp v x (inv_nonneg.mpr hρpos.le), inv_mul_cancel₀ hρpos.ne']

end GaugeProps
omit [Fintype F] [DecidableEq F] in
private lemma radialComb_mem_faceSet {τ : Finset F} {v y : Fin n → ℝ} (hv : v ∈ P.faceSet τ)
    (hy : y ∈ P.faceSet τ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    v + t • (y - v) ∈ P.faceSet τ := by
  rw [show v + t • (y - v) = (1 - t) • v + t • y by ext i; simp; ring]
  exact P.convex_faceSet τ hv hy (sub_nonneg.mpr ht1) ht0 (by ring)

omit [DecidableEq F] in
private lemma activeFacets_radialComb_of_lt_one {τ : Finset F} {v y : Fin n → ℝ}
    (hvP : v ∈ P.carrier) (hvact : P.activeFacets v = τ) (hy : y ∈ P.faceSet τ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) : P.activeFacets (v + t • (y - v)) = τ := by
  rw [show v + t • (y - v) = (1 - t) • v + t • y by ext i; simp; ring]
  ext f; rw [mem_activeFacets_iff, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  exact ⟨fun hf ↦ by by_contra hfnot; linarith
      [mul_lt_mul_of_pos_left (sub_pos.mp (slack_pos_of_notMem hvP hvact hfnot)) (sub_pos.mpr ht1),
       mul_le_mul_of_nonneg_left (mem_carrier_iff.mp (mem_faceSet_iff.mp hy).1 f) ht0],
    fun hf ↦ by rw [(mem_faceSet_iff.mp (mem_faceSet_of_activeFacets_eq hvP hvact)).2 f hf,
      (mem_faceSet_iff.mp hy).2 f hf]; ring⟩
end RadialGauge

section RadialExtension
variable {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂] [DecidableEq F₁] [DecidableEq F₂] {n : ℕ}
variable {P : GeomHPolytope F₁ n} {Q : GeomHPolytope F₂ n}

/-- Conical radial extension of a boundary map `faceBoundary P τ₁ → faceBoundary Q τ₂`. -/
private noncomputable def radialExtendFun (hP : P.IsCompactSimpleHPolytope)
    {τ₁ : Finset F₁} {τ₂ : Finset F₂} (hcomp₁ : (Finset.univ \ τ₁).Nonempty)
    {v w : Fin n → ℝ} (hvP : v ∈ P.carrier) (hvact : P.activeFacets v = τ₁)
    (hwQ : w ∈ Q.carrier) (hwact : Q.activeFacets w = τ₂)
    (ψ : faceBoundary P τ₁ → faceBoundary Q τ₂) (x : P.faceSet τ₁) : Q.faceSet τ₂ :=
  if hne : x.val = v then ⟨w, mem_faceSet_of_activeFacets_eq hwQ hwact⟩
  else
    let ρ := faceGauge P τ₁ hcomp₁ v x.val
    let r : faceBoundary P τ₁ :=
      ⟨v + ρ⁻¹ • (x.val - v), radialProj_mem_faceBoundary hcomp₁ hvP hvact hP x.property hne⟩
    ⟨w + ρ • ((ψ r).val - w), radialComb_mem_faceSet (mem_faceSet_of_activeFacets_eq hwQ hwact)
      (ψ r).property.1 (faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.property hne).le
      (faceGauge_le_one hcomp₁ hvP hvact x.property)⟩

section RadialInv
variable (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope)
variable {τ₁ : Finset F₁} {τ₂ : Finset F₂}
variable (hcomp₁ : (Finset.univ \ τ₁).Nonempty) (hcomp₂ : (Finset.univ \ τ₂).Nonempty)
variable {v w : Fin n → ℝ} (hvP : v ∈ P.carrier) (hvact : P.activeFacets v = τ₁)
variable (hwQ : w ∈ Q.carrier) (hwact : Q.activeFacets w = τ₂)
include hP hQ hcomp₁ hcomp₂ hvP hvact hwQ hwact

private lemma radialExtendFun_left_inv (ψ : faceBoundary P τ₁ ≃ₜ faceBoundary Q τ₂)
    (x : P.faceSet τ₁) : radialExtendFun hQ hcomp₂ hwQ hwact hvP hvact ψ.symm
      (radialExtendFun hP hcomp₁ hvP hvact hwQ hwact ψ x) = x := by
  by_cases hne : x.val = v
  · ext i; simp [radialExtendFun, hne]
  · set ρ := faceGauge P τ₁ hcomp₁ v x.val
    have hρpos : 0 < ρ := faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.property hne
    set r : faceBoundary P τ₁ :=
      ⟨v + ρ⁻¹ • (x.val - v), radialProj_mem_faceBoundary hcomp₁ hvP hvact hP x.property hne⟩
    set y := ψ r; set z := radialExtendFun hP hcomp₁ hvP hvact hwQ hwact ψ x
    have hz_val : z.val = w + ρ • (y.val - w) := by simp [z, radialExtendFun, hne, ρ, r, y]
    have hρQ : faceGauge Q τ₂ hcomp₂ w z.val = ρ := by
      rw [hz_val, faceGauge_add_smul Q τ₂ hcomp₂ w y.val hρpos.le,
        (faceGauge_eq_one_iff hcomp₂ hwQ hwact y.property.1).mpr y.property, mul_one]
    have hzne : z.val ≠ w := fun heq ↦ by rw [heq, faceGauge_self] at hρQ; linarith
    have hrQ : w + (faceGauge Q τ₂ hcomp₂ w z.val)⁻¹ • (z.val - w) = y.val := by
      rw [hρQ, hz_val, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul,
        add_sub_cancel]
    ext i; simp only [radialExtendFun, hzne, ↓reduceDIte]
    rw [show (⟨w + (faceGauge Q τ₂ hcomp₂ w z.val)⁻¹ • (z.val - w),
        radialProj_mem_faceBoundary hcomp₂ hwQ hwact hQ z.property hzne⟩ : faceBoundary Q τ₂) =
            y from
      Subtype.ext hrQ, show ψ.symm y = r from ψ.symm_apply_apply r, hρQ]
    simp [r, smul_smul, mul_inv_cancel₀ hρpos.ne']

/-- Conical radial extension of a boundary homeomorphism to `P.faceSet τ₁ ≃ₜ Q.faceSet τ₂`,
agreeing with `ψ` on `faceBoundary P τ₁` and preserving `activeFacets`. -/
private lemma exists_radialExtension_homeomorph (ψ : faceBoundary P τ₁ ≃ₜ faceBoundary Q τ₂)
    (σ : F₁ ≃ F₂) (hτ₂ : τ₂ = τ₁.map σ.toEmbedding)
    (hψact : ∀ y : faceBoundary P τ₁,
      Q.activeFacets (ψ y).val = (P.activeFacets y.val).map σ.toEmbedding) :
    ∃ Φ : P.faceSet τ₁ ≃ₜ Q.faceSet τ₂,
      (∀ x : faceBoundary P τ₁, (Φ ⟨x.val, x.property.1⟩).val = (ψ x).val) ∧
      (∀ x : P.faceSet τ₁, Q.activeFacets (Φ x).val =
          (P.activeFacets x.val).map σ.toEmbedding) := by
  let f := radialExtendFun hP hcomp₁ hvP hvact hwQ hwact ψ
  have hcont : Continuous f := by
    have hρc : Continuous (fun x : P.faceSet τ₁ ↦ faceGauge P τ₁ hcomp₁ v x.val) :=
      (continuous_faceGauge P τ₁ hcomp₁ v).comp continuous_subtypeVal
    rw [continuous_iff_continuousAt]; intro x₀; by_cases hx₀ : x₀.val = v
    · rw [ContinuousAt, tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero,
        show (f x₀).val = w by simp [f, radialExtendFun, hx₀]]
      obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hQ.isBounded
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (by simpa [hx₀, faceGauge_self]
        using (hρc.mul (continuous_const (y := |R₀| + ‖w‖))).tendsto x₀)
      by_cases hne : x.val = v
      · simp [f, radialExtendFun, hne, faceGauge_self]
      · simp only [f, radialExtendFun, hne, ↓reduceDIte, add_sub_cancel_left]
        have hρpos := faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.property hne
        rw [norm_smul, Real.norm_of_nonneg hρpos.le]
        refine mul_le_mul_of_nonneg_left ?_ hρpos.le
        set r : faceBoundary P τ₁ := ⟨v + (faceGauge P τ₁ hcomp₁ v x.val)⁻¹ • (x.val - v),
          radialProj_mem_faceBoundary hcomp₁ hvP hvact hP x.property hne⟩
        have hybd : ‖(ψ r).val‖ ≤ R₀ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ (mem_faceSet_iff.mp
              (ψ r).property.1).1
        linarith [norm_sub_le (ψ r).val w, le_abs_self R₀]
    · let U : Set (P.faceSet τ₁) := Subtype.val ⁻¹' {y | y ≠ v}
      let rMap : U → faceBoundary P τ₁ := fun x ↦
        ⟨v + (faceGauge P τ₁ hcomp₁ v x.val.val)⁻¹ • (x.val.val - v),
          radialProj_mem_faceBoundary hcomp₁ hvP hvact hP x.val.property x.property⟩
      have hr : Continuous rMap := Continuous.subtype_mk (continuous_const.add
        (((hρc.comp continuous_subtypeVal).inv₀ fun x ↦
          (faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.val.property x.property).ne').smul
          ((continuous_subtypeVal.comp continuous_subtypeVal).sub continuous_const))) _
      refine (continuousOn_iff_continuous_domRestrict.mpr ?_).continuousAt
        ((isOpen_ne.preimage continuous_subtypeVal).mem_nhds hx₀)
      rw [show U.domRestrict f = fun x : U ↦
          ⟨w + faceGauge P τ₁ hcomp₁ v x.val.val • ((ψ (rMap x)).val - w),
            radialComb_mem_faceSet (mem_faceSet_of_activeFacets_eq hwQ hwact) (ψ
                (rMap x)).property.1
              (faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.val.property x.property).le
              (faceGauge_le_one hcomp₁ hvP hvact x.val.property)⟩ by
        ext x i; have hne : x.val.val ≠ v :=
            x.property; simp [Set.domRestrict, f, radialExtendFun, hne, rMap]]
      exact Continuous.subtype_mk (continuous_const.add ((hρc.comp continuous_subtypeVal).smul
        ((continuous_subtypeVal.comp (ψ.continuous.comp hr)).sub continuous_const))) _
  let Φ : P.faceSet τ₁ ≃ₜ Q.faceSet τ₂ := @Continuous.homeoOfEquivCompactToT2 _ _ _ _
    (isCompact_iff_compactSpace.mp (hP.isCompact_faceSet _)) _
    ⟨f, radialExtendFun hQ hcomp₂ hwQ hwact hvP hvact ψ.symm,
      radialExtendFun_left_inv hP hQ hcomp₁ hcomp₂ hvP hvact hwQ hwact ψ,
      radialExtendFun_left_inv hQ hP hcomp₂ hcomp₁ hwQ hwact hvP hvact ψ.symm⟩ hcont
  have hbd : ∀ x : faceBoundary P τ₁, (Φ ⟨x.val, x.property.1⟩).val = (ψ x).val := fun x ↦ by
    have hρ1 := (faceGauge_eq_one_iff hcomp₁ hvP hvact x.property.1).mpr x.property
    have hne : x.val ≠ v := fun h ↦ by rw [h, faceGauge_self] at hρ1; norm_num at hρ1
    change (f ⟨x.val, x.property.1⟩).val = (ψ x).val
    simp only [f, radialExtendFun, hne, ↓reduceDIte, hρ1, inv_one, one_smul, add_sub_cancel]
  refine ⟨Φ, hbd, fun x ↦ ?_⟩
  by_cases hb : x.val ∈ faceBoundary P τ₁
  · rw [hbd ⟨x.val, hb⟩, hψact ⟨x.val, hb⟩]
  · have hxact : P.activeFacets x.val = τ₁ := by
      ext g; exact ⟨fun hf ↦ by by_contra h; exact hb ⟨x.property, g, h, mem_activeFacets_iff.mp
          hf⟩,
        fun hf ↦ mem_activeFacets_iff.mpr ((mem_faceSet_iff.mp x.property).2 g hf)⟩
    rw [hxact, ← hτ₂]; change Q.activeFacets (f x).val = τ₂
    by_cases hne : x.val = v
    · simp [f, radialExtendFun, hne, hwact]
    · simp only [f, radialExtendFun, hne, ↓reduceDIte]
      exact activeFacets_radialComb_of_lt_one hwQ hwact (ψ _).property.1
        (faceGauge_pos_of_ne hcomp₁ hvP hvact hP x.property hne).le
        ((faceGauge_le_one hcomp₁ hvP hvact x.property).lt_of_ne fun heq ↦
          hb ((faceGauge_eq_one_iff hcomp₁ hvP hvact x.property).mp heq))

end RadialInv
end RadialExtension

section FaceInduction
variable {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂] {n : ℕ}

private lemma mem_faceSet_insert_iff {F : Type*} [DecidableEq F] {P : GeomHPolytope F n}
    {f : F} {τ : Finset F} {x : Fin n → ℝ} :
    x ∈ P.faceSet (insert f τ) ↔ x ∈ P.faceSet τ ∧ P.normal f ⬝ᵥ x = P.bound f := by
  simp only [mem_faceSet_iff, Finset.mem_insert, forall_eq_or_imp]; tauto

/-- Inductive family of compatible, active-facet-preserving face homeomorphisms up to face
dimension `d` (where `n - τ.card ≤ d`). -/
private def FaceFamily (P : GeomHPolytope F₁ n) (Q : GeomHPolytope F₂ n) (σ : F₁ ≃ F₂)
    (d : ℕ) : Prop :=
  ∃ φ : ∀ τ : Finset F₁, τ ∈ P.geomNerve → n - τ.card ≤ d →
      P.faceSet τ ≃ₜ Q.faceSet (τ.map σ.toEmbedding),
    (∀ τ₁ (h₁ : τ₁ ∈ P.geomNerve) (hd₁ : n - τ₁.card ≤ d)
       τ₂ (h₂ : τ₂ ∈ P.geomNerve) (hd₂ : n - τ₂.card ≤ d)
       (hsub : τ₁ ⊆ τ₂) (x : Fin n → ℝ) (hx₂ : x ∈ P.faceSet τ₂),
       (φ τ₁ h₁ hd₁ ⟨x, P.faceSet_anti hsub hx₂⟩).val = (φ τ₂ h₂ hd₂ ⟨x, hx₂⟩).val) ∧
    (∀ τ (hτ : τ ∈ P.geomNerve) (hd : n - τ.card ≤ d) (x : P.faceSet τ),
       Q.activeFacets (φ τ hτ hd x).val = (P.activeFacets x.val).map σ.toEmbedding)

section IndSteps
variable {P : GeomHPolytope F₁ n} {Q : GeomHPolytope F₂ n}
variable (hP : P.IsCompactSimpleHPolytope) (σ : F₁ ≃ F₂)
variable (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve)
include hP σ hnerve

private lemma faceFamily_zero (hQ : Q.IsCompactSimpleHPolytope) : FaceFamily P Q σ 0 := by
  have hcard : ∀ τ : Finset F₁, τ ∈ P.geomNerve → n - τ.card ≤ 0 → τ.card = n := fun τ hτ hd ↦
    by have := hP.card_le_of_nonempty_faceSet (mem_geomNerve_iff.mp hτ); omega
  let φ : ∀ τ : Finset F₁, τ ∈ P.geomNerve → n - τ.card ≤ 0 →
      P.faceSet τ ≃ₜ Q.faceSet (τ.map σ.toEmbedding) := fun τ hτ hd ↦
    let hc := hcard τ hτ hd; let hP1 := hP.faceSet_eq_singleton (mem_geomNerve_iff.mp hτ) hc
    let hQ1 := hQ.faceSet_eq_singleton (mem_geomNerve_iff.mp ((hnerve τ).mp hτ))
      (by rw [Finset.card_map]; exact hc)
    let v := hP1.choose; let w := hQ1.choose
    have hvEq : P.faceSet τ = {v} := hP1.choose_spec.2.1
    have hwEq : Q.faceSet (τ.map σ.toEmbedding) = {w} := hQ1.choose_spec.2.1
    { toFun := fun _ ↦ ⟨w, hwEq.symm ▸ Set.mem_singleton w⟩
      invFun := fun _ ↦ ⟨v, hvEq.symm ▸ Set.mem_singleton v⟩
      left_inv := fun x ↦ Subtype.ext (Set.mem_singleton_iff.mp (hvEq ▸ x.property)).symm
      right_inv := fun y ↦ Subtype.ext (Set.mem_singleton_iff.mp (hwEq ▸ y.property)).symm
      continuous_toFun := continuous_const, continuous_invFun := continuous_const }
  refine ⟨φ, fun τ₁ h₁ hd₁ τ₂ h₂ _ hsub _ _ ↦ ?_, fun τ hτ hd x ↦ ?_⟩
  · obtain rfl : τ₁ = τ₂ := Finset.eq_of_subset_of_card_le hsub
      ((hP.card_le_of_nonempty_faceSet (mem_geomNerve_iff.mp h₂)).trans (hcard τ₁ h₁ hd₁).symm.le)
    rfl
  · have hc := hcard τ hτ hd; have hP1 := hP.faceSet_eq_singleton (mem_geomNerve_iff.mp hτ) hc
    have hQ1 := hQ.faceSet_eq_singleton (mem_geomNerve_iff.mp ((hnerve τ).mp hτ))
      (by rw [Finset.card_map]; exact hc)
    have hxEq : x.val = hP1.choose := Set.mem_singleton_iff.mp (hP1.choose_spec.2.1 ▸ x.property)
    change Q.activeFacets hQ1.choose = _
    rw [hxEq, hQ1.choose_spec.2.2, hP1.choose_spec.2.2]

/-- Glue compatible codimension-`1` subface homeomorphisms on `faceBoundary P τ`. -/
private lemma glue_boundary_homeomorph [DecidableEq F₁] {d : ℕ}
    (φ : ∀ τ' : Finset F₁, τ' ∈ P.geomNerve → n - τ'.card ≤ d →
      P.faceSet τ' ≃ₜ Q.faceSet (τ'.map σ.toEmbedding))
    (hcompat : ∀ τ₁ (h₁ : τ₁ ∈ P.geomNerve) (hd₁ : n - τ₁.card ≤ d)
       τ₂ (h₂ : τ₂ ∈ P.geomNerve) (hd₂ : n - τ₂.card ≤ d)
       (hsub : τ₁ ⊆ τ₂) (x : Fin n → ℝ) (hx₂ : x ∈ P.faceSet τ₂),
       (φ τ₁ h₁ hd₁ ⟨x, P.faceSet_anti hsub hx₂⟩).val = (φ τ₂ h₂ hd₂ ⟨x, hx₂⟩).val)
    (hact : ∀ τ' (hτ' : τ' ∈ P.geomNerve) (hd' : n - τ'.card ≤ d) (x : P.faceSet τ'),
       Q.activeFacets (φ τ' hτ' hd' x).val = (P.activeFacets x.val).map σ.toEmbedding)
    {τ : Finset F₁} (hdim : n - τ.card = d + 1) :
    ∃ ψ : faceBoundary P τ ≃ₜ faceBoundary Q (τ.map σ.toEmbedding),
      (∀ (f : F₁) (hf : f ∉ τ) (hins : insert f τ ∈ P.geomNerve) (x : faceBoundary P τ)
         (hx : x.val ∈ P.faceSet (insert f τ)), (ψ x).val =
           (φ (insert f τ) hins (by rw [Finset.card_insert_of_notMem hf]; omega) ⟨x.val, hx⟩).val) ∧
      (∀ x : faceBoundary P τ,
         Q.activeFacets (ψ x).val = (P.activeFacets x.val).map σ.toEmbedding) := by
  classical
  let I : Finset F₁ := Finset.univ.filter fun f ↦ f ∉ τ ∧ insert f τ ∈ P.geomNerve
  have hIn : ∀ {f}, f ∈ I → f ∉ τ := fun hf ↦ (Finset.mem_filter.mp hf).2.1
  have hIm : ∀ {f}, f ∈ I → insert f τ ∈ P.geomNerve := fun hf ↦ (Finset.mem_filter.mp hf).2.2
  have hIl : ∀ {f}, f ∈ I → n - (insert f τ).card ≤ d := fun hf ↦ by
    rw [Finset.card_insert_of_notMem (hIn hf)]; omega
  let φf (f : F₁) (hf : f ∈ I) := φ (insert f τ) (hIm hf) (hIl hf)
  have hov : ∀ f₁ (hf₁ : f₁ ∈ I) f₂ (hf₂ : f₂ ∈ I) x (hx₁ : x ∈ P.faceSet (insert f₁ τ))
      (hx₂ : x ∈ P.faceSet (insert f₂ τ)), (φf f₁ hf₁ ⟨x, hx₁⟩).val = (φf f₂ hf₂ ⟨x, hx₂⟩).val :=
    fun f₁ hf₁ f₂ hf₂ x hx₁ hx₂ ↦ by
      have hx₁₂ : x ∈ P.faceSet (insert f₁ (insert f₂ τ)) :=
        mem_faceSet_insert_iff.mpr ⟨hx₂, (mem_faceSet_insert_iff.mp hx₁).2⟩
      have hsub₁ := Finset.insert_subset_insert f₁ (Finset.subset_insert f₂ τ)
      have hd₁₂ : n - (insert f₁ (insert f₂ τ)).card ≤ d := by
        have := Finset.card_le_card hsub₁; have := hIl hf₁; omega
      exact (hcompat _ (hIm hf₁) (hIl hf₁) _ (mem_geomNerve_iff.mpr ⟨x, hx₁₂⟩) hd₁₂ hsub₁ x hx₁₂
        ).trans (hcompat _ (hIm hf₂) (hIl hf₂) _ (mem_geomNerve_iff.mpr ⟨x, hx₁₂⟩) hd₁₂
          (Finset.subset_insert f₁ _) x hx₁₂).symm
  have hPcov : ∀ x : faceBoundary P τ, ∃ f ∈ I, x.val ∈ P.faceSet (insert f τ) := fun x ↦ by
    obtain ⟨hxτ, f, hfnot, hfeq⟩ := x.property; have hxf := mem_faceSet_insert_iff.mpr ⟨hxτ, hfeq⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfnot, mem_geomNerve_iff.mpr ⟨x.val, hxf⟩⟩,
      hxf⟩
  have hto : ∀ f (hf : f ∈ I) x (hx : x ∈ P.faceSet (insert f τ)),
      (φf f hf ⟨x, hx⟩).val ∈ faceBoundary Q (τ.map σ.toEmbedding) := fun f hf x hx ↦
    ⟨Q.faceSet_anti (Finset.map_subset_map.mpr (Finset.subset_insert f τ))
        (φf f hf ⟨x, hx⟩).property,
      σ f, fun h ↦ let ⟨a, ha, hae⟩ := Finset.mem_map.mp h; hIn hf (σ.injective hae ▸ ha),
      (mem_faceSet_iff.mp (φf f hf ⟨x, hx⟩).property).2 (σ f)
        (Finset.mem_map.mpr ⟨f, Finset.mem_insert_self f τ, rfl⟩)⟩
  let ψ_to : faceBoundary P τ → faceBoundary Q (τ.map σ.toEmbedding) := fun x ↦
    ⟨(φf (hPcov x).choose (hPcov x).choose_spec.1 ⟨x.val, (hPcov x).choose_spec.2⟩).val,
      hto _ (hPcov x).choose_spec.1 x.val (hPcov x).choose_spec.2⟩
  have hψ_eq : ∀ f (hf : f ∈ I) (x : faceBoundary P τ) (hx : x.val ∈ P.faceSet (insert f τ)),
      (ψ_to x).val = (φf f hf ⟨x.val, hx⟩).val := fun f hf x hx ↦
    hov _ (hPcov x).choose_spec.1 f hf x.val (hPcov x).choose_spec.2 hx
  have hψ_act : ∀ x : faceBoundary P τ,
      Q.activeFacets (ψ_to x).val = (P.activeFacets x.val).map σ.toEmbedding := fun x ↦ by
    obtain ⟨f, hf, hxf⟩ := hPcov x
    rw [hψ_eq f hf x hxf]; exact hact (insert f τ) (hIm hf) (hIl hf) ⟨x.val, hxf⟩
  let A : I → Set (faceBoundary P τ) := fun f ↦ {x | x.val ∈ P.faceSet (insert f.val τ)}
  have hψ_cont : Continuous ψ_to := (locallyFinite_of_finite A).continuous
    (Set.eq_univ_of_forall fun x ↦ let ⟨f, hf, hxf⟩ := hPcov x; Set.mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩)
    (fun f ↦ (P.isClosed_faceSet (insert f.val τ)).preimage continuous_subtypeVal) fun f ↦ by
      rw [continuousOn_iff_continuous_domRestrict, show (A f).domRestrict ψ_to = fun x : A f ↦
        ⟨(φf f.val f.property ⟨x.val.val, x.property⟩).val, hto f.val f.property x.val.val
            x.property⟩ by
        ext x i; exact congr_fun (hψ_eq f.val f.property x.val x.property) i]
      exact Continuous.subtype_mk (continuous_subtypeVal.comp ((φf f.val f.property).continuous.comp
        (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _))) _
  have hψ_bij : Function.Bijective ψ_to := ⟨fun x₁ x₂ hEq ↦ by
      obtain ⟨f₁, hf₁, hx₁⟩ := hPcov x₁; obtain ⟨f₂, hf₂, hx₂⟩ := hPcov x₂
      have hact_eq := Finset.map_injective σ.toEmbedding ((hψ_act x₁).symm.trans (hEq ▸ hψ_act x₂))
      have hx₁_f₂ : x₁.val ∈ P.faceSet (insert f₂ τ) := mem_faceSet_insert_iff.mpr
        ⟨(mem_faceSet_insert_iff.mp hx₁).1, mem_activeFacets_iff.mp (hact_eq ▸
          mem_activeFacets_iff.mpr (mem_faceSet_insert_iff.mp hx₂).2)⟩
      have hval : (φf f₂ hf₂ ⟨x₁.val, hx₁_f₂⟩).val = (φf f₂ hf₂ ⟨x₂.val, hx₂⟩).val := by
        rw [← hψ_eq f₂ hf₂ x₁ hx₁_f₂, hEq, hψ_eq f₂ hf₂ x₂ hx₂]
      exact Subtype.ext (congrArg (Subtype.val : P.faceSet (insert f₂ τ) → _)
        ((φf f₂ hf₂).injective (Subtype.ext hval))),
    fun y ↦ by
      obtain ⟨hyτ, g, hgnot, hgeq⟩ := y.property; set f := σ.symm g
      have hfnot : f ∉ τ := fun hf ↦ hgnot (Finset.mem_map.mpr ⟨f, hf, σ.apply_symm_apply g⟩)
      have hyf : y.val ∈ Q.faceSet ((insert f τ).map σ.toEmbedding) := by
        rw [show (insert f τ).map σ.toEmbedding = insert g (τ.map σ.toEmbedding) by ext a; simp [f]]
        exact mem_faceSet_insert_iff.mpr ⟨hyτ, hgeq⟩
      have hfI : f ∈ I := Finset.mem_filter.mpr
        ⟨Finset.mem_univ f, hfnot, (hnerve (insert f τ)).mpr (mem_geomNerve_iff.mpr ⟨y.val, hyf⟩)⟩
      set x := (φf f hfI).symm ⟨y.val, hyf⟩
      have hxb : x.val ∈ faceBoundary P τ :=
        ⟨(mem_faceSet_insert_iff.mp x.property).1, f, hfnot,
            (mem_faceSet_insert_iff.mp x.property).2⟩
      exact ⟨⟨x.val, hxb⟩, Subtype.ext <| by rw [hψ_eq f hfI ⟨x.val, hxb⟩ x.property]; simp [x]⟩⟩
  have hcomp : CompactSpace (faceBoundary P τ) := isCompact_iff_compactSpace.mp <| by
    rw [show faceBoundary P τ = ⋃ f ∈ I, P.faceSet (insert f τ) by
      ext x; simp only [Set.mem_iUnion, exists_prop]
      exact ⟨fun hx ↦ hPcov ⟨x, hx⟩, fun ⟨f, hf, hxf⟩ ↦
        ⟨(mem_faceSet_insert_iff.mp hxf).1, f, hIn hf, (mem_faceSet_insert_iff.mp hxf).2⟩⟩]
    exact I.finite_toSet.isCompact_biUnion fun f _ ↦ hP.isCompact_faceSet (insert f τ)
  exact ⟨@Continuous.homeoOfEquivCompactToT2 _ _ _ _ hcomp _ (Equiv.ofBijective ψ_to hψ_bij)
      hψ_cont, fun f hf hins ↦ hψ_eq f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf, hins⟩),
    hψ_act⟩

private lemma faceFamily_succ (hQ : Q.IsCompactSimpleHPolytope) {d : ℕ} (ih : FaceFamily P Q σ d) :
    FaceFamily P Q σ (d + 1) := by
  classical
  obtain ⟨φ, hcompat, hact⟩ := ih
  have hex : ∀ (τ : Finset F₁) (_ : τ ∈ P.geomNerve) (hdim : n - τ.card = d + 1),
      ∃ Φ : P.faceSet τ ≃ₜ Q.faceSet (τ.map σ.toEmbedding),
        (∀ (f : F₁) (hf : f ∉ τ) (hins : insert f τ ∈ P.geomNerve) (x : Fin n → ℝ)
           (hx : x ∈ P.faceSet (insert f τ)),
           (Φ ⟨x, P.faceSet_anti (Finset.subset_insert f τ) hx⟩).val =
             (φ (insert f τ) hins (by rw [Finset.card_insert_of_notMem hf]; omega) ⟨x, hx⟩).val) ∧
        (∀ x : P.faceSet τ, Q.activeFacets (Φ x).val = (P.activeFacets x.val).map σ.toEmbedding) :=
    fun τ hτ hdim ↦ by
      obtain ⟨v, hvP, hvact⟩ := hP.exists_activeFacets_eq (mem_geomNerve_iff.mp hτ)
      obtain ⟨w, hwQ, hwact⟩ := hQ.exists_activeFacets_eq (mem_geomNerve_iff.mp ((hnerve τ).mp hτ))
      obtain ⟨ψ, hψ_eq, hψ_act⟩ := glue_boundary_homeomorph hP σ hnerve φ hcompat hact hdim
      obtain ⟨Φ, hΦbd, hΦact⟩ := exists_radialExtension_homeomorph hP hQ
        (compl_nonempty_of_card_lt hP (mem_geomNerve_iff.mp hτ) (by omega))
        (compl_nonempty_of_card_lt hQ (mem_geomNerve_iff.mp ((hnerve τ).mp hτ))
          (by rw [Finset.card_map]; omega)) hvP hvact hwQ hwact ψ σ rfl hψ_act
      exact ⟨Φ, fun f hf hins x hx ↦ by
        have hxb : x ∈ faceBoundary P τ :=
          ⟨(mem_faceSet_insert_iff.mp hx).1, f, hf, (mem_faceSet_insert_iff.mp hx).2⟩
        rw [hΦbd ⟨x, hxb⟩]; exact hψ_eq f hf hins ⟨x, hxb⟩ hx, hΦact⟩
  let φ' (τ : Finset F₁) (hτ : τ ∈ P.geomNerve) (hd : n - τ.card ≤ d + 1) :=
    if hle : n - τ.card ≤ d then φ τ hτ hle else (hex τ hτ (by omega)).choose
  refine ⟨φ', fun τ₁ h₁ hd₁ τ₂ h₂ hd₂ hsub x hx₂ ↦ ?_, fun τ hτ hd x ↦ ?_⟩
  · by_cases hle₁ : n - τ₁.card ≤ d
    · have hle₂ : n - τ₂.card ≤ d := by have := Finset.card_le_card hsub; omega
      simp only [φ', hle₁, hle₂, ↓reduceDIte]; exact hcompat τ₁ h₁ hle₁ τ₂ h₂ hle₂ hsub x hx₂
    · by_cases heq : τ₁ = τ₂
      · subst heq; rfl
      · obtain ⟨f, hf₂, hf₁⟩ := Finset.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
        have hsub' : insert f τ₁ ⊆ τ₂ := Finset.insert_subset hf₂ hsub
        have hx' : x ∈ P.faceSet (insert f τ₁) := P.faceSet_anti hsub' hx₂
        have hle' : n - (insert f τ₁).card ≤ d := by rw [Finset.card_insert_of_notMem hf₁]; omega
        have hle₂ : n - τ₂.card ≤ d := by have := Finset.card_le_card hsub'; omega
        simp only [φ', hle₁, hle₂, ↓reduceDIte]
        exact ((hex τ₁ h₁ (by omega)).choose_spec.1 f hf₁ (mem_geomNerve_iff.mpr ⟨x, hx'⟩) x hx'
          ).trans (hcompat _ (mem_geomNerve_iff.mpr ⟨x, hx'⟩) hle' τ₂ h₂ hle₂ hsub' x hx₂)
  · by_cases hle : n - τ.card ≤ d <;> simp only [φ', hle, ↓reduceDIte]
    · exact hact τ hτ hle x
    · exact (hex τ hτ (by omega)).choose_spec.2 x

end IndSteps

/-- **Facet-preserving homeomorphism of combinatorially equivalent compact simple $H$-polytopes**:
if `P` and `Q` are compact simple $H$-polytopes in $\mathbb{R}^n$ whose geometric facet nerves
correspond under a facet bijection `σ : F₁ ≃ F₂`, then there exists a homeomorphism
`φ : P.carrier ≃ₜ Q.carrier` sending each facet `P.facet f` onto `Q.facet (σ f)`. -/
theorem exists_facetPreserving_homeomorph_of_geomNerve_equiv
    {P : GeomHPolytope F₁ n} {Q : GeomHPolytope F₂ n}
    (hP : P.IsCompactSimpleHPolytope) (hQ : Q.IsCompactSimpleHPolytope) (σ : F₁ ≃ F₂)
    (hnerve : ∀ s : Finset F₁, s ∈ P.geomNerve ↔ s.map σ.toEmbedding ∈ Q.geomNerve) :
    ∃ φ : P.carrier ≃ₜ Q.carrier,
      ∀ (f : F₁) (x : P.carrier), x.val ∈ P.facet f ↔ (φ x).val ∈ Q.facet (σ f) := by
  obtain ⟨φ, _, hact⟩ := Nat.rec (motive := FaceFamily P Q σ)
    (faceFamily_zero hP σ hnerve hQ) (fun _ ih ↦ faceFamily_succ hP σ hnerve hQ ih) n
  have h0P : (∅ : Finset F₁) ∈ P.geomNerve := by
    rw [mem_geomNerve_iff, faceSet_empty]; exact hP.nonempty
  let eP : P.carrier ≃ₜ P.faceSet ∅ := Homeomorph.setCongr P.faceSet_empty.symm
  let Φ : P.carrier ≃ₜ Q.carrier := (eP.trans (φ ∅ h0P (by simp))).trans
    (Homeomorph.setCongr (by rw [Finset.map_empty, Q.faceSet_empty]))
  refine ⟨Φ, fun f x ↦ ?_⟩
  rw [mem_facet_iff, mem_facet_iff]
  simp only [x.property, (Φ x).property, true_and, ← mem_activeFacets_iff,
    show Q.activeFacets (Φ x).val = (P.activeFacets x.val).map σ.toEmbedding from
      hact ∅ h0P (by simp) (eP x), Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨a, ha, hae⟩ ↦ σ.injective hae ▸ ha⟩

end FaceInduction

/-! ### 4. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- Non-vacuity witness: `(stdSimplex 1).carrier` is nontrivial (`0 ≠ fun _ ↦ 1`). -/
theorem nontrivial_stdSimplex_one_carrier : Nontrivial (stdSimplex 1).carrier :=
  ⟨⟨0, mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩,
   ⟨fun _ ↦ 1, mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩⟩, fun h ↦ by
     have h0 := congr_fun (congrArg Subtype.val h) 0; simp at h0⟩

/-- Non-vacuity witness: `(prodSimplex ![1, 2]).carrier` is nontrivial. -/
theorem nontrivial_prodSimplex_one_two_carrier : Nontrivial (prodSimplex ![1, 2]).carrier := by
  let x₁ : Fin (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) → ℝ :=
    (prodSimplexCoord ![1, 2]).symm fun i ↦ if i = 0 then (fun _ ↦ 1) else 0
  have hx₁ : x₁ ∈ (prodSimplex ![1, 2]).carrier := mem_prodSimplex_carrier_iff.mpr fun i ↦ by
    simp only [x₁, Homeomorph.apply_symm_apply]; split_ifs with hi
    · subst hi; exact mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ by simp, by simp; rfl⟩
    · exact mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩
  refine ⟨⟨0, mem_prodSimplex_carrier_iff.mpr fun _ ↦
      mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩, ⟨x₁, hx₁⟩, fun h ↦ ?_⟩
  have hval : (0 : Fin (∑ i : Fin 2, (![1, 2] : Fin 2 → ℕ) i) → ℝ) = x₁ := congrArg Subtype.val h
  have h0 := congr_fun (congr_fun (congrArg (prodSimplexCoord ![1, 2]) hval) 0)
    (⟨0, by decide⟩ : Fin ((![1, 2] : Fin 2 → ℕ) 0))
  rw [prodSimplexCoord_apply, Pi.zero_apply] at h0; simp [x₁] at h0

/-- Positive witness: `stdSimplex 2` and `(stdSimplex 2).rescale (fun _ ↦ 2)` admit a
facet-preserving homeomorphism via `exists_facetPreserving_homeomorph_of_geomNerve_equiv`. -/
theorem exists_facetPreserving_homeomorph_stdSimplex_two_rescale :
    ∃ φ : (stdSimplex 2).carrier ≃ₜ ((stdSimplex 2).rescale (fun _ ↦ 2)).carrier,
      ∀ (f : Fin 3) (x : (stdSimplex 2).carrier), x.val ∈ (stdSimplex 2).facet f ↔
        (φ x).val ∈ ((stdSimplex 2).rescale (fun _ ↦ 2)).facet f :=
  have hlam : ∀ _ : Fin 3, (0 : ℝ) < 2 := fun _ ↦ by norm_num
  have hP := isCompactSimpleHPolytope_stdSimplex 2 (by omega)
  exists_facetPreserving_homeomorph_of_geomNerve_equiv hP (hP.rescale hlam)
    (Equiv.refl (Fin 3)) fun s ↦ by simp [mem_geomNerve_iff, rescale_faceSet_eq hlam]

/-- Sharpness witness: `stdSimplex 0` is not a compact simple $H$-polytope (its unique facet
`0 : Fin 1` has outer normal `0` and bound `1`, violating irredundancy). -/
theorem not_isCompactSimpleHPolytope_stdSimplex_zero :
    ¬ (stdSimplex 0).IsCompactSimpleHPolytope := fun h ↦ by
  obtain ⟨x, _, hact⟩ := h.irredundant 0
  have h0 : (0 : Fin 1) ∈ (stdSimplex 0).activeFacets x := hact ▸ Finset.mem_singleton_self 0
  rw [mem_activeFacets_iff, show (0 : Fin 1) = Fin.last 0 from rfl, stdSimplex_dot_last,
    stdSimplex_bound_last] at h0; simp at h0

/-- Negative witness on `[Nontrivial]` `prodSimplex ![1, 1]` (the square): a facet bijection `σ`
swapping an adjacent intersecting pair with an opposite disjoint pair violates `hnerve` and admits
no facet-preserving homeomorphism. -/
theorem exists_not_facetPreserving_homeomorph_prodSimplex_one_one :
    ∃ σ : (Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i + 1)) ≃
        (Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i + 1)),
      ¬ ∃ φ : (prodSimplex ![1, 1]).carrier ≃ₜ (prodSimplex ![1, 1]).carrier,
        ∀ f (x : (prodSimplex ![1, 1]).carrier), x.val ∈ (prodSimplex ![1, 1]).facet f ↔
          (φ x).val ∈ (prodSimplex ![1, 1]).facet (σ f) := by
  let f₀ : Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i + 1) := ⟨0, 0⟩
  let f₁ : Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i + 1) := ⟨0, 1⟩
  let f₂ : Σ i : Fin 2, Fin ((![1, 1] : Fin 2 → ℕ) i + 1) := ⟨1, 0⟩
  refine ⟨Equiv.swap f₁ f₂, ?_⟩; rintro ⟨φ, hφ⟩
  let z : (prodSimplex ![1, 1]).carrier := ⟨0, mem_prodSimplex_carrier_iff.mpr fun _ ↦
    mem_stdSimplex_carrier_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩
  have hzf₀ : z.val ∈ (prodSimplex ![1, 1]).facet f₀ :=
    (prodSimplexCarrierHomeomorph_mem_facet_iff ![1, 1] z 0 (0 : Fin 1).castSucc).mpr
      (mem_stdSimplex_facet_castSucc_iff.mpr ⟨(prodSimplexCarrierHomeomorph ![1, 1] z 0).property,
          rfl⟩)
  have hzf₂ : z.val ∈ (prodSimplex ![1, 1]).facet f₂ :=
    (prodSimplexCarrierHomeomorph_mem_facet_iff ![1, 1] z 1 (0 : Fin 1).castSucc).mpr
      (mem_stdSimplex_facet_castSucc_iff.mpr ⟨(prodSimplexCarrierHomeomorph ![1, 1] z 1).property,
          rfl⟩)
  have hfix : Equiv.swap f₁ f₂ f₀ = f₀ := by apply Equiv.swap_apply_of_ne_of_ne <;> decide
  have hyf₀ : (φ z).val ∈ (prodSimplex ![1, 1]).facet f₀ := by simpa [hfix] using (hφ f₀ z).mp hzf₀
  have hyf₁ : (φ z).val ∈ (prodSimplex ![1, 1]).facet f₁ := by simpa using (hφ f₂ z).mp hzf₂
  have h0 := (mem_stdSimplex_facet_castSucc_iff.mp <|
    (prodSimplexCarrierHomeomorph_mem_facet_iff ![1, 1] (φ z) 0 (0 : Fin 1).castSucc).mp hyf₀).2
  have h1 := (mem_stdSimplex_facet_last_iff.mp <|
    (prodSimplexCarrierHomeomorph_mem_facet_iff ![1, 1] (φ z) 0 (Fin.last 1)).mp hyf₁).2
  rw [prodSimplexCarrierHomeomorph_apply] at h0 h1
  have hsum : ∑ j : Fin ((![1, 1] : Fin 2 → ℕ) 0), prodSimplexCoord ![1, 1] (φ z).val 0 j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by fin_cases j; exact h0
  linarith

end Witnesses
end GeomHPolytope
