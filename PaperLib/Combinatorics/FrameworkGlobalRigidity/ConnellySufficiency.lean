module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity

import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Algebraic Sufficiency Machinery for Connelly's Generic Global Rigidity Theorem

Under standard Lean axioms, algebraic and combinatorial ingredients for Connelly's generic
stress-matrix sufficiency
theorem (`EuclideanGeometry.connelly_isGloballyRigid_of_stressMatrix_rank`), following the
Gortler--Healy--Thurston (2010, §4) derivation-extension approach:

1. **Minimum degree lower bound** (`EuclideanGeometry.minDegree_ge_of_stressMatrix_rank`):
   a generic framework $(G, p)$ in $\mathbb{R}^d$ on $|V| \ge d + 2$ vertices admitting an
   equilibrium stress $\omega$ with $\mathrm{rank}(\Omega(\omega)) + d + 1 = |V|$ satisfies
   $\delta(G) \ge d + 1$.
2. **Generic rigid edge directions** (`EuclideanGeometry.hasRigidEdgeDirections_of_minDegree_ge`):
   for $d \ge 1$, every nonempty finite graph with $\delta(G) \ge d + 1$ has rigid edge directions
   (`HasRigidEdgeDirections`) at every generic configuration $p \colon V \to \mathbb{R}^d$, proved
   by induction on $d$ and symbolic conic-matrix specialization.
3. **Algebraic equilibrium-stress transfer**
   (`EuclideanGeometry.isEquilibriumStress_of_areFrameworkEquivalent_of_isGenericConfig`):
   if $p \colon V \to \mathbb{R}^d$ is generic and $q \colon V \to \mathbb{R}^d$ is $G$-equivalent
   to $p$, then extending coordinate partial derivations on $\mathbb{Q}(p)$ to $\mathbb{Q}(p, q)$
   yields $\mathrm{im}(R_{G, p}) = \mathrm{im}(R_{G, q})$ and hence transfers every equilibrium
   stress $\omega$ of $(G, p)$ to an equilibrium stress of $(G, q)$.

## Main declarations

* `EuclideanGeometry.minDegree_ge_of_stressMatrix_rank`
* `EuclideanGeometry.hasRigidEdgeDirections_of_minDegree_ge`
* `EuclideanGeometry.isEquilibriumStress_of_areFrameworkEquivalent_of_isGenericConfig`
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

/-! ### Section 1: Minimum Degree Lower Bound from Maximal-Rank Equilibrium Stress -/

section MinDegree

/-- If a generic framework $(G, p)$ in $\mathbb{R}^d$ on $|V| \ge d + 2$ vertices admits an
equilibrium stress $\omega$ of maximal stress-matrix rank $|V| - (d + 1)$, then every vertex has
degree at least $d + 1$. -/
theorem minDegree_ge_of_stressMatrix_rank {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → EuclideanSpace ℝ (Fin d)}
    (hV : d + 2 ≤ Fintype.card V) (hp : IsGenericConfig p) {ω : V → V → ℝ}
    (hω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank + d + 1 = Fintype.card V) (v : V) :
    d + 1 ≤ G.degree v := by
  by_contra hlt
  have hdeg : (G.neighborFinset v).card ≤ d := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
    omega
  let s : Finset V := insert v (G.neighborFinset v)
  have hv_not_mem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hs_card : s.card ≤ d + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_mem]
    omega
  have hind : AffineIndependent ℝ (fun i : s ↦ p i.val) := hp.inGeneralPosition s hs_card
  let v₀ : s := ⟨v, Finset.mem_insert_self v (G.neighborFinset v)⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ (fun i : s ↦ p i.val) v₀).mp hind
  have hsum_zero : ∑ w : {i : s // i ≠ v₀}, ω v w.val.val • (p w.val.val - p v) = 0 := by
    have hbal := hω.sum_smul_sub_eq_zero v
    have hneg : ∑ j : V, ω v j • (p j - p v) = 0 := by
      have : ∑ j : V, ω v j • (p j - p v) = -(∑ j : V, ω v j • (p v - p j)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
      rw [this, hbal, neg_zero]
    have hfilt : ∑ j : V, ω v j • (p j - p v) =
        ∑ j ∈ G.neighborFinset v, ω v j • (p j - p v) := by
      rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
      intro j _ hj
      have hnotadj : ¬ G.Adj v j := by simpa [SimpleGraph.mem_neighborFinset] using hj
      rw [hω.isFrameworkStress.eq_zero_of_not_adj hnotadj, zero_smul]
    rw [hfilt] at hneg
    let e : {i : s // i ≠ v₀} ≃ G.neighborFinset v :=
      { toFun := fun w ↦ ⟨w.val.val, by
          rcases Finset.mem_insert.mp w.val.property with heq | hmem
          · exact (w.property (Subtype.ext heq)).elim
          · exact hmem⟩
        invFun := fun w ↦ ⟨⟨w.val, Finset.mem_insert_of_mem w.property⟩, fun h ↦
          hv_not_mem (by
            have hval : w.val = v := congrArg Subtype.val h
            simpa [hval] using w.property)⟩
        left_inv := fun w ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun w ↦ Subtype.ext rfl }
    have hsum_eq : ∑ w : {i : s // i ≠ v₀}, ω v w.val.val • (p w.val.val - p v) =
        ∑ j ∈ G.neighborFinset v, ω v j • (p j - p v) := by
      rw [← Finset.sum_coe_sort (G.neighborFinset v)]
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum_eq, hneg]
  have hω_row : ∀ j : V, ω v j = 0 := fun j ↦ by
    by_cases hadj : G.Adj v j
    · have hj_mem : j ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v j).mpr hadj
      have hne : (⟨j, Finset.mem_insert_of_mem hj_mem⟩ : s) ≠ v₀ := fun h ↦
        hadj.ne (congrArg Subtype.val h).symm
      exact Fintype.linearIndependent_iff.mp hli (fun w ↦ ω v w.val.val) hsum_zero
        ⟨⟨j, Finset.mem_insert_of_mem hj_mem⟩, hne⟩
    · exact hω.isFrameworkStress.eq_zero_of_not_adj hadj
  have hω_col : ∀ i : V, ω i v = 0 := fun i ↦ (hω.isFrameworkStress.symm i v).trans (hω_row i)
  let ev : V → ℝ := Pi.single v (1 : ℝ)
  have hev_ker : ev ∈ LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    simp only [Matrix.mulVec, dotProduct, ev, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    by_cases hiv : i = v
    · subst hiv
      rw [stressMatrix_apply_diag]
      exact Finset.sum_eq_zero fun k _ ↦ hω_row k
    · rw [stressMatrix_apply_of_ne ω hiv, hω_col i, neg_zero]
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := hp.affineSpan_eq_top (by omega)
  have hker_eq := ker_stressMatrix_eq_range_stressAffineEvalMap hspan hω (by omega)
  rw [hker_eq] at hev_ker
  obtain ⟨⟨ℓ, c⟩, hφ⟩ := hev_ker
  let p' : {u : V // u ≠ v} → EuclideanSpace ℝ (Fin d) := fun u ↦ p u.val
  have hp' : IsGenericConfig p' := hp.comp_injective Subtype.val_injective
  have hcard_eq1 : Fintype.card {u : V // u = v} = 1 := Fintype.card_unique
  have hcard' : d + 1 ≤ Fintype.card {u : V // u ≠ v} := by
    rw [Fintype.card_subtype_compl, hcard_eq1]
    omega
  have hinj' := stressAffineEvalMap_injective_of_affineSpan_eq_top (hp'.affineSpan_eq_top hcard')
  have hzero' : stressAffineEvalMap p' (ℓ, c) = stressAffineEvalMap p' (0, 0) := by
    ext u
    have hu := congr_fun hφ u.val
    rw [stressAffineEvalMap_apply] at hu ⊢
    simpa [p', ev, Pi.single_eq_of_ne u.property] using hu
  have hpair : (ℓ, c) = (0, 0) := hinj' hzero'
  have hv_eq := congr_fun hφ v
  rw [stressAffineEvalMap_apply] at hv_eq
  have hℓ0 : ℓ = 0 := congrArg Prod.fst hpair
  have hc0 : c = 0 := congrArg Prod.snd hpair
  rw [hℓ0, hc0] at hv_eq
  simp [ev] at hv_eq

end MinDegree

/-! ### Section 2: Generic Rigid Edge Directions from Minimum Degree -/

section RigidEdgeDirectionsInduction

private noncomputable def conicPolyMatrix {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    Matrix {e : V × V // G.Adj e.1 e.2} {rs : Fin d × Fin d // rs.1 ≤ rs.2}
      (MvPolynomial (V × Fin d) ℚ) :=
  Matrix.of fun e rs ↦
    (if rs.val.1 = rs.val.2 then (1 : MvPolynomial (V × Fin d) ℚ) else 2) *
      (MvPolynomial.X (e.val.1, rs.val.1) - MvPolynomial.X (e.val.2, rs.val.1)) *
      (MvPolynomial.X (e.val.1, rs.val.2) - MvPolynomial.X (e.val.2, rs.val.2))

private lemma sum_fin_symm_eq_sum_le {d : ℕ} (M : Fin d → Fin d → ℝ)
    (hM : ∀ r s, M r s = M s r) (w : Fin d → ℝ) :
    ∑ r : Fin d, ∑ s : Fin d, w r * w s * M r s =
      ∑ rs : {rs : Fin d × Fin d // rs.1 ≤ rs.2},
        (if rs.val.1 =
            rs.val.2 then (1 : ℝ) else 2) * w rs.val.1 * w rs.val.2 * M rs.val.1 rs.val.2 := by
  let f : Fin d × Fin d → ℝ := fun rs ↦ w rs.1 * w rs.2 * M rs.1 rs.2
  have hprod : ∑ r : Fin d, ∑ s : Fin d, w r * w s * M r s = ∑ rs : Fin d × Fin d, f rs :=
    (Fintype.sum_prod_type f).symm
  rw [hprod]
  let S_le : Finset (Fin d × Fin d) := Finset.univ.filter fun rs ↦ rs.1 ≤ rs.2
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter fun rs ↦ rs.2 < rs.1
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter fun rs ↦ rs.1 < rs.2
  let S_eq : Finset (Fin d × Fin d) := Finset.univ.filter fun rs ↦ rs.1 = rs.2
  have hsplit : ∑ rs : Fin d × Fin d, f rs = (∑ rs ∈ S_le, f rs) + ∑ rs ∈ S_gt, f rs := by
    rw [← Finset.sum_union]
    · congr 1
      ext rs
      simp only [S_le, S_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        true_iff]
      exact le_or_gt rs.1 rs.2
    · rw [Finset.disjoint_filter]
      intro rs _ hle hgt
      exact not_lt_of_ge hle hgt
  have hgt_eq : ∑ rs ∈ S_gt, f rs = ∑ rs ∈ S_lt, f rs := by
    refine Finset.sum_nbij Prod.swap (fun rs hrs ↦ ?_) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun rs hrs ↦ ⟨rs.swap, ?_, Prod.swap_swap rs⟩) (fun rs _ ↦ ?_)
    · simpa [S_gt, S_lt] using hrs
    · simpa [S_gt, S_lt] using hrs
    · simp only [f, Prod.fst_swap, Prod.snd_swap, hM rs.2 rs.1]
      ring
  have hle_split : ∑ rs ∈ S_le, f rs = (∑ rs ∈ S_eq, f rs) + ∑ rs ∈ S_lt, f rs := by
    rw [← Finset.sum_union]
    · congr 1
      ext rs
      simp only [S_le, S_eq, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_eq_or_lt
    · rw [Finset.disjoint_filter]
      intro rs _ heq hlt
      exact hlt.ne heq
  have hrhs : ∑ rs : {rs : Fin d × Fin d // rs.1 ≤ rs.2},
      (if rs.val.1 = rs.val.2 then (1 : ℝ) else 2) * w rs.val.1 * w rs.val.2 * M rs.val.1 rs.val.2 =
      ∑ rs ∈ S_le, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs := by
    rw [Finset.sum_subtype (p := fun rs : Fin d × Fin d ↦ rs.1 ≤ rs.2) S_le
      (fun rs ↦ by simp [S_le]) (fun rs ↦ (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs)]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    simp only [f]
    ring
  rw [hsplit, hgt_eq, hle_split, hrhs]
  have hrhs_split : ∑ rs ∈ S_le, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs =
      (∑ rs ∈ S_eq, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs) +
        ∑ rs ∈ S_lt, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs := by
    rw [← Finset.sum_union]
    · congr 1
      ext rs
      simp only [S_le, S_eq, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_eq_or_lt
    · rw [Finset.disjoint_filter]
      intro rs _ heq hlt
      exact hlt.ne heq
  rw [hrhs_split]
  have heq_sum : ∑ rs ∈ S_eq, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs = ∑ rs ∈ S_eq, f rs :=
    Finset.sum_congr rfl fun rs hrs ↦ by
      have h : rs.1 = rs.2 := (Finset.mem_filter.mp hrs).2
      simp [h]
  have hlt_sum : ∑ rs ∈ S_lt, (if rs.1 = rs.2 then (1 : ℝ) else 2) * f rs =
      2 * ∑ rs ∈ S_lt, f rs := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun rs hrs ↦ by
      have h : rs.1 ≠ rs.2 := ((Finset.mem_filter.mp hrs).2).ne
      simp [h]
  rw [heq_sum, hlt_sum]
  ring

private lemma inner_symm_eq_conic_mulVec {V : Type*} {d : ℕ} {G : SimpleGraph V}
    (q : V → EuclideanSpace ℝ (Fin d))
    (S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (hS : S.IsSymmetric)
    (e : {e : V × V // G.Adj e.1 e.2}) :
    ⟪q e.val.1 - q e.val.2, S (q e.val.1 - q e.val.2)⟫_ℝ =
      ∑ rs : {rs : Fin d × Fin d // rs.1 ≤ rs.2},
        (MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ q x.1 x.2)
          (conicPolyMatrix G d e rs)) *
          ⟪EuclideanSpace.basisFun (Fin d) ℝ rs.val.1,
            S (EuclideanSpace.basisFun (Fin d) ℝ rs.val.2)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let w : EuclideanSpace ℝ (Fin d) := q e.val.1 - q e.val.2
  have hw : w = ∑ r : Fin d, w r • b r := by
    simpa [b] using (b.sum_repr w).symm
  have hSw : S w = ∑ s : Fin d, w s • S (b s) := by
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ map_smul S (w s) (b s)
  have hinner : ⟪w, S w⟫_ℝ = ∑ r : Fin d, ∑ s : Fin d, w r * w s * ⟪b r, S (b s)⟫_ℝ := by
    rw [hSw]
    nth_rw 1 [hw]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hM_symm : ∀ r s : Fin d, ⟪b r, S (b s)⟫_ℝ = ⟪b s, S (b r)⟫_ℝ := fun r s ↦ by
    rw [← hS (b r) (b s), real_inner_comm]
  change ⟪w, S w⟫_ℝ = _
  rw [hinner, sum_fin_symm_eq_sum_le (fun r s ↦ ⟪b r, S (b s)⟫_ℝ) hM_symm (fun r ↦ w r)]
  refine Finset.sum_congr rfl fun rs _ ↦ ?_
  have haeval : MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ q x.1 x.2)
      (conicPolyMatrix G d e rs) =
      (if rs.val.1 = rs.val.2 then (1 : ℝ) else 2) * w rs.val.1 * w rs.val.2 := by
    simp only [conicPolyMatrix, Matrix.of_apply, map_mul, map_sub, MvPolynomial.aeval_X, w,
      PiLp.sub_apply]
    split_ifs <;> simp
  rw [haeval]

private lemma exists_symm_of_conic_vec {d : ℕ}
    (x : {rs : Fin d × Fin d // rs.1 ≤ rs.2} → ℝ) :
    ∃ S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      S.IsSymmetric ∧
      ∀ rs : {rs : Fin d × Fin d // rs.1 ≤ rs.2},
        ⟪EuclideanSpace.basisFun (Fin d) ℝ rs.val.1,
          S (EuclideanSpace.basisFun (Fin d) ℝ rs.val.2)⟫_ℝ = x rs := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M : Fin d → Fin d → ℝ := fun r s ↦
    if h : r ≤ s then x ⟨(r, s), h⟩ else x ⟨(s, r), le_of_not_ge h⟩
  have hM_symm : ∀ r s, M r s = M s r := fun r s ↦ by
    by_cases h : r ≤ s
    · by_cases h' : s ≤ r
      · have heq : r = s := le_antisymm h h'
        subst heq; rfl
      · simp [M, h, h']
    · have h' : s ≤ r := le_of_not_ge h
      simp [M, h, h']
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ ∑ r : Fin d, (∑ s : Fin d, M r s * v s) • b r
      map_add' := fun u v ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← add_smul, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by simp; ring }
  have hSb : ∀ r s : Fin d, ⟪b r, S (b s)⟫_ℝ = M r s := fun r s ↦ by
    dsimp only [S, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 r, one_pow, mul_one,
        Finset.sum_eq_single s]
      · simp [b, EuclideanSpace.basisFun_apply]
      · intro t _ hts
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hts]
      · intro hs; exact (hs (Finset.mem_univ s)).elim
    · intro t _ htr; rw [real_inner_smul_right, b.orthonormal.2 (Ne.symm htr), mul_zero]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hS_symm : S.IsSymmetric := fun u v ↦ by
    have hu : u = ∑ r : Fin d, u r • b r := by simpa [b] using (b.sum_repr u).symm
    have hv : v = ∑ s : Fin d, v s • b s := by simpa [b] using (b.sum_repr v).symm
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [real_inner_comm (b r) (S (b s)), hSb r s, hSb s r, hM_symm r s]
  refine ⟨S, hS_symm, fun rs ↦ ?_⟩
  rw [hSb rs.val.1 rs.val.2]
  simp [M, rs.property]

private lemma forall_symm_eq_zero_iff_linearIndependent_row {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} (q : V → EuclideanSpace ℝ (Fin d)) :
    (∀ S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      S.IsSymmetric →
      (∀ ⦃u v : V⦄, G.Adj u v → ⟪q u - q v, S (q u - q v)⟫_ℝ = 0) → S = 0) ↔
      LinearIndependent ℝ
        (((conicPolyMatrix G d).map
          (MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ q x.1 x.2)).toRingHom)ᵀ).row := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let φ := (MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ q x.1 x.2)).toRingHom
  let A := (conicPolyMatrix G d).map φ
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hzero x hx ↦ ?_, fun hli S hS hadj ↦ ?_⟩
  · obtain ⟨S, hS_symm, hSx⟩ := exists_symm_of_conic_vec x
    have hS0 : S = 0 := hzero S hS_symm fun u v huv ↦ by
      rw [inner_symm_eq_conic_mulVec q S hS_symm ⟨(u, v), huv⟩]
      have he := congr_fun hx ⟨(u, v), huv⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Matrix.transpose_apply, Matrix.map_apply] at he
      rw [← he]
      refine Finset.sum_congr rfl fun rs _ ↦ ?_
      rw [hSx rs, mul_comm]
      rfl
    intro rs
    rw [← hSx rs, hS0, LinearMap.zero_apply, inner_zero_right]
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    let x : {rs : Fin d × Fin d // rs.1 ≤ rs.2} → ℝ := fun rs ↦ ⟪b rs.val.1, S (b rs.val.2)⟫_ℝ
    have hx : ∑ rs : {rs : Fin d × Fin d // rs.1 ≤ rs.2}, x rs • Aᵀ.row rs = 0 := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.row_apply,
        Matrix.transpose_apply, A, Matrix.map_apply]
      have h0 := hadj e.property
      rw [inner_symm_eq_conic_mulVec q S hS e] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun rs _ ↦ ?_
      rw [mul_comm]
      rfl
    have hx0 : ∀ rs, x rs = 0 := hli x hx
    apply b.toBasis.ext
    intro s
    rw [LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
    apply ext_inner_left ℝ
    intro u
    have hu : u = ∑ r : Fin d, u r • b r := by simpa [b] using (b.sum_repr u).symm
    rw [hu, sum_inner, inner_zero_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [real_inner_smul_left]
    have hrs0 : ⟪b r, S (b s)⟫_ℝ = 0 := by
      by_cases hle : r ≤ s
      · exact hx0 ⟨(r, s), hle⟩
      · have hsl : s ≤ r := le_of_not_ge hle
        rw [← hS (b r) (b s), real_inner_comm]
        exact hx0 ⟨(s, r), hsl⟩
    rw [hrs0, mul_zero]

private lemma forall_symm_eq_zero_of_exists_of_isGenericConfig {V : Type*} [Finite V] {d : ℕ}
    {G : SimpleGraph V} {q₀ p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hq₀ : ∀ S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      S.IsSymmetric →
      (∀ ⦃u v : V⦄, G.Adj u v → ⟪q₀ u - q₀ v, S (q₀ u - q₀ v)⟫_ℝ = 0) → S = 0) :
    ∀ S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      S.IsSymmetric →
      (∀ ⦃u v : V⦄, G.Adj u v → ⟪p u - p v, S (p u - p v)⟫_ℝ = 0) → S = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  rw [forall_symm_eq_zero_iff_linearIndependent_row] at hq₀ ⊢
  let φ_q := (MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ q₀ x.1 x.2)).toRingHom
  let φ_p := (MvPolynomial.aeval (R := ℚ) (fun x : V × Fin d ↦ p x.1 x.2)).toRingHom
  obtain ⟨c, hc⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hq₀
  have htr_q : ((conicPolyMatrix G d).map φ_q)ᵀ = (conicPolyMatrix G d)ᵀ.map φ_q := rfl
  have htr_p : ((conicPolyMatrix G d).map φ_p)ᵀ = (conicPolyMatrix G d)ᵀ.map φ_p := rfl
  change (((conicPolyMatrix G d).map φ_q)ᵀ.submatrix id c).det ≠ 0 at hc
  rw [htr_q, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hc
  refine Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨c, ?_⟩
  change (((conicPolyMatrix G d).map φ_p)ᵀ.submatrix id c).det ≠ 0
  rw [htr_p, Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h0
  exact hc (by rw [algebraicIndependent_iff.mp hp _ h0, map_zero])

private lemma forall_symm_eq_zero_of_minDegree_ge {k : ℕ} :
    ∀ {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj],
      (∀ v : V, (k + 1) + 1 ≤ G.degree v) →
      ∀ {p : V → EuclideanSpace ℝ (Fin (k + 1))}, IsGenericConfig p →
        ∀ S : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
          S.IsSymmetric →
          (∀ ⦃u v : V⦄, G.Adj u v → ⟪p u - p v, S (p u - p v)⟫_ℝ = 0) → S = 0 := by
  induction k with
  | zero =>
    intro V _ hne G _ hdeg p hp S _ hadj
    obtain ⟨v₀⟩ := hne
    have hpos : 0 < (G.neighborFinset v₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg v₀
      omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    have hadj0 : G.Adj v₀ w₀ := (SimpleGraph.mem_neighborFinset G v₀ w₀).mp hw₀
    have hpne : p v₀ ≠ p w₀ := fun h ↦ hadj0.ne (hp.injective Nat.zero_lt_one h)
    let x : EuclideanSpace ℝ (Fin 1) := p v₀ - p w₀
    have hx0 : x 0 ≠ 0 := fun h ↦ hpne (sub_eq_zero.mp <| by
      ext r; fin_cases r; exact h)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
    have hx_eq : x = x 0 • e₀ := by
      ext r; fin_cases r; simp [e₀, EuclideanSpace.basisFun_apply]
    have hinner : ⟪e₀, S e₀⟫_ℝ = 0 := by
      have h0 := hadj hadj0
      change ⟪x, S x⟫_ℝ = 0 at h0
      rw [hx_eq, map_smul, real_inner_smul_left, real_inner_smul_right] at h0
      nlinarith [mul_self_pos.mpr hx0]
    have hSe₀ : S e₀ = 0 := by
      ext r; fin_cases r
      simpa [e₀, PiLp.inner_apply, EuclideanSpace.basisFun_apply] using hinner
    ext v r
    fin_cases r
    have hv : v = v 0 • e₀ := by
      ext j; fin_cases j; simp [e₀, EuclideanSpace.basisFun_apply]
    rw [hv, map_smul, hSe₀, smul_zero]
    simp
  | succ k ih =>
    intro V _ hne G _ hdeg p hp
    classical
    obtain ⟨v₀⟩ := hne
    let V' := {u : V // u ≠ v₀}
    have hpos : 0 < (G.neighborFinset v₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg v₀
      omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hpos
    have hw₀_adj : G.Adj v₀ w₀ := (SimpleGraph.mem_neighborFinset G v₀ w₀).mp hw₀
    have hne' : Nonempty V' := ⟨⟨w₀, hw₀_adj.ne.symm⟩⟩
    let G' : SimpleGraph V' := G.comap Subtype.val
    have hdeg' : ∀ u : V', (k + 1) + 1 ≤ G'.degree u := fun u ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard_le : ((G.neighborFinset u.val).erase v₀).card ≤ (G'.neighborFinset u).card := by
        refine Finset.card_le_card_of_injOn
          (fun w ↦ if h : w = v₀ then ⟨w₀, hw₀_adj.ne.symm⟩ else ⟨w, h⟩) ?_ ?_
        · intro w hw
          have hne_w : w ≠ v₀ := (Finset.mem_erase.mp hw).1
          have hadj_w : G.Adj u.val w :=
            (SimpleGraph.mem_neighborFinset G u.val w).mp (Finset.mem_erase.mp hw).2
          simpa [hne_w, SimpleGraph.mem_neighborFinset, G'] using hadj_w
        · intro w₁ hw₁ w₂ hw₂ h
          have h1 : w₁ ≠ v₀ := (Finset.mem_erase.mp hw₁).1
          have h2 : w₂ ≠ v₀ := (Finset.mem_erase.mp hw₂).1
          simp only [h1, h2, ↓reduceDIte] at h
          exact congrArg Subtype.val h
      have herase : (G.neighborFinset u.val).card - 1 ≤ ((G.neighborFinset u.val).erase v₀).card :=
        Finset.pred_card_le_card_erase
      rw [SimpleGraph.card_neighborFinset_eq_degree] at herase
      have hu := hdeg u.val
      omega
    obtain ⟨p', hp'⟩ := exists_isGenericConfig V' (k + 1)
    let ι : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 2)) :=
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.snoc (fun r ↦ x r) 0)
        map_add' := fun x y ↦ by
          ext r
          refine Fin.lastCases ?_ (fun i ↦ ?_) r
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc]
        map_smul' := fun c x ↦ by
          ext r
          refine Fin.lastCases ?_ (fun i ↦ ?_) r
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc] }
    let π : EuclideanSpace ℝ (Fin (k + 2)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun y ↦ WithLp.toLp 2 (fun r ↦ y (Fin.castSucc r))
        map_add' := fun x y ↦ by ext r; simp
        map_smul' := fun c x ↦ by ext r; simp }
    have hinner_ι_π : ∀ (x : EuclideanSpace ℝ (Fin (k + 1)))
        (y : EuclideanSpace ℝ (Fin (k + 2))), ⟪ι x, y⟫_ℝ = ⟪x, π y⟫_ℝ := fun x y ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc, ι, π,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    let e_last : EuclideanSpace ℝ (Fin (k + 2)) :=
      EuclideanSpace.basisFun (Fin (k + 2)) ℝ (Fin.last (k + 1))
    let q₀ : V → EuclideanSpace ℝ (Fin (k + 2)) := fun u ↦
      if h : u = v₀ then e_last else ι (p' ⟨u, h⟩)
    refine forall_symm_eq_zero_of_exists_of_isGenericConfig (q₀ := q₀) hp fun S hS hadj ↦ ?_
    let A : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := π ∘ₗ S ∘ₗ ι
    have hA_symm : A.IsSymmetric := fun x y ↦ by
      change ⟪π (S (ι x)), y⟫_ℝ = ⟪x, π (S (ι y))⟫_ℝ
      rw [real_inner_comm y (π (S (ι x))), ← hinner_ι_π, real_inner_comm (S (ι x)) (ι y),
        hS (ι x) (ι y), hinner_ι_π]
    have hA_adj : ∀ ⦃u w : V'⦄, G'.Adj u w → ⟪p' u - p' w, A (p' u - p' w)⟫_ℝ = 0 := by
      intro u w huw
      have hsub : q₀ u.val - q₀ w.val = ι (p' u - p' w) := by
        simp only [q₀, u.property, w.property, ↓reduceDIte, map_sub, Subtype.coe_eta]
      change ⟪p' u - p' w, π (S (ι (p' u - p' w)))⟫_ℝ = 0
      rw [← hinner_ι_π, ← hsub]
      exact hadj huw
    have hA0 : A = 0 := ih hdeg' hp' A hA_symm hA_adj
    have hιSι : ∀ x y : EuclideanSpace ℝ (Fin (k + 1)), ⟪ι x, S (ι y)⟫_ℝ = 0 := fun x y ↦ by
      rw [hinner_ι_π]
      have : π (S (ι y)) = 0 := by
        simpa [A] using LinearMap.congr_fun hA0 y
      rw [this, inner_zero_right]
    let N := {w : V' // G.Adj v₀ w.val}
    let pN : N → EuclideanSpace ℝ (Fin (k + 1)) := fun w ↦ p' w.val
    have hpN : IsGenericConfig pN := hp'.comp_injective Subtype.val_injective
    have hcardN : (k + 1) + 1 ≤ Fintype.card N := by
      have heq : Fintype.card N = (G.neighborFinset v₀).card := by
        let eN : N ≃ G.neighborFinset v₀ :=
          { toFun := fun w ↦ ⟨w.val.val,
              (SimpleGraph.mem_neighborFinset G v₀ w.val.val).mpr w.property⟩
            invFun := fun w ↦
              have hw_adj : G.Adj v₀ w.val :=
                  (SimpleGraph.mem_neighborFinset G v₀ w.val).mp w.property
              ⟨⟨w.val, hw_adj.ne.symm⟩, hw_adj⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
        exact (Fintype.card_congr eN).trans (Fintype.card_coe (G.neighborFinset v₀))
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg v₀
      omega
    let ℓ : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] ℝ :=
      (innerSL ℝ ((-2 : ℝ) • π (S e_last))).toLinearMap
    let c : ℝ := ⟪e_last, S e_last⟫_ℝ
    have haff0 : stressAffineEvalMap pN (ℓ, c) = stressAffineEvalMap pN (0, 0) := by
      ext w
      rw [stressAffineEvalMap_apply, stressAffineEvalMap_apply]
      have hadj_w : G.Adj v₀ w.val.val := w.property
      have h0 := hadj hadj_w
      have hqw : q₀ v₀ - q₀ w.val.val = e_last - ι (p' w.val) := by
        simp [q₀, w.val.property]
      rw [hqw, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        hιSι (p' w.val) (p' w.val), sub_zero] at h0
      have hsym : ⟪e_last, S (ι (p' w.val))⟫_ℝ = ⟪ι (p' w.val), S e_last⟫_ℝ := by
        rw [← hS e_last (ι (p' w.val)), real_inner_comm]
      rw [hsym, hinner_ι_π, real_inner_comm (π (S e_last)) (p' w.val)] at h0
      simp only [ℓ, c, pN, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_smul_left, LinearMap.zero_apply, add_zero]
      linarith
    have hpair : (ℓ, c) = (0, 0) :=
      stressAffineEvalMap_injective_of_affineSpan_eq_top (hpN.affineSpan_eq_top hcardN) haff0
    have hc0 : ⟪e_last, S e_last⟫_ℝ = 0 := congrArg Prod.snd hpair
    have hℓ0 : ℓ = 0 := congrArg Prod.fst hpair
    have hπSe0 : π (S e_last) = 0 := by
      have hinner_self := LinearMap.congr_fun hℓ0 (π (S e_last))
      simp only [ℓ, ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_left,
        LinearMap.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, neg_eq_zero,
        false_or] at hinner_self
      exact inner_self_eq_zero.mp hinner_self
    have hιSe : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ⟪ι x, S e_last⟫_ℝ = 0 := fun x ↦ by
      rw [hinner_ι_π, hπSe0, inner_zero_right]
    let b := EuclideanSpace.basisFun (Fin (k + 2)) ℝ
    let b' := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
    have hb_cast : ∀ r : Fin (k + 1), b (Fin.castSucc r) = ι (b' r) := fun r ↦ by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [b, b', ι, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Fin.snoc_last]
      · simp [b, b', ι, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Fin.snoc_castSucc,
          Fin.castSucc_inj]
    have hbb : ∀ r s : Fin (k + 2), ⟪b r, S (b s)⟫_ℝ = 0 := fun r s ↦ by
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun s' ↦ ?_) s
      · exact hc0
      · rw [hb_cast s', ← hS e_last (ι (b' s')), real_inner_comm]
        exact hιSe (b' s')
      · rw [hb_cast r']
        exact hιSe (b' r')
      · rw [hb_cast r', hb_cast s']
        exact hιSι (b' r') (b' s')
    apply b.toBasis.ext
    intro s
    rw [LinearMap.zero_apply, OrthonormalBasis.coe_toBasis]
    apply ext_inner_left ℝ
    intro u
    have hu : u = ∑ r : Fin (k + 2), u r • b r := by simpa [b] using (b.sum_repr u).symm
    rw [hu, sum_inner, inner_zero_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [real_inner_smul_left, hbb r s, mul_zero]

/-- For $d \ge 1$, every nonempty finite graph $G$ of minimum degree $\delta(G) \ge d + 1$ has
rigid edge directions at every generic configuration $p \colon V \to \mathbb{R}^d$. -/
theorem hasRigidEdgeDirections_of_minDegree_ge {V : Type*} [Fintype V] [Nonempty V] {d : ℕ}
    (hd : 1 ≤ d) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, d + 1 ≤ G.degree v) {p : V → EuclideanSpace ℝ (Fin d)}
    (hp : IsGenericConfig p) :
    HasRigidEdgeDirections G p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact hasRigidEdgeDirections_of_eq_zero (forall_symm_eq_zero_of_minDegree_ge hdeg hp)

end RigidEdgeDirectionsInduction

/-! ### Section 3: Derivation Extension and Algebraic Equilibrium-Stress Transfer -/

section DerivationExtension

private noncomputable def mkIntDerivation {R : Type*} [CommRing R] (f : R → R)
    (hadd : ∀ x y : R, f (x + y) = f x + f y)
    (hleib : ∀ x y : R, f (x * y) = x * f y + y * f x) :
    Derivation ℤ R R :=
  Derivation.mk'
    (AddMonoidHom.toIntLinearMap ⟨⟨f, by
      have h0 := hadd 0 0
      simpa using h0.symm⟩, hadd⟩)
    fun x y ↦ by simpa [smul_eq_mul] using hleib x y

private lemma mkIntDerivation_apply {R : Type*} [CommRing R] (f : R → R)
    (hadd : ∀ x y : R, f (x + y) = f x + f y)
    (hleib : ∀ x y : R, f (x * y) = x * f y + y * f x) (x : R) :
    mkIntDerivation f hadd hleib x = f x := rfl

private noncomputable def fracDerivQuotVal {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (D : A → A) (a b : A) : K :=
  (algebraMap A K b * algebraMap A K (D a) - algebraMap A K a * algebraMap A K (D b)) /
    (algebraMap A K b) ^ 2

private lemma fracDerivQuotVal_wd {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (D : A → A)
    (hleib : ∀ x y : A, D (x * y) = x * D y + y * D x)
    {a₁ b₁ a₂ b₂ : A} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (heq : algebraMap A K a₁ / algebraMap A K b₁ = algebraMap A K a₂ / algebraMap A K b₂) :
    fracDerivQuotVal (K := K) D a₁ b₁ = fracDerivQuotVal (K := K) D a₂ b₂ := by
  have hKb₁ : algebraMap A K b₁ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb₁)
  have hKb₂ : algebraMap A K b₂ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hb₂)
  have hcrossK : algebraMap A K (a₁ * b₂) = algebraMap A K (a₂ * b₁) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hKb₁ hKb₂).mp heq
  have hcross : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective A K hcrossK
  have hDcross := congrArg D hcross
  rw [hleib, hleib] at hDcross
  have hDcrossK : algebraMap A K a₁ * algebraMap A K (D b₂) +
      algebraMap A K b₂ * algebraMap A K (D a₁) =
      algebraMap A K a₂ * algebraMap A K (D b₁) +
      algebraMap A K b₁ * algebraMap A K (D a₂) := by
    have := congrArg (algebraMap A K) hDcross
    simpa only [map_add, map_mul] using this
  have hcrossK' : algebraMap A K a₁ * algebraMap A K b₂ =
      algebraMap A K a₂ * algebraMap A K b₁ := by
    simpa only [map_mul] using hcrossK
  dsimp only [fracDerivQuotVal]
  rw [div_eq_div_iff (pow_ne_zero 2 hKb₁) (pow_ne_zero 2 hKb₂)]
  linear_combination
    (algebraMap A K b₁ * algebraMap A K b₂) * hDcrossK -
    (algebraMap A K b₂ * algebraMap A K (D b₁) + algebraMap A K b₁ * algebraMap A K (D b₂)) *
      hcrossK'

private noncomputable def fracDerivFun {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] (D : A → A) (z : K) : K :=
  let h := IsFractionRing.div_surjective (A := A) z
  fracDerivQuotVal (K := K) D h.choose h.choose_spec.choose

private lemma fracDerivFun_div {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (D : A → A)
    (hleib : ∀ x y : A, D (x * y) = x * D y + y * D x) (a b : A) (hb : b ≠ 0) :
    fracDerivFun (K := K) D (algebraMap A K a / algebraMap A K b) =
      fracDerivQuotVal (K := K) D a b := by
  dsimp only [fracDerivFun]
  exact fracDerivQuotVal_wd D hleib
    (nonZeroDivisors.ne_zero
      (IsFractionRing.div_surjective (A := A)
        (algebraMap A K a / algebraMap A K b)).choose_spec.choose_spec.1)
    hb
    (IsFractionRing.div_surjective (A := A)
      (algebraMap A K a / algebraMap A K b)).choose_spec.choose_spec.2

private lemma fracDerivFun_add {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (D : A → A)
    (hadd : ∀ x y : A, D (x + y) = D x + D y)
    (hleib : ∀ x y : A, D (x * y) = x * D y + y * D x) (x y : K) :
    fracDerivFun (K := K) D (x + y) =
      fracDerivFun (K := K) D x + fracDerivFun (K := K) D y := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
  have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
  have hKb₁ : algebraMap A K b₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₁
  have hKb₂ : algebraMap A K b₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₂
  have hsum : algebraMap A K a₁ / algebraMap A K b₁ + algebraMap A K a₂ / algebraMap A K b₂ =
      algebraMap A K (a₁ * b₂ + a₂ * b₁) / algebraMap A K (b₁ * b₂) := by
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hKb₁ hKb₂]
    ring
  rw [hsum, fracDerivFun_div D hleib _ _ (mul_ne_zero hb₁0 hb₂0),
    fracDerivFun_div D hleib _ _ hb₁0, fracDerivFun_div D hleib _ _ hb₂0]
  dsimp only [fracDerivQuotVal]
  simp only [hadd, hleib, map_add, map_mul]
  field_simp [hKb₁, hKb₂]
  ring

private lemma fracDerivFun_leib {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
    [IsFractionRing A K] (D : A → A)
    (hleib : ∀ x y : A, D (x * y) = x * D y + y * D x) (x y : K) :
    fracDerivFun (K := K) D (x * y) =
      x * fracDerivFun (K := K) D y + y * fracDerivFun (K := K) D x := by
  obtain ⟨a₁, b₁, hb₁, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨a₂, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hb₁0 : b₁ ≠ 0 := nonZeroDivisors.ne_zero hb₁
  have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
  have hKb₁ : algebraMap A K b₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₁
  have hKb₂ : algebraMap A K b₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb₂
  have hmul : (algebraMap A K a₁ / algebraMap A K b₁) *
      (algebraMap A K a₂ / algebraMap A K b₂) =
      algebraMap A K (a₁ * a₂) / algebraMap A K (b₁ * b₂) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hmul, fracDerivFun_div D hleib _ _ (mul_ne_zero hb₁0 hb₂0),
    fracDerivFun_div D hleib _ _ hb₁0, fracDerivFun_div D hleib _ _ hb₂0]
  dsimp only [fracDerivQuotVal]
  simp only [hleib, map_add, map_mul]
  field_simp [hKb₁, hKb₂]
  ring

private lemma fracDerivFun_algebraMap {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (D : A → A)
    (hleib : ∀ x y : A, D (x * y) = x * D y + y * D x) (hD1 : D 1 = 0) (a : A) :
    fracDerivFun (K := K) D (algebraMap A K a) = algebraMap A K (D a) := by
  rw [← div_one (algebraMap A K a), ← map_one (algebraMap A K),
    fracDerivFun_div D hleib a 1 one_ne_zero]
  simp [fracDerivQuotVal, hD1]

private lemma exists_derivation_extend_single (F : IntermediateField ℚ ℝ)
    (D : Derivation ℤ F F) (a : ℝ) :
    ∃ (F' : IntermediateField ℚ ℝ) (hFF' : F ≤ F') (D' : Derivation ℤ F' F'),
      a ∈ F' ∧ ∀ x : F, D' (IntermediateField.inclusion hFF' x) =
        IntermediateField.inclusion hFF' (D x) := by
  let K : IntermediateField F ℝ := IntermediateField.adjoin F ({a} : Set ℝ)
  let F' : IntermediateField ℚ ℝ := K.restrictScalars ℚ
  have hFF' : F ≤ F' := fun x hx ↦ by
    change x ∈ K
    have : x = algebraMap F ℝ ⟨x, hx⟩ := rfl
    rw [this]
    exact K.algebraMap_mem ⟨x, hx⟩
  have haF' : a ∈ F' := IntermediateField.mem_adjoin_simple_self F a
  let eK : K ≃+* F' := RingEquiv.refl _
  let _ : Differential F := ⟨D⟩
  by_cases halg : IsAlgebraic F a
  · have _ : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    let dK : Differential K := Differential.differentialFiniteDimensional F K
    have hDA : @DifferentialAlgebra F K _ _ _ _ dK :=
      Differential.differentialAlgebraFiniteDimensional
    let D' : Derivation ℤ F' F' :=
      mkIntDerivation (fun y ↦ eK (dK.deriv (eK.symm y)))
        (fun x y ↦ by simp [map_add])
        (fun x y ↦ by
          simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, eK.apply_symm_apply])
    refine ⟨F', hFF', D', haF', fun x ↦ ?_⟩
    rw [mkIntDerivation_apply]
    have hxK := hDA.deriv_algebraMap x
    have harg : eK.symm (IntermediateField.inclusion hFF' x) = algebraMap F K x := Subtype.ext rfl
    rw [harg]
    exact Subtype.ext (congrArg Subtype.val hxK)
  · have htr : Transcendental F a := halg
    let D_poly : Derivation ℤ (Polynomial F) (Polynomial F) := Differential.mapCoeffs
    have hadd_p : ∀ x y : Polynomial F, D_poly (x + y) = D_poly x + D_poly y := fun x y ↦
      map_add D_poly x y
    have hleib_p : ∀ x y : Polynomial F, D_poly (x * y) = x * D_poly y + y * D_poly x :=
      fun x y ↦ by simp [smul_eq_mul]
    let f_rat : RatFunc F → RatFunc F := fracDerivFun (A := Polynomial F) (K := RatFunc F) D_poly
    let eRat : RatFunc F ≃ₐ[F] K := RatFunc.algEquivOfTranscendental a htr
    let eFull : RatFunc F ≃+* F' := eRat.toRingEquiv.trans eK
    let D' : Derivation ℤ F' F' :=
      mkIntDerivation (fun y ↦ eFull (f_rat (eFull.symm y)))
        (fun x y ↦ by
          simp only [map_add, f_rat, fracDerivFun_add D_poly hadd_p hleib_p])
        (fun x y ↦ by
          simp only [map_mul, f_rat, fracDerivFun_leib D_poly hleib_p, map_add,
            eFull.apply_symm_apply])
    refine ⟨F', hFF', D', haF', fun x ↦ ?_⟩
    rw [mkIntDerivation_apply]
    have hC : eFull (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C x)) =
        IntermediateField.inclusion hFF' x := by
      apply Subtype.ext
      change ((eRat (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C x)) : K) : ℝ) = (x : ℝ)
      rw [RatFunc.algEquivOfTranscendental_algebraMap]
      simp
    have hsymm : eFull.symm (IntermediateField.inclusion hFF' x) =
        algebraMap (Polynomial F) (RatFunc F) (Polynomial.C x) := by
      rw [← hC, RingEquiv.symm_apply_apply]
    rw [hsymm]
    dsimp only [f_rat]
    rw [fracDerivFun_algebraMap D_poly hleib_p D_poly.map_one_eq_zero]
    have hDC : D_poly (Polynomial.C x) = Polynomial.C (D x) := Differential.mapCoeffs_C x
    rw [hDC]
    apply Subtype.ext
    change ((eRat (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (D x))) : K) : ℝ) =
      (D x : ℝ)
    rw [RatFunc.algEquivOfTranscendental_algebraMap]
    simp

private lemma exists_derivation_extend_finset (F : IntermediateField ℚ ℝ)
    (D : Derivation ℤ F F) (s : Finset ℝ) :
    ∃ (F' : IntermediateField ℚ ℝ) (hFF' : F ≤ F') (D' : Derivation ℤ F' F'),
      (∀ a ∈ s, a ∈ F') ∧
      ∀ x : F, D' (IntermediateField.inclusion hFF' x) =
        IntermediateField.inclusion hFF' (D x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨F, le_rfl, D, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ ↦ rfl⟩
  | @insert a s _ ih =>
    obtain ⟨F₁, h₁, D₁, hs₁, hcompat₁⟩ := ih
    obtain ⟨F₂, h₂, D₂, ha₂, hcompat₂⟩ := exists_derivation_extend_single F₁ D₁ a
    refine ⟨F₂, h₁.trans h₂, D₂, fun b hb ↦ ?_, fun x ↦ ?_⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact ha₂
      · exact h₂ (hs₁ b hbs)
    · have hcomp : IntermediateField.inclusion (h₁.trans h₂) x =
          IntermediateField.inclusion h₂ (IntermediateField.inclusion h₁ x) := rfl
      rw [hcomp, hcompat₂, hcompat₁]
      rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma exists_derivation_pderiv_real {V : Type*} [Finite V] [DecidableEq V] {d : ℕ}
    {p : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (q : V → EuclideanSpace ℝ (Fin d)) (x₀ : V × Fin d) :
    ∃ (L : IntermediateField ℚ ℝ) (D : Derivation ℤ L L),
      (∀ x : V × Fin d, p x.1 x.2 ∈ L) ∧
      (∀ x : V × Fin d, q x.1 x.2 ∈ L) ∧
      (∀ (x : V × Fin d) (hx : p x.1 x.2 ∈ L),
        (D ⟨p x.1 x.2, hx⟩ : ℝ) = if x = x₀ then 1 else 0) := by
  let _ : Fintype V := Fintype.ofFinite V
  let f : V × Fin d → ℝ := fun x ↦ p x.1 x.2
  have hf : AlgebraicIndependent ℚ f := hp
  let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ (Set.range f)
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range f)
  let eA : MvPolynomial (V × Fin d) ℚ ≃ₐ[ℚ] A := hf.aevalEquiv
  let D_alg : A → A := fun a ↦ eA (MvPolynomial.pderiv x₀ (eA.symm a))
  have hadd_alg : ∀ a b : A, D_alg (a + b) = D_alg a + D_alg b := fun a b ↦ by
    simp [D_alg]
  have hleib_alg : ∀ a b : A, D_alg (a * b) = a * D_alg b + b * D_alg a := fun a b ↦ by
    simp [D_alg, Derivation.leibniz, smul_eq_mul]
  have hD1_alg : D_alg 1 = 0 := by
    simp [D_alg]
  let D₀ : Derivation ℤ K₀ K₀ :=
    mkIntDerivation (fracDerivFun (A := A) (K := K₀) D_alg)
      (fracDerivFun_add D_alg hadd_alg hleib_alg)
      (fracDerivFun_leib D_alg hleib_alg)
  let s : Finset ℝ := Finset.univ.image fun x : V × Fin d ↦ q x.1 x.2
  obtain ⟨L, hK₀L, D, hsL, hcompat⟩ := exists_derivation_extend_finset K₀ D₀ s
  have hpA : ∀ x : V × Fin d, p x.1 x.2 ∈ A := fun x ↦
    Algebra.subset_adjoin ⟨x, rfl⟩
  have hpK₀ : ∀ x : V × Fin d, p x.1 x.2 ∈ K₀ := fun x ↦
    IntermediateField.subset_adjoin ℚ (Set.range f) ⟨x, rfl⟩
  refine ⟨L, D, fun x ↦ hK₀L (hpK₀ x),
    fun x ↦ hsL _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)), fun x hx ↦ ?_⟩
  have hx_eq : (⟨p x.1 x.2, hx⟩ : L) = IntermediateField.inclusion hK₀L ⟨p x.1 x.2, hpK₀ x⟩ :=
    Subtype.ext rfl
  rw [hx_eq, hcompat]
  change (D₀ ⟨p x.1 x.2, hpK₀ x⟩ : ℝ) = if x = x₀ then 1 else 0
  have halg_eq : (⟨p x.1 x.2, hpK₀ x⟩ : K₀) = algebraMap A K₀ ⟨p x.1 x.2, hpA x⟩ :=
    Subtype.ext rfl
  rw [halg_eq, mkIntDerivation_apply, fracDerivFun_algebraMap D_alg hleib_alg hD1_alg]
  have heX : eA (MvPolynomial.X x) = ⟨p x.1 x.2, hpA x⟩ := by
    apply Subtype.ext
    change MvPolynomial.aeval f (MvPolynomial.X x) = p x.1 x.2
    simp [f]
  have hsymm : eA.symm ⟨p x.1 x.2, hpA x⟩ = MvPolynomial.X x := by
    rw [← heX, AlgEquiv.symm_apply_apply]
  change ((D_alg ⟨p x.1 x.2, hpA x⟩ : A) : ℝ) = if x = x₀ then 1 else 0
  dsimp only [D_alg]
  rw [hsymm]
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    rw [MvPolynomial.pderiv_X_self, map_one]
    simp
  · rw [MvPolynomial.pderiv_X_of_ne hxx₀, map_zero]
    simp [hxx₀]

private lemma range_asimowRothRigidityMap_le_of_areFrameworkEquivalent_of_isGenericConfig
    {V : Type*} [Finite V] {d : ℕ} {G : SimpleGraph V}
    {p q : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hpq : AreFrameworkEquivalent G p q) :
    LinearMap.range (asimowRothRigidityMap G p) ≤
      LinearMap.range (asimowRothRigidityMap G q) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hbasis : ∀ x₀ : V × Fin d,
      asimowRothRigidityMap G p (Pi.single x₀.1 (EuclideanSpace.single x₀.2 (1 : ℝ))) ∈
        LinearMap.range (asimowRothRigidityMap G q) := fun ⟨v₀, r₀⟩ ↦ by
    obtain ⟨L, D, hpL, hqL, hDp⟩ := exists_derivation_pderiv_real hp q (v₀, r₀)
    let e₀ : V → EuclideanSpace ℝ (Fin d) :=
      Pi.single v₀ (EuclideanSpace.single r₀ (1 : ℝ))
    let u : V → EuclideanSpace ℝ (Fin d) := fun v ↦
      WithLp.toLp 2 fun r ↦ (D ⟨q v r, hqL (v, r)⟩ : ℝ)
    refine ⟨u, ?_⟩
    ext ⟨⟨i, j⟩, hij⟩
    rw [asimowRothRigidityMap_apply, asimowRothRigidityMap_apply]
    have hsq_real : ∑ r : Fin d, (q i r - q j r) ^ 2 = ∑ r : Fin d, (p i r - p j r) ^ 2 := by
      have hnorm : ‖q i - q j‖ ^ 2 = ‖p i - p j‖ ^ 2 := by
        rw [areFrameworkEquivalent_iff_norm_sub_sq_eq.mp hpq hij]
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hnorm
    have hsq_L :
        (∑ r : Fin d, ((⟨q i r, hqL (i, r)⟩ : L) - ⟨q j r, hqL (j, r)⟩) ^ 2) =
        (∑ r : Fin d, ((⟨p i r, hpL (i, r)⟩ : L) - ⟨p j r, hpL (j, r)⟩) ^ 2) := by
      apply Subtype.ext
      change L.val _ = L.val _
      simpa [map_sum, map_pow, map_sub] using hsq_real
    have hDsq := congrArg (fun z : L ↦ L.val (D z)) hsq_L
    simp only [map_sum, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, map_sub, smul_eq_mul,
      nsmul_eq_mul, map_mul, Nat.cast_ofNat, map_ofNat] at hDsq
    have hDsq_lhs :
        ∑ r : Fin d, (2 : ℝ) * (q i r - q j r) * (u i r - u j r) =
        2 * ⟪q i - q j, u i - u j⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      ring
    have hDsq_rhs :
        ∑ r : Fin d, (2 : ℝ) * (p i r - p j r) *
          ((D ⟨p i r, hpL (i, r)⟩ : ℝ) - (D ⟨p j r, hpL (j, r)⟩ : ℝ)) =
        2 * ⟪p i - p j, e₀ i - e₀ j⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hDp (i, r) (hpL (i, r)), hDp (j, r) (hpL (j, r))]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, e₀, Pi.single_apply,
        Prod.mk.injEq]
      by_cases hi : i = v₀ <;> by_cases hj : j = v₀ <;> by_cases hr : r = r₀ <;>
        simp [hi, hj, hr, EuclideanSpace.single]
      ring
    have hDsq_clean :
        ∑ r : Fin d, (2 : ℝ) * (q i r - q j r) * (u i r - u j r) =
        ∑ r : Fin d, (2 : ℝ) * (p i r - p j r) *
          ((D ⟨p i r, hpL (i, r)⟩ : ℝ) - (D ⟨p j r, hpL (j, r)⟩ : ℝ)) := by
      have hl : ∑ r : Fin d, (2 : ℝ) * (q i r - q j r) * (u i r - u j r) =
          ∑ r : Fin d, (2 : ℝ) * ((L.val ⟨q i r, hqL (i, r)⟩ - L.val ⟨q j r, hqL (j, r)⟩) *
            (L.val (D ⟨q i r, hqL (i, r)⟩) - L.val (D ⟨q j r, hqL (j, r)⟩))) :=
        Finset.sum_congr rfl fun r _ ↦ by
          change 2 * (q i r - q j r) * (u i r - u j r) =
            2 * ((q i r - q j r) * (u i r - u j r))
          ring
      have hr : ∑ r : Fin d, (2 : ℝ) * (p i r - p j r) *
            ((D ⟨p i r, hpL (i, r)⟩ : ℝ) - (D ⟨p j r, hpL (j, r)⟩ : ℝ)) =
          ∑ r : Fin d, (2 : ℝ) * ((L.val ⟨p i r, hpL (i, r)⟩ - L.val ⟨p j r, hpL (j, r)⟩) *
            (L.val (D ⟨p i r, hpL (i, r)⟩) - L.val (D ⟨p j r, hpL (j, r)⟩))) :=
        Finset.sum_congr rfl fun r _ ↦ by
          change 2 * (p i r - p j r) *
              ((D ⟨p i r, hpL (i, r)⟩ : ℝ) - (D ⟨p j r, hpL (j, r)⟩ : ℝ)) =
            2 * ((p i r - p j r) *
              ((D ⟨p i r, hpL (i, r)⟩ : ℝ) - (D ⟨p j r, hpL (j, r)⟩ : ℝ)))
          ring
      rw [hl, hr]
      exact hDsq
    have h2 : 2 * ⟪q i - q j, u i - u j⟫_ℝ = 2 * ⟪p i - p j, e₀ i - e₀ j⟫_ℝ := by
      rw [← hDsq_lhs, ← hDsq_rhs, hDsq_clean]
    linarith
  rintro _ ⟨v, rfl⟩
  have hv : v = ∑ x : V × Fin d, v x.1 x.2 • Pi.single x.1 (EuclideanSpace.single x.2 (1 : ℝ)) := by
    ext i r
    simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.single_apply, EuclideanSpace.single]
  rw [hv, map_sum]
  exact Submodule.sum_mem _ fun x _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hbasis x)

/-- Algebraic stress transfer (Gortler--Healy--Thurston 2010, §4): if $p \colon V \to \mathbb{R}^d$
is generic and $q \colon V \to \mathbb{R}^d$ is $G$-equivalent to $p$, then every equilibrium
stress $\omega$ of $(G, p)$ is also an equilibrium stress of $(G, q)$. -/
theorem isEquilibriumStress_of_areFrameworkEquivalent_of_isGenericConfig {V : Type*} [Fintype V]
    {d : ℕ} {G : SimpleGraph V} {p q : V → EuclideanSpace ℝ (Fin d)} (hp : IsGenericConfig p)
    (hpq : AreFrameworkEquivalent G p q) {ω : V → V → ℝ} (hω : IsEquilibriumStress G p ω) :
    IsEquilibriumStress G q ω := by
  classical
  have hle := range_asimowRothRigidityMap_le_of_areFrameworkEquivalent_of_isGenericConfig hp hpq
  have hrank_p : Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
      G.rigidityRank d := (G.rigidityRank_eq_finrank_range_of_isGenericConfig hp).symm
  have hrank_q : Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G q)) ≤
      G.rigidityRank d := G.finrank_range_asimowRothRigidityMap_le_rigidityRank q
  have hrange_eq : LinearMap.range (asimowRothRigidityMap G p) =
      LinearMap.range (asimowRothRigidityMap G q) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hω.isFrameworkStress.isEquilibriumStress_iff_sum_inner_sub_eq_zero]
  intro u
  rw [← hω.isFrameworkStress.sum_edge_asimowRothRigidityMap_eq q u]
  have hmem : asimowRothRigidityMap G q u ∈ LinearMap.range (asimowRothRigidityMap G p) := by
    rw [hrange_eq]
    exact LinearMap.mem_range_self _ u
  obtain ⟨v, hv⟩ := hmem
  simp_rw [← hv]
  rw [hω.isFrameworkStress.sum_edge_asimowRothRigidityMap_eq p v]
  exact hω.isFrameworkStress.isEquilibriumStress_iff_sum_inner_sub_eq_zero.mp hω v

end DerivationExtension

end EuclideanGeometry
