module

public import PaperLib.RingTheory.SortableIdeal.CliqueBasis

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Brugesser–Mani Lower-Hull Shelling Order for Sortable Exponent Graphs

Orders the inclusion-maximal cliques of `Finsupp.sortedExpGraph B` (for a `d`-sortable finite
exponent set `B`, `1 ≤ d`) by height above the quadratic sorting hull along a generic positive ray,
establishing existence of a shelling enumeration of maximal cliques with the weak-to-stronger
intersection property (`Finsupp.IsSortableExpFinset.exists_shelling_maximal_cliques`).

## Main declarations

- `Finsupp.IsSortableExpFinset.exists_shelling_maximal_cliques`

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finsupp

/-! ### 1. Brugesser–Mani lower-hull shelling enumeration -/

section ShellingOrder
variable {n d : ℕ}

private def expRat (α : Fin n →₀ ℕ) : Fin n → ℚ := fun i ↦ (α i : ℚ)

private lemma expRat_injective : Function.Injective (expRat (n := n)) :=
  fun _ _ h ↦ Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

private lemma expRat_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n →₀ ℕ) :
    expRat (∑ x ∈ s, f x) = ∑ x ∈ s, expRat (f x) := by
  classical induction s using Finset.induction_on with
  | empty => ext; simp [expRat]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; ext; simp [expRat]

private lemma expRat_nsmul (k : ℕ) (α : Fin n →₀ ℕ) : expRat (k • α) = (k : ℚ) • expRat α := by
  ext; simp [expRat]

private def spanRat (B : Finset (Fin n →₀ ℕ)) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (expRat '' (B : Set (Fin n →₀ ℕ)))

private def vecSpan {B : Finset (Fin n →₀ ℕ)} (u : ↥B) : ↥(spanRat B) :=
  ⟨expRat u.val, Submodule.subset_span ⟨u.val, u.property, rfl⟩⟩

private lemma sum_support_smul_eq_univ {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    (∑ b ∈ a.support, a b • b.val) = ∑ b : ↥B, a b • b.val :=
  Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
    rw [Finsupp.notMem_support_iff.mp hb, zero_smul]

private lemma sum_support_weight_eq_univ (d : ℕ) {B : Finset (Fin n →₀ ℕ)} (a : ↥B →₀ ℕ) :
    (∑ b ∈ a.support, a b * sortQuadWeight n d b.val) = ∑ b : ↥B, a b * sortQuadWeight n d b.val :=
  Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
    rw [Finsupp.notMem_support_iff.mp hb, zero_mul]

private lemma linearIndependent_vecSpan_of_isClique (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : (sortedExpGraph B).IsClique (F : Set ↥B)) :
    LinearIndependent ℚ (fun u : ↥F ↦ vecSpan u.val) :=
  LinearIndependent.of_comp (spanRat B).subtype (linearIndependent_coe_rat_of_isClique
    (pos_of_isSortableExpFinset_nonempty hd hB hBne) hd hB.1 hF)

private lemma span_vecSpan_eq_top_of_maximal_isClique (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) :
    ⊤ ≤ Submodule.span ℚ (Set.range fun u : ↥F ↦ vecSpan u.val) := by
  rw [top_le_iff, eq_top_iff]; rintro ⟨v, hv⟩ _
  have hspan_eq : Submodule.span ℚ ((fun u : ↥B ↦ expRat u.val) '' (F : Set ↥B)) = spanRat B :=
    hB.span_coe_rat_eq_of_maximal_isClique hd hF
  have hvC : v ∈ Submodule.span ℚ ((fun u : ↥B ↦ expRat u.val) '' (F : Set ↥B)) :=
    hspan_eq.symm ▸ hv
  suffices ∀ z (hz : z ∈ Submodule.span ℚ ((fun u : ↥B ↦ expRat u.val) '' (F : Set ↥B))),
      (⟨z, hspan_eq.le hz⟩ : ↥(spanRat B)) ∈
        Submodule.span ℚ (Set.range fun u : ↥F ↦ vecSpan u.val) from this v hvC
  intro z hz; induction hz using Submodule.span_induction with
  | mem _ hw => obtain ⟨u, huF, rfl⟩ := hw; exact Submodule.subset_span ⟨⟨u, huF⟩, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c _ _ ihx => exact Submodule.smul_mem _ c ihx

private noncomputable def maxCliqueBasis (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) : Module.Basis ↥F ℚ ↥(spanRat B) :=
  Module.Basis.mk (linearIndependent_vecSpan_of_isClique hd hB hBne hF.1)
    (span_vecSpan_eq_top_of_maximal_isClique hd hB hF)

private lemma maxCliqueBasis_apply (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) (u : ↥F) :
    maxCliqueBasis hd hB hBne hF u = vecSpan u.val := Module.Basis.mk_apply _ _ u

private lemma maxCliqueBasis_coord_congr (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F₁ F₂ : Finset ↥B}
    (hF₁ : Maximal (sortedExpGraph B).IsClique (F₁ : Set ↥B))
    (hF₂ : Maximal (sortedExpGraph B).IsClique (F₂ : Set ↥B)) (heq : F₁ = F₂) (u : ↥F₁)
    (z : ↥(spanRat B)) :
    (maxCliqueBasis hd hB hBne hF₁).coord u z =
      (maxCliqueBasis hd hB hBne hF₂).coord ⟨u.val, heq ▸ u.property⟩ z := by subst heq; rfl

private noncomputable def heightMap (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) : ↥(spanRat B) →ₗ[ℚ] ℚ :=
  ∑ u : ↥F, (sortQuadWeight n d u.val.val : ℚ) • (maxCliqueBasis hd hB hBne hF).coord u

private lemma heightMap_apply (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) (z : ↥(spanRat B)) :
    heightMap hd hB hBne hF z =
      ∑ u : ↥F, (sortQuadWeight n d u.val.val : ℚ) * (maxCliqueBasis hd hB hBne hF).coord u z := by
  simp [heightMap, LinearMap.sum_apply]

private lemma heightMap_vecSpan_mem (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) (u : ↥F) :
    heightMap hd hB hBne hF (vecSpan u.val) = (sortQuadWeight n d u.val.val : ℚ) := by
  rw [heightMap_apply, ← maxCliqueBasis_apply hd hB hBne hF u]
  rw [Finset.sum_eq_single u (fun _ _ hvu ↦ by simp [Module.Basis.coord_apply, hvu.symm])
    (fun hnot ↦ absurd (Finset.mem_univ u) hnot)]
  simp [Module.Basis.coord_apply]

private lemma rat_clear_denom {ι : Type*} [Finite ι] (c : ι → ℚ) :
    ∃ (D : ℕ) (z : ι → ℤ), 0 < D ∧ ∀ i : ι, (D : ℚ) * c i = (z i : ℚ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let D : ℕ := ∏ i : ι, (c i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (c i).den_pos
  refine ⟨D, fun i ↦ (c i).num * ∏ j ∈ Finset.univ.erase i, (c j).den, hD, fun i ↦ ?_⟩
  have hd : (D : ℚ) = (c i).den * ∏ j ∈ Finset.univ.erase i, ((c j).den : ℚ) := by
    exact_mod_cast (Finset.mul_prod_erase Finset.univ (fun j ↦ (c j).den) (Finset.mem_univ i)).symm
  rw [hd, mul_assoc, mul_comm (_ : ℚ) (c i), ← mul_assoc, mul_comm ((c i).den : ℚ) (c i),
    Rat.mul_den_eq_num]; push_cast; rfl

private lemma sum_single_expRat_eq {B : Finset (Fin n →₀ ℕ)} {ι : Type*} [Fintype ι]
    (f : ι → ↥B) (g : ι → ℕ) :
    ∑ b : ↥B, expRat ((∑ i : ι, Finsupp.single (f i) (g i)) b • b.val) =
      ∑ i : ι, (g i : ℚ) • expRat (f i).val := by
  classical
  simp_rw [expRat_nsmul, sum_apply, Nat.cast_sum, Finset.sum_smul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single (f i) (fun _ hb ↦ by simp [hb.symm])]; simp

private lemma heightMap_lt_of_notMem (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) {β : ↥B} (hβ : β ∉ F) :
    heightMap hd hB hBne hF (vecSpan β) < (sortQuadWeight n d β.val : ℚ) := by
  classical
  let c : ↥F → ℚ := fun u ↦ (maxCliqueBasis hd hB hBne hF).coord u (vecSpan β)
  have hrepr : vecSpan β = ∑ u : ↥F, c u • vecSpan u.val := by
    simpa [c, maxCliqueBasis_apply] using ((maxCliqueBasis hd hB hBne hF).sum_repr (vecSpan β)).symm
  obtain ⟨D, z, hD_pos, hz⟩ := rat_clear_denom c
  let L : ℕ := (∑ u : ↥F, (z u).natAbs) + 1
  let m : ↥F → ℕ := fun u ↦ ((L : ℤ) + z u).toNat
  have hm_cast (u : ↥F) : (m u : ℚ) = (L : ℚ) + (D : ℚ) * c u := by
    have hzu_ge : 0 ≤ (L : ℤ) + z u := by
      have hle : (z u).natAbs ≤ ∑ v : ↥F, (z v).natAbs :=
        Finset.single_le_sum (f := fun v : ↥F ↦ (z v).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ u)
      have h1 : -((z u).natAbs : ℤ) ≤ z u := by
        have := neg_abs_le (z u); rwa [← Int.natCast_natAbs] at this
      have hL : L = (∑ v : ↥F, (z v).natAbs) + 1 := rfl
      rw [hL, Nat.cast_add, Nat.cast_one]; omega
    exact (by exact_mod_cast Int.toNat_of_nonneg hzu_ge : (m u : ℚ) = (L : ℚ) + z u).trans
      (by rw [hz u])
  let abad : ↥B →₀ ℕ := Finsupp.single β D + ∑ u ∈ F, Finsupp.single u L
  let agood : ↥B →₀ ℕ := ∑ u : ↥F, Finsupp.single u.val (m u)
  have hnot_cl : ¬ (sortedExpGraph B).IsClique (abad.support : Set ↥B) := fun hcl ↦ by
    have hF_sub : (F : Set ↥B) ⊆ (abad.support : Set ↥B) := fun u hu ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      simp only [abad, add_apply, sum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single u (fun _ _ hyu ↦ ite_eq_right hyu.symm) (fun h ↦ absurd hu h),
        ite_eq_left rfl]; omega
    exact hβ (hF.2 hcl hF_sub (by rw [Finset.mem_coe, Finsupp.mem_support_iff]; simp [abad]; omega))
  have hgood_cl : (sortedExpGraph B).IsClique (agood.support : Set ↥B) := hF.1.subset fun x hx ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx; by_contra hxF; apply hx
    simp only [agood, sum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun u _ ↦
      ite_eq_right fun (hxu : x = u.val) ↦ hxF (hxu.symm ▸ u.property)
  have hsum_eq : (∑ b ∈ agood.support, agood b • b.val) = ∑ b ∈ abad.support, abad b • b.val := by
    rw [sum_support_smul_eq_univ, sum_support_smul_eq_univ]; apply expRat_injective
    rw [expRat_sum, expRat_sum]
    have hgood_rat := sum_single_expRat_eq (B := B) (fun u : ↥F ↦ u.val) m
    have hbad_rat : ∑ b : ↥B, expRat (abad b • b.val) =
        (D : ℚ) • expRat β.val + ∑ u : ↥F, (L : ℚ) • expRat u.val.val := by
      simp_rw [expRat_nsmul, abad, add_apply, Nat.cast_add, add_smul,
        Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_eq_single β (fun _ hb ↦ by simp [hb.symm])]; simp
      · simp_rw [sum_apply, Nat.cast_sum, Finset.sum_smul]
        rw [Finset.sum_comm, ← Finset.sum_attach F]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [Fintype.sum_eq_single u.val (fun _ hbu ↦ by simp [hbu.symm])]; simp
    rw [hgood_rat, hbad_rat]; simp_rw [hm_cast, add_smul, Finset.sum_add_distrib]; rw [add_comm]
    congr 1; simp_rw [mul_smul, ← Finset.smul_sum]
    simpa [Submodule.coe_sum, Submodule.coe_smul, vecSpan] using
      congrArg ((D : ℚ) • ·) (congrArg Subtype.val hrepr).symm
  have hagood_eq := eq_of_isClique_of_sum_smul_eq hd hB.1 hgood_cl
    (hB.isClique_support_cliqueSort abad) (hsum_eq.trans (sum_smul_cliqueSort d abad).symm)
  have hw_lt : ((∑ b : ↥B, agood b * sortQuadWeight n d b.val : ℕ) : ℚ) <
      ((∑ b : ↥B, abad b * sortQuadWeight n d b.val : ℕ) : ℚ) := by
    exact_mod_cast (by
      rw [← sum_support_weight_eq_univ, ← sum_support_weight_eq_univ, hagood_eq]
      exact hB.sum_sortQuadWeight_cliqueSort_lt_of_not_isClique hnot_cl)
  have hgood_w : ((∑ b : ↥B, agood b * sortQuadWeight n d b.val : ℕ) : ℚ) =
      (∑ u : ↥F, (L : ℚ) * (sortQuadWeight n d u.val.val : ℚ)) +
        (D : ℚ) * heightMap hd hB hBne hF (vecSpan β) := by
    push_cast; simp_rw [agood, sum_apply, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : (∑ x : ↥F, ∑ y : ↥B, ((Finsupp.single x.val (m x)) y : ℚ) *
        (sortQuadWeight n d y.val : ℚ)) =
            ∑ u : ↥F, (m u : ℚ) * (sortQuadWeight n d u.val.val : ℚ) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Fintype.sum_eq_single u.val (fun _ hbu ↦ by simp [hbu.symm])]; simp
    rw [h1]; simp_rw [hm_cast, add_mul, Finset.sum_add_distrib, heightMap_apply, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ by dsimp [c]; ring
  have hbad_w : ((∑ b : ↥B, abad b * sortQuadWeight n d b.val : ℕ) : ℚ) =
      (D : ℚ) * (sortQuadWeight n d β.val : ℚ) +
        ∑ u : ↥F, (L : ℚ) * (sortQuadWeight n d u.val.val : ℚ) := by
    push_cast; simp_rw [abad, add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_eq_single β (fun _ hb ↦ by simp [hb.symm])]; simp
    · simp_rw [sum_apply, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_attach F]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [Fintype.sum_eq_single u.val (fun _ hbu ↦ by simp [hbu.symm])]; simp
  rw [hgood_w, hbad_w] at hw_lt
  have hD_rat : (0 : ℚ) < D := by exact_mod_cast hD_pos
  nlinarith

private lemma heightMap_le (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) (β : ↥B) :
    heightMap hd hB hBne hF (vecSpan β) ≤ (sortQuadWeight n d β.val : ℚ) := by
  by_cases hβ : β ∈ F
  · exact (heightMap_vecSpan_mem hd hB hBne hF ⟨β, hβ⟩).le
  · exact (heightMap_lt_of_notMem hd hB hBne hF hβ).le

private lemma exists_maximal_isClique_nonneg_coord (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) (v : ↥B → ℚ) (hv : ∀ b : ↥B, 0 ≤ v b) :
    ∃ F : Finset ↥B, ∃ hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B),
      ∀ u : ↥F, 0 ≤ (maxCliqueBasis hd hB hBne hF).coord u (∑ b : ↥B, v b • vecSpan b) := by
  classical
  obtain ⟨D, z, hD_pos, hz⟩ := rat_clear_denom v
  have hD_rat : (0 : ℚ) < D := by exact_mod_cast hD_pos
  let k : ↥B → ℕ := fun b ↦ (z b).toNat
  have hk_cast (b : ↥B) : (k b : ℚ) = (D : ℚ) * v b := by
    have hzb : 0 ≤ z b := by
      have : (0 : ℚ) ≤ (z b : ℚ) := by rw [← hz b]; exact mul_nonneg hD_rat.le (hv b)
      exact_mod_cast this
    exact (by exact_mod_cast Int.toNat_of_nonneg hzb : (k b : ℚ) = z b).trans (hz b).symm
  let a : ↥B →₀ ℕ := ∑ b : ↥B, Finsupp.single b (k b); let aStar := cliqueSort d a
  obtain ⟨F, hsubF, hF⟩ := (sortedExpGraph B).exists_maximal_isClique_superset
    (hB.isClique_support_cliqueSort a)
  refine ⟨F, hF, fun u ↦ ?_⟩
  have hsum := sum_smul_cliqueSort d a; rw [sum_support_smul_eq_univ a] at hsum
  have hrat := congrArg expRat hsum; rw [expRat_sum, expRat_sum] at hrat
  have ha_rat : ∑ b : ↥B, expRat (a b • b.val) = ∑ b : ↥B, ((D : ℚ) * v b) • expRat b.val :=
    Finset.sum_congr rfl fun b _ ↦ by
      rw [expRat_nsmul, ← hk_cast b]; congr 2
      simp only [a, sum_apply, Finsupp.single_apply]
      rw [Fintype.sum_eq_single b (fun _ hcb ↦ ite_eq_right hcb.symm), ite_eq_left rfl]
  have haStar_rat : ∑ b ∈ aStar.support, expRat (aStar b • b.val) =
      ∑ w : ↥F, (aStar w.val : ℚ) • expRat w.val.val := by
    simp_rw [expRat_nsmul]
    rw [Finset.univ_eq_attach, Finset.sum_attach F (fun b ↦ (aStar b : ℚ) • expRat b.val)]
    refine Finset.sum_subset (fun b hb ↦ hsubF hb) fun b _ hbnot ↦ by
      rw [Finsupp.notMem_support_iff.mp hbnot, Nat.cast_zero, zero_smul]
  rw [ha_rat, haStar_rat] at hrat
  have hspan_eq : ∑ b : ↥B, v b • vecSpan b =
      ∑ w : ↥F, ((aStar w.val : ℚ) / (D : ℚ)) • maxCliqueBasis hd hB hBne hF w := by
    ext i
    simp only [maxCliqueBasis_apply, Submodule.coe_sum, Submodule.coe_smul, vecSpan,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    have hi := congrFun hrat i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    have hD_ne : (D : ℚ) ≠ 0 := hD_rat.ne'
    calc ∑ x : ↥B, v x * expRat x.val i
        = (D : ℚ)⁻¹ * ∑ x : ↥B, ((D : ℚ) * v x) * expRat x.val i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            symm
            calc (D : ℚ)⁻¹ * (((D : ℚ) * v x) * expRat x.val i)
                = ((D : ℚ)⁻¹ * (D : ℚ)) * (v x * expRat x.val i) := by ring
              _ = v x * expRat x.val i := by rw [inv_mul_cancel₀ hD_ne, one_mul]
      _ = (D : ℚ)⁻¹ * ∑ w : ↥F, (aStar w.val : ℚ) * expRat w.val.val i := by rw [hi]
      _ = ∑ w : ↥F, (aStar w.val : ℚ) * (D : ℚ)⁻¹ * expRat w.val.val i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hspan_eq, map_sum, Finset.sum_eq_single u
    (fun _ _ hwu ↦ by simp [Module.Basis.coord_apply, hwu.symm])
    (fun h ↦ absurd (Finset.mem_univ u) h)]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  exact div_nonneg (Nat.cast_nonneg _) hD_rat.le

private lemma subset_of_isClique_rat_nonneg_repr (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) {F₁ F₂ : Finset ↥B}
    (hF₁ : (sortedExpGraph B).IsClique (F₁ : Set ↥B))
    (hF₂ : (sortedExpGraph B).IsClique (F₂ : Set ↥B))
    (c₁ : ↥F₁ → ℚ) (c₂ : ↥F₂ → ℚ) (hc₁ : ∀ u, 0 ≤ c₁ u) (hc₂ : ∀ w, 0 ≤ c₂ w)
    (hsum : ∑ u : ↥F₁, c₁ u • vecSpan u.val = ∑ w : ↥F₂, c₂ w • vecSpan w.val) :
    ∀ u : ↥F₁, 0 < c₁ u → u.val ∈ F₂ := by
  classical
  let both : ↥F₁ ⊕ ↥F₂ → ℚ := Sum.elim c₁ c₂
  obtain ⟨D, z, hD_pos, hz⟩ := rat_clear_denom both
  have hD_rat : (0 : ℚ) < D := by exact_mod_cast hD_pos
  let k₁ : ↥F₁ → ℕ := fun u ↦ (z (.inl u)).toNat
  let k₂ : ↥F₂ → ℕ := fun w ↦ (z (.inr w)).toNat
  have hk₁ (u : ↥F₁) : (k₁ u : ℚ) = (D : ℚ) * c₁ u := by
    have hnn : 0 ≤ z (.inl u) := by
      have : (0 : ℚ) ≤ z (.inl u) := (hz (.inl u)).symm ▸ mul_nonneg hD_rat.le (hc₁ u)
      exact_mod_cast this
    exact (by exact_mod_cast Int.toNat_of_nonneg hnn : (k₁ u : ℚ) = z (.inl u)).trans
      (hz (.inl u)).symm
  have hk₂ (w : ↥F₂) : (k₂ w : ℚ) = (D : ℚ) * c₂ w := by
    have hnn : 0 ≤ z (.inr w) := by
      have : (0 : ℚ) ≤ z (.inr w) := (hz (.inr w)).symm ▸ mul_nonneg hD_rat.le (hc₂ w)
      exact_mod_cast this
    exact (by exact_mod_cast Int.toNat_of_nonneg hnn : (k₂ w : ℚ) = z (.inr w)).trans
      (hz (.inr w)).symm
  let a₁ : ↥B →₀ ℕ := ∑ u : ↥F₁, Finsupp.single u.val (k₁ u)
  let a₂ : ↥B →₀ ℕ := ∑ w : ↥F₂, Finsupp.single w.val (k₂ w)
  have ha₁_sub : a₁.support ⊆ F₁ := fun x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx; by_contra hxF; apply hx
    simp only [a₁, sum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun u _ ↦
      ite_eq_right fun (hxu : x = u.val) ↦ hxF (hxu.symm ▸ u.property)
  have ha₂_sub : a₂.support ⊆ F₂ := fun x hx ↦ by
    rw [Finsupp.mem_support_iff] at hx; by_contra hxF; apply hx
    simp only [a₂, sum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun w _ ↦
      ite_eq_right fun (hxw : x = w.val) ↦ hxF (hxw.symm ▸ w.property)
  have ha_eq : a₁ = a₂ := eq_of_isClique_of_sum_smul_eq hd hB.1
    (hF₁.subset (Finset.coe_subset.mpr ha₁_sub)) (hF₂.subset (Finset.coe_subset.mpr ha₂_sub)) <| by
    rw [sum_support_smul_eq_univ, sum_support_smul_eq_univ]; apply expRat_injective
    rw [expRat_sum, expRat_sum, sum_single_expRat_eq (fun u : ↥F₁ ↦ u.val) k₁,
      sum_single_expRat_eq (fun w : ↥F₂ ↦ w.val) k₂]
    simp_rw [hk₁, hk₂, mul_smul, ← Finset.smul_sum]
    have hval := congrArg (fun z : ↥(spanRat B) ↦ (D : ℚ) • z.val) hsum
    simpa [Submodule.coe_sum, Submodule.coe_smul, vecSpan] using hval
  intro u hu_pos
  have ha₁_pos : a₁ u.val ≠ 0 := by
    have hk_pos : (0 : ℚ) < k₁ u := by rw [hk₁]; exact mul_pos hD_rat hu_pos
    have hge : 1 ≤ k₁ u := by
      have h1 : (0 : ℚ) < (k₁ u : ℚ) := hk_pos
      have h2 : 0 < k₁ u := by exact_mod_cast h1
      omega
    have hne : a₁ u.val = k₁ u := by
      simp only [a₁, sum_apply, Finsupp.single_apply]
      rw [Fintype.sum_eq_single u (fun _ hvu ↦ ite_eq_right fun h ↦ hvu (Subtype.ext h.symm)),
        ite_eq_left rfl]
    omega
  exact ha₂_sub (Finsupp.mem_support_iff.mpr (ha_eq ▸ ha₁_pos))

private lemma exists_maximal_isClique_inter_eq_erase (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) {F : Finset ↥B}
    (hF : Maximal (sortedExpGraph B).IsClique (F : Set ↥B)) (y₀ : ↥F)
    (w : ↥B → ℚ) (hw : ∀ b : ↥B, 0 ≤ w b)
    (hy₀_neg : (maxCliqueBasis hd hB hBne hF).coord y₀ (∑ b : ↥B, w b • vecSpan b) < 0) :
    ∃ F' : Finset ↥B, ∃ hF' : Maximal (sortedExpGraph B).IsClique (F' : Set ↥B),
      F' ∩ F = F.erase y₀.val ∧
        heightMap hd hB hBne hF (∑ b : ↥B, w b • vecSpan b) <
          heightMap hd hB hBne hF' (∑ b : ↥B, w b • vecSpan b) := by
  classical
  set q := ∑ b : ↥B, w b • vecSpan b; let BF := maxCliqueBasis hd hB hBne hF
  let τStar : ℚ := 1 / (- BF.coord y₀ q)
  have hτ_pos : 0 < τStar := div_pos one_pos (neg_pos.mpr hy₀_neg)
  have hτ_cancel : 1 + τStar * BF.coord y₀ q = 0 := by
    have hne : BF.coord y₀ q ≠ 0 := hy₀_neg.ne
    dsimp [τStar]; rw [div_mul_eq_mul_div, one_mul, div_neg, div_self hne]; ring
  let M : ℕ := (∑ u : ↥F, (τStar * BF.coord u q).num.natAbs) + 2
  have hM_ge (u : ↥F) : 1 ≤ (M : ℚ) + τStar * BF.coord u q := by
    set x := τStar * BF.coord u q
    have hx_ge : - (x.num.natAbs : ℚ) ≤ x := by
      have hden : (1 : ℚ) ≤ x.den := by exact_mod_cast x.den_pos
      have hnum_z : -((x.num.natAbs : ℕ) : ℤ) ≤ x.num := by
        have := neg_abs_le x.num; rwa [← Int.natCast_natAbs] at this
      have hnum_q : - (x.num.natAbs : ℚ) ≤ x.num := by
        simpa only [Int.cast_neg, Int.cast_natCast] using Int.cast_mono (R := ℚ) hnum_z
      have hnn : (0 : ℚ) ≤ (x.num.natAbs : ℚ) := Nat.cast_nonneg _
      have hmul := Rat.mul_den_eq_num x
      nlinarith
    have hle_sum := Finset.single_le_sum
      (f := fun v : ↥F ↦ ((τStar * BF.coord v q).num.natAbs : ℚ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ u)
    have hM_cast : (M : ℚ) = (∑ v : ↥F, ((τStar * BF.coord v q).num.natAbs : ℚ)) + 2 := by
      dsimp [M]; push_cast; rfl
    linarith
  let basePt : ↥(spanRat B) := vecSpan y₀.val + ∑ u ∈ F.erase y₀.val, (M : ℚ) • vecSpan u
  let ray : ℚ → ↥(spanRat B) := fun τ ↦ basePt + τ • q
  have hcoord_base_y₀ : BF.coord y₀ basePt = 1 := by
    simp only [basePt, map_add, map_sum, map_smul, smul_eq_mul]
    have h1 : BF.coord y₀ (vecSpan y₀.val) = 1 := by
      rw [← maxCliqueBasis_apply hd hB hBne hF y₀]; simp [BF, Module.Basis.coord_apply]
    have h2 : ∑ u ∈ F.erase y₀.val, (M : ℚ) * BF.coord y₀ (vecSpan u) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        obtain ⟨huy, huF⟩ := Finset.mem_erase.mp hu
        have hne : (⟨u, huF⟩ : ↥F) ≠ y₀ := fun h ↦ huy (congrArg Subtype.val h)
        rw [← maxCliqueBasis_apply hd hB hBne hF ⟨u, huF⟩]
        simp [BF, Module.Basis.coord_apply, hne.symm]
    rw [h1, h2, add_zero]
  have hcoord_base_other {u : ↥F} (huy : u ≠ y₀) : BF.coord u basePt = M := by
    simp only [basePt, map_add, map_sum, map_smul, smul_eq_mul]
    have h1 : BF.coord u (vecSpan y₀.val) = 0 := by
      rw [← maxCliqueBasis_apply hd hB hBne hF y₀]; simp [BF, Module.Basis.coord_apply, huy]
    have hu_er : u.val ∈ F.erase y₀.val :=
        Finset.mem_erase.mpr ⟨fun h ↦ huy (Subtype.ext h), u.property⟩
    rw [h1, zero_add, Finset.sum_eq_single u.val (fun x hx hxu ↦ ?_) (fun h ↦ absurd hu_er h)]
    · rw [← maxCliqueBasis_apply hd hB hBne hF u]; simp [BF, Module.Basis.coord_apply]
    · obtain ⟨_, hxF⟩ := Finset.mem_erase.mp hx
      have hne : (⟨x, hxF⟩ : ↥F) ≠ u := fun h ↦ hxu (congrArg Subtype.val h)
      rw [← maxCliqueBasis_apply hd hB hBne hF ⟨x, hxF⟩]
      simp [BF, Module.Basis.coord_apply, hne.symm]
  let 𝓜 : Finset (Finset ↥B) :=
    Finset.univ.filter fun K : Finset ↥B ↦ Maximal (sortedExpGraph B).IsClique (K : Set ↥B)
  have hex_seq (m : ℕ) : ∃ K ∈ 𝓜, ∀ (hK : Maximal (sortedExpGraph B).IsClique (K : Set ↥B))
      (u : ↥K), 0 ≤ (maxCliqueBasis hd hB hBne hK).coord u (ray (τStar + 1 / ((m : ℚ) + 1))) := by
    set τm := τStar + 1 / ((m : ℚ) + 1); have hτm_pos : 0 < τm := add_pos hτ_pos (by positivity)
    let vm : ↥B → ℚ := fun b ↦
      (if b = y₀.val then 1 else 0) + (if b ∈ F.erase y₀.val then (M : ℚ) else 0) + τm * w b
    have hvm_nonneg (b : ↥B) : 0 ≤ vm b := add_nonneg (add_nonneg
      (by split_ifs <;> norm_num) (by split_ifs; exacts [Nat.cast_nonneg M, le_rfl]))
      (mul_nonneg hτm_pos.le (hw b))
    have hvm_sum : ∑ b : ↥B, vm b • vecSpan b = ray τm := by
      simp_rw [vm, add_smul, Finset.sum_add_distrib]; dsimp only [ray, basePt, q]; congr 1
      · congr 1
        · rw [Fintype.sum_eq_single y₀.val (fun b hb ↦ by simp [hb])]; simp
        · rw [← Finset.sum_subset (Finset.subset_univ (F.erase y₀.val)) (fun _ _ hb ↦ by simp [hb])]
          exact Finset.sum_congr rfl fun _ hb ↦ by simp [hb]
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]
    obtain ⟨K, hK, hcoord⟩ := exists_maximal_isClique_nonneg_coord hd hB hBne vm hvm_nonneg
    rw [hvm_sum] at hcoord
    exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩, fun _ u ↦ hcoord u⟩
  choose Fm hFm_mem hFm_coord using hex_seq
  have hpig : ∃ F' ∈ 𝓜, ∀ N : ℕ, ∃ m ≥ N, Fm m = F' := by
    by_contra! hfin; choose N_fn hN_fn using fun K : ↥𝓜 ↦ hfin K.val K.property
    let Mbig : ℕ := ∑ K : ↥𝓜, N_fn K; let K₀ : ↥𝓜 := ⟨Fm Mbig, hFm_mem Mbig⟩
    exact hN_fn K₀ Mbig (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ K₀)) rfl
  obtain ⟨F', hF'_mem, hF'_inf⟩ := hpig
  have hF' : Maximal (sortedExpGraph B).IsClique (F' : Set ↥B) := (Finset.mem_filter.mp hF'_mem).2
  have hFm_F' {m : ℕ} (hm_eq : Fm m = F') (u : ↥F') :
      0 ≤ (maxCliqueBasis hd hB hBne hF').coord u (ray (τStar + 1 / ((m : ℚ) + 1))) := by
    have hK := (Finset.mem_filter.mp (hFm_mem m)).2
    have hc := hFm_coord m hK ⟨u.val, hm_eq.symm ▸ u.property⟩
    rwa [maxCliqueBasis_coord_congr hd hB hBne hK hF' hm_eq] at hc
  have hF'_ne_F : F' ≠ F := fun heq ↦ by
    obtain ⟨m, -, hm_eq⟩ := hF'_inf 0
    have hnonneg := hFm_F' hm_eq ⟨y₀.val, heq ▸ y₀.property⟩
    rw [maxCliqueBasis_coord_congr hd hB hBne hF' hF heq] at hnonneg
    have heval : BF.coord y₀ (ray (τStar + 1 / ((m : ℚ) + 1))) < 0 := by
      simp only [ray, map_add, map_smul, smul_eq_mul, hcoord_base_y₀]
      have hpos : (0 : ℚ) < 1 / ((m : ℚ) + 1) := by positivity
      nlinarith
    linarith
  let BF' := maxCliqueBasis hd hB hBne hF'
  have hcoord_F'_nonneg (w' : ↥F') : 0 ≤ BF'.coord w' (ray τStar) := by
    by_contra! hneg; set δ := - BF'.coord w' (ray τStar)
    have hδ_pos : 0 < δ := neg_pos.mpr hneg; set Cval := |BF'.coord w' q|
    let N₀ : ℕ := (Cval / δ).num.natAbs + 1; obtain ⟨m, hm_ge, hm_eq⟩ := hF'_inf N₀
    have hm_nonneg : 0 ≤ BF'.coord w' (ray (τStar + 1 / ((m : ℚ) + 1))) := hFm_F' hm_eq w'
    have hlin : BF'.coord w' (ray (τStar + 1 / ((m : ℚ) + 1))) =
        -δ + (1 / ((m : ℚ) + 1)) * BF'.coord w' q := by
      have hray : ray (τStar + 1 / ((m : ℚ) + 1)) = ray τStar + (1 / ((m : ℚ) + 1)) • q := by
        dsimp only [ray]; rw [add_smul, ← add_assoc]
      rw [hray, map_add, map_smul, smul_eq_mul]; dsimp only [δ]; ring
    have hN₀_gt : Cval / δ < (m : ℚ) + 1 := by
      have h1 : Cval / δ ≤ ((Cval / δ).num.natAbs : ℚ) := by
        have hden : (1 : ℚ) ≤ (Cval / δ).den := by exact_mod_cast (Cval / δ).den_pos
        have hnum_z : (Cval / δ).num ≤ ((Cval / δ).num.natAbs : ℤ) := by
          rw [Int.natCast_natAbs]; exact le_abs_self _
        have hnum : ((Cval / δ).num : ℚ) ≤ ((Cval / δ).num.natAbs : ℚ) := by
          simpa only [Int.cast_natCast] using Int.cast_mono (R := ℚ) hnum_z
        have h0 : 0 ≤ Cval / δ := div_nonneg (abs_nonneg _) hδ_pos.le
        have hmul := Rat.mul_den_eq_num (Cval / δ)
        nlinarith
      have h2 : ((Cval / δ).num.natAbs : ℚ) + 1 ≤ (m : ℚ) + 1 := by
        have : N₀ ≤ m := hm_ge; dsimp [N₀] at this; exact_mod_cast Nat.le_succ_of_le this
      linarith
    have hprod_lt : (1 / ((m : ℚ) + 1)) * BF'.coord w' q < δ := by
      have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
      have hmul1 : (1 / ((m : ℚ) + 1)) * BF'.coord w' q ≤ Cval / ((m : ℚ) + 1) := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (le_abs_self _) hm1_pos.le
      have hmul2 : Cval / ((m : ℚ) + 1) < δ := by
        rw [div_lt_iff₀ hm1_pos]; have := (div_lt_iff₀ hδ_pos).mp hN₀_gt; linarith
      exact hmul1.trans_lt hmul2
    linarith
  let cF : ↥F → ℚ := fun u ↦ BF.coord u (ray τStar)
  let cF' : ↥F' → ℚ := fun w' ↦ BF'.coord w' (ray τStar)
  have hcF_y₀ : cF y₀ = 0 := by
    simp only [cF, ray, map_add, map_smul, smul_eq_mul, hcoord_base_y₀, hτ_cancel]
  have hcF_pos {u : ↥F} (hu : u ≠ y₀) : 1 ≤ cF u := by
    simp only [cF, ray, map_add, map_smul, smul_eq_mul, hcoord_base_other hu]; exact hM_ge u
  have hcF_nn (u : ↥F) : 0 ≤ cF u := by
    by_cases hu : u = y₀; · rw [hu, hcF_y₀]
    · linarith [hcF_pos hu]
  have hsum_ray : ∑ u : ↥F, cF u • vecSpan u.val = ∑ w' : ↥F', cF' w' • vecSpan w'.val := by
    have h1 : ∑ u : ↥F, cF u • vecSpan u.val = ray τStar := by
      simpa [cF, BF, maxCliqueBasis_apply] using BF.sum_repr (ray τStar)
    have h2 : ∑ w' : ↥F', cF' w' • vecSpan w'.val = ray τStar := by
      simpa [cF', BF', maxCliqueBasis_apply] using BF'.sum_repr (ray τStar)
    exact h1.trans h2.symm
  have herase_sub_F' : F.erase y₀.val ⊆ F' := fun x hx ↦ by
    obtain ⟨hxy, hxF⟩ := Finset.mem_erase.mp hx
    exact subset_of_isClique_rat_nonneg_repr hd hB hF.1 hF'.1 cF cF' hcF_nn hcoord_F'_nonneg
      hsum_ray ⟨x, hxF⟩ (lt_of_lt_of_le zero_lt_one (hcF_pos fun h ↦ hxy (congrArg Subtype.val h)))
  have hy₀_not_F' : y₀.val ∉ F' := fun hy₀F' ↦ hF'_ne_F <| Finset.Subset.antisymm
    (hF.2 hF'.1 fun x hx ↦ if hxy : x = y₀.val then hxy ▸ hy₀F'
      else herase_sub_F' (Finset.mem_erase.mpr ⟨hxy, hx⟩))
    (fun x hx ↦ if hxy : x = y₀.val then hxy ▸ hy₀F'
      else herase_sub_F' (Finset.mem_erase.mpr ⟨hxy, hx⟩))
  have hinter_eq : F' ∩ F = F.erase y₀.val := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxF', hxF⟩ ↦ ⟨fun hxy ↦ hy₀_not_F' (hxy ▸ hxF'), hxF⟩,
      fun ⟨hxy, hxF⟩ ↦ ⟨herase_sub_F' (Finset.mem_erase.mpr ⟨hxy, hxF⟩), hxF⟩⟩
  refine ⟨F', hF', hinter_eq, ?_⟩
  have hq_repr : q = ∑ u : ↥F, BF.coord u q • vecSpan u.val := by
    simpa [BF, maxCliqueBasis_apply] using (BF.sum_repr q).symm
  have hdiff : heightMap hd hB hBne hF' q - heightMap hd hB hBne hF q =
      (heightMap hd hB hBne hF' (vecSpan y₀.val) - (sortQuadWeight n d y₀.val.val : ℚ)) *
        BF.coord y₀ q := by
    conv_lhs => rw [hq_repr, map_sum, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single y₀ (fun u _ huy ↦ by
        have huF' : u.val ∈ F' :=
          herase_sub_F' (Finset.mem_erase.mpr ⟨fun h ↦ huy (Subtype.ext h), u.property⟩)
        simp only [map_smul, smul_eq_mul, heightMap_vecSpan_mem hd hB hBne hF u,
          heightMap_vecSpan_mem hd hB hBne hF' ⟨u.val, huF'⟩, sub_self])
      (fun h ↦ absurd (Finset.mem_univ y₀) h)]
    simp only [map_smul, smul_eq_mul, heightMap_vecSpan_mem hd hB hBne hF y₀]; ring
  have hpos_prod := mul_pos_of_neg_of_neg
    (sub_neg.mpr (heightMap_lt_of_notMem hd hB hBne hF' hy₀_not_F')) hy₀_neg
  linarith

private lemma exists_positive_separating_point (hd : 1 ≤ d) {B : Finset (Fin n →₀ ℕ)}
    (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) :
    ∃ w : ↥B → ℚ, (∀ b : ↥B, 0 < w b) ∧
      ∀ (F₁ : Finset ↥B) (hF₁ : Maximal (sortedExpGraph B).IsClique (F₁ : Set ↥B))
        (F₂ : Finset ↥B) (hF₂ : Maximal (sortedExpGraph B).IsClique (F₂ : Set ↥B)), F₁ ≠ F₂ →
        heightMap hd hB hBne hF₁ (∑ b : ↥B, w b • vecSpan b) ≠
          heightMap hd hB hBne hF₂ (∑ b : ↥B, w b • vecSpan b) := by
  classical
  let 𝓜 : Finset (Finset ↥B) :=
    Finset.univ.filter fun K : Finset ↥B ↦ Maximal (sortedExpGraph B).IsClique (K : Set ↥B)
  let e : Fin B.card ≃ ↥B := (finCongr (Fintype.card_coe B).symm).trans (Fintype.equivFin ↥B).symm
  let polyPair (F₁ F₂ : ↥𝓜) : Polynomial ℚ :=
    ∑ i : Fin B.card, Polynomial.C
      (heightMap hd hB hBne (Finset.mem_filter.mp F₁.property).2 (vecSpan (e i)) -
        heightMap hd hB hBne (Finset.mem_filter.mp F₂.property).2 (vecSpan
            (e i))) * Polynomial.X ^ i.val
  have hpoly_ne (F₁ F₂ : ↥𝓜) (hne : F₁ ≠ F₂) : polyPair F₁ F₂ ≠ 0 := by
    obtain ⟨β, hβ₂, hβ₁⟩ := Finset.not_subset.mp fun hsub ↦
      hne (Subtype.ext (Finset.Subset.antisymm
        ((Finset.mem_filter.mp F₂.property).2.2 (Finset.mem_filter.mp F₁.property).2.1 hsub) hsub))
    let i₀ := e.symm β; intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff i₀.val) h0
    dsimp only [polyPair] at hc; rw [← Polynomial.lcoeff_apply, map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single i₀ (fun _ _ hji ↦ ite_eq_right fun hv ↦ hji (Fin.ext hv.symm))
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ite_eq_left rfl, Polynomial.coeff_zero,
      Equiv.apply_symm_apply] at hc
    have hlt := heightMap_lt_of_notMem hd hB hBne (Finset.mem_filter.mp F₁.property).2 hβ₁
    rw [heightMap_vecSpan_mem hd hB hBne
        (Finset.mem_filter.mp F₂.property).2 ⟨β, hβ₂⟩] at hc; linarith
  let P := ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (↥𝓜 × ↥𝓜)).filter (fun p ↦ p.1 ≠ p.2),
    polyPair p.1 p.2
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦
    hpoly_ne p.1 p.2 (Finset.mem_filter.mp hp).2
  let s : ℚ := (∑ x ∈ P.roots.toFinset, |x|) + 1
  have hs_pos : 0 < s := by
    have : 0 ≤ ∑ x ∈ P.roots.toFinset, |x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [s]; linarith
  have hs_not_root : s ∉ P.roots.toFinset := fun hmem ↦ by
    have hle := Finset.single_le_sum (f := fun x : ℚ ↦ |x|) (fun _ _ ↦ abs_nonneg _) hmem
    have hs_abs := le_abs_self s; dsimp [s] at hs_abs; linarith
  refine ⟨fun b ↦ s ^ (e.symm b).val, fun b ↦ pow_pos hs_pos _, fun F₁ hF₁ F₂ hF₂ hne hval_eq ↦ ?_⟩
  let m₁ : ↥𝓜 := ⟨F₁, Finset.mem_filter.mpr ⟨Finset.mem_univ F₁, hF₁⟩⟩
  let m₂ : ↥𝓜 := ⟨F₂, Finset.mem_filter.mpr ⟨Finset.mem_univ F₂, hF₂⟩⟩
  have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg Subtype.val h)
  apply hs_not_root; rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
  dsimp only [P]; rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (i := (m₁, m₂)) (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hm_ne⟩) ?_
  dsimp only [polyPair]; rw [← Polynomial.coe_evalRingHom, map_sum]
  simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have heval_eq : ∑ x : Fin B.card,
      (heightMap hd hB hBne (Finset.mem_filter.mp m₁.property).2 (vecSpan (e x)) -
        heightMap hd hB hBne (Finset.mem_filter.mp m₂.property).2 (vecSpan (e x))) * s ^ x.val =
      heightMap hd hB hBne hF₁ (∑ b : ↥B, s ^ (e.symm b).val • vecSpan b) -
        heightMap hd hB hBne hF₂ (∑ b : ↥B, s ^ (e.symm b).val • vecSpan b) := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp only [Equiv.symm_apply_apply, map_smul, smul_eq_mul]; ring
  rw [heval_eq, hval_eq, sub_self]

/-- **Brugesser–Mani lower-hull shelling of maximal cliques.** For `1 ≤ d` and any nonempty
`d`-sortable finite exponent set `B`, the inclusion-maximal cliques of `sortedExpGraph B` admit a
shelling enumeration `F : Fin t → Finset ↥B` (`0 < t`) satisfying both the shelling overlap
property and weak-to-stronger intersection containment. -/
theorem IsSortableExpFinset.exists_shelling_maximal_cliques (hd : 1 ≤ d)
    {B : Finset (Fin n →₀ ℕ)} (hB : IsSortableExpFinset d B) (hBne : B.Nonempty) :
    ∃ t > 0, ∃ F : Fin t → Finset ↥B, Function.Injective F ∧
      (∀ j : Fin t, Maximal (sortedExpGraph B).IsClique (F j : Set ↥B)) ∧
      (∀ S : Finset ↥B, (sortedExpGraph B).IsClique (S : Set ↥B) → ∃ j : Fin t, S ⊆ F j) ∧
      (∀ j : Fin t, 0 < j.val → ∃ v ∈ F j, ∃ k < j, F k ∩ F j = (F j).erase v) ∧
      (∀ i j : Fin t, i < j → ∃ v ∈ F j, ∃ k < j,
        F k ∩ F j = (F j).erase v ∧ F i ∩ F j ⊆ F k ∩ F j) := by
  classical
  let 𝓜 : Finset (Finset ↥B) :=
    Finset.univ.filter fun K : Finset ↥B ↦ Maximal (sortedExpGraph B).IsClique (K : Set ↥B)
  obtain ⟨C₀, _, hC₀⟩ := (sortedExpGraph B).exists_maximal_isClique_superset
    (S := (∅ : Finset ↥B)) (by simp)
  let t := 𝓜.card
  have ht : 0 < t := Finset.card_pos.mpr ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_univ C₀, hC₀⟩⟩
  obtain ⟨w, hw_pos, hw_sep⟩ := exists_positive_separating_point hd hB hBne
  set p := ∑ b : ↥B, w b • vecSpan b
  let φ : ↥𝓜 → ℚ := fun K ↦ - heightMap hd hB hBne (Finset.mem_filter.mp K.property).2 p
  have hφ_inj : Function.Injective φ := fun K₁ K₂ h ↦ by
    by_contra hne; exact hw_sep K₁.val (Finset.mem_filter.mp K₁.property).2 K₂.val
      (Finset.mem_filter.mp K₂.property).2 (fun heq ↦ hne (Subtype.ext heq)) (neg_inj.mp h)
  let Sval : Finset ℚ := Finset.univ.image φ
  have hSval_card : Sval.card = t := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe]
  let oIso : Fin t ≃o ↥Sval := Sval.orderIsoOfFin hSval_card
  have hmem_img (j : Fin t) : ∃ K : ↥𝓜, φ K = (oIso j).val := by
    simpa only [Sval, Finset.mem_image, Finset.mem_univ, true_and] using (oIso j).property
  let seqM : Fin t → ↥𝓜 := fun j ↦ (hmem_img j).choose
  have hseqM_val (j : Fin t) : φ (seqM j) = (oIso j).val := (hmem_img j).choose_spec
  have hseqM_inj : Function.Injective seqM := fun j₁ j₂ h ↦
    oIso.injective (Subtype.ext ((hseqM_val j₁).symm.trans (congrArg φ h |>.trans (hseqM_val j₂))))
  have hseqM_bij : Function.Bijective seqM :=
    (Fintype.bijective_iff_injective_and_card seqM).mpr
      ⟨hseqM_inj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  let F : Fin t → Finset ↥B := fun j ↦ (seqM j).val
  have hF_max (j : Fin t) := (Finset.mem_filter.mp (seqM j).property).2
  have hheight_lt {i j : Fin t} (hij : i < j) :
      heightMap hd hB hBne (hF_max j) p < heightMap hd hB hBne (hF_max i) p := by
    have hlt : (oIso i).val < (oIso j).val := oIso.strictMono hij
    rw [← hseqM_val i, ← hseqM_val j] at hlt; exact neg_lt_neg_iff.mp hlt
  have hstep {j : Fin t} (v : ↥(F j))
      (hv_neg : (maxCliqueBasis hd hB hBne (hF_max j)).coord v p < 0) :
      ∃ k < j, F k ∩ F j = (F j).erase v.val := by
    obtain ⟨F', hF', hinter, hlt⟩ := exists_maximal_isClique_inter_eq_erase hd hB hBne
      (hF_max j) v w (fun b ↦ (hw_pos b).le) hv_neg
    obtain ⟨k, hk_eq⟩ := hseqM_bij.2 ⟨F', Finset.mem_filter.mpr ⟨Finset.mem_univ F', hF'⟩⟩
    have hFk : F k = F' := congrArg Subtype.val hk_eq; subst hFk
    refine ⟨k, ?_, hinter⟩; by_contra! hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt_kj
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hheight_lt hlt_kj)
  refine ⟨t, ht, F, fun _ _ h ↦ hseqM_inj (Subtype.ext h), hF_max, fun S hS ↦ ?_, fun j hj ↦ ?_,
    fun i j hij ↦ ?_⟩
  · obtain ⟨C, hSC, hC⟩ := (sortedExpGraph B).exists_maximal_isClique_superset hS
    obtain ⟨j, hj⟩ := hseqM_bij.2 ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩⟩
    have hFC : F j = C := congrArg Subtype.val hj
    exact ⟨j, hFC.symm ▸ hSC⟩
  · have hlt0 := hheight_lt (Fin.lt_def.mpr hj : (⟨0, ht⟩ : Fin t) < j)
    have hex_neg : ∃ v : ↥(F j), (maxCliqueBasis hd hB hBne (hF_max j)).coord v p < 0 := by
      by_contra! hall_nn; let BFj := maxCliqueBasis hd hB hBne (hF_max j)
      have hp_repr : p = ∑ v : ↥(F j), BFj.coord v p • vecSpan v.val := by
        simpa [BFj, maxCliqueBasis_apply] using (BFj.sum_repr p).symm
      have hle : heightMap hd hB hBne (hF_max ⟨0, ht⟩) p ≤ heightMap hd hB hBne (hF_max j) p := by
        conv_lhs => rw [hp_repr, map_sum]
        rw [heightMap_apply]
        refine Finset.sum_le_sum fun v _ ↦ ?_; rw [map_smul, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (heightMap_le hd hB hBne (hF_max ⟨0, ht⟩) v.val)
            (hall_nn v)
      linarith
    obtain ⟨v, hv_neg⟩ := hex_neg; obtain ⟨k, hkj, hinter⟩ := hstep v hv_neg
    exact ⟨v.val, v.property, k, hkj, hinter⟩
  · have hlt_ij := hheight_lt hij; let BFj := maxCliqueBasis hd hB hBne (hF_max j)
    have hp_repr : p = ∑ v : ↥(F j), BFj.coord v p • vecSpan v.val := by
      simpa [BFj, maxCliqueBasis_apply] using (BFj.sum_repr p).symm
    have hdiff_pos : 0 < ∑ v : ↥(F j), BFj.coord v p *
        (heightMap hd hB hBne (hF_max i) (vecSpan v.val) - (sortQuadWeight n d v.val.val : ℚ)) := by
      have heq : heightMap hd hB hBne (hF_max i) p - heightMap hd hB hBne (hF_max j) p =
          ∑ v : ↥(F j), BFj.coord v p *
            (heightMap hd hB hBne (hF_max i) (vecSpan v.val) -
                (sortQuadWeight n d v.val.val : ℚ)) := by
        conv_lhs => rw [hp_repr, map_sum, map_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by
          simp only [map_smul, smul_eq_mul, heightMap_vecSpan_mem hd hB hBne (hF_max j) v]; ring
      linarith
    have hex_v : ∃ v : ↥(F j), v.val ∉ F i ∧ BFj.coord v p < 0 := by
      by_contra! hall
      have hsum_le : ∑ v : ↥(F j), BFj.coord v p *
          (heightMap hd hB hBne (hF_max i) (vecSpan v.val) -
              (sortQuadWeight n d v.val.val : ℚ)) ≤ 0 :=
        Finset.sum_nonpos fun v _ ↦ by
          by_cases hvFi : v.val ∈ F i
          · rw [heightMap_vecSpan_mem hd hB hBne (hF_max i) ⟨v.val, hvFi⟩, sub_self, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos (hall v hvFi)
              (sub_nonpos.mpr (heightMap_le hd hB hBne (hF_max i) v.val))
      linarith
    obtain ⟨v, hv_notFi, hv_neg⟩ := hex_v; obtain ⟨k, hkj, hinter⟩ := hstep v hv_neg
    refine ⟨v.val, v.property, k, hkj, hinter, fun x hx ↦ ?_⟩
    rw [hinter, Finset.mem_erase]; obtain ⟨hxFi, hxFj⟩ := Finset.mem_inter.mp hx
    exact ⟨fun hxv ↦ hv_notFi (hxv ▸ hxFi), hxFj⟩

end ShellingOrder
end Finsupp
