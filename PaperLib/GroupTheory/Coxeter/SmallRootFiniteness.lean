module

public import PaperLib.GroupTheory.Coxeter.DominanceOrder

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.MaxDihedralConjugacy
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finiteness of `m`-Small Roots and `m`-Low Elements (Brink--Howlett, Fu)

For a finitely generated Coxeter system `cs : CoxeterSystem M W` (with `[Finite B]`, and no
finiteness assumption on `W`), this module proves the Brink--Howlett (1993) and Fu (2012)
finiteness theorem for `m`-small roots and its consequence for `m`-low elements:

1. **Finiteness of `(-1, 1)` bilinear pairings**: using Dyer's conjugacy theorem for finite
   maximal dihedral reflection subgroups (`exists_conj_parabolic_of_isMaxDihedral_finite`), the set
   of bilinear pairings `M.geometricForm α β` lying in `(-1, 1)` across all geometric roots is
   finite (`finite_geometricForm_Ioo`), yielding a uniform positive lower bound `ε > 0` on
   nonzero pairings in `(-1, 1)` (`exists_pos_le_abs_geometricForm_of_ne_zero`).
2. **Connectedness of positive-root supports**: every positive geometric root has nonempty support
   connected in the Coxeter graph (`connected_support_of_mem_posGeometricRoots`).
3. **No infinite `(-1, 0)`-reflection chains inside `cs.smallRoots m`**: combining compactness on
   the simplex, connected-component radical rigidity, pigeonhole on `(-1, 1)` pairings, and
   support connectedness, no infinite chain of `(-1, 0)` simple reflections stays inside
   `cs.smallRoots m`.
4. **Brink--Howlett--Fu finiteness theorem**: by induction on `m` and König's lemma, both
   `cs.smallRoots m` (`finite_smallRoots`) and `cs.lowElems m` (`finite_lowElems`) are finite for
   every `m : ℕ`.
5. **Non-vacuity witness**: verified on the infinite Coxeter group
   `CoxeterMatrix.infiniteDihedral` (`smallRootFiniteness_infiniteDihedral_witness`).

## Main declarations

* `CoxeterMatrix.geometricForm_single_single_lt_zero_iff`
* `CoxeterMatrix.geometricForm_single_single_le_zero_of_ne`
* `CoxeterSystem.finite_geometricForm_Ioo`
* `CoxeterSystem.exists_pos_le_abs_geometricForm_of_ne_zero`
* `CoxeterSystem.connected_support_of_mem_posGeometricRoots`
* `CoxeterSystem.finite_smallRoots`
* `CoxeterSystem.finite_lowElems`
* `CoxeterSystem.smallRootFiniteness_infiniteDihedral_witness`

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace CoxeterMatrix

section SimpleRootPairings

variable {B : Type*} (M : CoxeterMatrix B)

/-- Two simple roots have strictly negative bilinear pairing if and only if they are distinct and
non-commuting (`M i j ≠ 2`). -/
theorem geometricForm_single_single_lt_zero_iff (i j : B) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) < 0 ↔ i ≠ j ∧ M i j ≠ 2 := by
  rw [M.geometricForm_single_single, one_mul, one_mul, neg_lt_zero]
  refine ⟨fun hcos ↦ ⟨fun hij ↦ ?_, fun h2 ↦ ?_⟩, fun ⟨hij, h2⟩ ↦ ?_⟩
  · subst hij; rw [M.diagonal, Nat.cast_one, div_one, Real.cos_pi] at hcos; linarith
  · rw [h2, Nat.cast_ofNat, Real.cos_pi_div_two] at hcos; exact lt_irrefl 0 hcos
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
    by_cases h0 : M i j = 0
    · simp [h0]
    · have h3 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (show 3 ≤ M i j by omega)
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 < Real.pi / (M i j : ℝ) := div_pos Real.pi_pos (by linarith)
        linarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; nlinarith [Real.pi_pos]

/-- Distinct simple roots have nonpositive bilinear pairing. -/
theorem geometricForm_single_single_le_zero_of_ne {i j : B} (hij : i ≠ j) :
    M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) ≤ 0 := by
  by_cases h2 : M i j = 2
  · simp [M.geometricForm_single_single, h2, Real.cos_pi_div_two]
  · exact ((M.geometricForm_single_single_lt_zero_iff i j).mpr ⟨hij, h2⟩).le

end SimpleRootPairings

end CoxeterMatrix

namespace CoxeterSystem

/-! ### Part 1: Finiteness of `(-1, 1)` bilinear pairings -/

section FinitePairings

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma posGeometricRoots_coord_nonneg {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) (i : B) :
    0 ≤ β i := by
  simpa using (cs.mem_posGeometricRoots.mp hβ).2.le i

private lemma finite_of_isDihedral_orderOf_ne_zero {H : Subgroup W}
    (hH : cs.IsDihedralReflectionSubgroup H)
    {s₁ s₂ : W} (hs₁₂ : s₁ ≠ s₂) (hcan : cs.canonicalGenerators H = {s₁, s₂})
    (hord : orderOf (s₁ * s₂) ≠ 0) : (H : Set W).Finite := by
  classical
  let i₁ : cs.canonicalGenerators H := ⟨s₁, by rw [hcan]; simp⟩
  let i₂ : cs.canonicalGenerators H := ⟨s₂, by rw [hcan]; simp⟩
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hs₁₂ (congrArg Subtype.val h)
  let csH := cs.reflectionSubgroupSystem hH.1
  let e : Fin 2 ≃ cs.canonicalGenerators H :=
    { toFun := fun b ↦ if b = 0 then i₁ else i₂
      invFun := fun x ↦ if x = i₁ then 0 else 1
      left_inv := fun b ↦ by fin_cases b <;> simp [hi₁₂.symm]
      right_inv := fun x ↦ (hcan ▸ x.property : x.val ∈ ({s₁, s₂} : Set W)).elim
        (fun h ↦ by simp [show x = i₁ from Subtype.ext h])
        (fun h ↦ by simp [show x = i₂ from Subtype.ext h, hi₁₂.symm]) }
  let M₂ := (cs.reflectionSubgroupMatrix H).reindex e.symm
  let csH₂ := csH.reindex e.symm
  have hM01 : M₂ 0 1 = orderOf (s₁ * s₂) := by
    rw [← csH₂.orderOf_simple_mul_simple 0 1]
    have h0 : (csH₂.simple 0).val = s₁ := by
      change (csH.simple i₁).val = s₁; exact cs.reflectionSubgroupSystem_simple hH.1 i₁
    have h1 : (csH₂.simple 1).val = s₂ := by
      change (csH.simple i₂).val = s₂; exact cs.reflectionSubgroupSystem_simple hH.1 i₂
    rw [← h0, ← h1, ← Subgroup.coe_mul]
    exact (orderOf_injective H.subtype Subtype.val_injective _).symm
  have hne1 : M₂ 0 1 ≠ 1 := M₂.off_diagonal 0 1 (by decide)
  have hM₂ : M₂ = CoxeterMatrix.I (M₂ 0 1 - 2) := by
    ext a b; fin_cases a <;> fin_cases b
    · simp [CoxeterMatrix.I]
    · change M₂ 0 1 = M₂ 0 1 - 2 + 2; omega
    · change M₂ 1 0 = M₂ 0 1 - 2 + 2; rw [M₂.symmetric 1 0]; omega
    · simp [CoxeterMatrix.I]
  have : Finite H :=
    (hM₂ ▸ csH₂ : CoxeterSystem (CoxeterMatrix.I (M₂ 0 1 - 2)) H).finite_dihedral
  exact Set.toFinite (H : Set W)

private lemma not_collinear_of_abs_geometricForm_lt_one {α β : B →₀ ℝ}
    (hα : α ∈ cs.geometricRoots) (hβ : β ∈ cs.geometricRoots)
    (habs : |M.geometricForm α β| < 1) : ¬ ∃ c : ℝ, β = c • α := fun ⟨c, hc⟩ ↦ by
  have hαα := cs.geometricForm_self_of_mem_geometricRoots hα
  have h1 := cs.geometricForm_self_of_mem_geometricRoots hβ
  rw [hc, map_smul, map_smul, LinearMap.smul_apply, hαα, smul_eq_mul, smul_eq_mul, mul_one] at h1
  have h2 : M.geometricForm α β = c := by rw [hc, map_smul, hαα, smul_eq_mul, mul_one]
  rw [h2] at habs; rcases mul_self_eq_one_iff.mp h1 with rfl | rfl <;> norm_num at habs

private lemma finite_maxDihedralSubgroup_of_abs_lt_one {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (habs : |M.geometricForm α β| < 1) :
    (cs.maxDihedralSubgroup α β : Set W).Finite := by
  have hαg := (cs.mem_posGeometricRoots.mp hα).1
  have hβg := (cs.mem_posGeometricRoots.mp hβ).1
  have hαα := cs.geometricForm_self_of_mem_geometricRoots hαg
  have hββ := cs.geometricForm_self_of_mem_geometricRoots hβg
  have hnc := cs.not_collinear_of_abs_geometricForm_lt_one hαg hβg habs
  set H := cs.maxDihedralSubgroup α β
  have hH := cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup hαg hβg hnc
  obtain ⟨s₁, s₂, hs₁₂, hcan⟩ := Set.ncard_eq_two.mp hH.1.2
  refine cs.finite_of_isDihedral_orderOf_ne_zero hH.1 hs₁₂ hcan fun hord0 ↦ ?_
  let δ₁ := cs.reflectionOfPosRoot.symm ⟨s₁, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  let δ₂ := cs.reflectionOfPosRoot.symm ⟨s₂, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  have hδ₁ : (cs.reflectionOfPosRoot δ₁).val = s₁ := by simp [δ₁]
  have hδ₂ : (cs.reflectionOfPosRoot δ₂).val = s₂ := by simp [δ₂]
  have hδ₁_span : δ₁.val ∈ Submodule.span ℝ ({α, β} : Set (B →₀ ℝ)) :=
    (cs.posSubRoots_maxDihedralSubgroup α β ▸
      cs.canonicalSimpleRoots_subset_posSubRoots H
        ((cs.mem_canonicalSimpleRoots_iff δ₁).mpr (by rw [hδ₁, hcan]; simp))).2
  have hδ₂_span : δ₂.val ∈ Submodule.span ℝ ({α, β} : Set (B →₀ ℝ)) :=
    (cs.posSubRoots_maxDihedralSubgroup α β ▸
      cs.canonicalSimpleRoots_subset_posSubRoots H
        ((cs.mem_canonicalSimpleRoots_iff δ₂).mpr (by rw [hδ₂, hcan]; simp))).2
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (Submodule.add_mem _ hδ₁_span hδ₂_span)
  have hsum_pos : 0 < δ₁.val + δ₂.val :=
    add_pos (cs.mem_posGeometricRoots.mp δ₁.property).2 (cs.mem_posGeometricRoots.mp δ₂.property).2
  have hpos_form : 0 < M.geometricForm (δ₁.val + δ₂.val) (δ₁.val + δ₂.val) := by
    set t := M.geometricForm α β
    have ht : t ^ 2 < 1 := by have ⟨h1, h2⟩ := abs_lt.mp habs; nlinarith
    rw [← hab, show M.geometricForm (a • α + b • β) (a • α + b • β) =
        (a + t * b) ^ 2 + (1 - t ^ 2) * b ^ 2 by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hαα, hββ,
        M.geometricForm_comm β α, smul_eq_mul, t]; ring]
    by_cases hb : b = 0
    · rw [hb]; have ha : a ≠ 0 := fun ha ↦ hsum_pos.ne' (by rw [← hab, ha, hb]; simp)
      nlinarith [sq_pos_of_ne_zero ha]
    · nlinarith [mul_pos (show 0 < 1 - t ^ 2 by linarith) (sq_pos_of_ne_zero hb),
        sq_nonneg (a + t * b)]
  have hgt : -1 < M.geometricForm δ₁.val δ₂.val := by
    simp only [map_add, LinearMap.add_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp δ₁.property).1,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp δ₂.property).1,
      M.geometricForm_comm δ₂.val δ₁.val] at hpos_form
    linarith
  let i₁ : cs.canonicalGenerators H := ⟨s₁, by rw [hcan]; simp⟩
  let i₂ : cs.canonicalGenerators H := ⟨s₂, by rw [hcan]; simp⟩
  let csH := cs.reflectionSubgroupSystem hH.1.1
  have hordH : orderOf (csH.simple i₁ * csH.simple i₂) = 0 := by
    rw [← orderOf_injective H.subtype Subtype.val_injective]
    simpa [Subgroup.coe_mul, csH, cs.reflectionSubgroupSystem_simple, i₁, i₂] using hord0
  have hdom : cs.Dominates (-δ₁.val) δ₂.val := ⟨cs.neg_mem_geometricRoots_iff.mpr
      (cs.mem_posGeometricRoots.mp δ₁.property).1,
          (cs.mem_posGeometricRoots.mp δ₂.property).1, fun w hw₂ ↦ by
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff,
      cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.mem_posGeometricRoots.mp δ₁.property).1)]
    intro hw₁
    obtain ⟨⟨u, v⟩, huv, -⟩ := cs.existsUnique_mul_mem_minRightCosetReps hH.1.1 w⁻¹
    have hdesc (δ : cs.posGeometricRoots) (i : cs.canonicalGenerators H)
        (hi : i.val = (cs.reflectionOfPosRoot δ).val)
        (hw : cs.geometricRepresentation w δ.val ∈ cs.negGeometricRoots) :
        csH.IsLeftDescent u i := by
      have hinv : i.val ∈ cs.subLeftInversions H w⁻¹ := cs.mem_subLeftInversions.mpr
        ⟨hi ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff w⁻¹ δ).mpr
          (cs.mem_rootInversions.mpr ⟨δ.property, by simpa using hw⟩),
         (cs.mem_canonicalGenerators.mp i.property).2.1⟩
      rw [← huv, cs.subLeftInversions_mul_mem_minRightCosetReps u.property v.property,
        cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 u] at hinv
      obtain ⟨t, ht, hteq⟩ := hinv
      exact (csH.mem_leftInversions.mp ((Subtype.ext
        (hteq.trans (cs.reflectionSubgroupSystem_simple hH.1.1 i).symm) : t = csH.simple i) ▸ ht)).2
    have hd₁ := hdesc δ₁ i₁ hδ₁.symm hw₁; have hd₂ := hdesc δ₂ i₂ hδ₂.symm hw₂
    have huP : u ∈ csH.parabolic ({i₁, i₂} : Set (cs.canonicalGenerators H)) := by
      rw [show ({i₁, i₂} : Set (cs.canonicalGenerators H)) = Set.univ from Set.eq_univ_of_forall
        fun x ↦ (hcan ▸ x.property : x.val ∈ ({s₁, s₂} : Set W)).elim
          (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h)), csH.parabolic_univ]
      trivial
    have := csH.length_eq_orderOf_of_isLeftDescent_pair huP hd₁ hd₂
    have := csH.isLeftDescent_iff.mp hd₁; omega⟩
  have h1 := (cs.dominates_iff_one_le_geometricForm_of_neg_pos
    (cs.neg_mem_negGeometricRoots_iff.mpr δ₁.property) δ₂.property).mp hdom
  rw [map_neg, LinearMap.neg_apply] at h1; linarith

private lemma finite_posSubRoots_of_finite {H : Subgroup W} (hH : (H : Set W).Finite) :
    (cs.posSubRoots H).Finite := by
  classical
  let f : (B →₀ ℝ) → W := fun γ ↦
    if h : γ ∈ cs.posGeometricRoots then (cs.reflectionOfPosRoot ⟨γ, h⟩).val else 1
  refine Set.Finite.of_finite_image (f := f) (hH.subset ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩; simp only [f, hγ.1, ↓reduceDIte]; exact hγ.2
  · intro x hx y hy hxy
    simp only [f, hx.1, hy.1, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext hxy))

/-- In a finitely generated Coxeter system (`[Finite B]`), only finitely many real numbers occur
as bilinear pairings `M.geometricForm α β` with `|M.geometricForm α β| < 1` across all geometric
roots `α, β ∈ cs.geometricRoots`. -/
theorem finite_geometricForm_Ioo [Finite B] :
    ({r : ℝ | ∃ α ∈ cs.geometricRoots, ∃ β ∈ cs.geometricRoots,
      |M.geometricForm α β| < 1 ∧ r = M.geometricForm α β}).Finite := by
  set Spos : Set ℝ := {r : ℝ | ∃ α ∈ cs.posGeometricRoots, ∃ β ∈ cs.posGeometricRoots,
    |M.geometricForm α β| < 1 ∧ r = M.geometricForm α β}
  have hSpos_fin : Spos.Finite := by
    let P : Set (B × B) := {p : B × B | p.1 ≠ p.2 ∧ M p.1 p.2 ≠ 0}
    let F : B × B → Set ℝ := fun p ↦
      (fun x : (B →₀ ℝ) × (B →₀ ℝ) ↦ M.geometricForm x.1 x.2) ''
        (cs.posSubRoots (cs.parabolic ({p.1, p.2} : Set B)) ×ˢ
         cs.posSubRoots (cs.parabolic ({p.1, p.2} : Set B)))
    have hF_fin : ∀ p ∈ P, (F p).Finite := fun p ⟨hne, hM⟩ ↦ by
      have hdih := (cs.isMaxDihedralReflectionSubgroup_parabolic_pair hne).1
      have hcan : cs.canonicalGenerators (cs.parabolic ({p.1, p.2} : Set B)) =
          {cs.simple p.1, cs.simple p.2} := by
        rw [cs.canonicalGenerators_parabolic, Set.image_pair]
      have hord : orderOf (cs.simple p.1 * cs.simple p.2) ≠ 0 := by
        rwa [cs.orderOf_simple_mul_simple]
      have hsub_fin := cs.finite_posSubRoots_of_finite
        (cs.finite_of_isDihedral_orderOf_ne_zero hdih (cs.simple_injective.ne hne) hcan hord)
      exact (hsub_fin.prod hsub_fin).image _
    refine ((Set.toFinite P).biUnion hF_fin).subset ?_
    rintro r ⟨α, hα, β, hβ, habs, rfl⟩
    set H := cs.maxDihedralSubgroup α β
    have hαg := (cs.mem_posGeometricRoots.mp hα).1
    have hβg := (cs.mem_posGeometricRoots.mp hβ).1
    have hnc := cs.not_collinear_of_abs_geometricForm_lt_one hαg hβg habs
    obtain ⟨i, j, v, hij, hM, -, -, -, hpos_eq⟩ := cs.exists_conj_parabolic_of_isMaxDihedral_finite
      (cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup hαg hβg hnc)
      (cs.finite_maxDihedralSubgroup_of_abs_lt_one hα hβ habs)
    have hαH : α ∈ cs.posSubRoots H := by
      rw [cs.posSubRoots_maxDihedralSubgroup]; exact ⟨hα, Submodule.subset_span (by simp)⟩
    have hβH : β ∈ cs.posSubRoots H := by
      rw [cs.posSubRoots_maxDihedralSubgroup]; exact ⟨hβ, Submodule.subset_span (by simp)⟩
    rw [hpos_eq] at hαH hβH
    obtain ⟨α', hα', rfl⟩ := hαH; obtain ⟨β', hβ', rfl⟩ := hβH
    exact Set.mem_biUnion (show (i, j) ∈ P from ⟨hij, hM⟩)
      ⟨(α', β'), ⟨hα', hβ'⟩, (cs.geometricForm_geometricRepresentation v α' β').symm⟩
  refine (hSpos_fin.union (hSpos_fin.image Neg.neg)).subset ?_
  rintro r ⟨α, hα, β, hβ, habs, rfl⟩
  have hsign (γ : B →₀ ℝ) (hγ : γ ∈ cs.geometricRoots) :
      γ ∈ cs.posGeometricRoots ∨ -γ ∈ cs.posGeometricRoots :=
    (cs.pos_or_neg_of_mem_geometricRoots hγ).imp
      (fun hp ↦ cs.mem_posGeometricRoots.mpr ⟨hγ, hp⟩)
      (fun hn ↦ cs.mem_posGeometricRoots.mpr ⟨cs.neg_mem_geometricRoots_iff.mpr hγ, neg_pos.mpr hn⟩)
  rcases hsign α hα with hαp | hαn <;> rcases hsign β hβ with hβp | hβn
  · exact Or.inl ⟨α, hαp, β, hβp, habs, rfl⟩
  · refine Or.inr ⟨M.geometricForm α (-β), ⟨α, hαp, -β, hβn, ?_, rfl⟩, ?_⟩ <;>
      simp [map_neg, abs_neg, habs]
  · refine Or.inr ⟨M.geometricForm (-α) β, ⟨-α, hαn, β, hβp, ?_, rfl⟩, ?_⟩ <;>
      simp [map_neg, abs_neg, habs]
  · exact Or.inl ⟨-α, hαn, -β, hβn, by simp [map_neg, habs], by simp [map_neg]⟩

/-- Uniform positive lower bound on nonzero bilinear pairings in `(-1, 1)` for a finitely
generated Coxeter system (`[Finite B]`). -/
theorem exists_pos_le_abs_geometricForm_of_ne_zero [Finite B] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α ∈ cs.geometricRoots, ∀ β ∈ cs.geometricRoots,
      M.geometricForm α β ≠ 0 → |M.geometricForm α β| < 1 → ε ≤ |M.geometricForm α β| := by
  set T : Set ℝ := {x : ℝ | ∃ α ∈ cs.geometricRoots, ∃ β ∈ cs.geometricRoots,
    M.geometricForm α β ≠ 0 ∧ |M.geometricForm α β| < 1 ∧ x = |M.geometricForm α β|}
  have hT_fin : T.Finite := (cs.finite_geometricForm_Ioo.image abs).subset
    (fun x ⟨α, hα, β, hβ, _, habs, hx⟩ ↦ ⟨M.geometricForm α β, ⟨α, hα, β, hβ, habs, rfl⟩, hx.symm⟩)
  by_cases hne : T.Nonempty
  · let F := hT_fin.toFinset
    have hFne : F.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
    refine ⟨F.min' hFne, ?_, fun α hα β hβ hne0 habs ↦
      Finset.min'_le F _ (hT_fin.mem_toFinset.mpr ⟨α, hα, β, hβ, hne0, habs, rfl⟩)⟩
    obtain ⟨α, _, β, _, hne0, _, heq⟩ := hT_fin.mem_toFinset.mp (Finset.min'_mem F hFne)
    rw [heq]; exact abs_pos.mpr hne0
  · refine ⟨1, zero_lt_one, fun α hα β hβ hne0 habs ↦
      (hne ⟨|M.geometricForm α β|, α, hα, β, hβ, hne0, habs, rfl⟩).elim⟩

end FinitePairings

/-! ### Part 2: Connected support of positive roots -/

section ConnectedSupport

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every positive geometric root `β` has nonempty support that is connected in the Coxeter graph
of `M` (edges `a ≠ b ∧ M a b ≠ 2`). -/
theorem connected_support_of_mem_posGeometricRoots {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    β.support.Nonempty ∧
      ∀ i ∈ β.support, ∀ j ∈ β.support,
        Relation.ReflTransGen
          (fun a b ↦ a ∈ β.support ∧ b ∈ β.support ∧ a ≠ b ∧ M a b ≠ 2) i j := by
  classical
  generalize hd : cs.rootDepth β = d
  induction d generalizing β with
  | zero =>
    obtain ⟨k, rfl⟩ := (cs.rootDepth_eq_zero_iff hβ).mp hd
    have hsupp : (Finsupp.single k (1 : ℝ)).support = {k} := by ext x; simp
    refine ⟨⟨k, by simp⟩, fun i hi j hj ↦ ?_⟩
    rw [hsupp, Finset.mem_singleton] at hi hj
    rw [hi, hj]
  | succ d ih =>
    obtain ⟨i, hdesc⟩ := cs.exists_leftDescent_of_ne_one
      (fun h ↦ cs.not_isReflection_one (h ▸ (cs.reflectionOfPosRoot ⟨β, hβ⟩).property))
    have hne : β ≠ Finsupp.single i 1 := fun h ↦ by rw [h, cs.rootDepth_single] at hd; omega
    have hpos_form := (cs.isLeftDescent_reflectionOfPosRoot_iff ⟨β, hβ⟩ hne).mp hdesc
    set β' := cs.geometricRepresentation (cs.simple i) β
    have hβ'pos : β' ∈ cs.posGeometricRoots := by
      simpa [β', cs.geometricRepresentation_simple] using
        ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).1
    have hβ'dep : cs.rootDepth β' = d := by
      have h := cs.rootDepth_simple_action_of_pos hβ hne hpos_form
      change cs.rootDepth β' + 1 = cs.rootDepth β at h; omega
    obtain ⟨_, hconn'⟩ := ih hβ'pos hβ'dep
    have hβ_eq : β = cs.geometricRepresentation (cs.simple i) β' := by
      simp only [β', ← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one,
        one_apply_eq_self]
    have hform' : M.geometricForm (Finsupp.single i 1) β' < 0 := by
      have horth := cs.geometricForm_geometricRepresentation (cs.simple i) (Finsupp.single i 1) β
      rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self, map_neg,
        LinearMap.neg_apply, ← cs.geometricRepresentation_simple] at horth
      linarith
    have hβ_i_pos : 0 < β i := by
      have hnn := cs.posGeometricRoots_coord_nonneg hβ'pos i
      rw [hβ_eq, cs.geometricRepresentation_simple, M.geometricReflection_apply, sub_apply,
        smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
      linarith
    have hsupp_eq : β.support = insert i β'.support := by
      ext k; simp only [Finsupp.mem_support_iff, Finset.mem_insert]
      by_cases hki : k = i
      · subst hki; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hβ_i_pos.ne'⟩
      · have hkeq : β k = β' k := by
          rw [hβ_eq, cs.geometricRepresentation_simple,
            M.geometricReflection_apply_apply_of_ne hki]
        simp [hki, hkeq]
    have hex_adj : ∃ j₀ ∈ β'.support, i ≠ j₀ ∧ M i j₀ ≠ 2 := by
      by_contra hno; push Not at hno
      have hge0 : 0 ≤ M.geometricForm (Finsupp.single i 1) β' := by
        conv_rhs => rw [← Finsupp.sum_single β']
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        rw [show Finsupp.single k (β' k) = β' k • Finsupp.single k (1 : ℝ) by simp, map_smul,
          smul_eq_mul]
        refine mul_nonneg (cs.posGeometricRoots_coord_nonneg hβ'pos k) ?_
        by_cases hik : i = k
        · subst hik; rw [M.geometricForm_single_self]; exact zero_le_one
        · rw [M.geometricForm_single_single, hno k hk hik, Nat.cast_ofNat, Real.cos_pi_div_two]
          simp
      linarith
    obtain ⟨j₀, hj₀, hij₀, hMij₀⟩ := hex_adj
    let R := fun a b ↦ a ∈ β.support ∧ b ∈ β.support ∧ a ≠ b ∧ M a b ≠ 2
    have hsub : β'.support ⊆ β.support := by rw [hsupp_eq]; exact Finset.subset_insert i _
    have hlift : ∀ {a b}, a ∈ β'.support → b ∈ β'.support → Relation.ReflTransGen R a b :=
      fun {a b} ha hb ↦ Relation.ReflTransGen.mono
        (fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨hsub h1, hsub h2, h3, h4⟩) a b (hconn' a ha b hb)
    have hi_mem : i ∈ β.support := by rw [hsupp_eq]; simp
    have hstep_ij : R i j₀ := ⟨hi_mem, hsub hj₀, hij₀, hMij₀⟩
    have hstep_ji : R j₀ i := ⟨hsub hj₀, hi_mem, hij₀.symm, by rwa [M.symmetric]⟩
    refine ⟨⟨i, hi_mem⟩, fun a ha b hb ↦ ?_⟩
    rw [hsupp_eq, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single hstep_ij).trans (hlift hj₀ hb')
    · exact (hlift ha' hj₀).trans (Relation.ReflTransGen.single hstep_ji)
    · exact hlift ha' hb'

end ConnectedSupport

/-! ### Part 3: Nonexistence of infinite `(-1, 0)`-chains inside `cs.smallRoots m` -/

section NoInfiniteChain

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma geometricForm_single_eq_sum [Fintype B] (M : CoxeterMatrix B) (i : B) (x : B →₀ ℝ) :
    M.geometricForm (Finsupp.single i 1) x =
      ∑ j : B, x j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, ← Finset.sum_subset (Finset.subset_univ x.support)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Finsupp.single j (x j) = x j • Finsupp.single j (1 : ℝ) by simp, map_smul, smul_eq_mul]
  · intro j _ hj; rw [Finsupp.notMem_support_iff.mp hj, zero_mul]

private lemma geometricForm_eq_sum_single [Fintype B] (M : CoxeterMatrix B) (x y : B →₀ ℝ) :
    M.geometricForm x y = ∑ i : B, x i * M.geometricForm (Finsupp.single i 1) y := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply, ← Finset.sum_subset (Finset.subset_univ x.support)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Finsupp.single i (x i) = x i • Finsupp.single i (1 : ℝ) by simp, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  · intro i _ hi; rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

/-- Step A: along a `(-1, 0)`-reflection chain, once all frequently-occurring generators in `J`
have appeared before `K₁`, all pairings `B(α_i, β k)` for `k ≥ K₁` and `i ∈ J` lie in `(-1, 1)`. -/
private lemma chain_geometricForm_mem_Ioo {β : ℕ → (B →₀ ℝ)} {idx : ℕ → B}
    (hform : ∀ k, M.geometricForm (Finsupp.single (idx k) 1) (β k) ∈ Set.Ioo (-1 : ℝ) 0)
    (hstep : ∀ k, β (k + 1) = cs.geometricRepresentation (cs.simple (idx k)) (β k))
    {J : Set B} (hJ_inf : ∀ i ∈ J, {k : ℕ | idx k = i}.Infinite)
    {K₁ : ℕ} (hseen : ∀ i ∈ J, ∃ r < K₁, idx r = i) :
    ∀ k ≥ K₁, ∀ i ∈ J, M.geometricForm (Finsupp.single i 1) (β k) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hdec : ∀ t i, idx t ≠ i →
      M.geometricForm (Finsupp.single i 1) (β (t + 1)) ≤
        M.geometricForm (Finsupp.single i 1) (β t) := fun t i hne ↦ by
    rw [hstep t, cs.geometricRepresentation_simple, M.geometricReflection_apply, map_sub, map_smul,
      smul_eq_mul]
    have hprod : 0 ≤ -(2 * M.geometricForm (Finsupp.single (idx t) 1) (β t)) := by
      linarith [(hform t).2]
    have hle0 := M.geometricForm_single_single_le_zero_of_ne hne.symm
    nlinarith
  have hdec_range : ∀ a b i, a ≤ b → (∀ t, a ≤ t → t < b → idx t ≠ i) →
      M.geometricForm (Finsupp.single i 1) (β b) ≤ M.geometricForm (Finsupp.single i 1) (β a) := by
    intro a b i hab havoid
    induction b with
    | zero => obtain rfl := Nat.le_zero.mp hab; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hdec b i (havoid b (by omega) (Nat.lt_succ_self b))).trans
          (ih (by omega) (fun t ht1 ht2 ↦ havoid t ht1 (Nat.lt_succ_of_lt ht2)))
  intro k hk i hi
  classical
  constructor
  · have hex : ∃ r, k ≤ r ∧ idx r = i := by
      by_contra hno; push Not at hno
      exact hJ_inf i hi ((Finset.range k).finite_toSet.subset fun r hr ↦ by
        simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hno r (by omega) hr)
    let r' := Nat.find hex
    have hr' : k ≤ r' ∧ idx r' = i := Nat.find_spec hex
    have havoid : ∀ t, k ≤ t → t < r' → idx t ≠ i := fun t hkt htr' heq ↦
      Nat.find_min hex htr' ⟨hkt, heq⟩
    have h1 := hdec_range k r' i hr'.1 havoid
    have h2 := (hform r').1; rw [hr'.2] at h2; linarith
  · let S := (Finset.range k).filter (fun r ↦ idx r = i)
    obtain ⟨r₀, hr₀, hr₀i⟩ := hseen i hi
    have hSne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr₀i⟩⟩
    let r := S.max' hSne
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hr_lt : r < k := Finset.mem_range.mp hr_mem.1
    have hri : idx r = i := hr_mem.2
    have havoid : ∀ t, r + 1 ≤ t → t < k → idx t ≠ i := fun t ht1 ht2 heq ↦ by
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, heq⟩)
      change t ≤ r at hle; omega
    have h1 := hdec_range (r + 1) k i (by omega) havoid
    have hflip : M.geometricForm (Finsupp.single i 1) (β (r + 1)) =
        -M.geometricForm (Finsupp.single i 1) (β r) := by
      rw [hstep r, hri, cs.geometricRepresentation_simple, M.geometricReflection_apply, map_sub,
        map_smul, M.geometricForm_single_self, smul_eq_mul, mul_one]; ring
    have h2 := (hform r).1; rw [hri] at h2; linarith

/-- Step B: compactness on the probability simplex produces a nonnegative nonzero vector `u`
supported in `J` that is orthogonal to all `α_i` (`i ∈ J`). -/
private lemma exists_null_vector_on_inf_set [Fintype B] {β : ℕ → (B →₀ ℝ)} {idx : ℕ → B}
    (hβ_pos : ∀ k, β k ∈ cs.posGeometricRoots)
    (hstep : ∀ k, β (k + 1) = cs.geometricRepresentation (cs.simple (idx k)) (β k))
    {ε : ℝ} (hε : 0 < ε) (hgap : ∀ k, ε ≤ -M.geometricForm (Finsupp.single (idx k) 1) (β k))
    {J : Set B} {K₁ : ℕ} (hidxJ : ∀ k ≥ K₁, idx k ∈ J)
    (hIoo : ∀ k ≥ K₁, ∀ i ∈ J, M.geometricForm (Finsupp.single i 1) (β k) ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ u : B →₀ ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i, i ∉ J → u i = 0) ∧ (∑ i : B, u i = 1) ∧
      ∀ i ∈ J, M.geometricForm (Finsupp.single i 1) u = 0 := by
  classical
  let p : ℕ → (B →₀ ℝ) := fun k ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ J then β k i else 0)
  let q : B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ J then 0 else β K₁ i)
  have hp_app : ∀ k i, p k i = if i ∈ J then β k i else 0 := fun _ _ ↦ rfl
  have hp_nn : ∀ k i, 0 ≤ p k i := fun k i ↦ by
    rw [hp_app]; split_ifs
    · exact cs.posGeometricRoots_coord_nonneg (hβ_pos k) i
    · exact le_rfl
  have hβ_const : ∀ k ≥ K₁, ∀ i, i ∉ J → β k i = β K₁ i := by
    intro k hk i hi; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show K₁ + (n + 1) = (K₁ + n) + 1 by omega, hstep, cs.geometricRepresentation_simple,
        M.geometricReflection_apply_apply_of_ne (fun h ↦ hi (by rw [h]; exact hidxJ _ (by omega)))]
      exact ih (by omega)
  have hdecomp : ∀ k ≥ K₁, β k = p k + q := fun k hk ↦ by
    ext i; by_cases hi : i ∈ J <;> simp [p, q, hi, hβ_const k hk]
  let S : ℕ → ℝ := fun k ↦ ∑ i : B, p k i
  have hS_step : ∀ k ≥ K₁, S k + 2 * ε ≤ S (k + 1) := fun k hk ↦ by
    have hdiff : ∀ i : B, p (k + 1) i = p k i +
        if i = idx k then -(2 * M.geometricForm (Finsupp.single (idx k) 1) (β k)) else 0 := by
      intro i; rw [hp_app, hp_app]
      by_cases hi : i = idx k
      · subst hi
        simp only [hidxJ k hk, ↓reduceIte, hstep k, cs.geometricRepresentation_simple,
          M.geometricReflection_apply, sub_apply, smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one]; ring
      · by_cases hiJ : i ∈ J <;> simp [hi, hiJ, hstep k, cs.geometricRepresentation_simple]
    have hsum : S (k + 1) = S k - 2 * M.geometricForm (Finsupp.single (idx k) 1) (β k) := by
      simp only [S, hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    linarith [hgap k]
  have hS_ge : ∀ n : ℕ, (n : ℝ) * (2 * ε) ≤ S (K₁ + n) := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, S]
      exact Finset.sum_nonneg fun i _ ↦ hp_nn K₁ i
    | succ n ih =>
      have := hS_step (K₁ + n) (by omega)
      rw [show K₁ + (n + 1) = K₁ + n + 1 by omega]; push_cast; linarith
  let vseq : ℕ → (B → ℝ) := fun n i ↦ (S (K₁ + n + 1))⁻¹ * p (K₁ + n + 1) i
  let K : Set (B → ℝ) := (Set.pi Set.univ fun _ : B ↦ Set.Icc (0 : ℝ) 1) ∩
    ((⋂ i ∈ Jᶜ, {v : B → ℝ | v i = 0}) ∩ {v : B → ℝ | ∑ i : B, v i = 1})
  have hcont_sum : Continuous (fun v : B → ℝ ↦ ∑ i : B, v i) := by
    have hgen : ∀ s : Finset B, Continuous (fun v : B → ℝ ↦ ∑ i ∈ s, v i) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a t ha ih => simp_rw [Finset.sum_cons]; exact (continuous_apply a).add ih
    exact hgen Finset.univ
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (IsClosed.inter
      (isClosed_biInter fun i _ ↦ isClosed_eq (continuous_apply i) continuous_const)
      (isClosed_eq hcont_sum continuous_const))
  have hv_mem : ∀ n : ℕ, vseq n ∈ K := fun n ↦ by
    have hSn_pos : 0 < S (K₁ + n + 1) := by
      have := hS_ge (n + 1); rw [show K₁ + (n + 1) = K₁ + n + 1 by omega] at this
      push_cast at this; nlinarith
    refine ⟨fun i _ ↦ ⟨mul_nonneg (inv_nonneg.mpr hSn_pos.le) (hp_nn _ i), ?_⟩, ?_, ?_⟩
    · rw [inv_mul_le_iff₀ hSn_pos, mul_one]
      exact Finset.single_le_sum (fun j _ ↦ hp_nn _ j) (Finset.mem_univ i)
    · simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      intro i hi; simp [vseq, hp_app, hi]
    · simp only [Set.mem_ofPred_eq, vseq, ← Finset.mul_sum]; exact inv_mul_cancel₀ hSn_pos.ne'
  obtain ⟨uFun, huK, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hv_mem
  let u : B →₀ ℝ := Finsupp.equivFunOnFinite.symm uFun
  refine ⟨u, fun i ↦ (huK.1 i trivial).1, fun i hi ↦ ?_, huK.2.2, fun i hi ↦ ?_⟩
  · have := Set.mem_iInter₂.mp huK.2.1 i hi; simpa [u] using this
  · have hlim1 : Tendsto (fun n ↦ ∑ j : B, vseq (φ n) j *
        M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)) atTop
        (𝓝 (M.geometricForm (Finsupp.single i 1) u)) := by
      rw [geometricForm_single_eq_sum]
      have hgen : ∀ s : Finset B, Tendsto (fun n ↦ ∑ j ∈ s, vseq (φ n) j *
          M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)) atTop
          (𝓝 (∑ j ∈ s, u j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1))) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a t ha ih =>
          simp_rw [Finset.sum_cons]
          exact ((tendsto_pi_nhds.mp hφ_lim a).mul_const _).add ih
      exact hgen Finset.univ
    have hlim0 : Tendsto (fun n ↦ ∑ j : B, vseq (φ n) j *
        M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)) atTop (𝓝 0) := by
      let C : ℝ := 1 + |M.geometricForm (Finsupp.single i 1) q|
      have hbound : ∀ n : ℕ, ‖∑ j : B, vseq (φ n) j *
          M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)‖ ≤
          (((n + 1 : ℕ) : ℝ) * (2 * ε))⁻¹ * C := fun n ↦ by
        set k := K₁ + φ n + 1
        have hk : k ≥ K₁ := by omega
        have hSk_ge : ((n + 1 : ℕ) : ℝ) * (2 * ε) ≤ S k := by
          have h1 := hS_ge (φ n + 1)
          have h2 : n ≤ φ n := hφ_mono.id_le n
          have h3 : ((n + 1 : ℕ) : ℝ) ≤ ((φ n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show n + 1 ≤ φ n + 1 by omega)
          rw [show K₁ + (φ n + 1) = k by omega] at h1; nlinarith
        have hSk_pos : 0 < S k := lt_of_lt_of_le (by positivity) hSk_ge
        have hsum_eq : ∑ j : B, vseq (φ n) j *
            M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) =
            (S k)⁻¹ * (M.geometricForm (Finsupp.single i 1) (β k) -
              M.geometricForm (Finsupp.single i 1) q) := by
          have hp_eq : M.geometricForm (Finsupp.single i 1) (p k) =
              M.geometricForm (Finsupp.single i 1) (β k) -
                M.geometricForm (Finsupp.single i 1) q := by
            have := congrArg (M.geometricForm (Finsupp.single i 1)) (hdecomp k hk)
            rw [map_add] at this; linarith
          rw [← hp_eq, geometricForm_single_eq_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [vseq, k, mul_assoc]
        rw [hsum_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hSk_pos)]
        have habs_sub : |M.geometricForm (Finsupp.single i 1) (β k) -
            M.geometricForm (Finsupp.single i 1) q| ≤ C := by
          have := abs_sub (M.geometricForm (Finsupp.single i 1) (β k))
            (M.geometricForm (Finsupp.single i 1) q)
          have : |M.geometricForm (Finsupp.single i 1) (β k)| < 1 := abs_lt.mpr (hIoo k hk i hi)
          linarith
        exact (mul_le_mul_of_nonneg_left habs_sub (inv_nonneg.mpr hSk_pos.le)).trans
          (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hSk_ge) (by positivity))
      have htop : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (2 * ε)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const (by linarith)
      exact squeeze_zero_norm hbound
        (by simpa using (tendsto_inv_atTop_zero.comp htop).mul_const C)
    exact tendsto_nhds_unique hlim1 hlim0

/-- Step C: on the Coxeter-graph connected component `J₀` of `i₀` inside `J`, the restriction `u₀`
of the null vector `u` to `J₀` is strictly positive on `J₀` and spans the entire `J₀`-radical. -/
private lemma component_radical_one_dim [Finite B] (M : CoxeterMatrix B) {J : Set B}
    {u : B →₀ ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_supp : ∀ i, i ∉ J → u i = 0)
    (hu_null : ∀ i ∈ J, M.geometricForm (Finsupp.single i 1) u = 0)
    {i₀ : B} (hi₀J : i₀ ∈ J) (hu₀_pos : 0 < u i₀) :
    let adjJ : B → B → Prop := fun a b ↦ a ∈ J ∧ b ∈ J ∧ a ≠ b ∧ M a b ≠ 2
    let J₀ : Set B := {j : B | Relation.ReflTransGen adjJ i₀ j}
    ∃ u₀ : B →₀ ℝ,
      (∀ i ∈ J₀, u₀ i = u i) ∧ (∀ i, i ∉ J₀ → u₀ i = 0) ∧
      (J₀ ⊆ J) ∧ (i₀ ∈ J₀) ∧
      (∀ a ∈ J₀, ∀ b ∈ J, b ∉ J₀ →
        M.geometricForm (Finsupp.single a 1) (Finsupp.single b 1) = 0) ∧
      (∀ j ∈ J₀, 0 < u₀ j) ∧
      (∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) u₀ = 0) ∧
      (∀ x : B →₀ ℝ, (∀ i, i ∉ J₀ → x i = 0) →
        (∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) x = 0) → ∃ c : ℝ, x = c • u₀) := by
  classical
  have : Fintype B := Fintype.ofFinite B
  intro adjJ J₀
  let u₀ : B →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ J₀ then u i else 0)
  have hu₀_in : ∀ i ∈ J₀, u₀ i = u i := fun i hi ↦ by
    change (if i ∈ J₀ then u i else 0) = u i; simp [hi]
  have hu₀_out : ∀ i, i ∉ J₀ → u₀ i = 0 := fun i hi ↦ by
    change (if i ∈ J₀ then u i else 0) = 0; simp [hi]
  have hu₀_nn : ∀ i, 0 ≤ u₀ i := fun i ↦ by
    by_cases hi : i ∈ J₀
    · rw [hu₀_in i hi]; exact hu_nn i
    · rw [hu₀_out i hi]
  have hJ₀_sub : J₀ ⊆ J := fun j hj ↦ by
    induction hj with
    | refl => exact hi₀J
    | tail _ hstep _ => exact hstep.2.1
  have hisol : ∀ a ∈ J₀, ∀ b ∈ J, b ∉ J₀ →
      M.geometricForm (Finsupp.single a 1) (Finsupp.single b 1) = 0 := fun a ha b hbJ hbnot ↦ by
    have hab : a ≠ b := fun h ↦ hbnot (h ▸ ha)
    have h2 : M a b = 2 := by_contra fun hne2 ↦
      hbnot (Relation.ReflTransGen.tail ha ⟨hJ₀_sub ha, hbJ, hab, hne2⟩)
    simp [M.geometricForm_single_single, h2, Real.cos_pi_div_two]
  have hu₀_null : ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) u₀ = 0 := fun i hi ↦ by
    rw [← hu_null i (hJ₀_sub hi), geometricForm_single_eq_sum, geometricForm_single_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ J₀
    · rw [hu₀_in j hj]
    · by_cases hjJ : j ∈ J
      · rw [hu₀_out j hj, hisol i hi j hjJ hj, mul_zero, mul_zero]
      · rw [hu₀_out j hj, hu_supp j hjJ]
  have hu₀_strict : ∀ j ∈ J₀, 0 < u₀ j := fun j hj ↦ by
    induction hj with
    | refl => rwa [hu₀_in i₀ Relation.ReflTransGen.refl]
    | @tail a b ha hab ih =>
      have hbJ₀ : b ∈ J₀ := Relation.ReflTransGen.tail ha hab
      rcases eq_or_lt_of_le (hu₀_nn b) with hb0 | hbpos
      · exfalso
        have hsum0 := hu₀_null b hbJ₀
        rw [geometricForm_single_eq_sum] at hsum0
        have hterm_le : ∀ c ∈ (Finset.univ : Finset B),
            u₀ c * M.geometricForm (Finsupp.single b 1) (Finsupp.single c 1) ≤ 0 := fun c _ ↦ by
          by_cases hcb : c = b
          · subst hcb; rw [← hb0, zero_mul]
          · exact mul_nonpos_of_nonneg_of_nonpos (hu₀_nn c)
              (M.geometricForm_single_single_le_zero_of_ne (Ne.symm hcb))
        have ha0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp hsum0 a (Finset.mem_univ a)
        have hneg : M.geometricForm (Finsupp.single b 1) (Finsupp.single a 1) < 0 :=
          (M.geometricForm_single_single_lt_zero_iff b a).mpr
            ⟨hab.2.2.1.symm, by rw [M.symmetric]; exact hab.2.2.2⟩
        nlinarith
      · exact hbpos
  refine ⟨u₀, hu₀_in, hu₀_out, hJ₀_sub, Relation.ReflTransGen.refl, hisol, hu₀_strict, hu₀_null, ?_⟩
  intro x hx_supp hx_null
  let t : B → ℝ := fun i ↦ if i ∈ J₀ then x i / u₀ i else 0
  have hxt : ∀ i : B, x i = t i * u₀ i := fun i ↦ by
    by_cases hi : i ∈ J₀
    · simp only [t, hi, ↓reduceIte, div_mul_cancel₀ _ (hu₀_strict i hi).ne']
    · simp [t, hi, hx_supp i hi]
  let g : B → B → ℝ := fun i j ↦
    u₀ i * u₀ j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1)
  have hg_symm : ∀ i j, g i j = g j i := fun i j ↦ by
    simp only [g, M.geometricForm_comm (Finsupp.single i 1)]; ring
  have hg_row : ∀ i : B, ∑ j : B, g i j = 0 := fun i ↦ by
    by_cases hi : i ∈ J₀
    · have := hu₀_null i hi; rw [geometricForm_single_eq_sum] at this
      calc ∑ j : B, g i j = u₀ i * ∑ j : B,
            u₀ j * M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g]; ring
        _ = 0 := by rw [this, mul_zero]
    · exact Finset.sum_eq_zero fun j _ ↦ by simp [g, hu₀_out i hi]
  have hBxx : M.geometricForm x x = 0 := by
    rw [geometricForm_eq_sum_single]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ J₀
      · rw [hx_null i hi, mul_zero]
      · rw [hx_supp i hi, zero_mul]
  have hquad : ∑ i : B, ∑ j : B, (t i - t j) ^ 2 * (-g i j) = 2 * M.geometricForm x x := by
    have hsplit : ∀ i j : B, (t i - t j) ^ 2 * (-g i j) =
        -(t i ^ 2 * g i j) - t j ^ 2 * g i j + 2 * (t i * t j * g i j) := fun i j ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h1 : ∑ i : B, ∑ j : B, t i ^ 2 * g i j = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, hg_row i, mul_zero]
    have h2 : ∑ i : B, ∑ j : B, t j ^ 2 * g i j = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp_rw [hg_symm _ j]; rw [← Finset.mul_sum, hg_row j, mul_zero]
    have h3 : ∑ i : B, ∑ j : B, 2 * (t i * t j * g i j) = 2 * M.geometricForm x x := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [geometricForm_eq_sum_single]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [geometricForm_single_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hxt i, hxt j]; simp only [g]; ring
    rw [h1, h2, h3]; ring
  have hpair_nn : ∀ i j : B, 0 ≤ (t i - t j) ^ 2 * (-g i j) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · refine mul_nonneg (sq_nonneg _) ?_
      have hle0 := M.geometricForm_single_single_le_zero_of_ne hij
      simp only [g]; nlinarith [mul_nonneg (hu₀_nn i) (hu₀_nn j)]
  rw [hBxx, mul_zero] at hquad
  have hrow0 : ∀ i : B, ∑ j : B, (t i - t j) ^ 2 * (-g i j) = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hpair_nn a b).mp
      hquad i (Finset.mem_univ i)
  have hterm0 : ∀ i j : B, (t i - t j) ^ 2 * (-g i j) = 0 := fun i j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpair_nn i k).mp (hrow0 i) j (Finset.mem_univ j)
  have ht_const : ∀ j ∈ J₀, t j = t i₀ := fun j hj ↦ by
    induction hj with
    | refl => rfl
    | @tail a b ha hab ih =>
      have hbJ₀ : b ∈ J₀ := Relation.ReflTransGen.tail ha hab
      have hneg := (M.geometricForm_single_single_lt_zero_iff a b).mpr ⟨hab.2.2.1, hab.2.2.2⟩
      have hg_neg : 0 < -g a b := by
        simp only [g]; nlinarith [mul_pos (hu₀_strict a ha) (hu₀_strict b hbJ₀)]
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm0 a b)).resolve_right hg_neg.ne')]
  refine ⟨t i₀, ?_⟩
  ext j; by_cases hj : j ∈ J₀
  · rw [smul_apply, smul_eq_mul, hxt j, ht_const j hj]
  · simp [hx_supp j hj, hu₀_out j hj]

/-- Step D: isolate `J₀`-reflections from the shifted chain `β'`, apply pigeonhole to the
finitely many `(-1, 1)` pairings, and extract a strictly increasing subsequence `k` with
`γ (k r) = γ (k 0) + c r • u₀` and `B(β' 0, u₀) = 0`. -/
private lemma exists_isolated_component_shifts [Finite B]
    {β' : ℕ → (B →₀ ℝ)} {idx' : ℕ → B} {J J₀ : Set B} {u₀ : B →₀ ℝ} {i₀ : B} {ε : ℝ}
    (hβ'_pos : ∀ n, β' n ∈ cs.posGeometricRoots)
    (hidx'J : ∀ n, idx' n ∈ J)
    (hstep' : ∀ n, β' (n + 1) = cs.geometricRepresentation (cs.simple (idx' n)) (β' n))
    (hIoo' : ∀ n, ∀ i ∈ J, M.geometricForm (Finsupp.single i 1) (β' n) ∈ Set.Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hgap' : ∀ n, ε ≤ -M.geometricForm (Finsupp.single (idx' n) 1) (β' n))
    (hinf_i₀ : {n : ℕ | idx' n = i₀}.Infinite)
    (hJ₀_sub : J₀ ⊆ J) (hi₀J₀ : i₀ ∈ J₀)
    (hisol : ∀ a ∈ J₀, ∀ b ∈ J, b ∉ J₀ →
      M.geometricForm (Finsupp.single a 1) (Finsupp.single b 1) = 0)
    (hu₀_out : ∀ i, i ∉ J₀ → u₀ i = 0) (hu₀_strict : ∀ j ∈ J₀, 0 < u₀ j)
    (hu₀_null : ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) u₀ = 0)
    (hrad : ∀ x : B →₀ ℝ, (∀ i, i ∉ J₀ → x i = 0) →
      (∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) x = 0) → ∃ c : ℝ, x = c • u₀) :
    ∃ (γ : ℕ → (B →₀ ℝ)) (k : ℕ → ℕ) (c : ℕ → ℝ),
      γ 0 = β' 0 ∧
      (∀ n, idx' n ∈ J₀ → γ (n + 1) = cs.geometricRepresentation (cs.simple (idx' n)) (γ n)) ∧
      (∀ n, idx' n ∉ J₀ → γ (n + 1) = γ n) ∧
      (∀ n, γ n ∈ cs.geometricRoots) ∧
      (∀ n, ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) (γ n) =
        M.geometricForm (Finsupp.single i 1) (β' n)) ∧
      StrictMono k ∧ (∀ r, γ (k r) = γ (k 0) + c r • u₀) ∧
      M.geometricForm (γ (k 0)) u₀ = 0 ∧ M.geometricForm (β' 0) u₀ = 0 := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let γ : ℕ → (B →₀ ℝ) := Nat.rec (β' 0) fun n prev ↦
    if idx' n ∈ J₀ then cs.geometricRepresentation (cs.simple (idx' n)) prev else prev
  have hγ_in : ∀ n, idx' n ∈ J₀ →
      γ (n + 1) = cs.geometricRepresentation (cs.simple (idx' n)) (γ n) := fun n h ↦ by
    change (if idx' n ∈ J₀ then cs.geometricRepresentation (cs.simple (idx' n)) (γ n) else γ n) = _
    simp [h]
  have hγ_out : ∀ n, idx' n ∉ J₀ → γ (n + 1) = γ n := fun n h ↦ by
    change (if idx' n ∈ J₀ then cs.geometricRepresentation (cs.simple (idx' n)) (γ n) else γ n) = _
    simp [h]
  have hγ_root : ∀ n, γ n ∈ cs.geometricRoots := fun n ↦ by
    induction n with
    | zero => exact (cs.mem_posGeometricRoots.mp (hβ'_pos 0)).1
    | succ n ih =>
      by_cases h : idx' n ∈ J₀
      · rw [hγ_in n h]; exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff _).mpr ih
      · rw [hγ_out n h]; exact ih
  have hform_of_out : ∀ {v : B →₀ ℝ}, (∀ j, v j ≠ 0 → j ∈ J \ J₀) →
      ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) v = 0 := fun {v} hv i hi ↦ by
    rw [geometricForm_single_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hne : v j = 0
    · rw [hne, zero_mul]
    · obtain ⟨hjJ, hjnot⟩ := hv j hne; rw [hisol i hi j hjJ hjnot, mul_zero]
  have hdiff_out : ∀ n, ∀ j, (β' n - γ n) j ≠ 0 → j ∈ J \ J₀ := by
    intro n; induction n with
    | zero => simp [γ]
    | succ n ih =>
      intro j hj
      by_cases hidx0 : idx' n ∈ J₀
      · rw [hγ_in n hidx0] at hj
        have hfeq : M.geometricForm (Finsupp.single (idx' n) 1) (γ n) =
            M.geometricForm (Finsupp.single (idx' n) 1) (β' n) := by
          have h0 := hform_of_out ih (idx' n) hidx0; rw [map_sub] at h0; linarith
        have hsub_eq : β' (n + 1) - cs.geometricRepresentation (cs.simple (idx' n)) (γ n) =
            β' n - γ n := by
          rw [hstep' n, cs.geometricRepresentation_simple, M.geometricReflection_apply,
            M.geometricReflection_apply, hfeq]; module
        exact ih j (hsub_eq ▸ hj)
      · rw [hγ_out n hidx0] at hj
        by_cases hj_eq : j = idx' n
        · exact hj_eq ▸ ⟨hidx'J n, hidx0⟩
        · refine ih j ?_
          rw [sub_apply, hstep' n, cs.geometricRepresentation_simple,
            M.geometricReflection_apply_apply_of_ne hj_eq] at hj
          exact hj
  have hγ_form : ∀ n, ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) (γ n) =
      M.geometricForm (Finsupp.single i 1) (β' n) := fun n i hi ↦ by
    have h0 := hform_of_out (hdiff_out n) i hi; rw [map_sub] at h0; linarith
  have hγ_diff_supp : ∀ n, ∀ j, j ∉ J₀ → (γ n - γ 0) j = 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro j hj
      by_cases hidx0 : idx' n ∈ J₀
      · rw [sub_apply, hγ_in n hidx0, cs.geometricRepresentation_simple,
          M.geometricReflection_apply_apply_of_ne (fun h ↦ hj (by rw [h]; exact hidx0))]
        exact ih j hj
      · rw [hγ_out n hidx0]; exact ih j hj
  let T : ℕ → ℝ := fun n ↦ ∑ i : B, if i ∈ J₀ then γ n i else 0
  have hT_step : ∀ n, (idx' n ∈ J₀ → T n + 2 * ε ≤ T (n + 1)) ∧
      (idx' n ∉ J₀ → T (n + 1) = T n) := fun n ↦ by
    refine ⟨fun hidx0 ↦ ?_, fun hnot ↦ by simp only [T, hγ_out n hnot]⟩
    have hdiff : ∀ i : B, (if i ∈ J₀ then γ (n + 1) i else 0) =
        (if i ∈ J₀ then γ n i else 0) +
          if i = idx' n then -(2 * M.geometricForm (Finsupp.single (idx' n) 1) (β' n)) else 0 := by
      intro i; rw [hγ_in n hidx0]
      by_cases hi : i = idx' n
      · subst hi
        simp only [hidx0, ↓reduceIte, cs.geometricRepresentation_simple,
          M.geometricReflection_apply, sub_apply, smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one, hγ_form n (idx' n) hidx0]; ring
      · by_cases hi0 : i ∈ J₀ <;> simp [hi, hi0, cs.geometricRepresentation_simple]
    have hsum : T (n + 1) = T n - 2 * M.geometricForm (Finsupp.single (idx' n) 1) (β' n) := by
      simp only [T, hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    linarith [hgap' n]
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun n ↦ by
    by_cases h : idx' n ∈ J₀
    · linarith [(hT_step n).1 h]
    · rw [(hT_step n).2 h]
  let f : ℕ → (B → ℝ) := fun n i ↦ if i ∈ J₀ then M.geometricForm (Finsupp.single i 1) (γ n) else 0
  have hf_range_fin : (Set.range f).Finite := by
    refine (Set.Finite.pi (fun _ : B ↦ cs.finite_geometricForm_Ioo.insert 0)).subset ?_
    rintro _ ⟨n, rfl⟩ i _
    by_cases hi : i ∈ J₀
    · simp only [f, hi, ↓reduceIte, hγ_form n i hi]
      exact Or.inr ⟨Finsupp.single i 1, cs.single_mem_geometricRoots i, β' n,
        (cs.mem_posGeometricRoots.mp (hβ'_pos n)).1, abs_lt.mpr (hIoo' n i (hJ₀_sub hi)), rfl⟩
    · simp [f, hi]
  have : Finite (Set.range f) := hf_range_fin.to_subtype
  obtain ⟨⟨y, _⟩, hy_inf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨f n, Set.mem_range_self n⟩ : Set.range f))
  let A : Set ℕ := {n : ℕ | f n = y}
  have hA_inf : A.Infinite :=
    (Set.infinite_coe_iff.mp hy_inf).mono fun _ hn ↦ congrArg Subtype.val hn
  have hnext : ∀ a : ℕ, ∃ b ∈ A, a < b ∧ T a < T b := fun a ↦ by
    have hex_t : ∃ t ≥ a, idx' t = i₀ := by
      by_contra hno; push Not at hno
      exact hinf_i₀ ((Finset.range a).finite_toSet.subset fun t ht ↦ by
        simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hno t (by omega) ht)
    obtain ⟨t, hat, ht⟩ := hex_t
    have hex_b : ∃ b ∈ A, t + 1 ≤ b := by
      by_contra hno; push Not at hno
      exact hA_inf ((Finset.range (t + 1)).finite_toSet.subset fun b hb ↦ by
        simp only [Finset.mem_coe, Finset.mem_range]; exact hno b hb)
    obtain ⟨b, hbA, htb⟩ := hex_b
    exact ⟨b, hbA, by omega, by linarith [hT_mono hat, (hT_step t).1 (ht ▸ hi₀J₀), hT_mono htb]⟩
  let k : ℕ → ℕ := Nat.rec hA_inf.nonempty.some fun _ prev ↦ (hnext prev).choose
  have hk_mem : ∀ r, k r ∈ A := fun r ↦ by
    cases r with
    | zero => exact hA_inf.nonempty.some_mem
    | succ r => exact (hnext (k r)).choose_spec.1
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun r ↦ (hnext (k r)).choose_spec.2.1
  have hTk_strict : StrictMono (T ∘ k) :=
    strictMono_nat_of_lt_succ fun r ↦ (hnext (k r)).choose_spec.2.2
  have hex_c : ∀ r : ℕ, ∃ c : ℝ, γ (k r) - γ (k 0) = c • u₀ := fun r ↦ by
    refine hrad (γ (k r) - γ (k 0)) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    · have h1 := hγ_diff_supp (k r) j hj; have h2 := hγ_diff_supp (k 0) j hj
      simp only [sub_apply] at h1 h2 ⊢; linarith
    · rw [map_sub]
      have heq : f (k r) i = f (k 0) i := by rw [hk_mem r, hk_mem 0]
      simp only [f, hi, ↓reduceIte] at heq; linarith
  let c : ℕ → ℝ := fun r ↦ (hex_c r).choose
  have hγ_c : ∀ r, γ (k r) = γ (k 0) + c r • u₀ := fun r ↦ eq_add_of_sub_eq' (hex_c r).choose_spec
  have hU_pos : 0 < ∑ i : B, if i ∈ J₀ then u₀ i else 0 :=
    Finset.sum_pos' (fun i _ ↦ by
      split_ifs with hi
      · exact (hu₀_strict i hi).le
      · exact le_rfl)
      ⟨i₀, Finset.mem_univ i₀, by simp [hi₀J₀, hu₀_strict i₀ hi₀J₀]⟩
  have hTc : ∀ r, T (k r) = T (k 0) + c r * ∑ i : B, if i ∈ J₀ then u₀ i else 0 := fun r ↦ by
    have hpt : ∀ i : B, (if i ∈ J₀ then γ (k r) i else 0) =
        (if i ∈ J₀ then γ (k 0) i else 0) + c r * (if i ∈ J₀ then u₀ i else 0) := fun i ↦ by
      by_cases hi : i ∈ J₀ <;> simp [hi, hγ_c r]
    simp only [T, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc1_pos : 0 < c 1 := by
    have hlt : T (k 0) < T (k 1) := hTk_strict zero_lt_one
    rw [hTc 1] at hlt; nlinarith
  have hu₀_self : M.geometricForm u₀ u₀ = 0 := by
    rw [geometricForm_eq_sum_single]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ J₀
      · rw [hu₀_null i hi, mul_zero]
      · rw [hu₀_out i hi, zero_mul]
  have hBγk0_u₀ : M.geometricForm (γ (k 0)) u₀ = 0 := by
    have h1 := cs.geometricForm_self_of_mem_geometricRoots (hγ_root (k 1))
    have h0 := cs.geometricForm_self_of_mem_geometricRoots (hγ_root (k 0))
    rw [hγ_c 1] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, hu₀_self,
      M.geometricForm_comm u₀ (γ (k 0)), smul_eq_mul, mul_zero, add_zero] at h1
    nlinarith
  have hBβ'0_u₀ : M.geometricForm (β' 0) u₀ = 0 := by
    have hdiff0 : M.geometricForm (γ (k 0) - γ 0) u₀ = 0 := by
      rw [geometricForm_eq_sum_single]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i ∈ J₀
        · rw [hu₀_null i hi, mul_zero]
        · rw [hγ_diff_supp (k 0) i hi, zero_mul]
    rw [map_sub, LinearMap.sub_apply, hBγk0_u₀] at hdiff0
    change M.geometricForm (γ 0) u₀ = 0; linarith
  exact ⟨γ, k, c, rfl, hγ_in, hγ_out, hγ_root, hγ_form, hk_strict, hγ_c, hBγk0_u₀, hBβ'0_u₀⟩

/-- Step E: from `B(β' 0, u₀) = 0` and connectedness of `(β' 0).support`, deduce `γ = β'` and
derive `m + 1` distinct roots strictly dominated by `β' (k (m + 1))`, contradicting
`cs.domDepth ≤ m`. -/
private lemma false_of_isolated_component_shifts [Finite B] (m : ℕ)
    {β' γ : ℕ → (B →₀ ℝ)} {idx' : ℕ → B} {k : ℕ → ℕ} {c : ℕ → ℝ}
    {J J₀ : Set B} {u₀ : B →₀ ℝ} {i₀ : B}
    (hβ' : ∀ n, β' n ∈ cs.smallRoots m)
    (hidx'J : ∀ n, idx' n ∈ J)
    (hform' : ∀ n, M.geometricForm (Finsupp.single (idx' n) 1) (β' n) < 0)
    (hstep' : ∀ n, β' (n + 1) = cs.geometricRepresentation (cs.simple (idx' n)) (β' n))
    (hinf_i₀ : {n : ℕ | idx' n = i₀}.Infinite)
    (hi₀J₀ : i₀ ∈ J₀)
    (hisol : ∀ a ∈ J₀, ∀ b ∈ J, b ∉ J₀ →
      M.geometricForm (Finsupp.single a 1) (Finsupp.single b 1) = 0)
    (hu₀_out : ∀ i, i ∉ J₀ → u₀ i = 0) (hu₀_strict : ∀ j ∈ J₀, 0 < u₀ j)
    (hu₀_null : ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) u₀ = 0)
    (hγ0 : γ 0 = β' 0)
    (hγ_in : ∀ n, idx' n ∈ J₀ →
      γ (n + 1) = cs.geometricRepresentation (cs.simple (idx' n)) (γ n))
    (hγ_out : ∀ n, idx' n ∉ J₀ → γ (n + 1) = γ n)
    (hγ_root : ∀ n, γ n ∈ cs.geometricRoots)
    (hγ_form : ∀ n, ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) (γ n) =
      M.geometricForm (Finsupp.single i 1) (β' n))
    (hk_strict : StrictMono k) (hγ_c : ∀ r, γ (k r) = γ (k 0) + c r • u₀)
    (hBγk0_u₀ : M.geometricForm (γ (k 0)) u₀ = 0)
    (hBβ'0_u₀ : M.geometricForm (β' 0) u₀ = 0) : False := by
  classical
  have : Fintype B := Fintype.ofFinite B
  have hno_adj : ∀ j ∈ (β' 0).support, j ∉ J₀ → ∀ i ∈ J₀,
      M.geometricForm (Finsupp.single j 1) (Finsupp.single i 1) = 0 := by
    have hBu₀_le : ∀ j : B, M.geometricForm (Finsupp.single j 1) u₀ ≤ 0 := fun j ↦ by
      by_cases hj : j ∈ J₀
      · rw [hu₀_null j hj]
      · rw [geometricForm_single_eq_sum]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        by_cases hi : i ∈ J₀
        · exact mul_nonpos_of_nonneg_of_nonpos (hu₀_strict i hi).le
            (M.geometricForm_single_single_le_zero_of_ne fun h ↦ hj (h ▸ hi))
        · rw [hu₀_out i hi, zero_mul]
    have hterm_le : ∀ j ∈ (Finset.univ : Finset B),
        β' 0 j * M.geometricForm (Finsupp.single j 1) u₀ ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (cs.posGeometricRoots_coord_nonneg (hβ' 0).1 j) (hBu₀_le j)
    rw [geometricForm_eq_sum_single] at hBβ'0_u₀
    intro j hj_supp hj_not i hi
    have hj0 := (Finset.sum_eq_zero_iff_of_nonpos hterm_le).mp hBβ'0_u₀ j (Finset.mem_univ j)
    have hβj_pos : 0 < β' 0 j := lt_of_le_of_ne (cs.posGeometricRoots_coord_nonneg (hβ' 0).1 j)
      (Ne.symm (Finsupp.mem_support_iff.mp hj_supp))
    have hBju : M.geometricForm (Finsupp.single j 1) u₀ = 0 :=
      (mul_eq_zero.mp hj0).resolve_left hβj_pos.ne'
    rw [geometricForm_single_eq_sum] at hBju
    have hinner_le : ∀ a ∈ (Finset.univ : Finset B),
        u₀ a * M.geometricForm (Finsupp.single j 1) (Finsupp.single a 1) ≤ 0 := fun a _ ↦ by
      by_cases ha : a ∈ J₀
      · exact mul_nonpos_of_nonneg_of_nonpos (hu₀_strict a ha).le
          (M.geometricForm_single_single_le_zero_of_ne fun h ↦ hj_not (h ▸ ha))
      · rw [hu₀_out a ha, zero_mul]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonpos hinner_le).mp hBju i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi0).resolve_left (hu₀_strict i hi).ne'
  have hmeet : ∃ i₁ ∈ (β' 0).support, i₁ ∈ J₀ := by
    by_contra hdisj; push Not at hdisj
    have hB0 : ∀ i ∈ J₀, M.geometricForm (Finsupp.single i 1) (β' 0) = 0 := fun i hi ↦ by
      rw [geometricForm_single_eq_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : β' 0 j = 0
      · rw [hj, zero_mul]
      · rw [M.geometricForm_comm, hno_adj j (Finsupp.mem_support_iff.mpr hj)
          (hdisj j (Finsupp.mem_support_iff.mpr hj)) i hi, mul_zero]
    have hγ_const : ∀ n, γ n = β' 0 := fun n ↦ by
      induction n with
      | zero => exact hγ0
      | succ n ih =>
        by_cases h : idx' n ∈ J₀
        · rw [hγ_in n h, ih, cs.geometricRepresentation_simple,
            M.geometricReflection_apply_of_eq_zero (hB0 _ h)]
        · rw [hγ_out n h, ih]
    obtain ⟨n, hn⟩ := hinf_i₀.nonempty
    have hlt := hform' n; rw [hn] at hlt
    rw [← hγ_form n i₀ hi₀J₀, hγ_const n, hB0 i₀ hi₀J₀] at hlt
    exact lt_irrefl 0 hlt
  obtain ⟨i₁, hi₁_supp, hi₁J₀⟩ := hmeet
  have hsupp0 : ∀ j, β' 0 j ≠ 0 → j ∈ J₀ := fun j hj ↦ by
    have hpath := (cs.connected_support_of_mem_posGeometricRoots (hβ' 0).1).2
      i₁ hi₁_supp j (Finsupp.mem_support_iff.mpr hj)
    clear hj
    induction hpath with
    | refl => exact hi₁J₀
    | @tail a b _ hstep ih =>
      by_contra hbnot
      have h0 := hno_adj b hstep.2.1 hbnot a ih
      have hneg := (M.geometricForm_single_single_lt_zero_iff b a).mpr
        ⟨hstep.2.2.1.symm, by rw [M.symmetric]; exact hstep.2.2.2⟩
      linarith
  have hγ_eq_β' : ∀ n, (∀ j, β' n j ≠ 0 → j ∈ J₀) ∧ γ n = β' n := fun n ↦ by
    induction n with
    | zero => exact ⟨hsupp0, hγ0⟩
    | succ n ih =>
      have hidx0 : idx' n ∈ J₀ := by
        by_contra hnot
        have h0 : M.geometricForm (Finsupp.single (idx' n) 1) (β' n) = 0 := by
          rw [geometricForm_single_eq_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : β' n j = 0
          · rw [hj, zero_mul]
          · rw [M.geometricForm_comm, hisol j (ih.1 j hj) (idx' n) (hidx'J n) hnot, mul_zero]
        linarith [hform' n]
      refine ⟨fun j hj ↦ ?_, by rw [hγ_in n hidx0, ih.2, hstep' n]⟩
      by_cases hji : j = idx' n
      · exact hji ▸ hidx0
      · rw [hstep' n, cs.geometricRepresentation_simple,
          M.geometricReflection_apply_apply_of_ne hji] at hj
        exact ih.1 j hj
  have hdep_eq : ∀ n, cs.rootDepth (β' n) = cs.rootDepth (β' 0) + n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hne : β' n ≠ Finsupp.single (idx' n) 1 := fun h ↦ by
        have hlt := hform' n; rw [h, M.geometricForm_single_self] at hlt; linarith
      rw [hstep' n, cs.rootDepth_simple_action_of_neg (hβ' n).1 hne (hform' n), ih]; omega
  have hu₀_self : M.geometricForm u₀ u₀ = 0 := by
    rw [geometricForm_eq_sum_single]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi : i ∈ J₀
      · rw [hu₀_null i hi, mul_zero]
      · rw [hu₀_out i hi, zero_mul]
  set δ := β' (k (m + 1))
  have hδ_small := hβ' (k (m + 1))
  let g : Fin (m + 1) → (B →₀ ℝ) := fun r ↦ β' (k r.val)
  have hg_inj : Function.Injective g := fun r₁ r₂ heq ↦ by
    have h1 : cs.rootDepth (β' (k r₁.val)) = cs.rootDepth (β' (k r₂.val)) :=
        congrArg cs.rootDepth heq
    rw [hdep_eq (k r₁.val), hdep_eq (k r₂.val)] at h1
    exact Fin.ext (hk_strict.injective (by omega))
  have hg_sub : Set.range g ⊆ {α ∈ cs.posGeometricRoots | cs.StrictDominates α δ} := by
    rintro _ ⟨r, rfl⟩
    have hlt_k : k r.val < k (m + 1) := hk_strict r.isLt
    have hlt_dep : cs.rootDepth (g r) < cs.rootDepth δ := by
      change cs.rootDepth (β' (k r.val)) < cs.rootDepth (β' (k (m + 1)))
      rw [hdep_eq (k r.val), hdep_eq (k (m + 1))]; omega
    have hform_one : M.geometricForm (g r) δ = 1 := by
      have h1 : g r = γ (k 0) + c r.val • u₀ := by
        change β' (k r.val) = _; rw [← (hγ_eq_β' (k r.val)).2]; exact hγ_c r.val
      have h2 : δ = γ (k 0) + c (m + 1) • u₀ := by
        change β' (k (m + 1)) = _; rw [← (hγ_eq_β' (k (m + 1))).2]; exact hγ_c (m + 1)
      rw [h1, h2]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        cs.geometricForm_self_of_mem_geometricRoots (hγ_root (k 0)), hBγk0_u₀,
        M.geometricForm_comm u₀ (γ (k 0)), hu₀_self, smul_eq_mul, mul_zero, add_zero]
    refine ⟨(hβ' (k r.val)).1,
      (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm (hβ' (k r.val)).1 hδ_small.1).mpr
        ⟨hlt_dep.le, hform_one.ge⟩,
      fun heq ↦ hlt_dep.ne (congrArg cs.rootDepth heq)⟩
  have hcard : m + 1 ≤ cs.domDepth δ := by
    rw [cs.domDepth_def]
    calc m + 1 = Fintype.card (Fin (m + 1)) := by simp
      _ = (Set.range g).ncard := by
          rw [Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card]
      _ ≤ ({α ∈ cs.posGeometricRoots | cs.StrictDominates α δ}).ncard :=
          Set.ncard_le_ncard hg_sub (cs.finite_setOf_strictDominates hδ_small.1)
  have hle_m : cs.domDepth δ ≤ m := hδ_small.2
  omega

/-- No infinite `(-1, 0)`-reflection chain can stay inside `cs.smallRoots m`. -/
private lemma not_exists_smallRoots_chain [Finite B] (m : ℕ)
    (β : ℕ → (B →₀ ℝ)) (idx : ℕ → B)
    (hβ : ∀ k, β k ∈ cs.smallRoots m)
    (hform : ∀ k, M.geometricForm (Finsupp.single (idx k) 1) (β k) ∈ Set.Ioo (-1 : ℝ) 0)
    (hstep : ∀ k, β (k + 1) = cs.geometricRepresentation (cs.simple (idx k)) (β k)) : False := by
  classical
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨ε, hε, hgap_all⟩ := cs.exists_pos_le_abs_geometricForm_of_ne_zero
  have hgap : ∀ k, ε ≤ -M.geometricForm (Finsupp.single (idx k) 1) (β k) := fun k ↦ by
    have h1 := hgap_all (Finsupp.single (idx k) 1) (cs.single_mem_geometricRoots _) (β k)
      (cs.mem_posGeometricRoots.mp (hβ k).1).1 (hform k).2.ne
      (abs_lt.mpr ⟨(hform k).1, by linarith [(hform k).2]⟩)
    rwa [abs_of_neg (hform k).2] at h1
  let J : Set B := {i : B | {k : ℕ | idx k = i}.Infinite}
  have hfin_out : (⋃ i ∈ Jᶜ, {k : ℕ | idx k = i}).Finite :=
    (Set.toFinite Jᶜ).biUnion fun i hi ↦ Set.not_infinite.mp hi
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k ≥ K₀, idx k ∈ J := by
    by_cases hne : (⋃ i ∈ Jᶜ, {k : ℕ | idx k = i}).Nonempty
    · refine ⟨hfin_out.toFinset.max' (hfin_out.toFinset_nonempty.mpr hne) + 1, fun k hk ↦ ?_⟩
      by_contra hnot
      have hle := Finset.le_max' hfin_out.toFinset k
        (hfin_out.mem_toFinset.mpr (Set.mem_biUnion hnot rfl))
      omega
    · refine ⟨0, fun k _ ↦ by_contra fun hnot ↦ hne ⟨k, Set.mem_biUnion hnot rfl⟩⟩
  have hex_seen : ∀ i ∈ J, ∃ r : ℕ, K₀ ≤ r ∧ idx r = i := fun i hi ↦ by
    by_contra hno; push Not at hno
    exact hi ((Finset.range K₀).finite_toSet.subset fun r hr ↦ by
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra hge; exact hno r (by omega) hr)
  let K₁ : ℕ := K₀ + 1 + ∑ i : B, if hi : i ∈ J then (hex_seen i hi).choose else 0
  have hseen : ∀ i ∈ J, ∃ r < K₁, idx r = i := fun i hi ↦ by
    refine ⟨(hex_seen i hi).choose, ?_, (hex_seen i hi).choose_spec.2⟩
    have hle : (hex_seen i hi).choose ≤
        ∑ j : B, if hj : j ∈ J then (hex_seen j hj).choose else 0 := by
      simpa [hi] using Finset.single_le_sum (f := fun j : B ↦
        if hj : j ∈ J then (hex_seen j hj).choose else 0) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hIoo := cs.chain_geometricForm_mem_Ioo hform hstep (fun i hi ↦ hi) hseen
  obtain ⟨u, hu_nn, hu_supp, hu_sum, hu_null⟩ := cs.exists_null_vector_on_inf_set
    (fun k ↦ (hβ k).1) hstep hε hgap (fun k hk ↦ hK₀ k (by omega)) hIoo
  have hex_i₀ : ∃ i₀ : B, 0 < u i₀ := by
    by_contra hno; push Not at hno
    have h0 : ∑ i : B, u i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hu_nn i)
    linarith
  obtain ⟨i₀, hi₀_pos⟩ := hex_i₀
  have hi₀J : i₀ ∈ J := by_contra fun hnot ↦ (hu_supp i₀ hnot ▸ hi₀_pos).false
  obtain ⟨u₀, -, hu₀_out, hJ₀_sub, hi₀J₀, hisol, hu₀_strict, hu₀_null, hrad⟩ :=
    component_radical_one_dim M hu_nn hu_supp hu_null hi₀J hi₀_pos
  let β' : ℕ → (B →₀ ℝ) := fun n ↦ β (K₁ + n)
  let idx' : ℕ → B := fun n ↦ idx (K₁ + n)
  have hinf_i₀ : {n : ℕ | idx' n = i₀}.Infinite := by
    have hshift : {k : ℕ | idx k = i₀} ⊆ (Finset.range K₁ : Set ℕ) ∪
        (fun n ↦ K₁ + n) '' {n : ℕ | idx' n = i₀} := fun k hk ↦ by
      by_cases hlt : k < K₁
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
      · exact Or.inr ⟨k - K₁, by simpa [idx', Nat.add_sub_of_le (show K₁ ≤ k by omega)] using hk,
          by dsimp only; omega⟩
    intro hfin
    exact hi₀J (((Finset.range K₁).finite_toSet.union (hfin.image _)).subset hshift)
  obtain ⟨γ, k, c, hγ0, hγ_in, hγ_out, hγ_root, hγ_form, hk_strict, hγ_c, hBγk0, hBβ'0⟩ :=
    cs.exists_isolated_component_shifts (fun n ↦ (hβ (K₁ + n)).1) (fun n ↦ hK₀ (K₁ + n) (by omega))
      (fun n ↦ by simpa [β', idx', add_assoc] using hstep (K₁ + n))
      (fun n i hi ↦ hIoo (K₁ + n) (by omega) i hi) hε (fun n ↦ hgap (K₁ + n)) hinf_i₀
      hJ₀_sub hi₀J₀ hisol hu₀_out hu₀_strict hu₀_null hrad
  exact cs.false_of_isolated_component_shifts m (fun n ↦ hβ (K₁ + n))
    (fun n ↦ hK₀ (K₁ + n) (by omega)) (fun n ↦ (hform (K₁ + n)).2)
    (fun n ↦ by simpa [β', idx', add_assoc] using hstep (K₁ + n)) hinf_i₀ hi₀J₀ hisol
    hu₀_out hu₀_strict hu₀_null hγ0 hγ_in hγ_out hγ_root hγ_form hk_strict hγ_c hBγk0 hBβ'0

end NoInfiniteChain

/-! ### Part 4: Brink--Howlett--Fu finiteness theorem (`thm:BrFu`) -/

section MainFiniteness

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private def smallRootStep (m : ℕ) (α β : B →₀ ℝ) : Prop :=
  α ∈ cs.smallRoots m ∧ β ∈ cs.smallRoots m ∧
    ∃ i : B, M.geometricForm (Finsupp.single i 1) α ∈ Set.Ioo (-1 : ℝ) 0 ∧
      β = cs.geometricRepresentation (cs.simple i) α

private noncomputable def smallRootSeeds : ℕ → Set (B →₀ ℝ)
  | 0 => Set.range (fun i : B ↦ Finsupp.single i (1 : ℝ))
  | m + 1 => Set.range (fun i : B ↦ Finsupp.single i (1 : ℝ)) ∪
      ⋃ i : B, cs.geometricRepresentation (cs.simple i) '' cs.smallRoots m

private lemma exists_seed_reflTransGen_smallRootStep (m : ℕ) {β : B →₀ ℝ}
    (hβ : β ∈ cs.smallRoots m) :
    ∃ α ∈ cs.smallRootSeeds m, Relation.ReflTransGen (cs.smallRootStep m) α β := by
  generalize hd : cs.rootDepth β = d
  induction d generalizing β with
  | zero =>
    obtain ⟨i, rfl⟩ := (cs.rootDepth_eq_zero_iff hβ.1).mp hd
    refine ⟨Finsupp.single i 1, ?_, Relation.ReflTransGen.refl⟩
    cases m with
    | zero => exact ⟨i, rfl⟩
    | succ m => exact Or.inl ⟨i, rfl⟩
  | succ d ih =>
    obtain ⟨i, hdesc⟩ := cs.exists_leftDescent_of_ne_one
      (fun h ↦ cs.not_isReflection_one (h ▸ (cs.reflectionOfPosRoot ⟨β, hβ.1⟩).property))
    have hne : β ≠ Finsupp.single i 1 := fun h ↦ by rw [h, cs.rootDepth_single] at hd; omega
    have hpos_form := (cs.isLeftDescent_reflectionOfPosRoot_iff ⟨β, hβ.1⟩ hne).mp hdesc
    set β' := cs.geometricRepresentation (cs.simple i) β
    have hβ'pos : β' ∈ cs.posGeometricRoots := by
      simpa [β', cs.geometricRepresentation_simple] using
        ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ.1, hne⟩).1
    have hβ_eq : cs.geometricRepresentation (cs.simple i) β' = β := by
      simp only [β', ← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one,
        one_apply_eq_self]
    by_cases hge : 1 ≤ M.geometricForm (Finsupp.single i 1) β
    · have hdrop := cs.domDepth_simple_action_of_one_le hβ.1 hne hge
      change cs.domDepth β' + 1 = cs.domDepth β at hdrop
      cases m with
      | zero => have := hβ.2; omega
      | succ m =>
        have hβ'm : β' ∈ cs.smallRoots m := ⟨hβ'pos, by have := hβ.2; omega⟩
        exact ⟨β, Or.inr (Set.mem_iUnion.mpr ⟨i, β', hβ'm, hβ_eq⟩), Relation.ReflTransGen.refl⟩
    · push Not at hge
      have hβ'dep : cs.rootDepth β' = d := by
        have h := cs.rootDepth_simple_action_of_pos hβ.1 hne hpos_form
        change cs.rootDepth β' + 1 = cs.rootDepth β at h; omega
      have hdom_eq := cs.domDepth_simple_action_of_abs_lt_one hβ.1 hne
        (abs_lt.mpr ⟨by linarith, hge⟩)
      have hβ'small : β' ∈ cs.smallRoots m := ⟨hβ'pos, hdom_eq.symm ▸ hβ.2⟩
      have hform' : M.geometricForm (Finsupp.single i 1) β' ∈ Set.Ioo (-1 : ℝ) 0 := by
        have horth := cs.geometricForm_geometricRepresentation (cs.simple i) (Finsupp.single i 1) β
        rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self, map_neg,
          LinearMap.neg_apply, ← cs.geometricRepresentation_simple] at horth
        exact ⟨by linarith, by linarith⟩
      obtain ⟨α, hα, hpath⟩ := ih hβ'small hβ'dep
      exact ⟨α, hα, hpath.tail ⟨hβ'small, hβ, i, hform', hβ_eq.symm⟩⟩

private lemma finite_smallRoots_of_finite_seeds [Finite B] (m : ℕ)
    (hseeds_fin : (cs.smallRootSeeds m).Finite) : (cs.smallRoots m).Finite := by
  classical
  by_contra hinf
  let desc : (B →₀ ℝ) → Set (B →₀ ℝ) := fun α ↦
    {γ | Relation.ReflTransGen (cs.smallRootStep m) α γ}
  have hcov : cs.smallRoots m ⊆ ⋃ α ∈ cs.smallRootSeeds m, desc α := fun β hβ ↦ by
    obtain ⟨α, hα, hpath⟩ := cs.exists_seed_reflTransGen_smallRootStep m hβ
    exact Set.mem_biUnion hα hpath
  have hex_seed : ∃ α ∈ cs.smallRootSeeds m, (desc α).Infinite := by
    by_contra hno; push Not at hno
    exact hinf ((hseeds_fin.biUnion fun α hα ↦ hno α hα).subset hcov)
  have hnext : ∀ α, (desc α).Infinite →
      ∃ β, cs.smallRootStep m α β ∧ (desc β).Infinite := fun α hα_inf ↦ by
    by_contra hno; push Not at hno
    have hnbr_fin : {β | cs.smallRootStep m α β}.Finite :=
      (Set.finite_range (fun i : B ↦ cs.geometricRepresentation (cs.simple i) α)).subset
        fun β ⟨_, _, i, _, hβ⟩ ↦ ⟨i, hβ.symm⟩
    have hsub : desc α ⊆ {α} ∪ ⋃ β ∈ {β | cs.smallRootStep m α β}, desc β := fun γ hγ ↦ by
      rcases Relation.ReflTransGen.cases_head hγ with rfl | ⟨β, hstep, hrest⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_biUnion hstep hrest)
    exact hα_inf (((Set.finite_singleton α).union
      (hnbr_fin.biUnion fun β hβ ↦ hno β hβ)).subset hsub)
  let seq : ℕ → {α : B →₀ ℝ // (desc α).Infinite} :=
    Nat.rec ⟨hex_seed.choose, hex_seed.choose_spec.2⟩ fun _ prev ↦
      ⟨(hnext prev.val prev.property).choose, (hnext prev.val prev.property).choose_spec.2⟩
  have hstep_seq : ∀ k, cs.smallRootStep m (seq k).val (seq (k + 1)).val :=
    fun k ↦ (hnext (seq k).val (seq k).property).choose_spec.1
  exact cs.not_exists_smallRoots_chain m (fun k ↦ (seq k).val)
    (fun k ↦ (hstep_seq k).2.2.choose) (fun k ↦ (hstep_seq k).1)
    (fun k ↦ (hstep_seq k).2.2.choose_spec.1) (fun k ↦ (hstep_seq k).2.2.choose_spec.2)

/-- **Brink--Howlett (1993) / Fu (2012) finiteness theorem (`thm:BrFu`)**: in any finitely
generated Coxeter system (`[Finite B]`), the set `cs.smallRoots m` of `m`-small roots is finite
for every `m : ℕ`. -/
theorem finite_smallRoots [Finite B] (m : ℕ) : (cs.smallRoots m).Finite := by
  induction m with
  | zero => exact cs.finite_smallRoots_of_finite_seeds 0 (Set.finite_range _)
  | succ m ih =>
    exact cs.finite_smallRoots_of_finite_seeds (m + 1)
      ((Set.finite_range _).union (Set.finite_iUnion fun _ ↦ ih.image _))

/-- Finiteness of `m`-low elements (`thm:BrFu`): in any finitely generated Coxeter system
(`[Finite B]`), the set `cs.lowElems m` of `m`-low elements is finite for every `m : ℕ`. -/
theorem finite_lowElems [Finite B] (m : ℕ) : (cs.lowElems m).Finite := by
  refine Set.Finite.of_finite_image (f := cs.smallRootInversions m) ?_
    (cs.injOn_smallRootInversions_lowElems m)
  refine (cs.finite_smallRoots m).powerset.subset ?_
  rintro _ ⟨w, -, rfl⟩
  exact Set.inter_subset_right

end MainFiniteness

/-! ### Part 5: Non-vacuity witness on `CoxeterMatrix.infiniteDihedral` -/

section Witnesses

/-- Non-vacuity witness on `CoxeterMatrix.infiniteDihedral`: `W` is nontrivial and infinite, yet
for every `m : ℕ` both `cs.smallRoots m` and `cs.lowElems m` are finite and nonempty. -/
theorem smallRootFiniteness_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      ¬ Finite CoxeterMatrix.infiniteDihedral.Group ∧
      (∀ m : ℕ, (cs.smallRoots m).Finite ∧ (cs.smallRoots m).Nonempty) ∧
      (∀ m : ℕ, (cs.lowElems m).Finite ∧ (cs.lowElems m).Nonempty) := by
  intro cs
  exact ⟨⟨1, cs.simple 0, (cs.simple_ne_one 0).symm⟩,
    CoxeterMatrix.not_finite_infiniteDihedral_group,
    fun m ↦ ⟨cs.finite_smallRoots m, ⟨Finsupp.single 0 1, cs.single_mem_smallRoots m 0⟩⟩,
    fun m ↦ ⟨cs.finite_lowElems m, ⟨1, cs.one_mem_lowElems m⟩⟩⟩

end Witnesses

end CoxeterSystem
