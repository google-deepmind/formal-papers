module

public import PaperLib.GroupTheory.Coxeter.DominanceOrder
public import PaperLib.GroupTheory.Coxeter.MaxDihedral
public import PaperLib.GroupTheory.Coxeter.TitsCone

import PaperLib.GroupTheory.Coxeter.DihedralBruhat
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.GroupTheory.Coxeter.Geometric.RankTwo

/-!
# Conjugacy of Finite Maximal Dihedral Subgroups and Bipodality Tools

For an arbitrary Coxeter system `cs : CoxeterSystem M W` (with no finiteness assumptions on `B` or
`W`), this module proves:
1. Parabolic root subsystems (`canonicalGenerators_parabolic`, `canonicalSimpleRoots_parabolic`,
   `mem_posSubRoots_parabolic_iff`, `posSubRoots_map_conj_of_minRightCosetReps`), maximality of
   conjugate rank-`2` parabolics, and Dyer's conjugacy theorem
   (`exists_conj_parabolic_of_isMaxDihedral_finite`).
2. Dominance-depth formula on minimal-coset conjugates of finite rank-`2` parabolics
   (`domDepth_geometricRepresentation_eq_ncard_le_neg_one`).
3. Infinite maximal dihedral bipodality (`domDepth_le_of_isMaxDihedral_infinite`).
4. Reflection and simple-reflection comparison lemmas and parity reduction on `I₂(m)`
   (`ncard_le_neg_one_le_of_odd`, `ncard_le_neg_one_le_of_even`,
   `ncard_le_neg_one_le_of_odd_or_even_index`).
5. Positive-semidefinite dominance chain theorem (`dominates_or_dominates_of_posSemidef`).
6. Non-vacuity witnesses on `CoxeterMatrix.infiniteDihedral` and `TauCeti.permCoxeterSystem 3`.

## Source correspondence

* Dyer (2022), conjugacy of finite maximal dihedral reflection subgroups:
  `CoxeterSystem.exists_conj_parabolic_of_isMaxDihedral_finite`.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace CoxeterSystem

section

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Part 1: Parabolic root subsystems and Dyer's conjugacy theorem -/

private lemma geometricRepresentation_involutive {s : W} (hs : s * s = 1) (x : B →₀ ℝ) :
    cs.geometricRepresentation s (cs.geometricRepresentation s x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, hs, map_one, one_apply_eq_self]

private lemma not_mem_rootInversions_of_mem_posSubRoots {H : Subgroup W} {w : W}
    (hw : w ∈ cs.minRightCosetReps H) {β : B →₀ ℝ} (hβ : β ∈ cs.posSubRoots H) :
    β ∉ cs.rootInversions w := fun hinv ↦ by
  have hmem : (cs.reflectionOfPosRoot ⟨β, hβ.1⟩).val ∈ cs.subLeftInversions H w :=
    cs.mem_subLeftInversions.mpr
      ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff w ⟨β, hβ.1⟩).mpr hinv, hβ.2⟩
  rw [cs.mem_minRightCosetReps.mp hw] at hmem; exact hmem

private lemma parabolic_induction {J : Set B} {p : W → Prop} (h1 : p 1)
    (hstep : ∀ k ∈ J, ∀ w : W, p w → p (cs.simple k * w)) {u : W} (hu : u ∈ cs.parabolic J) :
    p u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu; clear hu
  induction ω with
  | nil => simpa using h1
  | cons k l ih =>
    rw [cs.wordProd_cons]; exact hstep k (hω k (by simp)) _ (ih fun b hb ↦ hω b (by simp [hb]))

private lemma geometricRepresentation_apply_eq_of_mem_parabolic {J : Set B} {u : W}
    (hu : u ∈ cs.parabolic J) (v : B →₀ ℝ) {m : B} (hm : m ∉ J) :
    cs.geometricRepresentation u v m = v m :=
  cs.parabolic_induction (p := fun x ↦ ∀ v : B →₀ ℝ, cs.geometricRepresentation x v m = v m)
    (fun _ ↦ by simp) (fun k hk _ ih v ↦ by
      rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
        M.geometricReflection_apply_apply_of_ne (by rintro rfl; exact hm hk), ih v]) hu v

private lemma geometricRepresentation_sub_mem_of_closure {U : Submodule ℝ (B →₀ ℝ)} {R : Set W}
    (hR : ∀ t ∈ R, ∃ γ : cs.posGeometricRoots, γ.val ∈ U ∧ (cs.reflectionOfPosRoot γ).val = t)
    {w : W} (hw : w ∈ Subgroup.closure R) (v : B →₀ ℝ) :
    cs.geometricRepresentation w v - v ∈ U := by
  let K : Subgroup W :=
    { carrier := {x : W | ∀ u : B →₀ ℝ, cs.geometricRepresentation x u - u ∈ U}
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun {x y} hx hy u ↦ by
        rw [map_mul, mul_apply_eq_comp,
          ← sub_add_sub_cancel (cs.geometricRepresentation x (cs.geometricRepresentation y u))
            (cs.geometricRepresentation y u) u]
        exact U.add_mem (hx _) (hy u)
      inv_mem' := fun {x} hx u ↦ by
        rw [show cs.geometricRepresentation x⁻¹ u - u =
            -(cs.geometricRepresentation x (cs.geometricRepresentation x⁻¹ u) -
              cs.geometricRepresentation x⁻¹ u) by rw [Representation.self_inv_apply, neg_sub]]
        exact U.neg_mem (hx _) }
  exact ((Subgroup.closure_le K).mpr fun t ht u ↦ by
    obtain ⟨γ, hγU, rfl⟩ := hR t ht
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply, sub_sub_cancel_left, ← neg_smul]
    exact U.smul_mem _ hγU) hw v

private lemma reflectionOfPosRoot_geometricRepresentation_of_pos (w : W) (β : cs.posGeometricRoots)
    (hpos : cs.geometricRepresentation w β.val ∈ cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation w β.val, hpos⟩).val =
      w * (cs.reflectionOfPosRoot β).val * w⁻¹ := by
  obtain ⟨u, i, hui⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.property).1
  have horb : cs.geometricRepresentation (w * u) (Finsupp.single i 1) =
      cs.geometricRepresentation w β.val := by rw [map_mul, mul_apply_eq_comp, hui]
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, cs.reflectionOfPosRoot_coe_of_eq hui]; group

private lemma eq_coord_pair_of_supp_pair {i j : B} (hij : i ≠ j) {v : B →₀ ℝ}
    (hv : ∀ k : B, v k ≠ 0 → k = i ∨ k = j) :
    v = v i • Finsupp.single i (1 : ℝ) + v j • Finsupp.single j (1 : ℝ) := by
  ext k; by_cases hki : k = i
  · subst hki; simp [Finsupp.single_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Finsupp.single_eq_of_ne hij.symm]
    · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj,
        by_contra fun hne ↦ (hv k hne).elim hki hkj]

/-- The canonical generators of `cs.parabolic J` are precisely `{cs.simple k | k ∈ J}`. -/
theorem canonicalGenerators_parabolic (J : Set B) :
    cs.canonicalGenerators (cs.parabolic J) = cs.simple '' J := by
  ext t; simp only [cs.mem_canonicalGenerators, Set.mem_image]
  refine ⟨fun ⟨htR, htP, hsub⟩ ↦ ?_, ?_⟩
  · obtain ⟨k, hkJ, hdesc⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one htP
      (fun h ↦ cs.not_isReflection_one (h ▸ htR))
    have hldesc : cs.IsLeftDescent t k := by
      have h := cs.isLeftDescent_inv_iff.mpr hdesc; rwa [htR.inv] at h
    have hsk : cs.simple k ∈ cs.subLeftInversions (cs.parabolic J) t := cs.mem_subLeftInversions.mpr
      ⟨cs.mem_leftInversions.mpr ⟨cs.isReflection_simple k, hldesc⟩, cs.simple_mem_parabolic hkJ⟩
    rw [hsub, Set.mem_singleton_iff] at hsk; exact ⟨k, hkJ, hsk⟩
  · rintro ⟨k, hkJ, rfl⟩
    refine ⟨cs.isReflection_simple k, cs.simple_mem_parabolic hkJ, ?_⟩
    ext r; simp only [cs.mem_subLeftInversions, Set.mem_singleton_iff]
    refine ⟨fun ⟨hrinv, _⟩ ↦ ?_, ?_⟩
    · have hlt := (cs.mem_leftInversions.mp hrinv).2; rw [cs.length_simple] at hlt
      have h1 : r * cs.simple k = 1 := cs.length_eq_zero_iff.mp (by omega)
      rw [show r = (r * cs.simple k) * cs.simple k by
        rw [mul_assoc, cs.simple_mul_simple_self, mul_one], h1, one_mul]
    · rintro rfl; exact ⟨cs.mem_leftInversions.mpr ⟨cs.isReflection_simple k, by
        rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple]; exact Nat.zero_lt_one⟩,
        cs.simple_mem_parabolic hkJ⟩

/-- The canonical simple roots of `cs.parabolic J` are precisely `{Finsupp.single k 1 | k ∈ J}`. -/
theorem canonicalSimpleRoots_parabolic (J : Set B) :
    cs.canonicalSimpleRoots (cs.parabolic J) = (fun k : B ↦ Finsupp.single k (1 : ℝ)) '' J := by
  ext γ; simp only [cs.mem_canonicalSimpleRoots, cs.canonicalGenerators_parabolic, Set.mem_image]
  refine ⟨fun ⟨hγ, k, hkJ, hk⟩ ↦ ⟨k, hkJ, (congrArg Subtype.val (cs.reflectionOfPosRoot.injective
      (Subtype.ext (show (cs.reflectionOfPosRoot ⟨γ, hγ⟩).val =
        (cs.reflectionOfPosRoot ⟨Finsupp.single k 1, cs.single_mem_posGeometricRoots k⟩).val by
        rw [cs.reflectionOfPosRoot_single, hk])))).symm⟩,
    fun ⟨k, hkJ, hk⟩ ↦ hk ▸ ⟨cs.single_mem_posGeometricRoots k, k, hkJ,
      (cs.reflectionOfPosRoot_single k).symm⟩⟩

/-- Positive roots of `cs.parabolic J` are precisely positive geometric roots supported in `J`. -/
theorem mem_posSubRoots_parabolic_iff {J : Set B} {γ : B →₀ ℝ} :
    γ ∈ cs.posSubRoots (cs.parabolic J) ↔
      γ ∈ cs.posGeometricRoots ∧ ∀ k : B, γ k ≠ 0 → k ∈ J := by
  refine ⟨fun hγ ↦ ⟨hγ.1, fun k hk ↦ by_contra fun hkJ ↦ ?_⟩, fun hpair ↦ ?_⟩
  · have hinv := cs.geometricRepresentation_apply_eq_of_mem_parabolic hγ.2 γ hkJ
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨γ, hγ.1⟩ γ,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hγ.1).1,
      show γ - (2 * 1 : ℝ) • γ = -γ by module, FunLike.coe_neg, Pi.neg_apply] at hinv
    exact hk (by linarith)
  · generalize hd : cs.rootDepth γ = d
    induction d generalizing γ with
    | zero =>
      obtain ⟨k, rfl⟩ := (cs.rootDepth_eq_zero_iff hpair.1).mp hd
      exact ⟨hpair.1, by
        rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (hpair.2 k (by simp))⟩
    | succ d ih =>
      obtain ⟨hγpos, hsupp⟩ := hpair
      obtain ⟨k, hdesc⟩ := cs.exists_leftDescent_of_ne_one
        (fun h ↦ cs.not_isReflection_one (h ▸ (cs.reflectionOfPosRoot ⟨γ, hγpos⟩).property))
      have hγ_ne_k : γ ≠ Finsupp.single k 1 := fun h ↦ by rw [h, cs.rootDepth_single] at hd; omega
      have hform_pos := (cs.isLeftDescent_reflectionOfPosRoot_iff ⟨γ, hγpos⟩ hγ_ne_k).mp hdesc
      have hkJ : k ∈ J := by_contra fun hkJ ↦ by
        have hle0 : M.geometricForm (Finsupp.single k 1) γ ≤ 0 := by
          conv_lhs => rw [← Finsupp.sum_single γ]
          rw [Finsupp.sum, map_sum]; refine Finset.sum_nonpos fun m hm ↦ ?_
          rw [show Finsupp.single m (γ m) = γ m • Finsupp.single m (1 : ℝ) by simp, map_smul,
            smul_eq_mul]
          refine mul_nonpos_of_nonneg_of_nonpos ((cs.mem_posGeometricRoots.mp hγpos).2.le m) ?_
          have hkm : k ≠ m := fun h ↦ hkJ (h ▸ hsupp m (Finsupp.mem_support_iff.mp hm))
          have hcan (a : B) : Finsupp.single a (1 : ℝ) ∈ cs.canonicalSimpleRoots ⊤ := by
            rw [← cs.parabolic_univ, cs.canonicalSimpleRoots_parabolic]; exact ⟨a, trivial, rfl⟩
          exact cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots (hcan k) (hcan m) fun h ↦ by
            have := DFunLike.congr_fun h k; simp [Finsupp.single_eq_of_ne hkm] at this
        linarith
      set γ' := cs.geometricRepresentation (cs.simple k) γ
      have hγ'pos : γ' ∈ cs.posGeometricRoots := by
        simpa [γ', cs.geometricRepresentation_simple] using
          ((cs.bijOn_simple_posGeometricRoots_sdiff k).mapsTo ⟨hγpos, hγ_ne_k⟩).1
      have hγ'dep : cs.rootDepth γ' = d := by
        have h := cs.rootDepth_simple_action_of_pos hγpos hγ_ne_k hform_pos
        change cs.rootDepth γ' + 1 = cs.rootDepth γ at h; omega
      have hγ'mem := ih ⟨hγ'pos, fun m hm ↦ by
        by_cases hmk : m = k
        · exact hmk ▸ hkJ
        · rw [show γ' = M.geometricReflection k γ by rw [← cs.geometricRepresentation_simple],
            M.geometricReflection_apply_apply_of_ne hmk] at hm; exact hsupp m hm⟩ hγ'dep
      have hγ_eq := cs.geometricRepresentation_involutive (cs.simple_mul_simple_self k) γ
      have hrefl := cs.reflectionOfPosRoot_geometricRepresentation_of_pos (cs.simple k)
        ⟨γ', hγ'pos⟩ (hγ_eq.symm ▸ hγpos)
      rw [show (⟨cs.geometricRepresentation (cs.simple k) γ', hγ_eq.symm ▸ hγpos⟩ :
          cs.posGeometricRoots) = ⟨γ, hγpos⟩ from Subtype.ext hγ_eq] at hrefl
      exact ⟨hγpos, hrefl ▸ mul_mem (mul_mem (cs.simple_mem_parabolic hkJ) hγ'mem.2)
        (inv_mem (cs.simple_mem_parabolic hkJ))⟩

private lemma rootInversions_subset_posSubRoots_parabolic {J : Set B} {u : W}
    (hu : u ∈ cs.parabolic J) :
    cs.rootInversions u ⊆ cs.posSubRoots (cs.parabolic J) := fun ρ hρ ↦ by
  have hρm := cs.mem_rootInversions.mp hρ; rw [cs.mem_posSubRoots_parabolic_iff]
  refine ⟨hρm.1, fun k hk ↦ by_contra fun hkJ ↦ ?_⟩
  have hneg : (cs.geometricRepresentation u⁻¹ ρ) k ≤ 0 := (cs.mem_negGeometricRoots.mp hρm.2).2.le k
  rw [cs.geometricRepresentation_apply_eq_of_mem_parabolic (inv_mem hu) ρ hkJ] at hneg
  exact hk (le_antisymm hneg ((cs.mem_posGeometricRoots.mp hρm.1).2.le k))

/-- If `v⁻¹ ∈ cs.minRightCosetReps H`, then `v` maps `cs.posSubRoots H` into `cs.posGeometricRoots`
and onto `cs.posSubRoots (H.map (MulAut.conj v))`. -/
theorem posSubRoots_map_conj_of_minRightCosetReps {H : Subgroup W} {v : W}
    (hv : v⁻¹ ∈ cs.minRightCosetReps H) :
    (∀ β ∈ cs.posSubRoots H, cs.geometricRepresentation v β ∈ cs.posGeometricRoots) ∧
      cs.posSubRoots (H.map (MulAut.conj v : W →* W)) =
        cs.geometricRepresentation v '' cs.posSubRoots H := by
  have hv_pos : ∀ β ∈ cs.posSubRoots H, cs.geometricRepresentation v β ∈ cs.posGeometricRoots :=
    fun β hβ ↦ by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff v).mpr
        (cs.mem_posGeometricRoots.mp hβ.1).1
      exact cs.mem_posGeometricRoots.mpr
        ⟨hroot, (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦
          cs.not_mem_rootInversions_of_mem_posSubRoots hv hβ (cs.mem_rootInversions.mpr
            ⟨hβ.1, cs.mem_negGeometricRoots.mpr ⟨by rwa [inv_inv], by rwa [inv_inv]⟩⟩)⟩
  refine ⟨hv_pos, ?_⟩; ext γ; simp only [Set.mem_image]
  refine ⟨fun hγ ↦ ?_, fun ⟨β, hβ, heq⟩ ↦ heq ▸ ⟨hv_pos β hβ,
      (cs.reflectionOfPosRoot ⟨β, hβ.1⟩).val,
    hβ.2, (cs.reflectionOfPosRoot_geometricRepresentation_of_pos v ⟨β, hβ.1⟩ (hv_pos β hβ)).symm⟩⟩
  rcases hγ.2 with ⟨t, htH, htconj⟩
  change v * t * v⁻¹ = (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val at htconj
  have htR : cs.IsReflection t := by
    have h := (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).property.conj v⁻¹
    rwa [← htconj, show v⁻¹ * (v * t * v⁻¹) * (v⁻¹)⁻¹ = t by group] at h
  let β := cs.reflectionOfPosRoot.symm ⟨t, htR⟩
  have hβ_coe : (cs.reflectionOfPosRoot β).val = t := by simp [β]
  have hβH : β.val ∈ cs.posSubRoots H := ⟨β.property, hβ_coe.symm ▸ htH⟩
  exact ⟨β.val, hβH, congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext
    (show (cs.reflectionOfPosRoot ⟨_, hv_pos β.val hβH⟩).val =
        (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val by
      rw [cs.reflectionOfPosRoot_geometricRepresentation_of_pos v β (hv_pos β.val hβH),
        hβ_coe, htconj])))⟩

/-- Every rank-`2` standard parabolic subgroup `cs.parabolic {i, j}` (`i ≠ j`) is a maximal
dihedral reflection subgroup. -/
theorem isMaxDihedralReflectionSubgroup_parabolic_pair {i j : B} (hij : i ≠ j) :
    cs.IsMaxDihedralReflectionSubgroup (cs.parabolic ({i, j} : Set B)) := by
  have hdih : cs.IsDihedralReflectionSubgroup (cs.parabolic ({i, j} : Set B)) :=
    ⟨cs.isReflectionSubgroup_parabolic _, by
      rw [cs.canonicalGenerators_parabolic, Set.image_pair,
        Set.ncard_pair (cs.simple_injective.ne hij)]⟩
  rw [cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hdih,
    cs.canonicalSimpleRoots_parabolic, Set.image_pair]
  ext γ; simp only [cs.mem_posSubRoots_parabolic_iff, Set.mem_inter_iff, SetLike.mem_coe,
    Submodule.mem_span_pair, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hγpos, hsupp⟩ ↦ ⟨hγpos, γ i, γ j, (eq_coord_pair_of_supp_pair hij hsupp).symm⟩,
    fun ⟨hγpos, a, b, hab⟩ ↦ ⟨hγpos, fun k hk ↦ by_contra fun hnot ↦ ?_⟩⟩
  push Not at hnot
  exact hk (hab ▸ by simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2])

/-- Every conjugate `(cs.parabolic {i, j}).map (MulAut.conj v)` with `i ≠ j` is a maximal dihedral
reflection subgroup. -/
theorem isMaxDihedralReflectionSubgroup_conj_parabolic {i j : B} (hij : i ≠ j) (v : W) :
    cs.IsMaxDihedralReflectionSubgroup
      ((cs.parabolic ({i, j} : Set B)).map (MulAut.conj v : W →* W)) := by
  have hmem (k : B) (hk : k ∈ ({i, j} : Set B)) :
      Finsupp.single k (1 : ℝ) ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)) :=
    cs.canonicalSimpleRoots_subset_posSubRoots _
      (by rw [cs.canonicalSimpleRoots_parabolic]; exact ⟨k, hk, rfl⟩)
  rw [cs.eq_maxDihedralSubgroup_of_isMaxDihedral
      (cs.isMaxDihedralReflectionSubgroup_parabolic_pair hij) (hmem i (by simp)) (hmem j (by simp))
      (fun h ↦ by have := DFunLike.congr_fun h i; simp [Finsupp.single_eq_of_ne hij] at this),
    ← cs.maxDihedralSubgroup_geometricRepresentation]
  refine cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup
    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff v).mpr
      (cs.single_mem_geometricRoots i))
    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff v).mpr
      (cs.single_mem_geometricRoots j)) fun ⟨c, hc⟩ ↦ ?_
  have hcol : Finsupp.single j (1 : ℝ) = c • Finsupp.single i (1 : ℝ) := by
    simpa [Representation.inv_self_apply] using congrArg (cs.geometricRepresentation v⁻¹) hc
  have h1 := DFunLike.congr_fun hcol j; simp [Finsupp.single_eq_of_ne hij.symm] at h1

private lemma reflectionOfPosRoot_mem_dualStabilizer_iff (χ : Module.Dual ℝ (B →₀ ℝ))
    (γ : cs.posGeometricRoots) :
    (cs.reflectionOfPosRoot γ).val ∈ cs.dualStabilizer χ ↔ χ γ.val = 0 := by
  rw [cs.mem_dualStabilizer_iff]
  refine ⟨fun h ↦ ?_, fun h0 ↦ LinearMap.ext fun x ↦ ?_⟩
  · have hev := LinearMap.congr_fun h γ.val
    rw [cs.dualRepresentation_apply, (cs.reflectionOfPosRoot γ).property.inv,
      cs.geometricRepresentation_reflectionOfPosRoot_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp γ.property).1,
      show γ.val - (2 * 1 : ℝ) • γ.val = -γ.val by module, map_neg] at hev; linarith
  · rw [cs.dualRepresentation_apply, (cs.reflectionOfPosRoot γ).property.inv,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_sub, map_smul, smul_eq_mul, h0,
      mul_zero, sub_zero]

private lemma exists_openFundamentalChamber_forall_ne_zero (S : Finset (B →₀ ℝ))
    (hS : ∀ v ∈ S, v ≠ 0) : ∃ φ ∈ cs.openFundamentalChamber, ∀ v ∈ S, φ v ≠ 0 := by
  classical
  suffices ∃ c : B → ℝ, (∀ b : B, 0 < c b) ∧ ∀ v ∈ S, Finsupp.linearCombination ℝ c v ≠ 0 by
    obtain ⟨c, hc_pos, hc_ne⟩ := this
    exact ⟨Finsupp.linearCombination ℝ c,
      cs.mem_openFundamentalChamber.mpr fun b ↦ by simpa using hc_pos b, hc_ne⟩
  induction S using Finset.induction with
  | empty => exact ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp⟩
  | @insert v s _ ih =>
    obtain ⟨c, hc_pos, hc_ne⟩ := ih (fun w hw ↦ hS w (Finset.mem_insert_of_mem hw))
    obtain ⟨b₀, hb₀⟩ := Finsupp.ne_iff.mp (hS v (Finset.mem_insert_self v s))
    set t : ℝ := 1 + ∑ w ∈ insert v s, |Finsupp.linearCombination ℝ c w / w b₀|
    have ht_pos : 0 < t :=
      lt_add_of_pos_of_le zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let c' : B → ℝ := Function.update c b₀ (c b₀ + t)
    have heval : ∀ w : B →₀ ℝ,
        Finsupp.linearCombination ℝ c' w = Finsupp.linearCombination ℝ c w + t * w b₀ := fun w ↦ by
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add _ _ hx hy => simp only [map_add, FunLike.coe_add, Pi.add_apply, hx, hy]; ring
      | single b a =>
        by_cases hbb : b = b₀
        · subst hbb; simp only [Finsupp.linearCombination_single, smul_eq_mul, c',
            Function.update_self, Finsupp.single_eq_same]; ring
        · simp [c', Function.update_of_ne hbb, Finsupp.single_eq_of_ne (Ne.symm hbb)]
    refine ⟨c', fun b ↦ by
      by_cases hbb : b = b₀
      · subst hbb; simp only [c', Function.update_self]; linarith [hc_pos b]
      · simp only [c', Function.update_of_ne hbb]; exact hc_pos b, fun w hw ↦ ?_⟩
    rw [heval w]
    by_cases hwb : w b₀ = 0
    · rw [hwb, mul_zero, add_zero]
      exact (Finset.mem_insert.mp hw).elim (fun h ↦ absurd (h ▸ hwb) hb₀) (hc_ne w)
    · intro h0
      have : t = -(Finsupp.linearCombination ℝ c w / w b₀) := by field_simp [hwb]; linarith
      linarith [(neg_le_abs (Finsupp.linearCombination ℝ c w / w b₀)).trans
        (Finset.single_le_sum (f := fun u ↦ |Finsupp.linearCombination ℝ c u / u b₀|)
          (fun _ _ ↦ abs_nonneg _) hw)]

private lemma exists_canonicalSimpleRoots_pair_of_isDihedral {H : Subgroup W}
    (hH : cs.IsDihedralReflectionSubgroup H) : ∃ δ₁ δ₂ : cs.posGeometricRoots, δ₁.val ≠ δ₂.val ∧
      cs.canonicalGenerators H =
          {(cs.reflectionOfPosRoot δ₁).val, (cs.reflectionOfPosRoot δ₂).val} ∧
      cs.canonicalSimpleRoots H = {δ₁.val, δ₂.val} := by
  obtain ⟨s₁, s₂, hs12, hcan⟩ := Set.ncard_eq_two.mp hH.2
  let δ₁ := cs.reflectionOfPosRoot.symm ⟨s₁, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  let δ₂ := cs.reflectionOfPosRoot.symm ⟨s₂, (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1⟩
  have hδ₁ : (cs.reflectionOfPosRoot δ₁).val = s₁ := by simp [δ₁]
  have hδ₂ : (cs.reflectionOfPosRoot δ₂).val = s₂ := by simp [δ₂]
  refine ⟨δ₁, δ₂, fun h ↦ hs12 (by rw [← hδ₁, ← hδ₂, Subtype.ext h]), by rw [hδ₁, hδ₂, hcan], ?_⟩
  ext γ; simp only [cs.mem_canonicalSimpleRoots, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hγc⟩ ↦ (hcan ▸ hγc : _ ∈ ({s₁, s₂} : Set W)).elim
    (fun h ↦ Or.inl (congrArg Subtype.val
      (cs.reflectionOfPosRoot.injective (Subtype.ext (h.trans hδ₁.symm)))))
    (fun h ↦ Or.inr (congrArg Subtype.val
      (cs.reflectionOfPosRoot.injective (Subtype.ext (h.trans hδ₂.symm))))), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨δ₁.property, by rw [hδ₁, hcan]; simp⟩
  · exact ⟨δ₂.property, by rw [hδ₂, hcan]; simp⟩

/-- **Conjugacy of finite maximal dihedral reflection subgroups** (Dyer 2022): every finite
maximal dihedral reflection subgroup `H` of an arbitrary Coxeter system `cs : CoxeterSystem M W`
(with no finiteness assumption on `B`) is conjugate to a finite standard rank-`2` parabolic
subgroup `cs.parabolic {i, j}` (`i ≠ j`, `M i j ≠ 0`) by `v : W` with
`v⁻¹ ∈ cs.minRightCosetReps (cs.parabolic {i, j})`. -/
theorem exists_conj_parabolic_of_isMaxDihedral_finite {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) (hfin : (H : Set W).Finite) :
    ∃ i j : B, ∃ v : W,
      i ≠ j ∧ M i j ≠ 0 ∧
      v⁻¹ ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B)) ∧
      H = (cs.parabolic ({i, j} : Set B)).map (MulAut.conj v : W →* W) ∧
      cs.canonicalSimpleRoots H =
        {cs.geometricRepresentation v (Finsupp.single i 1),
         cs.geometricRepresentation v (Finsupp.single j 1)} ∧
      cs.posSubRoots H =
        cs.geometricRepresentation v '' cs.posSubRoots (cs.parabolic ({i, j} : Set B)) := by
  classical
  let SH : Finset W := hfin.toFinset
  have hSH_mem : ∀ u : W, u ∈ SH ↔ u ∈ H := fun _ ↦ Set.Finite.mem_toFinset hfin
  have h1_mem : (1 : W) ∈ SH := (hSH_mem 1).mpr H.one_mem
  have hSH_pos : (0 : ℝ) < (SH.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
  let avg (φ : Module.Dual ℝ (B →₀ ℝ)) := (SH.card : ℝ)⁻¹ • ∑ u ∈ SH, cs.dualRepresentation u φ
  let avgVec (γ : B →₀ ℝ) := (SH.card : ℝ)⁻¹ • ∑ u ∈ SH, cs.geometricRepresentation u⁻¹ γ
  have hF_fin : ((⋃ u ∈ (SH : Set W), cs.rootInversions u) \ cs.posSubRoots H).Finite :=
    (SH.finite_toSet.biUnion fun u _ ↦ cs.finite_rootInversions u).sdiff
  let F : Finset (B →₀ ℝ) := hF_fin.toFinset
  have havgVec_ne : ∀ γ ∈ F, avgVec γ ≠ 0 := fun γ hγF h0 ↦ by
    obtain ⟨hγ_union, hγnotH⟩ := hF_fin.mem_toFinset.mp hγF
    obtain ⟨u₀, -, hγu₀⟩ := Set.mem_iUnion₂.mp hγ_union
    set P : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ (cs.canonicalSimpleRoots H)
    have hdiff_P : avgVec γ - γ ∈ P := by
      rw [show avgVec γ - γ =
          (SH.card : ℝ)⁻¹ • ∑ u ∈ SH, (cs.geometricRepresentation u⁻¹ γ - γ) by
        rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
          smul_smul, inv_mul_cancel₀ hSH_pos.ne', one_smul]]
      exact P.smul_mem _ (P.sum_mem fun u hu ↦ cs.geometricRepresentation_sub_mem_of_closure
        (U := P) (fun t ht ↦ by
          let δ := cs.reflectionOfPosRoot.symm ⟨t, (cs.mem_canonicalGenerators.mp ht).1⟩
          have hδ : (cs.reflectionOfPosRoot δ).val = t := by simp [δ]
          exact ⟨δ, Submodule.subset_span ((cs.mem_canonicalSimpleRoots_iff δ).mpr (hδ.symm ▸ ht)),
            hδ⟩)
        ((cs.closure_canonicalGenerators_eq hH.1.1).symm ▸ H.inv_mem ((hSH_mem u).mp hu)) γ)
    rw [h0, zero_sub] at hdiff_P
    exact hγnotH (((cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hH.1).mp hH).symm ▸
      ⟨cs.rootInversions_subset_posGeometricRoots u₀ hγu₀, by simpa using P.neg_mem hdiff_P⟩)
  obtain ⟨φ, hφ_open, hφ_ne⟩ := cs.exists_openFundamentalChamber_forall_ne_zero (F.image avgVec)
    (by rintro _ h; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp h; exact havgVec_ne γ hγ)
  have havg_tits : avg φ ∈ cs.titsCone := cs.smul_mem_titsCone (inv_nonneg.mpr hSH_pos.le)
    (Finset.sum_induction (fun u ↦ cs.dualRepresentation u φ) (· ∈ cs.titsCone)
      (fun _ _ ha hb ↦ cs.add_mem_titsCone ha hb) cs.zero_mem_titsCone
      (fun _ _ ↦ cs.dualRepresentation_mem_titsCone (cs.fundamentalChamber_subset_titsCone
        (cs.openFundamentalChamber_subset_fundamentalChamber hφ_open))))
  have hH_le : H ≤ cs.dualStabilizer (avg φ) := fun h hh ↦ by
    rw [cs.mem_dualStabilizer_iff]
    change cs.dualRepresentation h ((SH.card : ℝ)⁻¹ • ∑ u ∈ SH, cs.dualRepresentation u φ) = _
    rw [map_smul, map_sum]; congr 1
    exact Finset.sum_bij (fun u _ ↦ h * u)
      (fun u hu ↦ (hSH_mem _).mpr (H.mul_mem hh ((hSH_mem u).mp hu)))
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun u hu ↦ ⟨h⁻¹ * u, (hSH_mem _).mpr (H.mul_mem (H.inv_mem hh) ((hSH_mem u).mp hu)),
        by group⟩) (fun _ _ ↦ by rw [← mul_apply_eq_comp, ← map_mul])
  have havg_ne_outside : ∀ γ ∈ cs.posGeometricRoots, γ ∉ cs.posSubRoots H → avg φ γ ≠ 0 := by
    intro γ hγpos hγnotH
    by_cases hmem : γ ∈ ⋃ u ∈ (SH : Set W), cs.rootInversions u
    · simpa only [avg, avgVec, LinearMap.smul_apply, LinearMap.sum_apply,
        cs.dualRepresentation_apply, map_smul, map_sum] using
        hφ_ne (avgVec γ) (Finset.mem_image_of_mem avgVec (hF_fin.mem_toFinset.mpr ⟨hmem, hγnotH⟩))
    · have hsum_pos : 0 < ∑ u ∈ SH, cs.dualRepresentation u φ γ := Finset.sum_pos (fun u hu ↦ by
        have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u⁻¹).mpr
          (cs.mem_posGeometricRoots.mp hγpos).1
        rw [cs.dualRepresentation_apply]
        exact cs.apply_pos_of_mem_openFundamentalChamber_of_pos hφ_open
          ((cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦
            hmem (Set.mem_biUnion (show u ∈ (SH : Set W) from hu)
              (cs.mem_rootInversions.mpr ⟨hγpos, cs.mem_negGeometricRoots.mpr ⟨hroot, hneg⟩⟩))))
        ⟨1, h1_mem⟩
      simpa [avg, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] using
        (mul_pos (inv_pos.mpr hSH_pos) hsum_pos).ne'
  obtain ⟨v₀, hv₀⟩ := cs.mem_titsCone.mp havg_tits; rw [cs.chamber_def] at hv₀
  obtain ⟨y, hy, hv₀y⟩ := hv₀; let I : Set B := cs.wallStabilizerSet y
  have hstab_eq : cs.dualStabilizer (avg φ) = (cs.parabolic I).map (MulAut.conj v₀ : W →* W) := by
    rw [← hv₀y, cs.dualStabilizer_dualRepresentation_eq_map_parabolic hy v₀]; rfl
  have hK_refl := hstab_eq ▸ (cs.isReflectionSubgroup_map_conj (cs.parabolic I) v₀).mpr
    (cs.isReflectionSubgroup_parabolic I)
  have hH_eq_stab : H = cs.dualStabilizer (avg φ) := by
    refine le_antisymm hH_le ?_
    rw [cs.isReflectionSubgroup_iff] at hK_refl; conv_lhs => rw [← hK_refl]
    rw [Subgroup.closure_le]; rintro t ⟨htK, htR⟩
    let γ := cs.reflectionOfPosRoot.symm ⟨t, htR⟩
    have hγt : (cs.reflectionOfPosRoot γ).val = t := by simp [γ]
    by_contra htnotH; exact havg_ne_outside γ.val γ.property (fun h ↦ htnotH (hγt ▸ h.2))
      ((cs.reflectionOfPosRoot_mem_dualStabilizer_iff (avg φ) γ).mp (hγt.symm ▸ htK))
  obtain ⟨⟨u, w⟩, hv₀inv, -⟩ :=
    cs.existsUnique_mul_mem_minRightCosetReps (cs.isReflectionSubgroup_parabolic I) v₀⁻¹
  let v : W := w.val⁻¹
  have hvinv_min : v⁻¹ ∈ cs.minRightCosetReps (cs.parabolic I) := by simp [v]
  have hv₀_eq : v₀ = v * u.val⁻¹ := by simpa [v, mul_inv_rev] using (congrArg Inv.inv hv₀inv).symm
  have hH_conj : H = (cs.parabolic I).map (MulAut.conj v : W →* W) := by
    rw [hH_eq_stab, hstab_eq, hv₀_eq]; ext g; simp only [Subgroup.mem_map]
    refine ⟨fun ⟨x, hxI, hx⟩ ↦ ⟨u.val⁻¹ * x * u.val,
        mul_mem (mul_mem (inv_mem u.property) hxI) u.property, by
          simpa [MulAut.conj_apply, mul_assoc] using hx⟩, fun ⟨x, hxI, hx⟩ ↦
      ⟨u.val * x * u.val⁻¹, mul_mem (mul_mem u.property hxI) (inv_mem u.property), by
        simpa [MulAut.conj_apply, mul_assoc] using hx⟩⟩
  obtain ⟨hv_pos_all, hpos_img⟩ := cs.posSubRoots_map_conj_of_minRightCosetReps hvinv_min
  have hcan_img := hH_conj ▸ cs.canonicalSimpleRoots_map_conj_of_pos
    (cs.isReflectionSubgroup_parabolic I)
    (fun α hα ↦ hv_pos_all α (cs.canonicalSimpleRoots_subset_posSubRoots _ hα))
  obtain ⟨δ₁, δ₂, hδne, -, hΔ⟩ := cs.exists_canonicalSimpleRoots_pair_of_isDihedral hH.1
  let f (k : B) : B →₀ ℝ := cs.geometricRepresentation v (Finsupp.single k 1)
  have hf_inj : Function.Injective f := fun k₁ k₂ heq ↦ by_contra fun hne ↦ by
    have h1 : Finsupp.single k₁ (1 : ℝ) = Finsupp.single k₂ (1 : ℝ) := by
      simpa [f, Representation.inv_self_apply] using congrArg (cs.geometricRepresentation v⁻¹) heq
    have := DFunLike.congr_fun h1 k₁; simp [Finsupp.single_eq_of_ne hne] at this
  have hcan_f : cs.canonicalSimpleRoots H = f '' I := by
    rw [hcan_img, cs.canonicalSimpleRoots_parabolic, ← Set.image_comp]; rfl
  obtain ⟨i, j, hij, hI_eq⟩ := Set.ncard_eq_two.mp
    (by rw [← Set.ncard_image_of_injective I hf_inj, ← hcan_f, hΔ, Set.ncard_pair hδne])
  have hH_conj' : H = (cs.parabolic ({i, j} : Set B)).map (MulAut.conj v : W →* W) :=
    hI_eq ▸ hH_conj
  have hM_ne : M i j ≠ 0 := by
    have : Finite H := hfin.to_subtype
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite
      (⟨MulAut.conj v (cs.simple i * cs.simple j), hH_conj' ▸ ⟨cs.simple i * cs.simple j,
        mul_mem (cs.simple_mem_parabolic (by simp)) (cs.simple_mem_parabolic (by simp)), rfl⟩⟩ : H))
    rw [← cs.orderOf_simple_mul_simple i j]
    exact (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, (MulAut.conj v).injective
      (by simpa [map_pow] using congrArg Subtype.val hpow)⟩)).ne'
  exact ⟨i, j, v, hij, hM_ne, hI_eq ▸ hvinv_min, hH_conj',
    by rw [hcan_f, hI_eq, Set.image_pair], by rw [hH_conj', ← hI_eq, hpos_img]⟩

/-! ### Part 2: Dominance-depth formula on finite rank-`2` parabolic conjugates -/

private lemma posGeometricRoots_ne_smul {u v : B →₀ ℝ} (hu : u ∈ cs.posGeometricRoots)
    (hv : v ∈ cs.posGeometricRoots) (hne : u ≠ v) {r : ℝ} (heq : u = r • v) : False := by
  have hr : r * r = 1 := by
    have h1 := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hu).1
    rw [heq, map_smul, map_smul, LinearMap.smul_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hv).1,
      smul_eq_mul, smul_eq_mul, mul_one] at h1; exact h1
  rcases mul_self_eq_one_iff.mp hr with rfl | rfl
  · exact hne (by simpa using heq)
  · exact lt_asymm (cs.mem_posGeometricRoots.mp hu).2
      (by rw [heq, neg_one_smul]; exact neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp hv).2)

private lemma abs_geometricForm_lt_one_of_mem_posSubRoots_parabolic_pair {i j : B}
    (hij : i ≠ j) (hm : M i j ≠ 0) {ρ γ : B →₀ ℝ}
    (hρ : ρ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)))
    (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B))) (hne : ρ ≠ γ) :
    |M.geometricForm ρ γ| < 1 := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  set θ : ℝ := Real.pi / (M i j : ℝ); set t := M.geometricForm ρ γ
  have hsin_pos : 0 < Real.sin θ :=
    TauCeti.sin_pi_div_pos (by exact_mod_cast (show 1 < M i j by omega))
  have hcos_eq : M.geometricForm (Finsupp.single i 1) (Finsupp.single j 1) = -Real.cos θ := by
    simp [CoxeterMatrix.geometricForm_single_single, θ]
  have hρρ := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hρ.1).1
  have hγγ := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hγ.1).1
  have hdiff_ne : ρ - t • γ ≠ 0 := fun h0 ↦
    cs.posGeometricRoots_ne_smul hρ.1 hγ.1 hne (sub_eq_zero.mp h0)
  set a := ρ i - t * γ i; set b := ρ j - t * γ j
  have hab : ρ - t • γ = a • Finsupp.single i (1 : ℝ) + b • Finsupp.single j (1 : ℝ) := by
    conv_lhs => rw [eq_coord_pair_of_supp_pair hij (cs.mem_posSubRoots_parabolic_iff.mp hρ).2,
      eq_coord_pair_of_supp_pair hij (cs.mem_posSubRoots_parabolic_iff.mp hγ).2]
    simp only [a, b]; module
  have hpos : 0 < M.geometricForm (ρ - t • γ) (ρ - t • γ) := by
    rw [hab, show M.geometricForm (a • Finsupp.single i 1 + b • Finsupp.single j 1)
        (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
        (a - Real.cos θ * b) ^ 2 + (Real.sin θ) ^ 2 * b ^ 2 by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        M.geometricForm_single_self, hcos_eq, M.geometricForm_comm (Finsupp.single j 1),
        smul_eq_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ]]
    by_cases hb : b = 0
    · rw [hb]
      nlinarith [sq_pos_of_ne_zero (fun (ha : a = 0) ↦ hdiff_ne (by rw [hab, ha, hb]; simp))]
    · nlinarith [mul_pos (sq_pos_of_ne_zero hsin_pos.ne') (sq_pos_of_ne_zero hb),
        sq_nonneg (a - Real.cos θ * b)]
  rw [show M.geometricForm (ρ - t • γ) (ρ - t • γ) = 1 - t ^ 2 by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hρρ, hγγ,
      M.geometricForm_comm γ ρ, smul_eq_mul, t]; ring] at hpos
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every positive root of a finite standard rank-`2` parabolic subgroup `cs.parabolic {i, j}`
(`i ≠ j`, `M i j ≠ 0`) has dominance-depth `0`. -/
theorem domDepth_eq_zero_of_mem_posSubRoots_parabolic_pair {i j : B}
    (hij : i ≠ j) (hm : M i j ≠ 0) {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B))) :
    cs.domDepth γ = 0 := by
  rw [cs.domDepth_def, show {ρ ∈ cs.posGeometricRoots | cs.StrictDominates ρ γ} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun ρ ⟨hρpos, hdom, hne⟩ ↦ by
      have hself : γ ∈ cs.rootInversions (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val :=
        cs.mem_rootInversions.mpr ⟨hγ.1, by
          rw [(cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).property.inv,
            cs.geometricRepresentation_reflectionOfPosRoot_apply,
            cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hγ.1).1,
            show γ - (2 * 1 : ℝ) • γ = -γ by module, cs.neg_mem_negGeometricRoots_iff]; exact hγ.1⟩
      have hρP := cs.rootInversions_subset_posSubRoots_parabolic hγ.2
        ((cs.dominates_iff_forall_mem_rootInversions hρpos hγ.1).mp hdom _ hself)
      linarith [((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hρpos hγ.1).mp hdom).2,
        (abs_lt.mp (cs.abs_geometricForm_lt_one_of_mem_posSubRoots_parabolic_pair
          hij hm hρP hγ hne)).2], Set.ncard_empty]

/-- Dominance-depth formula on minimal-coset conjugates of a finite standard rank-`2` parabolic
subgroup: for `i ≠ j`, `M i j ≠ 0`, `w ∈ cs.minRightCosetReps (cs.parabolic {i, j})`, and
`γ ∈ cs.posSubRoots (cs.parabolic {i, j})`, `w⁻¹ γ` is a positive geometric root with
`cs.domDepth (w⁻¹ γ) = {τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}.ncard`. -/
theorem domDepth_geometricRepresentation_eq_ncard_le_neg_one {i j : B}
    (hij : i ≠ j) (hm : M i j ≠ 0) {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B))) :
    cs.geometricRepresentation w⁻¹ γ ∈ cs.posGeometricRoots ∧
      cs.domDepth (cs.geometricRepresentation w⁻¹ γ) =
        ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard := by
  have hwinvγ_pos :=
    (cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 γ hγ
  refine ⟨hwinvγ_pos, ?_⟩; rw [cs.domDepth_def]
  have hno_pos : ∀ α ∈ cs.posGeometricRoots, ¬ cs.StrictDominates α γ := fun α hα hst ↦ by
    have hdep := cs.domDepth_eq_zero_of_mem_posSubRoots_parabolic_pair hij hm hγ
    rw [cs.domDepth_def, Set.ncard_eq_zero (cs.finite_setOf_strictDominates hγ.1)] at hdep
    exact (Set.eq_empty_iff_forall_notMem.mp hdep α) ⟨hα, hst⟩
  refine Set.BijOn.ncard_eq (f := fun ρ ↦ -cs.geometricRepresentation w ρ)
    ⟨fun ρ ⟨hρpos, hdom, hne⟩ ↦ ?_, fun _ _ _ _ heq ↦ by
      simpa [Representation.inv_self_apply] using
        congrArg (cs.geometricRepresentation w⁻¹) (neg_inj.mp heq), fun τ ⟨hτinv, hτle⟩ ↦ ?_⟩
  · have hwdom : cs.Dominates (cs.geometricRepresentation w ρ) γ := by
      simpa [Representation.self_inv_apply] using
        (cs.dominates_geometricRepresentation_iff w ρ (cs.geometricRepresentation w⁻¹ γ)).mpr hdom
    have hwne : cs.geometricRepresentation w ρ ≠ γ := fun heq ↦ hne
      (by simpa [Representation.inv_self_apply] using congrArg (cs.geometricRepresentation w⁻¹) heq)
    have hwneg : cs.geometricRepresentation w ρ ∈ cs.negGeometricRoots := not_not.mp
      ((cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.mem_posGeometricRoots.mp hρpos).1)).not.mp fun hwpos ↦ hno_pos _ hwpos ⟨hwdom, hwne⟩)
    have h1 := ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hρpos hwinvγ_pos).mp hdom).2
    have hinv := cs.geometricForm_geometricRepresentation w ρ (cs.geometricRepresentation w⁻¹ γ)
    rw [Representation.self_inv_apply] at hinv
    exact ⟨cs.mem_rootInversions.mpr ⟨cs.neg_mem_posGeometricRoots_iff.mpr hwneg, by
      simpa [map_neg, Representation.inv_self_apply, cs.neg_mem_negGeometricRoots_iff] using hρpos⟩,
      by simp only [map_neg, LinearMap.neg_apply]; linarith⟩
  · have hτm := cs.mem_rootInversions.mp hτinv; set ρ := cs.geometricRepresentation w⁻¹ (-τ)
    have hρpos : ρ ∈ cs.posGeometricRoots := by
      rw [show ρ = -cs.geometricRepresentation w⁻¹ τ by simp [ρ]]
      exact cs.neg_mem_posGeometricRoots_iff.mpr hτm.2
    have hneg_dom : cs.Dominates (-τ) γ := (cs.dominates_iff_one_le_geometricForm_of_neg_pos
      (cs.neg_mem_negGeometricRoots_iff.mpr hτm.1) hγ.1).mpr
      (by rw [map_neg, LinearMap.neg_apply]; linarith)
    exact ⟨ρ, ⟨hρpos, (cs.dominates_geometricRepresentation_iff w⁻¹ (-τ) γ).mpr hneg_dom,
      fun heq ↦ lt_asymm (cs.mem_posGeometricRoots.mp hγ.1).2
        ((by simpa [ρ, Representation.self_inv_apply] using
            congrArg (cs.geometricRepresentation w) heq : -τ = γ) ▸
          neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp hτm.1).2)⟩,
      by simp [ρ, map_neg, Representation.self_inv_apply]⟩

/-! ### Part 3: Infinite maximal dihedral bipodality -/

private lemma geometricForm_le_neg_one_of_isDihedral_infinite {H : Subgroup W}
    (hH : cs.IsDihedralReflectionSubgroup H) (hinf : ¬ (H : Set W).Finite)
    {δ₁ δ₂ : cs.posGeometricRoots} (hne : δ₁.val ≠ δ₂.val)
    (hcan : cs.canonicalGenerators H =
      {(cs.reflectionOfPosRoot δ₁).val, (cs.reflectionOfPosRoot δ₂).val}) :
    M.geometricForm δ₁.val δ₂.val ≤ -1 := by
  classical
  let s₁ : W := (cs.reflectionOfPosRoot δ₁).val; let s₂ : W := (cs.reflectionOfPosRoot δ₂).val
  let i₁ : cs.canonicalGenerators H := ⟨s₁, by rw [hcan]; simp [s₁]⟩
  let i₂ : cs.canonicalGenerators H := ⟨s₂, by rw [hcan]; simp [s₂]⟩
  have hi12 : i₁ ≠ i₂ := fun h ↦ hne (congrArg Subtype.val (cs.reflectionOfPosRoot.injective
    (Subtype.ext (congrArg (Subtype.val : cs.canonicalGenerators H → W) h))))
  let csH := cs.reflectionSubgroupSystem hH.1
  have hord0 : orderOf (csH.simple i₁ * csH.simple i₂) = 0 := by_contra fun hne0 ↦ by
    let e : Fin 2 ≃ cs.canonicalGenerators H :=
      { toFun := fun b ↦ if b = 0 then i₁ else i₂, invFun := fun x ↦ if x = i₁ then 0 else 1
        left_inv := fun b ↦ by fin_cases b <;> simp [hi12.symm]
        right_inv := fun x ↦ (hcan ▸ x.property : x.val ∈ ({s₁, s₂} : Set W)).elim
          (fun h ↦ by simp [show x = i₁ from Subtype.ext h])
          (fun h ↦ by simp [show x = i₂ from Subtype.ext h, hi12.symm]) }
    let M2 := (cs.reflectionSubgroupMatrix H).reindex e.symm; let csH2 := csH.reindex e.symm
    have hM01 : M2 0 1 = orderOf (csH.simple i₁ * csH.simple i₂) := by
      rw [← csH2.orderOf_simple_mul_simple 0 1]; rfl
    have hMne1 : M2 0 1 ≠ 1 := M2.off_diagonal 0 1 (by decide)
    have hM2_eq : M2 = CoxeterMatrix.I (M2 0 1 - 2) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp only [CoxeterMatrix.I, Matrix.of_apply,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one,
        CoxeterMatrix.diagonal]
      · change M2 0 1 = M2 0 1 - 2 + 2; omega
      · change M2 1 0 = M2 0 1 - 2 + 2; rw [M2.symmetric 1 0]; omega
    have : Finite H :=
      (hM2_eq ▸ csH2 : CoxeterSystem (CoxeterMatrix.I (M2 0 1 - 2)) H).finite_dihedral
    exact hinf (Set.toFinite (H : Set W))
  have hdom : cs.Dominates (-δ₁.val) δ₂.val :=
    ⟨cs.neg_mem_geometricRoots_iff.mpr (cs.mem_posGeometricRoots.mp δ₁.property).1,
      (cs.mem_posGeometricRoots.mp δ₂.property).1, fun w hw2 ↦ by
    rw [map_neg, cs.neg_mem_negGeometricRoots_iff,
      cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
          (cs.mem_posGeometricRoots.mp δ₁.property).1)]
    intro hw1
    obtain ⟨⟨u, v⟩, huv, -⟩ := cs.existsUnique_mul_mem_minRightCosetReps hH.1 w⁻¹
    have hdesc (δ : cs.posGeometricRoots) (i : cs.canonicalGenerators H)
        (hi : i.val = (cs.reflectionOfPosRoot δ).val)
        (hw : cs.geometricRepresentation w δ.val ∈ cs.negGeometricRoots) :
        csH.IsLeftDescent u i := by
      have hinv : i.val ∈ cs.subLeftInversions H w⁻¹ := cs.mem_subLeftInversions.mpr
        ⟨hi ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff w⁻¹ δ).mpr
          (cs.mem_rootInversions.mpr ⟨δ.property, by simpa using hw⟩),
         (cs.mem_canonicalGenerators.mp i.property).2.1⟩
      rw [← huv, cs.subLeftInversions_mul_mem_minRightCosetReps u.property v.property,
        cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1 u] at hinv
      obtain ⟨t, ht, hteq⟩ := hinv
      exact (csH.mem_leftInversions.mp ((Subtype.ext
        (hteq.trans (cs.reflectionSubgroupSystem_simple hH.1 i).symm) : t = csH.simple i) ▸ ht)).2
    have hd1 := hdesc δ₁ i₁ rfl hw1; have hd2 := hdesc δ₂ i₂ rfl hw2
    have huP : u ∈ csH.parabolic ({i₁, i₂} : Set (cs.canonicalGenerators H)) := by
      rw [show ({i₁, i₂} : Set (cs.canonicalGenerators H)) = Set.univ from Set.eq_univ_of_forall
        fun x ↦ (hcan ▸ x.property : x.val ∈ ({s₁, s₂} : Set W)).elim
          (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h)), csH.parabolic_univ]
      trivial
    have := csH.length_eq_orderOf_of_isLeftDescent_pair huP hd1 hd2
    have := csH.isLeftDescent_iff.mp hd1; omega⟩
  have h1 := (cs.dominates_iff_one_le_geometricForm_of_neg_pos
    (cs.neg_mem_negGeometricRoots_iff.mpr δ₁.property) δ₂.property).mp hdom
  rw [map_neg, LinearMap.neg_apply] at h1; linarith

private lemma domDepth_le_of_dominates {α β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots)
    (hdom : cs.Dominates α β) : cs.domDepth α ≤ cs.domDepth β :=
  cs.domDepth_def α ▸ cs.domDepth_def β ▸ Set.ncard_le_ncard
    (fun _ ⟨hρpos, hρdom, hρne⟩ ↦ ⟨hρpos, cs.dominates_trans hρdom hdom,
      fun heq ↦ hρne (cs.dominates_antisymm hρdom (heq ▸ hdom))⟩)
    (cs.finite_setOf_strictDominates hβ)

/-- Bipodality for infinite maximal dihedral reflection subgroups: if `H` is an infinite maximal
dihedral reflection subgroup, `α ∈ cs.canonicalSimpleRoots H`, and
`β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H`, then `cs.domDepth α ≤ cs.domDepth β`. -/
theorem domDepth_le_of_isMaxDihedral_infinite {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) (hinf : ¬ (H : Set W).Finite) {α β : B →₀ ℝ}
    (hα : α ∈ cs.canonicalSimpleRoots H)
    (hβ : β ∈ cs.posSubRoots H \ cs.canonicalSimpleRoots H) :
    cs.domDepth α ≤ cs.domDepth β := by
  obtain ⟨δ₁, δ₂, hδne, hcan, hΔ⟩ := cs.exists_canonicalSimpleRoots_pair_of_isDihedral hH.1
  obtain ⟨δ₂', hne, hΔ', hform_le⟩ : ∃ δ₂' : cs.posGeometricRoots, α ≠ δ₂'.val ∧
      cs.canonicalSimpleRoots H = {α, δ₂'.val} ∧ M.geometricForm α δ₂'.val ≤ -1 := by
    have hform := cs.geometricForm_le_neg_one_of_isDihedral_infinite hH.1 hinf hδne hcan
    rcases (hΔ ▸ hα : α ∈ ({δ₁.val, δ₂.val} : Set (B →₀ ℝ))) with rfl | rfl
    · exact ⟨δ₂, hδne, hΔ, hform⟩
    · exact ⟨δ₁, hδne.symm, by rw [hΔ, Set.pair_comm], by rwa [M.geometricForm_comm]⟩
  set c : ℝ := -M.geometricForm α δ₂'.val; have hc1 : 1 ≤ c := by linarith
  have hB12 : M.geometricForm α δ₂'.val = -c := by simp [c]
  have hB21 : M.geometricForm δ₂'.val α = -c := (M.geometricForm_comm _ _).trans hB12
  have hαα := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hα.1).1
  have hδδ := cs.geometricForm_self_of_mem_geometricRoots
      (cs.mem_posGeometricRoots.mp δ₂'.property).1
  have hββ := cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hβ.1.1).1
  have hhyp : ∀ {x y : ℝ}, 0 < x → 0 < y → x ^ 2 - 2 * c * x * y + y ^ 2 = 1 →
      y - c * x ≤ -1 → 1 ≤ x - c * y := fun {x y} hx hy hq hneg ↦ by
    have : (x - c * y) * (y - c * x) < 0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - c ^ 2 ≤ 0 by nlinarith)
        (mul_pos hx hy).le, show (x - c * y) * (y - c * x) = (1 - c ^ 2) * (x * y) - c by nlinarith]
    have : 1 ≤ (x - c * y) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ c ^ 2 - 1 by nlinarith) (sq_nonneg y),
        show (x - c * y) ^ 2 = 1 + (c ^ 2 - 1) * y ^ 2 by nlinarith]
    nlinarith
  have hβcone := cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1 hβ.1
  rw [hΔ', SetLike.mem_coe, Submodule.mem_span_pair] at hβcone
  obtain ⟨a₀, b₀, hab₀⟩ := hβcone; set a : ℝ := (a₀ : ℝ); set b : ℝ := (b₀ : ℝ)
  have hab : a • α + b • δ₂'.val = β := hab₀
  have hδ₂'_can : δ₂'.val ∈ cs.canonicalSimpleRoots H := by rw [hΔ']; simp
  have ha_pos : 0 < a := lt_of_le_of_ne (NNReal.coe_nonneg a₀) fun ha0 ↦
    cs.posGeometricRoots_ne_smul hβ.1.1 δ₂'.property (fun h ↦ hβ.2 (h ▸ hδ₂'_can))
      (by rw [← hab, ← ha0, zero_smul, zero_add])
  have hb_pos : 0 < b := lt_of_le_of_ne (NNReal.coe_nonneg b₀) fun hb0 ↦
    cs.posGeometricRoots_ne_smul hβ.1.1 hα.1 (fun h ↦ hβ.2 (h ▸ hα))
      (by rw [← hab, ← hb0, zero_smul, add_zero])
  have hquad : a ^ 2 - 2 * c * a * b + b ^ 2 = 1 := by
    have h := hββ; rw [← hab] at h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hαα, hδδ, hB12, hB21,
      smul_eq_mul] at h; linarith
  have hBαβ : M.geometricForm α β = a - c * b := by
    rw [← hab, map_add, map_smul, map_smul, hαα, hB12, smul_eq_mul, smul_eq_mul]; ring
  have hsq1 : (a - c * b) ^ 2 ≥ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ c ^ 2 - 1 by nlinarith) (sq_nonneg b),
      show (a - c * b) ^ 2 = 1 + (c ^ 2 - 1) * b ^ 2 by nlinarith]
  rcases le_or_gt 1 (a - c * b) with hge1 | hlt1
  · exact cs.domDepth_le_of_dominates hβ.1.1
      ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα.1 hβ.1.1).mpr
        ⟨(cs.rootDepth_lt_of_mem_canonicalSimpleRoots_of_notMem hH.1 hα hβ.1 hβ.2).le,
         hBαβ.symm ▸ hge1⟩)
  · have hle_neg1 : a - c * b ≤ -1 := by nlinarith
    have hδ₂'_H := cs.canonicalSimpleRoots_subset_posSubRoots H hδ₂'_can
    set s₂ : W := (cs.reflectionOfPosRoot δ₂').val
    have hs₂_inv : s₂⁻¹ = s₂ := (cs.reflectionOfPosRoot δ₂').property.inv
    have hs₂_idem : ∀ x, cs.geometricRepresentation s₂ (cs.geometricRepresentation s₂ x) = x :=
      cs.geometricRepresentation_involutive (cs.reflectionOfPosRoot δ₂').property.mul_self
    set α' : B →₀ ℝ := cs.geometricRepresentation s₂ α
    have hα'_eq : α' = α + (2 * c) • δ₂'.val := by
      simp only [α', s₂, cs.geometricRepresentation_reflectionOfPosRoot_apply, hB21]; module
    have hα'_pos : α' ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr
      ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff s₂).mpr
        (cs.mem_posGeometricRoots.mp hα.1).1, hα'_eq ▸ add_pos (cs.mem_posGeometricRoots.mp hα.1).2
          (smul_pos (by linarith) (cs.mem_posGeometricRoots.mp δ₂'.property).2)⟩
    have hα'_H : α' ∈ cs.posSubRoots H := ⟨hα'_pos, by
      rw [cs.reflectionOfPosRoot_geometricRepresentation_of_pos s₂ ⟨α, hα.1⟩ hα'_pos, hs₂_inv]
      exact mul_mem (mul_mem hδ₂'_H.2 (cs.canonicalSimpleRoots_subset_posSubRoots H hα).2) hδ₂'_H.2⟩
    have hα'_not_can : α' ∉ cs.canonicalSimpleRoots H := by
      rw [hΔ']; rintro (heq | heq)
      · exact (cs.mem_posGeometricRoots.mp δ₂'.property).2.ne' ((smul_eq_zero.mp (by
          have := sub_eq_zero.mpr (hα'_eq.symm.trans heq)
          rwa [add_sub_cancel_left] at this)).resolve_left (by linarith))
      · exact cs.posGeometricRoots_ne_smul hα.1 δ₂'.property hne (r := 1 - 2 * c)
          (by rw [show α = (α + (2 * c) • δ₂'.val) - (2 * c) • δ₂'.val by module,
                hα'_eq.symm.trans heq]; module)
    have hdep_α' := cs.rootDepth_lt_of_mem_canonicalSimpleRoots_of_notMem hH.1 hα hα'_H hα'_not_can
    have hstepA : cs.domDepth α ≤ cs.domDepth α' := by
      classical
      rw [cs.domDepth_def, cs.domDepth_def]
      let f (γ : B →₀ ℝ) := if cs.StrictDominates γ α' then γ else cs.geometricRepresentation s₂ γ
      have hcontra : ∀ {γ₁ γ₂}, γ₁ ∈ {γ ∈ cs.posGeometricRoots | cs.StrictDominates γ α} →
          γ₂ ∈ {γ ∈ cs.posGeometricRoots | cs.StrictDominates γ α} →
          ¬ cs.StrictDominates γ₂ α' → γ₁ = cs.geometricRepresentation s₂ γ₂ → False :=
        fun {γ₁ γ₂} hγ₁ hγ₂ hnot heq ↦ by
          have h1 := (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hγ₁.1 hα.1).mp hγ₁.2.1
          have h2 := (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hγ₂.1 hα.1).mp hγ₂.2.1
          have h := cs.geometricForm_geometricRepresentation s₂ γ₂ α'; rw [← heq, hs₂_idem] at h
          exact hnot ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hγ₂.1 hα'_pos).mpr
            ⟨le_trans h2.1 hdep_α'.le, by linarith [h1.2]⟩, fun heq' ↦ by rw [heq'] at h2; omega⟩
      refine Set.ncard_le_ncard_of_injOn f (fun γ ⟨hγpos, hγdom, hγne⟩ ↦ ?_)
        (fun γ₁ hγ₁ γ₂ hγ₂ heq ↦ ?_) (cs.finite_setOf_strictDominates hα'_pos)
      · by_cases hst : cs.StrictDominates γ α' <;> simp only [f, hst, ↓reduceIte]
        · exact ⟨hγpos, hst⟩
        · have hγm := (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hγpos hα.1).mp hγdom
          have hγδ_lt : M.geometricForm γ δ₂'.val < 0 := by_contra fun hge0 ↦ by
            push Not at hge0
            exact hst ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hγpos hα'_pos).mpr
              ⟨le_trans hγm.1 hdep_α'.le, by
                rw [hα'_eq, map_add, map_smul, smul_eq_mul]; nlinarith⟩,
              fun heq ↦ by rw [heq] at hγm; omega⟩
          refine ⟨cs.mem_posGeometricRoots.mpr
            ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff s₂).mpr
              (cs.mem_posGeometricRoots.mp hγpos).1, by
              rw [show cs.geometricRepresentation s₂ γ =
                  γ + (-(2 * M.geometricForm γ δ₂'.val)) • δ₂'.val by
                simp only [s₂, cs.geometricRepresentation_reflectionOfPosRoot_apply,
                  M.geometricForm_comm δ₂'.val γ]; module]
              exact add_pos (cs.mem_posGeometricRoots.mp hγpos).2
                (smul_pos (by linarith) (cs.mem_posGeometricRoots.mp δ₂'.property).2)⟩,
            (cs.dominates_geometricRepresentation_iff s₂ γ α).mpr hγdom, fun heq ↦ hγne (by
              have h := congrArg (cs.geometricRepresentation s₂) heq
              rwa [hs₂_idem, show cs.geometricRepresentation s₂ α' = α from hs₂_idem α] at h)⟩
      · by_cases h1 : cs.StrictDominates γ₁ α' <;> by_cases h2 : cs.StrictDominates γ₂ α' <;>
          simp only [f, h1, h2, ↓reduceIte] at heq
        · exact heq
        · exact absurd (hcontra hγ₁ hγ₂ h2 heq) id
        · exact absurd (hcontra hγ₂ hγ₁ h1 heq.symm) id
        · simpa [hs₂_idem] using congrArg (cs.geometricRepresentation s₂) heq
    have hδβ_ge1 : 1 ≤ b - c * a := hhyp hb_pos ha_pos (by linarith) hle_neg1
    set β' : B →₀ ℝ := cs.geometricRepresentation s₂ β
    have hβ'_pos : β' ∈ cs.posGeometricRoots := by
      have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff s₂).mpr
        (cs.mem_posGeometricRoots.mp hβ.1.1).1
      exact cs.mem_posGeometricRoots.mpr
        ⟨hroot, (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ by
          have hmem : β ∈ cs.rootInversions s₂ ∩ cs.posSubRoots H :=
            ⟨cs.mem_rootInversions.mpr ⟨hβ.1.1, cs.mem_negGeometricRoots.mpr
              ⟨by rwa [hs₂_inv], by rwa [hs₂_inv]⟩⟩, hβ.1⟩
          rw [(cs.mem_canonicalSimpleRoots_iff_rootInversions_inter δ₂').mp hδ₂'_can,
            Set.mem_singleton_iff] at hmem; exact hβ.2 (hmem ▸ hδ₂'_can)⟩
    have hβ'_H : β' ∈ cs.posSubRoots H := ⟨hβ'_pos, by
      rw [cs.reflectionOfPosRoot_geometricRepresentation_of_pos s₂ ⟨β, hβ.1.1⟩ hβ'_pos, hs₂_inv]
      exact mul_mem (mul_mem hδ₂'_H.2 hβ.1.2) hδ₂'_H.2⟩
    set b' : ℝ := 2 * c * a - b
    have hβ'_eq : β' = a • α + b' • δ₂'.val := by
      have hsδ : cs.geometricRepresentation s₂ δ₂'.val = -δ₂'.val := by
        simp only [s₂, cs.geometricRepresentation_reflectionOfPosRoot_apply, hδδ]; module
      rw [show β' = cs.geometricRepresentation s₂ (a • α + b • δ₂'.val) by rw [hab], map_add,
        map_smul, map_smul, hsδ]
      change a • α' + b • (-δ₂'.val) = _; rw [hα'_eq]; simp only [b']; module
    have hb'_nn : 0 ≤ b' := by
      have hcone' := cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1 hβ'_H
      rw [hΔ', SetLike.mem_coe, Submodule.mem_span_pair] at hcone'
      obtain ⟨p, q, hpq⟩ := hcone'; change (p : ℝ) • α + (q : ℝ) • δ₂'.val = β' at hpq
      by_contra hlt; push Not at hlt
      have hbq : b' - (q : ℝ) < 0 := by linarith [NNReal.coe_nonneg q]
      exact cs.posGeometricRoots_ne_smul δ₂'.property hα.1 hne.symm (by
        simpa [smul_smul, inv_mul_cancel₀ hbq.ne] using congrArg
          (fun v : B →₀ ℝ ↦ (b' - (q : ℝ))⁻¹ • v) (show (b' - (q : ℝ)) • δ₂'.val = ((p : ℝ) - a) • α
            by rw [show (b' - (q : ℝ)) • δ₂'.val = ((a • α + b' • δ₂'.val) -
              ((p : ℝ) • α + (q : ℝ) • δ₂'.val)) + ((p : ℝ) - a) • α by module, ← hβ'_eq, hpq,
              sub_self, zero_add]))
    have hBα'β : 1 ≤ M.geometricForm α' β := by
      have hinv := cs.geometricForm_geometricRepresentation s₂ α β'; rw [hs₂_idem] at hinv
      rw [show M.geometricForm α' β = M.geometricForm α β' from hinv, hβ'_eq, map_add, map_smul,
        map_smul, hαα, hB12, smul_eq_mul, smul_eq_mul]
      have hquad' : a ^ 2 - 2 * c * a * b' + b' ^ 2 = 1 := by
        simp only [b']; linear_combination hquad
      rcases hb'_nn.eq_or_lt with hb'0 | hb'pos
      · rw [← hb'0] at hquad'
        have ha1 : a = 1 := (sq_eq_one_iff.mp (by linarith)).resolve_right (by linarith)
        rw [← hb'0, ha1]; ring_nf; linarith
      · have := hhyp ha_pos hb'pos hquad' (by simp only [b']; linarith); linarith
    refine hstepA.trans (cs.domDepth_le_of_dominates hβ.1.1 ?_)
    rcases (cs.dominates_or_dominates_iff_one_le_geometricForm
        (cs.mem_posGeometricRoots.mp hα'_pos).1
        (cs.mem_posGeometricRoots.mp hβ.1.1).1).mpr hBα'β with h | h
    · exact h
    · have hdom' : cs.Dominates β' α := by
        have h' := (cs.dominates_geometricRepresentation_iff s₂ β α').mpr h
        rwa [show cs.geometricRepresentation s₂ α' = α from hs₂_idem α] at h'
      have hβ'm := (cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hβ'_pos hα.1).mp hdom'
      by_cases hβ'can : β' ∈ cs.canonicalSimpleRoots H
      · rcases (hΔ' ▸ hβ'can : β' ∈ ({α, δ₂'.val} : Set (B →₀ ℝ))) with heq | heq
        · rw [show β = α' by
            have h1 := congrArg (cs.geometricRepresentation s₂) heq; rwa [hs₂_idem] at h1]
          exact cs.dominates_refl (cs.mem_posGeometricRoots.mp hα'_pos).1
        · rw [heq, hB21] at hβ'm; linarith [hβ'm.2]
      · exact absurd (cs.rootDepth_lt_of_mem_canonicalSimpleRoots_of_notMem hH.1 hα hβ'_H hβ'can)
          (by omega)

/-! ### Part 4: Reflection comparison lemmas and parity reduction on `I₂(m)` -/

private lemma geometricRepresentation_mem_pos_sdiff_posSubRoots_parabolic {J : Set B} {u : W}
    (hu : u ∈ cs.parabolic J) {τ : B →₀ ℝ} (hτpos : τ ∈ cs.posGeometricRoots)
    (hτnotP : τ ∉ cs.posSubRoots (cs.parabolic J)) :
    cs.geometricRepresentation u τ ∈ cs.posGeometricRoots ∧
      cs.geometricRepresentation u τ ∉ cs.posSubRoots (cs.parabolic J) := by
  have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
    (cs.mem_posGeometricRoots.mp hτpos).1
  have huτ_pos : cs.geometricRepresentation u τ ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr
      ⟨hroot, (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ hτnotP
        (cs.rootInversions_subset_posSubRoots_parabolic (inv_mem hu)
          (cs.mem_rootInversions.mpr
            ⟨hτpos, cs.mem_negGeometricRoots.mpr ⟨by rwa [inv_inv], by rwa [inv_inv]⟩⟩))⟩
  refine ⟨huτ_pos, fun hmem ↦ hτnotP ⟨hτpos, ?_⟩⟩
  have hconj := cs.reflectionOfPosRoot_geometricRepresentation_of_pos u ⟨τ, hτpos⟩ huτ_pos
  have : (cs.reflectionOfPosRoot ⟨τ, hτpos⟩).val =
      u⁻¹ * (cs.reflectionOfPosRoot ⟨_, huτ_pos⟩).val * u := by rw [hconj]; group
  exact this ▸ mul_mem (mul_mem (inv_mem hu) hmem.2) hu

private lemma geometricRepresentation_refl_mem_rootInversions {w : W} {δ : cs.posGeometricRoots}
    {τ : B →₀ ℝ} (hτ : τ ∈ cs.rootInversions w)
    (hwδ : 0 < cs.geometricRepresentation w⁻¹ δ.val) (hB : 0 < M.geometricForm τ δ.val)
    (hspos : cs.geometricRepresentation (cs.reflectionOfPosRoot δ).val τ ∈ cs.posGeometricRoots) :
    cs.geometricRepresentation (cs.reflectionOfPosRoot δ).val τ ∈ cs.rootInversions w :=
  cs.mem_rootInversions.mpr ⟨hspos, cs.mem_negGeometricRoots.mpr
    ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w⁻¹).mpr
      (cs.mem_posGeometricRoots.mp hspos).1, by
      rw [cs.geometricRepresentation_reflectionOfPosRoot_apply, map_sub, map_smul,
        M.geometricForm_comm δ.val τ,
        show cs.geometricRepresentation w⁻¹ τ -
            (2 * M.geometricForm τ δ.val) • cs.geometricRepresentation w⁻¹ δ.val =
            cs.geometricRepresentation w⁻¹ τ +
              (-(2 * M.geometricForm τ δ.val)) • cs.geometricRepresentation w⁻¹ δ.val by module]
      exact add_neg (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hτ).2).2
        (smul_neg_of_neg_of_pos (by linarith) hwδ)⟩⟩

/-- **Reflection comparison lemma (`s_{δ^+}` lemma)**: for any standard parabolic subgroup
`P = cs.parabolic J`, `w ∈ cs.minRightCosetReps P`, geometric roots `γ₁, γ₂`, and
`δ ∈ cs.posSubRoots P` with `γ₂ - γ₁ = c • δ` for `c > 0`,
`{τ ∈ cs.rootInversions w | M.geometricForm τ γ₁ ≤ -1}.ncard ≤
 {τ ∈ cs.rootInversions w | M.geometricForm τ γ₂ ≤ -1}.ncard`. -/
theorem ncard_le_neg_one_le_of_sub_mem_posSubRoots {J : Set B} {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic J)) {γ₁ γ₂ δ : B →₀ ℝ}
    (hγ₁ : γ₁ ∈ cs.geometricRoots) (hγ₂ : γ₂ ∈ cs.geometricRoots)
    (hδ : δ ∈ cs.posSubRoots (cs.parabolic J)) {c : ℝ} (hc : 0 < c) (hdiff : γ₂ - γ₁ = c • δ) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ γ₁ ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | M.geometricForm τ γ₂ ≤ -1}).ncard := by
  classical
  set sδ : W := (cs.reflectionOfPosRoot ⟨δ, hδ.1⟩).val
  have hsδ_idem : ∀ x, cs.geometricRepresentation sδ (cs.geometricRepresentation sδ x) = x :=
    cs.geometricRepresentation_involutive (cs.reflectionOfPosRoot ⟨δ, hδ.1⟩).property.mul_self
  have hγ₂_eq : γ₂ = γ₁ + c • δ := eq_add_of_sub_eq' hdiff
  have hBγ₁δ : 2 * M.geometricForm δ γ₁ = -c := by
    have h2 := cs.geometricForm_self_of_mem_geometricRoots hγ₂
    simp only [hγ₂_eq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cs.geometricForm_self_of_mem_geometricRoots hγ₁,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hδ.1).1,
      M.geometricForm_comm γ₁ δ, smul_eq_mul] at h2
    linarith [(mul_eq_zero.mp (show c * (2 * M.geometricForm δ γ₁ + c) = 0 by
      linarith)).resolve_left hc.ne']
  have hsδ_γ₁ : cs.geometricRepresentation sδ γ₁ = γ₂ := by
    rw [cs.geometricRepresentation_reflectionOfPosRoot_apply, hBγ₁δ, hγ₂_eq]; module
  have hsδ_γ₂ : cs.geometricRepresentation sδ γ₂ = γ₁ := by rw [← hsδ_γ₁, hsδ_idem]
  have hwδ_pos : 0 < cs.geometricRepresentation w⁻¹ δ := (cs.mem_posGeometricRoots.mp
    ((cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 δ hδ)).2
  set S₁ := {τ ∈ cs.rootInversions w | M.geometricForm τ γ₁ ≤ -1}
  set S₂ := {τ ∈ cs.rootInversions w | M.geometricForm τ γ₂ ≤ -1}
  let f (τ : B →₀ ℝ) := if τ ∈ S₂ then τ else cs.geometricRepresentation sδ τ
  have hstep : ∀ τ ∈ S₁, τ ∉ S₂ → cs.geometricRepresentation sδ τ ∈ S₂ ∧
      cs.geometricRepresentation sδ τ ∉ S₁ := fun τ hτ1 hτ2 ↦ by
    have hB2_gt : -1 < M.geometricForm τ γ₂ := by_contra fun h ↦ hτ2 ⟨hτ1.1, not_lt.mp h⟩
    have hBτδ_pos : 0 < M.geometricForm τ δ := by
      have : M.geometricForm τ γ₂ - M.geometricForm τ γ₁ = c * M.geometricForm τ δ := by
        rw [← map_sub, hdiff, map_smul, smul_eq_mul]
      have : M.geometricForm τ γ₁ ≤ -1 := hτ1.2; nlinarith
    have hsδτ_pos := (cs.geometricRepresentation_mem_pos_sdiff_posSubRoots_parabolic hδ.2
      (cs.rootInversions_subset_posGeometricRoots w hτ1.1)
      (fun hP ↦ cs.not_mem_rootInversions_of_mem_posSubRoots hw hP hτ1.1)).1
    exact ⟨⟨cs.geometricRepresentation_refl_mem_rootInversions hτ1.1 hwδ_pos hBτδ_pos hsδτ_pos,
        by rw [← hsδ_γ₁, cs.geometricForm_geometricRepresentation]; exact hτ1.2⟩, fun h ↦
      not_lt.mpr (by
        have h' := h.2; rw [← hsδ_γ₂, cs.geometricForm_geometricRepresentation] at h'; exact h')
        hB2_gt⟩
  refine Set.ncard_le_ncard_of_injOn f (fun τ hτ1 ↦ by
      by_cases hτ2 : τ ∈ S₂ <;> simp only [f, hτ2, ↓reduceIte]
      exact (hstep τ hτ1 hτ2).1)
    (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ by
      by_cases h1 : τ₁ ∈ S₂ <;> by_cases h2 : τ₂ ∈ S₂ <;> simp only [f, h1, h2, ↓reduceIte] at heq
      · exact heq
      · exact absurd (heq ▸ hτ₁) (hstep τ₂ hτ₂ h2).2
      · exact absurd (heq.symm ▸ hτ₂) (hstep τ₁ hτ₁ h1).2
      · simpa [hsδ_idem] using congrArg (cs.geometricRepresentation sδ) heq)
    ((cs.finite_rootInversions w).subset fun _ h ↦ h.1)

/-- **Simple-reflection comparison lemma (`s_k` lemma)**: for any standard parabolic subgroup
`P = cs.parabolic J`, `w ∈ cs.minRightCosetReps P`, `k ∈ J`, and `γ : B →₀ ℝ` satisfying
`M.geometricForm (Finsupp.single k 1) γ ≤ 0`,
`{τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}.ncard ≤
 {τ ∈ cs.rootInversions w | M.geometricForm τ (s_k γ) ≤ -1}.ncard`. -/
theorem ncard_le_neg_one_le_simple_reflection {J : Set B} {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic J)) {k : B} (hk : k ∈ J) {γ : B →₀ ℝ}
    (hform : M.geometricForm (Finsupp.single k 1) γ ≤ 0) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w |
        M.geometricForm τ (cs.geometricRepresentation (cs.simple k) γ) ≤ -1}).ncard := by
  classical
  set s := cs.simple k; set αk : B →₀ ℝ := Finsupp.single k 1
  have hs_idem : ∀ x, cs.geometricRepresentation s (cs.geometricRepresentation s x) = x :=
    cs.geometricRepresentation_involutive (cs.simple_mul_simple_self k)
  have hαk_P : αk ∈ cs.posSubRoots (cs.parabolic J) := ⟨cs.single_mem_posGeometricRoots k,
    by rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic hk⟩
  have hwαk_pos : 0 < cs.geometricRepresentation w⁻¹ αk := (cs.mem_posGeometricRoots.mp
    ((cs.posSubRoots_map_conj_of_minRightCosetReps (v := w⁻¹) (by simpa using hw)).1 αk hαk_P)).2
  let f (τ : B →₀ ℝ) := if cs.geometricRepresentation s τ ∈ cs.rootInversions w then
    cs.geometricRepresentation s τ else τ
  refine Set.ncard_le_ncard_of_injOn f (fun τ ⟨hτinv, hτle⟩ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ heq ↦ ?_)
    ((cs.finite_rootInversions w).subset fun _ h ↦ h.1)
  · by_cases hsτ : cs.geometricRepresentation s τ ∈ cs.rootInversions w <;>
      simp only [f, hsτ, ↓reduceIte]
    · exact ⟨hsτ, by rw [cs.geometricForm_geometricRepresentation]; exact hτle⟩
    · refine ⟨hτinv, ?_⟩
      have hsτ_pos : cs.geometricRepresentation s τ ∈ cs.posGeometricRoots := by
        simpa [s, cs.geometricRepresentation_simple] using
          ((cs.bijOn_simple_posGeometricRoots_sdiff k).mapsTo
            ⟨cs.rootInversions_subset_posGeometricRoots w hτinv, fun h ↦
              cs.not_mem_rootInversions_of_mem_posSubRoots hw hαk_P
                (by change Finsupp.single k 1 ∈ cs.rootInversions w
                    rwa [← Set.mem_singleton_iff.mp h])⟩).1
      have hBτα_le : M.geometricForm τ αk ≤ 0 := by_contra fun hpos ↦ by
        push Not at hpos
        have hmem := cs.geometricRepresentation_refl_mem_rootInversions
          (δ := ⟨αk, cs.single_mem_posGeometricRoots k⟩) hτinv hwαk_pos hpos
          (by rwa [cs.reflectionOfPosRoot_single])
        rw [cs.reflectionOfPosRoot_single] at hmem; exact hsτ hmem
      rw [cs.geometricRepresentation_simple, M.geometricReflection_apply, map_sub, map_smul,
        smul_eq_mul]; nlinarith
  · by_cases h1 : cs.geometricRepresentation s τ₁ ∈ cs.rootInversions w <;>
      by_cases h2 : cs.geometricRepresentation s τ₂ ∈ cs.rootInversions w <;>
      simp only [f, h1, h2, ↓reduceIte] at heq
    · simpa [hs_idem] using congrArg (cs.geometricRepresentation s) heq
    · have h := congrArg (cs.geometricRepresentation s) heq; rw [hs_idem] at h
      exact absurd (h ▸ hτ₁.1) h2
    · have h := congrArg (cs.geometricRepresentation s) heq; rw [hs_idem] at h
      exact absurd (h.symm ▸ hτ₂.1) h1
    · exact heq

private noncomputable def dihedralRoot (i j : B) (q : ℕ) : B →₀ ℝ :=
  M.dihedralCoeff i j (q + 1) • Finsupp.single i 1 + M.dihedralCoeff i j q • Finsupp.single j 1

private lemma dihedralCoeff_sub_self {i j : B} (hm2 : 2 ≤ M i j) {k : ℕ} (hk : k ≤ M i j) :
    M.dihedralCoeff i j (M i j - k) = M.dihedralCoeff i j k := by
  rw [M.dihedralCoeff_eq_sin_div hm2, M.dihedralCoeff_eq_sin_div hm2]; congr 1
  rw [Nat.cast_sub hk, sub_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
    Real.sin_pi_sub]

private lemma dihedralRoot_zero (i j : B) :
    dihedralRoot (M := M) i j 0 = Finsupp.single i 1 := by simp [dihedralRoot]

private lemma dihedralRoot_one (i j : B) :
    dihedralRoot (M := M) i j 1 =
      cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1) := by
  rw [dihedralRoot, cs.geometricRepresentation_simple, M.geometricReflection_apply,
    M.geometricForm_single_single, show M.dihedralCoeff i j 2 = 2 * Real.cos (Real.pi / M i j) by
      simpa using M.dihedralCoeff_add_two i j 0, M.dihedralCoeff_one]
  simp only [one_mul, mul_one, mul_neg]; module

private lemma dihedralRoot_symm {i j : B} (hm2 : 2 ≤ M i j) {q : ℕ} (hq : q < M i j) :
    dihedralRoot (M := M) j i (M i j - 1 - q) = dihedralRoot (M := M) i j q := by
  rw [dihedralRoot, dihedralRoot, M.dihedralCoeff_comm i j,
    show M i j - 1 - q + 1 = M i j - q by omega, show M i j - 1 - q = M i j - (q + 1) by omega,
    dihedralCoeff_sub_self (M := M) hm2 hq.le, dihedralCoeff_sub_self (M := M) hm2 (by omega),
    add_comm]

private lemma dihedralRoot_pred {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    dihedralRoot (M := M) i j (M i j - 1) = Finsupp.single j 1 := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  rw [← dihedralRoot_symm (M := M) hm2 (by omega), Nat.sub_self, dihedralRoot_zero]

private lemma geometricRepresentation_simple_i_dihedralRoot {i j : B} (hij : i ≠ j)
    {q : ℕ} (hq1 : 1 ≤ q) (hqm : q < M i j) :
    cs.geometricRepresentation (cs.simple i) (dihedralRoot (M := M) i j q) =
      dihedralRoot (M := M) i j (M i j - q) := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  rw [dihedralRoot, dihedralRoot, cs.geometricRepresentation_simple,
    M.geometricReflection_apply_pair i j, dihedralCoeff_sub_self (M := M) hm2 hqm.le]
  have hrec := M.dihedralCoeff_add_two i j (q - 1)
  rw [Nat.sub_add_cancel hq1, show q - 1 + 2 = q + 1 by omega] at hrec
  rw [show M i j - q + 1 = M i j - (q - 1) by omega, dihedralCoeff_sub_self (M := M) hm2 (by omega),
    show 2 * Real.cos (Real.pi / M i j) * M.dihedralCoeff i j q - M.dihedralCoeff i j (q + 1) =
      M.dihedralCoeff i j (q - 1) by linarith]

private lemma geometricRepresentation_simple_j_dihedralRoot {i j : B} (hij : i ≠ j)
    {q : ℕ} (hqm : q + 1 < M i j) :
    cs.geometricRepresentation (cs.simple j) (dihedralRoot (M := M) i j q) =
      dihedralRoot (M := M) i j (M i j - 2 - q) := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  have hsym := M.symmetric j i
  rw [← dihedralRoot_symm (M := M) hm2 (by omega),
    cs.geometricRepresentation_simple_i_dihedralRoot hij.symm (by omega) (by omega), hsym,
    show M i j - (M i j - 1 - q) = M i j - 1 - (M i j - 2 - q) by omega,
    dihedralRoot_symm (M := M) hm2 (by omega)]

private lemma mem_alternatingWord_pair : ∀ (n : ℕ) (a b x : B),
    x ∈ alternatingWord a b n → x = a ∨ x = b
  | 0, _, _, _, h => by simp [alternatingWord] at h
  | n + 1, a, b, x, h => by
    rw [alternatingWord_succ, List.concat_eq_append, List.mem_append, List.mem_singleton] at h
    exact h.elim (fun h' ↦ (mem_alternatingWord_pair n b a x h').symm) (fun h' ↦ Or.inr h')

private lemma dihedralRoot_mem_posSubRoots {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) {q : ℕ}
    (hq : q < M i j) :
    dihedralRoot (M := M) i j q ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)) := by
  have ⟨u, huP, k, hk, hu_eq⟩ : ∃ u ∈ cs.parabolic ({i, j} : Set B), ∃ k ∈ ({i, j} : Set B),
      cs.geometricRepresentation u (Finsupp.single k 1) = dihedralRoot (M := M) i j q := by
    by_cases hq_even : Even q
    · exact ⟨cs.wordProd (alternatingWord i j q), cs.wordProd_mem_parabolic (fun b hb ↦ by
          rcases mem_alternatingWord_pair q i j b hb with rfl | rfl <;> simp),
        i, by simp, by
          rw [cs.geometricRepresentation_alternatingWord]; simp [hq_even, dihedralRoot]⟩
    · exact ⟨cs.wordProd (alternatingWord j i q), cs.wordProd_mem_parabolic (fun b hb ↦ by
          rcases mem_alternatingWord_pair q j i b hb with rfl | rfl <;> simp),
        j, by simp, by rw [cs.geometricRepresentation_alternatingWord]
                       simp only [hq_even, ↓reduceIte, dihedralRoot, M.dihedralCoeff_comm j i]
                       rw [add_comm]⟩
  have hroot := hu_eq ▸ (cs.geometricRepresentation_apply_mem_geometricRoots_iff u).mpr
    (cs.single_mem_geometricRoots k)
  have hpos : dihedralRoot (M := M) i j q ∈ cs.posGeometricRoots := cs.mem_posGeometricRoots.mpr
    ⟨hroot, lt_of_le_of_ne (add_nonneg
      (smul_nonneg (M.dihedralCoeff_nonneg i j (n := q + 1) (Or.inl (by omega)))
        (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2.le)
      (smul_nonneg (M.dihedralCoeff_nonneg i j (n := q) (Or.inl (by omega)))
        (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots j)).2.le))
      (cs.ne_zero_of_mem_geometricRoots hroot).symm⟩
  exact ⟨hpos, by
    rw [show (cs.reflectionOfPosRoot ⟨_, hpos⟩).val = u * cs.simple k * u⁻¹ from
      cs.reflectionOfPosRoot_coe_of_eq hu_eq]
    exact mul_mem (mul_mem huP (cs.simple_mem_parabolic hk)) (inv_mem huP)⟩

private lemma exists_dihedralRoot_eq_of_mem_posSubRoots {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0)
    {γ : B →₀ ℝ} (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B))) :
    ∃ q < M i j, dihedralRoot (M := M) i j q = γ := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  set S : Set (B →₀ ℝ) :=
    {v | ∃ q < M i j, v = dihedralRoot (M := M) i j q ∨ v = -dihedralRoot (M := M) i j q}
  have hS_neg : ∀ v ∈ S, -v ∈ S := fun _ ⟨q, hq, h⟩ ↦
    h.elim (fun h ↦ ⟨q, hq, Or.inr (congrArg Neg.neg h)⟩)
      (fun h ↦ ⟨q, hq, Or.inl (by rw [h, neg_neg])⟩)
  have hstep : ∀ k ∈ ({i, j} : Set B), ∀ q < M i j,
      cs.geometricRepresentation (cs.simple k) (dihedralRoot (M := M) i j q) ∈ S := by
    intro k hk q hq; rcases hk with hk | hk <;> rw [hk]
    · rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · exact ⟨0, hq, Or.inr (by rw [dihedralRoot_zero, cs.geometricRepresentation_simple,
          M.geometricReflection_apply_single_self])⟩
      · exact ⟨M i j - q, by omega,
          Or.inl (cs.geometricRepresentation_simple_i_dihedralRoot hij hqpos hq)⟩
    · by_cases hlast : q = M i j - 1
      · exact ⟨M i j - 1, by omega, Or.inr (by rw [hlast, dihedralRoot_pred (M := M) hij hm,
          cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self])⟩
      · exact ⟨M i j - 2 - q, by omega,
          Or.inl (cs.geometricRepresentation_simple_j_dihedralRoot hij (by omega))⟩
  have hS_inv : ∀ u ∈ cs.parabolic ({i, j} : Set B), ∀ v ∈ S,
      cs.geometricRepresentation u v ∈ S := fun u hu ↦
    cs.parabolic_induction (p := fun x ↦ ∀ v ∈ S, cs.geometricRepresentation x v ∈ S)
      (fun _ hv ↦ by simpa using hv) (fun k hk _ ih v hv ↦ by
        rw [map_mul, mul_apply_eq_comp]; obtain ⟨q, hq, hqeq | hqeq⟩ := ih v hv
        · exact hqeq ▸ hstep k hk q hq
        · rw [hqeq, map_neg]; exact hS_neg _ (hstep k hk q hq)) hu
  obtain ⟨u, k, huk⟩ := (cs.reflectionSubgroupSystem_isReflection_iff
    (cs.isReflectionSubgroup_parabolic ({i, j} : Set B))
    ⟨(cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val, hγ.2⟩).mpr (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).property
  obtain ⟨b, hb, hbk⟩ : k.val ∈ cs.simple '' ({i, j} : Set B) := by
    rw [← cs.canonicalGenerators_parabolic]; exact k.property
  have hsγ_eq : (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val = u.val * cs.simple b * u.val⁻¹ := by
    simpa [cs.reflectionSubgroupSystem_simple, hbk] using congrArg Subtype.val huk
  have hroot := (cs.geometricRepresentation_apply_mem_geometricRoots_iff u.val).mpr
    (cs.single_mem_geometricRoots b)
  have hγ_pm : γ = cs.geometricRepresentation u.val (Finsupp.single b 1) ∨
      γ = -cs.geometricRepresentation u.val (Finsupp.single b 1) := by
    rcases cs.pos_or_neg_of_mem_geometricRoots hroot with hp | hn
    · exact Or.inl (congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext
        (hsγ_eq.trans (cs.reflectionOfPosRoot_coe_of_eq
          (β := ⟨_, cs.mem_posGeometricRoots.mpr ⟨hroot, hp⟩⟩) rfl).symm))))
    · have heq := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, cs.mem_posGeometricRoots.mpr
        ⟨cs.neg_mem_geometricRoots_iff.mpr hroot, neg_pos.mpr hn⟩⟩)
        (cs.geometricRepresentation_mul_simple_single u.val b)
      rw [mul_inv_rev, cs.inv_simple, mul_assoc u.val, cs.simple_mul_simple_self, mul_one,
        ← mul_assoc] at heq
      exact Or.inr (congrArg Subtype.val
        (cs.reflectionOfPosRoot.injective (Subtype.ext (hsγ_eq.trans heq.symm))))
  have hbS : Finsupp.single b (1 : ℝ) ∈ S := hb.elim
    (fun h ↦ h ▸ ⟨0, by omega, Or.inl (dihedralRoot_zero (M := M) i j).symm⟩)
    (fun h ↦ h ▸ ⟨M i j - 1, by omega, Or.inl (dihedralRoot_pred (M := M) hij hm).symm⟩)
  obtain ⟨q, hq, hqeq | hqeq⟩ : γ ∈ S :=
    hγ_pm.elim (fun h ↦ h ▸ hS_inv u.val u.property _ hbS) (fun h ↦ h ▸ hS_neg _
        (hS_inv u.val u.property _ hbS))
  · exact ⟨q, hq, hqeq.symm⟩
  · exact absurd (hqeq ▸ neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp
      (cs.dihedralRoot_mem_posSubRoots hij hm hq).1).2)
      (lt_asymm (cs.mem_posGeometricRoots.mp hγ.1).2)

private lemma dihedralRoot_sub_eq_smul {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) {p q : ℕ}
    (hpq : p < q) (hpqm : p + q < M i j) (heven : Even (p + q + M i j)) :
    ∃ c : ℝ, 0 < c ∧
      dihedralRoot (M := M) i j q - dihedralRoot (M := M) i j p =
        c • dihedralRoot (M := M) i j ((p + q + M i j) / 2) := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  set θ : ℝ := Real.pi / (M i j : ℝ); set r : ℕ := (p + q + M i j) / 2
  have hm_pos : (0 : ℝ) < (M i j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr_cast : (r : ℝ) * θ = ((p : ℝ) + (q : ℝ)) * θ / 2 + Real.pi / 2 := by
    have : (2 : ℝ) * (r : ℝ) = (p : ℝ) + (q : ℝ) + (M i j : ℝ) := by
      exact_mod_cast (show 2 * r = p + q + M i j by obtain ⟨t, ht⟩ := heven; omega)
    simp only [θ]; field_simp [hm_pos.ne']; linarith
  have hc_pos : 0 < 2 * Real.sin (((q : ℝ) - (p : ℝ)) * θ / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (by have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          have : 0 < θ := div_pos Real.pi_pos hm_pos; positivity)
      (by have : (q : ℝ) < (M i j : ℝ) := by exact_mod_cast (show q < M i j by omega)
          have : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
          have : ((q : ℝ) - (p : ℝ)) * θ < Real.pi := by
            simp only [θ]; rw [mul_div_assoc', div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]))
  have hsin_diff : ∀ (a b d : ℕ), (d : ℝ) * θ = ((a : ℝ) + (b : ℝ)) * θ / 2 + Real.pi / 2 →
      ((b : ℝ) - (a : ℝ)) * θ / 2 = ((q : ℝ) - (p : ℝ)) * θ / 2 →
      M.dihedralCoeff i j b - M.dihedralCoeff i j a =
        2 * Real.sin (((q : ℝ) - (p : ℝ)) * θ / 2) * M.dihedralCoeff i j d := fun a b d hd hba ↦ by
    rw [M.dihedralCoeff_eq_sin_div hm2, M.dihedralCoeff_eq_sin_div hm2,
      M.dihedralCoeff_eq_sin_div hm2, ← sub_div, ← mul_div_assoc (2 * _)]; congr 1
    change Real.sin ((b : ℝ) * θ) - Real.sin ((a : ℝ) * θ) =
      2 * Real.sin (((q : ℝ) - (p : ℝ)) * θ / 2) * Real.sin ((d : ℝ) * θ)
    rw [Real.sin_sub_sin, show ((b : ℝ) * θ - (a : ℝ) * θ) / 2 = ((b : ℝ) - (a : ℝ)) * θ / 2
        by ring, hba, show ((b : ℝ) * θ + (a : ℝ) * θ) / 2 = ((a : ℝ) + (b : ℝ)) * θ / 2 by ring,
      ← Real.sin_add_pi_div_two, ← hd]
  exact ⟨2 * Real.sin (((q : ℝ) - (p : ℝ)) * θ / 2), hc_pos, by
    simp only [dihedralRoot, smul_add, smul_smul,
      ← hsin_diff (p + 1) (q + 1) (r + 1) (by push_cast; linarith) (by push_cast; ring),
      ← hsin_diff p q r hr_cast rfl]; module⟩

private lemma geometricForm_single_i_dihedralRoot_le_zero {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0)
    (q : ℕ) (hq1 : M i j ≤ 2 * q) (hqm : q < M i j) :
    M.geometricForm (Finsupp.single i 1) (dihedralRoot (M := M) i j q) ≤ 0 := by
  have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  set θ : ℝ := Real.pi / (M i j : ℝ)
  have hm_pos : (0 : ℝ) < (M i j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsinθ : 0 < Real.sin θ :=
    TauCeti.sin_pi_div_pos (by exact_mod_cast (show 1 < M i j by omega))
  rw [show M.geometricForm (Finsupp.single i 1) (dihedralRoot (M := M) i j q) =
      Real.cos ((q : ℝ) * θ) by
    simp only [dihedralRoot, map_add, map_smul, M.geometricForm_single_self,
      M.geometricForm_single_single, smul_eq_mul, mul_one, one_mul, M.dihedralCoeff_eq_sin_div hm2]
    change Real.sin (((q + 1 : ℕ) : ℝ) * θ) / Real.sin θ +
      Real.sin ((q : ℝ) * θ) / Real.sin θ * -Real.cos θ = Real.cos ((q : ℝ) * θ)
    rw [show ((q + 1 : ℕ) : ℝ) * θ = (q : ℝ) * θ + θ by push_cast; ring, Real.sin_add]
    field_simp [hsinθ.ne']; ring]
  refine Real.cos_nonpos_of_pi_div_two_le_of_le
    (by have : (M i j : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hq1
        rw [div_le_iff₀ two_pos, show (q : ℝ) * θ * 2 = 2 * ((q : ℝ) * Real.pi) / (M i j : ℝ) by
          simp only [θ]; ring, le_div_iff₀ hm_pos]; nlinarith [Real.pi_pos])
    (by have : (q : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast hqm.le
        rw [show (q : ℝ) * θ = (q : ℝ) * Real.pi / (M i j : ℝ) by simp only [θ]; ring,
          div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos])

private lemma geometricForm_single_j_dihedralRoot_le_zero {i j : B} (hij : i ≠ j)
    (q : ℕ) (hq : 2 * q + 2 ≤ M i j) :
    M.geometricForm (Finsupp.single j 1) (dihedralRoot (M := M) i j q) ≤ 0 := by
  have hsym := M.symmetric j i; rw [← dihedralRoot_symm (M := M) (by omega) (by omega)]
  exact geometricForm_single_i_dihedralRoot_le_zero (M := M) hij.symm
    (by omega) _ (by omega) (by omega)

private lemma ncard_le_dihedralRoot_of_sub {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) {p q : ℕ}
    (hpq : p < q) (hpqm : p + q < M i j) (heven : Even (p + q + M i j)) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ (dihedralRoot (M := M) i j p) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | M.geometricForm τ (dihedralRoot (M := M) i j q) ≤ -1}).ncard := by
  obtain ⟨c, hc, hdiff⟩ := dihedralRoot_sub_eq_smul (M := M) hij hm hpq hpqm heven
  exact cs.ncard_le_neg_one_le_of_sub_mem_posSubRoots hw
    (cs.mem_posGeometricRoots.mp (cs.dihedralRoot_mem_posSubRoots hij hm (by omega)).1).1
    (cs.mem_posGeometricRoots.mp (cs.dihedralRoot_mem_posSubRoots hij hm (by omega)).1).1
    (cs.dihedralRoot_mem_posSubRoots hij hm (by omega)) hc hdiff

/-- Full odd-order dihedral comparison: when `M i j` is odd (`i ≠ j`) and
`w ∈ cs.minRightCosetReps (cs.parabolic {i, j})`, every non-simple positive root
`γ ∈ cs.posSubRoots (cs.parabolic {i, j}) \ {α_i, α_j}` satisfies `|S(w, α_i)| ≤ |S(w, γ)|`. -/
theorem ncard_le_neg_one_le_of_odd {i j : B} (hij : i ≠ j) (hodd : Odd (M i j)) {w : W}
    (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)))
    (hγi : γ ≠ Finsupp.single i 1) (hγj : γ ≠ Finsupp.single j 1) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard := by
  set m := M i j; obtain ⟨b, hb⟩ := hodd; have hm : m ≠ 0 := by omega
  obtain ⟨q, hq, rfl⟩ := cs.exists_dihedralRoot_eq_of_mem_posSubRoots hij hm hγ
  have hq0 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ hγi (h ▸ dihedralRoot_zero (M := M) i j)
  have hqlast : q + 1 < m := by_contra fun hge ↦
    hγj ((show q = m - 1 by omega) ▸ dihedralRoot_pred (M := M) hij hm)
  rw [← dihedralRoot_zero (M := M) i j]
  rcases Nat.even_or_odd q with ⟨a, ha⟩ | ⟨a, ha⟩
  · by_cases hhalf : 2 * q < m
    · have hle2 := cs.ncard_le_neg_one_le_simple_reflection hw (k := i) (by simp)
        (geometricForm_single_i_dihedralRoot_le_zero (M := M) hij hm (m - q) (by omega) (by omega))
      rw [cs.geometricRepresentation_simple_i_dihedralRoot hij (by omega) (by omega),
        Nat.sub_sub_self hq.le] at hle2
      exact (cs.ncard_le_dihedralRoot_of_sub hij hm hw (p := 0) (q := m - q)
        (by omega) (by omega) ⟨b - a + b + 1, by omega⟩).trans hle2
    · have hle2 := cs.ncard_le_neg_one_le_simple_reflection hw (k := j) (by simp)
        (geometricForm_single_j_dihedralRoot_le_zero (M := M) hij (m - 2 - q) (by omega))
      rw [cs.geometricRepresentation_simple_j_dihedralRoot hij (by omega),
        show m - 2 - (m - 2 - q) = q by omega] at hle2
      exact (cs.ncard_le_dihedralRoot_of_sub hij hm hw (p := 0) (q := m - 2 - q)
        (by omega) (by omega) ⟨b - a - 1 + b + 1, by omega⟩).trans hle2
  · exact cs.ncard_le_dihedralRoot_of_sub hij hm hw hq0 (by omega) ⟨a + b + 1, by omega⟩

/-- Even-order dihedral reduction: when `M i j ≠ 0` is even (`i ≠ j`) and
`w ∈ cs.minRightCosetReps (cs.parabolic {i, j})`, every non-simple positive root
`γ ∈ cs.posSubRoots (cs.parabolic {i, j}) \ {α_i, α_j}` satisfies either
`|S(w, α_i)| ≤ |S(w, γ)|` or `|S(w, s_i(α_j))| ≤ |S(w, γ)|`. -/
theorem ncard_le_neg_one_le_of_even {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) (heven : Even (M i j))
    {w : W} (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) {γ : B →₀ ℝ}
    (hγ : γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)))
    (hγi : γ ≠ Finsupp.single i 1) (hγj : γ ≠ Finsupp.single j 1) :
    ({τ ∈ cs.rootInversions w | M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard ∨
    ({τ ∈ cs.rootInversions w | M.geometricForm τ
        (cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1)) ≤ -1}).ncard ≤
      ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard := by
  set m := M i j; obtain ⟨b, hb⟩ := heven
  obtain ⟨q, hq, rfl⟩ := cs.exists_dihedralRoot_eq_of_mem_posSubRoots hij hm hγ
  have hq0 : 1 ≤ q := Nat.pos_of_ne_zero fun h ↦ hγi (h ▸ dihedralRoot_zero (M := M) i j)
  have hqlast : q + 1 < m := by_contra fun hge ↦
    hγj ((show q = m - 1 by omega) ▸ dihedralRoot_pred (M := M) hij hm)
  rcases Nat.even_or_odd q with ⟨a, ha⟩ | ⟨a, ha⟩
  · left; rw [← dihedralRoot_zero (M := M) i j]
    exact cs.ncard_le_dihedralRoot_of_sub hij hm hw hq0 (by omega) ⟨a + b, by omega⟩
  · right
    rcases eq_or_lt_of_le hq0 with rfl | hqgt1
    · rw [cs.dihedralRoot_one]
    · rw [← cs.dihedralRoot_one]
      exact cs.ncard_le_dihedralRoot_of_sub hij hm hw hqgt1 (by omega) ⟨a + b + 1, by omega⟩

/-- Combined parity reduction on `cs.parabolic {i, j}` (`i ≠ j`, `M i j ≠ 0`). -/
theorem ncard_le_neg_one_le_of_odd_or_even_index {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0)
    {w : W} (hw : w ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set B))) :
    (Odd (M i j) → ∀ γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)) \
        {Finsupp.single i 1, Finsupp.single j 1},
      ({τ ∈ cs.rootInversions w | M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
        ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard) ∧
    (Even (M i j) → ∀ γ ∈ cs.posSubRoots (cs.parabolic ({i, j} : Set B)) \
        {Finsupp.single i 1, Finsupp.single j 1},
      ({τ ∈ cs.rootInversions w | M.geometricForm τ (Finsupp.single i 1) ≤ -1}).ncard ≤
        ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard ∨
      ({τ ∈ cs.rootInversions w | M.geometricForm τ
          (cs.geometricRepresentation (cs.simple i) (Finsupp.single j 1)) ≤ -1}).ncard ≤
        ({τ ∈ cs.rootInversions w | M.geometricForm τ γ ≤ -1}).ncard) :=
  ⟨fun hodd γ hγ ↦ cs.ncard_le_neg_one_le_of_odd hij hodd hw hγ.1
      (fun h ↦ hγ.2 (by simp [h])) (fun h ↦ hγ.2 (by simp [h])),
   fun heven γ hγ ↦ cs.ncard_le_neg_one_le_of_even hij hm heven hw hγ.1
      (fun h ↦ hγ.2 (by simp [h])) (fun h ↦ hγ.2 (by simp [h]))⟩

/-! ### Part 5: Positive-semidefinite dominance chain theorem (`cor:Para`) -/

/-- **Positive-semidefinite dominance chain theorem (`cor:Para`)**: whenever `M.geometricForm` is
positive semidefinite (in particular, for every finite and affine Coxeter system), any two distinct
positive roots `α, β` strictly dominated by a common positive root `γ` are comparable in the
dominance order. -/
theorem dominates_or_dominates_of_posSemidef
    (hpsd : ∀ v : B →₀ ℝ, 0 ≤ M.geometricForm v v) {α β γ : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots)
    (hγ : γ ∈ cs.posGeometricRoots) (hne : α ≠ β)
    (hαγ : cs.StrictDominates α γ) (hβγ : cs.StrictDominates β γ) :
    (cs.StrictDominates α β ∧ cs.StrictDominates β γ) ∨
      (cs.StrictDominates β α ∧ cs.StrictDominates α γ) := by
  have hrad : ∀ u : B →₀ ℝ, M.geometricForm u u = 0 → ∀ x : B →₀ ℝ, M.geometricForm u x = 0 :=
    fun u hu0 x ↦ by_contra fun hne0 ↦ by
      set t : ℝ := -(M.geometricForm x x + 1) / (2 * M.geometricForm u x)
      have h0 := hpsd (x + t • u)
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hu0,
        M.geometricForm_comm x u, smul_eq_mul] at h0
      have : 2 * t * M.geometricForm u x = -(M.geometricForm x x + 1) := by
        simp only [t]; field_simp [hne0]
      linarith
  have hsub_rad : ∀ δ ∈ cs.posGeometricRoots, cs.StrictDominates δ γ →
      ∀ x : B →₀ ℝ, M.geometricForm (δ - γ) x = 0 := fun δ hδ hδγ ↦ hrad (δ - γ) (by
    have h1 := ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hδ hγ).mp hδγ.1).2
    have hnn := hpsd (δ - γ)
    simp only [map_sub, LinearMap.sub_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hδ).1,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hγ).1,
      M.geometricForm_comm γ δ] at hnn ⊢
    linarith)
  have hBαβ : M.geometricForm α β = 1 := by
    have h1 := hsub_rad α hα hαγ α; have h2 := hsub_rad β hβ hβγ α
    rw [map_sub, LinearMap.sub_apply,
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp hα).1,
      M.geometricForm_comm γ α] at h1
    rw [map_sub, LinearMap.sub_apply, M.geometricForm_comm β α, M.geometricForm_comm γ α] at h2
    linarith
  exact ((cs.dominates_or_dominates_iff_one_le_geometricForm
      (cs.mem_posGeometricRoots.mp hα).1 (cs.mem_posGeometricRoots.mp hβ).1).mpr
      (by linarith)).imp (fun h ↦ ⟨⟨h, hne⟩, hβγ⟩) (fun h ↦ ⟨⟨h, hne.symm⟩, hαγ⟩)

end

/-! ### Part 6: Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness on `CoxeterMatrix.infiniteDihedral`: `M_inf` has a nontrivial infinite
Coxeter group and a positive-semidefinite bilinear form `B(v, v) = (v 0 - v 1)^2 ≥ 0`, actively
exercising `domDepth_le_of_isMaxDihedral_infinite` and `dominates_or_dominates_of_posSemidef`. -/
theorem maxDihedralConjugacy_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
    let β₁ : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0) α₁
    let β₂ : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0 * cs.simple 1) α₀
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      (∀ v : Fin 2 →₀ ℝ, 0 ≤ CoxeterMatrix.infiniteDihedral.geometricForm v v) ∧
      cs.domDepth α₀ ≤ cs.domDepth β₁ ∧
      ((cs.StrictDominates α₀ β₁ ∧ cs.StrictDominates β₁ β₂) ∨
        (cs.StrictDominates β₁ α₀ ∧ cs.StrictDominates α₀ β₂)) := by
  intro cs α₀ α₁ β₁ β₂
  have h00 : CoxeterMatrix.infiniteDihedral.geometricForm α₀ α₀ = 1 :=
    CoxeterMatrix.geometricForm_single_self _ 0
  have h11 : CoxeterMatrix.infiniteDihedral.geometricForm α₁ α₁ = 1 :=
    CoxeterMatrix.geometricForm_single_self _ 1
  have h01 : CoxeterMatrix.infiniteDihedral.geometricForm α₀ α₁ = -1 := by
    simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single, CoxeterMatrix.infiniteDihedral_apply]
  have h10 : CoxeterMatrix.infiniteDihedral.geometricForm α₁ α₀ = -1 :=
    (CoxeterMatrix.geometricForm_comm _ α₁ α₀).trans h01
  have hpsd : ∀ v : Fin 2 →₀ ℝ, 0 ≤ CoxeterMatrix.infiniteDihedral.geometricForm v v := fun v ↦ by
    rw [show v = v 0 • α₀ + v 1 • α₁ by ext i; fin_cases i <;> simp [α₀, α₁]]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h00, h11, h01, h10,
      smul_eq_mul]; nlinarith [sq_nonneg (v 0 - v 1)]
  have htop_eq : (⊤ : Subgroup CoxeterMatrix.infiniteDihedral.Group) =
      cs.parabolic ({0, 1} : Set (Fin 2)) := by
    rw [show ({0, 1} : Set (Fin 2)) = Set.univ by ext i; fin_cases i <;> simp, cs.parabolic_univ]
  have hinf : ¬ ((⊤ : Subgroup CoxeterMatrix.infiniteDihedral.Group) :
      Set CoxeterMatrix.infiniteDihedral.Group).Finite := fun h ↦
    have : Finite (⊤ : Subgroup CoxeterMatrix.infiniteDihedral.Group) := h.to_subtype
    CoxeterMatrix.not_finite_infiniteDihedral_group (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)
  have hα₀_can : α₀ ∈ cs.canonicalSimpleRoots (⊤ : Subgroup _) := by
    rw [htop_eq, cs.canonicalSimpleRoots_parabolic]; exact ⟨0, by simp, rfl⟩
  have hα₀_pos := cs.single_mem_posGeometricRoots 0
  have hα₁_pos := cs.single_mem_posGeometricRoots 1
  have hmkpos {w : CoxeterMatrix.infiniteDihedral.Group} {k : Fin 2} {a b : ℝ} (ha : 0 < a)
      (hb : 0 < b) (heq : cs.geometricRepresentation w (Finsupp.single k 1) = a • α₀ + b • α₁) :
      cs.geometricRepresentation w (Finsupp.single k 1) ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff w).mpr
      (cs.single_mem_geometricRoots k), heq ▸ add_pos
        (smul_pos ha (cs.mem_posGeometricRoots.mp hα₀_pos).2)
        (smul_pos hb (cs.mem_posGeometricRoots.mp hα₁_pos).2)⟩
  have hβ₁_eq : β₁ = (2 : ℝ) • α₀ + (1 : ℝ) • α₁ := by
    simp only [β₁, cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
      show Finsupp.single (0 : Fin 2) (1 : ℝ) = α₀ from rfl, h01]; module
  have hβ₁_pos : β₁ ∈ cs.posGeometricRoots := hmkpos (by norm_num) one_pos hβ₁_eq
  have hβ₁_not_can : β₁ ∉ cs.canonicalSimpleRoots (⊤ : Subgroup _) := by
    rw [htop_eq, cs.canonicalSimpleRoots_parabolic]; rintro ⟨k, -, hk⟩
    have h0 := DFunLike.congr_fun (hk.trans hβ₁_eq) 0
    have h1 := DFunLike.congr_fun (hk.trans hβ₁_eq) 1; fin_cases k <;> simp [α₀, α₁] at h0 h1
  have hγ₁_eq : cs.geometricRepresentation (cs.simple 1) α₀ = (1 : ℝ) • α₀ + (2 : ℝ) • α₁ := by
    simp only [cs.geometricRepresentation_simple, CoxeterMatrix.geometricReflection_apply,
      show Finsupp.single (1 : Fin 2) (1 : ℝ) = α₁ from rfl, h10]; module
  have hγ₁_pos := hmkpos one_pos (by norm_num) hγ₁_eq
  have hβ₂_step : cs.geometricRepresentation (cs.simple 0)
      (cs.geometricRepresentation (cs.simple 1) α₀) = β₂ := by simp [β₂, map_mul, mul_apply_eq_comp]
  have hβ₂_eq : β₂ = (3 : ℝ) • α₀ + (2 : ℝ) • α₁ := by
    rw [← hβ₂_step, hγ₁_eq, map_add, map_smul, map_smul, cs.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply_single_self, ← cs.geometricRepresentation_simple]
    change (1 : ℝ) • (-α₀) + (2 : ℝ) • β₁ = (3 : ℝ) • α₀ + (2 : ℝ) • α₁; rw [hβ₁_eq]; module
  have hβ₂_pos : β₂ ∈ cs.posGeometricRoots := hmkpos (by norm_num) (by norm_num) hβ₂_eq
  refine ⟨inferInstance, hpsd, cs.domDepth_le_of_isMaxDihedral_infinite
      (htop_eq ▸ cs.isMaxDihedralReflectionSubgroup_parabolic_pair (by decide)) hinf hα₀_can
      ⟨⟨hβ₁_pos, trivial⟩, hβ₁_not_can⟩,
    cs.dominates_or_dominates_of_posSemidef hpsd hα₀_pos hβ₁_pos hβ₂_pos
      (fun h ↦ hβ₁_not_can (h ▸ hα₀_can))
      ⟨(cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα₀_pos hβ₂_pos).mpr
        ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, by
          rw [hβ₂_eq, map_add, map_smul, map_smul, h00, h01, smul_eq_mul, smul_eq_mul]; norm_num⟩,
        fun h ↦ by have := DFunLike.congr_fun (h.trans hβ₂_eq) 1; simp [α₀, α₁] at this⟩
      ⟨by rw [← hβ₂_step]; exact (cs.dominates_geometricRepresentation_iff (cs.simple 0) α₁ _).mpr
            ((cs.dominates_iff_rootDepth_le_and_one_le_geometricForm hα₁_pos hγ₁_pos).mpr
              ⟨by rw [cs.rootDepth_single]; exact Nat.zero_le _, by
                rw [hγ₁_eq, map_add, map_smul, map_smul, h10, h11, smul_eq_mul, smul_eq_mul]
                norm_num⟩),
        fun h ↦ by have := DFunLike.congr_fun (hβ₁_eq.symm.trans (h.trans hβ₂_eq)) 1
                   simp [α₀, α₁] at this⟩⟩

/-- Non-vacuity witness on `TauCeti.permCoxeterSystem 3` (`A₂ ≅ S₃`): actively exercises
`exists_conj_parabolic_of_isMaxDihedral_finite` and
`domDepth_geometricRepresentation_eq_ncard_le_neg_one` on `Equiv.Perm (Fin 3)`. -/
theorem maxDihedralConjugacy_permThree_witness :
    let cs := TauCeti.permCoxeterSystem 3
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (∃ i j : Fin 2, ∃ v : Equiv.Perm (Fin 3),
        i ≠ j ∧ (CoxeterMatrix.A 2) i j ≠ 0 ∧
        v⁻¹ ∈ cs.minRightCosetReps (cs.parabolic ({i, j} : Set (Fin 2))) ∧
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) =
          (cs.parabolic ({i, j} : Set (Fin 2))).map (MulAut.conj v : _ →* _)) ∧
      cs.domDepth (cs.geometricRepresentation (1 : Equiv.Perm (Fin 3))⁻¹
        (Finsupp.single (0 : Fin 2) 1)) = 0 := by
  intro cs
  have htop_eq : (⊤ : Subgroup (Equiv.Perm (Fin 3))) = cs.parabolic ({0, 1} : Set (Fin 2)) := by
    rw [show ({0, 1} : Set (Fin 2)) = Set.univ by ext i; fin_cases i <;> simp, cs.parabolic_univ]
  obtain ⟨i, j, v, hij, hm, hmin, hconj, -, -⟩ := cs.exists_conj_parabolic_of_isMaxDihedral_finite
    (htop_eq ▸ cs.isMaxDihedralReflectionSubgroup_parabolic_pair (by decide)) (Set.toFinite _)
  have hdep := (cs.domDepth_geometricRepresentation_eq_ncard_le_neg_one (i := 0) (j := 1)
    (by decide) (by decide) (cs.one_mem_minRightCosetReps _)
    ⟨cs.single_mem_posGeometricRoots 0, by
      rw [cs.reflectionOfPosRoot_single]; exact cs.simple_mem_parabolic (by simp)⟩).2
  rw [cs.rootInversions_one] at hdep
  exact ⟨inferInstance, ⟨i, j, v, hij, hm, hmin, hconj⟩, hdep.trans (by simp)⟩

end Witnesses
end CoxeterSystem
