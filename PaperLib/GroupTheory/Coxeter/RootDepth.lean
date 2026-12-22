module

public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import PaperLib.GroupTheory.Coxeter.ReflectionSubgroup
public import PaperLib.GroupTheory.Coxeter.TitsCone

/-!
# Root Depth and Reflection Subgroup Coset Representatives

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with canonical symmetric
bilinear form `M.geometricForm`. Without any finiteness hypothesis on `B` or `W`, this module
develops Dyer's geometric theory of root depth, reflection subgroup root systems, minimal-length
right coset representatives, and Bruhat functoriality:

1. **Root depth and palindromic reflection decompositions**: `CoxeterSystem.rootDepth` measures the
   minimum length of an element `g : W` sending a positive geometric root `β` to a simple root.
   We establish the palindromic length formula
   `cs.length (cs.reflectionOfPosRoot β).1 = 2 * cs.rootDepth β.1 + 1`, the descent-form
   characterization `cs.IsLeftDescent (cs.reflectionOfPosRoot β).1 i ↔
   0 < M.geometricForm (Finsupp.single i 1) β.1`, the trichotomy for
   `cs.rootDepth (cs.geometricRepresentation (cs.simple i) β)`, and the left-weak suffix corollary
   for minimal-length reducing elements.
2. **Reflection subgroup roots, coset representatives, and Bruhat functoriality**: for any
   subgroup `H : Subgroup W`, we define `cs.posSubRoots H`, `cs.subRoots H`,
   `cs.canonicalSimpleRoots H`, and `cs.minRightCosetReps H`. We prove the root-inversion
   characterization of `cs.canonicalSimpleRoots H`, nonpositivity of pairwise bilinear pairings
   between distinct canonical simple roots, unique right-coset decomposition `w = u * v` with
   `(u, v) ∈ H × cs.minRightCosetReps H`, identification of relative root inversions with subgroup
   inversions, Bruhat-graph functoriality on right cosets, and Bruhat-order preservation
   `u₁ ≤_H u₂ → u₁ * v ≤ u₂ * v`.
3. **Non-vacuity witnesses**: explicit witnesses on `CoxeterMatrix.infiniteDihedral` exhibiting a
   positive root of depth `1` and nontrivial membership/non-membership in
   `CoxeterSystem.minRightCosetReps`.

## Main declarations

* `CoxeterSystem.rootDepth`, `CoxeterSystem.rootDepth_single`,
  `CoxeterSystem.rootDepth_eq_zero_iff`, `CoxeterSystem.exists_length_eq_rootDepth`,
  `CoxeterSystem.isReduced_palindrome_of_isReflection_of_isReduced`,
  `CoxeterSystem.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one`,
  `CoxeterSystem.reflectionOfPosRoot_eq_inv_mul_simple_mul_of_rootDepth`,
  `CoxeterSystem.isLeftDescent_reflectionOfPosRoot_iff`,
  `CoxeterSystem.length_conj_reflectionOfPosRoot_of_pos`,
  `CoxeterSystem.rootDepth_simple_action_of_pos`,
  `CoxeterSystem.rootDepth_simple_action_of_zero`,
  `CoxeterSystem.rootDepth_simple_action_of_neg`,
  `CoxeterSystem.length_conj_reflectionOfPosRoot_of_zero`,
  `CoxeterSystem.length_conj_reflectionOfPosRoot_of_neg`,
  `CoxeterSystem.mem_rootInversions_and_length_conj_of_leftWeakLE`.
* `CoxeterSystem.posSubRoots`, `CoxeterSystem.subRoots`, `CoxeterSystem.canonicalSimpleRoots`,
  `CoxeterSystem.minRightCosetReps`,
  `CoxeterSystem.mem_canonicalSimpleRoots_iff_rootInversions_inter`,
  `CoxeterSystem.geometricForm_le_zero_of_mem_canonicalSimpleRoots`,
  `CoxeterSystem.mem_minRightCosetReps_iff_forall_canonicalGenerators`,
  `CoxeterSystem.subLeftInversions_mul_mem_minRightCosetReps`,
  `CoxeterSystem.subLeftInversions_eq_image_reflectionSubgroupSystem`,
  `CoxeterSystem.rootInversions_mul_inter_posSubRoots`,
  `CoxeterSystem.length_mul_lt_iff_reflectionSubgroupSystem`,
  `CoxeterSystem.existsUnique_mul_mem_minRightCosetReps`,
  `CoxeterSystem.bruhatLE_mul_of_reflectionSubgroupSystem`,
  `CoxeterSystem.bruhatLT_mul_of_reflectionSubgroupSystem`.
* `CoxeterSystem.rootDepth_and_minRightCosetReps_infiniteDihedral_witness`.

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CoxeterSystem

/-! ### Part 1: Root depth and palindromic reflection decompositions -/

section RootDepth

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The depth of a vector `β : B →₀ ℝ` relative to `cs`: the minimal Coxeter length of an element
`g : W` sending `β` to a simple root `Finsupp.single i 1`. For positive geometric roots this agrees
with Dyer's root depth statistic (assigning depth `0` to simple roots). -/
noncomputable def rootDepth (β : B →₀ ℝ) : ℕ :=
  sInf {n : ℕ | ∃ (g : W) (i : B), cs.length g = n ∧
    cs.geometricRepresentation g β = Finsupp.single i 1}

/-- Definitional unfolding of `CoxeterSystem.rootDepth`. -/
theorem rootDepth_def (β : B →₀ ℝ) :
    cs.rootDepth β = sInf {n : ℕ | ∃ (g : W) (i : B), cs.length g = n ∧
      cs.geometricRepresentation g β = Finsupp.single i 1} := (rfl)

/-- Every simple root has root depth `0`. -/
@[simp, grind =]
theorem rootDepth_single (i : B) : cs.rootDepth (Finsupp.single i 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨1, i, cs.length_one, by simp⟩

/-- Every positive geometric root admits an element `g : W` of length `cs.rootDepth β` carrying `β`
to a simple root. -/
theorem exists_length_eq_rootDepth {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    ∃ (g : W) (i : B), cs.length g = cs.rootDepth β ∧
      cs.geometricRepresentation g β = Finsupp.single i 1 := by
  obtain ⟨w, i, hw⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp hβ).1
  have hne : {n : ℕ | ∃ (g : W) (i : B), cs.length g = n ∧
      cs.geometricRepresentation g β = Finsupp.single i 1}.Nonempty :=
    ⟨cs.length w⁻¹, w⁻¹, i, rfl, by rw [← hw, Representation.inv_self_apply]⟩
  exact Nat.sInf_mem hne

/-- A positive geometric root has depth `0` if and only if it is a simple root. -/
theorem rootDepth_eq_zero_iff {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) :
    cs.rootDepth β = 0 ↔ ∃ i : B, β = Finsupp.single i 1 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ cs.rootDepth_single i⟩
  obtain ⟨g, i, hglen, hg⟩ := cs.exists_length_eq_rootDepth hβ
  rw [h0, cs.length_eq_zero_iff] at hglen
  subst hglen
  simp only [map_one, one_apply_eq_self] at hg
  exact ⟨i, hg⟩

/-- **Palindromic reduced-word decomposition for reflections** (Springer; Dyer;
 ): for every reflection `t` and every reduced word `ω` for `t`, there
exists `k: ℕ` with `k < ω.length` such that `cs.length t = 2 * k + 1`, `ω.length = 2 * k + 1`,
and the palindromic word `ω.take k ++ [ω[k]] ++ (ω.take k).reverse` is a reduced word for `t`. -/
theorem isReduced_palindrome_of_isReflection_of_isReduced {t : W} (ht : cs.IsReflection t)
    {ω : List B} (hred : cs.IsReduced ω) (hprod : cs.wordProd ω = t) :
    ∃ (k : ℕ) (hk : k < ω.length),
      cs.length t = 2 * k + 1 ∧ ω.length = 2 * k + 1 ∧
        cs.IsReduced (ω.take k ++ [ω[k]] ++ (ω.take k).reverse) ∧
        cs.wordProd (ω.take k ++ [ω[k]] ++ (ω.take k).reverse) = t := by
  have ht_len_eq : cs.length t = ω.length := by rw [← hprod, hred.eq]
  obtain ⟨μ, j, hμred, hμprod⟩ := ht.exists_isReduced_palindrome
  have ht_odd : cs.length t = 2 * μ.length + 1 := by
    rw [← hμprod, hμred.eq]; simp; omega
  set k := μ.length
  have hωlen : ω.length = 2 * k + 1 := by omega
  have hk : k < ω.length := by omega
  have htake_red : cs.IsReduced (ω.take (k + 1)) := hred.take (k + 1)
  set x := cs.wordProd (ω.take (k + 1))
  have hx_len : cs.length x = k + 1 := by
    rw [htake_red.eq, List.length_take]; omega
  have htx_lt : cs.length (t * x) < cs.length x := by
    have hsplit : t = x * cs.wordProd (ω.drop (k + 1)) := by
      rw [← hprod, ← cs.wordProd_append, List.take_append_drop]
    have htx : t * x = (cs.wordProd (ω.drop (k + 1)))⁻¹ := by
      have hinv : t⁻¹ = t := ht.inv
      calc
        t * x = t⁻¹ * x := by rw [hinv]
        _ = (cs.wordProd (ω.drop (k + 1)))⁻¹ * x⁻¹ * x := by rw [hsplit, mul_inv_rev]
        _ = (cs.wordProd (ω.drop (k + 1)))⁻¹ := by group
    have hdrop_le : cs.length (t * x) ≤ (ω.drop (k + 1)).length := by
      rw [htx, cs.length_inv]
      exact cs.length_wordProd_le _
    have hdrop_len : (ω.drop (k + 1)).length = k := by
      rw [List.length_drop]; omega
    omega
  obtain ⟨i, hi, heq⟩ := cs.strongExchange (ω := ω.take (k + 1)) ⟨ht, htx_lt⟩
  have hi_le_k : i ≤ k := by
    rw [List.length_take] at hi
    omega
  have hi_len : i < ω.length := by omega
  set p := ω.take i
  have hp_eq : (ω.take (k + 1)).take i = p := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hget : (ω.take (k + 1))[i] = ω[i] := List.getElem_take
  have hti : t = cs.wordProd (p ++ [ω[i]] ++ p.reverse) := by
    have h1 : t = cs.wordProd ((ω.take (k + 1)).take i) * cs.simple ((ω.take (k + 1))[i]) *
        (cs.wordProd ((ω.take (k + 1)).take i))⁻¹ := by
      have hmul := congrArg (· * (cs.wordProd ((ω.take (k + 1)).drop (i + 1)))⁻¹) heq
      have hsplit2 : cs.wordProd (ω.take (k + 1)) =
          cs.wordProd ((ω.take (k + 1)).take i) *
          cs.simple ((ω.take (k + 1))[i]) *
          cs.wordProd ((ω.take (k + 1)).drop (i + 1)) := by
        have hlist : ω.take (k + 1) =
            (ω.take (k + 1)).take i ++
              ((ω.take (k + 1))[i] :: (ω.take (k + 1)).drop (i + 1)) := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
        conv_lhs => rw [hlist]
        rw [cs.wordProd_append, cs.wordProd_cons, mul_assoc]
      have herase : cs.wordProd ((ω.take (k + 1)).eraseIdx i) =
          cs.wordProd ((ω.take (k + 1)).take i) *
            cs.wordProd ((ω.take (k + 1)).drop (i + 1)) := by
        rw [List.eraseIdx_eq_take_drop_succ, cs.wordProd_append]
      rw [hsplit2, herase] at hmul
      have hmul' : t * (cs.wordProd ((ω.take (k + 1)).take i) *
          cs.simple ((ω.take (k + 1))[i])) =
          cs.wordProd ((ω.take (k + 1)).take i) := by
        simpa [mul_assoc] using hmul
      calc
        t = t * (cs.wordProd ((ω.take (k + 1)).take i) *
              cs.simple ((ω.take (k + 1))[i])) *
            (cs.simple ((ω.take (k + 1))[i]) *
              (cs.wordProd ((ω.take (k + 1)).take i))⁻¹) := by
          simp [mul_assoc]
        _ = cs.wordProd ((ω.take (k + 1)).take i) *
            cs.simple ((ω.take (k + 1))[i]) *
            (cs.wordProd ((ω.take (k + 1)).take i))⁻¹ := by
          rw [hmul']; simp [mul_assoc]
    rw [h1, hp_eq, hget, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton,
      cs.wordProd_reverse]
  have hle_i : 2 * k + 1 ≤ 2 * i + 1 := by
    have hlen_le := cs.length_wordProd_le (p ++ [ω[i]] ++ p.reverse)
    rw [← hti, ht_odd] at hlen_le
    have hplen : p.length = i := by rw [List.length_take]; omega
    simp only [List.length_append, List.length_singleton, List.length_reverse, hplen] at hlen_le
    omega
  have hik : i = k := by omega
  have hpal_prod : cs.wordProd (ω.take k ++ [ω[k]] ++ (ω.take k).reverse) = t := by
    simpa [p, hik] using hti.symm
  have hpal_red : cs.IsReduced (ω.take k ++ [ω[k]] ++ (ω.take k).reverse) := by
    change cs.length (cs.wordProd (ω.take k ++ [ω[k]] ++ (ω.take k).reverse)) =
      (ω.take k ++ [ω[k]] ++ (ω.take k).reverse).length
    rw [hpal_prod, ht_odd]
    have htk : (ω.take k).length = k := by rw [List.length_take]; omega
    simp [htk]; omega
  exact ⟨k, hk, ht_odd, hωlen, hpal_red, hpal_prod⟩

/-- The reflection associated to a positive root `β` has Coxeter length `2 * cs.rootDepth β + 1`. -/
theorem length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one (β : cs.posGeometricRoots) :
    cs.length (cs.reflectionOfPosRoot β).val = 2 * cs.rootDepth β.val + 1 := by
  set t := (cs.reflectionOfPosRoot β).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).property
  obtain ⟨μ, j, hω, hprod⟩ := ht.exists_isReduced_palindrome
  set u := cs.wordProd μ
  have hred_prefix : cs.IsReduced (μ ++ [j]) := by
    have htake := hω.take (μ ++ [j]).length
    rwa [List.take_left] at htake
  have hred_μ : cs.IsReduced μ := by
    have htake := hred_prefix.take μ.length
    rwa [List.take_left] at htake
  have hu_len : cs.length u = μ.length := hred_μ.eq
  have hnotR : ¬ cs.IsRightDescent u j := by
    rw [cs.not_isRightDescent_iff]
    have h1 := hred_prefix.eq
    rw [cs.wordProd_append, cs.wordProd_singleton, List.length_append, List.length_singleton] at h1
    rw [h1, hu_len]
  have hpos_uj : cs.geometricRepresentation u (Finsupp.single j 1) ∈ cs.posGeometricRoots :=
    (cs.geometricRepresentation_single_mem_posGeometricRoots_iff u j).mpr hnotR
  have ht_eq_u : t = u * cs.simple j * u⁻¹ := by
    rw [← hprod, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_reverse]
  have hβ_eq : β.val = cs.geometricRepresentation u (Finsupp.single j 1) := by
    have href : (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation u (Finsupp.single j 1),
        hpos_uj⟩).val = t := (cs.reflectionOfPosRoot_coe_of_eq rfl).trans ht_eq_u.symm
    exact (congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext href))).symm
  have hdep_le : cs.rootDepth β.val ≤ μ.length := by
    rw [rootDepth_def]
    refine Nat.sInf_le ⟨u⁻¹, j, by rw [cs.length_inv, hu_len], ?_⟩
    rw [hβ_eq, Representation.inv_self_apply]
  have ht_len : cs.length t = 2 * μ.length + 1 := by
    rw [← hprod, hω.eq]; simp; omega
  obtain ⟨g, i, hglen, hg⟩ := cs.exists_length_eq_rootDepth β.property
  have hβ_g : cs.geometricRepresentation g⁻¹ (Finsupp.single i 1) = β.val := by
    rw [← hg, Representation.inv_self_apply]
  have ht_g : t = g⁻¹ * cs.simple i * g := by
    simpa using cs.reflectionOfPosRoot_coe_of_eq (β := β) hβ_g
  have ht_le : cs.length t ≤ 2 * cs.rootDepth β.val + 1 := by
    calc
      cs.length t = cs.length (g⁻¹ * cs.simple i * g) := congrArg cs.length ht_g
      _ ≤ cs.length (g⁻¹ * cs.simple i) + cs.length g := cs.length_mul_le _ _
      _ ≤ cs.length g⁻¹ + cs.length (cs.simple i) + cs.length g :=
            Nat.add_le_add_right (cs.length_mul_le _ _) _
      _ = 2 * cs.rootDepth β.val + 1 := by rw [cs.length_inv, cs.length_simple, hglen]; omega
  omega

/-- If `g : W` has length `cs.rootDepth β` and maps the positive root `β` to a simple root `α_i`,
then `s_β = g⁻¹ * s_i * g` is a reduced product of length `cs.length g⁻¹ + 1 + cs.length g`. -/
theorem reflectionOfPosRoot_eq_inv_mul_simple_mul_of_rootDepth (β : cs.posGeometricRoots)
    {g : W} {i : B} (hglen : cs.length g = cs.rootDepth β.val)
    (hg : cs.geometricRepresentation g β.val = Finsupp.single i 1) :
    (cs.reflectionOfPosRoot β).val = g⁻¹ * cs.simple i * g ∧
      cs.length (g⁻¹ * cs.simple i * g) = cs.length g⁻¹ + 1 + cs.length g := by
  have hβ_g : cs.geometricRepresentation g⁻¹ (Finsupp.single i 1) = β.val := by
    rw [← hg, Representation.inv_self_apply]
  have ht : (cs.reflectionOfPosRoot β).val = g⁻¹ * cs.simple i * g := by
    simpa using cs.reflectionOfPosRoot_coe_of_eq (β := β) hβ_g
  refine ⟨ht, ?_⟩
  rw [← ht, cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one β, cs.length_inv, hglen]
  omega

/-- For a non-simple positive root `β ≠ α_i`, `i` is a left descent of the reflection `s_β` if and
only if `M.geometricForm (Finsupp.single i 1) β > 0`. -/
theorem isLeftDescent_reflectionOfPosRoot_iff (β : cs.posGeometricRoots) {i : B}
    (hne : β.val ≠ Finsupp.single i 1) :
    cs.IsLeftDescent (cs.reflectionOfPosRoot β).val i ↔
      0 < M.geometricForm (Finsupp.single i 1) β.val := by
  set t := (cs.reflectionOfPosRoot β).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).property
  have hβmem := cs.mem_posGeometricRoots.mp β.property
  have hsi_pos : (0 : B →₀ ℝ) < Finsupp.single i 1 :=
    (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
  have hLR : cs.IsLeftDescent t i ↔ cs.IsRightDescent t i := by
    rw [← cs.isRightDescent_inv_iff, ht.inv]
  rw [hLR, ← cs.geometricRepresentation_single_neg_iff]
  have hact : cs.geometricRepresentation t (Finsupp.single i 1) =
      Finsupp.single i 1 - (2 * M.geometricForm β.val (Finsupp.single i 1)) • β.val :=
    cs.geometricRepresentation_reflectionOfPosRoot_apply β (Finsupp.single i 1)
  have hroot : cs.geometricRepresentation t (Finsupp.single i 1) ∈ cs.geometricRoots :=
    (cs.geometricRepresentation_apply_mem_geometricRoots_iff t).mpr (cs.single_mem_geometricRoots i)
  have hform_comm : M.geometricForm β.val (Finsupp.single i 1) =
      M.geometricForm (Finsupp.single i 1) β.val := M.geometricForm_comm _ _
  have hsupp_other : ∃ j : B, j ≠ i ∧ 0 < β.val j := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : B, j ≠ i → β.val j = 0 := fun j hj ↦
      le_antisymm (hno j hj) (hβmem.2.le j)
    rcases cs.eq_single_or_eq_neg_single_of_mem_geometricRoots hβmem.1 hzero with h1 | h2
    · exact hne h1
    · have hlt : β.val < 0 := h2 ▸ neg_lt_zero.mpr hsi_pos
      exact lt_asymm hβmem.2 hlt
  obtain ⟨j₀, hj₀_ne, hj₀_pos⟩ := hsupp_other
  have hcoord : (cs.geometricRepresentation t (Finsupp.single i 1)) j₀ =
      -(2 * M.geometricForm (Finsupp.single i 1) β.val) * β.val j₀ := by
    rw [hact, sub_apply, smul_apply, smul_eq_mul, hform_comm,
      Finsupp.single_eq_of_ne hj₀_ne, zero_sub, neg_mul]
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hle : (cs.geometricRepresentation t (Finsupp.single i 1)) j₀ ≤ 0 := hneg.le j₀
    rw [hcoord] at hle
    have hnn : 0 ≤ M.geometricForm (Finsupp.single i 1) β.val := by nlinarith
    rcases eq_or_lt_of_le hnn with h0 | hgt
    · exfalso
      rw [hform_comm, ← h0, mul_zero, zero_smul, sub_zero] at hact
      rw [hact] at hneg
      exact lt_asymm hsi_pos hneg
    · exact hgt
  · refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_left fun hvpos ↦ ?_
    have hnn : 0 ≤ (cs.geometricRepresentation t (Finsupp.single i 1)) j₀ := hvpos.le j₀
    rw [hcoord] at hnn
    nlinarith

/-- Conjugation of `s_β` by `s_i` corresponds to reflecting `β` by `s_i`, for `β ≠ α_i`. -/
private lemma reflectionOfPosRoot_simple_action (β : cs.posGeometricRoots) {i : B}
    (hne : β.val ≠ Finsupp.single i 1) :
    let hpos : cs.geometricRepresentation (cs.simple i) β.val ∈ cs.posGeometricRoots := by
      rw [cs.geometricRepresentation_simple]
      exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨β.property, hne⟩).1
    (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation (cs.simple i) β.val, hpos⟩).val =
      cs.simple i * (cs.reflectionOfPosRoot β).val * cs.simple i := by
  intro hpos
  obtain ⟨u, j, huj⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp β.property).1
  have horb : cs.geometricRepresentation (cs.simple i * u) (Finsupp.single j 1) =
      cs.geometricRepresentation (cs.simple i) β.val := by
    rw [map_mul, mul_apply_eq_comp, huj]
  rw [cs.reflectionOfPosRoot_coe_of_eq horb, cs.reflectionOfPosRoot_coe_of_eq huj, mul_inv_rev,
    cs.inv_simple]
  group

/-- Length trichotomy for conjugating a non-simple reflection `s_β` by a simple reflection `s_i`:
the length drops by `2` when `B(α_i, β) > 0`, stays unchanged when `B(α_i, β) = 0`, and increases
by `2` when `B(α_i, β) < 0`. -/
theorem length_conj_reflectionOfPosRoot_of_pos (β : cs.posGeometricRoots) {i : B}
    (hne : β.val ≠ Finsupp.single i 1) (hform : 0 < M.geometricForm (Finsupp.single i 1) β.val) :
    cs.length (cs.simple i * (cs.reflectionOfPosRoot β).val * cs.simple i) + 2 =
      cs.length (cs.reflectionOfPosRoot β).val := by
  set t := (cs.reflectionOfPosRoot β).val
  have ht : cs.IsReflection t := (cs.reflectionOfPosRoot β).property
  have hiL : cs.IsLeftDescent t i := (cs.isLeftDescent_reflectionOfPosRoot_iff β hne).mpr hform
  have hiR : cs.IsRightDescent t i := by rwa [← cs.isRightDescent_inv_iff, ht.inv] at hiL
  have hL : cs.length (cs.simple i * t) + 1 = cs.length t := cs.isLeftDescent_iff.mp hiL
  have hR : cs.length (t * cs.simple i) + 1 = cs.length t := cs.isRightDescent_iff.mp hiR
  rcases cs.length_mul_simple (cs.simple i * t) i with heq | hdrop
  · exfalso
    have hcomm : cs.simple i * t = t * cs.simple i :=
      cs.simple_mul_eq_mul_simple_of_length_eq (by omega) (by omega)
    have hconj : cs.simple i * t * cs.simple i = t := by
      rw [hcomm, cs.simple_mul_simple_cancel_right]
    have hpos : cs.geometricRepresentation (cs.simple i) β.val ∈ cs.posGeometricRoots := by
      rw [cs.geometricRepresentation_simple]
      exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨β.property, hne⟩).1
    have hfix : cs.geometricRepresentation (cs.simple i) β.val = β.val := by
      have href : (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation (cs.simple i) β.val,
          hpos⟩).val = (cs.reflectionOfPosRoot β).val :=
        (reflectionOfPosRoot_simple_action cs β hne).trans hconj
      exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext href))
    rw [cs.geometricRepresentation_simple, M.geometricReflection_apply] at hfix
    have h0 : 2 * M.geometricForm (Finsupp.single i 1) β.val = 0 :=
      (smul_eq_zero.mp (sub_eq_self.mp hfix)).resolve_right
        (Finsupp.single_ne_zero.mpr one_ne_zero)
    linarith
  · omega

/-- If `β ∈ cs.posGeometricRoots`, `β ≠ α_i`, and `M.geometricForm (Finsupp.single i 1) β > 0`,
then applying `cs.simple i` decreases `cs.rootDepth` by `1`. -/
theorem rootDepth_simple_action_of_pos {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) {i : B}
    (hne : β ≠ Finsupp.single i 1) (hform : 0 < M.geometricForm (Finsupp.single i 1) β) :
    cs.rootDepth (cs.geometricRepresentation (cs.simple i) β) + 1 = cs.rootDepth β := by
  have hpos : cs.geometricRepresentation (cs.simple i) β ∈ cs.posGeometricRoots := by
    rw [cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩).1
  have hlen := cs.length_conj_reflectionOfPosRoot_of_pos ⟨β, hβ⟩ hne hform
  rw [← reflectionOfPosRoot_simple_action cs ⟨β, hβ⟩ hne,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one ⟨_, hpos⟩,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one ⟨β, hβ⟩] at hlen
  dsimp only at hlen
  omega

/-- If `β ∈ cs.posGeometricRoots` and `M.geometricForm (Finsupp.single i 1) β = 0`, then
`cs.simple i` fixes `β` and hence preserves `cs.rootDepth β`. -/
theorem rootDepth_simple_action_of_zero {β : B →₀ ℝ} {i : B}
    (hform : M.geometricForm (Finsupp.single i 1) β = 0) :
    cs.rootDepth (cs.geometricRepresentation (cs.simple i) β) = cs.rootDepth β := by
  rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_of_eq_zero hform]

/-- If `β ∈ cs.posGeometricRoots`, `β ≠ α_i`, and `M.geometricForm (Finsupp.single i 1) β < 0`,
then applying `cs.simple i` increases `cs.rootDepth` by `1`. -/
theorem rootDepth_simple_action_of_neg {β : B →₀ ℝ} (hβ : β ∈ cs.posGeometricRoots) {i : B}
    (hne : β ≠ Finsupp.single i 1) (hform : M.geometricForm (Finsupp.single i 1) β < 0) :
    cs.rootDepth (cs.geometricRepresentation (cs.simple i) β) = cs.rootDepth β + 1 := by
  have hmaps := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne⟩
  set β' := cs.geometricRepresentation (cs.simple i) β
  have hβ'pos : β' ∈ cs.posGeometricRoots := by
    simpa [β', cs.geometricRepresentation_simple] using hmaps.1
  have hβ'ne : β' ≠ Finsupp.single i 1 := by
    simpa [β', cs.geometricRepresentation_simple] using hmaps.2
  have hform' : 0 < M.geometricForm (Finsupp.single i 1) β' := by
    have horth := cs.geometricForm_geometricRepresentation (cs.simple i) (Finsupp.single i 1) β
    rw [cs.geometricRepresentation_simple, M.geometricReflection_apply_single_self, map_neg,
      LinearMap.neg_apply, ← cs.geometricRepresentation_simple] at horth
    linarith
  have hdrop := cs.rootDepth_simple_action_of_pos hβ'pos hβ'ne hform'
  have hinv : cs.geometricRepresentation (cs.simple i) β' = β := by
    dsimp only [β']
    rw [← mul_apply_eq_comp, ← map_mul, cs.simple_mul_simple_self, map_one, one_apply_eq_self]
  rw [hinv] at hdrop
  exact hdrop.symm

/-- Length trichotomy for conjugating `s_β` by `s_i` when `B(α_i, β) = 0`. -/
theorem length_conj_reflectionOfPosRoot_of_zero (β : cs.posGeometricRoots) {i : B}
    (hne : β.val ≠ Finsupp.single i 1) (hform : M.geometricForm (Finsupp.single i 1) β.val = 0) :
    cs.length (cs.simple i * (cs.reflectionOfPosRoot β).val * cs.simple i) =
      cs.length (cs.reflectionOfPosRoot β).val := by
  have hpos : cs.geometricRepresentation (cs.simple i) β.val ∈ cs.posGeometricRoots := by
    rw [cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨β.property, hne⟩).1
  rw [← reflectionOfPosRoot_simple_action cs β hne,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one,
    cs.rootDepth_simple_action_of_zero hform]

/-- Length trichotomy for conjugating `s_β` by `s_i` when `B(α_i, β) < 0`. -/
theorem length_conj_reflectionOfPosRoot_of_neg (β : cs.posGeometricRoots) {i : B}
    (hne : β.val ≠ Finsupp.single i 1) (hform : M.geometricForm (Finsupp.single i 1) β.val < 0) :
    cs.length (cs.simple i * (cs.reflectionOfPosRoot β).val * cs.simple i) =
      cs.length (cs.reflectionOfPosRoot β).val + 2 := by
  have hpos : cs.geometricRepresentation (cs.simple i) β.val ∈ cs.posGeometricRoots := by
    rw [cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨β.property, hne⟩).1
  rw [← reflectionOfPosRoot_simple_action cs β hne,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one,
    cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one,
    cs.rootDepth_simple_action_of_neg β.property hne hform]
  omega

/-- Suffix-reduction corollary of the palindromic reflection decomposition (`cor:Palind`): if `g`
reduces `β ∈ cs.posGeometricRoots` to a simple root `α_r` with minimal length `cs.rootDepth β`, and
`b <_L cs.simple s * b ≤_L g`, then `b(β)` is a positive geometric root,
`α_s ∈ cs.rootInversions s_{b(β)}`, and `ℓ(s_s * s_{b(β)} * s_s) + 2 = ℓ(s_{b(β)})`. -/
theorem mem_rootInversions_and_length_conj_of_leftWeakLE {β : B →₀ ℝ}
    (hβ : β ∈ cs.posGeometricRoots) {g b : W} {r s : B}
    (hg : cs.geometricRepresentation g β = Finsupp.single r 1)
    (hglen : cs.length g = cs.rootDepth β)
    (hbg : cs.LeftWeakLE (cs.simple s * b) g)
    (hsb : cs.length b < cs.length (cs.simple s * b)) :
    ∃ hpos : cs.geometricRepresentation b β ∈ cs.posGeometricRoots,
      Finsupp.single s 1 ∈
          cs.rootInversions (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val ∧
        cs.length (cs.simple s *
          (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val * cs.simple s) + 2 =
          cs.length (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val := by
  set a := g * (cs.simple s * b)⁻¹
  have hg_eq : g = a * cs.simple s * b := by simp [a, mul_assoc]
  have hsb_len : cs.length (cs.simple s * b) = cs.length b + 1 := by
    rcases cs.length_simple_mul b s with h | h <;> omega
  have hlen_g : cs.length a + 1 + cs.length b = cs.length g := by
    have hlw : cs.length a + cs.length (cs.simple s * b) = cs.length g := cs.leftWeakLE_iff.mp hbg
    omega
  have hbβ_eq : cs.geometricRepresentation b β =
      cs.geometricRepresentation (cs.simple s * a⁻¹) (Finsupp.single r 1) := by
    rw [← hg, hg_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, map_mul,
      mul_apply_eq_comp, Representation.inv_self_apply, ← mul_apply_eq_comp, ← map_mul,
      cs.simple_mul_simple_self, map_one, one_apply_eq_self]
  have hpal := (cs.reflectionOfPosRoot_eq_inv_mul_simple_mul_of_rootDepth ⟨β, hβ⟩ hglen hg).2
  have hg_inv_eq : g⁻¹ = b⁻¹ * cs.simple s * a⁻¹ := by
    rw [hg_eq, mul_inv_rev, mul_inv_rev, cs.inv_simple, mul_assoc]
  have hlen_as : cs.length (cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s)) =
      cs.length a + 1 + cs.length a + 2 := by
    have hupper : cs.length (cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s)) ≤
        cs.length a + 1 + cs.length a + 2 := by
      have h1 := cs.length_mul_le (cs.simple s * a⁻¹ * cs.simple r) (a * cs.simple s)
      have h2 := cs.length_mul_le (cs.simple s * a⁻¹) (cs.simple r)
      have h3 := cs.length_mul_le (cs.simple s) a⁻¹
      have h4 := cs.length_mul_le a (cs.simple s)
      rw [cs.length_simple] at h2 h4
      rw [cs.length_inv, cs.length_simple] at h3
      omega
    have hlower : cs.length (g⁻¹ * cs.simple r * g) ≤
        cs.length b⁻¹ + cs.length (cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s)) +
          cs.length b := by
      have heq : g⁻¹ * cs.simple r * g =
          b⁻¹ * (cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s)) * b := by
        rw [hg_inv_eq, hg_eq]; group
      rw [heq]
      exact (cs.length_mul_le _ _).trans (Nat.add_le_add_right (cs.length_mul_le _ _) _)
    rw [hpal, cs.length_inv, cs.length_inv] at hlower
    omega
  have hnotR_sa : ¬ cs.IsRightDescent (cs.simple s * a⁻¹) r := by
    intro hR
    have hlen_sar : cs.length (cs.simple s * a⁻¹ * cs.simple r) + 1 =
        cs.length (cs.simple s * a⁻¹) := cs.isRightDescent_iff.mp hR
    have h1 := cs.length_mul_le (cs.simple s) a⁻¹
    have h2 := cs.length_mul_le (cs.simple s * a⁻¹ * cs.simple r) (a * cs.simple s)
    have h3 := cs.length_mul_le a (cs.simple s)
    rw [cs.length_inv, cs.length_simple] at h1
    rw [cs.length_simple] at h3
    omega
  have hpos : cs.geometricRepresentation b β ∈ cs.posGeometricRoots := by
    rw [hbβ_eq]
    exact (cs.geometricRepresentation_single_mem_posGeometricRoots_iff _ r).mpr hnotR_sa
  have hrefl : (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val =
      cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s) := by
    have hinv : (cs.simple s * a⁻¹)⁻¹ = a * cs.simple s := by
      rw [mul_inv_rev, inv_inv, cs.inv_simple]
    rw [cs.reflectionOfPosRoot_coe_of_eq hbβ_eq.symm, hinv]
  have hconj_eq : cs.simple s *
      (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val * cs.simple s =
      a⁻¹ * cs.simple r * a := by
    rw [hrefl]
    calc
      cs.simple s * (cs.simple s * a⁻¹ * cs.simple r * (a * cs.simple s)) * cs.simple s
          = (cs.simple s * cs.simple s) * (a⁻¹ * cs.simple r * a) *
              (cs.simple s * cs.simple s) := by group
      _ = a⁻¹ * cs.simple r * a := by rw [cs.simple_mul_simple_self, one_mul, mul_one]
  have hconj_le : cs.length (a⁻¹ * cs.simple r * a) ≤ 2 * cs.length a + 1 := by
    have h1 := cs.length_mul_le (a⁻¹ * cs.simple r) a
    have h2 := cs.length_mul_le a⁻¹ (cs.simple r)
    rw [cs.length_inv, cs.length_simple] at h2
    omega
  have hconj_ge : cs.length (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val ≤
      cs.length (a⁻¹ * cs.simple r * a) + 2 := by
    have heq : (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val =
        cs.simple s * (a⁻¹ * cs.simple r * a) * cs.simple s := by
      rw [hrefl]; group
    rw [heq]
    have h1 := cs.length_mul_le (cs.simple s * (a⁻¹ * cs.simple r * a)) (cs.simple s)
    have h2 := cs.length_mul_le (cs.simple s) (a⁻¹ * cs.simple r * a)
    rw [cs.length_simple] at h1 h2
    omega
  have hlen_drop : cs.length (cs.simple s *
      (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val * cs.simple s) + 2 =
      cs.length (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val := by
    rw [hrefl, hlen_as] at hconj_ge
    rw [hconj_eq, hrefl, hlen_as]
    omega
  have hiL : cs.IsLeftDescent
      (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val s := by
    set t := (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val
    rcases cs.length_simple_mul t s with hinc | hdec
    · have hle := cs.length_mul_le (cs.simple s * t) (cs.simple s)
      rw [cs.length_simple] at hle
      have htri := cs.length_mul_le (cs.simple s * t * cs.simple s) (cs.simple s)
      rw [cs.simple_mul_simple_cancel_right, cs.length_simple] at htri
      omega
    · exact cs.isLeftDescent_iff.mpr hdec
  have hmem_inv : Finsupp.single s 1 ∈
      cs.rootInversions (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation b β, hpos⟩).val := by
    rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff _
      ⟨Finsupp.single s 1, cs.single_mem_posGeometricRoots s⟩, cs.reflectionOfPosRoot_single,
      cs.mem_leftInversions, cs.isLeftInversion_simple_iff_isLeftDescent]
    exact hiL
  exact ⟨hpos, hmem_inv, hlen_drop⟩

end RootDepth

/-! ### Part 2: Reflection subgroup roots, coset representatives, and Bruhat functoriality -/

section ReflectionSubgroupRoots

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set of positive geometric roots of `cs` whose associated reflections belong to `H`. -/
def posSubRoots (H : Subgroup W) : Set (B →₀ ℝ) :=
  {β | ∃ h : β ∈ cs.posGeometricRoots, (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ H}

/-- Definitional unfolding of `CoxeterSystem.posSubRoots`. -/
theorem posSubRoots_def (H : Subgroup W) :
    cs.posSubRoots H =
      {β | ∃ h : β ∈ cs.posGeometricRoots, (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ H} := (rfl)

@[simp, grind =]
theorem mem_posSubRoots {H : Subgroup W} {β : B →₀ ℝ} :
    β ∈ cs.posSubRoots H ↔
      ∃ h : β ∈ cs.posGeometricRoots, (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ H := Iff.rfl

/-- Every root in `cs.posSubRoots H` is a positive geometric root. -/
theorem posSubRoots_subset_posGeometricRoots (H : Subgroup W) :
    cs.posSubRoots H ⊆ cs.posGeometricRoots := fun _ h ↦ h.1

/-- Membership in `cs.posSubRoots H` for a positive geometric root `β`. -/
theorem mem_posSubRoots_iff {H : Subgroup W} (β : cs.posGeometricRoots) :
    β.val ∈ cs.posSubRoots H ↔ (cs.reflectionOfPosRoot β).val ∈ H :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨β.property, h⟩⟩

/-- The full root subsystem `Φ_H = Φ_H^+ ∪ (-Φ_H^+)` associated to a subgroup `H`. -/
noncomputable def subRoots (H : Subgroup W) : Set (B →₀ ℝ) :=
  cs.posSubRoots H ∪ Neg.neg '' cs.posSubRoots H

/-- Definitional unfolding of `CoxeterSystem.subRoots`. -/
theorem subRoots_def (H : Subgroup W) :
    cs.subRoots H = cs.posSubRoots H ∪ Neg.neg '' cs.posSubRoots H := (rfl)

@[simp, grind =]
theorem mem_subRoots {H : Subgroup W} {β : B →₀ ℝ} :
    β ∈ cs.subRoots H ↔ β ∈ cs.posSubRoots H ∨ -β ∈ cs.posSubRoots H := by
  simp only [subRoots_def, Set.mem_union, Set.mem_image]
  exact or_congr_right ⟨fun ⟨γ, hγ, h⟩ ↦ by rwa [← h, neg_neg], fun h ↦ ⟨-β, h, neg_neg β⟩⟩

/-- The canonical simple roots `Δ_H` of a subgroup `H`: positive geometric roots whose reflections
belong to `cs.canonicalGenerators H`. -/
def canonicalSimpleRoots (H : Subgroup W) : Set (B →₀ ℝ) :=
  {β | ∃ h : β ∈ cs.posGeometricRoots,
      (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ cs.canonicalGenerators H}

/-- Definitional unfolding of `CoxeterSystem.canonicalSimpleRoots`. -/
theorem canonicalSimpleRoots_def (H : Subgroup W) :
    cs.canonicalSimpleRoots H =
      {β | ∃ h : β ∈ cs.posGeometricRoots,
        (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ cs.canonicalGenerators H} := (rfl)

@[simp, grind =]
theorem mem_canonicalSimpleRoots {H : Subgroup W} {β : B →₀ ℝ} :
    β ∈ cs.canonicalSimpleRoots H ↔
      ∃ h : β ∈ cs.posGeometricRoots,
        (cs.reflectionOfPosRoot ⟨β, h⟩).val ∈ cs.canonicalGenerators H := Iff.rfl

/-- Every canonical simple root of `H` belongs to `cs.posSubRoots H`. -/
theorem canonicalSimpleRoots_subset_posSubRoots (H : Subgroup W) :
    cs.canonicalSimpleRoots H ⊆ cs.posSubRoots H :=
  fun _ ⟨hpos, hcan⟩ ↦ ⟨hpos, (cs.mem_canonicalGenerators.mp hcan).2.1⟩

/-- Every canonical simple root of `H` is a positive geometric root. -/
theorem canonicalSimpleRoots_subset_posGeometricRoots (H : Subgroup W) :
    cs.canonicalSimpleRoots H ⊆ cs.posGeometricRoots :=
  fun _ h ↦ h.1

/-- Membership in `cs.canonicalSimpleRoots H` for a positive geometric root `β`. -/
theorem mem_canonicalSimpleRoots_iff {H : Subgroup W} (β : cs.posGeometricRoots) :
    β.val ∈ cs.canonicalSimpleRoots H ↔ (cs.reflectionOfPosRoot β).val ∈ cs.canonicalGenerators H :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨β.property, h⟩⟩

/-- The set of minimal-length right coset representatives `X_H` for `H` in `W`: elements `v : W`
having no left reflection inversion in `H`. -/
def minRightCosetReps (H : Subgroup W) : Set W :=
  {v : W | cs.subLeftInversions H v = ∅}

/-- Definitional unfolding of `CoxeterSystem.minRightCosetReps`. -/
theorem minRightCosetReps_def (H : Subgroup W) :
    cs.minRightCosetReps H = {v : W | cs.subLeftInversions H v = ∅} := (rfl)

@[simp, grind =]
theorem mem_minRightCosetReps {H : Subgroup W} {v : W} :
    v ∈ cs.minRightCosetReps H ↔ cs.subLeftInversions H v = ∅ := Iff.rfl

/-- The identity element `1` is always a minimal-length right coset representative. -/
theorem one_mem_minRightCosetReps (H : Subgroup W) : 1 ∈ cs.minRightCosetReps H := by
  simp

/-- Root-inversion characterization of `cs.canonicalSimpleRoots H` (`eq:DRS`): a positive geometric
root `β` belongs to `cs.canonicalSimpleRoots H` if and only if
`cs.rootInversions (cs.reflectionOfPosRoot β).1 ∩ cs.posSubRoots H = {β}`. -/
theorem mem_canonicalSimpleRoots_iff_rootInversions_inter {H : Subgroup W}
    (β : cs.posGeometricRoots) :
    β.val ∈ cs.canonicalSimpleRoots H ↔
      cs.rootInversions (cs.reflectionOfPosRoot β).val ∩ cs.posSubRoots H = {β.val} := by
  rw [cs.mem_canonicalSimpleRoots_iff, cs.mem_canonicalGenerators]
  have hβ_inv : β.val ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val := by
    rw [← cs.mem_leftInversions_reflectionOfPosRoot_iff]
    refine cs.mem_leftInversions.mpr ⟨(cs.reflectionOfPosRoot β).property, ?_⟩
    rw [(cs.reflectionOfPosRoot β).property.mul_self, cs.length_one]
    exact (cs.reflectionOfPosRoot β).property.odd_length.pos
  refine ⟨fun ⟨_, hmem, hsub⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · ext γ
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hγ_inv, hγ_H⟩ ↦ ?_, fun hγ ↦ hγ ▸ ⟨hβ_inv, ⟨β.property, hmem⟩⟩⟩
    have hγ_sub : (cs.reflectionOfPosRoot ⟨γ, hγ_H.1⟩).val ∈
        cs.subLeftInversions H (cs.reflectionOfPosRoot β).val :=
      cs.mem_subLeftInversions.mpr
        ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff _ ⟨γ, hγ_H.1⟩).mpr hγ_inv, hγ_H.2⟩
    rw [hsub, Set.mem_singleton_iff] at hγ_sub
    exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext hγ_sub))
  · have hβ_H : (cs.reflectionOfPosRoot β).val ∈ H := by
      have : β.val ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val ∩ cs.posSubRoots H := by
        rw [hEq]; exact Set.mem_singleton _
      exact this.2.2
    refine ⟨(cs.reflectionOfPosRoot β).property, hβ_H, ?_⟩
    ext t
    simp only [cs.mem_subLeftInversions, Set.mem_singleton_iff]
    refine ⟨fun ⟨ht_inv, ht_H⟩ ↦ ?_, fun ht ↦ ?_⟩
    · let γ := cs.reflectionOfPosRoot.symm ⟨t, cs.isReflection_of_mem_leftInversions ht_inv⟩
      have hγ_coe : (cs.reflectionOfPosRoot γ).val = t := by simp [γ]
      have hγ_mem : γ.val ∈ cs.rootInversions (cs.reflectionOfPosRoot β).val ∩ cs.posSubRoots H :=
        ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff _ γ).mp (hγ_coe.symm ▸ ht_inv),
          ⟨γ.property, hγ_coe.symm ▸ ht_H⟩⟩
      rw [hEq, Set.mem_singleton_iff] at hγ_mem
      have : γ = β := Subtype.ext hγ_mem
      rw [← hγ_coe, this]
    · subst ht
      exact ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff _ β).mpr hβ_inv, hβ_H⟩

/-- For a subgroup `H`, any two distinct canonical simple roots `α, β ∈ cs.canonicalSimpleRoots H`
have nonpositive canonical bilinear pairing `M.geometricForm α β ≤ 0` (`eq:BasisAndDihedral`). -/
theorem geometricForm_le_zero_of_mem_canonicalSimpleRoots {H : Subgroup W} {α β : B →₀ ℝ}
    (hα : α ∈ cs.canonicalSimpleRoots H) (hβ : β ∈ cs.canonicalSimpleRoots H) (hne : α ≠ β) :
    M.geometricForm α β ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set sα := (cs.reflectionOfPosRoot ⟨α, hα.1⟩).val
  set sβ := (cs.reflectionOfPosRoot ⟨β, hβ.1⟩).val
  have hαm := cs.mem_posGeometricRoots.mp hα.1
  have hβm := cs.mem_posGeometricRoots.mp hβ.1
  have hsα_can : sα ∈ cs.canonicalGenerators H := hα.2
  have hsβ_can : sβ ∈ cs.canonicalGenerators H := hβ.2
  have hact_αβ_pos : 0 < cs.geometricRepresentation sα β := by
    have hroot : cs.geometricRepresentation sα β ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff sα).mpr hβm.1
    refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ ?_
    have hβ_inv : β ∈ cs.rootInversions sα := by
      refine cs.mem_rootInversions.mpr ⟨hβ.1, cs.mem_negGeometricRoots.mpr ?_⟩
      rw [(cs.reflectionOfPosRoot ⟨α, hα.1⟩).property.inv]
      exact ⟨hroot, hneg⟩
    have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter ⟨α, hα.1⟩).mp hα
    have hmem : β ∈ cs.rootInversions sα ∩ cs.posSubRoots H :=
      ⟨hβ_inv, cs.canonicalSimpleRoots_subset_posSubRoots H hβ⟩
    rw [hEq, Set.mem_singleton_iff] at hmem
    exact hne hmem.symm
  have hact_βα_pos : 0 < cs.geometricRepresentation sβ α := by
    have hroot : cs.geometricRepresentation sβ α ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff sβ).mpr hαm.1
    refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ ?_
    have hα_inv : α ∈ cs.rootInversions sβ := by
      refine cs.mem_rootInversions.mpr ⟨hα.1, cs.mem_negGeometricRoots.mpr ?_⟩
      rw [(cs.reflectionOfPosRoot ⟨β, hβ.1⟩).property.inv]
      exact ⟨hroot, hneg⟩
    have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter ⟨β, hβ.1⟩).mp hβ
    have hmem : α ∈ cs.rootInversions sβ ∩ cs.posSubRoots H :=
      ⟨hα_inv, cs.canonicalSimpleRoots_subset_posSubRoots H hα⟩
    rw [hEq, Set.mem_singleton_iff] at hmem
    exact hne hmem
  have hγ_pos : cs.geometricRepresentation sα β ∈ cs.posGeometricRoots :=
    cs.mem_posGeometricRoots.mpr
      ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff sα).mpr hβm.1, hact_αβ_pos⟩
  have hγ_H : cs.geometricRepresentation sα β ∈ cs.posSubRoots H := by
    refine ⟨hγ_pos, ?_⟩
    obtain ⟨u, j, huj⟩ := cs.mem_geometricRoots.mp hβm.1
    have horb : cs.geometricRepresentation (sα * u) (Finsupp.single j 1) =
        cs.geometricRepresentation sα β := by rw [map_mul, mul_apply_eq_comp, huj]
    rw [cs.reflectionOfPosRoot_coe_of_eq horb, mul_inv_rev,
      (cs.reflectionOfPosRoot ⟨α, hα.1⟩).property.inv]
    have hsβ_eq : sβ = u * cs.simple j * u⁻¹ := cs.reflectionOfPosRoot_coe_of_eq huj
    have heq : sα * u * cs.simple j * (u⁻¹ * sα) = sα * sβ * sα := by rw [hsβ_eq]; group
    rw [heq]
    exact mul_mem (mul_mem (cs.mem_canonicalGenerators.mp hsα_can).2.1
      (cs.mem_canonicalGenerators.mp hsβ_can).2.1) (cs.mem_canonicalGenerators.mp hsα_can).2.1
  have hγ_neg : cs.geometricRepresentation sβ⁻¹ (cs.geometricRepresentation sα β) < 0 := by
    rw [(cs.reflectionOfPosRoot ⟨β, hβ.1⟩).property.inv,
      cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨α, hα.1⟩ β, map_sub, map_smul,
      cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨β, hβ.1⟩ β]
    dsimp only
    rw [cs.geometricForm_self_of_mem_geometricRoots hβm.1]
    have hsub : β - ((2 : ℝ) * 1) • β = -β := by module
    rw [hsub]
    have hsmul : 0 < (2 * M.geometricForm α β) • cs.geometricRepresentation sβ α :=
      smul_pos (by linarith) hact_βα_pos
    have hnegβ : -β < 0 := neg_lt_zero.mpr hβm.2
    have hsum : -β + -((2 * M.geometricForm α β) • cs.geometricRepresentation sβ α) < 0 :=
      add_neg hnegβ (neg_lt_zero.mpr hsmul)
    simpa [sub_eq_add_neg] using hsum
  have hγ_inv : cs.geometricRepresentation sα β ∈ cs.rootInversions sβ :=
    cs.mem_rootInversions.mpr ⟨hγ_pos, cs.mem_negGeometricRoots.mpr
      ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff sβ⁻¹).mpr
        (cs.mem_posGeometricRoots.mp hγ_pos).1, hγ_neg⟩⟩
  have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter ⟨β, hβ.1⟩).mp hβ
  have hmem : cs.geometricRepresentation sα β ∈ cs.rootInversions sβ ∩ cs.posSubRoots H :=
    ⟨hγ_inv, hγ_H⟩
  rw [hEq, Set.mem_singleton_iff, cs.geometricRepresentation_reflectionOfPosRoot_apply ⟨α, hα.1⟩ β]
    at hmem
  have h0 : 2 * M.geometricForm α β = 0 :=
    (smul_eq_zero.mp (sub_eq_self.mp hmem)).resolve_right hαm.2.ne'
  linarith

/-- For a reflection subgroup `H`, an element `v : W` lies in `cs.minRightCosetReps H` if and only
if `cs.length v < cs.length (s * v)` for all canonical generators `s ∈ cs.canonicalGenerators H`. -/
theorem mem_minRightCosetReps_iff_forall_canonicalGenerators {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) {v : W} :
    v ∈ cs.minRightCosetReps H ↔
      ∀ s ∈ cs.canonicalGenerators H, cs.length v < cs.length (s * v) := by
  classical
  refine ⟨fun hv s hs ↦ ?_, fun hlt ↦ ?_⟩
  · have hsR : cs.IsReflection s := (cs.mem_canonicalGenerators.mp hs).1
    have hsH : s ∈ H := (cs.mem_canonicalGenerators.mp hs).2.1
    rcases lt_or_gt_of_ne (hsR.length_mul_right_ne v) with hlt | hgt
    · exfalso
      have hmem : s ∈ cs.subLeftInversions H v :=
        cs.mem_subLeftInversions.mpr ⟨cs.mem_leftInversions.mpr ⟨hsR, hlt⟩, hsH⟩
      rw [cs.mem_minRightCosetReps.mp hv] at hmem
      exact hmem
    · exact hgt
  · rw [cs.mem_minRightCosetReps]
    by_contra hne
    obtain ⟨t, ht⟩ := Set.ne_empty_iff_nonempty.mp hne
    let csH := cs.reflectionSubgroupSystem hH
    have ht_mem := cs.mem_subLeftInversions.mp ht
    have hex : ∃ n : ℕ, ∃ r : H, r.val ∈ cs.subLeftInversions H v ∧ csH.length r = n :=
      ⟨csH.length ⟨t, ht_mem.2⟩, ⟨t, ht_mem.2⟩, ht, rfl⟩
    let n₀ := Nat.find hex
    obtain ⟨r, hr_mem, hr_len⟩ := Nat.find_spec hex
    have hr_sub := cs.mem_subLeftInversions.mp hr_mem
    have hrR : cs.IsReflection r.val := cs.isReflection_of_mem_leftInversions hr_sub.1
    have hr_H : csH.IsReflection r := (cs.reflectionSubgroupSystem_isReflection_iff hH r).mpr hrR
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_H.odd_length.pos) with h1 | hgt1
    · obtain ⟨s, hs_eq⟩ := csH.length_eq_one_iff.mp h1.symm
      have hr_can : r.val ∈ cs.canonicalGenerators H := by
        have : r.val = s.val := by rw [hs_eq, cs.reflectionSubgroupSystem_simple]
        exact this ▸ s.property
      have h1 := hlt r.val hr_can
      have h2 := (cs.mem_leftInversions.mp hr_sub.1).2
      omega
    · obtain ⟨s, hsL⟩ := csH.exists_leftDescent_of_ne_one (fun (h1 : r = 1) ↦ by
        rw [h1, csH.length_one] at hgt1; omega)
      have hs_inv : s.val * s.val = 1 := (cs.mem_canonicalGenerators.mp s.property).1.mul_self
      have hsH : s.val ∈ H := (cs.mem_canonicalGenerators.mp s.property).2.1
      have hs_sub : s.val ∈ cs.subLeftInversions H r.val := by
        have hdrop : csH.length (csH.simple s * r) + 1 = csH.length r :=
          csH.isLeftDescent_iff.mp hsL
        rw [cs.reflectionSubgroupSystem_length, cs.reflectionSubgroupSystem_length,
          Subgroup.coe_mul, cs.reflectionSubgroupSystem_simple] at hdrop
        have hstep := cs.subLeftInversions_mul hsH r.val
        rw [(cs.mem_canonicalGenerators.mp s.property).2.2,
          (cs.mem_canonicalGenerators.mp s.property).1.inv] at hstep
        by_contra hnot
        have hnot_img : s.val ∉ (fun x ↦ s.val * x * s.val) '' cs.subLeftInversions H r.val := by
          rintro ⟨x, hx, heq⟩
          dsimp only at heq
          have hxs : x = s.val := by
            calc x = s.val * (s.val * x * s.val) * s.val := by
                  rw [← mul_assoc, ← mul_assoc, hs_inv, one_mul, mul_assoc, hs_inv, mul_one]
              _ = s.val * s.val * s.val := by rw [heq]
              _ = s.val := by rw [hs_inv, one_mul]
          exact hnot (hxs ▸ hx)
        have hdisj : Disjoint ({s.val} : Set W)
            ((fun x ↦ s.val * x * s.val) '' cs.subLeftInversions H r.val) :=
          Set.disjoint_singleton_left.mpr hnot_img
        rw [hstep, hdisj.symmDiff_eq_sup, Set.singleton_union,
          Set.ncard_insert_of_notMem hnot_img ((cs.finite_subLeftInversions H r.val).image _),
          Set.ncard_image_of_injective _ (fun x y h ↦ by
            have := congrArg (fun z ↦ s.val * z * s.val) h
            simpa [mul_assoc, hs_inv] using this)] at hdrop
        omega
      have hs_not_v : s.val ∉ cs.subLeftInversions H v := by
        intro hmem
        have := (cs.mem_leftInversions.mp (cs.mem_subLeftInversions.mp hmem).1).2
        have := hlt s.val s.property
        omega
      have hsr_ne : s.val ≠ r.val := by
        intro heq
        have hlen1 : csH.length r = 1 := by
          rw [show r = csH.simple s from
              Subtype.ext (by rw [cs.reflectionSubgroupSystem_simple, heq]),
            csH.length_simple]
        omega
      let α := cs.reflectionOfPosRoot.symm ⟨s.val, (cs.mem_canonicalGenerators.mp s.property).1⟩
      let β := cs.reflectionOfPosRoot.symm ⟨r.val, hrR⟩
      have hα_coe : (cs.reflectionOfPosRoot α).val = s.val := by simp [α]
      have hβ_coe : (cs.reflectionOfPosRoot β).val = r.val := by simp [β]
      have hαm := cs.mem_posGeometricRoots.mp α.property
      have hβm := cs.mem_posGeometricRoots.mp β.property
      have hα_inv_r : α.val ∈ cs.rootInversions r.val :=
        (cs.mem_leftInversions_reflectionOfPosRoot_iff r.val α).mp
          (hα_coe.symm ▸ (cs.mem_subLeftInversions.mp hs_sub).1)
      have hrα_neg : cs.geometricRepresentation r.val α.val < 0 := by
        have h := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hα_inv_r).2).2
        rwa [hrR.inv] at h
      have hB_pos : 0 < M.geometricForm α.val β.val := by
        by_contra hle
        push Not at hle
        rw [← hβ_coe, cs.geometricRepresentation_reflectionOfPosRoot_apply β α.val,
          M.geometricForm_comm] at hrα_neg
        have hnn : 0 ≤ -(2 * M.geometricForm α.val β.val) := by linarith
        have hpos_sum : 0 < α.val + (-(2 * M.geometricForm α.val β.val)) • β.val :=
          add_pos_of_pos_of_nonneg hαm.2 (smul_nonneg hnn hβm.2.le)
        have heq : α.val - (2 * M.geometricForm α.val β.val) • β.val =
            α.val + (-(2 * M.geometricForm α.val β.val)) • β.val := by module
        rw [heq] at hrα_neg
        exact lt_asymm hpos_sum hrα_neg
      have hsβ_root : cs.geometricRepresentation s.val β.val ∈ cs.geometricRoots :=
        (cs.geometricRepresentation_apply_mem_geometricRoots_iff s.val).mpr hβm.1
      have hsβ_pos : cs.geometricRepresentation s.val β.val ∈ cs.posGeometricRoots := by
        refine cs.mem_posGeometricRoots.mpr
          ⟨hsβ_root, (cs.pos_or_neg_of_mem_geometricRoots hsβ_root).resolve_right fun hneg ↦ ?_⟩
        have hβ_inv_s : β.val ∈ cs.rootInversions s.val :=
          cs.mem_rootInversions.mpr ⟨β.property, cs.mem_negGeometricRoots.mpr
            ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff s.val⁻¹).mpr hβm.1,
              by rwa [(cs.mem_canonicalGenerators.mp s.property).1.inv]⟩⟩
        have hβ_sub_s : r.val ∈ cs.subLeftInversions H s.val :=
          cs.mem_subLeftInversions.mpr
            ⟨hβ_coe ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff s.val β).mpr hβ_inv_s,
                r.property⟩
        rw [(cs.mem_canonicalGenerators.mp s.property).2.2, Set.mem_singleton_iff] at hβ_sub_s
        exact hsr_ne hβ_sub_s.symm
      have hvα_pos : 0 < cs.geometricRepresentation v⁻¹ α.val := by
        have hroot : cs.geometricRepresentation v⁻¹ α.val ∈ cs.geometricRoots :=
          (cs.geometricRepresentation_apply_mem_geometricRoots_iff v⁻¹).mpr hαm.1
        refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ ?_
        have hα_inv_v : α.val ∈ cs.rootInversions v :=
          cs.mem_rootInversions.mpr ⟨α.property, cs.mem_negGeometricRoots.mpr ⟨hroot, hneg⟩⟩
        exact hs_not_v (cs.mem_subLeftInversions.mpr
          ⟨hα_coe ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff v α).mpr hα_inv_v, hsH⟩)
      have hvβ_neg : cs.geometricRepresentation v⁻¹ β.val < 0 := by
        have hβ_inv_v : β.val ∈ cs.rootInversions v :=
          (cs.mem_leftInversions_reflectionOfPosRoot_iff v β).mp (hβ_coe.symm ▸ hr_sub.1)
        exact (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hβ_inv_v).2).2
      have hvsβ_neg : cs.geometricRepresentation v⁻¹
          (cs.geometricRepresentation s.val β.val) < 0 := by
        rw [← hα_coe, cs.geometricRepresentation_reflectionOfPosRoot_apply α β.val, map_sub,
            map_smul]
        have hsmul : 0 < (2 * M.geometricForm α.val β.val) • cs.geometricRepresentation v⁻¹ α.val :=
          smul_pos (by linarith) hvα_pos
        have hsum := add_neg hvβ_neg (neg_lt_zero.mpr hsmul)
        simpa [sub_eq_add_neg] using hsum
      let r' : H := csH.simple s * r * csH.simple s
      have hr'_coe : r'.val = s.val * r.val * s.val := by
        simp [r', csH, cs.reflectionSubgroupSystem_simple]
      have hrefl_sβ : (cs.reflectionOfPosRoot ⟨cs.geometricRepresentation s.val β.val,
          hsβ_pos⟩).val =
          r'.val := by
        obtain ⟨u, j, huj⟩ := cs.mem_geometricRoots.mp hβm.1
        have horb : cs.geometricRepresentation (s.val * u) (Finsupp.single j 1) =
            cs.geometricRepresentation s.val β.val := by rw [map_mul, mul_apply_eq_comp, huj]
        rw [cs.reflectionOfPosRoot_coe_of_eq horb, mul_inv_rev,
          (cs.mem_canonicalGenerators.mp s.property).1.inv, hr'_coe]
        have hr_eq : r.val = u * cs.simple j * u⁻¹ := hβ_coe ▸ cs.reflectionOfPosRoot_coe_of_eq huj
        rw [hr_eq]; group
      have hr'_mem : r'.val ∈ cs.subLeftInversions H v := by
        refine cs.mem_subLeftInversions.mpr ⟨?_, r'.property⟩
        rw [← hrefl_sβ, cs.mem_leftInversions_reflectionOfPosRoot_iff]
        exact cs.mem_rootInversions.mpr ⟨hsβ_pos, cs.mem_negGeometricRoots.mpr
          ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff v⁻¹).mpr
            (cs.mem_posGeometricRoots.mp hsβ_pos).1, hvsβ_neg⟩⟩
      have hr'_len_lt : csH.length r' < csH.length r := by
        let βH : csH.posGeometricRoots := csH.reflectionOfPosRoot.symm ⟨r, hr_H⟩
        have hβH_coe : (csH.reflectionOfPosRoot βH).val = r := by simp [βH]
        have hβH_ne : βH.val ≠ Finsupp.single s 1 := fun h ↦ by
          have : (csH.reflectionOfPosRoot βH).val = csH.simple s := by
            rw [show βH = ⟨Finsupp.single s 1, csH.single_mem_posGeometricRoots s⟩ from
              Subtype.ext h, csH.reflectionOfPosRoot_single]
          rw [hβH_coe] at this
          exact hsr_ne (by rw [← cs.reflectionSubgroupSystem_simple hH s, ← this])
        have hformH : 0 < (cs.reflectionSubgroupMatrix H).geometricForm
            (Finsupp.single s 1) βH.val :=
          (csH.isLeftDescent_reflectionOfPosRoot_iff βH hβH_ne).mp (hβH_coe.symm ▸ hsL)
        have hdrop2 := csH.length_conj_reflectionOfPosRoot_of_pos βH hβH_ne hformH
        rw [hβH_coe] at hdrop2
        change csH.length r' + 2 = csH.length r at hdrop2
        omega
      exact Nat.find_min hex (hr_len ▸ hr'_len_lt) ⟨r', hr'_mem, rfl⟩

/-- Relative left inversions of `u * v` agree with those of `u` when `u ∈ H` and
`v ∈ cs.minRightCosetReps H`. -/
theorem subLeftInversions_mul_mem_minRightCosetReps {H : Subgroup W} {u v : W}
    (hu : u ∈ H) (hv : v ∈ cs.minRightCosetReps H) :
    cs.subLeftInversions H (u * v) = cs.subLeftInversions H u := by
  rw [cs.subLeftInversions_mul hu v, cs.mem_minRightCosetReps.mp hv, Set.image_empty]
  simp

/-- For a reflection subgroup `H`, the subgroup left inversion set of `u : H` in
`cs.reflectionSubgroupSystem hH` maps bijectively via `Subtype.val` onto
`cs.subLeftInversions H u.1`. -/
theorem subLeftInversions_eq_image_reflectionSubgroupSystem {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (u : H) :
    cs.subLeftInversions H u.val =
      Subtype.val '' (cs.reflectionSubgroupSystem hH).leftInversions u := by
  let csH := cs.reflectionSubgroupSystem hH
  suffices h : ∀ x : H,
      cs.subLeftInversions H x.val = Subtype.val '' csH.leftInversions x from h u
  intro x
  induction x using csH.simple_induction_left with
  | one => simp
  | mul_simple_left x s ih =>
    have hsH : s.val ∈ H := (cs.mem_canonicalGenerators.mp s.property).2.1
    have hs_inv : s.val⁻¹ = s.val := (cs.mem_canonicalGenerators.mp s.property).1.inv
    have h1 : cs.subLeftInversions H (csH.simple s * x).val =
        symmDiff {s.val} ((fun t ↦ s.val * t * s.val) '' cs.subLeftInversions H x.val) := by
      rw [Subgroup.coe_mul, cs.reflectionSubgroupSystem_simple, cs.subLeftInversions_mul hsH x.val,
        (cs.mem_canonicalGenerators.mp s.property).2.2, hs_inv]
    have h2 : csH.leftInversions (csH.simple s * x) =
        symmDiff {csH.simple s} ((fun t : H ↦ csH.simple s * t * csH.simple s) ''
          csH.leftInversions x) := by
      have hm := csH.leftInversions_mul (csH.simple s) x
      rwa [csH.leftInversions_simple, csH.inv_simple] at hm
    have hinj : Function.Injective (Subtype.val : H → W) := Subtype.val_injective
    have himg : Subtype.val '' ((fun t : H ↦ csH.simple s * t * csH.simple s) ''
        csH.leftInversions x) =
        (fun t ↦ s.val * t * s.val) '' (Subtype.val '' csH.leftInversions x) := by
      rw [← Set.image_comp, ← Set.image_comp]
      congr 1; ext t; simp [csH, cs.reflectionSubgroupSystem_simple]
    rw [h1, ih, h2, symmDiff_def, symmDiff_def, Set.image_union, Set.image_sdiff hinj,
      Set.image_sdiff hinj, Set.image_singleton, cs.reflectionSubgroupSystem_simple, himg]

/-- Relative root inversions of `u.1 * v` agree with those of `u.1` for `u : H` and
`v ∈ cs.minRightCosetReps H` (`prop:CosetRep` (1)). -/
theorem rootInversions_mul_inter_posSubRoots {H : Subgroup W} {u v : W}
    (hu : u ∈ H) (hv : v ∈ cs.minRightCosetReps H) :
    cs.rootInversions (u * v) ∩ cs.posSubRoots H = cs.rootInversions u ∩ cs.posSubRoots H := by
  ext β
  simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨hinv, hH⟩ ↦ ⟨?_, hH⟩, fun ⟨hinv, hH⟩ ↦ ⟨?_, hH⟩⟩
  · have hmem : (cs.reflectionOfPosRoot ⟨β, hH.1⟩).val ∈ cs.subLeftInversions H (u * v) :=
      cs.mem_subLeftInversions.mpr
        ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff (u * v) ⟨β, hH.1⟩).mpr hinv, hH.2⟩
    rw [cs.subLeftInversions_mul_mem_minRightCosetReps hu hv] at hmem
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff u ⟨β, hH.1⟩).mp
      (cs.mem_subLeftInversions.mp hmem).1
  · have hmem : (cs.reflectionOfPosRoot ⟨β, hH.1⟩).val ∈ cs.subLeftInversions H u :=
      cs.mem_subLeftInversions.mpr
        ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff u ⟨β, hH.1⟩).mpr hinv, hH.2⟩
    rw [← cs.subLeftInversions_mul_mem_minRightCosetReps hu hv] at hmem
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff (u * v) ⟨β, hH.1⟩).mp
      (cs.mem_subLeftInversions.mp hmem).1

/-- Functoriality of the Bruhat graph (`prop:CosetRep` (2)): for a reflection subgroup `H`,
`u : H`, `v ∈ cs.minRightCosetReps H`, and any reflection `t : H` of
`cs.reflectionSubgroupSystem hH`, `t` shortens `u.1 * v` in `cs` if and only if `t` shortens `u`
in `cs.reflectionSubgroupSystem hH`. -/
theorem length_mul_lt_iff_reflectionSubgroupSystem {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (u : H) {v : W} (hv : v ∈ cs.minRightCosetReps H)
    {t : H} (ht : (cs.reflectionSubgroupSystem hH).IsReflection t) :
    cs.length (t.val * (u.val * v)) < cs.length (u.val * v) ↔
      (cs.reflectionSubgroupSystem hH).length (t * u) <
        (cs.reflectionSubgroupSystem hH).length u := by
  have htW : cs.IsReflection t.val := (cs.reflectionSubgroupSystem_isReflection_iff hH t).mp ht
  have h1 : cs.length (t.val * (u.val * v)) < cs.length (u.val * v) ↔
      t.val ∈ cs.subLeftInversions H (u.val * v) := by
    rw [cs.mem_subLeftInversions, cs.mem_leftInversions]
    exact ⟨fun h ↦ ⟨⟨htW, h⟩, t.property⟩, fun ⟨⟨_, h⟩, _⟩ ↦ h⟩
  have h2 : (cs.reflectionSubgroupSystem hH).length (t * u) <
      (cs.reflectionSubgroupSystem hH).length u ↔
      t ∈ (cs.reflectionSubgroupSystem hH).leftInversions u := by
    rw [(cs.reflectionSubgroupSystem hH).mem_leftInversions]
    exact ⟨fun h ↦ ⟨ht, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [h1, h2, cs.subLeftInversions_mul_mem_minRightCosetReps u.property hv,
    cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH u]
  exact Subtype.val_injective.mem_set_image

/-- Every element `w : W` factors uniquely as `w = u.1 * v.1` with `u : H` and
`v : cs.minRightCosetReps H`, for any reflection subgroup `H`. -/
theorem existsUnique_mul_mem_minRightCosetReps {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    (w : W) :
    ∃! p : H × cs.minRightCosetReps H, p.1.val * p.2.val = w := by
  classical
  have hex_len : ∃ n : ℕ, ∃ u : H, cs.length (u.val * w) = n := ⟨cs.length w, 1, by simp⟩
  let n₀ := Nat.find hex_len
  obtain ⟨u₀, hu₀⟩ := Nat.find_spec hex_len
  set v₀ := u₀.val * w
  have hv₀_min : v₀ ∈ cs.minRightCosetReps H := by
    rw [cs.mem_minRightCosetReps_iff_forall_canonicalGenerators hH]
    intro s hs
    have hsR : cs.IsReflection s := (cs.mem_canonicalGenerators.mp hs).1
    have hsH : s ∈ H := (cs.mem_canonicalGenerators.mp hs).2.1
    have hle : n₀ ≤ cs.length (s * v₀) := by
      refine Nat.find_min' hex_len ⟨⟨s, hsH⟩ * u₀, ?_⟩
      simp [v₀, mul_assoc]
    have hne : cs.length (s * v₀) ≠ cs.length v₀ := hsR.length_mul_right_ne v₀
    omega
  refine ⟨(u₀⁻¹, ⟨v₀, hv₀_min⟩), by simp [v₀], ?_⟩
  rintro ⟨u, ⟨v, hv⟩⟩ heq
  dsimp only at heq
  have hrel : (u₀ * u).val * v = v₀ := by
    simp [v₀, ← heq, mul_assoc]
  have hsub_empty : cs.subLeftInversions H (u₀ * u).val = ∅ := by
    rw [← cs.subLeftInversions_mul_mem_minRightCosetReps (u₀ * u).property hv, hrel]
    exact cs.mem_minRightCosetReps.mp hv₀_min
  have hlen0 : (cs.reflectionSubgroupSystem hH).length (u₀ * u) = 0 := by
    rw [cs.reflectionSubgroupSystem_length, hsub_empty, Set.ncard_empty]
  have hu_eq : u = u₀⁻¹ :=
    eq_inv_of_mul_eq_one_right ((cs.reflectionSubgroupSystem hH).length_eq_zero_iff.mp hlen0)
  have hv_eq : v = v₀ := by
    rw [← hrel, hu_eq, mul_inv_cancel, Subgroup.coe_one, one_mul]
  exact Prod.ext hu_eq (Subtype.ext hv_eq)

/-- Bruhat-order functoriality (`eq:BruhatG`): for a reflection subgroup `H` and
`v ∈ cs.minRightCosetReps H`, right multiplication by `v` is monotone from the Bruhat order of
`cs.reflectionSubgroupSystem hH` to the Bruhat order of `cs`. -/
theorem bruhatLE_mul_of_reflectionSubgroupSystem {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    {u₁ u₂ : H} {v : W} (hv : v ∈ cs.minRightCosetReps H)
    (hle : (cs.reflectionSubgroupSystem hH).BruhatLE u₁ u₂) :
    cs.BruhatLE (u₁.val * v) (u₂.val * v) := by
  have hrt := (cs.reflectionSubgroupSystem hH).bruhatLE_iff_reflTransGen.mp hle
  clear hle
  induction hrt with
  | refl => exact cs.bruhatLE_refl _
  | @tail y z _ hstep ih =>
    obtain ⟨t, ht, rfl, hlt⟩ := (cs.reflectionSubgroupSystem hH).bruhatStep_iff.mp hstep
    have hlt_inv : (cs.reflectionSubgroupSystem hH).length (t * (t * y)) <
        (cs.reflectionSubgroupSystem hH).length (t * y) := by
      rwa [← mul_assoc, ht.mul_self, one_mul]
    have hlt_W : cs.length (t.val * ((t * y).val * v)) < cs.length ((t * y).val * v) :=
      (cs.length_mul_lt_iff_reflectionSubgroupSystem hH (t * y) hv ht).mpr hlt_inv
    have htW : cs.IsReflection t.val := (cs.reflectionSubgroupSystem_isReflection_iff hH t).mp ht
    have hmul : t.val * ((t * y).val * v) = y.val * v := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← mul_assoc, htW.mul_self, one_mul]
    rw [hmul] at hlt_W
    have hstepW : cs.BruhatStep (y.val * v) ((t * y).val * v) :=
      cs.bruhatStep_iff.mpr ⟨t.val, htW, by rw [Subgroup.coe_mul, mul_assoc], hlt_W⟩
    exact ih.tail hstepW

/-- Strict Bruhat-order functoriality: for a reflection subgroup `H` and
`v ∈ cs.minRightCosetReps H`, `u₁ <_H u₂` implies `u₁.1 * v < u₂.1 * v` in `cs`. -/
theorem bruhatLT_mul_of_reflectionSubgroupSystem {H : Subgroup W} (hH : cs.IsReflectionSubgroup H)
    {u₁ u₂ : H} {v : W} (hv : v ∈ cs.minRightCosetReps H)
    (hlt : (cs.reflectionSubgroupSystem hH).BruhatLT u₁ u₂) :
    cs.BruhatLT (u₁.val * v) (u₂.val * v) := by
  have hlt' := (cs.reflectionSubgroupSystem hH).bruhatLT_iff.mp hlt
  exact cs.bruhatLT_iff.mpr
    ⟨cs.bruhatLE_mul_of_reflectionSubgroupSystem hH hv hlt'.1,
      fun h ↦ hlt'.2 (Subtype.ext (mul_right_cancel h))⟩

end ReflectionSubgroupRoots

/-! ### Part 3: Non-vacuity witnesses on the infinite dihedral Coxeter system -/

section Witnesses

/-- Non-vacuity witness on `CoxeterMatrix.infiniteDihedral`:
1. The root `β = s₀(α₁) = 2 α₀ + α₁` is a positive geometric root of exact `rootDepth` `1`
   (while `α₀` has `rootDepth` `0`), realizing the palindromic length formula `ℓ(s_β) = 3`.
2. For the rank-`1` reflection subgroup `H = Subgroup.closure {s₀}`, the nontrivial element `s₁`
   belongs to `cs.minRightCosetReps H` whereas `s₀ ∉ cs.minRightCosetReps H`. -/
theorem rootDepth_and_minRightCosetReps_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
    let β : Fin 2 →₀ ℝ := cs.geometricRepresentation (cs.simple 0) α₁
    let H := Subgroup.closure ({cs.simple 0} : Set CoxeterMatrix.infiniteDihedral.Group)
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      cs.rootDepth α₀ = 0 ∧
      β ∈ cs.posGeometricRoots ∧
      cs.rootDepth β = 1 ∧
      cs.simple 1 ≠ 1 ∧
      cs.simple 1 ∈ cs.minRightCosetReps H ∧
      cs.simple 0 ∉ cs.minRightCosetReps H := by
  intro cs α₀ α₁ β H
  have hform : CoxeterMatrix.infiniteDihedral.geometricForm α₀ α₁ = -1 := by
    simp [α₀, α₁, CoxeterMatrix.geometricForm_single_single]
  have hβ_ne : α₁ ≠ α₀ := fun h ↦ by
    have := DFunLike.congr_fun h 1; simp [α₀, α₁] at this
  have hβ_pos : β ∈ cs.posGeometricRoots := by
    rw [show β = cs.geometricRepresentation (cs.simple 0) α₁ from rfl,
      cs.geometricRepresentation_simple]
    exact ((cs.bijOn_simple_posGeometricRoots_sdiff 0).mapsTo
      ⟨cs.single_mem_posGeometricRoots 1, hβ_ne⟩).1
  have hdep_β : cs.rootDepth β = 1 := by
    have h := cs.rootDepth_simple_action_of_neg (cs.single_mem_posGeometricRoots 1) hβ_ne
      (by linarith : CoxeterMatrix.infiniteDihedral.geometricForm (Finsupp.single 0 1) α₁ < 0)
    rwa [cs.rootDepth_single] at h
  have hH_mem : ∀ x ∈ H, x = 1 ∨ x = cs.simple 0 := by
    intro x hx
    refine Subgroup.closure_induction (p := fun y _ ↦ y = 1 ∨ y = cs.simple 0)
      (fun y hy ↦ Or.inr (Set.mem_singleton_iff.mp hy)) (Or.inl rfl)
      (fun a b _ _ ha hb ↦ by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          simp [cs.simple_mul_simple_self])
      (fun a _ ha ↦ by
        rcases ha with rfl | rfl <;> simp [cs.inv_simple]) hx
  have hs1_notMem_H : cs.simple 1 ∉ H := by
    intro hmem
    rcases hH_mem _ hmem with h1 | h0
    · exact cs.simple_ne_one 1 h1
    · have : (1 : Fin 2) = 0 := cs.simple_injective h0
      exact absurd this (by decide)
  have hs1_min : cs.simple 1 ∈ cs.minRightCosetReps H := by
    rw [cs.mem_minRightCosetReps, Set.eq_empty_iff_forall_notMem]
    intro t ht
    rw [cs.mem_subLeftInversions] at ht
    obtain ⟨htL, htH⟩ := ht
    obtain ⟨_, hlt⟩ := cs.mem_leftInversions.mp htL
    rw [cs.length_simple] at hlt
    have ht1 : t * cs.simple 1 = 1 := cs.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt)
    have hteq : t = cs.simple 1 := by
      have := congrArg (· * cs.simple 1) ht1
      simpa [mul_assoc, cs.simple_mul_simple_self] using this
    exact hs1_notMem_H (hteq ▸ htH)
  have hs0_notMin : cs.simple 0 ∉ cs.minRightCosetReps H := by
    intro hmin
    have hmem : cs.simple 0 ∈ cs.subLeftInversions H (cs.simple 0) := by
      rw [cs.mem_subLeftInversions]
      refine ⟨cs.mem_leftInversions.mpr ⟨cs.isReflection_simple 0, ?_⟩,
        Subgroup.subset_closure (Set.mem_singleton _)⟩
      rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
      omega
    rw [cs.mem_minRightCosetReps.mp hmin] at hmem
    exact hmem
  exact ⟨⟨1, cs.simple 0, (cs.simple_ne_one 0).symm⟩, cs.rootDepth_single 0, hβ_pos, hdep_β,
    cs.simple_ne_one 1, hs1_min, hs0_notMin⟩

end Witnesses

end CoxeterSystem
