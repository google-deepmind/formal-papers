module

public import PaperLib.GroupTheory.Coxeter.RootBiclosed

import PaperLib.GroupTheory.Coxeter.MaxDihedralInversions
import Mathlib.Data.Fintype.Pi
import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Short-Inversion Two-Closure, Upper-Complement Cones, and Dihedral Suffix Inversions

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with positive geometric roots
`cs.posGeometricRoots` (`Φ⁺`), root inversion sets `cs.rootInversions w` (`I(w)`), complement
inversion sets `cs.coRootInversions w` (`D(w) = Φ⁺ \ I(w)`), short inversions
`cs.shortInversions w` (`E₋(w)`), upper-complement inversions `cs.upperComplementInversions w`
(`E₊(w)`), root cones `cs.rootCone A`, and `2`-closure `cs.twoClosure` (`cl₂`).

All results in this module are proved unconditionally under standard Lean axioms without any
finiteness assumptions on `B` or `W` except where `[Finite B]` is explicitly stated:

1. **Dyer's short-inversion two-closure theorem (`CoxeterSystem.twoClosure_shortInversions_eq`)**:
   for every `u : W`, `cs.twoClosure (cs.shortInversions u) = cs.rootInversions u`, yielding the
   characterization `CoxeterSystem.twoClosure_eq_rootInversions_iff`:
   `cs.twoClosure A = cs.rootInversions u ↔ cs.shortInversions u ⊆ A ∧ A ⊆ cs.rootInversions u`.
2. **Upper-complement extreme rays, finiteness, and identity two-closure**:
   - `CoxeterSystem.finite_upperComplementInversions`: when `[Finite B]`,
     `(cs.upperComplementInversions u).Finite` for every `u : W`.
   - `CoxeterSystem.notMem_rootCone_coRootInversions_sdiff_of_mem_upperComplementInversions`:
     every `β ∈ cs.upperComplementInversions u` is excluded from
     `cs.rootCone (cs.coRootInversions u \ {β})`, hence belongs to every conical generating subset
     `A ⊆ cs.coRootInversions u`
     (`CoxeterSystem.upperComplementInversions_subset_of_rootCone_eq_coRootInversions`).
   - `CoxeterSystem.twoClosure_upperComplementInversions_one`:
     `cs.twoClosure (cs.upperComplementInversions 1) = cs.coRootInversions 1`.
3. **Separating hyperplanes, Bruhat-cover anti-carriers, and dihedral parabolic suffix roots**:
   - `CoxeterSystem.exists_rootInversions_eq_setOf_dual_lt_zero`: any linear functional
     `f : Module.Dual ℝ (B →₀ ℝ)` nonvanishing on `Φ⁺` with `{α ∈ Φ⁺ | f α < 0}` finite cuts out a
     root inversion set `cs.rootInversions v`.
   - `CoxeterSystem.rightWeakLE_reflectionOfPosRoot_mul_of_notMem_rootInversions`: if `a ≤_R z`,
     `γ ∉ I(a)`, and `t_γ z ⋖_B z`, then `a ≤_R t_γ z`.
   - `CoxeterSystem.length_wordProd_braidWord_mul_eq_add_iff`,
     `CoxeterSystem.rightRootInversions_wordProd_braidWord_mul_sdiff`, and
     `CoxeterSystem.geometricRepresentation_inv_simple_mul_wordProd_braidWord_single`: minimal
     coset representative criterion, right-inversion suffix decomposition, and endpoint root
     transport for finite rank-`2` parabolic longest words `cs.wordProd (braidWord M s t)`.

## Main declarations

* `CoxeterSystem.twoClosure_shortInversions_eq`, `CoxeterSystem.twoClosure_eq_rootInversions_iff`
* `CoxeterSystem.finite_upperComplementInversions`
* `CoxeterSystem.notMem_rootCone_coRootInversions_sdiff_of_mem_upperComplementInversions`
* `CoxeterSystem.upperComplementInversions_subset_of_rootCone_eq_coRootInversions`
* `CoxeterSystem.twoClosure_upperComplementInversions_one`
* `CoxeterSystem.exists_rootInversions_eq_setOf_dual_lt_zero`
* `CoxeterSystem.rightWeakLE_reflectionOfPosRoot_mul_of_notMem_rootInversions`
* `CoxeterSystem.length_wordProd_braidWord_mul_eq_add_iff`
* `CoxeterSystem.rightRootInversions_wordProd_braidWord_mul_sdiff`
* `CoxeterSystem.geometricRepresentation_inv_simple_mul_wordProd_braidWord_single`

## References

* Yibo Gao, Yulin Peng, Hanlin Xu, *Bounded joins of biclosed sets*, arXiv:2609.27253 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped NNReal

namespace CoxeterSystem

/-! ### Internal helpers -/

section Helpers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Two distinct positive geometric roots are never collinear over `ℝ`. -/
private lemma not_collinear_of_posGeometricRoots_ne {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    ¬ ∃ c : ℝ, β = c • α := by
  rintro ⟨c, rfl⟩
  have hαm := cs.mem_posGeometricRoots.mp hα
  have hβm := cs.mem_posGeometricRoots.mp hβ
  have h1 := cs.geometricForm_self_of_mem_geometricRoots hαm.1
  have h2 := cs.geometricForm_self_of_mem_geometricRoots hβm.1
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h1, mul_one] at h2
  rcases mul_self_eq_one_iff.mp h2 with rfl | rfl
  · exact hne (one_smul ℝ α).symm
  · rw [neg_one_smul] at hβm
    exact lt_asymm hαm.2 (neg_pos.mp hβm.2)

/-- Conjugation formula for `reflectionOfPosRoot` under positive-root transport by `w : W`. -/
private lemma reflectionOfPosRoot_geometricRepresentation {w : W}
    (γ δ : cs.posGeometricRoots) (hδ : δ.val = cs.geometricRepresentation w γ.val) :
    (cs.reflectionOfPosRoot δ).val = w * (cs.reflectionOfPosRoot γ).val * w⁻¹ := by
  obtain ⟨g, j, hgj⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp γ.property).1
  have hδ_eq : cs.geometricRepresentation (w * g) (Finsupp.single j 1) = δ.val := by
    rw [map_mul, mul_apply_eq_comp, hgj, hδ]
  rw [cs.reflectionOfPosRoot_coe_of_eq hδ_eq, cs.reflectionOfPosRoot_coe_of_eq hgj]
  group

/-- Conjugation formula for `reflectionOfPosRoot` when `w` negates a positive root. -/
private lemma reflectionOfPosRoot_neg_geometricRepresentation {w : W}
    (γ δ : cs.posGeometricRoots) (hδ : δ.val = -cs.geometricRepresentation w γ.val) :
    (cs.reflectionOfPosRoot δ).val = w * (cs.reflectionOfPosRoot γ).val * w⁻¹ := by
  obtain ⟨g, j, hgj⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp γ.property).1
  have hδ_eq : cs.geometricRepresentation (w * g * cs.simple j) (Finsupp.single j 1) = δ.val := by
    rw [cs.geometricRepresentation_mul_simple_single, map_mul, mul_apply_eq_comp, hgj, hδ]
  rw [cs.reflectionOfPosRoot_coe_of_eq hδ_eq, cs.reflectionOfPosRoot_coe_of_eq hgj,
    mul_inv_rev, mul_inv_rev, cs.inv_simple]
  calc w * g * cs.simple j * cs.simple j * (cs.simple j * (g⁻¹ * w⁻¹))
      = w * g * (cs.simple j * cs.simple j) * cs.simple j * g⁻¹ * w⁻¹ := by group
    _ = w * (g * cs.simple j * g⁻¹) * w⁻¹ := by rw [cs.simple_mul_simple_self]; group

/-- In a rank-`2` Coxeter system, strictly smaller length implies strict Bruhat inequality. -/
private lemma rankTwo_bruhatLT_of_length_lt {i₁ i₂ : B} (hi12 : i₁ ≠ i₂)
    (hB : ∀ k : B, k = i₁ ∨ k = i₂) {u v : W} (huv : cs.length u < cs.length v) :
    cs.BruhatLT u v := by
  obtain ⟨ω₁, hred₁, hprod₁⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, hred₂, hprod₂⟩ := cs.exists_isReduced v
  have hsub : ∀ {n m : ℕ} {a b c d : B},
      n < m → (a = i₁ ∧ b = i₂ ∨ a = i₂ ∧ b = i₁) →
      (c = i₁ ∧ d = i₂ ∨ c = i₂ ∧ d = i₁) →
      (alternatingWord a b n).Sublist (alternatingWord c d m) := by
    intro n m
    induction m generalizing n with
    | zero => intro _ _ _ _ h; omega
    | succ m ih =>
      intro a b c d hlt hab hcd
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [alternatingWord]
      · rw [alternatingWord_succ, List.concat_eq_append]
        by_cases hbd : b = d
        · subst hbd
          have hac : a = c := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · rfl
            · exact absurd h.symm hi12
            · exact absurd h hi12
            · rfl
          subst hac
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
          rw [alternatingWord_succ, List.concat_eq_append]
          exact (ih (Nat.lt_of_succ_lt_succ hlt) (by tauto) (by tauto)).append
            (List.Sublist.refl [b])
        · have hbc : b = c := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          have had : a = d := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          subst hbc; subst had
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact (ih hlt' (by tauto) (by tauto)).trans (List.sublist_append_left _ _)
          · exact List.sublist_append_left _ _
  have hlen₁ : ω₁.length = cs.length u := by rw [hprod₁, hred₁.eq]
  have hlen₂ : ω₂.length = cs.length v := by rw [hprod₂, hred₂.eq]
  have hsubω : ω₁.Sublist ω₂ := by
    rcases cs.eq_alternatingWord_or_of_isReduced hred₁ (fun k _ ↦ hB k) with h₁ | h₁ <;>
      rcases cs.eq_alternatingWord_or_of_isReduced hred₂ (fun k _ ↦ hB k) with h₂ | h₂ <;>
      rw [h₁, h₂] <;> exact hsub (by omega) (by tauto) (by tauto)
  refine cs.bruhatLT_iff.mpr ⟨?_, fun h ↦ by rw [h] at huv; omega⟩
  simpa [← hprod₁, ← hprod₂] using cs.bruhatLE_wordProd_of_sublist hred₂ hsubω

/-- In a rank-`2` Coxeter system, if `w⁻¹` has both generators as left descents, then `w` also has
both generators as left descents. -/
private lemma rankTwo_isLeftDescent_of_inv_both {i₁ i₂ : B}
    (hB : ∀ k : B, k = i₁ ∨ k = i₂) {w : W}
    (hd₁ : cs.IsLeftDescent w⁻¹ i₁) (hd₂ : cs.IsLeftDescent w⁻¹ i₂) :
    cs.IsLeftDescent w i₂ := by
  have huniv : ({i₁, i₂} : Set B) = Set.univ := by ext k; simp [hB k]
  have hpar_inv : w⁻¹ ∈ cs.parabolic {i₁, i₂} := by rw [huniv, cs.parabolic_univ]; trivial
  have hpar_w : w ∈ cs.parabolic {i₁, i₂} := by rw [huniv, cs.parabolic_univ]; trivial
  have hpow : (cs.simple i₁ * cs.simple i₂) ^ cs.length w = 1 := by
    rw [← cs.length_inv w]
    exact cs.pow_length_eq_one_of_isLeftDescent_pair hpar_inv hd₁ hd₂
  have hcomm := (cs.wordProd_alternatingWord_eq_comm_iff i₁ i₂ (cs.length w)).mpr hpow
  have hboth_prod : cs.wordProd (alternatingWord i₁ i₂ (cs.length w)) = w ∧
      cs.wordProd (alternatingWord i₂ i₁ (cs.length w)) = w := by
    rcases cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair hpar_w with h | h
    · exact ⟨h, hcomm.symm.trans h⟩
    · exact ⟨hcomm.trans h, h⟩
  have hlen_pos : 0 < cs.length w := by
    by_contra h0
    have hw1 : w = 1 := cs.length_eq_zero_iff.mp (by omega)
    rw [hw1, inv_one] at hd₁
    exact cs.not_isLeftDescent_one i₁ hd₁
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
  by_cases hev : Even m
  · have hw_eq := hboth_prod.1
    simp only [hm, alternatingWord_succ', hev, ↓reduceIte, cs.wordProd_cons] at hw_eq
    have hle := cs.length_wordProd_le (alternatingWord i₁ i₂ m)
    rw [length_alternatingWord] at hle
    have hmul : cs.simple i₂ * w = cs.wordProd (alternatingWord i₁ i₂ m) := by
      rw [← hw_eq, cs.simple_mul_simple_cancel_left]
    rcases cs.length_simple_mul w i₂ with h | h
    · rw [hmul] at h; omega
    · exact cs.isLeftDescent_iff.mpr h
  · have hw_eq := hboth_prod.2
    simp only [hm, alternatingWord_succ', hev, ↓reduceIte, cs.wordProd_cons] at hw_eq
    have hle := cs.length_wordProd_le (alternatingWord i₂ i₁ m)
    rw [length_alternatingWord] at hle
    have hmul : cs.simple i₂ * w = cs.wordProd (alternatingWord i₂ i₁ m) := by
      rw [← hw_eq, cs.simple_mul_simple_cancel_left]
    rcases cs.length_simple_mul w i₂ with h | h
    · rw [hmul] at h; omega
    · exact cs.isLeftDescent_iff.mpr h

/-- Image of an `ℝ≥0`-span of a pair under an `ℝ`-linear map. -/
private lemma map_mem_span_nnreal_pair {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module ℝ V₁]
    [AddCommMonoid V₂] [Module ℝ V₂] (f : V₁ →ₗ[ℝ] V₂) {x y z : V₁}
    (hz : z ∈ Submodule.span ℝ≥0 ({x, y} : Set V₁)) :
    f z ∈ Submodule.span ℝ≥0 ({f x, f y} : Set V₂) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
  refine Submodule.mem_span_pair.mpr ⟨a, b, ?_⟩
  change (a : ℝ) • f x + (b : ℝ) • f y = f ((a : ℝ) • x + (b : ℝ) • y)
  rw [map_add, map_smul, map_smul]

end Helpers

/-! ### Dyer's short-inversion two-closure theorem -/

section ShortInversionClosure

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem rootInversions_subset_twoClosure_shortInversions (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (u : W), cs.length u = n →
      cs.rootInversions u ⊆ cs.twoClosure (cs.shortInversions u)
  | 0, u, hlen => by
      rw [cs.length_eq_zero_iff.mp hlen, cs.rootInversions_one]
      exact Set.empty_subset _
  | n + 1, u, hlen => by
      have hu_ne : u ≠ 1 := fun h1 ↦ by rw [h1, cs.length_one] at hlen; omega
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hu_ne
      set s := cs.simple i
      set u' := s * u
      have hu'_len : cs.length u' = n := by
        have := cs.isLeftDescent_iff.mp hi
        dsimp only [u', s] at *; omega
      have hnotL_u' : ¬ cs.IsLeftDescent u' i := by
        rw [cs.isLeftDescent_iff]
        have : cs.simple i * u' = u := by
          dsimp only [u', s]; exact cs.simple_mul_simple_cancel_left i
        rw [this]; omega
      have ih_u' : cs.twoClosure (cs.shortInversions u') = cs.rootInversions u' :=
        Set.Subset.antisymm
          (cs.twoClosure_minimal (cs.shortInversions_subset_rootInversions u')
            (cs.isTwoClosed_rootInversions u'))
          (rootInversions_subset_twoClosure_shortInversions cs n u' hu'_len)
      have hsingle_not_u' : Finsupp.single i 1 ∉ cs.rootInversions u' := fun hmem ↦ by
        obtain ⟨j, hj, hjeq⟩ := cs.mem_leftDescentRoots_iff_mem_rootInversions.mpr ⟨hmem, i, rfl⟩
        have hji : j = i := Finsupp.single_left_injective one_ne_zero hjeq.symm
        exact hnotL_u' (hji ▸ hj)
      have hinv_s : cs.rootInversions s = {Finsupp.single i 1} := by
        have h := cs.rootInversions_mul_simple_of_not_isRightDescent (g := 1) (i := i) (by
          rw [cs.isRightDescent_iff, one_mul, cs.length_one, cs.length_simple]; omega)
        simpa [s, cs.rootInversions_one] using h
      have hinv_u : cs.rootInversions u =
          insert (Finsupp.single i 1) (cs.geometricRepresentation s '' cs.rootInversions u') := by
        have hu_eq : u = s * u' := by dsimp only [u', s]; rw [cs.simple_mul_simple_cancel_left]
        have hadd : cs.length (s * u') = cs.length s + cs.length u' := by
          rw [← hu_eq, hlen, cs.length_simple, hu'_len]; omega
        rw [hu_eq, (cs.rootInversions_mul_of_length_add hadd).1, hinv_s, Set.singleton_union]
      have hsingle_cl : Finsupp.single i 1 ∈ cs.twoClosure (cs.shortInversions u) :=
        cs.subset_twoClosure _ (cs.leftDescentRoots_subset_shortInversions u ⟨i, hi, rfl⟩)
      have hshort_u_pos : cs.shortInversions u ⊆ cs.posGeometricRoots :=
        (cs.shortInversions_subset_rootInversions u).trans
          (cs.rootInversions_subset_posGeometricRoots u)
      have hcl_closed : cs.IsTwoClosed (cs.twoClosure (cs.shortInversions u)) :=
        cs.isTwoClosed_twoClosure hshort_u_pos
      let A : Set (B →₀ ℝ) :=
        {γ ∈ cs.rootInversions u' |
          cs.geometricRepresentation s γ ∈ cs.twoClosure (cs.shortInversions u)}
      have hA_closed : cs.IsTwoClosed A := by
        rw [cs.isTwoClosed_def]
        refine ⟨fun γ hγ ↦ cs.rootInversions_subset_posGeometricRoots u' hγ.1, ?_⟩
        intro γ₁ γ₂ hγ₁ hγ₂ δ hδ
        have hδ_u' : δ ∈ cs.rootInversions u' :=
          ((cs.isTwoClosed_def _).mp (cs.isTwoClosed_rootInversions u')).2 hγ₁.1 hγ₂.1 hδ
        have hδ_ne : δ ≠ Finsupp.single i 1 := fun heq ↦ hsingle_not_u' (heq ▸ hδ_u')
        have hsδ_pos : cs.geometricRepresentation s δ ∈ cs.posGeometricRoots := by
          have hmem : δ ∈ cs.posGeometricRoots \ {Finsupp.single i 1} :=
            ⟨cs.rootInversions_subset_posGeometricRoots u' hδ_u', hδ_ne⟩
          have himg := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo hmem
          rw [← cs.geometricRepresentation_simple i] at himg
          exact himg.1
        have hsδ_cone : cs.geometricRepresentation s δ ∈
            cs.rootCone {cs.geometricRepresentation s γ₁, cs.geometricRepresentation s γ₂} :=
          ⟨hsδ_pos, map_mem_span_nnreal_pair (cs.geometricRepresentation s) hδ.2⟩
        exact ⟨hδ_u', ((cs.isTwoClosed_def _).mp hcl_closed).2 hγ₁.2 hγ₂.2 hsδ_cone⟩
      have hshort_sub_A : cs.shortInversions u' ⊆ A := by
        intro β hβ_short
        have hβ_u' : β ∈ cs.rootInversions u' :=
          cs.shortInversions_subset_rootInversions u' hβ_short
        refine ⟨hβ_u', ?_⟩
        obtain ⟨hβ_pos, htβ_len⟩ := cs.mem_shortInversions.mp hβ_short
        let β₀ : cs.posGeometricRoots := ⟨β, hβ_pos⟩
        set tβ := (cs.reflectionOfPosRoot β₀).val
        have htβR : cs.IsReflection tβ := (cs.reflectionOfPosRoot β₀).property
        have hβ_ne : β ≠ Finsupp.single i 1 := fun heq ↦ hsingle_not_u' (heq ▸ hβ_u')
        have hsβ_pos : cs.geometricRepresentation s β ∈ cs.posGeometricRoots := by
          have himg := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ_pos, hβ_ne⟩
          rw [← cs.geometricRepresentation_simple i] at himg
          exact himg.1
        let sβ₀ : cs.posGeometricRoots := ⟨cs.geometricRepresentation s β, hsβ_pos⟩
        have htsβ_eq : (cs.reflectionOfPosRoot sβ₀).val = s * tβ * s := by
          have h := cs.reflectionOfPosRoot_geometricRepresentation β₀ sβ₀ rfl
          simpa [s, cs.inv_simple] using h
        have htsβ_mul_u : (cs.reflectionOfPosRoot sβ₀).val * u = s * (tβ * u') := by
          rw [htsβ_eq]
          dsimp only [u', s]
          group
        rcases cs.length_simple_mul (tβ * u') i with hcase1 | hcase2
        · -- Case 1: `s(β)` is directly a short inversion of `u`.
          refine cs.subset_twoClosure _ (cs.mem_shortInversions.mpr ⟨hsβ_pos, ?_⟩)
          change cs.length ((cs.reflectionOfPosRoot sβ₀).val * u) + 1 = cs.length u
          rw [htsβ_mul_u]
          dsimp only [s] at *
          omega
        · -- Case 2: dihedral Bruhat-chain reduction.
          change cs.length (s * (tβ * u')) + 1 = cs.length (tβ * u') at hcase2
          set z := s * (tβ * u')
          have hsz : s * z = tβ * u' := by
            dsimp only [z, s]; exact cs.simple_mul_simple_cancel_left i
          have htsz : tβ * (s * z) = u' := by
            rw [hsz, ← mul_assoc, htβR.mul_self, one_mul]
          have hstsz : s * (tβ * (s * z)) = u := by
            rw [htsz]; dsimp only [u', s]; exact cs.simple_mul_simple_cancel_left i
          have hz_len : cs.length z + 3 = cs.length u := by omega
          have hB1 : cs.BruhatLT z (s * z) :=
            cs.bruhatLT_iff.mpr ⟨(cs.bruhatStep_simple_mul i (by
              change cs.length z < cs.length (s * z); rw [hsz]; omega)).bruhatLE,
              fun heq ↦ by have := congrArg cs.length heq; rw [hsz] at this; omega⟩
          have hB2 : cs.BruhatLT (s * z) (tβ * (s * z)) :=
            cs.bruhatLT_iff.mpr ⟨(cs.bruhatStep_mul_left htβR (by
              rw [htsz, hsz]; omega)).bruhatLE,
              fun heq ↦ by have := congrArg cs.length heq; rw [htsz, hsz] at this; omega⟩
          have hB3 : cs.BruhatLT (tβ * (s * z)) (s * (tβ * (s * z))) :=
            cs.bruhatLT_iff.mpr ⟨(cs.bruhatStep_simple_mul i (by
              change cs.length (tβ * (s * z)) < cs.length (s * (tβ * (s * z)))
              rw [hstsz, htsz]; omega)).bruhatLE,
              fun heq ↦ by have := congrArg cs.length heq; rw [hstsz, htsz] at this; omega⟩
          have hcov_sz : cs.length (tβ * (s * z)) = cs.length (s * z) + 1 := by
            rw [htsz, hsz]; omega
          set H := cs.maxDihedralSubgroup (Finsupp.single i 1) β
          have hH : cs.IsMaxDihedralReflectionSubgroup H :=
            cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup
              (cs.posGeometricRoots_subset_geometricRoots (cs.single_mem_posGeometricRoots i))
              (cs.posGeometricRoots_subset_geometricRoots hβ_pos)
              (cs.not_collinear_of_posGeometricRoots_ne
                (cs.single_mem_posGeometricRoots i) hβ_pos hβ_ne.symm)
          have hcan : cs.canonicalGenerators H = {s, tβ} :=
            (cs.canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain β₀ hB1 hB2 hB3 hcov_sz).1
          have hst_ne : s ≠ tβ := fun heq ↦ hβ_ne (by
            have hsingle := cs.reflectionOfPosRoot_single i
            have := cs.reflectionOfPosRoot.injective (Subtype.ext (heq.symm.trans hsingle.symm))
            exact congrArg Subtype.val this)
          have hs_can : s ∈ cs.canonicalGenerators H := by rw [hcan]; simp
          have ht_can : tβ ∈ cs.canonicalGenerators H := by rw [hcan]; simp
          have hsH_mem : s ∈ H := (cs.mem_canonicalGenerators.mp hs_can).2.1
          have htH_mem : tβ ∈ H := (cs.mem_canonicalGenerators.mp ht_can).2.1
          let csH := cs.reflectionSubgroupSystem hH.1.1
          let i_s : cs.canonicalGenerators H := ⟨s, hs_can⟩
          let i_t : cs.canonicalGenerators H := ⟨tβ, ht_can⟩
          have his_ne : i_s ≠ i_t := fun h ↦ hst_ne (congrArg Subtype.val h)
          have hB_H : ∀ k : cs.canonicalGenerators H, k = i_s ∨ k = i_t := fun k ↦ by
            have hk : k.val ∈ ({s, tβ} : Set W) := hcan ▸ k.property
            rcases hk with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
          let sH : H := csH.simple i_s
          let tH : H := csH.simple i_t
          have hsH_val : sH.val = s := cs.reflectionSubgroupSystem_simple hH.1.1 i_s
          have htH_val : tH.val = tβ := cs.reflectionSubgroupSystem_simple hH.1.1 i_t
          obtain ⟨⟨h_u, ⟨x, hx⟩⟩, hu_coset, -⟩ :=
            cs.existsUnique_mul_mem_minRightCosetReps hH.1.1 u
          dsimp only at hu_coset
          set h_z : H := sH * (tH * (sH * h_u))
          have hz_coset : h_z.val * x = z := by
            simp only [h_z, Subgroup.coe_mul, hsH_val, htH_val, mul_assoc, hu_coset]
            dsimp only [z, u']
          have hstep1 : csH.length (sH * h_u) + 1 = csH.length h_u := by
            have hlt : csH.length (sH * h_u) < csH.length h_u :=
              (cs.length_mul_lt_iff_reflectionSubgroupSystem hH.1.1 h_u hx
                (csH.isReflection_simple i_s)).mp (by
                  rw [hsH_val, hu_coset]; change cs.length u' < cs.length u; omega)
            rcases csH.length_simple_mul h_u i_s with h | h <;>
              [ (change csH.length (sH * h_u) = _ at h; omega); exact h ]
          have hstep2 : csH.length (tH * (sH * h_u)) + 1 = csH.length (sH * h_u) := by
            have hlt : csH.length (tH * (sH * h_u)) < csH.length (sH * h_u) :=
              (cs.length_mul_lt_iff_reflectionSubgroupSystem hH.1.1 (sH * h_u) hx
                (csH.isReflection_simple i_t)).mp (by
                  have hm1 : (sH * h_u).val * x = u' := by
                    rw [Subgroup.coe_mul, hsH_val, mul_assoc, hu_coset]
                  rw [htH_val, hm1]; omega)
            rcases csH.length_simple_mul (sH * h_u) i_t with h | h <;>
              [ (change csH.length (tH * (sH * h_u)) = _ at h; omega); exact h ]
          have hstep3 : csH.length h_z + 1 = csH.length (tH * (sH * h_u)) := by
            have hlt : csH.length h_z < csH.length (tH * (sH * h_u)) :=
              (cs.length_mul_lt_iff_reflectionSubgroupSystem hH.1.1 (tH * (sH * h_u)) hx
                (csH.isReflection_simple i_s)).mp (by
                  have hm2 : (tH * (sH * h_u)).val * x = tβ * u' := by
                    rw [Subgroup.coe_mul, Subgroup.coe_mul, htH_val, hsH_val,
                      mul_assoc, mul_assoc, hu_coset]
                  rw [hsH_val, hm2]; change cs.length z < cs.length (tβ * u'); omega)
            rcases csH.length_simple_mul (tH * (sH * h_u)) i_s with h | h <;>
              [ (change csH.length h_z = _ at h; omega); exact h ]
          have hlen_hu_hz : csH.length h_u = csH.length h_z + 3 := by omega
          have hshort_of_csH : ∀ (γ₀ : cs.posGeometricRoots)
              (hγH : (cs.reflectionOfPosRoot γ₀).val ∈ H),
              csH.length (⟨(cs.reflectionOfPosRoot γ₀).val, hγH⟩ * h_u) + 1 = csH.length h_u →
              γ₀.val ∈ cs.shortInversions u := by
            intro γ₀ hγH hlen_γ
            set tγH : H := ⟨(cs.reflectionOfPosRoot γ₀).val, hγH⟩
            have hlt_lo : csH.length h_z < csH.length (tγH * h_u) := by omega
            have hlt_hi : csH.length (tγH * h_u) < csH.length h_u := by omega
            have hb_lo := cs.bruhatLT_mul_of_reflectionSubgroupSystem hH.1.1 hx
              (csH.rankTwo_bruhatLT_of_length_lt his_ne hB_H hlt_lo)
            have hb_hi := cs.bruhatLT_mul_of_reflectionSubgroupSystem hH.1.1 hx
              (csH.rankTwo_bruhatLT_of_length_lt his_ne hB_H hlt_hi)
            have hm_γ : (tγH * h_u).val * x = (cs.reflectionOfPosRoot γ₀).val * u := by
              rw [Subgroup.coe_mul, mul_assoc, hu_coset]
            rw [hz_coset, hm_γ] at hb_lo
            rw [hm_γ, hu_coset] at hb_hi
            have hl_lo := (cs.bruhatLT_iff.mp hb_lo).1.length_lt_of_ne (cs.bruhatLT_iff.mp hb_lo).2
            have hl_hi := (cs.bruhatLT_iff.mp hb_hi).1.length_lt_of_ne (cs.bruhatLT_iff.mp hb_hi).2
            have hmod := cs.length_mul_mod_two (cs.reflectionOfPosRoot γ₀).val u
            have hod := cs.length_reflectionOfPosRoot_eq_two_mul_rootDepth_add_one γ₀
            have hlen_u_γ : cs.length ((cs.reflectionOfPosRoot γ₀).val * u) + 1 = cs.length u := by
              omega
            exact cs.mem_shortInversions.mpr ⟨γ₀.property, hlen_u_γ⟩
          have hΔ : cs.canonicalSimpleRoots H = {Finsupp.single i 1, β} := by
            ext γ
            simp only [cs.mem_canonicalSimpleRoots, hcan, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨hγ_pos, hγ_c⟩ ↦ ?_, ?_⟩
            · rcases hγ_c with h | h
              · left
                exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective
                  (Subtype.ext (h.trans (cs.reflectionOfPosRoot_single i).symm)))
              · right
                exact congrArg Subtype.val (cs.reflectionOfPosRoot.injective (Subtype.ext h))
            · rintro (rfl | rfl)
              · exact ⟨cs.single_mem_posGeometricRoots i,
                  Or.inl (cs.reflectionOfPosRoot_single i)⟩
              · exact ⟨hβ_pos, Or.inr rfl⟩
          have hsβ_sub : sβ₀.val ∈ cs.posSubRoots H :=
            ⟨hsβ_pos, by rw [htsβ_eq]; exact mul_mem (mul_mem hsH_mem htH_mem) hsH_mem⟩
          by_cases ht_desc : csH.IsLeftDescent h_u i_t
          · -- Subcase 2a: both generators of `csH` are left descents of `h_u`.
            have ht_len : csH.length (⟨(cs.reflectionOfPosRoot β₀).val, htH_mem⟩ * h_u) + 1 =
                csH.length h_u := by
              have h := csH.isLeftDescent_iff.mp ht_desc
              have heq : (⟨(cs.reflectionOfPosRoot β₀).val, htH_mem⟩ : H) = csH.simple i_t :=
                Subtype.ext htH_val.symm
              rwa [heq]
            have hβ_short_u : β ∈ cs.shortInversions u := hshort_of_csH β₀ htH_mem ht_len
            have hsβ_cone : sβ₀.val ∈ cs.rootCone {Finsupp.single i 1, β} :=
              ⟨hsβ_pos, hΔ ▸ cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1 hsβ_sub⟩
            exact ((cs.isTwoClosed_def _).mp hcl_closed).2 hsingle_cl
              (cs.subset_twoClosure _ hβ_short_u) hsβ_cone
          · -- Subcase 2b: `i_s` is the unique left descent of `h_u` in `csH`.
            have hu_H_ne : h_u ≠ 1 := fun h1 ↦ by
              rw [h1, csH.length_one] at hlen_hu_hz; omega
            obtain ⟨α₁, hα₁Δ, δ, hδH, hcone_hu⟩ :=
              cs.exists_rootInversions_inter_posSubRoots_eq_rootCone hH hu_H_ne
            have hβ_not_inv_hu : β ∉ cs.rootInversions h_u.val := fun hβ_inv ↦ by
              have ht_in : tβ ∈ cs.subLeftInversions H h_u.val :=
                cs.mem_subLeftInversions.mpr
                  ⟨(cs.mem_leftInversions_reflectionOfPosRoot_iff h_u.val β₀).mpr hβ_inv, htH_mem⟩
              rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 h_u] at ht_in
              obtain ⟨r, hr_inv, hr_val⟩ := ht_in
              have hr_eq : r = csH.simple i_t := Subtype.ext (hr_val.trans htH_val.symm)
              rw [hr_eq, csH.mem_leftInversions, csH.isLeftInversion_simple_iff_isLeftDescent]
                at hr_inv
              exact ht_desc hr_inv
            have hα₁_mem : α₁ ∈ cs.rootInversions h_u.val ∩ cs.posSubRoots H := by
              rw [hcone_hu]
              exact cs.subset_rootCone
                (Set.pair_subset (cs.canonicalSimpleRoots_subset_posGeometricRoots H hα₁Δ) hδH.1)
                (Set.mem_insert _ _)
            have hα₁_eq : α₁ = Finsupp.single i 1 := by
              rcases (hΔ ▸ hα₁Δ : α₁ ∈ ({Finsupp.single i 1, β} : Set (B →₀ ℝ))) with h | h
              · exact h
              · exact absurd (h ▸ hα₁_mem.1) hβ_not_inv_hu
            obtain ⟨c, hcR⟩ := csH.exists_rightDescent_of_ne_one hu_H_ne
            let γc : cs.posGeometricRoots :=
              cs.reflectionOfPosRoot.symm ⟨c.val, (cs.mem_canonicalGenerators.mp c.property).1⟩
            have hγc_coe : (cs.reflectionOfPosRoot γc).val = c.val := by simp [γc]
            have hγcΔ : γc.val ∈ cs.canonicalSimpleRoots H :=
              (cs.mem_canonicalSimpleRoots_iff γc).mpr (hγc_coe.symm ▸ c.property)
            have hex_d : ∃ γd : cs.posGeometricRoots,
                γd.val ∈ cs.canonicalSimpleRoots H ∧ γc.val ≠ γd.val ∧
                cs.canonicalSimpleRoots H = {γc.val, γd.val} := by
              rcases (hΔ ▸ hγcΔ : γc.val ∈ ({Finsupp.single i 1, β} : Set (B →₀ ℝ))) with h | h
              · exact ⟨β₀, hΔ.symm ▸ Or.inr rfl, h ▸ hβ_ne.symm, by rw [hΔ, h]⟩
              · exact ⟨⟨Finsupp.single i 1, cs.single_mem_posGeometricRoots i⟩,
                  hΔ.symm ▸ Or.inl rfl, h ▸ hβ_ne, by rw [hΔ, h, Set.pair_comm]⟩
            obtain ⟨γd, hγdΔ, hcd_ne, hΔ_cd⟩ := hex_d
            have hc_inv_uinv : γc.val ∈ cs.rootInversions h_u.val⁻¹ := by
              have hcL : csH.IsLeftDescent h_u⁻¹ c := csH.isLeftDescent_inv_iff.mpr hcR
              have hc_sub : c.val ∈ cs.subLeftInversions H (h_u⁻¹).val := by
                rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 h_u⁻¹]
                exact ⟨csH.simple c, csH.mem_leftInversions.mpr ⟨csH.isReflection_simple c,
                  by have := csH.isLeftDescent_iff.mp hcL; omega⟩,
                  cs.reflectionSubgroupSystem_simple hH.1.1 c⟩
              exact (cs.mem_leftInversions_reflectionOfPosRoot_iff h_u.val⁻¹ γc).mp
                (hγc_coe.symm ▸ (cs.mem_subLeftInversions.mp hc_sub).1)
            have hhu_γc_neg : cs.geometricRepresentation h_u.val γc.val < 0 := by
              have h := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hc_inv_uinv).2).2
              rwa [inv_inv] at h
            set δ' := -cs.geometricRepresentation h_u.val γc.val
            have hδ'_pos : δ' ∈ cs.posGeometricRoots :=
              cs.mem_posGeometricRoots.mpr
                ⟨cs.neg_mem_geometricRoots_iff.mpr
                  ((cs.geometricRepresentation_apply_mem_geometricRoots_iff h_u.val).mpr
                    (cs.mem_posGeometricRoots.mp γc.property).1),
                  neg_pos.mpr hhu_γc_neg⟩
            let δ'₀ : cs.posGeometricRoots := ⟨δ', hδ'_pos⟩
            have htδ'_eq : (cs.reflectionOfPosRoot δ'₀).val = h_u.val * c.val * h_u.val⁻¹ := by
              rw [← hγc_coe]
              exact cs.reflectionOfPosRoot_neg_geometricRepresentation γc δ'₀ rfl
            have hδ'H : δ' ∈ cs.posSubRoots H :=
              ⟨hδ'_pos, by
                rw [htδ'_eq]
                exact mul_mem (mul_mem h_u.property (cs.mem_canonicalGenerators.mp c.property).2.1)
                  (inv_mem h_u.property)⟩
            have hδ'_inv : δ' ∈ cs.rootInversions h_u.val := by
              refine cs.mem_rootInversions.mpr ⟨hδ'_pos, cs.mem_negGeometricRoots.mpr ⟨?_, ?_⟩⟩
              · exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff h_u.val⁻¹).mpr
                  (cs.mem_posGeometricRoots.mp hδ'_pos).1
              · simp only [δ', map_neg, Representation.inv_self_apply]
                exact neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp γc.property).2
            have hδ'_cone : δ' ∈ cs.rootCone {α₁, δ} := by
              rw [← hcone_hu]; exact ⟨hδ'_inv, hδ'H⟩
            -- Helper: for any `ξ ∈ I(h_u) ∩ Φ⁺_H`, `-h_u⁻¹(ξ) ∈ Φ⁺_H`.
            have hneg_sub : ∀ {ξ : B →₀ ℝ}, ξ ∈ cs.rootInversions h_u.val ∩ cs.posSubRoots H →
                -cs.geometricRepresentation h_u.val⁻¹ ξ ∈ cs.posSubRoots H := by
              intro ξ ⟨hξ_inv, hξ_sub⟩
              have hξ_neg := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hξ_inv).2).2
              have hpos : -cs.geometricRepresentation h_u.val⁻¹ ξ ∈ cs.posGeometricRoots :=
                cs.mem_posGeometricRoots.mpr
                  ⟨cs.neg_mem_geometricRoots_iff.mpr
                    ((cs.geometricRepresentation_apply_mem_geometricRoots_iff h_u.val⁻¹).mpr
                      (cs.mem_posGeometricRoots.mp hξ_sub.1).1),
                    neg_pos.mpr hξ_neg⟩
              refine ⟨hpos, ?_⟩
              have ht_eq := cs.reflectionOfPosRoot_neg_geometricRepresentation ⟨ξ, hξ_sub.1⟩
                ⟨_, hpos⟩ rfl
              rw [ht_eq, inv_inv]
              exact mul_mem (mul_mem (inv_mem h_u.property) hξ_sub.2) h_u.property
            have hδ_mem : δ ∈ cs.rootInversions h_u.val ∩ cs.posSubRoots H := by
              rw [hcone_hu]
              exact cs.subset_rootCone
                (Set.pair_subset (cs.canonicalSimpleRoots_subset_posGeometricRoots H hα₁Δ) hδH.1)
                (Set.mem_insert_of_mem _ rfl)
            have hδ'_ne_α₁ : δ' ≠ α₁ := by
              intro hδ'_eq_α₁
              let v : H := sH * h_u
              have hv_ne : v⁻¹ ≠ 1 := fun hv1 ↦ by
                have hv_eq : sH * h_u = 1 := inv_eq_one.mp hv1
                rw [hv_eq, csH.length_one] at hstep1; omega
              obtain ⟨k, hkL⟩ := csH.exists_leftDescent_of_ne_one hv_ne
              let γk : cs.posGeometricRoots :=
                cs.reflectionOfPosRoot.symm ⟨k.val, (cs.mem_canonicalGenerators.mp k.property).1⟩
              have hγk_coe : (cs.reflectionOfPosRoot γk).val = k.val := by simp [γk]
              have hγkΔ : γk.val ∈ cs.canonicalSimpleRoots H :=
                (cs.mem_canonicalSimpleRoots_iff γk).mpr (hγk_coe.symm ▸ k.property)
              have hk_inv : γk.val ∈ cs.rootInversions v.val⁻¹ := by
                have hk_sub : k.val ∈ cs.subLeftInversions H (v⁻¹).val := by
                  rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 v⁻¹]
                  exact ⟨csH.simple k, csH.mem_leftInversions.mpr ⟨csH.isReflection_simple k,
                    by have := csH.isLeftDescent_iff.mp hkL; omega⟩,
                    cs.reflectionSubgroupSystem_simple hH.1.1 k⟩
                exact (cs.mem_leftInversions_reflectionOfPosRoot_iff v.val⁻¹ γk).mp
                  (hγk_coe.symm ▸ (cs.mem_subLeftInversions.mp hk_sub).1)
              have hv_γk_neg : cs.geometricRepresentation v.val γk.val < 0 := by
                have h := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hk_inv).2).2
                rwa [inv_inv] at h
              have hv_val : v.val = s * h_u.val := by
                change (sH * h_u).val = s * h_u.val; rw [Subgroup.coe_mul, hsH_val]
              have hhu_γc_eq : cs.geometricRepresentation h_u.val γc.val = -Finsupp.single i 1 := by
                have := congrArg Neg.neg hδ'_eq_α₁
                simpa [δ', hα₁_eq] using this
              rcases (hΔ_cd ▸ hγkΔ : γk.val ∈ ({γc.val, γd.val} : Set (B →₀ ℝ))) with hkc | hkd
              · rw [hkc, hv_val, map_mul, mul_apply_eq_comp, hhu_γc_eq, map_neg,
                  cs.geometricRepresentation_simple i, M.geometricReflection_apply_single_self,
                  neg_neg] at hv_γk_neg
                exact lt_asymm (cs.mem_posGeometricRoots.mp (cs.single_mem_posGeometricRoots i)).2
                  hv_γk_neg
              · rw [hkd] at hv_γk_neg
                have hroot_d : cs.geometricRepresentation h_u.val γd.val ∈ cs.geometricRoots :=
                  (cs.geometricRepresentation_apply_mem_geometricRoots_iff h_u.val).mpr
                    (cs.mem_posGeometricRoots.mp γd.property).1
                rcases cs.pos_or_neg_of_mem_geometricRoots hroot_d with hd_pos | hd_neg
                · have hd_p : cs.geometricRepresentation h_u.val γd.val ∈ cs.posGeometricRoots :=
                    cs.mem_posGeometricRoots.mpr ⟨hroot_d, hd_pos⟩
                  have hd_ne_single : cs.geometricRepresentation h_u.val γd.val ≠
                      Finsupp.single i 1 := fun heq ↦ by
                    have h1 := congrArg (cs.geometricRepresentation h_u.val⁻¹) heq
                    have h2 := congrArg (cs.geometricRepresentation h_u.val⁻¹) hhu_γc_eq
                    simp only [Representation.inv_self_apply, map_neg] at h1 h2
                    rw [← h1] at h2
                    exact lt_asymm (cs.mem_posGeometricRoots.mp γc.property).2
                      (h2 ▸ neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp γd.property).2)
                  have hsv_pos : cs.geometricRepresentation v.val γd.val ∈ cs.posGeometricRoots :=
                      by
                    have himg := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo
                      ⟨hd_p, hd_ne_single⟩
                    rw [← cs.geometricRepresentation_simple i] at himg
                    rw [hv_val, map_mul, mul_apply_eq_comp]
                    exact himg.1
                  exact lt_asymm (cs.mem_posGeometricRoots.mp hsv_pos).2 hv_γk_neg
                · -- Both `γc` and `γd` go negative under `h_u`, so `h_u⁻¹` has both left descents.
                  have hd_all : ∀ g : cs.canonicalGenerators H, csH.IsLeftDescent h_u⁻¹ g := by
                    intro g
                    let ξ :=
                      cs.reflectionOfPosRoot.symm ⟨g.val,
                          (cs.mem_canonicalGenerators.mp g.property).1⟩
                    have hξ : (cs.reflectionOfPosRoot ξ).val = g.val := by simp [ξ]
                    have hξΔ : ξ.val ∈ cs.canonicalSimpleRoots H :=
                      (cs.mem_canonicalSimpleRoots_iff ξ).mpr (hξ.symm ▸ g.property)
                    have hξ_neg : cs.geometricRepresentation h_u.val ξ.val < 0 := by
                      rcases (hΔ_cd ▸ hξΔ : ξ.val ∈ ({γc.val, γd.val} : Set (B →₀ ℝ))) with h | h
                      · exact h ▸ hhu_γc_neg
                      · exact h ▸ hd_neg
                    have hξ_inv : ξ.val ∈ cs.rootInversions h_u.val⁻¹ :=
                      cs.mem_rootInversions.mpr ⟨ξ.property, cs.mem_negGeometricRoots.mpr
                        ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff (h_u.val⁻¹)⁻¹).mpr
                          (cs.mem_posGeometricRoots.mp ξ.property).1, by simpa using hξ_neg⟩⟩
                    have hg_sub : g.val ∈ cs.subLeftInversions H (h_u⁻¹).val :=
                      cs.mem_subLeftInversions.mpr
                        ⟨hξ ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff h_u.val⁻¹ ξ).mpr
                            hξ_inv,
                          (cs.mem_canonicalGenerators.mp g.property).2.1⟩
                    rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 h_u⁻¹]
                      at hg_sub
                    obtain ⟨r, hr_inv, hr_val⟩ := hg_sub
                    have hr_eq : r = csH.simple g :=
                      Subtype.ext (hr_val.trans (cs.reflectionSubgroupSystem_simple hH.1.1 g).symm)
                    rw [hr_eq, csH.mem_leftInversions, csH.isLeftInversion_simple_iff_isLeftDescent]
                      at hr_inv
                    exact hr_inv
                  exact ht_desc (csH.rankTwo_isLeftDescent_of_inv_both hB_H
                    (hd_all i_s) (hd_all i_t))
            -- Deduce `δ = δ'` from `δ' ∈ rootCone {α₁, δ}` via `-h_u⁻¹`.
            have hδ_eq_δ' : δ = δ' := by
              obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hδ'_cone.2
              have hb_pos : 0 < (b : ℝ) := by
                rcases eq_or_lt_of_le (NNReal.coe_nonneg b) with hb0 | hbp
                · exfalso
                  have hcol : δ' = (a : ℝ) • α₁ := by
                    change (a : ℝ) • α₁ + (b : ℝ) • δ = δ' at hab
                    rw [← hb0, zero_smul, add_zero] at hab
                    exact hab.symm
                  exact cs.not_collinear_of_posGeometricRoots_ne
                    (cs.canonicalSimpleRoots_subset_posGeometricRoots H hα₁Δ) hδ'_pos
                    hδ'_ne_α₁.symm ⟨(a : ℝ), hcol⟩
                · exact hbp
              let ξ₁ := -cs.geometricRepresentation h_u.val⁻¹ α₁
              let ξ₂ := -cs.geometricRepresentation h_u.val⁻¹ δ
              have hξ₁_span : ξ₁ ∈ Submodule.span ℝ≥0 ({γc.val, γd.val} : Set (B →₀ ℝ)) :=
                hΔ_cd ▸ cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1
                  (hneg_sub hα₁_mem)
              have hξ₂_span : ξ₂ ∈ Submodule.span ℝ≥0 ({γc.val, γd.val} : Set (B →₀ ℝ)) :=
                hΔ_cd ▸ cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1
                  (hneg_sub hδ_mem)
              obtain ⟨p₁, q₁, hpq₁⟩ := Submodule.mem_span_pair.mp hξ₁_span
              obtain ⟨p₂, q₂, hpq₂⟩ := Submodule.mem_span_pair.mp hξ₂_span
              have hγc_lin : γc.val = (a : ℝ) • ξ₁ + (b : ℝ) • ξ₂ := by
                have happ := congrArg (fun v ↦ -cs.geometricRepresentation h_u.val⁻¹ v) hab
                change -cs.geometricRepresentation h_u.val⁻¹ ((a : ℝ) • α₁ + (b : ℝ) • δ) =
                  -cs.geometricRepresentation h_u.val⁻¹ δ' at happ
                have hrhs : -cs.geometricRepresentation h_u.val⁻¹ δ' = γc.val := by
                  simp [δ', map_neg, Representation.inv_self_apply]
                rw [hrhs, map_add, map_smul, map_smul, neg_add, ← smul_neg, ← smul_neg] at happ
                exact happ.symm
              change (p₁ : ℝ) • γc.val + (q₁ : ℝ) • γd.val = ξ₁ at hpq₁
              change (p₂ : ℝ) • γc.val + (q₂ : ℝ) • γd.val = ξ₂ at hpq₂
              rw [← hpq₁, ← hpq₂] at hγc_lin
              have hq_zero : (a : ℝ) * (q₁ : ℝ) + (b : ℝ) * (q₂ : ℝ) = 0 := by
                by_contra hq_nz
                refine cs.not_collinear_of_posGeometricRoots_ne γc.property γd.property hcd_ne
                  ⟨(1 - (a : ℝ) * (p₁ : ℝ) - (b : ℝ) * (p₂ : ℝ)) /
                    ((a : ℝ) * (q₁ : ℝ) + (b : ℝ) * (q₂ : ℝ)), ?_⟩
                have hrel : ((a : ℝ) * (q₁ : ℝ) + (b : ℝ) * (q₂ : ℝ)) • γd.val =
                    (1 - (a : ℝ) * (p₁ : ℝ) - (b : ℝ) * (p₂ : ℝ)) • γc.val := by
                  calc ((a : ℝ) * (q₁ : ℝ) + (b : ℝ) * (q₂ : ℝ)) • γd.val
                      = ((a : ℝ) • ((p₁ : ℝ) • γc.val + (q₁ : ℝ) • γd.val) +
                          (b : ℝ) • ((p₂ : ℝ) • γc.val + (q₂ : ℝ) • γd.val)) -
                          ((a : ℝ) * (p₁ : ℝ) + (b : ℝ) * (p₂ : ℝ)) • γc.val := by module
                    _ = γc.val - ((a : ℝ) * (p₁ : ℝ) + (b : ℝ) * (p₂ : ℝ)) • γc.val := by
                        rw [← hγc_lin]
                    _ = (1 - (a : ℝ) * (p₁ : ℝ) - (b : ℝ) * (p₂ : ℝ)) • γc.val := by module
                have := congrArg (fun v ↦ ((a : ℝ) * (q₁ : ℝ) + (b : ℝ) * (q₂ : ℝ))⁻¹ • v) hrel
                simpa [smul_smul, inv_mul_cancel₀ hq_nz, div_eq_inv_mul, mul_comm] using this
              have haq₁ : 0 ≤ (a : ℝ) * (q₁ : ℝ) :=
                mul_nonneg (NNReal.coe_nonneg a) (NNReal.coe_nonneg q₁)
              have hbq₂ : (b : ℝ) * (q₂ : ℝ) = 0 :=
                le_antisymm (by linarith) (mul_nonneg hb_pos.le (NNReal.coe_nonneg q₂))
              have hq₂ : (q₂ : ℝ) = 0 := (mul_eq_zero.mp hbq₂).resolve_left hb_pos.ne'
              have hξ₂_col : ξ₂ = (p₂ : ℝ) • γc.val := by
                rw [← hpq₂, hq₂, zero_smul, add_zero]
              have hξ₂_eq : ξ₂ = γc.val := by
                by_contra hne_ξ
                exact cs.not_collinear_of_posGeometricRoots_ne γc.property (hneg_sub hδ_mem).1
                  (Ne.symm hne_ξ) ⟨(p₂ : ℝ), hξ₂_col⟩
              have hact := congrArg (fun v ↦ -cs.geometricRepresentation h_u.val v) hξ₂_eq
              simpa [ξ₂, δ', map_neg, Representation.self_inv_apply] using hact
            have htδ'_len :
                csH.length (⟨(cs.reflectionOfPosRoot δ'₀).val, hδ'H.2⟩ * h_u) + 1 =
                  csH.length h_u := by
              have hmul_c : (⟨(cs.reflectionOfPosRoot δ'₀).val, hδ'H.2⟩ : H) * h_u =
                  h_u * csH.simple c := by
                apply Subtype.ext
                rw [Subgroup.coe_mul, Subgroup.coe_mul, htδ'_eq,
                  cs.reflectionSubgroupSystem_simple hH.1.1 c]
                group
              rw [hmul_c]
              exact csH.isRightDescent_iff.mp hcR
            have hδ'_short_u : δ' ∈ cs.shortInversions u := hshort_of_csH δ'₀ hδ'H.2 htδ'_len
            have hsβ_inv_u : sβ₀.val ∈ cs.rootInversions u := by
              rw [hinv_u]; exact Set.mem_insert_of_mem _ ⟨β, hβ_u', rfl⟩
            have hsβ_inv_hu : sβ₀.val ∈ cs.rootInversions h_u.val ∩ cs.posSubRoots H := by
              rw [← cs.rootInversions_mul_inter_posSubRoots h_u.property hx, hu_coset]
              exact ⟨hsβ_inv_u, hsβ_sub⟩
            rw [hcone_hu, hα₁_eq, hδ_eq_δ'] at hsβ_inv_hu
            exact ((cs.isTwoClosed_def _).mp hcl_closed).2 hsingle_cl
              (cs.subset_twoClosure _ hδ'_short_u) hsβ_inv_hu
      have hu'_sub_A : cs.rootInversions u' ⊆ A := by
        rw [← ih_u']
        exact cs.twoClosure_minimal hshort_sub_A hA_closed
      intro ξ hξ
      rw [hinv_u] at hξ
      rcases hξ with rfl | ⟨γ, hγ, rfl⟩
      · exact hsingle_cl
      · exact (hu'_sub_A hγ).2

/-- **Dyer (2019), Lemma 1.7**: for every element `u : W` of an arbitrary Coxeter system, the
`2`-closure of the short inversion set `cs.shortInversions u` (`E₋(u)`) equals
`cs.rootInversions u` (`I(u)`). -/
theorem twoClosure_shortInversions_eq (u : W) :
    cs.twoClosure (cs.shortInversions u) = cs.rootInversions u :=
  Set.Subset.antisymm
    (cs.twoClosure_minimal (cs.shortInversions_subset_rootInversions u)
      (cs.isTwoClosed_rootInversions u))
    (rootInversions_subset_twoClosure_shortInversions cs (cs.length u) u rfl)

/-- **Dyer's lower `2`-closure generation criterion**: for any `A : Set (B →₀ ℝ)` and `u : W`,
`cs.twoClosure A = cs.rootInversions u` if and only if
`cs.shortInversions u ⊆ A ∧ A ⊆ cs.rootInversions u`. -/
theorem twoClosure_eq_rootInversions_iff {A : Set (B →₀ ℝ)} {u : W} :
    cs.twoClosure A = cs.rootInversions u ↔
      cs.shortInversions u ⊆ A ∧ A ⊆ cs.rootInversions u := by
  refine ⟨fun h ↦ ?_, fun ⟨hsub_short, hsub_inv⟩ ↦ ?_⟩
  · have hA_sub : A ⊆ cs.rootInversions u := h ▸ cs.subset_twoClosure A
    refine ⟨fun α hα ↦ ?_, hA_sub⟩
    by_contra hnotA
    have hα_inv : α ∈ cs.rootInversions u := cs.shortInversions_subset_rootInversions u hα
    have hnot_cone : α ∉ cs.rootCone (cs.rootInversions u \ {α}) :=
      cs.notMem_rootCone_sdiff_of_mem_shortInversions hα
    have hdiff_cl : cs.IsTwoClosed (cs.rootInversions u \ {α}) := by
      rw [cs.isTwoClosed_def]
      refine ⟨Set.sdiff_subset.trans (cs.rootInversions_subset_posGeometricRoots u), ?_⟩
      intro x y hx hy z hz
      have hz_cone : z ∈ cs.rootCone (cs.rootInversions u \ {α}) :=
        cs.rootCone_mono (Set.pair_subset hx hy) hz
      refine ⟨((cs.isTwoClosed_def _).mp (cs.isTwoClosed_rootInversions u)).2 hx.1 hy.1 hz,
        fun hza ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hza
      exact hnot_cone (hza ▸ hz_cone)
    have hA_diff : A ⊆ cs.rootInversions u \ {α} := fun x hx ↦
      ⟨hA_sub hx, fun hxa ↦ hnotA (Set.mem_singleton_iff.mp hxa ▸ hx)⟩
    have hcl_sub : cs.twoClosure A ⊆ cs.rootInversions u \ {α} :=
      cs.twoClosure_minimal hA_diff hdiff_cl
    rw [h] at hcl_sub
    exact (hcl_sub hα_inv).2 rfl
  · apply Set.Subset.antisymm
    · exact cs.twoClosure_minimal hsub_inv (cs.isTwoClosed_rootInversions u)
    · rw [← cs.twoClosure_shortInversions_eq u]
      exact cs.twoClosure_mono hsub_short

end ShortInversionClosure

/-! ### Upper-complement inversions, extreme rays, and identity two-closure -/

section UpperComplementInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- In any Coxeter system of finite rank (`[Finite B]`), the upper-complement inversion set
`cs.upperComplementInversions u` (`E₊(u)`) is finite for every `u : W`. -/
theorem finite_upperComplementInversions [Finite B] (u : W) :
    (cs.upperComplementInversions u).Finite := by
  let n := cs.length u + 1
  let f : (Fin n → B) → W := fun g ↦ cs.wordProd (List.ofFn g)
  let g : cs.upperComplementInversions u → W :=
    fun β ↦ (cs.reflectionOfPosRoot ⟨β.val,
        (cs.mem_upperComplementInversions.mp β.property).choose⟩).val * u
  have hrange : Set.range g ⊆ Set.range f := by
    rintro _ ⟨β, rfl⟩
    obtain ⟨ω, hω_red, hω_prod⟩ := cs.exists_isReduced (g β)
    have hω_len : ω.length = n := by
      rw [← hω_red.eq, ← hω_prod]
      exact (cs.mem_upperComplementInversions.mp β.property).choose_spec
    refine ⟨fun k : Fin n ↦ ω[k.val]'(by rw [hω_len]; exact k.isLt), ?_⟩
    dsimp only [f]
    have hofFn : List.ofFn (fun k : Fin n ↦ ω[k.val]'(by rw [hω_len]; exact k.isLt)) = ω := by
      apply List.ext_getElem (by rw [List.length_ofFn, hω_len])
      intro k hk₁ hk₂
      simp only [List.getElem_ofFn]
    rw [hofFn, ← hω_prod]
  have hfin_range : (Set.range g).Finite := (Set.finite_range f).subset hrange
  have hg_inj : Function.Injective g := by
    intro β₁ β₂ heq
    have ht_eq : (cs.reflectionOfPosRoot ⟨β₁.val,
        (cs.mem_upperComplementInversions.mp β₁.property).choose⟩).val =
        (cs.reflectionOfPosRoot ⟨β₂.val,
        (cs.mem_upperComplementInversions.mp β₂.property).choose⟩).val := mul_right_cancel heq
    have hroot_eq := cs.reflectionOfPosRoot.injective (Subtype.ext ht_eq)
    exact Subtype.ext (congrArg (fun z : cs.posGeometricRoots ↦ z.val) hroot_eq)
  have : Finite (Set.range g) := hfin_range.to_subtype
  have : Finite (cs.upperComplementInversions u) :=
    Finite.of_injective (Set.rangeFactorization g) (Set.rangeFactorization_injective.mpr hg_inj)
  exact Set.toFinite (cs.upperComplementInversions u)

/-- Every upper-complement inversion `β ∈ cs.upperComplementInversions u` (`E₊(u)`) is an extreme
generator of `cs.coRootInversions u` (`D(u)`): `β ∉ cs.rootCone (cs.coRootInversions u \ {β})`. -/
theorem notMem_rootCone_coRootInversions_sdiff_of_mem_upperComplementInversions
    {u : W} {β : B →₀ ℝ} (hβ : β ∈ cs.upperComplementInversions u) :
    β ∉ cs.rootCone (cs.coRootInversions u \ {β}) := by
  classical
  obtain ⟨hβ_pos, hv_len⟩ := cs.mem_upperComplementInversions.mp hβ
  let β₀ : cs.posGeometricRoots := ⟨β, hβ_pos⟩
  set tβ := (cs.reflectionOfPosRoot β₀).val
  have htβR : cs.IsReflection tβ := (cs.reflectionOfPosRoot β₀).property
  set v := tβ * u
  have hcov : cs.BruhatCovBy u v :=
    cs.bruhatCovBy_iff.mpr ⟨(cs.bruhatStep_mul_left htβR
      (by change cs.length u < cs.length v; omega)).bruhatLE, by omega⟩
  obtain ⟨ω, hω, hv_prod⟩ := cs.exists_isReduced v
  obtain ⟨I, hI_prod, -⟩ := (cs.existsUnique_eraseIdx_of_bruhatCovBy hcov hω hv_prod.symm)
  have hI_red : cs.IsReduced (ω.eraseIdx I.val) :=
    (cs.bruhatCovBy_wordProd_eraseIdx_iff hω I).mp (by rwa [hI_prod, ← hv_prod])
  set v₁ := cs.wordProd (ω.take I.val)
  set v₂ := cs.wordProd (ω.drop (I.val + 1))
  set i := ω[I.val]
  have hu_mul : u = v₁ * v₂ := by
    rw [← hI_prod]
    exact cs.wordProd_eraseIdx_eq_take_mul_drop ω I
  have hv₁_le_u : cs.RightWeakLE v₁ u := by
    rw [cs.rightWeakLE_iff]
    have hv₂_eq : v₁⁻¹ * u = v₂ := by rw [hu_mul, inv_mul_cancel_left]
    rw [hv₂_eq, (hω.take I.val).eq, (hω.drop (I.val + 1)).eq, ← hI_prod, hI_red.eq]
    have hlen_ω := I.isLt
    simp only [List.length_take, List.length_drop, List.length_eraseIdx, hlen_ω, ↓reduceIte]
    omega
  have htβ_conj : tβ = v₁ * cs.simple i * v₁⁻¹ := by
    have hconj := cs.wordProd_eq_conj_mul_wordProd_eraseIdx ω I
    rw [← hv_prod, hI_prod] at hconj
    exact mul_right_cancel hconj
  have hv₁i_pos : cs.geometricRepresentation v₁ (Finsupp.single i 1) ∈ cs.posGeometricRoots := by
    refine cs.rootInversions_subset_posGeometricRoots (cs.wordProd ω) ?_
    rw [cs.rootInversions_wordProd_of_isReduced hω]
    exact ⟨I, rfl⟩
  have hβ_eq : β = cs.geometricRepresentation v₁ (Finsupp.single i 1) := by
    have hr := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hv₁i_pos⟩) (u := v₁) (i := i) rfl
    have heq := cs.reflectionOfPosRoot.injective (Subtype.ext (htβ_conj.trans hr.symm))
    exact congrArg Subtype.val heq
  have hv₁inv_β : cs.geometricRepresentation v₁⁻¹ β = Finsupp.single i 1 := by
    rw [hβ_eq, Representation.inv_self_apply]
  have hco_sub : cs.coRootInversions u ⊆ cs.coRootInversions v₁ :=
    cs.rightWeakLE_iff_coRootInversions_subset.mp hv₁_le_u
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ (fun j : B ↦ if j = i then (0 : ℝ) else 1)
  have hφ_single : φ (Finsupp.single i 1) = 0 := by
    simp [φ]
  have hφ_pos : ∀ γ ∈ cs.coRootInversions u \ {β},
      0 < φ (cs.geometricRepresentation v₁⁻¹ γ) := by
    intro γ ⟨hγ_co, hγ_ne_β⟩
    obtain ⟨hγ_v₁_pos, hγ_v₁_not⟩ := cs.mem_coRootInversions.mp (hco_sub hγ_co)
    set η := cs.geometricRepresentation v₁⁻¹ γ
    have hη_root : η ∈ cs.geometricRoots :=
      (cs.geometricRepresentation_apply_mem_geometricRoots_iff v₁⁻¹).mpr
        (cs.mem_posGeometricRoots.mp hγ_v₁_pos).1
    have hη_pos : η ∈ cs.posGeometricRoots := by
      refine (cs.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hη_root).mpr fun hneg ↦ ?_
      exact hγ_v₁_not (cs.mem_rootInversions.mpr ⟨hγ_v₁_pos, hneg⟩)
    have hη_ne_single : η ≠ Finsupp.single i 1 := fun heq ↦ by
      apply hγ_ne_β
      rw [Set.mem_singleton_iff, hβ_eq]
      have := congrArg (cs.geometricRepresentation v₁) heq
      simpa [η, Representation.self_inv_apply] using this
    have hex_j : ∃ j ≠ i, 0 < η j := by
      by_contra hall
      push Not at hall
      have hη0 : 0 ≤ η := (cs.mem_posGeometricRoots.mp hη_pos).2.le
      have hcol : η = (η i) • Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, le_antisymm (hall j hji) (hη0 j)]
      exact cs.not_collinear_of_posGeometricRoots_ne
        (cs.single_mem_posGeometricRoots i) hη_pos hη_ne_single.symm ⟨η i, hcol⟩
    obtain ⟨j, hji, hηj⟩ := hex_j
    have hη0 : 0 ≤ η := (cs.mem_posGeometricRoots.mp hη_pos).2.le
    have hj_mem : j ∈ η.support := Finsupp.mem_support_iff.mpr hηj.ne'
    change 0 < η.sum (fun k c ↦ c • (if k = i then (0 : ℝ) else 1))
    rw [Finsupp.sum]
    refine lt_of_lt_of_le (b := η j • (if j = i then (0 : ℝ) else 1)) ?_
      (Finset.single_le_sum (f := fun k ↦ η k • (if k = i then (0 : ℝ) else 1))
        (fun k _ ↦ smul_nonneg (hη0 k) (by by_cases hki : k = i <;> simp [hki])) hj_mem)
    simp [hji, hηj]
  intro hβ_cone
  have hspan_ind : ∀ {x : B →₀ ℝ}, x ∈ Submodule.span ℝ≥0 (cs.coRootInversions u \ {β}) →
      cs.geometricRepresentation v₁⁻¹ x = 0 ∨ 0 < φ (cs.geometricRepresentation v₁⁻¹ x) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem γ hγ => exact Or.inr (hφ_pos γ hγ)
    | zero => exact Or.inl (map_zero _)
    | add x y _ _ hx hy =>
      rw [map_add]
      rcases hx with hx0 | hx_pos <;> rcases hy with hy0 | hy_pos
      · exact Or.inl (by rw [hx0, hy0, add_zero])
      · exact Or.inr (by rw [hx0, zero_add]; exact hy_pos)
      · exact Or.inr (by rw [hy0, add_zero]; exact hx_pos)
      · exact Or.inr (by rw [map_add]; linarith)
    | smul r x _ hx =>
      change cs.geometricRepresentation v₁⁻¹ ((r : ℝ) • x) = 0 ∨
        0 < φ (cs.geometricRepresentation v₁⁻¹ ((r : ℝ) • x))
      rw [map_smul]
      rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hr_pos
      · exact Or.inl (by rw [← hr0, zero_smul])
      · rcases hx with hx0 | hx_pos
        · exact Or.inl (by rw [hx0, smul_zero])
        · exact Or.inr (by rw [map_smul, smul_eq_mul]; exact mul_pos hr_pos hx_pos)
  rcases hspan_ind hβ_cone.2 with hzero | hpos_single
  · rw [hv₁inv_β] at hzero
    exact Finsupp.single_ne_zero.mpr one_ne_zero hzero
  · rw [hv₁inv_β, hφ_single] at hpos_single
    exact lt_irrefl 0 hpos_single

/-- Every conical generating subset `A ⊆ cs.coRootInversions u` (`cs.rootCone A = D(u)`) contains
all upper-complement inversions `cs.upperComplementInversions u` (`E₊(u)`). -/
theorem upperComplementInversions_subset_of_rootCone_eq_coRootInversions
    {A : Set (B →₀ ℝ)} {u : W} (hsub : A ⊆ cs.coRootInversions u)
    (hcone : cs.rootCone A = cs.coRootInversions u) :
    cs.upperComplementInversions u ⊆ A := by
  intro β hβ
  by_contra hnotA
  have hA_diff : A ⊆ cs.coRootInversions u \ {β} := fun x hx ↦
    ⟨hsub hx, fun hxβ ↦ hnotA (Set.mem_singleton_iff.mp hxβ ▸ hx)⟩
  have hβ_in : β ∈ cs.rootCone (cs.coRootInversions u \ {β}) :=
    cs.rootCone_mono hA_diff
      (hcone.symm ▸ cs.upperComplementInversions_subset_coRootInversions u hβ)
  exact cs.notMem_rootCone_coRootInversions_sdiff_of_mem_upperComplementInversions hβ hβ_in

/-- For the identity element `1 : W`, the `2`-closure of `cs.upperComplementInversions 1`
(the set of simple roots) equals `cs.coRootInversions 1` (`cs.posGeometricRoots`). -/
theorem twoClosure_upperComplementInversions_one :
    cs.twoClosure (cs.upperComplementInversions 1) = cs.coRootInversions 1 := by
  refine Set.Subset.antisymm
    (cs.twoClosure_minimal (cs.upperComplementInversions_subset_coRootInversions 1)
      (cs.isTwoClosed_coRootInversions 1)) ?_
  rw [cs.coRootInversions_one]
  have hcl_closed : cs.IsTwoClosed (cs.twoClosure (cs.upperComplementInversions 1)) :=
    cs.isTwoClosed_twoClosure
      ((cs.upperComplementInversions_subset_coRootInversions 1).trans
        (cs.coRootInversions_subset_posGeometricRoots 1))
  have hsingle_cl : ∀ i : B, Finsupp.single i 1 ∈ cs.twoClosure (cs.upperComplementInversions 1) :=
    fun i ↦ cs.subset_twoClosure _ (by rw [cs.upperComplementInversions_one]; exact ⟨i, rfl⟩)
  have hind : ∀ (n : ℕ) (β : B →₀ ℝ), β ∈ cs.posGeometricRoots → cs.rootDepth β = n →
      β ∈ cs.twoClosure (cs.upperComplementInversions 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro β hβ hn
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · obtain ⟨i, rfl⟩ := (cs.rootDepth_eq_zero_iff hβ).mp hn
        exact hsingle_cl i
      · have hne_single : ∀ i : B, β ≠ Finsupp.single i 1 := fun i heq ↦ by
          rw [heq, cs.rootDepth_single] at hn; omega
        let β₀ : cs.posGeometricRoots := ⟨β, hβ⟩
        have ht_ne : (cs.reflectionOfPosRoot β₀).val ≠ 1 := fun h1 ↦
          cs.not_isReflection_one (h1 ▸ (cs.reflectionOfPosRoot β₀).property)
        obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one ht_ne
        have hform : 0 < M.geometricForm (Finsupp.single i 1) β :=
          (cs.isLeftDescent_reflectionOfPosRoot_iff β₀ (hne_single i)).mp hi
        set γ := cs.geometricRepresentation (cs.simple i) β
        have hγ_pos : γ ∈ cs.posGeometricRoots := by
          have himg := (cs.bijOn_simple_posGeometricRoots_sdiff i).mapsTo ⟨hβ, hne_single i⟩
          rw [← cs.geometricRepresentation_simple i] at himg
          exact himg.1
        have hγ_depth : cs.rootDepth γ < n := by
          have h := cs.rootDepth_simple_action_of_pos hβ (hne_single i) hform
          change cs.rootDepth γ + 1 = cs.rootDepth β at h
          omega
        have hγ_cl : γ ∈ cs.twoClosure (cs.upperComplementInversions 1) :=
          ih (cs.rootDepth γ) hγ_depth γ hγ_pos rfl
        have hβ_cone : β ∈ cs.rootCone {Finsupp.single i 1, γ} := by
          refine ⟨hβ, Submodule.mem_span_pair.mpr
            ⟨⟨2 * M.geometricForm (Finsupp.single i 1) β, by linarith⟩, 1, ?_⟩⟩
          change (2 * M.geometricForm (Finsupp.single i 1) β) • Finsupp.single i 1 +
            (1 : ℝ) • γ = β
          dsimp only [γ]
          rw [one_smul, cs.geometricRepresentation_simple i, M.geometricReflection_apply]
          abel
        exact ((cs.isTwoClosed_def _).mp hcl_closed).2 (hsingle_cl i) hγ_cl hβ_cone
  exact fun β hβ ↦ hind (cs.rootDepth β) β hβ rfl

end UpperComplementInversions

/-! ### Separating hyperplanes, Bruhat-cover anti-carriers, and dihedral suffix roots -/

section HyperplanesCoversAndDihedralSuffix

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Any linear functional `f : Module.Dual ℝ (B →₀ ℝ)` that vanishes on no positive geometric root
and takes negative values on only finitely many positive roots cuts out the root inversion set
`cs.rootInversions v` of some `v : W`. -/
theorem exists_rootInversions_eq_setOf_dual_lt_zero
    {f : Module.Dual ℝ (B →₀ ℝ)} (hf_nz : ∀ α ∈ cs.posGeometricRoots, f α ≠ 0)
    (hfin : {α ∈ cs.posGeometricRoots | f α < 0}.Finite) :
    ∃ v : W, {α ∈ cs.posGeometricRoots | f α < 0} = cs.rootInversions v := by
  obtain ⟨v, hv⟩ := cs.mem_titsCone.mp (cs.mem_titsCone_iff_finite_neg_posGeometricRoots.mpr hfin)
  refine ⟨v, Set.Subset.antisymm ?_ ?_⟩
  · rintro α ⟨hα_pos, hf_lt⟩
    by_contra hnot_inv
    have hge := cs.apply_nonneg_of_mem_chamber_of_notMem_rootInversions hv hα_pos hnot_inv
    linarith
  · intro α hα_inv
    have hα_pos := cs.rootInversions_subset_posGeometricRoots v hα_inv
    have hle := cs.apply_le_zero_of_mem_chamber_of_mem_rootInversions hv hα_inv
    exact ⟨hα_pos, lt_of_le_of_ne hle (hf_nz α hα_pos)⟩

/-- If `a ≤_R z` in right weak order, `γ ∉ cs.rootInversions a`, and
`(cs.reflectionOfPosRoot γ).1 * z` is covered by `z` in Bruhat order, then
`a ≤_R (cs.reflectionOfPosRoot γ).1 * z`. -/
theorem rightWeakLE_reflectionOfPosRoot_mul_of_notMem_rootInversions
    {a z : W} {γ : cs.posGeometricRoots} (haz : cs.RightWeakLE a z)
    (hγa : γ.val ∉ cs.rootInversions a)
    (hcov : cs.BruhatCovBy ((cs.reflectionOfPosRoot γ).val * z) z) :
    cs.RightWeakLE a ((cs.reflectionOfPosRoot γ).val * z) := by
  obtain ⟨ω₁, ω₂, hred, ha_prod, hz_prod⟩ := cs.rightWeakLE_iff_exists_isReduced_append.mp haz
  obtain ⟨I, hI_prod, -⟩ := (cs.existsUnique_eraseIdx_of_bruhatCovBy hcov hred hz_prod)
  have hI_red : cs.IsReduced ((ω₁ ++ ω₂).eraseIdx I.val) :=
    (cs.bruhatCovBy_wordProd_eraseIdx_iff hred I).mp (by rwa [hI_prod, hz_prod])
  by_cases hlt : I.val < ω₁.length
  · exfalso
    have hω₁_red : cs.IsReduced ω₁ := by
      simpa [List.take_left] using hred.take ω₁.length
    have htake : (ω₁ ++ ω₂).take I.val = ω₁.take I.val :=
      List.take_append_of_le_length hlt.le
    have hget : (ω₁ ++ ω₂)[I.val] = ω₁[I.val] := List.getElem_append_left hlt
    set v₁ := cs.wordProd (ω₁.take I.val)
    set i := ω₁[I.val]
    have ht_eq : (cs.reflectionOfPosRoot γ).val = v₁ * cs.simple i * v₁⁻¹ := by
      have hconj := cs.wordProd_eq_conj_mul_wordProd_eraseIdx (ω₁ ++ ω₂) I
      rw [hz_prod, hI_prod, htake, hget] at hconj
      have hself : (cs.reflectionOfPosRoot γ).val * ((cs.reflectionOfPosRoot γ).val * z) = z := by
        rw [← mul_assoc, (cs.reflectionOfPosRoot γ).property.mul_self, one_mul]
      exact mul_right_cancel (hself.trans hconj)
    have hδ_inv : cs.geometricRepresentation v₁ (Finsupp.single i 1) ∈ cs.rootInversions a := by
      rw [← ha_prod, cs.rootInversions_wordProd_of_isReduced hω₁_red]
      exact ⟨⟨I.val, hlt⟩, rfl⟩
    have hδ_pos := cs.rootInversions_subset_posGeometricRoots a hδ_inv
    have hr := cs.reflectionOfPosRoot_coe_of_eq (β := ⟨_, hδ_pos⟩) (u := v₁) (i := i) rfl
    have heq := cs.reflectionOfPosRoot.injective (Subtype.ext (ht_eq.trans hr.symm))
    exact hγa ((congrArg Subtype.val heq) ▸ hδ_inv)
  · have hle : ω₁.length ≤ I.val := Nat.not_lt.mp hlt
    have herase : (ω₁ ++ ω₂).eraseIdx I.val = ω₁ ++ ω₂.eraseIdx (I.val - ω₁.length) :=
      List.eraseIdx_append_of_length_le hle ω₂
    rw [herase] at hI_red hI_prod
    exact cs.rightWeakLE_iff_exists_isReduced_append.mpr
      ⟨ω₁, ω₂.eraseIdx (I.val - ω₁.length), hI_red, ha_prod, hI_prod⟩

private lemma isRightDescent_wordProd_braidWord_right {s t : B} (hM : M s t ≠ 0) :
    cs.IsRightDescent (cs.wordProd (braidWord M s t)) t := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM
  have hw_len : cs.length (cs.wordProd (braidWord M s t)) = n + 1 := by
    rw [(cs.isReduced_braidWord s t).eq, length_alternatingWord, hn]
  have hw_mul : cs.wordProd (braidWord M s t) * cs.simple t =
      cs.wordProd (alternatingWord t s n) := by
    change cs.wordProd (alternatingWord s t (M s t)) * cs.simple t = _
    rw [hn, alternatingWord_succ, cs.wordProd_concat, cs.simple_mul_simple_cancel_right]
  have hle := cs.length_wordProd_le (alternatingWord t s n)
  rw [length_alternatingWord] at hle
  rcases cs.length_mul_simple (cs.wordProd (braidWord M s t)) t with h | h
  · rw [hw_mul, hw_len] at h; omega
  · exact cs.isRightDescent_iff.mpr h

private lemma isRightDescent_wordProd_braidWord_left {s t : B} (hM : M s t ≠ 0) :
    cs.IsRightDescent (cs.wordProd (braidWord M s t)) s := by
  rw [cs.wordProd_braidWord_eq s t]
  exact cs.isRightDescent_wordProd_braidWord_right (M.symmetric t s ▸ hM)

/-- For `s, t : B` with `M s t ≠ 0` and `w_H = cs.wordProd (braidWord M s t)`, an element `x : W`
satisfies `cs.length (w_H * x) = cs.length w_H + cs.length x` if and only if
`x ∈ cs.minRightCosetReps (cs.parabolic {s, t})`. -/
theorem length_wordProd_braidWord_mul_eq_add_iff {s t : B} (hM : M s t ≠ 0) (x : W) :
    cs.length (cs.wordProd (braidWord M s t) * x) =
        cs.length (cs.wordProd (braidWord M s t)) + cs.length x ↔
      x ∈ cs.minRightCosetReps (cs.parabolic {s, t}) := by
  have htfae := cs.mem_minRightCosetReps_parabolic_tfae {s, t} x
  have h21 : (∀ i ∈ ({s, t} : Set B), ¬ cs.IsLeftDescent x i) ↔
      x ∈ cs.minRightCosetReps (cs.parabolic {s, t}) := htfae.out 2 1
  have h14 : x ∈ cs.minRightCosetReps (cs.parabolic {s, t}) ↔
      ∀ v ∈ cs.parabolic {s, t}, cs.length (v * x) = cs.length v + cs.length x := htfae.out 1 4
  refine ⟨fun hlen ↦ h21.mp fun r hr hL ↦ ?_,
    fun hx ↦ h14.mp hx _ (cs.wordProd_mem_parabolic fun r hr ↦ by
      have : r = s ∨ r = t := by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
        rw [getElem_alternatingWord s t (M s t) k (by simpa using hk)]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      simpa using this)⟩
  set w_H := cs.wordProd (braidWord M s t)
  have hR : cs.IsRightDescent w_H r := by
    rcases (by simpa using hr : r = s ∨ r = t) with rfl | rfl
    · exact cs.isRightDescent_wordProd_braidWord_left hM
    · exact cs.isRightDescent_wordProd_braidWord_right hM
  have hR_len := cs.isRightDescent_iff.mp hR
  have hL_len := cs.isLeftDescent_iff.mp hL
  have hrew : w_H * x = (w_H * cs.simple r) * (cs.simple r * x) := by
    rw [mul_assoc, ← mul_assoc (cs.simple r), cs.simple_mul_simple_self, one_mul]
  have hle := cs.length_mul_le (w_H * cs.simple r) (cs.simple r * x)
  rw [← hrew] at hle
  omega

/-- For `s, t : B` with `M s t ≠ 0`, `w_H = cs.wordProd (braidWord M s t)`, and any minimal right
coset representative `x ∈ cs.minRightCosetReps (cs.parabolic {s, t})`, the relative right root
inversions `cs.rightRootInversions (w_H * x) \ cs.rightRootInversions x` equal
`cs.geometricRepresentation x⁻¹ '' cs.posSubRoots (cs.parabolic {s, t})` and lie in
`cs.rootCone {x⁻¹(α_s), x⁻¹(α_t)}`. -/
theorem rightRootInversions_wordProd_braidWord_mul_sdiff {s t : B} (hM : M s t ≠ 0)
    {x : W} (hx : x ∈ cs.minRightCosetReps (cs.parabolic {s, t})) :
    cs.rightRootInversions (cs.wordProd (braidWord M s t) * x) \ cs.rightRootInversions x =
        cs.geometricRepresentation x⁻¹ '' cs.posSubRoots (cs.parabolic {s, t}) ∧
      cs.rightRootInversions (cs.wordProd (braidWord M s t) * x) \ cs.rightRootInversions x ⊆
        cs.rootCone {cs.geometricRepresentation x⁻¹ (Finsupp.single s 1),
          cs.geometricRepresentation x⁻¹ (Finsupp.single t 1)} := by
  set J : Set B := {s, t}
  set w_H := cs.wordProd (braidWord M s t)
  have hw_mem : w_H ∈ cs.parabolic J := cs.wordProd_mem_parabolic fun r hr ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
    rw [getElem_alternatingWord s t (M s t) k (by simpa using hk)]
    split_ifs <;> simp [J]
  have hlen := (cs.length_wordProd_braidWord_mul_eq_add_iff hM x).mpr hx
  obtain ⟨hunion, hdisj⟩ := cs.rightRootInversions_mul_of_length_add hlen
  have hsdiff_eq : cs.rightRootInversions (w_H * x) \ cs.rightRootInversions x =
      cs.geometricRepresentation x⁻¹ '' cs.rightRootInversions w_H := by
    rw [hunion, Set.union_comm, Set.union_sdiff_right, hdisj.symm.sdiff_eq_left]
  -- Every positive subroot of `W_{s, t}` lies in `span ℝ≥0 {α_s, α_t}`.
  have hsub_span : cs.posSubRoots (cs.parabolic J) ⊆
      (Submodule.span ℝ≥0 ({Finsupp.single s 1, Finsupp.single t 1} : Set (B →₀ ℝ)) :
        Set (B →₀ ℝ)) := by
    rw [← cs.parabolicRootEmb_image_posGeometricRoots J]
    rintro _ ⟨η, hη_pos, rfl⟩
    have hη0 : 0 ≤ η := ((cs.parabolicSystem J).mem_posGeometricRoots.mp hη_pos).2.le
    have hη_sum : η = ∑ j ∈ η.support, (⟨η j, hη0 j⟩ : ℝ≥0) • Finsupp.single j 1 := by
      have h1 : η = η.sum (fun j c ↦ c • Finsupp.single j (1 : ℝ)) := by
        simp [Finsupp.smul_single]
      exact h1
    rw [hη_sum, map_sum]
    refine sum_mem fun j _ ↦ ?_
    change cs.parabolicRootEmb J (((⟨η j, hη0 j⟩ : ℝ≥0) : ℝ) • Finsupp.single j 1) ∈ _
    rw [map_smul, cs.parabolicRootEmb_single]
    refine Submodule.smul_mem _ (⟨η j, hη0 j⟩ : ℝ≥0) (Submodule.subset_span ?_)
    rcases Set.mem_insert_iff.mp j.property with h | h
    · rw [h]; exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff.mp h]; exact Set.mem_insert_of_mem _ rfl
  -- Show `cs.rightRootInversions w_H = cs.posSubRoots (cs.parabolic J)`.
  have hright_wH : cs.rightRootInversions w_H = cs.posSubRoots (cs.parabolic J) := by
    apply Set.Subset.antisymm
    · rw [cs.rightRootInversions_def,
        ← cs.parabolicRootEmb_image_rootInversions J ⟨w_H⁻¹, inv_mem hw_mem⟩,
        ← cs.parabolicRootEmb_image_posGeometricRoots J]
      exact Set.image_mono ((cs.parabolicSystem J).rootInversions_subset_posGeometricRoots _)
    · intro γ hγ
      have hγ_span := hsub_span hγ
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hγ_span
      have hs_neg : cs.geometricRepresentation w_H (Finsupp.single s 1) < 0 :=
        (cs.mem_negGeometricRoots.mp
          ((cs.geometricRepresentation_single_mem_negGeometricRoots_iff w_H s).mpr
            (cs.isRightDescent_wordProd_braidWord_left hM))).2
      have ht_neg : cs.geometricRepresentation w_H (Finsupp.single t 1) < 0 :=
        (cs.mem_negGeometricRoots.mp
          ((cs.geometricRepresentation_single_mem_negGeometricRoots_iff w_H t).mpr
            (cs.isRightDescent_wordProd_braidWord_right hM))).2
      refine cs.mem_rightRootInversions.mpr ⟨hγ.1, cs.mem_negGeometricRoots.mpr ⟨?_, ?_⟩⟩
      · exact (cs.geometricRepresentation_apply_mem_geometricRoots_iff w_H).mpr
          (cs.mem_posGeometricRoots.mp hγ.1).1
      · change (a : ℝ) • Finsupp.single s 1 + (b : ℝ) • Finsupp.single t 1 = γ at hab
        rw [← hab, map_add, map_smul, map_smul]
        rcases eq_or_lt_of_le (NNReal.coe_nonneg a) with ha0 | hapos
        · rcases eq_or_lt_of_le (NNReal.coe_nonneg b) with hb0 | hbpos
          · exfalso
            have : γ = 0 := by rw [← hab, ← ha0, ← hb0]; simp
            exact (cs.mem_posGeometricRoots.mp hγ.1).2.ne' this
          · rw [← ha0, zero_smul, zero_add]
            exact smul_neg_of_pos_of_neg hbpos ht_neg
        · exact add_neg_of_neg_of_nonpos (smul_neg_of_pos_of_neg hapos hs_neg)
            (smul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg b) ht_neg.le)
  rw [hright_wH] at hsdiff_eq
  refine ⟨hsdiff_eq, fun β hβ ↦ ?_⟩
  have hβ_pos : β ∈ cs.posGeometricRoots := cs.rightRootInversions_subset_posGeometricRoots _ hβ.1
  rw [hsdiff_eq] at hβ
  obtain ⟨γ, hγ, rfl⟩ := hβ
  exact ⟨hβ_pos, map_mem_span_nnreal_pair (cs.geometricRepresentation x⁻¹) (hsub_span hγ)⟩

/-- Endpoint root transport for finite rank-`2` braid words: when `M s t ≠ 0`, the initial
(`p = 0`) right-inversion root `(cs.simple (braidWord M s t)[0] * w_H)⁻¹ (α_{(braidWord M s t)[0]})`
of `braidWord M s t` equals the terminal (`p = M s t - 1`) simple root
`Finsupp.single (braidWord M t s)[M s t - 1] 1` of `braidWord M t s`. -/
theorem geometricRepresentation_inv_simple_mul_wordProd_braidWord_single
    {s t : B} (hM : M s t ≠ 0) :
    cs.geometricRepresentation
        (cs.simple ((braidWord M s t)[0]'(by
          rw [length_alternatingWord]; exact Nat.pos_of_ne_zero hM)) *
          cs.wordProd (braidWord M s t))⁻¹
        (Finsupp.single ((braidWord M s t)[0]'(by
          rw [length_alternatingWord]; exact Nat.pos_of_ne_zero hM)) 1) =
      Finsupp.single ((braidWord M t s)[M s t - 1]'(by
        rw [length_alternatingWord, M.symmetric t s]
        exact Nat.sub_lt (Nat.pos_of_ne_zero hM) zero_lt_one)) 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hM
  set i₀ := (braidWord M s t)[0]'(by rw [length_alternatingWord]; omega)
  set j_last := (braidWord M t s)[M s t - 1]'(by
    rw [length_alternatingWord, M.symmetric t s]; omega)
  have hi₀_eq : i₀ = if Even n then t else s := by
    dsimp only [i₀]
    change (alternatingWord s t (M s t))[0]'(by rw [length_alternatingWord]; omega) = _
    simp only [hn, alternatingWord_succ', List.getElem_cons_zero]
  have hj_eq : j_last = s := by
    dsimp only [j_last]
    have hMts : M t s = n + 1 := by rw [M.symmetric t s, hn]
    change (alternatingWord t s (M t s))[M s t - 1]'(by
      rw [length_alternatingWord, M.symmetric t s]; omega) = s
    rw [getElem_alternatingWord t s (M t s) (M s t - 1) (by rw [hMts, hn]; omega)]
    have hsum : M t s + (M s t - 1) = 2 * n + 1 := by omega
    have hodd : ¬ Even (M t s + (M s t - 1)) := by
      rw [hsum]
      rintro ⟨k, hk⟩
      omega
    exact ite_eq_right_iff.mpr (fun he ↦ absurd he hodd)
  set u₀ := cs.wordProd (alternatingWord s t n)
  set w_H := cs.wordProd (braidWord M s t)
  have hleft : cs.simple i₀ * w_H = u₀ := by
    have hw : w_H = cs.simple i₀ * u₀ := by
      dsimp only [w_H, u₀]
      change cs.wordProd (alternatingWord s t (M s t)) = _
      rw [hn, alternatingWord_succ', cs.wordProd_cons, ← hi₀_eq]
    rw [hw, cs.simple_mul_simple_cancel_left]
  have hright : u₀ * cs.simple s = w_H := by
    dsimp only [w_H, u₀]
    rw [cs.wordProd_braidWord_eq s t]
    change _ = cs.wordProd (alternatingWord t s (M t s))
    rw [M.symmetric t s, hn, alternatingWord_succ, cs.wordProd_concat]
  have hnotR_u₀ : ¬ cs.IsRightDescent u₀ s := by
    rw [cs.not_isRightDescent_iff, hright]
    dsimp only [w_H, u₀]
    have hred_ts := cs.isReduced_braidWord t s
    have hred_u₀ : cs.IsReduced (alternatingWord s t n) :=
      cs.isReduced_alternatingWord (Or.inl (by omega))
    rw [cs.wordProd_braidWord_eq s t, hred_ts.eq, hred_u₀.eq,
      length_alternatingWord, length_alternatingWord, M.symmetric t s, hn]
  have hu₀s_pos : cs.geometricRepresentation u₀ (Finsupp.single s 1) ∈ cs.posGeometricRoots :=
    (cs.geometricRepresentation_single_mem_posGeometricRoots_iff u₀ s).mpr hnotR_u₀
  have ht_eq : (cs.reflectionOfPosRoot ⟨_, hu₀s_pos⟩).val = cs.simple i₀ := by
    rw [cs.reflectionOfPosRoot_coe_of_eq rfl, hright]
    have hw : w_H = cs.simple i₀ * u₀ := by
      rw [← hleft, cs.simple_mul_simple_cancel_left]
    rw [hw, mul_assoc, mul_inv_cancel, mul_one]
  have hroot_eq : cs.geometricRepresentation u₀ (Finsupp.single s 1) = Finsupp.single i₀ 1 := by
    have h := cs.reflectionOfPosRoot.injective
      (Subtype.ext (ht_eq.trans (cs.reflectionOfPosRoot_single i₀).symm))
    exact congrArg Subtype.val h
  rw [hleft, hj_eq, ← hroot_eq, Representation.inv_self_apply]

end HyperplanesCoversAndDihedralSuffix

end CoxeterSystem
