module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.GroupTheory.Coxeter.Length

import PaperLib.GroupTheory.Coxeter.InfiniteDihedral
import PaperLib.GroupTheory.Coxeter.ParabolicLattice
import PaperLib.GroupTheory.Coxeter.ReflectionSubgroupRank
import PaperLib.Topology.GeodesicQuasiIsometry
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Moussong's Gromov Hyperbolicity Theorem for Right-Angled Coxeter Groups

Given a finite simple graph `Γ : SimpleGraph V` satisfying `Γ.HasChordalFourCycles` (equivalently,
whose Whitney clique complex `Γ.cliqueComplex` is flag-no-square), this module proves Moussong's
theorem that `Γ.RightAngledCoxeterGroup` (`W(Γ)`) is word-hyperbolic (`IsGromovHyperbolicWith`
with constant `2 * Fintype.card V` on `Group.WithWordDist (Set.range Γ.racgSimple)` and
`TauCeti.IsWordHyperbolicGroup Γ.RightAngledCoxeterGroup`).

## Main declarations

* `SimpleGraph.wordLength_range_racgSimple`, `SimpleGraph.gromovProduct_one_withWordDist_racg`:
  Cayley word metric on `Set.range Γ.racgSimple` via Coxeter length and left-inversion overlaps.
* `SimpleGraph.commute_of_mem_leftInversions_sdiff`: commutation of separated inversions in `W(Γ)`.
* `SimpleGraph.centralizer_racgSimple_eq_parabolic`,
  `SimpleGraph.no_commuting_noncommuting_reflection_pairs`: centralizer of a simple reflection and
  four-cycle obstruction to cross-commuting non-commuting pairs of reflections.
* `SimpleGraph.ncard_le_card_of_pairwise_commute_isReflection`: `≤ Fintype.card V` bound.
* `SimpleGraph.HasChordalFourCycles.isGromovHyperbolicWith_withWordDist_racg`,
  `SimpleGraph.HasChordalFourCycles.isWordHyperbolicGroup_rightAngledCoxeterGroup`,
  `AbstractSimplicialComplex.IsFlagNoSquare.isWordHyperbolicGroup_rightAngledCoxeterGroup`:
  Moussong's theorem.
* `SimpleGraph.isWordHyperbolicGroup_racg_cycleGraph_five`,
  `SimpleGraph.not_isWordHyperbolicGroup_racg_cycleGraph_four`: `C₅` and `C₄` witnesses.

## References

* Jean-Francois Lafont, Barry Minemyer, Gangotryi Sorcar, Matthew Stover, Joseph Wells, *High
  dimensional hyperbolic Coxeter groups that virtually fiber*, arXiv:2502.12906 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open TauCeti
open scoped Pointwise

namespace SimpleGraph

/-! ### Word metric, Coxeter length, and Gromov products in `W(Γ)` -/

section WordMetricAndInversions

variable {V : Type*} (Γ : SimpleGraph V)

/-- The simple reflections `Set.range Γ.racgSimple` generate `Γ.RightAngledCoxeterGroup`. -/
@[simp]
theorem closure_range_racgSimple : Subgroup.closure (Set.range Γ.racgSimple) = ⊤ := by
  have hr : Set.range Γ.racgSimple = Set.range Γ.rightAngledCoxeterSystem.simple := by
    ext x; simp [racgSimple_def]
  rw [hr]; exact Γ.rightAngledCoxeterSystem.subgroupClosure_range_simple

/-- Typeclass witness that `Set.range Γ.racgSimple` generates `Γ.RightAngledCoxeterGroup`. -/
instance instFactClosureRangeRacgSimple :
    Fact (Subgroup.closure (Set.range Γ.racgSimple) = ⊤) :=
  ⟨Γ.closure_range_racgSimple⟩

private lemma inv_range_racgSimple : (Set.range Γ.racgSimple)⁻¹ = Set.range Γ.racgSimple := by
  ext x; simp only [Set.mem_inv, Set.mem_range]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [← Γ.racgSimple_inv v, hv, inv_inv]⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, hv ▸ (Γ.racgSimple_inv v).symm⟩⟩

/-- In `W(Γ)`, the group word length with respect to `Set.range Γ.racgSimple` equals the Coxeter
length of `Γ.rightAngledCoxeterSystem`. -/
theorem wordLength_range_racgSimple (w : Γ.RightAngledCoxeterGroup) :
    Group.wordLength (Set.range Γ.racgSimple) w = Γ.rightAngledCoxeterSystem.length w := by
  classical
  set cs := Γ.rightAngledCoxeterSystem; set S := Set.range Γ.racgSimple
  rw [Group.wordLength_eq_setWordLength_of_symm (inv_range_racgSimple Γ)]
  refine le_antisymm ?_ ?_
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    have hprod : (ω.map Γ.racgSimple).prod = cs.wordProd ω := by
      clear hω; induction ω with | nil => simp | cons v ω ih =>
        rw [List.map_cons, List.prod_cons, cs.wordProd_cons, Γ.racgSimple_def, ih]
    exact (Monoid.setWordLength_le_length ⟨fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨v, -, rfl⟩; exact ⟨v, rfl⟩, hprod⟩).trans_eq
        (by rw [List.length_map, hω.eq])
  · have hmem : w ∈ Submonoid.closure S := by
      have htop : (Subgroup.closure S).toSubmonoid = ⊤ := by rw [closure_range_racgSimple]; rfl
      rw [Subgroup.closure_toSubmonoid, inv_range_racgSimple, Set.union_self] at htop
      rw [htop]; trivial
    obtain ⟨l, hl, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
    have hle : ∀ l' : List Γ.RightAngledCoxeterGroup,
        (∀ a ∈ l', a ∈ S) → cs.length l'.prod ≤ l'.length := fun l' ↦ by
      induction l' with | nil => intro _; simp | cons a l' ih =>
        intro hl'; obtain ⟨v, rfl⟩ := hl' a List.mem_cons_self
        rw [List.prod_cons, List.length_cons, Γ.racgSimple_def]
        have hmul := cs.length_mul_le (cs.simple v) l'.prod; rw [cs.length_simple, add_comm] at hmul
        exact hmul.trans (Nat.succ_le_succ (ih fun x hx ↦ hl' x (List.mem_cons_of_mem _ hx)))
    rw [← hlen, ← hl.2]; exact hle l hl.1

/-- Left-invariant word distance in `W(Γ)` with respect to `Set.range Γ.racgSimple` equals
`cs.length (x⁻¹ * y)`. -/
theorem wordDist_range_racgSimple (x y : Γ.RightAngledCoxeterGroup) :
    Group.wordDist (Set.range Γ.racgSimple) x y =
      (Γ.rightAngledCoxeterSystem.length (x⁻¹ * y) : ℝ) := by
  rw [Group.wordDist_def, wordLength_range_racgSimple]

private lemma ncard_symmDiff_leftInversions {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x y : W) :
    (symmDiff (cs.leftInversions x) (cs.leftInversions y)).ncard = cs.length (x⁻¹ * y) := by
  have hsymm : symmDiff (cs.leftInversions x) (cs.leftInversions y) =
      (fun t ↦ x * t * x⁻¹) '' cs.leftInversions (x⁻¹ * y) := by
    have hmul := cs.leftInversions_mul x (x⁻¹ * y); simp only [mul_inv_cancel_left] at hmul
    rw [hmul, ← symmDiff_assoc, symmDiff_self, bot_symmDiff]
  rw [hsymm, Set.ncard_image_of_injective _ (fun a b hab ↦ by
    simpa [mul_assoc] using congrArg (fun z ↦ x⁻¹ * z * x) hab), cs.ncard_leftInversions]

private lemma ncard_symmDiff_add_two_mul_inter {α : Type*} {A B : Set α}
    (hA : A.Finite) (hB : B.Finite) :
    (symmDiff A B).ncard + 2 * (A ∩ B).ncard = A.ncard + B.ncard := by
  have hc1 := Set.ncard_union_eq (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
    (hA.subset Set.sdiff_subset) (hA.inter_of_left B)
  have hc2 := Set.ncard_union_eq (disjoint_sdiff_self_left.mono_right Set.inter_subset_left)
    (hB.subset Set.sdiff_subset) (hA.inter_of_left B)
  have hc3 := Set.ncard_union_eq disjoint_sdiff_sdiff
    (hA.subset Set.sdiff_subset) (hB.subset Set.sdiff_subset)
  rw [Set.sdiff_union_inter] at hc1; rw [← symmDiff_def] at hc3
  rw [show B \ A ∪ A ∩ B = B by rw [Set.inter_comm A B, Set.sdiff_union_inter]] at hc2; omega

/-- At basepoint `1`, the Gromov product `(x | y)_1` in
`Group.WithWordDist (Set.range Γ.racgSimple)` equals the number of common left reflection
inversions `(cs.leftInversions x ∩ cs.leftInversions y).ncard`. -/
theorem gromovProduct_one_withWordDist_racg (x y : Γ.RightAngledCoxeterGroup) :
    Metric.gromovProduct (Group.WithWordDist.ofGroup (A := Set.range Γ.racgSimple) 1)
        (.ofGroup x) (.ofGroup y) =
      ((Γ.rightAngledCoxeterSystem.leftInversions x ∩
        Γ.rightAngledCoxeterSystem.leftInversions y).ncard : ℝ) := by
  set cs := Γ.rightAngledCoxeterSystem; rw [Metric.gromovProduct_eq]
  simp only [Group.dist_withWordDist, wordDist_range_racgSimple, inv_one, one_mul]
  have hcard := ncard_symmDiff_add_two_mul_inter
    (cs.finite_leftInversions x) (cs.finite_leftInversions y)
  rw [ncard_symmDiff_leftInversions, cs.ncard_leftInversions, cs.ncard_leftInversions] at hcard
  have : (cs.length (x⁻¹ * y) : ℝ) + 2 * ((cs.leftInversions x ∩ cs.leftInversions y).ncard : ℝ) =
      (cs.length x : ℝ) + (cs.length y : ℝ) := by exact_mod_cast hcard
  linarith

end WordMetricAndInversions

/-! ### Reflection subgroups, dihedral dichotomy, and inversion nesting -/

section DihedralAndNesting

private lemma subLeftInversions_eq_image_leftInversions {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {H : Subgroup W}
    (hH : cs.IsReflectionSubgroup H) (w : H) :
    cs.subLeftInversions H w.val =
      Subtype.val '' ((cs.reflectionSubgroupSystem hH).leftInversions w) := by
  set csH := cs.reflectionSubgroupSystem hH; obtain ⟨ω, -, rfl⟩ := csH.exists_isReduced w
  induction ω using List.reverseRecOn with | nil => simp | append_singleton ω s ih =>
    rw [csH.wordProd_append, csH.wordProd_singleton, Subgroup.coe_mul,
      cs.reflectionSubgroupSystem_simple,
      cs.subLeftInversions_mul_mem_canonicalGenerators (csH.wordProd ω).property s.property,
      csH.leftInversions_mul, csH.leftInversions_simple, Set.image_singleton]
    have hconj : ((csH.wordProd ω * csH.simple s * (csH.wordProd ω)⁻¹ : H) : W) =
        (csH.wordProd ω).val * s.val * (csH.wordProd ω).val⁻¹ := by
      dsimp only [csH]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, cs.reflectionSubgroupSystem_simple]
    ext x; simp only [Set.mem_symmDiff, Set.mem_image, Set.mem_singleton_iff, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨y, hy, rfl⟩, hne⟩ | ⟨rfl, hxnot⟩)
      · exact ⟨y, Or.inl ⟨hy, fun heq ↦ hne ((congrArg Subtype.val heq).trans hconj)⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨rfl, fun hm ↦ hxnot ⟨_, hm, hconj⟩⟩, hconj⟩
    · rintro ⟨y, (⟨hy, hne⟩ | ⟨rfl, hxnot⟩), rfl⟩
      · exact Or.inl ⟨⟨y, hy, rfl⟩, fun heq ↦ hne (Subtype.ext (heq.trans hconj.symm))⟩
      · exact Or.inr ⟨hconj, fun ⟨z, hz, hzv⟩ ↦ hxnot (Subtype.ext hzv ▸ hz)⟩

private lemma exists_leftInversions_inter_eq_reflectionSubgroup {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (H : Subgroup W) (y : W) :
    ∃ h : H, cs.subLeftInversions H y = cs.subLeftInversions H h.val := by
  classical
  set P : ℕ → Prop := fun n ↦ ∃ w : H, cs.length (w.val⁻¹ * y) = n
  have hexP : ∃ n, P n := ⟨cs.length y, 1, by simp⟩
  obtain ⟨w₀, hw₀⟩ := Nat.find_spec hexP
  have hv_empty : cs.subLeftInversions H (w₀.val⁻¹ * y) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
      obtain ⟨htL, htH⟩ := cs.mem_subLeftInversions.mp ht
      have hmin : cs.length (w₀.val⁻¹ * y) ≤ cs.length ((w₀ * ⟨t, htH⟩).val⁻¹ * y) := by
        rw [hw₀]; exact Nat.find_min' hexP ⟨w₀ * ⟨t, htH⟩, rfl⟩
      exact Nat.not_lt_of_ge hmin (by
        simpa [mul_inv_rev, (cs.isReflection_of_mem_leftInversions htL).inv, mul_assoc] using
          (cs.mem_leftInversions.mp htL).2)
  refine ⟨w₀, ?_⟩; nth_rw 1 [show y = w₀.val * (w₀.val⁻¹ * y) by simp]
  rw [cs.subLeftInversions_mul w₀.property, hv_empty, Set.image_empty, ← Set.bot_eq_empty,
      symmDiff_bot]

private lemma geometricForm_intCast_of_mem_geometricRoots {V : Type*} (Γ : SimpleGraph V)
    {α β : V →₀ ℝ} (hα : α ∈ Γ.rightAngledCoxeterSystem.geometricRoots)
    (hβ : β ∈ Γ.rightAngledCoxeterSystem.geometricRoots) :
    ∃ k : ℤ, Γ.rightAngledCoxeterMatrix.geometricForm α β = k := by
  classical
  set M := Γ.rightAngledCoxeterMatrix; set cs := Γ.rightAngledCoxeterSystem
  have hsingle (u v : V) : ∃ k : ℤ, -Real.cos (Real.pi / M u v) = k := by
    by_cases huv : u = v
    · subst v; exact ⟨1, by simp [M]⟩
    · by_cases hadj : Γ.Adj u v
      · exact ⟨0, by dsimp only [M]; rw [Γ.rightAngledCoxeterMatrix_apply_of_adj hadj]; simp⟩
      · exact ⟨-1, by dsimp only [M]; rw [Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv hadj]
                      simp⟩
  have hint_form (x y : V →₀ ℝ) (hx : ∀ i, ∃ a : ℤ, x i = a) (hy : ∀ j, ∃ b : ℤ, y j = b) :
      ∃ k : ℤ, M.geometricForm x y = k := by
    have hsum : M.geometricForm x y =
        ∑ i ∈ x.support, ∑ j ∈ y.support, x i * y j * -Real.cos (Real.pi / M i j) := by
      conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ M.geometricForm_single_single i j (x i) (y j)
    rw [hsum]; choose a ha using hx; choose b hb using hy; choose c hc using hsingle
    exact ⟨∑ i ∈ x.support, ∑ j ∈ y.support, a i * b j * c i j, by
      push_cast; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [ha, hb, hc]⟩
  have hint_root (γ : V →₀ ℝ) (hγ : γ ∈ cs.geometricRoots) : ∀ k : V, ∃ z : ℤ, γ k = z := by
    obtain ⟨w, i, rfl⟩ := cs.mem_geometricRoots.mp hγ
    clear hγ
    induction w using cs.simple_induction_left with
    | one => intro k; by_cases hk : i = k <;> [exact ⟨1, by simp [hk]⟩; exact ⟨0, by simp [hk]⟩]
    | mul_simple_left w j ih =>
      intro k; rw [map_mul, mul_apply_eq_comp, cs.geometricRepresentation_simple,
        M.geometricReflection_apply]
      obtain ⟨z₁, hz₁⟩ := ih k
      obtain ⟨z₂, hz₂⟩ := hint_form (Finsupp.single j 1) _ (fun u ↦ by
        by_cases hu : j = u <;> [exact ⟨1, by simp [hu]⟩; exact ⟨0, by simp [hu]⟩]) ih
      by_cases hjk : j = k
      · subst k; exact ⟨z₁ - 2 * z₂, by simp [hz₁, hz₂]⟩
      · exact ⟨z₁, by simp [hz₁, Finsupp.single_eq_of_ne (Ne.symm hjk)]⟩
  exact hint_form α β (hint_root α hα) (hint_root β hβ)

private lemma commute_or_orderOf_mul_eq_zero_of_isReflection {V : Type*} {Γ : SimpleGraph V}
    {a b : Γ.RightAngledCoxeterGroup}
    (ha : Γ.rightAngledCoxeterSystem.IsReflection a)
    (hb : Γ.rightAngledCoxeterSystem.IsReflection b) (hne : a ≠ b) :
    (Γ.rightAngledCoxeterMatrix.geometricForm
      (Γ.rightAngledCoxeterSystem.reflectionOfPosRoot.symm ⟨a, ha⟩).val
      (Γ.rightAngledCoxeterSystem.reflectionOfPosRoot.symm ⟨b, hb⟩).val = 0 ∧ Commute a b) ∨
      orderOf (a * b) = 0 := by
  set cs := Γ.rightAngledCoxeterSystem; set M := Γ.rightAngledCoxeterMatrix
  let α := cs.reflectionOfPosRoot.symm ⟨a, ha⟩; let β := cs.reflectionOfPosRoot.symm ⟨b, hb⟩
  have hα_coe : (cs.reflectionOfPosRoot α : Γ.RightAngledCoxeterGroup) = a :=
    congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨a, ha⟩)
  have hβ_coe : (cs.reflectionOfPosRoot β : Γ.RightAngledCoxeterGroup) = b :=
    congrArg Subtype.val (cs.reflectionOfPosRoot.apply_symm_apply ⟨b, hb⟩)
  obtain ⟨k, hk⟩ := geometricForm_intCast_of_mem_geometricRoots Γ
    (cs.mem_posGeometricRoots.mp α.property).1 (cs.mem_posGeometricRoots.mp β.property).1
  rcases eq_or_ne k 0 with rfl | hk0
  · left; refine ⟨by simpa using hk, cs.geometricRepresentation_injective (LinearMap.ext fun x ↦
      ?_)⟩
    simp only [map_mul, mul_apply_eq_comp, ← hα_coe, ← hβ_coe,
      cs.geometricRepresentation_reflectionOfPosRoot_apply, map_sub, map_smul, hk, Int.cast_zero]
    rw [M.geometricForm_comm β.val α.val, hk, Int.cast_zero]; module
  · right; rw [orderOf_eq_zero_iff']; intro n hn hpow
    let sgn : ℝ := if 0 < k then -1 else 1
    let β' : V →₀ ℝ := sgn • β.val; set d : ℝ := -M.geometricForm α.val β'
    have hd : 1 ≤ d := by
      dsimp only [d, β', sgn]; rw [map_smul, smul_eq_mul]; split_ifs with hpos
      · have : (1 : ℝ) ≤ M.geometricForm α.val β.val := by rw [hk]; exact_mod_cast hpos
        linarith
      · have : M.geometricForm α.val β.val ≤ -1 := by
          rw [hk]; exact_mod_cast Int.le_sub_one_of_lt (lt_of_le_of_ne (not_lt.mp hpos) hk0)
        linarith
    have ha_act (x) : cs.geometricRepresentation a x =
        x - (2 * M.geometricForm α.val x) • α.val := by
      rw [← hα_coe, cs.geometricRepresentation_reflectionOfPosRoot_apply]
    have hb_act (x) : cs.geometricRepresentation b x = x - (2 * M.geometricForm β' x) • β' := by
      rw [← hβ_coe, cs.geometricRepresentation_reflectionOfPosRoot_apply]
      dsimp only [β', sgn]; split_ifs <;> simp [M]
    have hαα : M.geometricForm α.val α.val = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp α.property).1
    have hββ : M.geometricForm β.val β.val = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp β.property).1
    have hβ'β' : M.geometricForm β' β' = 1 := by
      simp only [β', map_smul, LinearMap.smul_apply, smul_eq_mul, sgn]; rw [hββ]
      split_ifs <;> norm_num
    have hab_step (x y : ℝ) : cs.geometricRepresentation (a * b) (x • α.val + y • β') =
        (2 * d * (2 * d * x - y) - x) • α.val + (2 * d * x - y) • β' := by
      have hd_eq : M.geometricForm α.val β' = -d := by simp [d]
      rw [map_mul, mul_apply_eq_comp, hb_act]
      simp only [map_add, map_smul, smul_eq_mul, M.geometricForm_comm β' α.val, hd_eq, hβ'β']
      rw [show (x • α.val + y • β') - (2 * (x * -d + y * 1)) • β' =
        x • α.val + (2 * d * x - y) • β' by module, ha_act]
      simp only [map_add, map_smul, smul_eq_mul, hαα, hd_eq]; module
    have hact (m : ℕ) : ∃ x y : ℝ, 1 ≤ x ∧ 1 ≤ x - y ∧ 0 ≤ y ∧ (0 < m → 1 < x ∧ 2 ≤ y) ∧
        cs.geometricRepresentation ((a * b) ^ m) α.val = x • α.val + y • β' := by
      induction m with
      | zero => exact ⟨1, 0, le_rfl, by norm_num, le_rfl, fun h ↦ absurd h (by omega), by simp⟩
      | succ m ih =>
        obtain ⟨x, y, hx1, hxy, hy0, -, hrep⟩ := ih
        set u := 2 * d * x - y; set v := 2 * d * u - x
        have hux : x + 1 ≤ u := by dsimp only [u]; nlinarith
        have : 0 ≤ (2 * d - 2) * u := mul_nonneg (by linarith) (by linarith)
        exact ⟨v, u, by linarith, by linarith, by linarith, fun _ ↦ ⟨by nlinarith, by linarith⟩,
          by rw [pow_succ', map_mul, mul_apply_eq_comp, hrep, hab_step]⟩
    obtain ⟨x, y, _, _, _, hpos, hrep⟩ := hact n; obtain ⟨hx1, hy2⟩ := hpos hn
    have heval := congrArg (fun g ↦ cs.geometricRepresentation g α.val) hpow
    rw [hrep, map_one, one_apply_eq_self] at heval
    have hβ'_eq : β' = (-((x - 1) / y)) • α.val := by
      have hdiv := congrArg (fun v : V →₀ ℝ ↦ y⁻¹ • v)
        (show (x - 1) • α.val + y • β' = 0 by linear_combination (norm := module) heval)
      simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ (by linarith : y ≠ 0),
        one_smul] at hdiv
      linear_combination (norm := module) hdiv
    have hsq : (-((x - 1) / y)) ^ 2 = 1 := by
      have h1 := hβ'β'; rw [hβ'_eq] at h1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hαα] at h1
      linarith [sq (-((x - 1) / y))]
    have hrat_pos : 0 < (x - 1) / y := div_pos (by linarith) (by linarith)
    have hβ'_neg_α : β' = -α.val := by simpa [show (x - 1) / y = 1 by nlinarith] using hβ'_eq
    exact hne (cs.geometricRepresentation_injective (LinearMap.ext fun z ↦ by
      rw [ha_act, hb_act, hβ'_neg_α]; simp))

private lemma isReflection_infiniteDihedral_iff {W : Type*} [Group W]
    (csI : CoxeterSystem CoxeterMatrix.infiniteDihedral W) (t : W) :
    csI.IsReflection t ↔ csI.signedLength t % 2 ≠ 0 := by
  refine ⟨?_, fun hodd ↦ ?_⟩
  · rintro ⟨u, i, rfl⟩
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;>
      [obtain rfl : i = 0 := Fin.ext hi; obtain rfl : i = 1 := Fin.ext hi] <;>
      · rw [csI.signedLength_mul, csI.signedLength_mul, csI.signedLength_inv]
        try rw [csI.signedLength_simple_zero]
        try rw [csI.signedLength_simple_one]
        repeat' split_ifs <;> omega
  · by_cases hmod : ((csI.signedLength t - 1) / 2) % 2 = 0
    · set k := (csI.signedLength t - 1) / 2; have hk1 : (k + 1) % 2 ≠ 0 := by omega
      refine ⟨csI.ofSignedLength k, 0, (csI.signedLengthEquiv.injective ?_).symm⟩
      simp only [csI.signedLengthEquiv_apply, csI.signedLength_mul, csI.signedLength_inv,
        csI.signedLength_ofSignedLength, csI.signedLength_simple_zero, hmod, ↓reduceIte, hk1]; omega
    · set k := (csI.signedLength t + 1) / 2; have hke : k % 2 = 0 := by omega
      have hk1 : (k + -1) % 2 ≠ 0 := by omega
      refine ⟨csI.ofSignedLength k, 1, (csI.signedLengthEquiv.injective ?_).symm⟩
      simp only [csI.signedLengthEquiv_apply, csI.signedLength_mul, csI.signedLength_inv,
        csI.signedLength_ofSignedLength, csI.signedLength_simple_one, hke, ↓reduceIte, hk1]; omega

private lemma mem_leftInversions_infiniteDihedral_iff {W : Type*} [Group W]
    (csI : CoxeterSystem CoxeterMatrix.infiniteDihedral W) {u t : W} :
    t ∈ csI.leftInversions u ↔ csI.signedLength t % 2 ≠ 0 ∧
      (csI.signedLength t - csI.signedLength u).natAbs < (csI.signedLength u).natAbs := by
  rw [csI.mem_leftInversions, CoxeterSystem.IsLeftInversion, isReflection_infiniteDihedral_iff csI,
    and_congr_right_iff]
  intro hodd; rw [← csI.natAbs_signedLength (t * u), ← csI.natAbs_signedLength u,
    csI.signedLength_mul]; simp [hodd]

private lemma commute_of_closure_pair_comm {W : Type*} [Group W] {s₀ s₁ : W}
    (hcomm : Commute s₀ s₁) {x y : W}
    (hx : x ∈ Subgroup.closure {s₀, s₁}) (hy : y ∈ Subgroup.closure {s₀, s₁}) : Commute x y := by
  have hc (a) (ha : a ∈ ({s₀, s₁} : Set W)) : Commute a y := by
    induction hy using Subgroup.closure_induction with
    | mem b hb => rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
                    first | rfl | exact hcomm | exact hcomm.symm
    | one => exact Commute.one_right a
    | mul _ _ _ _ h1 h2 => exact h1.mul_right h2
    | inv _ _ ih => exact ih.inv_right
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact hc a ha
  | one => exact Commute.one_left y
  | mul _ _ _ _ h1 h2 => exact h1.mul_left h2
  | inv _ _ ih => exact ih.inv_left

private lemma infiniteDihedralEquiv_of_not_commute {V : Type*} {Γ : SimpleGraph V}
    {a b : Γ.RightAngledCoxeterGroup}
    (ha : Γ.rightAngledCoxeterSystem.IsReflection a)
    (hb : Γ.rightAngledCoxeterSystem.IsReflection b) (hnc : ¬ Commute a b) :
    let H := Subgroup.closure ({a, b} : Set Γ.RightAngledCoxeterGroup)
    ∃ (eGroup : CoxeterMatrix.infiniteDihedral.Group ≃* H),
      ∀ (g : CoxeterMatrix.infiniteDihedral.Group) (u : Γ.RightAngledCoxeterGroup),
        g ∈ CoxeterMatrix.infiniteDihedral.toCoxeterSystem.leftInversions
          (eGroup.symm ⟨_, (exists_leftInversions_inter_eq_reflectionSubgroup
            Γ.rightAngledCoxeterSystem _ u).choose.property⟩) ↔
          (eGroup g).val ∈ Γ.rightAngledCoxeterSystem.leftInversions u := by
  classical
  set cs := Γ.rightAngledCoxeterSystem; set H := Subgroup.closure ({a, b} : Set _)
  have hH : cs.IsReflectionSubgroup H := cs.isReflectionSubgroup_iff_exists_subset.mpr
    ⟨{a, b}, fun r hr ↦ by rcases hr with rfl | rfl <;> assumption, rfl⟩
  set csH := cs.reflectionSubgroupSystem hH
  have hR : ∀ r ∈ ({a, b} : Set Γ.RightAngledCoxeterGroup), cs.IsReflection r := by
    rintro r (rfl | rfl) <;> assumption
  have hfinR : ({a, b} : Set Γ.RightAngledCoxeterGroup).Finite := (Set.finite_singleton b).insert a
  have hfinS := cs.finite_canonicalGenerators_of_finite hR hfinR
  have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a {b})
  have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
  have hcard_two : (cs.canonicalGenerators H).ncard = 2 := by
    have hle : (cs.canonicalGenerators H).ncard ≤ ({a, b} : Set _).ncard :=
      cs.ncard_canonicalGenerators_le_ncard hR hfinR
    have h2 : ({a, b} : Set Γ.RightAngledCoxeterGroup).ncard ≤ 2 :=
      (Set.ncard_insert_le a {b}).trans (by simp)
    have h0 : (cs.canonicalGenerators H).ncard ≠ 0 := fun h ↦ cs.not_isReflection_one
      ((Subgroup.mem_bot.mp ((by rw [← cs.closure_canonicalGenerators_eq hH,
        (Set.ncard_eq_zero hfinS).mp h, Subgroup.closure_empty] : H = ⊥) ▸ haH)) ▸ ha)
    have h1 : (cs.canonicalGenerators H).ncard ≠ 1 := fun h ↦ by
      obtain ⟨s, hs⟩ := Set.ncard_eq_one.mp h
      have hcl : H = Subgroup.closure {s, s} := by
        rw [← cs.closure_canonicalGenerators_eq hH, hs, Set.pair_eq_singleton]
      exact hnc (commute_of_closure_pair_comm rfl (hcl ▸ haH) (hcl ▸ hbH))
    omega
  let eFin := Fintype.equivFinOfCardEq (show Fintype.card hfinS.toFinset = 2 by
    rwa [Fintype.card_coe, ← Set.ncard_eq_toFinset_card (cs.canonicalGenerators H) hfinS])
  let e : cs.canonicalGenerators H ≃ Fin 2 :=
    { toFun := fun x ↦ eFin ⟨x.val, hfinS.mem_toFinset.mpr x.property⟩
      invFun := fun i ↦ ⟨(eFin.symm i).val, hfinS.mem_toFinset.mp (eFin.symm i).property⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp; rw [eFin.symm_apply_apply])
      right_inv := fun i ↦ eFin.apply_symm_apply i }
  let s₀ := e.symm 0; let s₁ := e.symm 1
  have hs_ne : s₀.val ≠ s₁.val := fun h ↦ by
    have : (0 : Fin 2) = 1 := e.symm.injective (Subtype.ext h); omega
  have hord_inf : orderOf (s₀.val * s₁.val) = 0 := by
    rcases commute_or_orderOf_mul_eq_zero_of_isReflection
        (cs.mem_canonicalGenerators.mp s₀.property).1
            (cs.mem_canonicalGenerators.mp s₁.property).1 hs_ne with
      ⟨_, hcomm⟩ | hinf
    · exfalso; have hcl : H = Subgroup.closure {s₀.val, s₁.val} := by
        conv_lhs => rw [← cs.closure_canonicalGenerators_eq hH]
        congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact s₀.property; exact
            s₁.property]⟩
        rcases (by omega : (e ⟨x, hx⟩).val = 0 ∨ (e ⟨x, hx⟩).val = 1) with he | he <;>
          [left; right] <;> exact congrArg Subtype.val ((congrArg e.symm (Fin.ext he)).symm.trans
            (e.symm_apply_apply ⟨x, hx⟩)).symm
      exact hnc (commute_of_closure_pair_comm hcomm (hcl ▸ haH) (hcl ▸ hbH))
    · exact hinf
  let csI := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have hf : ∀ i j : Fin 2, CoxeterMatrix.infiniteDihedral i j =
      cs.reflectionSubgroupMatrix H (e.symm i) (e.symm j) :=
    Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by
        rw [CoxeterMatrix.infiniteDihedral_zero_one, cs.reflectionSubgroupMatrix_apply]
        exact hord_inf.symm⟩,
      Fin.forall_fin_two.mpr ⟨by
        rw [CoxeterMatrix.symmetric, CoxeterMatrix.infiniteDihedral_zero_one,
          cs.reflectionSubgroupMatrix_apply]
        change 0 = orderOf (s₁.val * s₀.val)
        rw [show s₁.val * s₀.val = (s₀.val * s₁.val)⁻¹ by
          rw [mul_inv_rev, (cs.mem_canonicalGenerators.mp s₀.property).1.inv,
            (cs.mem_canonicalGenerators.mp s₁.property).1.inv], orderOf_inv, hord_inf], by simp⟩⟩
  let eGroup := MulEquiv.ofBijective (csI.parabolicHom csH hf)
    ⟨csI.parabolicHom_injective hf, fun g ↦ by
      rw [← MonoidHom.mem_range, csI.range_parabolicHom hf, e.symm.surjective.range_eq,
        csH.parabolic_univ]; trivial⟩
  refine ⟨eGroup, fun g u ↦ ?_⟩
  set hu := (exists_leftInversions_inter_eq_reflectionSubgroup cs H u).choose
  have hu_eq := (exists_leftInversions_inter_eq_reflectionSubgroup cs H u).choose_spec
  have hsim (i) : eGroup (csI.simple i) = csH.simple (e.symm i) := csI.parabolicHom_simple hf i
  have hrefl_eq : csI.IsReflection g ↔ csH.IsReflection (eGroup g) :=
    ⟨fun ⟨w, i, hw⟩ ↦ ⟨eGroup w, e.symm i, by rw [hw, map_mul, map_mul, map_inv, hsim]⟩,
      fun ⟨w, s, hw⟩ ↦ ⟨eGroup.symm w, e s, eGroup.injective (by
        rw [map_mul, map_mul, map_inv, eGroup.apply_symm_apply, hsim, e.symm_apply_apply, hw])⟩⟩
  have hlen_e (w) : csI.length w = csH.length (eGroup w) := (csI.length_parabolicHom hf w).symm
  rw [csI.mem_leftInversions, CoxeterSystem.IsLeftInversion, hrefl_eq, hlen_e, hlen_e, map_mul,
    eGroup.apply_symm_apply]
  change csH.IsLeftInversion hu (eGroup g) ↔ _
  rw [← csH.mem_leftInversions, show eGroup g ∈ csH.leftInversions hu ↔
    (eGroup g).val ∈ cs.subLeftInversions H hu.val from by
      rw [subLeftInversions_eq_image_leftInversions cs hH hu]
      exact ⟨fun hg ↦ ⟨eGroup g, hg, rfl⟩,
        fun ⟨_, hy', hy'eq⟩ ↦ (Subtype.ext hy'eq) ▸ hy'⟩,
    ← hu_eq, cs.mem_subLeftInversions, and_iff_left (eGroup g).property]

private lemma not_mem_leftInversions_conj_of_notMem {V : Type*} {Γ : SimpleGraph V}
    {u s t : Γ.RightAngledCoxeterGroup}
    (hs : Γ.rightAngledCoxeterSystem.IsReflection s)
    (ht : Γ.rightAngledCoxeterSystem.IsReflection t) (hnc : ¬ Commute s t)
    (hs_not : s ∉ Γ.rightAngledCoxeterSystem.leftInversions u)
    (ht_mem : t ∈ Γ.rightAngledCoxeterSystem.leftInversions u) :
    s * t * s ∉ Γ.rightAngledCoxeterSystem.leftInversions u := by
  classical
  set cs := Γ.rightAngledCoxeterSystem; set H := Subgroup.closure ({s, t} : Set _)
  have hsH : s ∈ H := Subgroup.subset_closure (Set.mem_insert s {t})
  have htH : t ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem s rfl)
  obtain ⟨eGroup, hequiv⟩ := infiniteDihedralEquiv_of_not_commute hs ht hnc
  set csI := CoxeterMatrix.infiniteDihedral.toCoxeterSystem; intro hconj_mem
  have h1 := (hequiv (eGroup.symm ⟨t, htH⟩) u).mpr (by simpa using ht_mem)
  have h2 : eGroup.symm ⟨s, hsH⟩ ∉ csI.leftInversions _ :=
    fun h ↦ hs_not (by simpa using (hequiv _ u).mp h)
  have h3 := (hequiv (eGroup.symm ⟨s * t * s, mul_mem (mul_mem hsH htH) hsH⟩) u).mpr
    (by simpa using hconj_mem)
  rw [mem_leftInversions_infiniteDihedral_iff] at h1 h2 h3
  have hs_odd : csI.signedLength (eGroup.symm ⟨s, hsH⟩) % 2 ≠ 0 := by
    rw [← isReflection_infiniteDihedral_iff csI]
    exact (csI.mem_leftInversions.mp ((hequiv (eGroup.symm ⟨s, hsH⟩) s).mpr (by
      simpa using cs.mem_leftInversions.mpr ⟨hs, by
        rw [hs.mul_self, cs.length_one]
        exact Nat.pos_of_ne_zero (mt cs.length_eq_zero_iff.mp fun h ↦
          cs.not_isReflection_one (h ▸ hs))⟩))).1
  rw [show eGroup.symm ⟨s * t * s, mul_mem (mul_mem hsH htH) hsH⟩ =
      eGroup.symm ⟨s, hsH⟩ * eGroup.symm ⟨t, htH⟩ * eGroup.symm ⟨s, hsH⟩ from
    eGroup.injective (by simp), csI.signedLength_mul, csI.signedLength_mul] at h3
  simp only [hs_odd, ↓reduceIte, show (csI.signedLength (eGroup.symm ⟨s, hsH⟩) -
    csI.signedLength (eGroup.symm ⟨t, htH⟩)) % 2 = 0 by omega] at h3; omega

/-- **Nesting / commutation of separated reflections**: in `W(Γ)`, any reflection in
`(L x ∩ L y) \ L z` commutes with any reflection in `(L y ∩ L z) \ L x`. -/
theorem commute_of_mem_leftInversions_sdiff {V : Type*} {Γ : SimpleGraph V}
    {x y z a b : Γ.RightAngledCoxeterGroup}
    (ha : a ∈ (Γ.rightAngledCoxeterSystem.leftInversions x ∩
      Γ.rightAngledCoxeterSystem.leftInversions y) \
      Γ.rightAngledCoxeterSystem.leftInversions z)
    (hb : b ∈ (Γ.rightAngledCoxeterSystem.leftInversions y ∩
      Γ.rightAngledCoxeterSystem.leftInversions z) \
      Γ.rightAngledCoxeterSystem.leftInversions x) : Commute a b := by
  classical
  by_contra hnc; set cs := Γ.rightAngledCoxeterSystem; set H := Subgroup.closure ({a, b} : Set _)
  have haH : a ∈ H := Subgroup.subset_closure (Set.mem_insert a {b})
  have hbH : b ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
  obtain ⟨eGroup, hequiv⟩ := infiniteDihedralEquiv_of_not_commute
    (cs.isReflection_of_mem_leftInversions ha.1.1)
    (cs.isReflection_of_mem_leftInversions hb.1.1) hnc
  set csI := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  have h1 := (hequiv (eGroup.symm ⟨a, haH⟩) x).mpr (by simpa using ha.1.1)
  have h2 := (hequiv (eGroup.symm ⟨a, haH⟩) y).mpr (by simpa using ha.1.2)
  have h3 : eGroup.symm ⟨a, haH⟩ ∉ csI.leftInversions _ :=
    fun h ↦ ha.2 (by simpa using (hequiv _ z).mp h)
  have h4 : eGroup.symm ⟨b, hbH⟩ ∉ csI.leftInversions _ :=
    fun h ↦ hb.2 (by simpa using (hequiv _ x).mp h)
  have h5 := (hequiv (eGroup.symm ⟨b, hbH⟩) y).mpr (by simpa using hb.1.1)
  have h6 := (hequiv (eGroup.symm ⟨b, hbH⟩) z).mpr (by simpa using hb.1.2)
  rw [mem_leftInversions_infiniteDihedral_iff] at h1 h2 h3 h4 h5 h6; omega

end DihedralAndNesting

/-! ### Centralizers and the four-cycle obstruction -/

section CentralizerAndFourCycle

private def racgZModTwoHom {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) :
    Γ.RightAngledCoxeterGroup →* Multiplicative (V → ZMod 2) :=
  Γ.racgLift (fun v ↦ Multiplicative.ofAdd (Pi.single v (1 : ZMod 2)))
    (fun v ↦ Multiplicative.toAdd.injective (by
      ext u; simp only [toAdd_mul, toAdd_ofAdd, toAdd_one, Pi.add_apply, Pi.zero_apply,
        Pi.single_apply]
      by_cases h : u = v <;> simp [h, show (1 : ZMod 2) + 1 = 0 by decide]))
    (fun {_ _} _ ↦ Commute.all _ _)

private lemma racgZModTwoHom_simple {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) (v : V) :
    racgZModTwoHom Γ (Γ.rightAngledCoxeterSystem.simple v) =
      Multiplicative.ofAdd (Pi.single v (1 : ZMod 2)) := by
  rw [← Γ.racgSimple_def, racgZModTwoHom]
  exact Γ.racgLift_racgSimple _ _ (fun {_ _} _ ↦ Commute.all _ _) v

private lemma racgZModTwoHom_mem_parabolic {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    {S : Set V} {w : Γ.RightAngledCoxeterGroup}
    (hw : w ∈ Γ.rightAngledCoxeterSystem.parabolic S) {j : V} (hj : j ∉ S) :
    Multiplicative.toAdd (racgZModTwoHom Γ w) j = 0 := by
  obtain ⟨ω, hω, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_wordProd_eq_of_mem_parabolic hw
  clear hw; induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [Γ.rightAngledCoxeterSystem.wordProd_cons, map_mul, toAdd_mul, Pi.add_apply,
      ih fun u hu ↦ hω u (List.mem_cons_of_mem a hu), add_zero, racgZModTwoHom_simple,
      toAdd_ofAdd, Pi.single_eq_of_ne (fun h ↦ hj (by rw [h]; exact hω a List.mem_cons_self))]

private lemma leftInversions_subset_parabolic {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {S : Set B} {w : W} (hw : w ∈ cs.parabolic S) :
    cs.leftInversions w ⊆ cs.parabolic S := by
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    intro r hr; by_cases hw1 : w = 1
    · subst hw1; simp at hr
    · obtain ⟨i, hiS, hiR⟩ := cs.exists_rightDescent_mem_of_mem_parabolic_of_ne_one hw hw1
      set w' := w * cs.simple i; have hw'P := mul_mem hw (cs.simple_mem_parabolic hiS)
      have hw'_len : cs.length w' < n := by
        have h := cs.isRightDescent_iff.mp hiR; change cs.length w' + 1 = cs.length w at h; omega
      rw [show w = w' * cs.simple i by simp [w'], cs.leftInversions_mul, cs.leftInversions_simple,
        Set.image_singleton] at hr
      rcases (Set.mem_symmDiff.mp hr).elim (Or.inl ∘ And.left) (Or.inr ∘ And.left) with
        hr' | rfl
      · exact ih _ hw'_len hw'P rfl hr'
      · exact mul_mem (mul_mem hw'P (cs.simple_mem_parabolic hiS)) (inv_mem hw'P)

private lemma commute_csSimple_of_adj {V : Type*} {Γ : SimpleGraph V} {u v : V} (h : Γ.Adj u v) :
    Commute (Γ.rightAngledCoxeterSystem.simple u) (Γ.rightAngledCoxeterSystem.simple v) := by
  simpa only [← Γ.racgSimple_def] using Γ.commute_racgSimple_of_adj h

private lemma commute_csSimple_iff_mem_insert_neighborSet {V : Type*} {Γ : SimpleGraph V}
    {u v : V} : Commute (Γ.rightAngledCoxeterSystem.simple u)
      (Γ.rightAngledCoxeterSystem.simple v) ↔ u ∈ insert v (Γ.neighborSet v) := by
  set cs := Γ.rightAngledCoxeterSystem; refine ⟨fun hcomm ↦ ?_, fun hu ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; exact Set.mem_insert u _
    · right; rw [mem_neighborSet]; by_contra hnadj
      have hord : orderOf (cs.simple v * cs.simple u) = 0 := by
        rw [cs.orderOf_simple_mul_simple,
          Γ.rightAngledCoxeterMatrix_apply_of_not_adj (Ne.symm huv) hnadj]
      have hsq : (cs.simple v * cs.simple u) ^ 2 = 1 := by
        rw [pow_two, mul_assoc, ← mul_assoc (cs.simple u), hcomm.eq, mul_assoc,
          cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
      have := orderOf_dvd_of_pow_eq_one hsq; rw [hord, zero_dvd_iff] at this; omega
  · rcases hu with rfl | hadj <;> [rfl; exact (commute_csSimple_of_adj hadj).symm]

private lemma centralizer_simple_eq_parabolic {V : Type*} (Γ : SimpleGraph V) (v : V)
    (g : Γ.RightAngledCoxeterGroup) : Commute g (Γ.rightAngledCoxeterSystem.simple v) ↔
      g ∈ Γ.rightAngledCoxeterSystem.parabolic (insert v (Γ.neighborSet v)) := by
  set cs := Γ.rightAngledCoxeterSystem; set I := insert v (Γ.neighborSet v)
  refine ⟨fun hcomm ↦ ?_, fun hg ↦ ?_⟩
  · induction hn : cs.length g using Nat.strong_induction_on generalizing g with
    | _ n ih =>
      by_cases hg1 : g = 1
      · subst hg1; exact one_mem _
      · by_cases hL : cs.IsLeftDescent g v
        · have hlen : cs.length (cs.simple v * g) < n := by
            have := cs.isLeftDescent_iff.mp hL; omega
          simpa using mul_mem (cs.simple_mem_parabolic (Set.mem_insert v _)) (ih _ hlen _
            (by rw [Commute, SemiconjBy, mul_assoc, hcomm.eq, ← mul_assoc]) rfl)
        · have hv_not : cs.simple v ∉ cs.leftInversions g := fun hm ↦
            hL ((cs.isLeftInversion_simple_iff_isLeftDescent g v).mp (cs.mem_leftInversions.mp hm))
          have hne_s {t} (h : cs.simple v * t * cs.simple v = cs.simple v) : t = cs.simple v := by
            simpa [mul_assoc, cs.simple_mul_simple_self] using
              congrArg (cs.simple v * · * cs.simple v) h
          have hcomm_all {t} (ht : t ∈ cs.leftInversions g) : Commute (cs.simple v) t := by
            by_contra hnc; refine not_mem_leftInversions_conj_of_notMem (cs.isReflection_simple v)
              (cs.isReflection_of_mem_leftInversions ht) hnc hv_not ht ?_
            have hmem : cs.simple v * t * cs.simple v ∈ cs.leftInversions (g * cs.simple v) := by
              rw [hcomm.eq, cs.leftInversions_mul, cs.leftInversions_simple, Set.mem_symmDiff]
              exact Or.inr ⟨⟨t, ht, by simp [cs.inv_simple]⟩,
                fun h ↦ hv_not (hne_s (Set.mem_singleton_iff.mp h) ▸ ht)⟩
            rw [cs.leftInversions_mul, cs.leftInversions_simple, Set.image_singleton,
              show g * cs.simple v * g⁻¹ = cs.simple v by
                rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one], Set.mem_symmDiff] at hmem
            exact hmem.elim And.left fun ⟨h, _⟩ ↦
              absurd (hne_s (Set.mem_singleton_iff.mp h) ▸ ht) hv_not
          obtain ⟨i, hiL⟩ := cs.exists_leftDescent_of_ne_one hg1
          have hiI : i ∈ I := commute_csSimple_iff_mem_insert_neighborSet.mp (Commute.symm
            (hcomm_all (cs.mem_leftInversions.mpr
              ((cs.isLeftInversion_simple_iff_isLeftDescent g i).mpr hiL))))
          have hlen : cs.length (cs.simple i * g) < n := by
            have := cs.isLeftDescent_iff.mp hiL; omega
          exact (show cs.simple i * (cs.simple i * g) = g by
              rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]) ▸
            mul_mem (cs.simple_mem_parabolic hiI) (ih _ hlen _
              ((commute_csSimple_iff_mem_insert_neighborSet.mpr hiI).mul_left hcomm) rfl)
  · obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hg; clear hg
    induction ω with
    | nil => simp
    | cons a ω ih =>
      rw [cs.wordProd_cons]
      exact (commute_csSimple_iff_mem_insert_neighborSet.mpr (hω a List.mem_cons_self)).mul_left
        (ih fun u hu ↦ hω u (List.mem_cons_of_mem a hu))

/-- In `W(Γ)`, the centralizer of a simple reflection `Γ.racgSimple v` is the standard parabolic
subgroup `W({v} ∪ N_Γ(v))` generated by the closed neighborhood of `v`. -/
theorem centralizer_racgSimple_eq_parabolic {V : Type*} (Γ : SimpleGraph V) (v : V)
    (g : Γ.RightAngledCoxeterGroup) : Commute g (Γ.racgSimple v) ↔
      g ∈ Γ.rightAngledCoxeterSystem.parabolic (insert v (Γ.neighborSet v)) := by
  rw [Γ.racgSimple_def]; exact centralizer_simple_eq_parabolic Γ v g

private lemma exists_eq_conj_simple_of_isReflection_mem_parabolic {V : Type*} {Γ : SimpleGraph V}
    {S : Set V} {t : Γ.RightAngledCoxeterGroup} (ht : Γ.rightAngledCoxeterSystem.IsReflection t)
    (htP : t ∈ Γ.rightAngledCoxeterSystem.parabolic S) :
    ∃ w ∈ Γ.rightAngledCoxeterSystem.parabolic S, ∃ x ∈ S,
      t = w * Γ.rightAngledCoxeterSystem.simple x * w⁻¹ ∧
      Γ.rightAngledCoxeterSystem.length t = 2 * Γ.rightAngledCoxeterSystem.length w + 1 := by
  set cs := Γ.rightAngledCoxeterSystem
  obtain ⟨u, x, rfl, hlen⟩ := ht.exists_eq_mul_simple_mul_inv_and_length
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u; set σ := ω ++ [x] ++ ω.reverse
  have hprod : cs.wordProd σ = cs.wordProd ω * cs.simple x * (cs.wordProd ω)⁻¹ := by
    simp only [σ, cs.wordProd_append, cs.wordProd_singleton, cs.wordProd_reverse]
  have hred : cs.IsReduced σ := by
    rw [CoxeterSystem.IsReduced, hprod, hlen, hω.eq]; simp [σ]; omega
  have hσ {j} (hj : j ∈ σ) : j ∈ S := cs.simple_mem_parabolic_iff.mp
    (cs.simple_mem_parabolic_of_isReduced σ hred (hprod ▸ htP) j hj)
  exact ⟨cs.wordProd ω, cs.wordProd_mem_parabolic fun j hj ↦ hσ (by simp [σ, hj]),
    x, hσ (by simp [σ]), rfl, hlen⟩

private lemma isReflection_mem_parabolic_insert_ne {V : Type*} {Γ : SimpleGraph V}
    {v : V} {S : Set V} (hadj : ∀ u ∈ S, Γ.Adj v u) {t : Γ.RightAngledCoxeterGroup}
    (ht : Γ.rightAngledCoxeterSystem.IsReflection t)
    (htP : t ∈ Γ.rightAngledCoxeterSystem.parabolic (insert v S))
    (hne : t ≠ Γ.rightAngledCoxeterSystem.simple v) :
    t ∈ Γ.rightAngledCoxeterSystem.parabolic S := by
  set cs := Γ.rightAngledCoxeterSystem
  obtain ⟨w, hwP, x, hx, rfl, -⟩ := exists_eq_conj_simple_of_isReflection_mem_parabolic ht htP
  have hcv {u} (hu : u ∈ cs.parabolic (insert v S)) : Commute (cs.simple v) u := by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hu; clear hu
    induction ω with | nil => simp | cons a ω ih =>
      rw [cs.wordProd_cons]; rcases hω a List.mem_cons_self with rfl | haS
      · exact (Commute.refl _).mul_right (ih fun b hb ↦ hω b (List.mem_cons_of_mem _ hb))
      · exact (commute_csSimple_of_adj (hadj a haS)).mul_right
          (ih fun b hb ↦ hω b (List.mem_cons_of_mem _ hb))
  have hxS : x ∈ S := (Set.mem_insert_iff.mp hx).resolve_left fun h ↦
    hne (by subst h; rw [(hcv hwP).symm.eq, mul_assoc, mul_inv_cancel, mul_one])
  obtain ⟨ω, hω, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hwP; clear hwP ht htP hne
  induction ω with
  | nil => rw [cs.wordProd_nil, one_mul, inv_one, mul_one]; exact cs.simple_mem_parabolic hxS
  | cons a ω ih =>
    have hω' : ∀ i ∈ ω, i ∈ insert v S := fun i hi ↦ hω i (List.mem_cons_of_mem a hi)
    rw [show cs.wordProd (a :: ω) * cs.simple x * (cs.wordProd (a :: ω))⁻¹ =
        cs.simple a * (cs.wordProd ω * cs.simple x * (cs.wordProd ω)⁻¹) * cs.simple a by
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple]; group]
    rcases hω a List.mem_cons_self with rfl | haS
    · have hcw : Commute (cs.simple a) (cs.wordProd ω * cs.simple x * (cs.wordProd ω)⁻¹) :=
        ((hcv (cs.wordProd_mem_parabolic hω')).mul_right
          (hcv (cs.simple_mem_parabolic hx))).mul_right
          (hcv (inv_mem (cs.wordProd_mem_parabolic hω')))
      rw [hcw.eq, mul_assoc, cs.simple_mul_simple_self, mul_one]; exact ih hω'
    · exact mul_mem (mul_mem (cs.simple_mem_parabolic haS) (ih hω')) (cs.simple_mem_parabolic haS)

private lemma commute_simple_of_commute_parabolic {V : Type*} {Γ : SimpleGraph V} {u v j : V}
    {a b : Γ.RightAngledCoxeterGroup} (hb_r : Γ.rightAngledCoxeterSystem.IsReflection b)
    (ha_mem : a ∈ Γ.rightAngledCoxeterSystem.parabolic (Γ.neighborSet v))
    (hb_mem : b ∈ Γ.rightAngledCoxeterSystem.parabolic (Γ.neighborSet u))
    (hj_in_a : Γ.rightAngledCoxeterSystem.simple j ∈
      Γ.rightAngledCoxeterSystem.leftInversions a)
    (huj : ¬ Commute (Γ.rightAngledCoxeterSystem.simple u) (Γ.rightAngledCoxeterSystem.simple j))
    (hvb : ¬ Commute (Γ.rightAngledCoxeterSystem.simple v) b) (hab : Commute a b) :
    Commute (Γ.rightAngledCoxeterSystem.simple j) b := by
  classical
  set cs := Γ.rightAngledCoxeterSystem; by_contra hj_nc_b
  have hj_not_u : j ∉ Γ.neighborSet u := fun hju ↦ huj (commute_csSimple_of_adj hju)
  have hb0 {r} (hr : r ∈ cs.leftInversions b) :
      Multiplicative.toAdd (racgZModTwoHom Γ r) j = 0 :=
    racgZModTwoHom_mem_parabolic (leftInversions_subset_parabolic cs hb_mem hr) hj_not_u
  have hj_not_b : cs.simple j ∉ cs.leftInversions b := fun hmem ↦ by
    have h0 := hb0 hmem
    rw [racgZModTwoHom_simple, toAdd_ofAdd, Pi.single_eq_same] at h0; revert h0; decide
  have hj_in_ab : cs.simple j ∈ cs.leftInversions (a * b) := by
    rw [cs.leftInversions_mul, Set.mem_symmDiff]; left; refine ⟨hj_in_a, ?_⟩
    rintro ⟨r, hr, heq⟩
    have hcon := congrArg (fun g ↦ Multiplicative.toAdd (racgZModTwoHom Γ g) j) heq
    dsimp only at hcon; simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, Pi.add_apply,
      Pi.neg_apply] at hcon; dsimp only [cs] at hcon
    rw [racgZModTwoHom_simple, toAdd_ofAdd, Pi.single_eq_same, hb0 hr, add_zero, CharTwo.neg_eq,
      CharTwo.add_self_eq_zero] at hcon; revert hcon; decide
  rw [hab.eq, cs.leftInversions_mul, Set.mem_symmDiff] at hj_in_ab
  have hbjb_in_a : b * cs.simple j * b ∈ cs.leftInversions a := by
    rcases hj_in_ab with ⟨h, _⟩ | ⟨⟨r, _, heq⟩, _⟩
    · exact absurd h hj_not_b
    · rwa [show b * cs.simple j * b = r by
        rw [← heq, ← mul_assoc, ← mul_assoc, hb_r.mul_self, one_mul, mul_assoc, inv_mul_cancel,
          mul_one]]
  have hb_not_a : b ∉ cs.leftInversions a := fun hmem ↦ hvb
    ((centralizer_simple_eq_parabolic Γ v b).mpr (cs.parabolic_mono (Set.subset_insert _ _)
      (leftInversions_subset_parabolic cs ha_mem hmem))).symm
  exact not_mem_leftInversions_conj_of_notMem hb_r (cs.isReflection_simple j)
    (fun hc ↦ hj_nc_b hc.symm) hb_not_a hj_in_a hbjb_in_a

private lemma not_commute_mulAut {G : Type*} [Group G] (c : MulAut G) {x y x' y' : G}
    (hx : c x = x') (hy : c y = y') (hnc : ¬ Commute x y) : ¬ Commute x' y' := fun h ↦
  hnc (c.injective (by rw [map_mul, map_mul, hx, hy]; exact h.eq))

/-- **Four-cycle obstruction in `W(Γ)`**: if `Γ.HasChordalFourCycles`, it is impossible to find
reflections `a₁, a₂, b₁, b₂` with `¬ Commute a₁ a₂`, `¬ Commute b₁ b₂`, and
`Commute a_i b_j` for all `i, j ∈ {1, 2}`. -/
theorem no_commuting_noncommuting_reflection_pairs {V : Type*} {Γ : SimpleGraph V}
    (hno : Γ.HasChordalFourCycles) {a₁ a₂ b₁ b₂ : Γ.RightAngledCoxeterGroup}
    (ha₁ : Γ.rightAngledCoxeterSystem.IsReflection a₁)
    (ha₂ : Γ.rightAngledCoxeterSystem.IsReflection a₂)
    (hb₁ : Γ.rightAngledCoxeterSystem.IsReflection b₁)
    (hb₂ : Γ.rightAngledCoxeterSystem.IsReflection b₂)
    (ha : ¬ Commute a₁ a₂) (hb : ¬ Commute b₁ b₂) (h11 : Commute a₁ b₁)
    (h12 : Commute a₁ b₂) (h21 : Commute a₂ b₁) (h22 : Commute a₂ b₂) : False := by
  set cs := Γ.rightAngledCoxeterSystem
  have aux : ∀ (n : ℕ) {u v : V} (hv : v ∈ Γ.neighborSet u) (a b : Γ.RightAngledCoxeterGroup),
      cs.length a = n → cs.IsReflection a → cs.IsReflection b →
      a ∈ cs.parabolic (Γ.neighborSet v) → b ∈ cs.parabolic (Γ.neighborSet u) →
      ¬ Commute (cs.simple u) a → ¬ Commute (cs.simple v) b → Commute a b → False := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
      intro u v hv a b hna ha_r hb_r ha_mem hb_mem hua hvb hab
      obtain ⟨w, hwP, x, hx, hax, hlen⟩ :=
        exists_eq_conj_simple_of_isReflection_mem_parabolic ha_r ha_mem
      have hlen' : cs.length a = 2 * cs.length w + 1 := hlen
      by_cases hw1 : w = 1
      · subst hw1; rw [one_mul, inv_one, mul_one] at hax; subst hax
        have hux : ¬ Γ.Adj u x := fun h ↦ hua (commute_csSimple_of_adj h)
        have hb_in : b ∈ cs.parabolic (Γ.neighborSet u ∩ insert x (Γ.neighborSet x)) := by
          rw [cs.parabolic_inf]; exact ⟨hb_mem, (centralizer_simple_eq_parabolic Γ x b).mp hab.symm⟩
        obtain ⟨y, ⟨hyu, hyx⟩, hyv⟩ :
            ∃ y ∈ Γ.neighborSet u ∩ insert x (Γ.neighborSet x), y ∉ insert v (Γ.neighborSet v) := by
          by_contra hnone; push Not at hnone
          exact hvb
            ((centralizer_simple_eq_parabolic Γ v b).mpr (cs.parabolic_mono hnone hb_in)).symm
        have hxy : Γ.Adj x y := hyx.elim (fun h ↦ absurd h.symm (fun h' ↦ hux (h' ▸ hyu))) id
        exact (hno hv.ne (fun h ↦ hua (h ▸ Commute.refl _)) hyu.ne hx.ne
          (fun h ↦ hyv (h ▸ Set.mem_insert v _)) hxy.ne hv hx hxy hyu.symm).elim
          hux (fun h ↦ hyv (Set.mem_insert_of_mem v h))
      · obtain ⟨σ, hσ_red, hσ_mem, hw_eq⟩ :=
          cs.exists_isReduced_wordProd_eq_of_mem_parabolic hwP
        cases σ with
        | nil => exact absurd (by rw [← hw_eq, cs.wordProd_nil]) hw1
        | cons j σ' =>
          set w' := cs.wordProd σ'; have hjv : j ∈ Γ.neighborSet v := hσ_mem j List.mem_cons_self
          have hw_split : w = cs.simple j * w' := by rw [← hw_eq, cs.wordProd_cons]
          have hw'_len : cs.length w' + 1 = cs.length w := by
            have hred' := hσ_red.drop 1; simp only [List.drop_succ_cons, List.drop_zero] at hred'
            rw [← hw_eq, hσ_red.eq, List.length_cons, hred'.eq]
          set a' := cs.simple j * a * cs.simple j
          have ha'_eq : a' = w' * cs.simple x * w'⁻¹ := by
            dsimp only [a']; rw [hax, hw_split, mul_inv_rev, cs.inv_simple]; simp only [mul_assoc]
            rw [← mul_assoc (cs.simple j), cs.simple_mul_simple_self, one_mul, mul_one]
          have ha'_len_lt : cs.length a' + 1 < n := by
            have h1 := cs.length_mul_le (w' * cs.simple x) w'⁻¹
            have h2 := cs.length_mul_le w' (cs.simple x)
            rw [cs.length_inv] at h1; rw [cs.length_simple] at h2; rw [ha'_eq]; omega
          have ha'_r : cs.IsReflection a' := by
            simpa only [cs.inv_simple] using ha_r.conj (cs.simple j)
          have ha'_mem : a' ∈ cs.parabolic (Γ.neighborSet v) :=
            mul_mem (mul_mem (cs.simple_mem_parabolic hjv) ha_mem) (cs.simple_mem_parabolic hjv)
          by_cases huj : Commute (cs.simple u) (cs.simple j)
          · let c := MulAut.conj (cs.simple j)
            have hc_def (z) : c z = cs.simple j * z * cs.simple j := by
              simp [c, MulAut.conj_apply, cs.inv_simple]
            have hcu : c (cs.simple u) = cs.simple u := by
              rw [hc_def, ← huj.eq, mul_assoc, cs.simple_mul_simple_self, mul_one]
            have hcv : c (cs.simple v) = cs.simple v := by
              rw [hc_def, ← (commute_csSimple_of_adj hjv).eq, mul_assoc,
                cs.simple_mul_simple_self, mul_one]
            have hcb_r : cs.IsReflection (c b) := by
              simpa [hc_def, cs.inv_simple] using hb_r.conj (cs.simple j)
            have hb'_mem : c b ∈ cs.parabolic (Γ.neighborSet u) :=
              isReflection_mem_parabolic_insert_ne (fun _ h ↦ h) hcb_r
                ((centralizer_simple_eq_parabolic Γ u (c b)).mp (hcu ▸
                  ((centralizer_simple_eq_parabolic Γ u b).mpr
                    (cs.parabolic_mono (Set.subset_insert _ _) hb_mem)).map c))
                (fun heq ↦ hvb ((c.injective (heq.trans hcu.symm)) ▸
                  (commute_csSimple_of_adj hv).symm))
            exact ih _ (Nat.lt_of_succ_lt ha'_len_lt) hv a' (c b) rfl ha'_r hcb_r ha'_mem hb'_mem
              (not_commute_mulAut c hcu (hc_def a) hua) (not_commute_mulAut c hcv rfl hvb)
              (by rw [show a' = c a from (hc_def a).symm]; exact hab.map c)
          · exact ih _ (by rw [cs.length_simple, ← hna]; omega) hv (cs.simple j) b rfl
              (cs.isReflection_simple j) hb_r (cs.simple_mem_parabolic hjv) hb_mem huj hvb
              (commute_simple_of_commute_parabolic hb_r ha_mem hb_mem (cs.mem_leftInversions.mpr
                ⟨cs.isReflection_simple j, by
                  have h1 := cs.length_mul_le a' (cs.simple j)
                  rw [show a' * cs.simple j = cs.simple j * a by
                    simp [a', mul_assoc, cs.simple_mul_simple_self], cs.length_simple] at h1
                  dsimp only [cs] at h1 ha'_len_lt hna hw'_len hlen' ⊢; omega⟩) huj hvb hab)
  obtain ⟨w₀, u, rfl⟩ := ha₁; let c₀ := MulAut.conj w₀⁻¹
  have hc₀_u : c₀ (w₀ * cs.simple u * w₀⁻¹) = cs.simple u := by simp [c₀, mul_assoc]
  have h11' : Commute (cs.simple u) (c₀ b₁) := hc₀_u ▸ (h11.map c₀)
  have h12' : Commute (cs.simple u) (c₀ b₂) := hc₀_u ▸ (h12.map c₀)
  have ha' := not_commute_mulAut c₀ hc₀_u rfl ha; have hb' := not_commute_mulAut c₀ rfl rfl hb
  have hb1_par : c₀ b₁ ∈ cs.parabolic (Γ.neighborSet u) :=
    isReflection_mem_parabolic_insert_ne (fun _ h ↦ h) (hb₁.conj w₀⁻¹)
      ((centralizer_simple_eq_parabolic Γ u (c₀ b₁)).mp h11'.symm) (fun heq ↦ hb' (heq ▸ h12'))
  obtain ⟨y, hyP, v, hv, hy_eq, -⟩ :=
    exists_eq_conj_simple_of_isReflection_mem_parabolic (hb₁.conj w₀⁻¹) hb1_par
  have hy_comm := (centralizer_simple_eq_parabolic Γ u y).mpr
    (cs.parabolic_mono (Set.subset_insert _ _) hyP)
  let cy := MulAut.conj y⁻¹
  have hcu : cy (cs.simple u) = cs.simple u := by
    simp only [cy, MulAut.conj_apply, inv_inv]; rw [mul_assoc, hy_comm.symm.eq, inv_mul_cancel_left]
  have hcb1 : cy (c₀ b₁) = cs.simple v := by
    have hy_eq' : c₀ b₁ = y * cs.simple v * y⁻¹ := hy_eq
    simp only [cy, MulAut.conj_apply, hy_eq']; group
  have ha2_mem : cy (c₀ a₂) ∈ cs.parabolic (Γ.neighborSet v) :=
    isReflection_mem_parabolic_insert_ne (fun _ h ↦ h) ((ha₂.conj w₀⁻¹).conj y⁻¹)
      ((centralizer_simple_eq_parabolic Γ v _).mp (hcb1 ▸ ((h21.map c₀).map cy)))
      (fun heq ↦ ha' (cy.injective (by
        rw [map_mul, map_mul, hcu, heq]; exact (commute_csSimple_of_adj hv).eq)))
  have hb2_mem : cy (c₀ b₂) ∈ cs.parabolic (Γ.neighborSet u) :=
    isReflection_mem_parabolic_insert_ne (fun _ h ↦ h) ((hb₂.conj w₀⁻¹).conj y⁻¹)
      ((centralizer_simple_eq_parabolic Γ u _).mp (hcu ▸ (h12'.symm.map cy)))
      (fun heq ↦ hb' (cy.injective (by
        rw [map_mul, map_mul, hcb1, heq]; exact (commute_csSimple_of_adj hv).symm.eq)))
  exact aux (cs.length (cy (c₀ a₂))) hv (cy (c₀ a₂)) (cy (c₀ b₂)) rfl
    ((ha₂.conj w₀⁻¹).conj y⁻¹) ((hb₂.conj w₀⁻¹).conj y⁻¹) ha2_mem hb2_mem
    (not_commute_mulAut cy hcu rfl ha') (not_commute_mulAut cy hcb1 rfl hb') ((h22.map c₀).map cy)

end CentralizerAndFourCycle

/-! ### Cardinality bound for pairwise commuting reflections -/

section CommutingReflectionsBound

/-- Any set of pairwise commuting reflections in `W(Γ)` (for finite `V`) has cardinality at most
`Fintype.card V`, proved via orthogonality of their positive roots under `geometricForm`. -/
theorem ncard_le_card_of_pairwise_commute_isReflection {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} {R : Set Γ.RightAngledCoxeterGroup}
    (hR : ∀ r ∈ R, Γ.rightAngledCoxeterSystem.IsReflection r)
    (hcomm : R.Pairwise Commute) : R.ncard ≤ Fintype.card V := by
  classical
  set cs := Γ.rightAngledCoxeterSystem; set M := Γ.rightAngledCoxeterMatrix
  have hfinset : ∀ T : Finset Γ.RightAngledCoxeterGroup,
      (T : Set Γ.RightAngledCoxeterGroup) ⊆ R → T.card ≤ Fintype.card V := fun T hT ↦ by
    let β : T → V →₀ ℝ :=
        fun x ↦ (cs.reflectionOfPosRoot.symm ⟨x.val, hR x.val (hT x.property)⟩).val
    have hself (x : T) : M.geometricForm (β x) (β x) = 1 :=
      cs.geometricForm_self_of_mem_geometricRoots
        (cs.mem_posGeometricRoots.mp (cs.reflectionOfPosRoot.symm ⟨x.val, hR x.val
            (hT x.property)⟩).property).1
    have horth {x y : T} (hxy : x ≠ y) : M.geometricForm (β x) (β y) = 0 := by
      have hne : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
      rcases commute_or_orderOf_mul_eq_zero_of_isReflection
          (hR x.val (hT x.property)) (hR y.val (hT y.property)) hne with ⟨hz, _⟩ | hinf
      · exact hz
      · have hsq : (x.val * y.val) ^ 2 = 1 := by
          rw [pow_two, mul_assoc, ← mul_assoc y.val, (hcomm (hT x.property)
              (hT y.property) hne).symm.eq,
            mul_assoc, (hR y.val (hT y.property)).mul_self, mul_one, (hR x.val
                (hT x.property)).mul_self]
        have := orderOf_dvd_of_pow_eq_one hsq; rw [hinf, zero_dvd_iff] at this; omega
    have hli : LinearIndependent ℝ β := Fintype.linearIndependent_iff.mpr fun g hg x ↦ by
      have hev := congrArg (M.geometricForm (β x)) hg
      rw [map_sum, map_zero, Finset.sum_eq_single x] at hev
      · rw [map_smul, smul_eq_mul, hself, mul_one] at hev; exact hev
      · exact fun y _ hyx ↦ by rw [map_smul, smul_eq_mul, horth hyx.symm, mul_zero]
      · exact fun hx ↦ absurd (Finset.mem_univ x) hx
    have hrk : Module.finrank ℝ (V →₀ ℝ) = Fintype.card V := by
      rw [(Finsupp.linearEquivFunOnFinite ℝ ℝ V).finrank_eq, Module.finrank_fintype_fun_eq_card]
    simpa [Fintype.card_coe, hrk] using hli.fintype_card_le_finrank
  have hfin : R.Finite := by_contra fun hinf ↦ by
    obtain ⟨T, hTR, hT⟩ := Set.Infinite.exists_subset_card_eq hinf (Fintype.card V + 1)
    have := hfinset T hTR; omega
  simpa [Set.ncard_eq_toFinset_card R hfin] using hfinset hfin.toFinset (by simp)

end CommutingReflectionsBound

/-! ### Moussong's Gromov hyperbolicity theorem -/

section MoussongMain

/-- **Moussong's Gromov Hyperbolicity Theorem (word metric form)**: if `Γ` is a finite simple graph
whose four-cycles all have chords (`Γ.HasChordalFourCycles`), then the Cayley metric space
`Group.WithWordDist (Set.range Γ.racgSimple)` of `W(Γ)` is `(2 * Fintype.card V)`-Gromov
hyperbolic. -/
theorem HasChordalFourCycles.isGromovHyperbolicWith_withWordDist_racg {V : Type*} [Fintype V]
    {Γ : SimpleGraph V} (hno : Γ.HasChordalFourCycles) :
    Metric.IsGromovHyperbolicWith (2 * (Fintype.card V : ℝ))
      (Group.WithWordDist (Set.range Γ.racgSimple)) := by
  set cs := Γ.rightAngledCoxeterSystem
  refine Metric.IsGromovHyperbolicWith.of_basepoint (Nat.cast_nonneg _) (.ofGroup 1)
    fun x y z ↦ ?_
  rw [← Group.WithWordDist.ofGroup_toGroup x, ← Group.WithWordDist.ofGroup_toGroup y,
    ← Group.WithWordDist.ofGroup_toGroup z, gromovProduct_one_withWordDist_racg,
    gromovProduct_one_withWordDist_racg, gromovProduct_one_withWordDist_racg]
  set X := cs.leftInversions x.toGroup; set Y := cs.leftInversions y.toGroup
  set Z := cs.leftInversions z.toGroup; set A := (X ∩ Y) \ Z; set B := (Y ∩ Z) \ X
  have hpair : A.Pairwise Commute ∨ B.Pairwise Commute := by
    by_contra hboth; simp only [not_or, Set.Pairwise, not_forall] at hboth
    obtain ⟨⟨a₁, ha₁, a₂, ha₂, -, ha⟩, ⟨b₁, hb₁, b₂, hb₂, -, hb⟩⟩ := hboth
    exact no_commuting_noncommuting_reflection_pairs hno
      (cs.isReflection_of_mem_leftInversions ha₁.1.1)
      (cs.isReflection_of_mem_leftInversions ha₂.1.1)
      (cs.isReflection_of_mem_leftInversions hb₁.1.1)
      (cs.isReflection_of_mem_leftInversions hb₂.1.1) ha hb
      (commute_of_mem_leftInversions_sdiff ha₁ hb₁) (commute_of_mem_leftInversions_sdiff ha₁ hb₂)
      (commute_of_mem_leftInversions_sdiff ha₂ hb₁) (commute_of_mem_leftInversions_sdiff ha₂ hb₂)
  have hsplit : ∀ {U W : Set Γ.RightAngledCoxeterGroup}, U.Finite → W.Finite →
      (∀ r ∈ U ∩ W, cs.IsReflection r) → ((U ∩ W) \ (X ∩ Z)).Pairwise Commute →
      (U ∩ W).ncard ≤ (X ∩ Z).ncard + Fintype.card V := fun {U W} hU hW hUW hP ↦ by
    have hsub : U ∩ W ⊆ (X ∩ Z) ∪ ((U ∩ W) \ (X ∩ Z)) := fun t ht ↦
      by_cases (fun hz : t ∈ X ∩ Z ↦ Or.inl hz) (fun hz ↦ Or.inr ⟨ht, hz⟩)
    exact (Set.ncard_le_ncard hsub (((cs.finite_leftInversions x.toGroup).inter_of_left Z).union
      ((hU.inter_of_left W).sdiff))).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        (ncard_le_card_of_pairwise_commute_isReflection (R := (U ∩ W) \ (X ∩ Z))
          (fun r hr ↦ hUW r hr.1) hP) _))
  have hcard_min : min (X ∩ Y).ncard (Y ∩ Z).ncard ≤ (X ∩ Z).ncard + Fintype.card V := by
    rcases hpair with hA | hB
    · exact (min_le_left _ _).trans (hsplit (cs.finite_leftInversions x.toGroup)
        (cs.finite_leftInversions y.toGroup) (fun _ h ↦ cs.isReflection_of_mem_leftInversions h.1)
        (by rwa [show (X ∩ Y) \ (X ∩ Z) = A by ext; simp [A]; tauto]))
    · exact (min_le_right _ _).trans (hsplit (cs.finite_leftInversions y.toGroup)
        (cs.finite_leftInversions z.toGroup) (fun _ h ↦ cs.isReflection_of_mem_leftInversions h.1)
        (by rwa [show (Y ∩ Z) \ (X ∩ Z) = B by ext; simp [B]; tauto]))
  have hreal : (min (X ∩ Y).ncard (Y ∩ Z).ncard : ℝ) ≤ (X ∩ Z).ncard + Fintype.card V := by
    exact_mod_cast hcard_min
  linarith [min_le_min (le_refl ((X ∩ Y).ncard : ℝ)) (le_refl ((Y ∩ Z).ncard : ℝ))]

private lemma wordLength_insert_one_range_racgSimple {V : Type*} (Γ : SimpleGraph V)
    (w : Γ.RightAngledCoxeterGroup) :
    Group.wordLength (insert (1 : Γ.RightAngledCoxeterGroup) (Set.range Γ.racgSimple)) w =
      Γ.rightAngledCoxeterSystem.length w := by
  rw [← Γ.wordLength_range_racgSimple w, Group.wordLength_def, Group.wordLength_def]; congr 1
  rw [Group.symmUnit_def, Group.symmUnit_def, inv_range_racgSimple, Set.inv_insert, inv_one,
    inv_range_racgSimple, Set.union_self, Set.union_self, Set.insert_eq, Set.union_comm {1},
    Set.union_assoc, Set.union_self]

/-- **Moussong's Gromov Hyperbolicity Theorem**: if `Γ` is a finite simple graph with chordal
four-cycles (`Γ.HasChordalFourCycles`), then `Γ.RightAngledCoxeterGroup` is word-hyperbolic
(`TauCeti.IsWordHyperbolicGroup`). -/
theorem HasChordalFourCycles.isWordHyperbolicGroup_rightAngledCoxeterGroup {V : Type*} [Finite V]
    {Γ : SimpleGraph V} (hno : Γ.HasChordalFourCycles) :
    TauCeti.IsWordHyperbolicGroup Γ.RightAngledCoxeterGroup := by
  let _ := Fintype.ofFinite V
  set S := insert (1 : Γ.RightAngledCoxeterGroup) (Set.range Γ.racgSimple)
  have hS : Group.IsFiniteSymmGenSet S := ⟨(Set.finite_range _).insert 1, Set.mem_insert 1 _,
    by rw [Set.inv_insert, inv_one, inv_range_racgSimple],
    by rw [Subgroup.closure_insert_one, Γ.closure_range_racgSimple]⟩
  let _ : MetricSpace Γ.RightAngledCoxeterGroup := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  let hiso : Group.WithWordDist S ≃ᵢ Group.WithWordDist (Set.range Γ.racgSimple) :=
    { toFun := fun x ↦ .ofGroup x.toGroup, invFun := fun x ↦ .ofGroup x.toGroup,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        simp only [Group.dist_withWordDist, Group.wordDist_def]; dsimp only [S]
        rw [wordLength_insert_one_range_racgSimple, wordLength_range_racgSimple] }
  exact (TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS).mpr
    ((hS.wordMetricEquivWithWordDist.trans hiso).isGromovHyperbolic_iff.mpr
      hno.isGromovHyperbolicWith_withWordDist_racg.isGromovHyperbolic)

/-- **Moussong's Theorem (flag-no-square clique-complex form)**: if the Whitney clique complex
`Γ.cliqueComplex` of a finite simple graph `Γ` is flag-no-square, then
`Γ.RightAngledCoxeterGroup` is word-hyperbolic. -/
theorem
    _root_.AbstractSimplicialComplex.IsFlagNoSquare.isWordHyperbolicGroup_rightAngledCoxeterGroup
    {V : Type*} [Finite V] {Γ : SimpleGraph V} (hno : Γ.cliqueComplex.IsFlagNoSquare) :
    TauCeti.IsWordHyperbolicGroup Γ.RightAngledCoxeterGroup :=
  (AbstractSimplicialComplex.isFlagNoSquare_cliqueComplex_iff.mp
    hno).isWordHyperbolicGroup_rightAngledCoxeterGroup

end MoussongMain

end SimpleGraph

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- The `5`-cycle graph `cycleGraph 5` on `Fin 5` has chordal four-cycles. -/
theorem SimpleGraph.hasChordalFourCycles_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).HasChordalFourCycles := by
  intro v₀ v₁ v₂ v₃; revert v₀ v₁ v₂ v₃; decide

/-- Positive `[Nontrivial]` witness: `(cycleGraph 5).RightAngledCoxeterGroup` is nontrivial and
word-hyperbolic. -/
theorem SimpleGraph.isWordHyperbolicGroup_racg_cycleGraph_five :
    Nontrivial (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup ∧
      TauCeti.IsWordHyperbolicGroup (SimpleGraph.cycleGraph 5).RightAngledCoxeterGroup := by
  refine ⟨⟨⟨(SimpleGraph.cycleGraph 5).racgSimple 0, 1, fun h ↦ ?_⟩⟩,
    SimpleGraph.hasChordalFourCycles_cycleGraph_five
      |>.isWordHyperbolicGroup_rightAngledCoxeterGroup⟩
  have hlen := congrArg (SimpleGraph.cycleGraph 5).rightAngledCoxeterSystem.length h
  rw [(SimpleGraph.cycleGraph 5).racgSimple_def, CoxeterSystem.length_simple,
    CoxeterSystem.length_one] at hlen; omega

/-- Sharpness counterexample: `(cycleGraph 4).RightAngledCoxeterGroup` contains a quasi-isometric
copy of `ℤ × ℤ` and therefore fails to be word-hyperbolic. -/
theorem SimpleGraph.not_isWordHyperbolicGroup_racg_cycleGraph_four :
    ¬ (SimpleGraph.cycleGraph 4).HasChordalFourCycles ∧
      ¬ TauCeti.IsWordHyperbolicGroup (SimpleGraph.cycleGraph 4).RightAngledCoxeterGroup := by
  refine ⟨SimpleGraph.not_hasChordalFourCycles_cycleGraph_four, ?_⟩
  set Γ := SimpleGraph.cycleGraph 4; set cs := Γ.rightAngledCoxeterSystem
  set W4 := Γ.RightAngledCoxeterGroup; set S := insert (1 : W4) (Set.range Γ.racgSimple)
  have hS : Group.IsFiniteSymmGenSet S := ⟨(Set.finite_range _).insert 1, Set.mem_insert 1 _,
    by rw [Set.inv_insert, inv_one, SimpleGraph.inv_range_racgSimple],
    by rw [Subgroup.closure_insert_one, Γ.closure_range_racgSimple]⟩
  set csI := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
  set DI := CoxeterMatrix.infiniteDihedral.Group
  let ρ : W4 →* DI × DI := Γ.racgLift (fun i : Fin 4 ↦ match i with
      | 0 => (csI.simple 0, 1) | 1 => (1, csI.simple 0)
      | 2 => (csI.simple 1, 1) | 3 => (1, csI.simple 1))
    (fun i ↦ by fin_cases i <;> simp [Prod.mul_def]) (fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> first
        | exact absurd hadj (by decide) | simp [Commute, SemiconjBy, Prod.mul_def])
  have hlen_ρ (w : W4) : csI.length (ρ w).1 + csI.length (ρ w).2 ≤ cs.length w := by
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w; rw [hω.eq]; clear hω
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [cs.wordProd_cons, ← Γ.racgSimple_def, map_mul, List.length_cons]
      have hi1 : csI.length (ρ (Γ.racgSimple i)).1 + csI.length (ρ (Γ.racgSimple i)).2 = 1 := by
        rw [Γ.racgLift_racgSimple]; fin_cases i <;> simp
      have := csI.length_mul_le (ρ (Γ.racgSimple i)).1 (ρ (cs.wordProd ω)).1
      have := csI.length_mul_le (ρ (Γ.racgSimple i)).2 (ρ (cs.wordProd ω)).2
      change csI.length ((ρ (Γ.racgSimple i)).1 * (ρ (cs.wordProd ω)).1) +
        csI.length ((ρ (Γ.racgSimple i)).2 * (ρ (cs.wordProd ω)).2) ≤ ω.length + 1; omega
  set a : W4 := Γ.racgSimple 0 * Γ.racgSimple 2; set b : W4 := Γ.racgSimple 1 * Γ.racgSimple 3
  have hab : Commute a b := ((Γ.commute_racgSimple_of_adj (by decide)).mul_right
    (Γ.commute_racgSimple_of_adj (by decide))).mul_left ((Γ.commute_racgSimple_of_adj
      (by decide)).mul_right (Γ.commute_racgSimple_of_adj (by decide)))
  have hpow_r (m : ℤ) : csI.length ((csI.simple 0 * csI.simple 1) ^ m) = 2 * m.natAbs := by
    have h2 : csI.signedLength (csI.simple 0 * csI.simple 1) = 2 := by
      rw [csI.signedLength_mul, csI.signedLength_simple_zero, csI.signedLength_simple_one]; simp
    have hnat (k : ℕ) : csI.signedLength ((csI.simple 0 * csI.simple 1) ^ k) = 2 * k := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ, csI.signedLength_mul, ih, h2]; split_ifs <;> [push_cast; omega]; ring
    rw [← csI.natAbs_signedLength]; rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, hnat]; omega
    · rw [zpow_neg, zpow_natCast, csI.signedLength_inv, hnat]; split_ifs <;> omega
  have hlen_ab (m n : ℤ) : cs.length (a ^ m * b ^ n) = 2 * m.natAbs + 2 * n.natAbs := by
    refine le_antisymm ?_ ?_
    · have hz (x : W4) (k : ℤ) : cs.length (x ^ k) ≤ cs.length x * k.natAbs := by
        have hn (j : ℕ) : cs.length (x ^ j) ≤ cs.length x * j := by
          induction j with | zero => simp | succ j ih =>
            rw [pow_succ]; exact (cs.length_mul_le _ _).trans (by rw [Nat.mul_succ]; omega)
        rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
        · simpa using hn j
        · simpa [cs.length_inv] using hn j
      have ha2 : cs.length a ≤ 2 := by
        simpa [a, Γ.racgSimple_def, cs.length_simple] using
          cs.length_mul_le (cs.simple 0) (cs.simple 2)
      have hb2 : cs.length b ≤ 2 := by
        simpa [b, Γ.racgSimple_def, cs.length_simple] using
          cs.length_mul_le (cs.simple 1) (cs.simple 3)
      have := cs.length_mul_le (a ^ m) (b ^ n)
      have := (hz a m).trans (Nat.mul_le_mul_right _ ha2)
      have := (hz b n).trans (Nat.mul_le_mul_right _ hb2); omega
    · have h1 : (ρ (a ^ m * b ^ n)).1 = (csI.simple 0 * csI.simple 1) ^ m := by
        change ((MonoidHom.fst DI DI).comp ρ) (a ^ m * b ^ n) = _
        simp [a, b, ρ, Γ.racgLift_racgSimple]
      have h2 : (ρ (a ^ m * b ^ n)).2 = (csI.simple 0 * csI.simple 1) ^ n := by
        change ((MonoidHom.snd DI DI).comp ρ) (a ^ m * b ^ n) = _
        simp [a, b, ρ, Γ.racgLift_racgSimple]
      simpa only [h1, h2, hpow_r] using hlen_ρ (a ^ m * b ^ n)
  have hZ2 := Group.isFiniteSymmGenSet_intProdSymmGenSet
  let f : Multiplicative (ℤ × ℤ) → W4 :=
    fun p ↦ a ^ (Multiplicative.toAdd p).1 * b ^ (Multiplicative.toAdd p).2
  refine @TauCeti.not_isWordHyperbolicGroup_of_isQuasiIsometricEmbedding W4 _ _
    hZ2.wordMetricSpace.toPseudoMetricSpace hZ2.isRoughlyGeodesic (fun h ↦
      TauCeti.not_isWordHyperbolicGroup_multiplicative_int_prod
        ((TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hZ2).mpr h))
    S hS 2 0 f ⟨by norm_num, by norm_num, fun p q ↦ ?_⟩
  let _ : MetricSpace W4 := hS.wordMetricSpace
  let _ : Fact (Subgroup.closure S = ⊤) := ⟨hS.closure_eq_top⟩
  have hdist_f : Dist.dist (f p) (f q) =
      2 * @Dist.dist (Multiplicative (ℤ × ℤ)) hZ2.wordMetricSpace.toDist p q := by
    have hinv : (f p)⁻¹ * f q = a ^ ((Multiplicative.toAdd q).1 - (Multiplicative.toAdd p).1) *
        b ^ ((Multiplicative.toAdd q).2 - (Multiplicative.toAdd p).2) := by
      simp only [f, mul_inv_rev, ← zpow_neg]
      rw [mul_assoc, ← mul_assoc (a ^ _), ← zpow_add, add_comm (-(Multiplicative.toAdd p).1),
        ← sub_eq_add_neg, ← mul_assoc, (hab.zpow_zpow _ _).symm.eq, mul_assoc, ← zpow_add,
        add_comm (-(Multiplicative.toAdd p).2), ← sub_eq_add_neg]
    have hdpq : @Dist.dist (Multiplicative (ℤ × ℤ)) hZ2.wordMetricSpace.toDist p q =
        (((Multiplicative.toAdd q).1 - (Multiplicative.toAdd p).1).natAbs +
          ((Multiplicative.toAdd q).2 - (Multiplicative.toAdd p).2).natAbs : ℝ) := by
      change (Group.cayleyWordDist Group.intProdSymmGenSet p q : ℝ) = _
      rw [Group.cayleyWordDist_def, Group.cayleyWordLength_intProdSymmGenSet]
      simp [toAdd_mul, toAdd_inv, sub_eq_neg_add]
    rw [← hS.wordMetricEquivWithWordDist.dist_eq, Group.dist_withWordDist, Group.wordDist_def]
    change (Group.wordLength S ((f p)⁻¹ * f q) : ℝ) = _
    rw [SimpleGraph.wordLength_insert_one_range_racgSimple, hinv, hlen_ab, hdpq]; push_cast; ring
  have hnn : 0 ≤ @Dist.dist (Multiplicative (ℤ × ℤ)) hZ2.wordMetricSpace.toDist p q :=
    @dist_nonneg (Multiplicative (ℤ × ℤ)) hZ2.wordMetricSpace.toPseudoMetricSpace p q
  rw [hdist_f]; constructor <;> linarith

end Witnesses

end
