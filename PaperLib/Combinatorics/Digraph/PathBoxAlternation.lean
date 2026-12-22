module

public import PaperLib.Combinatorics.Digraph.PathBoxComplex
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Corner-Deletion Alternation and Component Extraction for Path Box Products

This module establishes the corner-deletion alternation property on $\partial$-invariant chains
of the Cartesian box product $P_X \Box P_Y$ and constructs the bidegree component extraction map
`boxProdRegEval` together with the finite decomposition of $\partial$-invariant chains into
staircase cross products over any commutative ring `R`, under standard Lean axioms:

1. **Corner-deletion alternation**: `invariantSubmodule_apply_interleave`, showing that every
   `w ∈ (PX.boxProd PY).invariantSubmodule R r` alternates by `(-1 : R) ^ shuffleElevation σ`
   across `(p, q)`-interleavings over any commutative ring `R`.
2. **Component extraction and decomposition**: `canonical_interleave_inj`, `boxProdRegEval`,
   `boxProdRegEval_crossProduct_eq`, `boxProdRegEval_crossProduct_of_ne`,
   `boxProdRegEval_mem_range_map_allowed`, and `eq_sum_lift_crossProduct_boxProdRegEval`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl.
  Math. Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*,
  Comm. Anal. Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.invariantSubmodule_apply_interleave`
- `PathHomology.canonical_interleave_inj`
- `PathHomology.boxProdRegEval`, `PathHomology.boxProdRegEval_def`,
  `PathHomology.boxProdRegEval_apply_apply`, `PathHomology.boxProdRegEval_crossProduct_eq`,
  `PathHomology.boxProdRegEval_crossProduct_of_ne`
- `PathHomology.boxProdRegEval_mem_range_map_allowed`,
  `PathHomology.eq_sum_lift_crossProduct_boxProdRegEval`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PathHomology

section CornerDeletion
variable {X : Type u} {Y : Type v}

private theorem regBoundary_apply_eq_sum {R V : Type*} [CommRing R] [DecidableEq V] {r : ℕ}
    (w : RegularPathSpace R V (r + 1)) (δ : RegularPath V r) :
    regularBoundary R V r w δ = ∑ γ ∈ w.support, w γ * ∑ m : Fin (r + 2),
      if h : (γ.val.deleteAt m).IsRegular then
        if (⟨γ.val.deleteAt m, h⟩ : RegularPath V r) = δ then (-1 : R) ^ (m : ℕ) else 0
      else 0 := by
  have hw : w = ∑ γ ∈ w.support, w γ • regBasisElem R γ := by
    conv_lhs => rw [← Finsupp.sum_single w, Finsupp.sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ext β; simp only [smul_apply, regBasisElem_def, smul_eq_mul]
    by_cases hαβ : α = β <;> simp [hαβ]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, regularBoundary_regBasisElem, Finset.smul_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_apply, smul_eq_mul]
  split_ifs with hreg heq
  · subst heq; simp [smul_apply, smul_eq_mul]
  · rw [smul_apply, smul_eq_mul, regBasisElem_of_ne heq, mul_zero, mul_zero]
  · simp

private theorem leftCount_succ {p q : ℕ} (σ : StepShuffle p q) (k : Fin (p + q)) :
    σ.leftCount k.succ = σ.leftCount k.castSucc + if k ∈ σ.val then 1 else 0 := by
  classical
  rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def]
  by_cases hk : k ∈ σ.val
  · have heq : σ.val.filter (fun t : Fin (p + q) ↦ (t : ℕ) < k.val + 1) =
        insert k (σ.val.filter fun t : Fin (p + q) ↦ (t : ℕ) < k.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨ht, h⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
        (fun hlt ↦ Or.inr ⟨ht, hlt⟩) fun h' ↦ Or.inl (Fin.ext h'),
        by rintro (rfl | ⟨ht, hlt⟩); exacts [⟨hk, Nat.lt_succ_self _⟩, ⟨ht, by omega⟩]⟩
    simp only [Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte]
    exact Finset.card_insert_of_notMem (by simp)
  · have heq : σ.val.filter (fun t : Fin (p + q) ↦ (t : ℕ) < k.val + 1) =
        σ.val.filter fun t : Fin (p + q) ↦ (t : ℕ) < k.val := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim id
        fun h' ↦ absurd (Fin.ext h' ▸ ht) hk⟩, fun ⟨ht, h⟩ ↦ ⟨ht, by omega⟩⟩
    simp only [Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte, add_zero]

private theorem leftCount_le_val {p q : ℕ} (σ : StepShuffle p q) (m : Fin (p + q + 1)) :
    σ.leftCount m ≤ (m : ℕ) := by
  induction m using Fin.induction with
  | zero => simp [StepShuffle.leftCount_zero]
  | succ k ih =>
    rw [leftCount_succ, Fin.val_succ]
    rw [Fin.val_castSucc] at ih
    split_ifs <;> omega

private theorem stepShuffle_swap_coe {p q : ℕ} (σ : StepShuffle p q) (a b : Fin (p + q)) :
    (σ.swap a b).val = σ.val.map (Equiv.swap a b).toEmbedding := by
  ext k; rw [StepShuffle.mem_swap_iff, Finset.mem_map]
  exact ⟨fun h ↦ ⟨Equiv.swap a b k, h, by simp⟩,
    fun ⟨c, hc, hce⟩ ↦ by subst hce; simpa using hc⟩

private theorem shuffleElevation_swap_succ {p q : ℕ} (σ : StepShuffle p q)
    {a b : Fin (p + q)} (hab : (a : ℕ) + 1 = (b : ℕ)) (ha : a ∈ σ.val) (hb : b ∉ σ.val) :
    shuffleElevation (σ.swap a b) = shuffleElevation σ + 1 := by
  have hlc : ∀ {k : Fin (p + q)}, k ≠ a → k ≠ b →
      (σ.swap a b).leftCount k.castSucc = σ.leftCount k.castSucc := by
    intro k hka hkb
    rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, stepShuffle_swap_coe,
      Finset.filter_map, Finset.card_map]
    congr 1; ext t
    simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, Fin.val_castSucc]
    have := Fin.val_ne_of_ne hka; have := Fin.val_ne_of_ne hkb
    refine and_congr_right fun _ ↦ ?_
    by_cases hta : t = a; · rw [hta, Equiv.swap_apply_left]; omega
    · by_cases htb : t = b; · rw [htb, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
  rw [shuffleElevation_def, shuffleElevation_def, stepShuffle_swap_coe, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply]
  have hterm : ∀ k ∈ σ.val, ((Equiv.swap a b k : Fin (p + q)) : ℕ) -
      (σ.swap a b).leftCount (Equiv.swap a b k).castSucc =
      ((k : ℕ) - σ.leftCount k.castSucc) + (if k = a then 1 else 0) := by
    intro k hk; have hkb : k ≠ b := fun h ↦ hb (h ▸ hk)
    by_cases hka : k = a
    · simp only [hka, Equiv.swap_apply_left, ↓reduceIte]
      have hcnt : (σ.swap a b).leftCount b.castSucc = σ.leftCount a.castSucc := by
        rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, stepShuffle_swap_coe,
          Finset.filter_map, Finset.card_map]
        congr 1; ext t
        simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply,
          Fin.val_castSucc]
        refine and_congr_right fun ht ↦ ?_; have htb : t ≠ b := fun h ↦ hb (h ▸ ht)
        by_cases hta : t = a; · rw [hta, Equiv.swap_apply_left]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
          have := Fin.val_ne_of_ne hta; have := Fin.val_ne_of_ne htb; omega
      have hle : σ.leftCount a.castSucc ≤ a.val := leftCount_le_val σ a.castSucc
      rw [hcnt]; omega
    · simp only [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, ↓reduceIte, add_zero, hlc hka hkb]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hna ↦ absurd ha hna]

private theorem interleave_step_dichotomy {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) (k : Fin (p + q)) :
    (k ∈ σ.val → ((interleave x y σ).val k.castSucc).1 ≠ ((interleave x y σ).val k.succ).1 ∧
      ((interleave x y σ).val k.castSucc).2 = ((interleave x y σ).val k.succ).2) ∧
    (k ∉ σ.val → ((interleave x y σ).val k.castSucc).1 = ((interleave x y σ).val k.succ).1 ∧
      ((interleave x y σ).val k.castSucc).2 ≠ ((interleave x y σ).val k.succ).2) := by
  have hd := RegularPath.step_dichotomy (interleave_isStepLike x y σ) k
  have hmem : k ∈ xStepFinset (interleave x y σ) ↔ k ∈ σ.val := by rw [xStepFinset_interleave]
  rw [mem_xStepFinset_iff] at hmem
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hy := hmem.mpr hk; exact hd.elim (fun h ↦ ⟨h.1, hy⟩) (fun h ↦ absurd hy h.2)
  · have hny : ((interleave x y σ).val k.castSucc).2 ≠ ((interleave x y σ).val k.succ).2 :=
      fun h ↦ hk (hmem.mp h)
    exact hd.elim (fun h ↦ absurd h.2 hny) (fun h ↦ ⟨h.1, hny⟩)

private theorem leftCount_swap_of_ne {p q : ℕ} (σ : StepShuffle p q) {a b : Fin (p + q)}
    (hab : (a : ℕ) + 1 = (b : ℕ)) (m : Fin (p + q + 1)) (hm : (m : ℕ) ≠ b.val) :
    (σ.swap a b).leftCount m = σ.leftCount m := by
  rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, stepShuffle_swap_coe,
    Finset.filter_map, Finset.card_map]
  congr 1; ext t; simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply]
  refine and_congr_right fun _ ↦ ?_
  by_cases hta : t = a; · rw [hta, Equiv.swap_apply_left]; omega
  · by_cases htb : t = b; · rw [htb, Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hta htb]

private theorem leftCount_swap_at_corner {p q : ℕ} (σ : StepShuffle p q) {a b : Fin (p + q)}
    (hab : (a : ℕ) + 1 = (b : ℕ)) (ha : a ∉ σ.val) (hb : b ∈ σ.val) :
    (σ.swap a b).leftCount b.castSucc = σ.leftCount a.castSucc + 1 := by
  rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def]
  have heq : (σ.swap a b).val.filter (fun k : Fin (p + q) ↦ (k : ℕ) < (b.castSucc : ℕ)) =
      insert a (σ.val.filter (fun k : Fin (p + q) ↦ (k : ℕ) < (a.castSucc : ℕ))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_insert, StepShuffle.mem_swap_iff, Fin.val_castSucc]
    refine ⟨?_, ?_⟩
    · rintro ⟨ht, hlt⟩; by_cases hta : t = a
      · exact Or.inl hta
      · right; have htb : t ≠ b := fun h ↦ by subst h; omega
        rw [Equiv.swap_apply_of_ne_of_ne hta htb] at ht
        exact ⟨ht, by have := Fin.val_ne_of_ne hta; omega⟩
    · rintro (rfl | ⟨ht, hlt⟩)
      · exact ⟨by simpa [Equiv.swap_apply_left] using hb, by omega⟩
      · have hta : t ≠ a := fun h ↦ by subst h; omega
        have htb : t ≠ b := fun h ↦ by subst h; omega
        exact ⟨by simpa [Equiv.swap_apply_of_ne_of_ne hta htb] using ht, by omega⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [ha])]

private theorem corner_deletion_add {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type*} [CommRing R] {p q : ℕ} (w : (PX.boxProd PY).invariantSubmodule R (p + q))
    (x : RegularPath X p) (y : RegularPath Y q) (σ : StepShuffle p q)
    {a b : Fin (p + q)} (hab : (a : ℕ) + 1 = (b : ℕ)) (ha : a ∉ σ.val) (hb : b ∈ σ.val) :
    w.val (interleave x y σ) + w.val (interleave x y (σ.swap a b)) = 0 := by
  classical
  let r' := p + q - 1
  have hr : p + q = r' + 1 := by have := b.isLt; omega
  let w' : (PX.boxProd PY).invariantSubmodule R (r' + 1) := (PX.boxProd PY).invariantCast R hr w
  have hw_eq : ∀ z : RegularPath (X × Y) (p + q), w'.val (z.cast hr) = w.val z := fun z ↦ by
    simp [w']
  let z₀ := (interleave x y σ).cast hr
  let z₁ := (interleave x y (σ.swap a b)).cast hr
  let b₀ : Fin (r' + 2) := Fin.cast (congrArg (· + 1) hr) b.castSucc
  let a' : Fin r' := ⟨a.val, by omega⟩
  have hcast_a : Fin.cast (congrArg (· + 1) hr.symm) a'.castSucc.castSucc = a.castSucc :=
    Fin.ext rfl
  have hcast_b : Fin.cast (congrArg (· + 1) hr.symm) b₀ = b.castSucc := Fin.ext rfl
  have hcast_bs : Fin.cast (congrArg (· + 1) hr.symm) a'.succ.succ = b.succ :=
    Fin.ext (by simp [a', hab])
  have hstep_a := (interleave_step_dichotomy x y σ a).2 ha
  have hstep_b := (interleave_step_dichotomy x y σ b).1 hb
  have hab_cast : a.succ = b.castSucc := Fin.ext hab
  have hxa : (z₀.val a'.castSucc.castSucc).1 = (z₀.val b₀).1 := by
    simpa [z₀, hcast_a, hcast_b, hab_cast] using hstep_a.1
  have hya : (z₀.val a'.castSucc.castSucc).2 ≠ (z₀.val b₀).2 := by
    simpa [z₀, hcast_a, hcast_b, hab_cast] using hstep_a.2
  have hxb : (z₀.val b₀).1 ≠ (z₀.val a'.succ.succ).1 := by
    simpa [z₀, hcast_b, hcast_bs] using hstep_b.1
  have hyb : (z₀.val b₀).2 = (z₀.val a'.succ.succ).2 := by
    simpa [z₀, hcast_b, hcast_bs] using hstep_b.2
  have hs1_a : b₀.succAbove a'.castSucc = a'.castSucc.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change a.val < b.val; omega))
  have hs2_a : b₀.succAbove a'.succ = a'.succ.succ :=
    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change b.val ≤ a.val + 1; omega))
  have hdel_fst : (z₀.val.deleteAt b₀ a'.castSucc).1 ≠ (z₀.val.deleteAt b₀ a'.succ).1 := by
    rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply, hs1_a, hs2_a, hxa]; exact hxb
  have hdel_snd : (z₀.val.deleteAt b₀ a'.castSucc).2 ≠ (z₀.val.deleteAt b₀ a'.succ).2 := by
    rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply, hs1_a, hs2_a, ← hyb]
    exact hya
  have hδ_reg : (z₀.val.deleteAt b₀).IsRegular := by
    rw [ElementaryPath.isRegular_iff]; intro k
    rcases lt_trichotomy k.val a.val with hlt | heq | hgt
    · have hs1 : b₀.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val < b.val; omega))
      have hs2 : b₀.succAbove k.succ = k.succ.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change k.val + 1 < b.val; omega))
      rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply, hs1, hs2]
      exact ElementaryPath.isRegular_iff.mp z₀.property ⟨k.val, by omega⟩
    · obtain rfl : k = a' := Fin.ext heq; exact fun h ↦ hdel_fst (congrArg Prod.fst h)
    · have hs1 : b₀.succAbove k.castSucc = k.castSucc.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change b.val ≤ k.val; omega))
      have hs2 : b₀.succAbove k.succ = k.succ.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change b.val ≤ k.val + 1; omega))
      rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply, hs1, hs2]
      exact ElementaryPath.isRegular_iff.mp z₀.property k.succ
  let δ : RegularPath (X × Y) r' := ⟨z₀.val.deleteAt b₀, hδ_reg⟩
  have hδ_not : δ ∉ (PX.boxProd PY).allowed r' := fun h ↦ by
    rw [PathComplex.mem_boxProd_allowed_iff, RegularPath.isBoxOf_iff] at h
    exact (ElementaryPath.isStepLike_iff.mp h.1 a').elim hdel_fst hdel_snd
  have hbd0 : regularBoundary R (X × Y) r' w'.val δ = 0 :=
    ((PX.boxProd PY).mem_allowedSubmodule_iff.mp
      ((PX.boxProd PY).mem_invariantSubmodule_succ.mp w'.property).2) δ hδ_not
  have hz1_eq_z0 : ∀ t : Fin (r' + 2), t ≠ b₀ → z₁.val t = z₀.val t := fun t ht ↦ by
    have htn : (Fin.cast (congrArg (· + 1) hr.symm) t : Fin (p + q + 1)).val ≠ b.val := fun h ↦
      ht (Fin.ext (by simpa [b₀] using h))
    have hlc := leftCount_swap_of_ne σ hab (Fin.cast (congrArg (· + 1) hr.symm) t) htn
    rw [RegularPath.cast_coe, RegularPath.cast_coe, ElementaryPath.cast_apply,
      ElementaryPath.cast_apply, interleave_apply, interleave_apply]
    exact Prod.ext (congrArg x.val (Fin.ext (by dsimp; rw [hlc])))
      (congrArg y.val (Fin.ext (by dsimp; rw [hlc])))
  have hz1_b0 : z₁.val b₀ = ((z₀.val a'.succ.succ).1, (z₀.val a'.castSucc.castSucc).2) := by
    have hlc := leftCount_swap_at_corner σ hab ha hb
    have hlc_b : σ.leftCount b.castSucc = σ.leftCount a.castSucc := by
      rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def]; congr 1; ext t
      simp only [Finset.mem_filter, Fin.val_castSucc]; refine and_congr_right fun ht ↦ ?_
      have hta : t ≠ a := fun h ↦ ha (h ▸ ht)
      have := Fin.val_ne_of_ne hta; omega
    have hlc_bs : σ.leftCount b.succ = σ.leftCount a.castSucc + 1 := by
      rw [leftCount_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]; exact congrArg (· + 1) hlc_b
    change ((interleave x y (σ.swap a b)).cast hr).val b₀ =
      (((interleave x y σ).cast hr).val a'.succ.succ |>.1,
        ((interleave x y σ).cast hr).val a'.castSucc.castSucc |>.2)
    rw [RegularPath.cast_coe, RegularPath.cast_coe, ElementaryPath.cast_apply,
      ElementaryPath.cast_apply, ElementaryPath.cast_apply,
      hcast_b, hcast_a, hcast_bs, interleave_apply, interleave_apply, interleave_apply]
    exact Prod.ext (congrArg x.val (Fin.ext (by dsimp; rw [hlc, hlc_bs])))
      (congrArg y.val (Fin.ext (by dsimp; rw [hlc]; omega)))
  have hz0_ne_z1 : z₀ ≠ z₁ := fun h ↦ by
    have hfst : (z₀.val b₀).1 = (z₁.val b₀).1 := congrArg (fun γ : RegularPath (X × Y) (r' + 1) ↦
      (γ.val b₀).1) h
    rw [hz1_b0] at hfst; exact hxb hfst
  have hz1_del : z₁.val.deleteAt b₀ = z₀.val.deleteAt b₀ := by
    funext j; rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply]
    exact hz1_eq_z0 _ (Fin.succAbove_ne b₀ j)
  have hz1_reg : (z₁.val.deleteAt b₀).IsRegular := by rw [hz1_del]; exact hδ_reg
  have huniq : ∀ (γ : RegularPath (X × Y) (r' + 1)), γ ∈ w'.val.support →
      ∀ (m : Fin (r' + 2)) (hmr : (γ.val.deleteAt m).IsRegular),
      (⟨γ.val.deleteAt m, hmr⟩ : RegularPath (X × Y) r') = δ → m = b₀ ∧ (γ = z₀ ∨ γ = z₁) := by
    intro γ hγ m hmr hdel
    have hγBox : γ.IsBoxOf PX PY := by
      by_contra hnot
      rw [← PathComplex.mem_boxProd_allowed_iff] at hnot
      exact (Finsupp.mem_support_iff.mp hγ) ((PX.boxProd PY).mem_allowedSubmodule_iff.mp
        ((PX.boxProd PY).mem_invariantSubmodule_succ.mp w'.property).1 γ hnot)
    rw [RegularPath.isBoxOf_iff] at hγBox
    have hdeq : γ.val.deleteAt m = z₀.val.deleteAt b₀ := congrArg Subtype.val hdel
    have hm : m = b₀ := by
      by_contra hmne
      have hm_lt_or_gt : m.val ≤ a.val ∨ b.val < m.val := by
        have : m.val ≠ b.val := fun h ↦ hmne (Fin.ext h)
        omega
      rcases hm_lt_or_gt with hm_le | hm_gt
      · have hs1 : m.succAbove a'.castSucc = a'.castSucc.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change m.val ≤ a.val; omega))
        have hs2 : m.succAbove a'.succ = a'.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by change m.val ≤ a.val + 1; omega))
        have hstep := ElementaryPath.isStepLike_iff.mp hγBox.1 a'.succ
        have ha1 : γ.val (m.succAbove a'.castSucc) = δ.val a'.castSucc := by
          rw [← ElementaryPath.deleteAt_apply m γ.val a'.castSucc]; exact congrFun hdeq a'.castSucc
        have ha2 : γ.val (m.succAbove a'.succ) = δ.val a'.succ := by
          rw [← ElementaryPath.deleteAt_apply m γ.val a'.succ]; exact congrFun hdeq a'.succ
        have ha1' : γ.val a'.succ.castSucc = δ.val a'.castSucc := by
          change γ.val a'.castSucc.succ = δ.val a'.castSucc; rw [← hs1]; exact ha1
        have ha2' : γ.val a'.succ.succ = δ.val a'.succ := by rw [← hs2]; exact ha2
        rw [ha1', ha2'] at hstep; exact hstep.elim hdel_fst hdel_snd
      · have hs1 : m.succAbove a'.castSucc = a'.castSucc.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change a.val < m.val; omega))
        have hs2 : m.succAbove a'.succ = a'.succ.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by change a.val + 1 < m.val; omega))
        have hstep := ElementaryPath.isStepLike_iff.mp hγBox.1 a'.castSucc
        have ha1' : γ.val (m.succAbove a'.castSucc) = δ.val a'.castSucc := by
          rw [← ElementaryPath.deleteAt_apply m γ.val a'.castSucc]; exact congrFun hdeq a'.castSucc
        have ha2' : γ.val (m.succAbove a'.succ) = δ.val a'.succ := by
          rw [← ElementaryPath.deleteAt_apply m γ.val a'.succ]; exact congrFun hdeq a'.succ
        have ha1 : γ.val a'.castSucc.castSucc = δ.val a'.castSucc := by rw [← hs1]; exact ha1'
        have ha2 : γ.val a'.castSucc.succ = δ.val a'.succ := by
          change γ.val a'.succ.castSucc = δ.val a'.succ; rw [← hs2]; exact ha2'
        rw [ha1, ha2] at hstep; exact hstep.elim hdel_fst hdel_snd
    subst hm; refine ⟨rfl, ?_⟩
    have hne_b₀ : ∀ t : Fin (r' + 2), t ≠ b₀ → γ.val t = z₀.val t := fun t ht ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      simpa only [ElementaryPath.deleteAt_apply] using congrFun hdeq j
    have ht1 : a'.castSucc.castSucc ≠ b₀ := fun h ↦ by
      have := congrArg Fin.val h; simp [a', b₀] at this; omega
    have ht2 : a'.succ.succ ≠ b₀ := fun h ↦ by
      have := congrArg Fin.val h; simp [a', b₀] at this; omega
    have hst1 := ElementaryPath.isStepLike_iff.mp hγBox.1 ⟨a.val, by omega⟩
    have hst2 := ElementaryPath.isStepLike_iff.mp hγBox.1 ⟨b.val, by omega⟩
    have hv1 : γ.val (⟨a.val, by omega⟩ : Fin (r' + 1)).castSucc = z₀.val a'.castSucc.castSucc :=
      hne_b₀ _ ht1
    have hv2 : γ.val (⟨a.val, by omega⟩ : Fin (r' + 1)).succ = γ.val b₀ :=
      congrArg γ.val (Fin.ext (by simp [b₀, hab]))
    have hv3 : γ.val (⟨b.val, by omega⟩ : Fin (r' + 1)).castSucc = γ.val b₀ :=
      congrArg γ.val (Fin.ext (by simp [b₀]))
    have hv4 : γ.val (⟨b.val, by omega⟩ : Fin (r' + 1)).succ = z₀.val a'.succ.succ := by
      have hfl : (⟨b.val, by omega⟩ : Fin (r' + 1)).succ = a'.succ.succ := by
        apply Fin.ext; simp [a', hab]
      rw [hfl]; exact hne_b₀ _ ht2
    rw [hv1, hv2] at hst1; rw [hv3, hv4] at hst2
    rcases hst1 with hx1 | hy1 <;> rcases hst2 with hx2 | hy2
    · exact absurd (hx1.trans hx2) (hxa ▸ hxb)
    · left; apply RegularPath.ext; intro t; by_cases ht : t = b₀
      · subst ht; exact Prod.ext (hx1.symm.trans hxa) (hy2.trans hyb.symm)
      · exact hne_b₀ t ht
    · right; apply RegularPath.ext; intro t; by_cases ht : t = b₀
      · subst ht; rw [hz1_b0]; exact Prod.ext hx2 hy1.symm
      · rw [hz1_eq_z0 t ht]; exact hne_b₀ t ht
    · exact absurd (hy1.trans hy2) (hyb ▸ hya)
  have hterm : ∀ γ ∈ w'.val.support, w'.val γ * ∑ m : Fin (r' + 2),
      (if h : (γ.val.deleteAt m).IsRegular then
        if (⟨γ.val.deleteAt m, h⟩ : RegularPath (X × Y) r') = δ then (-1 : R) ^ (m : ℕ) else 0
      else 0) =
      (if γ = z₀ then w'.val z₀ * (-1 : R) ^ (b₀ : ℕ) else 0) +
        (if γ = z₁ then w'.val z₁ * (-1 : R) ^ (b₀ : ℕ) else 0) := by
    intro γ hγ
    by_cases hγ0 : γ = z₀
    · subst hγ0; simp only [↓reduceIte, hz0_ne_z1, add_zero]
      rw [Finset.sum_eq_single b₀]
      · simp only [δ, hδ_reg, ↓reduceDIte, ↓reduceIte]
      · intro m _ hm; split_ifs with hreg heq
        · exact absurd (huniq z₀ hγ m hreg heq).1 hm
        · rfl
        · rfl
      · intro hb0; exact absurd (Finset.mem_univ b₀) hb0
    · by_cases hγ1 : γ = z₁
      · subst hγ1; simp only [hγ0, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single b₀]
        · simp only [hz1_reg, ↓reduceDIte]
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (Subtype.ext hz1_del) hne)]
        · intro m _ hm; split_ifs with hreg heq
          · exact absurd (huniq z₁ hγ m hreg heq).1 hm
          · rfl
          · rfl
        · intro hb0; exact absurd (Finset.mem_univ b₀) hb0
      · simp only [hγ0, hγ1, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_zero, mul_zero]
        intro m _; split_ifs with hreg heq
        · rcases (huniq γ hγ m hreg heq).2 with rfl | rfl <;> contradiction
        · rfl
        · rfl
  rw [regBoundary_apply_eq_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at hbd0
  have hsum_ite : ∀ z : RegularPath (X × Y) (r' + 1),
      ∑ γ ∈ w'.val.support, (if γ = z then w'.val z * (-1 : R) ^ (b₀ : ℕ) else 0) =
        w'.val z * (-1 : R) ^ (b₀ : ℕ) := fun z ↦ by
    by_cases hz : z ∈ w'.val.support
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
    · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr (fun h ↦ absurd h hz),
        Finsupp.notMem_support_iff.mp hz, zero_mul]
  rw [hsum_ite z₀, hsum_ite z₁, ← add_mul] at hbd0
  have hmul := congrArg (· * (-1 : R) ^ (b₀ : ℕ)) hbd0
  have hpow : (-1 : R) ^ (b₀ : ℕ) * (-1 : R) ^ (b₀ : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [mul_assoc, hpow, mul_one, zero_mul] at hmul
  rw [← hw_eq (interleave x y σ), ← hw_eq (interleave x y (σ.swap a b))]
  exact hmul

/-- Corner-deletion alternation on $\Omega_r(P_X \Box P_Y; R)$ over any commutative ring `R`. -/
theorem invariantSubmodule_apply_interleave {PX : PathComplex X} {PY : PathComplex Y}
    {R : Type*} [CommRing R] {r p q : ℕ} (h : p + q = r)
    (w : (PX.boxProd PY).invariantSubmodule R r) (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) :
    w.val ((interleave x y σ).cast h) =
      (-1 : R) ^ shuffleElevation σ *
        w.val ((interleave x y (StepShuffle.canonical p q)).cast h) := by
  subst h; simp only [RegularPath.cast_rfl]
  suffices hmain : ∀ L : ℕ, ∀ σ : StepShuffle p q, shuffleElevation σ = L →
      w.val (interleave x y σ) =
        (-1 : R) ^ shuffleElevation σ * w.val (interleave x y (StepShuffle.canonical p q)) from
    hmain (shuffleElevation σ) σ rfl
  intro L; induction L using Nat.strong_induction_on with | _ L ih =>
    intro σ hL
    by_cases hcan : σ = StepShuffle.canonical p q
    · subst hcan; simp
    · obtain ⟨a, b, hab, ha, hb⟩ := exists_corner_of_ne_canonical hcan
      let τ := σ.swap a b
      have ha_τ : a ∈ τ.val := by simpa [τ, StepShuffle.mem_swap_iff] using hb
      have hb_τ : b ∉ τ.val := by simpa [τ, StepShuffle.mem_swap_iff] using ha
      have hswap : τ.swap a b = σ := StepShuffle.swap_swap σ a b
      have hL_τ : shuffleElevation σ = shuffleElevation τ + 1 := by
        simpa [hswap] using shuffleElevation_swap_succ τ hab ha_τ hb_τ
      have ih_τ := ih (shuffleElevation τ) (by omega) τ rfl
      have hneg : w.val (interleave x y σ) = -w.val (interleave x y τ) :=
        eq_neg_of_add_eq_zero_left (corner_deletion_add w x y σ hab ha hb)
      rw [hneg, ih_τ, hL_τ, pow_succ, mul_neg_one, neg_mul_eq_neg_mul]

end CornerDeletion

section ComponentExtraction
open scoped TensorProduct RingTheory.LinearMap
variable {X : Type u} {Y : Type v}

theorem canonical_interleave_inj {p q r : ℕ} (h : p + q = r) :
    Function.Injective
      (fun xy : RegularPath X p × RegularPath Y q ↦
        (interleave xy.1 xy.2 (StepShuffle.canonical p q)).cast h) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  subst h
  simp only [RegularPath.cast_rfl] at heq
  have hinj := interleave_injective_triple heq
  exact Prod.ext hinj.1 hinj.2.1

/-- Extract the `(p, q)`-bidegree tensor component of a regular `(p + q)`-chain on `X × Y`
along the canonical staircase interleavings `interleave x y (StepShuffle.canonical p q)`. -/
noncomputable def boxProdRegEval (R : Type w) [CommRing R] {p q r : ℕ} (h : p + q = r) :
    RegularPathSpace R (X × Y) r →ₗ[R]
      RegularPathSpace R X p ⊗[R] RegularPathSpace R Y q :=
  (finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).symm.toLinearMap.comp
    (Finsupp.lcomapDomain _ (canonical_interleave_inj h))

theorem boxProdRegEval_def (R : Type w) [CommRing R] {p q r : ℕ} (h : p + q = r) :
    boxProdRegEval (X := X) (Y := Y) R h =
      (finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).symm.toLinearMap.comp
        (Finsupp.lcomapDomain _ (canonical_interleave_inj h)) := by rfl

@[simp] theorem boxProdRegEval_apply_apply (R : Type w) [CommRing R] {p q r : ℕ}
    (h : p + q = r) (w : RegularPathSpace R (X × Y) r)
    (x : RegularPath X p) (y : RegularPath Y q) :
    finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q) (boxProdRegEval R h w) (x, y) =
      w ((interleave x y (StepShuffle.canonical p q)).cast h) := by
  rw [boxProdRegEval_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  exact congrFun (congrArg DFunLike.coe (Finsupp.lcomapDomain_apply _ _ w)) (x, y)

@[simp] theorem boxProdRegEval_crossProduct_eq (R : Type w) [CommRing R] {p q r : ℕ}
    (h : p + q = r) (u : RegularPathSpace R X p) (v : RegularPathSpace R Y q) :
    boxProdRegEval R h (RegularPathSpace.cast R h (crossProduct R p q u v)) = u ⊗ₜ[R] v := by
  apply (finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).injective
  ext ⟨x, y⟩
  rw [boxProdRegEval_apply_apply, RegularPathSpace.cast_apply, RegularPath.cast_cast,
    RegularPath.cast_rfl, crossProduct_apply_interleave, shuffleElevation_canonical, pow_zero,
    one_mul, finsuppTensorFinsupp'_apply_apply]

theorem boxProdRegEval_crossProduct_of_ne (R : Type w) [CommRing R] {p q p' q' r : ℕ}
    (h : p + q = r) (h' : p' + q' = r) (hne : p ≠ p') (u : RegularPathSpace R X p')
    (v : RegularPathSpace R Y q') :
    boxProdRegEval R h (RegularPathSpace.cast R h' (crossProduct R p' q' u v)) = 0 := by
  classical
  have hsingle : ∀ (x' : RegularPath X p') (y' : RegularPath Y q'),
      boxProdRegEval R h (RegularPathSpace.cast R h'
        (crossProduct R p' q' (regBasisElem R x') (regBasisElem R y'))) = 0 := by
    intro x' y'
    apply (finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).injective
    rw [map_zero]
    ext ⟨x, y⟩
    rw [boxProdRegEval_apply_apply, RegularPathSpace.cast_apply, crossProduct_regBasisElem,
      FunLike.coe_zero, Pi.zero_apply, sum_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [smul_apply, smul_eq_mul, regBasisElem_of_ne, mul_zero]
    intro heq
    have hcast : (interleave x y (StepShuffle.canonical p q)).cast (h.trans h'.symm) =
        (interleave x' y' σ).cast rfl := by
      rw [← RegularPath.cast_cast h h'.symm, ← heq, RegularPath.cast_rfl]
    exact hne (interleave_eq_cast_iff (h.trans h'.symm) rfl hcast).1
  have hu : ∀ (u' : RegularPathSpace R X p') (y' : RegularPath Y q'),
      boxProdRegEval R h (RegularPathSpace.cast R h'
        (crossProduct R p' q' u' (regBasisElem R y'))) = 0 := by
    intro u' y'
    induction u' using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [ha, hb]
    | single x' c =>
      have hx' : Finsupp.single x' c = c • regBasisElem R x' := by simp [regBasisElem_def]
      rw [hx', map_smul, LinearMap.smul_apply, map_smul, map_smul, hsingle x' y', smul_zero]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | single y' d =>
    have hy' : Finsupp.single y' d = d • regBasisElem R y' := by simp [regBasisElem_def]
    rw [hy', map_smul, map_smul, map_smul, hu u y', smul_zero]

private theorem lift_crossProduct_eval (R : Type w) [CommRing R] {p q : ℕ}
    (F : RegularPath X p × RegularPath Y q →₀ R) (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) :
    TensorProduct.lift (crossProduct R p q)
      ((finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).symm F)
      (interleave x y σ) = (-1 : R) ^ shuffleElevation σ * F (x, y) := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [map_add, ha, hb, mul_add]
  | single xy c =>
    rcases xy with ⟨x₀, y₀⟩
    have hs : Finsupp.single (x₀, y₀) c =
        finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)
          (Finsupp.single x₀ c ⊗ₜ[R] regBasisElem R y₀) := by
      rw [regBasisElem_def, finsuppTensorFinsupp'_single_tmul_single, mul_one]
    rw [hs, LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul, crossProduct_apply_interleave,
      finsuppTensorFinsupp'_apply_apply, regBasisElem_def, mul_assoc]

private theorem lift_crossProduct_apply_of_ne (R : Type w) [CommRing R] {p q r : ℕ}
    (h : p + q = r) (F : RegularPath X p × RegularPath Y q →₀ R)
    (z : RegularPath (X × Y) r) (hnot : ¬ ∃ (_ : z.val.IsStepLike), projLeftLen z = p) :
    RegularPathSpace.cast R h
      (TensorProduct.lift (crossProduct R p q)
        ((finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)).symm F)) z = 0 := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [map_add, ha, hb]
  | single xy c =>
    rcases xy with ⟨x₀, y₀⟩
    have hs : Finsupp.single (x₀, y₀) c =
        finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)
          (Finsupp.single x₀ c ⊗ₜ[R] regBasisElem R y₀) := by
      rw [regBasisElem_def, finsuppTensorFinsupp'_single_tmul_single, mul_one]
    rw [hs, LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]
    have hxc : Finsupp.single x₀ c = c • regBasisElem R x₀ := by simp [regBasisElem_def]
    rw [hxc, map_smul, LinearMap.smul_apply, map_smul, crossProduct_regBasisElem, map_sum,
      smul_apply, smul_eq_mul, sum_apply]
    refine mul_eq_zero_of_right c (Finset.sum_eq_zero fun σ _ ↦ ?_)
    rw [map_smul, RegularPathSpace.cast_regBasisElem, smul_apply, smul_eq_mul,
      regBasisElem_of_ne, mul_zero]
    intro heq
    apply hnot
    subst heq
    have hs_cast : ∀ {a b : ℕ} (hab : a = b) (γ : RegularPath (X × Y) a),
        γ.val.IsStepLike →
          (γ.cast hab).val.IsStepLike ∧ projLeftLen (γ.cast hab) = projLeftLen γ := by
      rintro _ _ rfl γ hγ; rw [RegularPath.cast_rfl]; exact ⟨hγ, rfl⟩
    obtain ⟨hsl, hpl⟩ := hs_cast h (interleave x₀ y₀ σ) (interleave_isStepLike x₀ y₀ σ)
    exact ⟨hsl, hpl.trans (projLeftLen_interleave x₀ y₀ σ)⟩

private theorem mem_boxProd_allowed_canonical_iff {PX : PathComplex X} {PY : PathComplex Y}
    {p q : ℕ} {x : RegularPath X p} {y : RegularPath Y q} :
    interleave x y (StepShuffle.canonical p q) ∈ (PX.boxProd PY).allowed (p + q) ↔
      x ∈ PX.allowed p ∧ y ∈ PY.allowed q := by
  rw [PathComplex.mem_boxProd_allowed_iff, RegularPath.isBoxOf_iff]
  refine ⟨fun ⟨hz, hx, hy⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have hL : (projLeft (interleave x y (StepShuffle.canonical p q)) hz).cast
        (projLeftLen_interleave x y (StepShuffle.canonical p q)) = x := by
      convert projLeft_interleave x y (StepShuffle.canonical p q)
    have hR : (projRight (interleave x y (StepShuffle.canonical p q)) hz).cast
        (projRightLen_interleave x y (StepShuffle.canonical p q)) = y := by
      convert projRight_interleave x y (StepShuffle.canonical p q)
    exact ⟨hL ▸ (PX.cast_mem_allowed_iff _).mpr hx, hR ▸ (PY.cast_mem_allowed_iff _).mpr hy⟩
  · exact (RegularPath.isBoxOf_iff PX PY _).mp
      ((PX.mem_boxProd_allowed_iff PY).mp (interleave_mem_boxProd_allowed hx hy _))

/-- Over any commutative ring `R`, the `(p, q)` component extracted by `boxProdRegEval` from an
allowed `(p + q)`-chain lies in the tensor image of `PX.allowedSubmodule` and
`PY.allowedSubmodule`. -/
theorem boxProdRegEval_mem_range_map_allowed {PX : PathComplex X} {PY : PathComplex Y}
    (R : Type w) [CommRing R] {p q r : ℕ} (h : p + q = r)
    (w : (PX.boxProd PY).allowedSubmodule R r) :
    boxProdRegEval R h w.val ∈ LinearMap.range
      ((PX.allowedSubmodule R p).subtype ⊗ₘ (PY.allowedSubmodule R q).subtype) := by
  classical
  let e : RegularPathSpace R X p ⊗[R] RegularPathSpace R Y q ≃ₗ[R]
      (RegularPath X p × RegularPath Y q →₀ R) :=
    finsuppTensorFinsupp' R (RegularPath X p) (RegularPath Y q)
  let F : RegularPath X p × RegularPath Y q →₀ R := e (boxProdRegEval R h w.val)
  have hF_supp : ∀ xy ∈ F.support, xy.1 ∈ PX.allowed p ∧ xy.2 ∈ PY.allowed q := by
    intro ⟨x, y⟩ hxy
    rw [Finsupp.mem_support_iff] at hxy
    have hval : F (x, y) = w.val ((interleave x y (StepShuffle.canonical p q)).cast h) :=
      boxProdRegEval_apply_apply R h w.val x y
    rw [hval] at hxy
    by_contra hnot
    have hnot_box : (interleave x y (StepShuffle.canonical p q)).cast h ∉
        (PX.boxProd PY).allowed r := by
      rw [PathComplex.cast_mem_allowed_iff, mem_boxProd_allowed_canonical_iff]
      exact hnot
    exact hxy (((PX.boxProd PY).mem_allowedSubmodule_iff.mp w.property) _ hnot_box)
  let T : PX.allowedSubmodule R p ⊗[R] PY.allowedSubmodule R q :=
    ∑ xy ∈ F.support.attach,
      F xy.val • (⟨regBasisElem R xy.val.1, PX.regBasisElem_mem_allowedSubmodule
        (hF_supp xy.val xy.property).1⟩ ⊗ₜ[R]
        ⟨regBasisElem R xy.val.2, PY.regBasisElem_mem_allowedSubmodule
          (hF_supp xy.val xy.property).2⟩)
  refine ⟨T, ?_⟩
  apply e.injective
  dsimp only [T]
  rw [map_sum, map_sum]
  ext ⟨x, y⟩
  rw [sum_apply]
  simp only [map_smul, TensorProduct.map_tmul, Submodule.coe_subtype, smul_apply,
    smul_eq_mul, regBasisElem_def]
  change (∑ xy ∈ F.support.attach, F xy.val *
      e (Finsupp.single xy.val.1 1 ⊗ₜ[R] Finsupp.single xy.val.2 1) (x, y)) = F (x, y)
  simp only [e, finsuppTensorFinsupp'_single_tmul_single, one_mul]
  have hsum : (∑ xy ∈ F.support.attach, F xy.val * Finsupp.single xy.val (1 : R) (x, y)) =
      ∑ xy ∈ F.support, if xy = (x, y) then F (x, y) else 0 := by
    rw [← Finset.sum_attach F.support fun xy ↦ if xy = (x, y) then F (x, y) else 0]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    by_cases heq : xy.val = (x, y)
    · simp [heq]
    · simp [heq, Finsupp.single_eq_of_ne (Ne.symm heq)]
  rw [hsum, Finset.sum_ite_eq']
  by_cases hx : (x, y) ∈ F.support
  · simp [hx]
  · simp [hx, Finsupp.notMem_support_iff.mp hx]

private theorem exists_interleave_of_isStepLike {r : ℕ} (z : RegularPath (X × Y) r)
    (hz : z.val.IsStepLike) :
    ∃ (σ : StepShuffle (projLeftLen z) (r - projLeftLen z)),
      z = (interleave (projLeft z hz)
        ((projRight z hz).cast (projRightLen_def z)) σ).cast
        (Nat.add_sub_of_le (projLeftLen_le z)) := by
  have hsum : projLeftLen z + projRightLen z = r := projLeftLen_add_projRightLen z
  have hlen : projLeftLen z + (r - projLeftLen z) = r := Nat.add_sub_of_le (projLeftLen_le z)
  have hfin : projLeftLen z + projRightLen z = projLeftLen z + (r - projLeftLen z) := by omega
  let e : Fin (projLeftLen z + projRightLen z) ≃ Fin (projLeftLen z + (r - projLeftLen z)) :=
    (Fin.castOrderIso hfin).toEquiv
  let σ : StepShuffle (projLeftLen z) (r - projLeftLen z) :=
    ⟨(StepShuffle.ofPath z).val.map e.toEmbedding,
      by rw [Finset.card_map]; exact (StepShuffle.ofPath z).property⟩
  refine ⟨σ, ?_⟩
  apply RegularPath.ext; intro m
  have h0 := congrArg (fun γ : RegularPath (X × Y) r ↦ γ.val m) (eq_interleave_proj z hz)
  rw [RegularPath.cast_coe, ElementaryPath.cast_apply, interleave_apply] at h0
  rw [h0, RegularPath.cast_coe, ElementaryPath.cast_apply, interleave_apply]
  have hcnt : σ.leftCount (Fin.cast (congrArg (· + 1) hlen.symm) m) =
      (StepShuffle.ofPath z).leftCount
        (Fin.cast (congrArg (· + 1) hsum.symm) m) := by
    rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def]
    dsimp only [σ]
    rw [Finset.filter_map, Finset.card_map]
    congr 1
  ext
  · exact congrArg (projLeft z hz).val (Fin.ext hcnt.symm)
  · simp only [RegularPath.cast_coe, ElementaryPath.cast_apply]
    exact congrArg (projRight z hz).val (Fin.ext (by simp [hcnt]))

/-- Over any commutative ring `R`, every $\partial$-invariant `r`-chain `w` on `PX.boxProd PY`
reconstructs as the finite sum over `p : Fin (r + 1)` of cross-product lifts of its bidegree
components `boxProdRegEval R _ w.val`. -/
theorem eq_sum_lift_crossProduct_boxProdRegEval {PX : PathComplex X}
    {PY : PathComplex Y} (R : Type w) [CommRing R] (r : ℕ)
    (w : (PX.boxProd PY).invariantSubmodule R r) :
    w.val = ∑ p : Fin (r + 1),
      RegularPathSpace.cast R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt))
        (TensorProduct.lift (crossProduct R p.val (r - p.val))
          (boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w.val)) := by
  classical
  ext z
  rw [sum_apply]
  by_cases hz : z.val.IsStepLike
  · let p₀ : Fin (r + 1) := ⟨projLeftLen z, Nat.lt_succ_of_le (projLeftLen_le z)⟩
    have hlen : p₀.val + (r - p₀.val) = r := Nat.add_sub_of_le (Nat.le_of_lt_succ p₀.isLt)
    obtain ⟨σ, hzeq⟩ := exists_interleave_of_isStepLike z hz
    rw [Finset.sum_eq_single p₀]
    · have hbox : (finsuppTensorFinsupp' R (RegularPath X p₀.val) (RegularPath Y (r - p₀.val)))
          (boxProdRegEval R hlen w.val)
          (projLeft z hz, (projRight z hz).cast (projRightLen_def z)) =
          w.val ((interleave (projLeft z hz) ((projRight z hz).cast (projRightLen_def z))
            (StepShuffle.canonical p₀.val (r - p₀.val))).cast hlen) :=
        boxProdRegEval_apply_apply R hlen w.val _ _
      conv_lhs => rw [hzeq]
      conv_rhs =>
        rw [hzeq, RegularPathSpace.cast_apply, RegularPath.cast_cast, RegularPath.cast_rfl]
      rw [← (finsuppTensorFinsupp' R (RegularPath X p₀.val)
          (RegularPath Y (r - p₀.val))).symm_apply_apply (boxProdRegEval R hlen w.val),
        lift_crossProduct_eval, hbox,
        invariantSubmodule_apply_interleave hlen w (projLeft z hz)
          ((projRight z hz).cast (projRightLen_def z)) σ]
    · intro p _ hpne
      rw [← (finsuppTensorFinsupp' R (RegularPath X p.val)
        (RegularPath Y (r - p.val))).symm_apply_apply
        (boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w.val)]
      apply lift_crossProduct_apply_of_ne
      rintro ⟨_, hp⟩
      exact hpne (Fin.ext hp.symm)
    · intro hp0; exact absurd (Finset.mem_univ p₀) hp0
  · have hnot_box : z ∉ (PX.boxProd PY).allowed r := fun h ↦ by
      rw [PathComplex.mem_boxProd_allowed_iff, RegularPath.isBoxOf_iff] at h
      exact hz h.1
    have hwz : w.val z = 0 :=
      (PX.boxProd PY).mem_allowedSubmodule_iff.mp
        ((PX.boxProd PY).invariantSubmodule_le_allowedSubmodule R r w.property) z hnot_box
    rw [hwz]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [← (finsuppTensorFinsupp' R (RegularPath X p.val)
      (RegularPath Y (r - p.val))).symm_apply_apply
      (boxProdRegEval R (Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)) w.val)]
    apply lift_crossProduct_apply_of_ne
    rintro ⟨hz', _⟩
    exact hz hz'

end ComponentExtraction

end PathHomology
