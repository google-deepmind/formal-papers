module

public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.Handelman

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Initial-Form Multiplicativity and Box Patching

This module establishes the scaling and multiplicativity identities for positive directional initial
forms of real Laurent polynomials together with the Einsiedler–Mouat–Tuncel box patching lemma:
if `ExistPosOnBox M p q` holds on a strictly positive compact box `[p, q]ᵏ` (`0 < p ≤ q`), then
continuous partitions of unity and Stone–Weierstrass approximation yield a single submodule element
`F ∈ M` strictly positive on `[p, q]ᵏ` in every coordinate.

## Main declarations

* `PaperLib.laurentInitialForm_smul_dir`: invariance of `laurentInitialForm v f` under positive
  rescaling of `v`.
* `PaperLib.laurentWeightedDeg_mul_of_initialForm_pos`: additivity of weighted degree under
  products of Laurent polynomials with positive initial forms.
* `PaperLib.laurentInitialForm_mul_of_initialForm_pos`: multiplicativity of initial forms when both
  initial forms are positive.
* `PaperLib.laurentWeightedDeg_pow_of_isPosLaurent`: weighted degree of powers of positive Laurent
  polynomials.
* `PaperLib.continuousOn_evalLaurent`: continuity of Laurent evaluation on `(ℝ \ {0})ᵏ`.
* `PaperLib.exists_mem_evalLaurent_pos_on_box`: box patching from `ExistPosOnBox M p q` to a single
  `F ∈ M` strictly positive on `[p, q]ᵏ`.

## References

* M. Einsiedler, R. Mouat, and S. Tuncel, *When Does a Submodule of
  $(\mathbb{R}[x_1, \dots, x_k])^n$ Contain a Positive Element?*, Monatshefte für Mathematik 140
  (2003), no. 4, 267–283, Lemma 4.2.
* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open BigOperators

namespace PaperLib

section BoxPatching

variable {k : ℕ}

/-! ### 1. Scaling and Multiplicativity of Directional Initial Forms -/

private lemma laurentWeightedDeg_smul_dir {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentWeightedDeg (c • v) f = c * laurentWeightedDeg v f := by
  by_cases hf : f = 0
  · subst hf; simp [laurentWeightedDeg_zero]
  · apply le_antisymm
    · rw [laurentWeightedDeg_le_iff _ hf]
      intro m hm
      rw [laurentWeight_smul_dir]
      exact mul_le_mul_of_nonneg_left (le_laurentWeightedDeg v hm) hc.le
    · obtain ⟨m, hm, hdeg⟩ := exists_mem_support_laurentWeight_eq v hf
      calc
        c * laurentWeightedDeg v f = c * laurentWeight v m := by rw [hdeg]
        _ = laurentWeight (c • v) m := (laurentWeight_smul_dir c v m).symm
        _ ≤ laurentWeightedDeg (c • v) f := le_laurentWeightedDeg (c • v) hm

/-- Positive rescaling of the direction vector leaves the directional initial form unchanged. -/
theorem laurentInitialForm_smul_dir {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ)
    (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    laurentInitialForm (c • v) f = laurentInitialForm v f := by
  ext m
  rw [coeff_laurentInitialForm, coeff_laurentInitialForm, laurentWeight_smul_dir,
    laurentWeightedDeg_smul_dir hc]
  have hiff : c * laurentWeight v m = c * laurentWeightedDeg v f ↔
      laurentWeight v m = laurentWeightedDeg v f := mul_right_inj' hc.ne'
  by_cases h : laurentWeight v m = laurentWeightedDeg v f
  · simp [h]
  · simp [h, mt hiff.mp h]

private lemma coeff_mul_eq_initialForm_mul (v : Fin k → ℝ)
    (f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) {m : Fin k →₀ ℤ}
    (hm : laurentWeight v m = laurentWeightedDeg v f + laurentWeightedDeg v g) :
    (f * g).coeff m = (laurentInitialForm v f * laurentInitialForm v g).coeff m := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finsupp.sum]
  have hsub_f : (laurentInitialForm v f).coeff.support ⊆ f.coeff.support := fun x hx ↦
    (Finset.mem_filter.mp ((support_laurentInitialForm v f) ▸ hx)).1
  have hsub_g : (laurentInitialForm v g).coeff.support ⊆ g.coeff.support := fun x hx ↦
    (Finset.mem_filter.mp ((support_laurentInitialForm v g) ▸ hx)).1
  symm
  rw [Finset.sum_subset hsub_f]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_subset hsub_g]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      by_cases hab : a + b = m
      · have hwa := le_laurentWeightedDeg v ha
        have hwb := le_laurentWeightedDeg v hb
        have hsumw : laurentWeight v a + laurentWeight v b =
            laurentWeightedDeg v f + laurentWeightedDeg v g := by
          rw [← laurentWeight_add, hab, hm]
        have ha_eq : laurentWeight v a = laurentWeightedDeg v f := by linarith
        have hb_eq : laurentWeight v b = laurentWeightedDeg v g := by linarith
        simp only [hab, ↓reduceIte, coeff_laurentInitialForm, ha_eq, hb_eq]
      · simp [hab]
    · intro b hb hbnot
      by_cases hab : a + b = m
      · exfalso
        have hwa := le_laurentWeightedDeg v ha
        have hwb := le_laurentWeightedDeg v hb
        have hsumw : laurentWeight v a + laurentWeight v b =
            laurentWeightedDeg v f + laurentWeightedDeg v g := by
          rw [← laurentWeight_add, hab, hm]
        have hb_eq : laurentWeight v b = laurentWeightedDeg v g := by linarith
        exact hbnot ((support_laurentInitialForm v g).symm ▸ Finset.mem_filter.mpr ⟨hb, hb_eq⟩)
      · simp [hab]
  · intro a ha hanot
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    by_cases hab : a + b = m
    · exfalso
      have hwa := le_laurentWeightedDeg v ha
      have hwb := le_laurentWeightedDeg v (hsub_g hb)
      have hsumw : laurentWeight v a + laurentWeight v b =
          laurentWeightedDeg v f + laurentWeightedDeg v g := by
        rw [← laurentWeight_add, hab, hm]
      have ha_eq : laurentWeight v a = laurentWeightedDeg v f := by linarith
      exact hanot ((support_laurentInitialForm v f).symm ▸ Finset.mem_filter.mpr ⟨ha, ha_eq⟩)
    · simp [hab]

/-- For Laurent polynomials whose directional initial forms in direction `v` are positive, the
weighted degree of the product equals the sum of the weighted degrees. -/
theorem laurentWeightedDeg_mul_of_initialForm_pos (v : Fin k → ℝ)
    {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f))
    (hg : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v g)) :
    laurentWeightedDeg v (f * g) = laurentWeightedDeg v f + laurentWeightedDeg v g := by
  classical
  have hprod_pos : AddMonoidAlgebra.IsPosLaurent
      (laurentInitialForm v f * laurentInitialForm v g) := isPosLaurent_mul hf hg
  have hprod_coeff_ne : (laurentInitialForm v f * laurentInitialForm v g).coeff ≠ 0 :=
    fun h0 ↦ hprod_pos.ne_zero (AddMonoidAlgebra.ext h0)
  have hex_top : ∃ m : Fin k →₀ ℤ, m ∈ (f * g).coeff.support ∧
      laurentWeight v m = laurentWeightedDeg v f + laurentWeightedDeg v g := by
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hprod_coeff_ne
    have hcm : (laurentInitialForm v f * laurentInitialForm v g).coeff m ≠ 0 :=
      Finsupp.mem_support_iff.mp hm
    have hwm : laurentWeight v m = laurentWeightedDeg v f + laurentWeightedDeg v g := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hcm
      obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcm
      rw [Finsupp.sum] at ha_ne
      obtain ⟨b, hb, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
      have hab : a + b = m := by
        by_contra hne'
        exact hb_ne (by simp [hne'])
      rw [support_laurentInitialForm] at ha hb
      rw [← hab, laurentWeight_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
    refine ⟨m, Finsupp.mem_support_iff.mpr ?_, hwm⟩
    rw [coeff_mul_eq_initialForm_mul v f g hwm]
    exact hcm
  have hfg0 : f * g ≠ 0 := by
    obtain ⟨m, hm, _⟩ := hex_top
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hm
    simp at hm
  apply le_antisymm
  · rw [laurentWeightedDeg_le_iff v hfg0]
    intro m hm
    have hcm : (f * g).coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hcm
    obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcm
    rw [Finsupp.sum] at ha_ne
    obtain ⟨b, hb, hb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha_ne
    have hab : a + b = m := by
      by_contra hne'
      exact hb_ne (by simp [hne'])
    rw [← hab, laurentWeight_add]
    exact add_le_add (le_laurentWeightedDeg v ha) (le_laurentWeightedDeg v hb)
  · obtain ⟨m, hm, hwm⟩ := hex_top
    exact hwm ▸ le_laurentWeightedDeg v hm

/-- Multiplicativity of directional initial forms when both factors have positive initial forms. -/
theorem laurentInitialForm_mul_of_initialForm_pos (v : Fin k → ℝ)
    {f g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)}
    (hf : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v f))
    (hg : AddMonoidAlgebra.IsPosLaurent (laurentInitialForm v g)) :
    laurentInitialForm v (f * g) = laurentInitialForm v f * laurentInitialForm v g := by
  classical
  have hdeg := laurentWeightedDeg_mul_of_initialForm_pos v hf hg
  ext m
  rw [coeff_laurentInitialForm, hdeg]
  by_cases hm : laurentWeight v m = laurentWeightedDeg v f + laurentWeightedDeg v g
  · simp only [hm, ↓reduceIte]
    exact coeff_mul_eq_initialForm_mul v f g hm
  · simp only [hm, ↓reduceIte]
    symm
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    by_cases hab : a + b = m
    · exfalso
      rw [support_laurentInitialForm] at ha hb
      exact hm (by rw [← hab, laurentWeight_add, (Finset.mem_filter.mp ha).2,
        (Finset.mem_filter.mp hb).2])
    · simp [hab]

/-- The weighted degree of a power of a positive Laurent polynomial scales linearly with the
exponent. -/
theorem laurentWeightedDeg_pow_of_isPosLaurent (v : Fin k → ℝ)
    {p : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)} (hp : AddMonoidAlgebra.IsPosLaurent p) (T : ℕ) :
    laurentWeightedDeg v (p ^ T) = (T : ℝ) * laurentWeightedDeg v p := by
  induction T with
  | zero =>
    have h1 : (1 : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) = AddMonoidAlgebra.single 0 (1 : ℝ) := rfl
    rw [pow_zero, h1, laurentWeightedDeg_single v 0 one_ne_zero, laurentWeight_zero,
      Nat.cast_zero, zero_mul]
  | succ T ih =>
    rw [pow_succ, laurentWeightedDeg_mul_of_initialForm_pos v
      (isPosLaurent_laurentInitialForm_of_isPosLaurent v (isPosLaurent_pow hp T))
      (isPosLaurent_laurentInitialForm_of_isPosLaurent v hp), ih, Nat.cast_succ]
    ring

/-! ### 2. Continuity of Laurent Evaluation and Box Patching -/

/-- Evaluation of a real Laurent polynomial is continuous on `(ℝ \ {0})ᵏ`. -/
theorem continuousOn_evalLaurent (f : AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    ContinuousOn (fun a : Fin k → ℝ ↦ AddMonoidAlgebra.evalLaurent a f)
      { a : Fin k → ℝ | ∀ j : Fin k, a j ≠ 0 } := by
  simp_rw [AddMonoidAlgebra.evalLaurent_def]
  rw [show (fun a : Fin k → ℝ ↦ f.coeff.sum fun m c ↦ c * ∏ j : Fin k, (a j) ^ (m j)) =
      fun a : Fin k → ℝ ↦ ∑ m ∈ f.coeff.support, f.coeff m * ∏ j : Fin k, (a j) ^ (m j) from rfl]
  refine continuousOn_finsetSum _ fun m _ ↦ continuousOn_const.mul ?_
  refine continuousOn_finsetProd _ fun j _ ↦ ?_
  exact ContinuousOn.zpow₀ (continuous_apply j).continuousOn (m j) fun a ha ↦ Or.inl (ha j)

private lemma isOpen_evalLaurent_pos {n : ℕ} (f : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    IsOpen { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
      ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (f i) } := by
  let Upos : Set (Fin k → ℝ) := { a : Fin k → ℝ | ∀ j : Fin k, 0 < a j }
  have hUpos : IsOpen Upos := by
    have hEq : Upos = ⋂ j : Fin k, { a : Fin k → ℝ | 0 < a j } := by ext a; simp [Upos]
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
  have hsub : Upos ⊆ { a : Fin k → ℝ | ∀ j : Fin k, a j ≠ 0 } := fun a ha j ↦ (ha j).ne'
  by_cases hn : n = 0
  · subst hn
    have hEq : { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
        ∀ i : Fin 0, 0 < AddMonoidAlgebra.evalLaurent a (f i) } = Upos := by
      ext a; simp [Upos]
    rw [hEq]
    exact hUpos
  · have hEq : { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
        ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (f i) } =
        ⋂ i : Fin n, (Upos ∩ { a : Fin k → ℝ | 0 < AddMonoidAlgebra.evalLaurent a (f i) }) := by
      ext a
      simp only [Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1, h2 i⟩,
        fun h ↦ ⟨(h ⟨0, Nat.pos_of_ne_zero hn⟩).1, fun i ↦ (h i).2⟩⟩
    rw [hEq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hcont : ContinuousOn (fun a : Fin k → ℝ ↦ AddMonoidAlgebra.evalLaurent a (f i)) Upos :=
      (continuousOn_evalLaurent (f i)).mono hsub
    exact hcont.isOpen_inter_preimage hUpos isOpen_Ioi

private lemma exists_mem_subalgebra_abs_sub_lt {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (A : Subalgebra ℝ C(Y, ℝ)) (hsep : A.SeparatesPoints) (φ : C(Y, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ A, ∀ y : Y, |h y - φ y| < ε := by
  obtain ⟨⟨h, hhA⟩, hlt⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      A hsep φ φ.continuous ε hε
  exact ⟨h, hhA, fun y ↦ by simpa [Real.norm_eq_abs] using hlt y⟩

/-- Box patching: if `ExistPosOnBox M p q` holds on a strictly positive compact box `[p, q]ᵏ`
(`0 < p ≤ q`), then there exists a single tuple `F ∈ M` that is strictly positive at every point of
`[p, q]ᵏ` and in every coordinate. -/
theorem exists_mem_evalLaurent_pos_on_box {n : ℕ}
    (M : Submodule (AddMonoidAlgebra ℝ (Fin k →₀ ℤ))
      (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)))
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hbox : AddMonoidAlgebra.ExistPosOnBox M p q) :
    ∃ F ∈ M, ∀ a ∈ Set.univ.pi (fun _ : Fin k ↦ Set.Icc p q),
      ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (F i) := by
  classical
  by_cases hn : n = 0
  · subst hn
    exact ⟨0, M.zero_mem, fun _ _ i ↦ Fin.elim0 i⟩
  have hFinN : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
  let Box : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k ↦ Set.Icc p q
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hBox_ne : Box.Nonempty := ⟨fun _ ↦ p, fun _ _ ↦ ⟨le_rfl, hpq⟩⟩
  have hBox_pos : ∀ a ∈ Box, ∀ j : Fin k, 0 < a j := fun a ha j ↦
    lt_of_lt_of_le hp (ha j (Set.mem_univ j)).1
  have hcov : Box ⊆ ⋃ f : { f // f ∈ M },
      { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
        ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (f.val i) } := by
    intro a ha
    obtain ⟨f, hfM, hfpos⟩ := hbox a fun j ↦ ha j (Set.mem_univ j)
    exact Set.mem_iUnion.mpr ⟨⟨f, hfM⟩, hBox_pos a ha, hfpos⟩
  obtain ⟨tFin, htCov⟩ := hBox_compact.elim_finite_subcover
    (fun f : { f // f ∈ M } ↦
      { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
        ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (f.val i) })
    (fun f ↦ isOpen_evalLaurent_pos f.val) hcov
  let r : ℕ := tFin.card
  let eFin : Fin r ≃ tFin := tFin.equivFin.symm
  let fList : Fin r → (Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) := fun s ↦ (eFin s).val.val
  have hfList_mem : ∀ s : Fin r, fList s ∈ M := fun s ↦ (eFin s).val.property
  let U : Fin r → Set (Fin k → ℝ) := fun s ↦
    { a : Fin k → ℝ | (∀ j : Fin k, 0 < a j) ∧
      ∀ i : Fin n, 0 < AddMonoidAlgebra.evalLaurent a (fList s i) }
  have hU_open : ∀ s : Fin r, IsOpen (U s) := fun s ↦ isOpen_evalLaurent_pos (fList s)
  have hBox_sub_U : Box ⊆ ⋃ s : Fin r, U s := by
    intro a ha
    obtain ⟨f, hf_t, ha_f⟩ := Set.mem_iUnion₂.mp (htCov ha)
    exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨f, hf_t⟩, by simpa [U, fList] using ha_f⟩
  obtain ⟨φ, hφ_supp, hφ_sum, hφ_Icc, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact hU_open hBox_compact hBox_sub_U
  have hsum_pos : ∀ (i : Fin n) (a : Fin k → ℝ), a ∈ Box →
      0 < ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i) := by
    intro i a ha
    have hsum1 : ∑ s : Fin r, φ s a = 1 := by
      have := hφ_sum ha
      simpa [Finset.sum_apply] using this
    have hex_s : ∃ s : Fin r, 0 < φ s a := by
      by_contra hno
      push Not at hno
      have h0 : ∑ s : Fin r, φ s a ≤ 0 := Finset.sum_nonpos fun s _ ↦ hno s
      linarith
    obtain ⟨s₀, hs₀⟩ := hex_s
    refine Finset.sum_pos' (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
    · by_cases h0 : φ s a = 0
      · simp [h0]
      · have hpos_φ : 0 < φ s a := lt_of_le_of_ne (hφ_Icc s a).1 (Ne.symm h0)
        have haU : a ∈ U s := hφ_supp s (subset_tsupport (φ s) h0)
        exact mul_nonneg hpos_φ.le (haU.2 i).le
    · have haU : a ∈ U s₀ := hφ_supp s₀ (subset_tsupport (φ s₀) hs₀.ne')
      exact mul_pos hs₀ (haU.2 i)
  have hcontOn_eval : ∀ g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      ContinuousOn (fun a : Fin k → ℝ ↦ AddMonoidAlgebra.evalLaurent a g) Box := fun g ↦
    (continuousOn_evalLaurent g).mono fun a ha j ↦ (hBox_pos a ha j).ne'
  have hcont_eval : ∀ g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      Continuous (fun a : Box ↦ AddMonoidAlgebra.evalLaurent a.val g) := fun g ↦
    (hcontOn_eval g).comp_continuous continuous_subtypeVal fun a ↦ a.property
  have hm_exists : ∃ m : ℝ, 0 < m ∧ ∀ (i : Fin n) (a : Fin k → ℝ), a ∈ Box →
      m ≤ ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i) := by
    have hi_min : ∀ i : Fin n, ∃ m_i : ℝ, 0 < m_i ∧ ∀ a ∈ Box,
        m_i ≤ ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i) := by
      intro i
      have hcont_i : ContinuousOn (fun a : Fin k → ℝ ↦
          ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i)) Box :=
        continuousOn_finsetSum _ fun s _ ↦
          (φ s).continuous.continuousOn.mul (hcontOn_eval (fList s i))
      obtain ⟨aMin, haMin_mem, haMin⟩ := hBox_compact.exists_isMinOn hBox_ne hcont_i
      exact ⟨_, hsum_pos i aMin haMin_mem, fun a ha ↦ haMin ha⟩
    let mFun : Fin n → ℝ := fun i ↦ Classical.choose (hi_min i)
    have hmFun : ∀ i : Fin n, 0 < mFun i ∧ ∀ a ∈ Box,
        mFun i ≤ ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i) :=
      fun i ↦ Classical.choose_spec (hi_min i)
    let m : ℝ := Finset.univ.inf' hFinN mFun
    refine ⟨m, (Finset.lt_inf'_iff hFinN).mpr fun i _ ↦ (hmFun i).1, fun i a ha ↦ ?_⟩
    exact (Finset.inf'_le mFun (Finset.mem_univ i)).trans ((hmFun i).2 a ha)
  obtain ⟨m, hm_pos, hm_le⟩ := hm_exists
  have hC_exists : ∃ C : ℝ, 0 < C ∧ ∀ (s : Fin r) (i : Fin n) (a : Fin k → ℝ), a ∈ Box →
      |AddMonoidAlgebra.evalLaurent a (fList s i)| ≤ C := by
    have hsi_max : ∀ p : Fin r × Fin n, ∃ C_p : ℝ, ∀ a ∈ Box,
        |AddMonoidAlgebra.evalLaurent a (fList p.1 p.2)| ≤ C_p := by
      intro p
      obtain ⟨aMax, _, haMax⟩ :=
        hBox_compact.exists_isMaxOn hBox_ne (hcontOn_eval (fList p.1 p.2)).abs
      exact ⟨_, fun a ha ↦ haMax ha⟩
    let CFun : Fin r × Fin n → ℝ := fun p ↦ Classical.choose (hsi_max p)
    have hCFun : ∀ p : Fin r × Fin n, ∀ a ∈ Box,
        |AddMonoidAlgebra.evalLaurent a (fList p.1 p.2)| ≤ CFun p :=
      fun p ↦ Classical.choose_spec (hsi_max p)
    let C : ℝ := 1 + ∑ p : Fin r × Fin n, |CFun p|
    refine ⟨C, by positivity, fun s i a ha ↦ ?_⟩
    have hle1 : |AddMonoidAlgebra.evalLaurent a (fList s i)| ≤ |CFun (s, i)| :=
      (hCFun (s, i) a ha).trans (le_abs_self _)
    have hle2 : |CFun (s, i)| ≤ ∑ p : Fin r × Fin n, |CFun p| :=
      Finset.single_le_sum (f := fun p ↦ |CFun p|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (s, i))
    linarith
  obtain ⟨C, hC_pos, hC_le⟩ := hC_exists
  -- Stone–Weierstrass: Laurent polynomials are dense in `C(Box, ℝ)`.
  let evalAlg : AddMonoidAlgebra ℝ (Fin k →₀ ℤ) →ₐ[ℝ] C(Box, ℝ) :=
    { toFun := fun g ↦ ⟨fun a ↦ AddMonoidAlgebra.evalLaurent a.val g, hcont_eval g⟩
      map_one' := by
        ext a
        change AddMonoidAlgebra.evalLaurent a.val (AddMonoidAlgebra.single 0 (1 : ℝ)) = 1
        simp [AddMonoidAlgebra.evalLaurent_single]
      map_mul' := fun g₁ g₂ ↦ by
        ext a
        exact AddMonoidAlgebra.evalLaurent_mul (fun j ↦ (hBox_pos a.val a.property j).ne') g₁ g₂
      map_zero' := by
        ext a
        exact AddMonoidAlgebra.evalLaurent_zero a.val
      map_add' := fun g₁ g₂ ↦ by
        ext a
        exact AddMonoidAlgebra.evalLaurent_add a.val g₁ g₂
      commutes' := fun c ↦ by
        ext a
        change AddMonoidAlgebra.evalLaurent a.val (AddMonoidAlgebra.single 0 c) = c
        simp [AddMonoidAlgebra.evalLaurent_single] }
  have hsep : evalAlg.range.SeparatesPoints := by
    intro a b hab
    have hne : a.val ≠ b.val := fun hEq ↦ hab (Subtype.ext hEq)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    simp only [Set.mem_image, SetLike.mem_coe, exists_exists_and_eq_and]
    refine ⟨evalAlg (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℝ)),
      ⟨AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℝ), rfl⟩, ?_⟩
    have hev : ∀ x : Box,
        evalAlg (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℝ)) x = x.val j := by
      intro x
      change AddMonoidAlgebra.evalLaurent x.val
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℝ)) = x.val j
      rw [AddMonoidAlgebra.evalLaurent_single, one_mul, Finset.prod_eq_single j]
      · simp
      · intro j' _ hj'; simp [Finsupp.single_eq_of_ne hj']
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    rw [hev a, hev b]
    exact hj
  let ε : ℝ := m / (2 * ((r : ℝ) + 1) * C)
  have hε_pos : 0 < ε := by positivity
  have happrox : ∀ s : Fin r, ∃ g : AddMonoidAlgebra ℝ (Fin k →₀ ℤ),
      ∀ a : Box, |AddMonoidAlgebra.evalLaurent a.val g - φ s a.val| < ε := by
    intro s
    let φBox : C(Box, ℝ) := ⟨fun a ↦ φ s a.val, (φ s).continuous.comp continuous_subtypeVal⟩
    obtain ⟨h, ⟨g, rfl⟩, hlt⟩ := @exists_mem_subalgebra_abs_sub_lt Box _
      (isCompact_iff_compactSpace.mp hBox_compact) evalAlg.range hsep φBox ε hε_pos
    exact ⟨g, fun a ↦ hlt a⟩
  let gChoice : Fin r → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := fun s ↦ Classical.choose (happrox s)
  have hgChoice : ∀ (s : Fin r) (a : Box),
      |AddMonoidAlgebra.evalLaurent a.val (gChoice s) - φ s a.val| < ε :=
    fun s ↦ Classical.choose_spec (happrox s)
  let F : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) := ∑ s : Fin r, gChoice s • fList s
  refine ⟨F, M.sum_mem fun s _ ↦ M.smul_mem (gChoice s) (hfList_mem s), fun a ha i ↦ ?_⟩
  let aB : Box := ⟨a, ha⟩
  have hFeval : AddMonoidAlgebra.evalLaurent a (F i) =
      ∑ s : Fin r, AddMonoidAlgebra.evalLaurent a (gChoice s) *
        AddMonoidAlgebra.evalLaurent a (fList s i) := by
    have hFi : F i = ∑ s : Fin r, gChoice s * fList s i := by
      simp [F, Finset.sum_apply]
    rw [hFi, AddMonoidAlgebra.evalLaurent_finset_sum]
    refine Finset.sum_congr rfl fun s _ ↦
      AddMonoidAlgebra.evalLaurent_mul (fun j ↦ (hBox_pos a ha j).ne') (gChoice s) (fList s i)
  rw [hFeval]
  have hdiff : |∑ s : Fin r, AddMonoidAlgebra.evalLaurent a (gChoice s) *
        AddMonoidAlgebra.evalLaurent a (fList s i) -
      ∑ s : Fin r, φ s a * AddMonoidAlgebra.evalLaurent a (fList s i)| ≤ (r : ℝ) * (ε * C) := by
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ s : Fin r, (AddMonoidAlgebra.evalLaurent a (gChoice s) *
            AddMonoidAlgebra.evalLaurent a (fList s i) -
          φ s a * AddMonoidAlgebra.evalLaurent a (fList s i))|
          ≤ ∑ s : Fin r, |(AddMonoidAlgebra.evalLaurent a (gChoice s) - φ s a) *
              AddMonoidAlgebra.evalLaurent a (fList s i)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [sub_mul]
      _ ≤ ∑ _s : Fin r, (ε * C) := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul (hgChoice s aB).le (hC_le s i a ha) (abs_nonneg _) hε_pos.le
      _ = (r : ℝ) * (ε * C) := by simp
  have hbound_r : (r : ℝ) * (ε * C) ≤ m / 2 := by
    have h1 : ε * C = m / (2 * ((r : ℝ) + 1)) := by
      simp only [ε]
      field_simp [hC_pos.ne']
    rw [h1]
    have hpos1 : 0 < 2 * ((r : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hpos1 two_pos]
    nlinarith
  have hge := hm_le i a ha
  have habs := (abs_sub_le_iff.mp hdiff).2
  linarith

end BoxPatching

end PaperLib
