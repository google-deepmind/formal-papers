module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonInterleaving

/-!
# Tsirelson Cotype, Block Basis Upper Bound, Block Lumping, and Left-Supported Matrix Bound

Establishes the four main combinatorial inequalities used in the BCLT proof:
1. Universal `ℓ_1^N`-cotype of tail subspaces `T_{[N, ∞)}` (`sum_tENorm_le_twelve_mul_tENorm_sum`),
2. Block Basis Upper Bound (`tENorm_block_sum_le`: constant `36`),
3. Direction 1 of Block-Lumping (`tENorm_lump_le`),
4. Left-Supported Matrix Theorem (`left_supported_matrix_bound`: constant `72 * (M + 1)`).
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-! ### Part 1: Helper inequalities (`tStepENorm` subadditivity and `Finset` top-values) -/

theorem tStepENorm_add_le (m : ℕ) (x y : ℕ → ℝ) :
    tStepENorm m (x + y) ≤ tStepENorm m x + tStepENorm m y := by
  induction m generalizing x y with
  | zero =>
    exact iSup_le fun n ↦ (eNorm_add_le (x n) (y n)).trans
      (add_le_add (le_iSup (fun k ↦ ‖x k‖ₑ) n) (le_iSup (fun k ↦ ‖y k‖ₑ) n))
  | succ m ih =>
    refine max_le ((ih x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
    have h1 : (1 / 2 : ℝ≥0∞) * ∑ i : Fin k, tStepENorm m (Tsirelson.restrict (E i) (x + y)) ≤
        (1 / 2 : ℝ≥0∞) * ∑ i : Fin k,
          (tStepENorm m (Tsirelson.restrict (E i) x) +
            tStepENorm m (Tsirelson.restrict (E i) y)) := by
      gcongr with i _
      rw [restrict_add]; exact ih _ _
    rw [Finset.sum_add_distrib, mul_add] at h1
    refine h1.trans (add_le_add ?_ ?_)
    · exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl
    · exact le_max_of_le_right <| le_iSup_of_le k <| le_iSup_of_le E <| le_iSup_of_le hE le_rfl

theorem tStepENorm_finset_sum_le {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    tStepENorm m (fun n ↦ ∑ i ∈ s, f i n) ≤ ∑ i ∈ s, tStepENorm m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : ℕ ↦ (0 : ℝ)) = (0 : ℕ → ℝ) := rfl
    simp [h0]
  | insert a s ha ih =>
    have heq : (fun n ↦ ∑ i ∈ insert a s, f i n) = f a + (fun n ↦ ∑ i ∈ s, f i n) := by
      ext n; simp [Finset.sum_insert ha]
    rw [heq, Finset.sum_insert ha]
    exact (tStepENorm_add_le m _ _).trans (add_le_add le_rfl ih)

/-- Every finite set `J` has a subset `A` of size `min a J.card` containing the largest values
of `c` on `J`. -/
theorem exists_subset_top_values {α : Type*} [DecidableEq α] (J : Finset α) (c : α → ℝ) (a : ℕ) :
    ∃ A ⊆ J, A.card = min a J.card ∧ ∀ x ∈ A, ∀ y ∈ J \ A, c y ≤ c x := by
  classical
  induction a with
  | zero => exact ⟨∅, Finset.empty_subset J, by simp, fun _ hx ↦ absurd hx (Finset.notMem_empty _)⟩
  | succ a ih =>
    obtain ⟨A, hAJ, hAcard, hAtop⟩ := ih
    by_cases hrem : (J \ A).Nonempty
    · obtain ⟨m, hm, hmax⟩ := (J \ A).exists_max_image c hrem
      have hmJ : m ∈ J := (Finset.mem_sdiff.1 hm).1
      have hmA : m ∉ A := (Finset.mem_sdiff.1 hm).2
      have ha_lt : a < J.card := by
        have hlt : A.card < J.card := by
          have hssub : A ⊂ J := Finset.ssubset_iff_subset_ne.2 ⟨hAJ, fun h ↦ hmA (h ▸ hmJ)⟩
          exact Finset.card_lt_card hssub
        omega
      refine ⟨insert m A, Finset.insert_subset_iff.2 ⟨hmJ, hAJ⟩, ?_, fun x hx y hy ↦ ?_⟩
      · rw [Finset.card_insert_of_notMem hmA, hAcard]; omega
      · have hyJA : y ∈ J \ A :=
          Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hy).1,
            fun hyA ↦ (Finset.mem_sdiff.1 hy).2 (Finset.mem_insert_of_mem hyA)⟩
        rcases Finset.mem_insert.1 hx with rfl | hxA
        · exact hmax y hyJA
        · exact hAtop x hxA y hyJA
    · have hEq : A = J := Finset.Subset.antisymm hAJ (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.not_nonempty_iff_eq_empty.1 hrem))
      have hJle : J.card ≤ a := by rw [← hEq] at *; omega
      refine ⟨A, hAJ, ?_, fun _ _ y hy ↦ absurd ⟨y, hy⟩ hrem⟩
      rw [hAcard]; omega

/-! ### Part 2: Universal `ℓ_1^N`-Cotype of `T_{[N, ∞)}` -/

/-- **Universal `ℓ_1^N`-Cotype**: for `N ≥ 1` and ANY (possibly overlapping) nonnegative sequences
`y : Fin N → ℕ → ℝ` supported in `[N, ∞)`, `∑ i, tENorm (y i) ≤ 12 * tENorm (∑ i, y i)`. -/
theorem sum_tENorm_le_twelve_mul_tENorm_sum {N : ℕ} (hN : 1 ≤ N)
    {y : Fin N → ℕ → ℝ} (hy : ∀ i n, 0 ≤ y i n) (hsupp : ∀ i n, n < N → y i n = 0) :
    ∑ i : Fin N, tENorm (y i) ≤ 12 * tENorm (fun n ↦ ∑ i : Fin N, y i n) := by
  classical
  have hy0 (i : Fin N) : y i 0 = 0 := hsupp i 0 (by omega)
  have hfixed : ∀ (f : Fin N → ℕ → ℝ) (S : Fin N → Finset ℕ), (∀ i, KPlus (f i) (S i)) →
      ∑ i : Fin N, ENNReal.ofReal (∑ n ∈ S i, f i n * y i n) ≤
        12 * tENorm (fun n ↦ ∑ i : Fin N, y i n) := by
    intro f S hf
    let A : Finset ℕ := (Finset.univ.biUnion S).filter (N ≤ ·)
    let I : Finset (Fin N) := Finset.univ.filter fun i ↦ (S i ∩ A).Nonempty
    have hterm_zero : ∀ i : Fin N, i ∉ I → ∑ n ∈ S i, f i n * y i n = 0 := fun i hi ↦
      Finset.sum_eq_zero fun n hn ↦ by
        by_cases hge : N ≤ n
        · exfalso
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hn,
            Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hn⟩, hge⟩⟩⟩⟩)
        · rw [hsupp i n (not_le.1 hge), mul_zero]
    have hterm_eq : ∀ i ∈ I, ∑ n ∈ S i, f i n * y i n =
        ∑ n ∈ S i ∩ A, Tsirelson.restrict A (f i) n * y i n := fun i _ ↦ by
      calc ∑ n ∈ S i, f i n * y i n
          = ∑ n ∈ S i ∩ A, f i n * y i n := by
            symm; refine Finset.sum_subset Finset.inter_subset_left fun n hnS hnot ↦ ?_
            have hlt : n < N := by
              by_contra hge; push Not at hge
              exact hnot (Finset.mem_inter.2 ⟨hnS,
                Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hnS⟩, hge⟩⟩)
            rw [hsupp i n hlt, mul_zero]
        _ = ∑ n ∈ S i ∩ A, Tsirelson.restrict A (f i) n * y i n :=
            Finset.sum_congr rfl fun n hn ↦ by simp [restrict_apply, (Finset.mem_inter.1 hn).2]
    let f' (i : Fin N) : ℕ → ℝ := Tsirelson.restrict A (f i)
    let S' (i : Fin N) : Finset ℕ := S i ∩ A
    let U : Finset ℕ := I.biUnion S'
    by_cases hU : U.Nonempty
    · have hI_ne (n : ℕ) (hn : n ∈ U) : (I.filter fun i ↦ n ∈ S' i).Nonempty := by
        obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.1 hn
        exact ⟨i, Finset.mem_filter.2 ⟨hi, hni⟩⟩
      let pick : ∀ n ∈ U, Fin N := fun n hn ↦
        ((I.filter fun i ↦ n ∈ S' i).exists_max_image (fun i ↦ f' i n) (hI_ne n hn)).choose
      have hpick_spec (n : ℕ) (hn : n ∈ U) :
          pick n hn ∈ I.filter (fun i ↦ n ∈ S' i) ∧
          ∀ i ∈ I.filter (fun i ↦ n ∈ S' i), f' i n ≤ f' (pick n hn) n :=
        ((I.filter fun i ↦ n ∈ S' i).exists_max_image (fun i ↦ f' i n) (hI_ne n hn)).choose_spec
      let E (i : Fin N) : Finset ℕ :=
        U.filter fun n ↦ ∃ hn : n ∈ U, pick n hn = i
      let I' : Finset (Fin N) := I.filter fun i ↦ (E i).Nonempty
      have hI'_ne : I'.Nonempty := by
        obtain ⟨n₀, hn₀⟩ := hU
        let i₀ := pick n₀ hn₀
        have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 (hpick_spec n₀ hn₀).1).1
        exact ⟨i₀, Finset.mem_filter.2 ⟨hi₀I, ⟨n₀, Finset.mem_filter.2 ⟨hn₀, hn₀, rfl⟩⟩⟩⟩
      let k := I'.card
      let eqv : Fin k ≃ I' := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let E' : Fin k → Finset ℕ := fun j ↦ E (eqv j).val
      let g' : Fin k → ℕ → ℝ := fun j ↦ Tsirelson.restrict (E' j) (f' (eqv j).val)
      have hk_le_N : k ≤ N := by simpa [k] using Finset.card_le_univ I'
      have hE'_sub (j : Fin k) : E' j ⊆ S' (eqv j).val := fun n hn ↦ by
        obtain ⟨hnU, hnU', hpeq⟩ := Finset.mem_filter.1 hn
        have := (Finset.mem_filter.1 (hpick_spec n hnU').1).2
        rwa [hpeq] at this
      have hE'_adm : IsModAdmissible E' := by
        refine ⟨Finset.Nonempty.card_pos hI'_ne, fun j ↦ (Finset.mem_filter.1 (eqv j).property).2,
          fun j n hn ↦ hk_le_N.trans (Finset.mem_filter.1 (Finset.mem_inter.1 (hE'_sub j hn)).2).2,
          fun j₁ j₂ hjne ↦ ?_⟩
        dsimp only; rw [Finset.disjoint_left]; intro n h1 h2
        obtain ⟨_, hnU1, hp1⟩ := Finset.mem_filter.1 h1
        obtain ⟨_, hnU2, hp2⟩ := Finset.mem_filter.1 h2
        exact hjne (eqv.injective (Subtype.ext (hp1.symm.trans hp2)))
      have hg'_M (j : Fin k) : MPlus (g' j) (E' j) := by
        have hK : KPlus (f' (eqv j).val) (S' (eqv j).val) :=
          (hf (eqv j).val).restrict (Finset.mem_filter.1 (Finset.mem_filter.1 (eqv j).property).1).2
        have hEq : S' (eqv j).val ∩ E' j = E' j := Finset.inter_eq_right.2 (hE'_sub j)
        have hne : (S' (eqv j).val ∩ E' j).Nonempty := by
          rw [hEq]; exact (Finset.mem_filter.1 (eqv j).property).2
        have hres := hK.restrict hne
        rw [hEq] at hres
        exact hres.mPlus
      let F : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin k, g' j n
      have hFM : MPlus F (Finset.univ.biUnion E') := MPlus.avg hE'_adm hg'_M
      have hU_eq : Finset.univ.biUnion E' = U := by
        ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E', E, Finset.mem_filter]
        constructor
        · rintro ⟨_, hnU, _, _⟩; exact hnU
        · intro hnU
          let i₀ := pick n hnU
          have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 (hpick_spec n hnU).1).1
          have hi₀I' : i₀ ∈ I' :=
            Finset.mem_filter.2 ⟨hi₀I, ⟨n, Finset.mem_filter.2 ⟨hnU, hnU, rfl⟩⟩⟩
          exact ⟨eqv.symm ⟨i₀, hi₀I'⟩, hnU, hnU, by simp [i₀]⟩
      have hF_dom : ∀ i ∈ I, ∀ n ∈ S' i, f' i n ≤ 2 * F n := by
        intro i hi n hnS'
        have hnU : n ∈ U := Finset.mem_biUnion.2 ⟨i, hi, hnS'⟩
        let i₀ := pick n hnU
        have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 (hpick_spec n hnU).1).1
        have hi₀I' : i₀ ∈ I' :=
          Finset.mem_filter.2 ⟨hi₀I, ⟨n, Finset.mem_filter.2 ⟨hnU, hnU, rfl⟩⟩⟩
        let j₀ : Fin k := eqv.symm ⟨i₀, hi₀I'⟩
        have hmemE : n ∈ E' j₀ := Finset.mem_filter.2 ⟨hnU, hnU, by simp [j₀, i₀]⟩
        have hFn : F n = (1 / 2 : ℝ) * f' i₀ n := by
          dsimp only [F]
          rw [Finset.sum_eq_single j₀]
          · simp [g', restrict_apply, hmemE, j₀, i₀]
          · intro j _ hne
            have hnot : n ∉ E' j := Finset.disjoint_left.1 (hE'_adm.2.2.2 hne.symm) hmemE
            simp [g', restrict_apply, hnot]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hmax := (hpick_spec n hnU).2 i (Finset.mem_filter.2 ⟨hi, hnS'⟩)
        linarith
      have hreal : ∑ i : Fin N, ∑ n ∈ S i, f i n * y i n ≤
          2 * ∑ n ∈ U, F n * (∑ i : Fin N, y i n) := by
        calc ∑ i : Fin N, ∑ n ∈ S i, f i n * y i n
            = ∑ i ∈ I, ∑ n ∈ S' i, f' i n * y i n := by
              rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ hterm_zero i hi)]
              exact Finset.sum_congr rfl fun i hi ↦ hterm_eq i hi
          _ ≤ ∑ i ∈ I, ∑ n ∈ S' i, (2 * F n) * y i n :=
              Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun n hn ↦
                mul_le_mul_of_nonneg_right (hF_dom i hi n hn) (hy i n)
          _ ≤ ∑ i ∈ I, ∑ n ∈ U, (2 * F n) * y i n :=
              Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem S' hi) fun n _ _ ↦
                  mul_nonneg (mul_nonneg (by norm_num) (hFM.nonneg n)) (hy i n)
          _ = ∑ n ∈ U, (2 * F n) * (∑ i ∈ I, y i n) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum I _ _).symm
          _ ≤ ∑ n ∈ U, (2 * F n) * (∑ i : Fin N, y i n) :=
              Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
                  fun i _ _ ↦ hy i n) (mul_nonneg (by norm_num) (hFM.nonneg n))
          _ = 2 * ∑ n ∈ U, F n * (∑ i : Fin N, y i n) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      calc ∑ i : Fin N, ENNReal.ofReal (∑ n ∈ S i, f i n * y i n)
          = ENNReal.ofReal (∑ i : Fin N, ∑ n ∈ S i, f i n * y i n) :=
            (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun n _ ↦
              mul_nonneg ((hf i).nonneg n) (hy i n)).symm
        _ ≤ ENNReal.ofReal (2 * ∑ n ∈ U, F n * (∑ i : Fin N, y i n)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = 2 * ∑ n ∈ Finset.univ.biUnion E', ENNReal.ofReal (F n) * ‖∑ i : Fin N, y i n‖ₑ := by
            rw [hU_eq, ENNReal.ofReal_mul (by norm_num),
              show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
              ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hFM.nonneg n)
                (Finset.sum_nonneg fun i _ ↦ hy i n)]
            congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [ENNReal.ofReal_mul (hFM.nonneg n), ← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hy i n)]
        _ ≤ 2 * modENorm (fun n ↦ ∑ i : Fin N, y i n) :=
            mul_le_mul_right (hFM.sum_le_modENorm _) _
        _ ≤ 2 * (6 * tENorm (fun n ↦ ∑ i : Fin N, y i n)) :=
            mul_le_mul_right (modENorm_le_six_mul_tENorm _) _
        _ = 12 * tENorm (fun n ↦ ∑ i : Fin N, y i n) := by rw [← mul_assoc]; norm_num
    · have hzero : ∀ i : Fin N, ∑ n ∈ S i, f i n * y i n = 0 := fun i ↦ by
        by_cases hi : i ∈ I
        · obtain ⟨n, hn⟩ := (Finset.mem_filter.1 hi).2
          exact absurd ⟨n, Finset.mem_biUnion.2 ⟨i, hi, hn⟩⟩ hU
        · exact hterm_zero i hi
      simp [hzero]
  -- Lift from fixed `(f, S)` to the sum of `iSup`s over `Fin N`:
  have hlift : ∀ (s : Finset (Fin N)),
      ∑ i ∈ s, tENorm (y i) ≤
        ⨆ (f : Fin N → ℕ → ℝ) (S : Fin N → Finset ℕ) (_ : ∀ i, KPlus (f i) (S i)),
          ∑ i ∈ s, ENNReal.ofReal (∑ n ∈ S i, f i n * y i n) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact bot_le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, tENorm_eq_iSup_kPlus (hy0 a) (hy a)]
      refine (add_le_add le_rfl ih).trans ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun fa ↦ ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun Sa ↦ ?_
      by_cases hfa : KPlus fa Sa
      · simp only [iSup_pos hfa]
        rw [ENNReal.add_iSup]; refine iSup_le fun f ↦ ?_
        rw [ENNReal.add_iSup]; refine iSup_le fun S ↦ ?_
        by_cases hf : ∀ i, KPlus (f i) (S i)
        · simp only [iSup_pos hf]
          let f' : Fin N → ℕ → ℝ := fun i ↦ if i = a then fa else f i
          let S' : Fin N → Finset ℕ := fun i ↦ if i = a then Sa else S i
          have hf' : ∀ i, KPlus (f' i) (S' i) := fun i ↦ by
            dsimp only [f', S']; split_ifs <;> [exact hfa; exact hf i]
          refine le_iSup_of_le f' <| le_iSup_of_le S' <| le_iSup_of_le hf' ?_
          rw [Finset.sum_insert ha]
          refine le_of_eq (congrArg₂ (· + ·) (by simp [f', S'])
            (Finset.sum_congr rfl fun i hi ↦ ?_))
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          simp [f', S', hne]
        · simp only [iSup_neg hf, bot_eq_zero, add_zero]
          let f' : Fin N → ℕ → ℝ := fun i ↦ if i = a then fa else fun n ↦ if n = 1 then 1 else 0
          let S' : Fin N → Finset ℕ := fun i ↦ if i = a then Sa else {1}
          have hf' : ∀ i, KPlus (f' i) (S' i) := fun i ↦ by
            dsimp only [f', S']; split_ifs <;> [exact hfa; exact KPlus.single 1 le_rfl]
          refine le_iSup_of_le f' <| le_iSup_of_le S' <| le_iSup_of_le hf' ?_
          rw [Finset.sum_insert ha]
          simp [f', S']
      · simp only [iSup_neg hfa, bot_eq_zero, zero_add]
        refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦
          le_iSup_of_le f <| le_iSup_of_le S <| le_iSup_of_le hf ?_
        rw [Finset.sum_insert ha]
        exact le_add_self
  exact (hlift Finset.univ).trans (iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ hfixed f S hf)

/-! ### Part 3: Block Basis Upper Bound (`≤ 36`) -/

/-- **Block Basis Upper Bound**: for successive nonnegative blocks `w 0, ..., w (N - 1)` with
`supp(w i) ⊆ [1, b i]` and `b i < min(supp(w j))` for `i < j`,
`tENorm (∑ i, w i) ≤ 36 * tENorm (∑ i, tNorm (w i) • e_{b i})`. -/
theorem tENorm_block_sum_le {N : ℕ} {w : Fin N → ℕ → ℝ} {b : Fin N → ℕ}
    (hb_mono : StrictMono b) (hb_pos : ∀ i, 1 ≤ b i)
    (hw_le : ∀ i n, w i n ≠ 0 → n ≤ b i)
    (hw_gt : ∀ {i j : Fin N}, i < j → ∀ n, w j n ≠ 0 → b i < n) :
    tENorm (fun n ↦ ∑ i : Fin N, w i n) ≤
      36 * tENorm (fun n ↦ ∑ i : Fin N, if n = b i then tNorm (w i) else 0) := by
  classical
  have hw_fin (i : Fin N) : tENorm (w i) < ⊤ := by
    have hEq : w i = Tsirelson.restrict (Finset.range (b i + 1)) (w i) := by
      ext n; simp only [restrict_apply, Finset.mem_range]
      split_ifs with hlt
      · rfl
      · by_contra hne; have := hw_le i n hne; omega
    rw [hEq]; exact tENorm_restrict_lt_top _ _
  have hw_ofReal (i : Fin N) : ENNReal.ofReal (tNorm (w i)) = tENorm (w i) := by
    rw [tNorm_def, ENNReal.ofReal_toReal (hw_fin i).ne]
  let z : ℕ → ℝ := fun n ↦ ∑ i : Fin N, if n = b i then tNorm (w i) else 0
  let z2 : ℕ → ℝ := fun n ↦ ∑ i : Fin N, if n = 2 * b i then tNorm (w i) else 0
  have hz2_apply (i : Fin N) : z2 (2 * b i) = tNorm (w i) := by
    simp only [z2]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have : 2 * b i ≠ 2 * b j := fun h ↦ hne (hb_mono.injective (by omega)).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hstep : ∀ (m : ℕ) (A : Finset (Fin N)),
      tStepENorm m (fun n ↦ ∑ i ∈ A, w i n) ≤
        2 * modENorm (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2) := by
    intro m
    induction m with
    | zero =>
      intro A
      refine iSup_le fun n ↦ ?_
      by_cases hex : ∃ i ∈ A, w i n ≠ 0
      · obtain ⟨i₀, hi₀A, hi₀ne⟩ := hex
        have hsum_single : ∑ i ∈ A, w i n = w i₀ n := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hne
            by_contra hne0
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hw_le i n hne0; have := hw_gt hlt n hi₀ne; omega
            · have := hw_le i₀ n hi₀ne; have := hw_gt hgt n hne0; omega
          · intro h; exact absurd hi₀A h
        dsimp only; rw [hsum_single]
        have hmem : 2 * b i₀ ∈ A.image (fun i ↦ 2 * b i) :=
          Finset.mem_image.2 ⟨i₀, hi₀A, rfl⟩
        calc ‖w i₀ n‖ₑ ≤ tENorm (w i₀) := enorm_coord_le_convexENorm (w i₀) n
          _ = ENNReal.ofReal (tNorm (w i₀)) := (hw_ofReal i₀).symm
          _ = ‖Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2 (2 * b i₀)‖ₑ := by
              rw [restrict_apply, ← ofReal_norm, Real.norm_eq_abs,
                ite_eq_left hmem, hz2_apply,
                abs_of_nonneg (show 0 ≤ tNorm (w i₀) from ENNReal.toReal_nonneg)]
          _ ≤ modENorm (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2) :=
              enorm_coord_le_modENorm _ _
          _ ≤ 2 * modENorm (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2) :=
              le_mul_of_one_le_left' (by norm_num)
      · push Not at hex
        dsimp only; rw [Finset.sum_eq_zero hex]; simp
    | succ m ih =>
      intro A
      refine max_le (ih A) (iSup_le fun k ↦ iSup_le fun E ↦ iSup_le fun hE ↦ ?_)
      let I (r : Fin k) : Finset (Fin N) := A.filter fun i ↦ ∃ n ∈ E r, w i n ≠ 0
      let S (r : Fin k) : Finset (Fin N) := (I r).filter fun i ↦ ∀ r' : Fin k, r' ≠ r → i ∉ I r'
      let B_loc (r : Fin k) : Finset (Fin N) := (I r).filter fun i ↦ ∃ r' : Fin k, r' ≠ r ∧ i ∈ I r'
      let B : Finset (Fin N) := Finset.univ.biUnion B_loc
      have hterm_le (r : Fin k) :
          tStepENorm m (Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n)) ≤
            tStepENorm m (fun n ↦ ∑ i ∈ S r, w i n) +
              ∑ i ∈ B_loc r, tStepENorm m (Tsirelson.restrict (E r) (w i)) := by
        have hEq : Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n) =
            Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ S r, w i n) +
              (fun n ↦ ∑ i ∈ B_loc r, Tsirelson.restrict (E r) (w i) n) := by
          ext n; simp only [restrict_apply, Pi.add_apply]
          split_ifs with hnE
          · have hsubI : ∑ i ∈ A, w i n = ∑ i ∈ I r, w i n := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiA hnot ↦ ?_
              by_contra hne
              exact hnot (Finset.mem_filter.2 ⟨hiA, ⟨n, hnE, hne⟩⟩)
            rw [hsubI, ← Finset.sum_filter_add_sum_filter_not (I r)
              (fun i ↦ ∀ r' : Fin k, r' ≠ r → i ∉ I r')]
            congr 1
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext i; simp only [Finset.mem_filter, B_loc, not_forall, not_not, exists_prop]
          · simp
        rw [hEq]
        refine (tStepENorm_add_le m _ _).trans (add_le_add ?_ (tStepENorm_finset_sum_le m _ _))
        exact tStepENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp
      have hB_swap : ∑ r : Fin k, ∑ i ∈ B_loc r, tStepENorm m (Tsirelson.restrict (E r) (w i)) =
          ∑ i ∈ B, ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ i ∈ B_loc r),
            tStepENorm m (Tsirelson.restrict (E r) (w i)) := by
        have hEq1 (r : Fin k) :
            ∑ i ∈ B_loc r, tStepENorm m (Tsirelson.restrict (E r) (w i)) =
              ∑ i ∈ B, if i ∈ B_loc r then
                tStepENorm m (Tsirelson.restrict (E r) (w i)) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp only [Finset.mem_filter, B, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ ⟨⟨r, h⟩, h⟩, fun h ↦ h.2⟩
        simp_rw [hEq1, Finset.sum_comm (t := B), Finset.sum_filter]
      have hB_each : ∀ i ∈ B,
          (1 / 2 : ℝ≥0∞) * ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ i ∈ B_loc r),
            tStepENorm m (Tsirelson.restrict (E r) (w i)) ≤ tENorm (w i) := by
        intro i hiB
        let R := Finset.univ.filter fun r : Fin k ↦ i ∈ B_loc r
        have hRne : R.Nonempty := by
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hiB
          exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩⟩
        let k' := R.card
        let e : Fin k' ↪o Fin k := R.orderEmbOfFin rfl
        have hk'le : k' ≤ k := by simpa [k'] using Finset.card_le_univ R
        have hER : IsAdmissible (fun j : Fin k' ↦ E (e j)) :=
          (isAdmissible_iff _).2 ⟨Finset.Nonempty.card_pos hRne, fun j ↦ hE.nonempty (e j),
            fun j n hn ↦ hk'le.trans (hE.le_of_mem (e j) hn),
            fun hij a ha b hb ↦ hE.lt_of_lt (e.strictMono hij) ha hb⟩
        have hImg : Finset.univ.image e = R := by
          ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem R rfl j, fun hr ↦ by
            have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
            exact this⟩
        change (1 / 2 : ℝ≥0∞) * ∑ r ∈ R, tStepENorm m (Tsirelson.restrict (E r) (w i)) ≤ _
        rw [← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        refine (le_trans ?_ (tStepENorm_le_tENorm (m + 1) (w i)))
        exact le_max_of_le_right <| le_iSup_of_le k' <| le_iSup_of_le (fun j ↦ E (e j)) <|
          le_iSup_of_le hER le_rfl
      -- Bound `B.card ≤ k - 1` via injective map `i ↦ min {r | i ∈ I r}` into `{0, ..., k - 2}`.
      have hB_card : B.card ≤ k - 1 := by
        have hneR (i : Fin N) (hi : i ∈ B) :
            (Finset.univ.filter fun r : Fin k ↦ i ∈ I r).Nonempty := by
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hi
          exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, (Finset.mem_filter.1 hr).1⟩⟩
        let rmin : B → Fin (k - 1) := fun i ↦
          let r0 := (Finset.univ.filter fun r : Fin k ↦ i.val ∈ I r).min' (hneR i.val i.property)
          ⟨r0.val, by
            obtain ⟨r1, _, hr1⟩ := Finset.mem_biUnion.1 i.property
            obtain ⟨hr1I, r2, hr2ne, hr2I⟩ := Finset.mem_filter.1 hr1
            have hle1 : r0 ≤ r1 :=
              Finset.min'_le _ r1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr1I⟩)
            have hle2 : r0 ≤ r2 :=
              Finset.min'_le _ r2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr2I⟩)
            have hlt : r0.val < max r1.val r2.val := by
              have hne : r1.val ≠ r2.val := fun h ↦ hr2ne (Fin.ext h.symm)
              have : r0.val ≤ r1.val := hle1
              have : r0.val ≤ r2.val := hle2
              omega
            have hmaxlt : max r1.val r2.val < k := max_lt r1.isLt r2.isLt
            omega⟩
        have hinj : Function.Injective rmin := by
          intro i₁ i₂ hEq
          by_contra hne
          have hval : (rmin i₁).val = (rmin i₂).val := congrArg Fin.val hEq
          have hlt_or : i₁.val < i₂.val ∨ i₂.val < i₁.val :=
            lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h))
          have hcontr : ∀ u v : B, u.val < v.val → (rmin u).val = (rmin v).val → False := by
            intro u v huv hrm
            let R_a := Finset.univ.filter fun r : Fin k ↦ u.val ∈ I r
            let R_b := Finset.univ.filter fun r : Fin k ↦ v.val ∈ I r
            let ra := R_a.min' (hneR u.val u.property)
            let rb := R_b.min' (hneR v.val v.property)
            have hrab : ra = rb := Fin.ext hrm
            obtain ⟨r1, _, hr1⟩ := Finset.mem_biUnion.1 u.property
            obtain ⟨hr1I, r2, hr2ne, hr2I⟩ := Finset.mem_filter.1 hr1
            have hex_gt : ∃ r' : Fin k, ra < r' ∧ u.val ∈ I r' := by
              by_cases h1 : ra < r1
              · exact ⟨r1, h1, hr1I⟩
              · have hle1 : ra ≤ r1 :=
                  Finset.min'_le _ r1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr1I⟩)
                have hEq1 : ra = r1 := le_antisymm hle1 (not_lt.1 h1)
                have hle2 : ra ≤ r2 :=
                  Finset.min'_le _ r2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr2I⟩)
                exact ⟨r2, lt_of_le_of_ne hle2 (hEq1 ▸ hr2ne.symm), hr2I⟩
            obtain ⟨r', hlt', haI'⟩ := hex_gt
            obtain ⟨x, hxE', hxa⟩ := (Finset.mem_filter.1 haI').2
            have hbI : v.val ∈ I ra :=
              hrab ▸ (Finset.mem_filter.1 (Finset.min'_mem R_b (hneR v.val v.property))).2
            obtain ⟨y, hyE, hyb⟩ := (Finset.mem_filter.1 hbI).2
            have hyx : y < x := hE.lt_of_lt hlt' hyE hxE'
            have hxb : x ≤ b u.val := hw_le u.val x hxa
            have hby : b u.val < y := hw_gt huv y hyb
            omega
          rcases hlt_or with h | h
          · exact hcontr i₁ i₂ h hval
          · exact hcontr i₂ i₁ h hval.symm
        have := Fintype.card_le_of_injective rmin hinj
        simpa using this
      -- Now combine `S_r` (nonempty ones) and `{i}` (`i ∈ B`) into one `IsModAdmissible` family!
      let R_ne : Finset (Fin k) := Finset.univ.filter fun r ↦ (S r).Nonempty
      let K := R_ne.card + B.card
      by_cases hK0 : K = 0
      · have hR0 : R_ne = ∅ := Finset.card_eq_zero.1 (by omega)
        have hB0 : B = ∅ := Finset.card_eq_zero.1 (by omega)
        have hS0 (r : Fin k) : S r = ∅ := by
          by_contra hne
          have hmem : r ∈ R_ne :=
            Finset.mem_filter.2 ⟨Finset.mem_univ r, Finset.ne_empty_iff_nonempty.1 hne⟩
          rw [hR0] at hmem; exact Finset.notMem_empty r hmem
        have hBloc0 (r : Fin k) : B_loc r = ∅ := by
          ext i; simp only [Finset.notMem_empty, iff_false]
          intro h; have : i ∈ B := Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, h⟩
          rw [hB0] at this; exact Finset.notMem_empty i this
        have hsum0 :
            ∑ r : Fin k, tStepENorm m (Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n)) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ le_antisymm ((hterm_le r).trans (by
            have h0 : (fun _ : ℕ ↦ (0 : ℝ)) = (0 : ℕ → ℝ) := rfl
            simp [hS0 r, hBloc0 r, h0])) bot_le
        rw [hsum0]; simp
      · let eqR : Fin R_ne.card ≃ R_ne := (Fintype.equivFinOfCardEq (by simp)).symm
        let eqB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
        let Fsets : Fin K → Finset ℕ :=
          Fin.append (fun j ↦ (S (eqR j).val).image fun i ↦ 2 * b i)
            (fun j ↦ {2 * b (eqB j).val})
        have hK_le : K ≤ 2 * k := by
          have hR_le : R_ne.card ≤ k := by simpa using Finset.card_le_univ R_ne
          have := hE.one_le
          omega
        have hF_sub : ∀ idx : Fin K, Fsets idx ⊆ A.image (fun i ↦ 2 * b i) := fun idx ↦ by
          refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
          · simp only [Fsets, Fin.append_left]
            exact Finset.image_subset_image fun i hi ↦
              (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
          · simp only [Fsets, Fin.append_right]
            obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (eqB j).property
            exact Finset.singleton_subset_iff.2 (Finset.mem_image.2
              ⟨(eqB j).val, (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).1, rfl⟩)
        have hF_ge : ∀ idx : Fin K, ∀ n ∈ Fsets idx, K ≤ n := fun idx n hn ↦ by
          have hge2k : 2 * k ≤ n := by
            refine Fin.addCases (fun j hn' ↦ ?_) (fun j hn' ↦ ?_) idx hn
            · simp only [Fsets, Fin.append_left] at hn'
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hn'
              obtain ⟨x, hxE, hxw⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
              have hkx := hE.le_of_mem (eqR j).val hxE
              have hxb := hw_le i x hxw
              omega
            · simp only [Fsets, Fin.append_right, Finset.mem_singleton] at hn'
              obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (eqB j).property
              obtain ⟨x, hxE, hxw⟩ := (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
              have hkx := hE.le_of_mem r hxE
              have hxb := hw_le (eqB j).val x hxw
              omega
          omega
        have hF_adm : IsModAdmissible Fsets := by
          refine ⟨by omega, fun idx ↦ ?_, hF_ge, fun idx₁ idx₂ hne ↦ ?_⟩
          · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
            · simp only [Fsets, Fin.append_left]
              exact ((Finset.mem_filter.1 (eqR j).property).2).image _
            · simp only [Fsets, Fin.append_right]; exact Finset.singleton_nonempty _
          · refine Fin.addCases
              (fun j₁ ↦ Fin.addCases
                (fun j₂ hne' ↦ by
                  simp only [Fsets, Fin.append_left]
                  rw [Finset.disjoint_left]; intro n h1 h2
                  obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.1 h1
                  obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.1 h2
                  have hiEq : i₁ = i₂ := hb_mono.injective (by omega)
                  subst hiEq
                  have hrne : (eqR j₁).val ≠ (eqR j₂).val := fun h ↦
                    hne' (congrArg (Fin.castAdd B.card) (eqR.injective (Subtype.ext h)))
                  exact (Finset.mem_filter.1 hi₁).2 (eqR j₂).val hrne.symm
                    (Finset.mem_filter.1 hi₂).1)
                (fun j₂ _ ↦ by
                  simp only [Fsets, Fin.append_left, Fin.append_right,
                    Finset.disjoint_singleton_right]
                  intro hmem
                  obtain ⟨i₁, hi₁, hEq⟩ := Finset.mem_image.1 hmem
                  have hiEq : i₁ = (eqB j₂).val := hb_mono.injective (by omega)
                  subst hiEq
                  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (eqB j₂).property
                  obtain ⟨hrI, r', hr'ne, hr'I⟩ := Finset.mem_filter.1 hr
                  by_cases heq : r = (eqR j₁).val
                  · exact (Finset.mem_filter.1 hi₁).2 r' (heq ▸ hr'ne) hr'I
                  · exact (Finset.mem_filter.1 hi₁).2 r heq hrI) idx₂)
              (fun j₁ ↦ Fin.addCases
                (fun j₂ _ ↦ by
                  simp only [Fsets, Fin.append_left, Fin.append_right,
                    Finset.disjoint_singleton_left]
                  intro hmem
                  obtain ⟨i₂, hi₂, hEq⟩ := Finset.mem_image.1 hmem
                  have hiEq : i₂ = (eqB j₁).val := hb_mono.injective (by omega)
                  subst hiEq
                  obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 (eqB j₁).property
                  obtain ⟨hrI, r', hr'ne, hr'I⟩ := Finset.mem_filter.1 hr
                  by_cases heq : r = (eqR j₂).val
                  · exact (Finset.mem_filter.1 hi₂).2 r' (heq ▸ hr'ne) hr'I
                  · exact (Finset.mem_filter.1 hi₂).2 r heq hrI)
                (fun j₂ hne' ↦ by
                  simp only [Fsets, Fin.append_right, Finset.disjoint_singleton]
                  intro hEq
                  have hiEq : (eqB j₁).val = (eqB j₂).val := hb_mono.injective (by omega)
                  exact hne' (congrArg (Fin.natAdd R_ne.card)
                    (eqB.injective (Subtype.ext hiEq)))) idx₂)
              idx₁ hne
        have hF_sum :
            (1 / 2 : ℝ≥0∞) * ∑ idx : Fin K,
                modENorm (Tsirelson.restrict (Fsets idx)
                  (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2)) ≤
              modENorm (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2) := by
          rw [modENorm_eq]
          exact le_max_of_le_right <| le_iSup_of_le K <| le_iSup_of_le Fsets <|
            le_iSup_of_le hF_adm le_rfl
        have hLHS_le :
            (1 / 2 : ℝ≥0∞) * ∑ r : Fin k,
                tStepENorm m (Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n)) ≤
              ∑ r ∈ R_ne, modENorm (Tsirelson.restrict ((S r).image fun i ↦ 2 * b i) z2) +
                ∑ i ∈ B, modENorm (Tsirelson.restrict {2 * b i} z2) := by
          calc (1 / 2 : ℝ≥0∞) * ∑ r : Fin k,
                  tStepENorm m (Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n))
              ≤ (1 / 2 : ℝ≥0∞) * ∑ r : Fin k,
                  (tStepENorm m (fun n ↦ ∑ i ∈ S r, w i n) +
                    ∑ i ∈ B_loc r, tStepENorm m (Tsirelson.restrict (E r) (w i))) :=
                mul_le_mul_right (Finset.sum_le_sum fun r _ ↦ hterm_le r) _
            _ = (1 / 2 : ℝ≥0∞) * ∑ r : Fin k, tStepENorm m (fun n ↦ ∑ i ∈ S r, w i n) +
                  ∑ i ∈ B, (1 / 2 : ℝ≥0∞) * ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ i ∈ B_loc r),
                    tStepENorm m (Tsirelson.restrict (E r) (w i)) := by
                rw [Finset.sum_add_distrib, mul_add, hB_swap]
                congr 1; rw [Finset.mul_sum]
            _ ≤ (1 / 2 : ℝ≥0∞) * ∑ r ∈ R_ne,
                    (2 * modENorm (Tsirelson.restrict ((S r).image fun i ↦ 2 * b i) z2)) +
                  ∑ i ∈ B, tENorm (w i) := by
                refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ hB_each i hi)
                refine mul_le_mul_right ?_ _
                have hzeroS : ∑ r : Fin k, tStepENorm m (fun n ↦ ∑ i ∈ S r, w i n) =
                    ∑ r ∈ R_ne, tStepENorm m (fun n ↦ ∑ i ∈ S r, w i n) := by
                  symm; refine Finset.sum_subset (Finset.subset_univ R_ne) fun r _ hnot ↦ ?_
                  have hSe : S r = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun hne ↦
                    hnot (Finset.mem_filter.2 ⟨Finset.mem_univ r, hne⟩)
                  have h0 : (fun _ : ℕ ↦ (0 : ℝ)) = (0 : ℕ → ℝ) := rfl
                  simp [hSe, h0]
                rw [hzeroS]
                exact Finset.sum_le_sum fun r _ ↦ ih (S r)
            _ = ∑ r ∈ R_ne, modENorm (Tsirelson.restrict ((S r).image fun i ↦ 2 * b i) z2) +
                  ∑ i ∈ B, tENorm (w i) := by
                rw [← Finset.mul_sum, ← mul_assoc]
                have h2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
                  rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
                rw [h2, one_mul]
            _ ≤ ∑ r ∈ R_ne, modENorm (Tsirelson.restrict ((S r).image fun i ↦ 2 * b i) z2) +
                  ∑ i ∈ B, modENorm (Tsirelson.restrict {2 * b i} z2) := by
                refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
                rw [← hw_ofReal i]
                calc ENNReal.ofReal (tNorm (w i))
                    = ‖Tsirelson.restrict {2 * b i} z2 (2 * b i)‖ₑ := by
                      rw [restrict_apply, ← ofReal_norm, Real.norm_eq_abs,
                        ite_eq_left (Finset.mem_singleton_self _), hz2_apply,
                        abs_of_nonneg (show 0 ≤ tNorm (w i) from ENNReal.toReal_nonneg)]
                  _ ≤ modENorm (Tsirelson.restrict {2 * b i} z2) := enorm_coord_le_modENorm _ _
        have hRHS_eq :
            ∑ r ∈ R_ne, modENorm (Tsirelson.restrict ((S r).image fun i ↦ 2 * b i) z2) +
                ∑ i ∈ B, modENorm (Tsirelson.restrict {2 * b i} z2) =
              ∑ idx : Fin K, modENorm (Tsirelson.restrict (Fsets idx)
                (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2)) := by
          simp_rw [restrict_restrict_of_subset (hF_sub _)]
          rw [Fin.sum_univ_add]
          congr 1
          · rw [← Finset.sum_coe_sort R_ne, ← Equiv.sum_comp eqR]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Fsets]
          · rw [← Finset.sum_coe_sort B, ← Equiv.sum_comp eqB]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [Fsets]
        calc (1 / 2 : ℝ≥0∞) * ∑ r : Fin k,
                tStepENorm m (Tsirelson.restrict (E r) (fun n ↦ ∑ i ∈ A, w i n))
            ≤ ∑ idx : Fin K, modENorm (Tsirelson.restrict (Fsets idx)
                (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2)) := hLHS_le.trans_eq hRHS_eq
          _ = 2 * ((1 / 2 : ℝ≥0∞) * ∑ idx : Fin K, modENorm (Tsirelson.restrict (Fsets idx)
                (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2))) := by
              rw [← mul_assoc, show (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 by
                rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)], one_mul]
          _ ≤ 2 * modENorm (Tsirelson.restrict (A.image fun i ↦ 2 * b i) z2) :=
              mul_le_mul_right hF_sum _
  have hz0 : z 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have := hb_pos i; split_ifs <;> [omega; rfl]
  have hz_nonneg : ∀ n, 0 ≤ z n := fun n ↦ Finset.sum_nonneg fun i _ ↦ by
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hz2_eq : Tsirelson.restrict (Finset.univ.image fun i : Fin N ↦ 2 * b i) z2 =
      fun n ↦ if 2 ∣ n then z (n / 2) else 0 := by
    ext n; simp only [restrict_apply, Finset.mem_image, Finset.mem_univ, true_and, z2, z]
    split_ifs with h1 h2 h2
    · obtain ⟨i, rfl⟩ := h1
      rw [Nat.mul_div_cancel_left (b i) (by decide : 0 < 2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : b i = b j <;> simp [hij]
    · obtain ⟨i, rfl⟩ := h1; exact absurd ⟨b i, rfl⟩ h2
    · symm; refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h3
      · obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 2)] at h3
        exact absurd ⟨j, by omega⟩ h1
      · rfl
    · rfl
  calc tENorm (fun n ↦ ∑ i : Fin N, w i n)
      = ⨆ m, tStepENorm m (fun n ↦ ∑ i : Fin N, w i n) := (iSup_tStepENorm_eq_tENorm _).symm
    _ ≤ 2 * modENorm (Tsirelson.restrict (Finset.univ.image fun i : Fin N ↦ 2 * b i) z2) :=
        iSup_le fun m ↦ hstep m Finset.univ
    _ ≤ 2 * (6 * tENorm (Tsirelson.restrict (Finset.univ.image fun i : Fin N ↦ 2 * b i) z2)) :=
        mul_le_mul_right (modENorm_le_six_mul_tENorm _) _
    _ = 12 * tENorm (fun n ↦ if 2 ∣ n then z (n / 2) else 0) := by
        rw [hz2_eq, ← mul_assoc]; norm_num
    _ ≤ 12 * (3 * tENorm z) := mul_le_mul_right (tENorm_dilation_two_le hz0 hz_nonneg) _
    _ = 36 * tENorm z := by rw [← mul_assoc]; norm_num

/-! ### Part 4: Direction 1 of Block-Lumping -/

/-- Leaf substitution into `KPlus`: replacing each coordinate `p r` in a `KPlus` functional by a
`KPlus` functional `g r` supported inside `[p r, p (r + 1))` remains in `KPlus` with no loss. -/
theorem kPlus_subst_blocks {M : ℕ} {p : ℕ → ℕ} (hp : StrictMono p)
    {g : Fin M → ℕ → ℝ} {T : Fin M → Finset ℕ}
    (hg : ∀ r, KPlus (g r) (T r))
    (hT : ∀ r, T r ⊆ Finset.Ico (p r.val) (p (r.val + 1)))
    {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S)
    (hSsub : S ⊆ Finset.univ.image fun r : Fin M ↦ p r.val) :
    KPlus (fun j ↦ ∑ r : Fin M, f (p r.val) * g r j)
      ((Finset.univ.filter fun r : Fin M ↦ p r.val ∈ S).biUnion T) := by
  classical
  obtain ⟨d, hfd⟩ := hf
  induction hfd with
  | single d x hx =>
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.1 (hSsub (Finset.mem_singleton_self x))
    have hEqF : (fun j ↦ ∑ r : Fin M, (if p r.val = x then (1 : ℝ) else 0) * g r j) = g r₀ := by
      ext j
      rw [Finset.sum_eq_single r₀]
      · simp [hr₀]
      · intro r _ hne
        have : p r.val ≠ x := fun h ↦ hne (Fin.ext (hp.injective (h.trans hr₀.symm)))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hEqS : (Finset.univ.filter fun r : Fin M ↦ p r.val ∈ ({x} : Finset ℕ)).biUnion T =
        T r₀ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton,
        true_and]
      exact ⟨fun ⟨r, hr, hj⟩ ↦ (Fin.ext (hp.injective (hr.trans hr₀.symm)) : r = r₀) ▸ hj,
        fun hj ↦ ⟨r₀, hr₀, hj⟩⟩
    rw [hEqF, hEqS]; exact hg r₀
  | @avg d k f S hS hfm ih =>
    have hsub_i (i : Fin k) : S i ⊆ Finset.univ.image fun r : Fin M ↦ p r.val := fun x hx ↦
      hSsub (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
    let U (i : Fin k) : Finset ℕ := (Finset.univ.filter fun r : Fin M ↦ p r.val ∈ S i).biUnion T
    let F (i : Fin k) (j : ℕ) : ℝ := ∑ r : Fin M, f i (p r.val) * g r j
    have hUadm : IsAdmissible U := by
      refine (isAdmissible_iff U).2 ⟨hS.one_le, fun i ↦ ?_, fun i j hj ↦ ?_,
        fun hij a ha b hb ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hS.nonempty i
        obtain ⟨r, _, hr⟩ := Finset.mem_image.1 (hsub_i i hx)
        obtain ⟨j, hj⟩ := (hg r).nonempty
        exact ⟨j, Finset.mem_biUnion.2
          ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hr.symm ▸ hx⟩, hj⟩⟩
      · obtain ⟨r, hr, hjT⟩ := Finset.mem_biUnion.1 hj
        exact (hS.le_of_mem i (Finset.mem_filter.1 hr).2).trans (Finset.mem_Ico.1 (hT r hjT)).1
      · obtain ⟨r₁, hr₁, haT⟩ := Finset.mem_biUnion.1 ha
        obtain ⟨r₂, hr₂, hbT⟩ := Finset.mem_biUnion.1 hb
        have hlt_p : p r₁.val < p r₂.val :=
          hS.lt_of_lt hij (Finset.mem_filter.1 hr₁).2 (Finset.mem_filter.1 hr₂).2
        have hr_lt : r₁.val < r₂.val := hp.lt_iff_lt.1 hlt_p
        have ha_lt : a < p (r₁.val + 1) := (Finset.mem_Ico.1 (hT r₁ haT)).2
        have hle_p : p (r₁.val + 1) ≤ p r₂.val := hp.monotone (Nat.succ_le_of_lt hr_lt)
        have hb_ge : p r₂.val ≤ b := (Finset.mem_Ico.1 (hT r₂ hbT)).1
        omega
    have hEqF : (fun j ↦ ∑ r : Fin M, ((1 / 2 : ℝ) * ∑ i : Fin k, f i (p r.val)) * g r j) =
        fun j ↦ (1 / 2 : ℝ) * ∑ i : Fin k, F i j := by
      ext j; simp only [F, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hEqU : (Finset.univ.filter fun r : Fin M ↦ p r.val ∈ Finset.univ.biUnion S).biUnion T =
        Finset.univ.biUnion U := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, U]
      exact ⟨fun ⟨r, ⟨i, hi⟩, hj⟩ ↦ ⟨i, r, hi, hj⟩, fun ⟨i, r, hi, hj⟩ ↦ ⟨r, ⟨i, hi⟩, hj⟩⟩
    rw [hEqF, hEqU]
    exact KPlus.avg hUadm fun i ↦ ih i (hsub_i i)

/-- **Direction 1 of Block-Lumping**: if every block `I_r = [p r, p (r + 1))` is `C`-equivalent to
`ℓ_1` in `T`, then lumping each block `I_r` onto `p r` increases `tENorm` by at most `C`. -/
theorem tENorm_lump_le {M : ℕ} {p : ℕ → ℕ} (hp : StrictMono p) (hp0 : 1 ≤ p 0)
    {C : ℝ} {y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n)
    (hl1 : ∀ r : Fin M,
      ENNReal.ofReal (∑ j ∈ Finset.Ico (p r.val) (p (r.val + 1)), y j) ≤
        ENNReal.ofReal C * tENorm (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y)) :
    tENorm (fun n ↦ ∑ r : Fin M,
        if n = p r.val then ∑ j ∈ Finset.Ico (p r.val) (p (r.val + 1)), y j else 0) ≤
      ENNReal.ofReal C * tENorm (Tsirelson.restrict (Finset.Ico (p 0) (p M)) y) := by
  classical
  let w : ℕ → ℝ := fun n ↦ ∑ r : Fin M,
    if n = p r.val then ∑ j ∈ Finset.Ico (p r.val) (p (r.val + 1)), y j else 0
  have hw0 : w 0 = 0 := Finset.sum_eq_zero fun r _ ↦ by
    have : 1 ≤ p r.val := hp0.trans (hp.monotone (Nat.zero_le r.val)); split_ifs <;> [omega; rfl]
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ Finset.sum_nonneg fun r _ ↦ by
    split_ifs <;> [exact Finset.sum_nonneg fun _ _ ↦ hy _; exact le_rfl]
  rw [tENorm_eq_iSup_kPlus hw0 hw_nonneg]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  let P := Finset.univ.image fun r : Fin M ↦ p r.val
  by_cases hne : (S ∩ P).Nonempty
  · have hf' := hf.restrict hne
    let S' := S ∩ P
    let f' := Tsirelson.restrict P f
    have hsum_eq : ∑ n ∈ S, f n * w n =
        ∑ r : Fin M, f' (p r.val) * ∑ j ∈ Finset.Ico (p r.val) (p (r.val + 1)), y j := by
      have h1 : ∑ n ∈ S, f n * w n = ∑ n ∈ S', f' n * w n := by
        calc ∑ n ∈ S, f n * w n
            = ∑ n ∈ S', f n * w n := by
              symm; refine Finset.sum_subset Finset.inter_subset_left fun n hnS hnot ↦ ?_
              have hwz : w n = 0 := Finset.sum_eq_zero fun r _ ↦ by
                split_ifs with h
                · exact absurd (Finset.mem_inter.2 ⟨hnS,
                    Finset.mem_image.2 ⟨r, Finset.mem_univ _, h.symm⟩⟩) hnot
                · rfl
              simp [hwz]
          _ = ∑ n ∈ S', f' n * w n :=
              Finset.sum_congr rfl fun n hn ↦ by
                simp [f', restrict_apply, (Finset.mem_inter.1 hn).2]
      rw [h1]
      conv_lhs => simp only [w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hmem : p r.val ∈ S'
      · rw [Finset.sum_eq_single (p r.val)]
        · simp
        · intro n _ hne'; simp [hne']
        · intro h; exact absurd hmem h
      · have hf0 : f' (p r.val) = 0 := hf'.eq_zero_of_not_mem hmem
        rw [hf0, zero_mul]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have : n ≠ p r.val := fun h ↦ hmem (h ▸ hn)
        simp [this]
    -- Use `tENorm (restrict I_r y) = ⨆ m, tStepENorm m (restrict I_r y)` and exact attainment!
    have hstep_r (r : Fin M) (m : ℕ) : ∃ g T, KPlus g T ∧ T ⊆ Finset.Ico (p r.val) (p (r.val + 1)) ∧
        ENNReal.ofReal (∑ j ∈ T, g j * y j) =
          tStepENorm m (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) :=
      exists_kPlus_eq_tStepENorm m (Finset.nonempty_Ico.2 (hp (Nat.lt_succ_self r.val)))
        (fun n hn ↦ hp0.trans ((hp.monotone (Nat.zero_le r.val)).trans (Finset.mem_Ico.1 hn).1))
        y (fun n _ ↦ hy n)
    have hsum_bound :
        ENNReal.ofReal (∑ r : Fin M, f' (p r.val) * ∑ j ∈ Finset.Ico (p r.val) (p (r.val +
            1)), y j) ≤
          ENNReal.ofReal C * ∑ r : Fin M, ENNReal.ofReal (f' (p r.val)) *
            tENorm (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg (hf'.nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ hy _), Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [ENNReal.ofReal_mul (hf'.nonneg _), mul_left_comm]
      exact mul_le_mul_right (hl1 r) _
    have hsup_eq : ∑ r : Fin M, ENNReal.ofReal (f' (p r.val)) *
          tENorm (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) =
        ⨆ m : ℕ, ∑ r : Fin M, ENNReal.ofReal (f' (p r.val)) *
          tStepENorm m (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) := by
      simp_rw [← iSup_tStepENorm_eq_tENorm, ENNReal.mul_iSup]
      exact sum_iSup_monotone_ennreal Finset.univ _ fun r m₁ m₂ h ↦
        mul_le_mul_right (tStepENorm_monotone _ h) _
    rw [hsum_eq]
    refine hsum_bound.trans ?_
    rw [hsup_eq, ENNReal.mul_iSup]
    refine iSup_le fun m ↦ mul_le_mul_right ?_ _
    choose g T hgK hTsub hTval using fun r ↦ hstep_r r m
    have hKsubst := kPlus_subst_blocks hp hgK hTsub hf' Finset.inter_subset_right
    have hpair : ∑ r : Fin M, ENNReal.ofReal (f' (p r.val)) *
          tStepENorm m (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) ≤
        ∑ j ∈ (Finset.univ.filter fun r : Fin M ↦ p r.val ∈ S').biUnion T,
          ENNReal.ofReal (∑ r : Fin M, f' (p r.val) * g r j) *
            ‖Tsirelson.restrict (Finset.Ico (p 0) (p M)) y j‖ₑ := by
      have hdisjT : Pairwise (fun r₁ r₂ : Fin M ↦ Disjoint (T r₁) (T r₂)) := by
        intro r₁ r₂ hne
        rw [Finset.disjoint_left]; intro j h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := (Finset.mem_Ico.1 (hTsub r₁ h1)).2
          have := (Finset.mem_Ico.1 (hTsub r₂ h2)).1
          have := hp.monotone (show r₁.val + 1 ≤ r₂.val by omega)
          omega
        · have := (Finset.mem_Ico.1 (hTsub r₂ h2)).2
          have := (Finset.mem_Ico.1 (hTsub r₁ h1)).1
          have := hp.monotone (show r₂.val + 1 ≤ r₁.val by omega)
          omega
      rw [Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hdisjT hne]
      have hzero_out : ∑ r : Fin M, ENNReal.ofReal (f' (p r.val)) *
            tStepENorm m (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin M ↦ p r.val ∈ S'),
            ENNReal.ofReal (f' (p r.val)) *
              tStepENorm m (Tsirelson.restrict (Finset.Ico (p r.val) (p (r.val + 1))) y) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot ↦ ?_
        have hnotS : p r.val ∉ S' := fun h ↦ hnot (Finset.mem_filter.2 ⟨Finset.mem_univ r, h⟩)
        dsimp only [f']; rw [hf'.eq_zero_of_not_mem hnotS]; simp
      rw [hzero_out]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← hTval r, ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg ((hgK r).nonneg j) (hy j),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun j hjT ↦ ?_
      have hjIco : j ∈ Finset.Ico (p 0) (p M) := by
        have h1 := (Finset.mem_Ico.1 (hTsub r hjT)).1
        have h2 := (Finset.mem_Ico.1 (hTsub r hjT)).2
        exact Finset.mem_Ico.2 ⟨(hp.monotone (Nat.zero_le r.val)).trans h1,
          lt_of_lt_of_le h2 (hp.monotone (Nat.succ_le_of_lt r.isLt))⟩
      rw [restrict_apply, ← ofReal_norm, Real.norm_eq_abs]
      simp only [hjIco, ite_true, abs_of_nonneg (hy j)]
      rw [ENNReal.ofReal_mul ((hgK r).nonneg j), ← mul_assoc, ← ENNReal.ofReal_mul (hf'.nonneg _)]
      gcongr
      exact Finset.single_le_sum (f := fun r' : Fin M ↦ f' (p r'.val) * g r' j)
        (fun r' _ ↦ mul_nonneg (hf'.nonneg _) ((hgK r').nonneg j)) (Finset.mem_univ r)
    exact hpair.trans (hKsubst.sum_le_tENorm _)
  · have hsum0 : ∑ n ∈ S, f n * w n = 0 := Finset.sum_eq_zero fun n hnS ↦ by
      have hwz : w n = 0 := Finset.sum_eq_zero fun r _ ↦ by
        split_ifs with h
        · exact absurd ⟨n, Finset.mem_inter.2 ⟨hnS, Finset.mem_image.2
            ⟨r, Finset.mem_univ _, h.symm⟩⟩⟩ hne
        · rfl
      simp [hwz]
    rw [hsum0]; simp

/-! ### Part 5: Left-Supported Matrix Theorem (`≤ 72 * (M + 1)`) -/

/-- **Left-Supported Matrix Bound (functional level)**: if each `x m` (`m ∈ s ⊆ [1, ∞)`) is
nonnegative, supported in `[1, m]`, has `tENorm (x m) ≤ 1`, and columns sum to `≤ M`, then every
`KPlus` functional `f` satisfies `∑ m ∈ s, ⟨f, x m⟩ * c m ≤ 4 * (M + 1) * tMNorm (D₂ c)`. -/
theorem left_supported_matrix_kPlus {s : Finset ℕ}
    {x : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx_nonneg : ∀ m ∈ s, ∀ j, 0 ≤ x m j)
    (hx_supp : ∀ m ∈ s, ∀ j, x m j ≠ 0 → 1 ≤ j ∧ j ≤ m)
    (hx_norm : ∀ m ∈ s, tENorm (x m) ≤ 1)
    (hcol : ∀ j, ∑ m ∈ s, x m j ≤ M)
    {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m)
    {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlusD d f S) :
    ∀ s' ⊆ s,
      ∑ m ∈ s', (∑ j ∈ S, f j * x m j) * c m ≤
        4 * (M + 1) * tMNorm (fun n ↦ if 2 ∣ n ∧ n / 2 ∈ s' then c (n / 2) else 0) := by
  classical
  let D2 (A : Finset ℕ) (n : ℕ) : ℝ := if 2 ∣ n ∧ n / 2 ∈ A then c (n / 2) else 0
  have hD2_fin (A : Finset ℕ) : modENorm (D2 A) < ⊤ := by
    have hEq : D2 A = Tsirelson.restrict (A.image (2 * ·)) (D2 A) := by
      ext n; simp only [restrict_apply, Finset.mem_image]
      split_ifs with h1
      · rfl
      · dsimp only [D2]; split_ifs with h2
        · obtain ⟨⟨q, rfl⟩, hqA⟩ := h2
          rw [Nat.mul_div_cancel_left q (by decide : 0 < 2)] at hqA
          exact absurd ⟨q, hqA, rfl⟩ h1
        · rfl
    rw [hEq]; exact modENorm_restrict_lt_top _ _
  have hc_le_tM (A : Finset ℕ) (m : ℕ) (hm : m ∈ A) : c m ≤ tMNorm (D2 A) := by
    have h1 : ENNReal.ofReal (c m) ≤ modENorm (D2 A) := by
      have hD : D2 A (2 * m) = c m := by
        simp [D2, Nat.mul_div_cancel_left m (by decide : 0 < 2), hm]
      calc ENNReal.ofReal (c m) = ‖D2 A (2 * m)‖ₑ := by
            rw [hD, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hc m)]
        _ ≤ modENorm (D2 A) := enorm_coord_le_modENorm _ _
    have h2 := ENNReal.toReal_mono (hD2_fin A).ne h1
    rwa [ENNReal.toReal_ofReal (hc m)] at h2
  have hg_le_one : ∀ {g : ℕ → ℝ} {T : Finset ℕ}, KPlus g T → ∀ m ∈ s,
      ∑ j ∈ T, g j * x m j ≤ 1 := by
    intro g T hfK m hm
    have hfin : tENorm (x m) < ⊤ := lt_of_le_of_lt (hx_norm m hm) ENNReal.one_lt_top
    have h1 := hfK.sum_mul_le_tNorm hfin
    have h2 : tNorm (x m) ≤ 1 := by
      simpa [tNorm_def] using ENNReal.toReal_mono ENNReal.one_ne_top (hx_norm m hm)
    calc ∑ j ∈ T, g j * x m j = ∑ j ∈ T, g j * |x m j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hx_nonneg m hm j)]
      _ ≤ tNorm (x m) := h1
      _ ≤ 1 := h2
  induction hf with
  | single d k hk =>
    intro s' hs'
    have hsum : ∑ m ∈ s', (∑ j ∈ ({k} : Finset ℕ), (if j = k then (1 : ℝ) else 0) * x m j) * c m =
        ∑ m ∈ s', x m k * c m := by simp
    rw [hsum]
    have hcol' : ∑ m ∈ s', x m k ≤ M :=
      (Finset.sum_le_sum_of_subset_of_nonneg hs' fun m hm _ ↦ hx_nonneg m hm k).trans (hcol k)
    calc ∑ m ∈ s', x m k * c m
        ≤ ∑ m ∈ s', x m k * tMNorm (D2 s') :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hc_le_tM s' m hm)
            (hx_nonneg m (hs' hm) k)
      _ = (∑ m ∈ s', x m k) * tMNorm (D2 s') := (Finset.sum_mul _ _ _).symm
      _ ≤ M * tMNorm (D2 s') := mul_le_mul_of_nonneg_right hcol' ENNReal.toReal_nonneg
      _ ≤ 4 * (M + 1) * tMNorm (D2 s') := by
          have : 0 ≤ tMNorm (D2 s') := ENNReal.toReal_nonneg
          nlinarith
  | @avg d u f S hS hfm ih =>
    intro s' hs'
    let a (r : Fin u) : ℕ := (S r).min' (hS.nonempty r)
    have ha_ge (r : Fin u) : u ≤ a r := hS.le_of_mem r (Finset.min'_mem _ _)
    have ha_pos (r : Fin u) : 1 ≤ a r := hS.one_le.trans (ha_ge r)
    have ha_mono : StrictMono a := fun r₁ r₂ hlt ↦
      hS.lt_of_lt hlt (Finset.min'_mem _ _) (Finset.min'_mem _ _)
    let J (r : Fin u) : Finset ℕ :=
      if h : r.val + 1 < u then s'.filter fun m ↦ a r ≤ m ∧ m < a ⟨r.val + 1, h⟩
      else s'.filter fun m ↦ a r ≤ m
    have hJ_sub (r : Fin u) : J r ⊆ s' := by
      dsimp only [J]; split_ifs <;> exact Finset.filter_subset _ _
    have hJ_disj : Pairwise (fun r₁ r₂ : Fin u ↦ Disjoint (J r₁) (J r₂)) := by
      intro r₁ r₂ hne
      rw [Finset.disjoint_left]; intro m h1 h2
      have hcontr : ∀ p q : Fin u, p < q → m ∈ J p → m ∈ J q → False := by
        intro p q hpq hp hq
        have hp_lt : p.val + 1 < u := lt_of_le_of_lt (Nat.succ_le_of_lt hpq) q.isLt
        simp only [J, hp_lt, dite_true, Finset.mem_filter] at hp
        have hq_ge : a q ≤ m := by
          dsimp only [J] at hq; split_ifs at hq
          · exact (Finset.mem_filter.1 hq).2.1
          · exact (Finset.mem_filter.1 hq).2
        have hle : a ⟨p.val + 1, hp_lt⟩ ≤ a q :=
          ha_mono.monotone (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hpq))
        omega
      rcases lt_or_gt_of_ne hne with h | h
      · exact hcontr r₁ r₂ h h1 h2
      · exact hcontr r₂ r₁ h h2 h1
    have hJ_ge (r : Fin u) (m : ℕ) (hm : m ∈ J r) : a r ≤ m := by
      dsimp only [J] at hm; split_ifs at hm
      · exact (Finset.mem_filter.1 hm).2.1
      · exact (Finset.mem_filter.1 hm).2
    have hJ_lt (r : Fin u) (m : ℕ) (hm : m ∈ J r) (r' : Fin u) (hgt : r < r') : m < a r' := by
      have hr_lt : r.val + 1 < u := lt_of_le_of_lt (Nat.succ_le_of_lt hgt) r'.isLt
      simp only [J, hr_lt, dite_true, Finset.mem_filter] at hm
      exact lt_of_lt_of_le hm.2.2 (ha_mono.monotone (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hgt)))
    -- Coordinates `m < a 0` contribute `0`!
    let U := Finset.univ.biUnion S
    let F : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * ∑ r : Fin u, f r n
    have hFK : KPlus F U := ⟨d + 1, KPlusD.avg hS hfm⟩
    have hcover : s'.filter (fun m ↦ a ⟨0, hS.one_le⟩ ≤ m) = Finset.univ.biUnion J := by
      ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hms', hge0⟩
        let R := Finset.univ.filter fun r : Fin u ↦ a r ≤ m
        have hRne : R.Nonempty := ⟨⟨0, hS.one_le⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hge0⟩⟩
        let r := R.max' hRne
        have hr_le : a r ≤ m := (Finset.mem_filter.1 (Finset.max'_mem R hRne)).2
        refine ⟨r, ?_⟩
        dsimp only [J]; split_ifs with hnext
        · refine Finset.mem_filter.2 ⟨hms', hr_le, ?_⟩
          by_contra hnot; push Not at hnot
          have hmem : (⟨r.val + 1, hnext⟩ : Fin u) ∈ R :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
          have hle := Finset.le_max' R ⟨r.val + 1, hnext⟩ hmem
          have : r.val + 1 ≤ r.val := hle
          omega
        · exact Finset.mem_filter.2 ⟨hms', hr_le⟩
      · rintro ⟨r, hmr⟩
        exact ⟨hJ_sub r hmr,
          (ha_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le r.val))).trans (hJ_ge r m hmr)⟩
    have hsplit_s' : ∑ m ∈ s', (∑ j ∈ U, F j * x m j) * c m =
        ∑ r : Fin u, ∑ m ∈ J r, (∑ j ∈ U, F j * x m j) * c m := by
      have hzero : ∑ m ∈ s', (∑ j ∈ U, F j * x m j) * c m =
          ∑ m ∈ s'.filter (fun m ↦ a ⟨0, hS.one_le⟩ ≤ m), (∑ j ∈ U, F j * x m j) * c m := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hms' hnot ↦ ?_
        have hlt : m < a ⟨0, hS.one_le⟩ := not_le.1 fun h ↦ hnot (Finset.mem_filter.2 ⟨hms', h⟩)
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun j hjU ↦ ?_) _
        obtain ⟨r, _, hjr⟩ := Finset.mem_biUnion.1 hjU
        have hage : a ⟨0, hS.one_le⟩ ≤ j :=
          (ha_mono.monotone (Fin.mk_le_mk.2 (Nat.zero_le r.val))).trans (Finset.min'_le _ _ hjr)
        have hxz : x m j = 0 := by
          by_contra hne; have := (hx_supp m (hs' hms') j hne).2; omega
        rw [hxz, mul_zero]
      rw [hzero, hcover, Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hJ_disj hne]
    -- Split each `J r` into top `a r` elements `A r` and remainder `B r := J r \ A r`.
    have htop (r : Fin u) := exists_subset_top_values (J r) c (a r)
    choose A hAJ hAcard hAtop using htop
    let B (r : Fin u) : Finset ℕ := J r \ A r
    have hJr_bound (r : Fin u) :
        ∑ m ∈ J r, (∑ j ∈ U, F j * x m j) * c m ≤
          2 * (M + 1) * (tMNorm (D2 (A r)) + tMNorm (D2 (B r))) := by
      -- First: for `m ∈ J r`, `∑_{j ∈ U} F j * x m j = h_r m + (1/2) * ∑_{j ∈ S r} f r j * x m j`,
      -- where `h_r m = ∑_{j ∈ ⋃_{r' < r} S r'} F j * x m j ≤ ∑_{j ∈ Ico 1 (a r)} x m j`.
      let Uprev : Finset ℕ := (Finset.univ.filter fun r' : Fin u ↦ r' < r).biUnion S
      have hdecomp (m : ℕ) (hm : m ∈ J r) :
          ∑ j ∈ U, F j * x m j =
            (∑ j ∈ Uprev, F j * x m j) + (1 / 2 : ℝ) * ∑ j ∈ S r, f r j * x m j := by
        rw [Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hS.disjoint hne,
          Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ hS.disjoint hne]
        have hEq1 : ∑ r' : Fin u, ∑ j ∈ S r', F j * x m j =
            ∑ r' ∈ Finset.univ.filter (fun r' : Fin u ↦ r' < r), ∑ j ∈ S r', F j * x m j +
              ∑ j ∈ S r, F j * x m j := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r' : Fin u ↦ r' < r)]
          congr 1
          rw [Finset.sum_eq_single r]
          · intro r' hr' hne
            have hgt : r < r' := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hr').2) hne.symm
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hma : m < a r' := hJ_lt r m hm r' hgt
            have haj : a r' ≤ j := Finset.min'_le _ _ hj
            have hxz : x m j = 0 := by
              by_contra hne0; have := (hx_supp m (hs' (hJ_sub r hm)) j hne0).2; omega
            rw [hxz, mul_zero]
          · intro h; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, lt_irrefl r⟩) h
        rw [hEq1]; congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [F]
        rw [Finset.sum_eq_single r]
        · ring
        · intro r' _ hne
          exact (hfm r').mPlus.eq_zero_of_not_mem (Finset.disjoint_left.1 (hS.disjoint hne.symm) hj)
        · intro h; exact absurd (Finset.mem_univ r) h
      have hUprev_sub : Uprev ⊆ Finset.Ico 1 (a r) := by
        intro j hj
        obtain ⟨r', hr', hjr'⟩ := Finset.mem_biUnion.1 hj
        exact Finset.mem_Ico.2 ⟨(hfm r').mPlus.one_le_of_mem hjr',
          hS.lt_of_lt (Finset.mem_filter.1 hr').2 hjr' (Finset.min'_mem _ _)⟩
      have hhr_sum : ∑ m ∈ B r, (∑ j ∈ Uprev, F j * x m j) ≤ M * (a r : ℝ) := by
        calc ∑ m ∈ B r, ∑ j ∈ Uprev, F j * x m j
            ≤ ∑ m ∈ B r, ∑ j ∈ Uprev, x m j :=
              Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_of_le_one_left (hx_nonneg m (hs' (hJ_sub r (Finset.mem_sdiff.1 hm).1)) j)
                  (hFK.le_one j)
          _ ≤ ∑ m ∈ B r, ∑ j ∈ Finset.Ico 1 (a r), x m j :=
              Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum_of_subset_of_nonneg hUprev_sub
                fun j _ _ ↦ hx_nonneg m (hs' (hJ_sub r (Finset.mem_sdiff.1 hm).1)) j
          _ = ∑ j ∈ Finset.Ico 1 (a r), ∑ m ∈ B r, x m j := Finset.sum_comm
          _ ≤ ∑ j ∈ Finset.Ico 1 (a r), M := Finset.sum_le_sum fun j _ ↦
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.sdiff_subset.trans ((hJ_sub r).trans hs'))
                fun m hm _ ↦ hx_nonneg m hm j).trans (hcol j)
          _ = ((Finset.Ico 1 (a r)).card : ℝ) * M := by simp
          _ ≤ (a r : ℝ) * M := by
              rw [Nat.card_Ico]; gcongr; exact_mod_cast Nat.sub_le (a r) 1
          _ = M * (a r : ℝ) := mul_comm _ _
      have hcomb_AB :
          ∑ m ∈ J r, (∑ j ∈ U, F j * x m j) * c m ≤
            (M + 1) * ∑ m ∈ A r, c m +
              (1 / 2 : ℝ) * ∑ m ∈ B r, (∑ j ∈ S r, f r j * x m j) * c m := by
        rw [← Finset.sum_sdiff (hAJ r), add_comm]
        have hA_le : ∑ m ∈ A r, (∑ j ∈ U, F j * x m j) * c m ≤ ∑ m ∈ A r, c m :=
          Finset.sum_le_sum fun m hm ↦
            mul_le_of_le_one_left (hc m) (hg_le_one hFK m (hs' (hJ_sub r (hAJ r hm))))
        have hB_le : ∑ m ∈ B r, (∑ j ∈ U, F j * x m j) * c m ≤
            M * ∑ m ∈ A r, c m + (1 / 2 : ℝ) * ∑ m ∈ B r, (∑ j ∈ S r, f r j * x m j) * c m := by
          have hB_split : ∑ m ∈ B r, (∑ j ∈ U, F j * x m j) * c m =
              ∑ m ∈ B r, (∑ j ∈ Uprev, F j * x m j) * c m +
                (1 / 2 : ℝ) * ∑ m ∈ B r, (∑ j ∈ S r, f r j * x m j) * c m := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hdecomp m (Finset.mem_sdiff.1 hm).1]; ring
          rw [hB_split]
          refine add_le_add ?_ le_rfl
          by_cases hBne : (B r).Nonempty
          · have hA_eq : (A r).card = a r := by
              have hlt : (A r).card < (J r).card := by
                obtain ⟨m₀, hm₀⟩ := hBne
                have hssub : A r ⊂ J r := Finset.ssubset_iff_subset_ne.2 ⟨hAJ r, fun h ↦
                  (Finset.mem_sdiff.1 hm₀).2 (h ▸ (Finset.mem_sdiff.1 hm₀).1)⟩
                exact Finset.card_lt_card hssub
              have := hAcard r; omega
            have hAne : (A r).Nonempty := Finset.card_pos.1 (by have := ha_pos r; omega)
            obtain ⟨m₁, hm₁A, hminA⟩ := (A r).exists_min_image c hAne
            have hA_ge : (a r : ℝ) * c m₁ ≤ ∑ m ∈ A r, c m := by
              calc (a r : ℝ) * c m₁ = ∑ _ ∈ A r, c m₁ := by simp [hA_eq]
                _ ≤ ∑ m ∈ A r, c m := Finset.sum_le_sum fun m hm ↦ hminA m hm
            calc ∑ m ∈ B r, (∑ j ∈ Uprev, F j * x m j) * c m
                ≤ ∑ m ∈ B r, (∑ j ∈ Uprev, F j * x m j) * c m₁ :=
                  Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
                    (hAtop r m₁ hm₁A m hm)
                    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hFK.nonneg j)
                      (hx_nonneg m (hs' (hJ_sub r (Finset.mem_sdiff.1 hm).1)) j))
              _ = (∑ m ∈ B r, ∑ j ∈ Uprev, F j * x m j) * c m₁ := (Finset.sum_mul _ _ _).symm
              _ ≤ (M * (a r : ℝ)) * c m₁ := mul_le_mul_of_nonneg_right hhr_sum (hc m₁)
              _ = M * ((a r : ℝ) * c m₁) := by ring
              _ ≤ M * ∑ m ∈ A r, c m := mul_le_mul_of_nonneg_left hA_ge hM
          · rw [Finset.not_nonempty_iff_eq_empty.1 hBne, Finset.sum_empty]
            exact mul_nonneg hM (Finset.sum_nonneg fun m _ ↦ hc m)
        linarith
      -- Bound `∑ m ∈ A r, c m ≤ 2 * tMNorm (D2 (A r))` (since `|A r| ≤ a r ≤ 2 * m` for `m ∈ A r`)!
      have hA_tM : ∑ m ∈ A r, c m ≤ 2 * tMNorm (D2 (A r)) := by
        by_cases hAne : (A r).Nonempty
        · let kA := (A r).card
          let eqA : Fin kA ≃ A r := (Fintype.equivFinOfCardEq (by simp [kA])).symm
          let E_A : Fin kA → Finset ℕ := fun i ↦ {2 * (eqA i).val}
          have hEA_adm : IsModAdmissible E_A := by
            refine ⟨Finset.Nonempty.card_pos hAne, fun _ ↦ Finset.singleton_nonempty _,
              fun i n hn ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
            · rw [Finset.mem_singleton.1 hn]
              have h1 : kA ≤ a r := by dsimp only [kA]; rw [hAcard r]; exact Nat.min_le_left _ _
              have h2 : a r ≤ (eqA i).val := hJ_ge r _ (hAJ r (eqA i).property)
              omega
            · simp only [E_A, Finset.disjoint_singleton]
              intro hEq; exact hne (eqA.injective (Subtype.ext (by omega)))
          have h1 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (∑ m ∈ A r, c m) ≤ modENorm (D2 (A r)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hc m, ← Finset.sum_coe_sort (A r),
              ← Equiv.sum_comp eqA]
            have hle : ∑ i : Fin kA, ENNReal.ofReal (c (eqA i).val) ≤
                ∑ i : Fin kA, modENorm (Tsirelson.restrict (E_A i) (D2 (A r))) :=
              Finset.sum_le_sum fun i _ ↦ by
                have hD : Tsirelson.restrict (E_A i) (D2 (A r)) (2 * (eqA i).val) =
                    c (eqA i).val := by
                  simp [E_A, restrict_apply, D2,
                    Nat.mul_div_cancel_left (eqA i).val (by decide : 0 < 2), (eqA i).property]
                calc ENNReal.ofReal (c (eqA i).val)
                    = ‖Tsirelson.restrict (E_A i) (D2 (A r)) (2 * (eqA i).val)‖ₑ := by
                      rw [hD, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hc _)]
                  _ ≤ modENorm (Tsirelson.restrict (E_A i) (D2 (A r))) :=
                      enorm_coord_le_modENorm _ _
            refine (mul_le_mul_right hle _).trans ?_
            rw [modENorm_eq]
            exact le_max_of_le_right <| le_iSup_of_le kA <| le_iSup_of_le E_A <|
              le_iSup_of_le hEA_adm le_rfl
          have h2 := ENNReal.toReal_mono (hD2_fin (A r)).ne h1
          rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
            ENNReal.toReal_ofReal (Finset.sum_nonneg fun m _ ↦ hc m)] at h2
          rw [tMNorm_def]; linarith
        · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, Finset.sum_empty]
          exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
      -- Bound `(1/2) * ∑_{m ∈ B r} ...` by IH on `f r, S r` and `B r ⊆ s`!
      have hB_ih : ∑ m ∈ B r, (∑ j ∈ S r, f r j * x m j) * c m ≤
          4 * (M + 1) * tMNorm (D2 (B r)) :=
        ih r (B r) (Finset.sdiff_subset.trans ((hJ_sub r).trans hs'))
      nlinarith
    -- Sum `hJr_bound r` over `r : Fin u` and combine the `≤ 2 u` disjoint blocks in `modENorm`.
    have hsum_tM : ∑ r : Fin u, (tMNorm (D2 (A r)) + tMNorm (D2 (B r))) ≤ 2 * tMNorm (D2 s') := by
      let blk : Fin u ⊕ Fin u → Finset ℕ :=
        Sum.elim (fun r ↦ (A r).image (2 * ·)) (fun r ↦ (B r).image (2 * ·))
      let active : Finset (Fin u ⊕ Fin u) := Finset.univ.filter fun i ↦ (blk i).Nonempty
      by_cases hact : active.Nonempty
      · let K := active.card
        let eqK : Fin K ≃ active := (Fintype.equivFinOfCardEq (by simp [K])).symm
        let E_K : Fin K → Finset ℕ := fun idx ↦ blk (eqK idx).val
        have hK_le : K ≤ 2 * u := by
          have hcard : active.card ≤ u + u := by simpa using Finset.card_le_univ active
          dsimp only [K]; omega
        have hEK_adm : IsModAdmissible E_K := by
          refine ⟨Finset.Nonempty.card_pos hact, fun idx ↦ (Finset.mem_filter.1
              (eqK idx).property).2,
            fun idx n hn ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
          · have h2u : 2 * u ≤ n := by
              cases h : (eqK idx).val with
              | inl r =>
                simp only [E_K, h, blk, Sum.elim_inl] at hn
                obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.1 hn
                have := (ha_ge r).trans (hJ_ge r m (hAJ r hmA))
                omega
              | inr r =>
                simp only [E_K, h, blk, Sum.elim_inr] at hn
                obtain ⟨m, hmB, rfl⟩ := Finset.mem_image.1 hn
                have := (ha_ge r).trans (hJ_ge r m (Finset.mem_sdiff.1 hmB).1)
                omega
            omega
          · have hne' : (eqK i₁).val ≠ (eqK i₂).val := fun h ↦ hne (eqK.injective (Subtype.ext h))
            dsimp only; rw [Finset.disjoint_left]; intro n h1 h2
            cases h₁ : (eqK i₁).val <;> cases h₂ : (eqK i₂).val <;>
              simp only [E_K, h₁, h₂, blk, Sum.elim_inl, Sum.elim_inr] at h1 h2
            · rename_i r₁ r₂
              obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.1 h2
              have hmEq : m₁ = m₂ := by omega
              subst hmEq
              have hrne : r₁ ≠ r₂ := fun h ↦ hne' (by rw [h₁, h₂, h])
              exact Finset.disjoint_left.1 (hJ_disj hrne) (hAJ r₁ hm₁) (hAJ r₂ hm₂)
            · rename_i r₁ r₂
              obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.1 h2
              have hmEq : m₁ = m₂ := by omega
              subst hmEq
              by_cases hr : r₁ = r₂
              · subst hr; exact (Finset.mem_sdiff.1 hm₂).2 hm₁
              · exact Finset.disjoint_left.1 (hJ_disj hr) (hAJ r₁ hm₁) (Finset.mem_sdiff.1 hm₂).1
            · rename_i r₁ r₂
              obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.1 h2
              have hmEq : m₁ = m₂ := by omega
              subst hmEq
              by_cases hr : r₁ = r₂
              · subst hr; exact (Finset.mem_sdiff.1 hm₁).2 hm₂
              · exact Finset.disjoint_left.1 (hJ_disj hr) (Finset.mem_sdiff.1 hm₁).1 (hAJ r₂ hm₂)
            · rename_i r₁ r₂
              obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.1 h1
              obtain ⟨m₂, hm₂, hEq⟩ := Finset.mem_image.1 h2
              have hmEq : m₁ = m₂ := by omega
              subst hmEq
              have hrne : r₁ ≠ r₂ := fun h ↦ hne' (by rw [h₁, h₂, h])
              exact Finset.disjoint_left.1 (hJ_disj hrne)
                (Finset.mem_sdiff.1 hm₁).1 (Finset.mem_sdiff.1 hm₂).1
        have hrestr (S0 : Finset ℕ) (hS0 : S0 ⊆ s') :
            Tsirelson.restrict (S0.image (2 * ·)) (D2 s') = D2 S0 := by
          ext n; simp only [restrict_apply, Finset.mem_image, D2]
          by_cases h1 : ∃ x ∈ S0, 2 * x = n
          · obtain ⟨m, hmS0, rfl⟩ := h1
            have hd : 2 ∣ 2 * m := ⟨m, rfl⟩
            have hq : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by decide : 0 < 2)
            rw [ite_eq_left ⟨m, hmS0, rfl⟩, ite_eq_left ⟨hd, hq.symm ▸ hS0 hmS0⟩,
              ite_eq_left ⟨hd, hq.symm ▸ hmS0⟩]
          · rw [ite_eq_right h1, ite_eq_right (fun ⟨⟨q, hq⟩, hqS0⟩ ↦ h1 ⟨q, by
              rwa [hq, Nat.mul_div_cancel_left q (by decide : 0 < 2)] at hqS0, hq.symm⟩)]
        have hENN : (1 / 2 : ℝ≥0∞) *
              (∑ r : Fin u, modENorm (D2 (A r)) + ∑ r : Fin u, modENorm (D2 (B r))) ≤
            modENorm (D2 s') := by
          have hsum_eq : ∑ r : Fin u, modENorm (D2 (A r)) + ∑ r : Fin u, modENorm (D2 (B r)) =
              ∑ idx : Fin K, modENorm (Tsirelson.restrict (E_K idx) (D2 s')) := by
            have h1 : ∑ r : Fin u, modENorm (D2 (A r)) + ∑ r : Fin u, modENorm (D2 (B r)) =
                ∑ i : Fin u ⊕ Fin u, modENorm (Tsirelson.restrict (blk i) (D2 s')) := by
              rw [Fintype.sum_sum_type]
              congr 1
              · exact Finset.sum_congr rfl fun r _ ↦ by
                  simp [blk, hrestr (A r) ((hAJ r).trans (hJ_sub r))]
              · exact Finset.sum_congr rfl fun r _ ↦ by
                  simp [blk, hrestr (B r) (Finset.sdiff_subset.trans (hJ_sub r))]
            rw [h1]
            have h2 : ∑ i : Fin u ⊕ Fin u, modENorm (Tsirelson.restrict (blk i) (D2 s')) =
                ∑ i ∈ active, modENorm (Tsirelson.restrict (blk i) (D2 s')) := by
              symm; refine Finset.sum_subset (Finset.subset_univ active) fun i _ hnot ↦ ?_
              have he : blk i = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun hne ↦
                hnot (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
              have hz : Tsirelson.restrict (blk i) (D2 s') = 0 := by
                ext n; simp [he, restrict_apply]
              rw [hz, modENorm_zero]
            rw [h2, ← Finset.sum_coe_sort active, ← Equiv.sum_comp eqK]
          rw [hsum_eq, modENorm_eq]
          exact le_max_of_le_right <| le_iSup_of_le K <| le_iSup_of_le E_K <|
            le_iSup_of_le hEK_adm le_rfl
        have hto := ENNReal.toReal_mono (hD2_fin s').ne hENN
        rw [ENNReal.toReal_mul, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
          ENNReal.toReal_add (ENNReal.sum_lt_top.2 fun r _ ↦ hD2_fin (A r)).ne
            (ENNReal.sum_lt_top.2 fun r _ ↦ hD2_fin (B r)).ne,
          ENNReal.toReal_sum (fun r _ ↦ (hD2_fin (A r)).ne),
          ENNReal.toReal_sum (fun r _ ↦ (hD2_fin (B r)).ne)] at hto
        rw [Finset.sum_add_distrib]
        change ∑ r : Fin u, (modENorm (D2 (A r))).toReal +
          ∑ r : Fin u, (modENorm (D2 (B r))).toReal ≤ 2 * (modENorm (D2 s')).toReal
        linarith
      · have hzero (r : Fin u) : tMNorm (D2 (A r)) = 0 ∧ tMNorm (D2 (B r)) = 0 := by
          have hA0 : A r = ∅ := by
            by_contra hne
            have hmem : Sum.inl r ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.ne_empty_iff_nonempty.1 hne).image _⟩
            exact hact ⟨Sum.inl r, hmem⟩
          have hB0 : B r = ∅ := by
            by_contra hne
            have hmem : Sum.inr r ∈ active := Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.ne_empty_iff_nonempty.1 hne).image _⟩
            exact hact ⟨Sum.inr r, hmem⟩
          have hzA : D2 (A r) = 0 := by ext n; simp [D2, hA0]
          have hzB : D2 (B r) = 0 := by ext n; simp [D2, hB0]
          simp [hzA, hzB]
        simp_rw [fun r ↦ (hzero r).1, fun r ↦ (hzero r).2, add_zero, Finset.sum_const_zero]
        exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    calc ∑ m ∈ s', (∑ j ∈ U, F j * x m j) * c m
        = ∑ r : Fin u, ∑ m ∈ J r, (∑ j ∈ U, F j * x m j) * c m := hsplit_s'
      _ ≤ ∑ r : Fin u, 2 * (M + 1) * (tMNorm (D2 (A r)) + tMNorm (D2 (B r))) :=
          Finset.sum_le_sum fun r _ ↦ hJr_bound r
      _ = 2 * (M + 1) * ∑ r : Fin u, (tMNorm (D2 (A r)) + tMNorm (D2 (B r))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (M + 1) * (2 * tMNorm (D2 s')) :=
          mul_le_mul_of_nonneg_left hsum_tM (by linarith)
      _ = 4 * (M + 1) * tMNorm (D2 s') := by ring

/-- **Left-Supported Matrix Theorem**: if `s ⊆ [1, ∞)` is finite, each `x m` (`m ∈ s`) is
nonnegative, supported in `[1, m]`, has `tENorm (x m) ≤ 1`, and `∑_{m ∈ s} x m j ≤ M`, then
`tENorm (∑_{m ∈ s} c m • x m) ≤ 72 * (M + 1) * tENorm (restrict s c)`. -/
theorem left_supported_matrix_bound {s : Finset ℕ} (hs : ∀ m ∈ s, 1 ≤ m)
    {x : ℕ → ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hx_nonneg : ∀ m ∈ s, ∀ j, 0 ≤ x m j)
    (hx_supp : ∀ m ∈ s, ∀ j, x m j ≠ 0 → 1 ≤ j ∧ j ≤ m)
    (hx_norm : ∀ m ∈ s, tENorm (x m) ≤ 1)
    (hcol : ∀ j, ∑ m ∈ s, x m j ≤ M)
    {c : ℕ → ℝ} (hc : ∀ m, 0 ≤ c m) :
    tENorm (fun j ↦ ∑ m ∈ s, c m * x m j) ≤
      ENNReal.ofReal (72 * (M + 1)) * tENorm (Tsirelson.restrict s c) := by
  classical
  let y : ℕ → ℝ := fun j ↦ ∑ m ∈ s, c m * x m j
  have hy0 : y 0 = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have hxz : x m 0 = 0 := by by_contra hne; have := (hx_supp m hm 0 hne).1; omega
    rw [hxz, mul_zero]
  have hy_nonneg : ∀ j, 0 ≤ y j := fun j ↦
    Finset.sum_nonneg fun m hm ↦ mul_nonneg (hc m) (hx_nonneg m hm j)
  let cs := Tsirelson.restrict s c
  have hcs0 : cs 0 = 0 := by
    simp only [cs, restrict_apply]; split_ifs with h0
    · have := hs 0 h0; omega
    · rfl
  have hcs_nonneg : ∀ m, 0 ≤ cs m := fun m ↦ by
    simp only [cs, restrict_apply]; split_ifs <;> [exact hc m; exact le_rfl]
  let D2s : ℕ → ℝ := fun n ↦ if 2 ∣ n ∧ n / 2 ∈ s then c (n / 2) else 0
  have hD2_eq : D2s = fun n ↦ if 2 ∣ n then cs (n / 2) else 0 := by
    ext n; simp only [D2s, cs, restrict_apply]
    by_cases h1 : 2 ∣ n <;> by_cases h2 : n / 2 ∈ s <;> simp [h1, h2]
  have hD2_le : modENorm D2s ≤ 18 * tENorm cs := by
    calc modENorm D2s ≤ 6 * tENorm D2s := modENorm_le_six_mul_tENorm D2s
      _ = 6 * tENorm (fun n ↦ if 2 ∣ n then cs (n / 2) else 0) := by rw [hD2_eq]
      _ ≤ 6 * (3 * tENorm cs) := mul_le_mul_right (tENorm_dilation_two_le hcs0 hcs_nonneg) _
      _ = 18 * tENorm cs := by rw [← mul_assoc]; norm_num
  have hD2_fin : modENorm D2s < ⊤ :=
    lt_of_le_of_lt hD2_le (ENNReal.mul_lt_top (by simp) (tENorm_restrict_lt_top s c))
  rw [tENorm_eq_iSup_kPlus hy0 hy_nonneg]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  obtain ⟨d, hfd⟩ := hf
  have hbound :=
    left_supported_matrix_kPlus hM hx_nonneg hx_supp hx_norm hcol hc hfd s Subset.rfl
  have hswap : ∑ j ∈ S, f j * y j = ∑ m ∈ s, (∑ j ∈ S, f j * x m j) * c m := by
    simp_rw [y, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap]
  calc ENNReal.ofReal (∑ m ∈ s, (∑ j ∈ S, f j * x m j) * c m)
      ≤ ENNReal.ofReal (4 * (M + 1) * tMNorm D2s) := ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal (4 * (M + 1)) * modENorm D2s := by
        rw [ENNReal.ofReal_mul (by linarith), tMNorm_def, ENNReal.ofReal_toReal hD2_fin.ne]
    _ ≤ ENNReal.ofReal (4 * (M + 1)) * (18 * tENorm cs) := mul_le_mul_right hD2_le _
    _ = ENNReal.ofReal (72 * (M + 1)) * tENorm cs := by
        rw [← mul_assoc, show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
          ← ENNReal.ofReal_mul (by linarith)]
        congr 2; ring

end Tsirelson
