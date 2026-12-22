module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonOrdering

/-!
# BCLT Lower Bound for `T^{(2)}` via `MPlus` Max-Partition and Right-Supported Master Lemma

Establishes the lower bound in the Bourgain–Casazza–Lindenstrauss–Tzafriri theorem (Theorem 3.1)
for every normalized unconditional Schauder basis `u` of `TsirelsonConvexified 𝕜 2`:
1. `MPlus.restrict`: heredity of `MPlus` under restriction to finite sets.
2. `sum_modENorm_le_two_mul_modENorm_sum`: the `MPlus` max-partition lemma for overlapping
   nonnegative sequences supported in `[R, ∞)`.
3. `tENorm_le_modENorm_sum_of_right_supported`: the right-supported master inequality.
4. `bclt_two_lower_bound`: `‖∑ n ∈ A, a n • e_{π n}‖ ^ 2 ≤ C * ‖∑ n ∈ A, a n • u n‖ ^ 2` along
   `π = permEquiv u hu`.
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-- Subadditivity of `tENorm` on real sequences. -/
theorem tENorm_add_le (x y : ℕ → ℝ) : tENorm (x + y) ≤ tENorm x + tENorm y :=
  convexENorm_add_le (p := 1) x y

/-- Heredity of `MPlus`: restricting to any finite set `A` with nonempty intersection preserves
`MPlus`. -/
theorem MPlus.restrict {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S)
    {A : Finset ℕ} (hA : (S ∩ A).Nonempty) :
    MPlus (Tsirelson.restrict A f) (S ∩ A) := by
  induction hf with
  | single p hp =>
    obtain ⟨n, hn⟩ := hA
    have hnp : n = p := Finset.mem_singleton.1 (Finset.mem_inter.1 hn).1
    have hpA : p ∈ A := hnp ▸ (Finset.mem_inter.1 hn).2
    have hEqS : ({p} : Finset ℕ) ∩ A = {p} := by ext m; simp [hpA]
    have hEqF : Tsirelson.restrict A (fun n ↦ if n = p then (1 : ℝ) else 0) =
        fun n ↦ if n = p then 1 else 0 := by
      ext m; simp only [restrict_apply]; split_ifs <;> simp_all
    rw [hEqS, hEqF]; exact MPlus.single p hp
  | @avg k f S hS hfm ih =>
    classical
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (S i ∩ A).Nonempty
    have hI_nonempty : I.Nonempty := by
      obtain ⟨n, hn⟩ := hA
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hn
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h1
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hi, h2⟩⟩⟩⟩
    let k' := I.card
    let e : Fin k' ↪o Fin k := I.orderEmbOfFin rfl
    let S' : Fin k' → Finset ℕ := fun j ↦ S (e j) ∩ A
    let f' : Fin k' → ℕ → ℝ := fun j ↦ Tsirelson.restrict A (f (e j))
    have hk'1 : 1 ≤ k' := Finset.Nonempty.card_pos hI_nonempty
    have hk'le : k' ≤ k := by simpa [k'] using Finset.card_le_univ I
    have he_mem (j : Fin k') : e j ∈ I := Finset.orderEmbOfFin_mem I rfl j
    have hS' : IsModAdmissible S' := by
      refine ⟨hk'1, fun j ↦ (Finset.mem_filter.1 (he_mem j)).2,
        fun j n hn ↦ hk'le.trans (hS.2.2.1 (e j) n (Finset.mem_inter.1 hn).1),
        fun j₁ j₂ hjne ↦ ?_⟩
      exact (hS.2.2.2 (e.injective.ne hjne)).mono Finset.inter_subset_left Finset.inter_subset_left
    have hf' (j : Fin k') : MPlus (f' j) (S' j) :=
      ih (e j) (Finset.mem_filter.1 (he_mem j)).2
    have hEqS : Finset.univ.biUnion S ∩ A = Finset.univ.biUnion S' := by
      ext n; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, S']
      constructor
      · rintro ⟨⟨i, hi⟩, hnA⟩
        have hiI : i ∈ I :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hi, hnA⟩⟩⟩
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiI
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, hi, hnA⟩
      · rintro ⟨j, h1, h2⟩; exact ⟨⟨e j, h1⟩, h2⟩
    have hEqF : Tsirelson.restrict A (fun n ↦ (1 / 2 : ℝ) * ∑ i : Fin k, f i n) =
        fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin k', f' j n := by
      ext n
      simp only [restrict_apply, f']
      split_ifs with hnA
      · congr 1
        have hsumI : ∑ i : Fin k, f i n = ∑ i ∈ I, f i n := by
          symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
          apply (hfm i).eq_zero_of_not_mem
          intro hin
          exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_inter.2 ⟨hin, hnA⟩⟩⟩)
        have hImg : Finset.univ.image e = I := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ he_mem j, fun hi ↦ by
            have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
            exact this⟩
        rw [hsumI, ← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
      · simp
    rw [hEqS, hEqF]; exact MPlus.avg hS' hf'

/-- **`MPlus` Max-Partition Lemma**: for `R ≥ 1` and ANY (possibly overlapping) nonnegative
sequences `w : Fin R → ℕ → ℝ` supported in `[R, ∞)`,
`∑ r, modENorm (w r) ≤ 2 * modENorm (∑ r, w r)`. -/
theorem sum_modENorm_le_two_mul_modENorm_sum {R : ℕ} (hR : 1 ≤ R)
    {w : Fin R → ℕ → ℝ} (hw : ∀ r j, 0 ≤ w r j) (hsupp : ∀ r j, j < R → w r j = 0) :
    ∑ r : Fin R, modENorm (w r) ≤ 2 * modENorm (fun j ↦ ∑ r : Fin R, w r j) := by
  classical
  have hw0 (r : Fin R) : w r 0 = 0 := hsupp r 0 (by omega)
  have hfixed : ∀ (f : Fin R → ℕ → ℝ) (S : Fin R → Finset ℕ), (∀ r, MPlus (f r) (S r)) →
      ∑ r : Fin R, ENNReal.ofReal (∑ j ∈ S r, f r j * w r j) ≤
        2 * modENorm (fun j ↦ ∑ r : Fin R, w r j) := by
    intro f S hf
    let A : Finset ℕ := (Finset.univ.biUnion S).filter (R ≤ ·)
    let I : Finset (Fin R) := Finset.univ.filter fun r ↦ (S r ∩ A).Nonempty
    have hterm_zero : ∀ r : Fin R, r ∉ I → ∑ j ∈ S r, f r j * w r j = 0 := fun r hr ↦
      Finset.sum_eq_zero fun j hj ↦ by
        by_cases hge : R ≤ j
        · exfalso
          exact hr (Finset.mem_filter.2 ⟨Finset.mem_univ r, ⟨j, Finset.mem_inter.2 ⟨hj,
            Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hj⟩, hge⟩⟩⟩⟩)
        · rw [hsupp r j (not_le.1 hge), mul_zero]
    have hterm_eq : ∀ r ∈ I, ∑ j ∈ S r, f r j * w r j =
        ∑ j ∈ S r ∩ A, Tsirelson.restrict A (f r) j * w r j := fun r _ ↦ by
      calc ∑ j ∈ S r, f r j * w r j
          = ∑ j ∈ S r ∩ A, f r j * w r j := by
            symm; refine Finset.sum_subset Finset.inter_subset_left fun j hjS hnot ↦ ?_
            have hlt : j < R := by
              by_contra hge; push Not at hge
              exact hnot (Finset.mem_inter.2 ⟨hjS,
                Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨r, Finset.mem_univ r, hjS⟩, hge⟩⟩)
            rw [hsupp r j hlt, mul_zero]
        _ = ∑ j ∈ S r ∩ A, Tsirelson.restrict A (f r) j * w r j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [restrict_apply, (Finset.mem_inter.1 hj).2]
    let f' (r : Fin R) : ℕ → ℝ := Tsirelson.restrict A (f r)
    let S' (r : Fin R) : Finset ℕ := S r ∩ A
    let U : Finset ℕ := I.biUnion S'
    by_cases hU : U.Nonempty
    · have hI_ne (j : ℕ) (hj : j ∈ U) : (I.filter fun r ↦ j ∈ S' r).Nonempty := by
        obtain ⟨r, hr, hjr⟩ := Finset.mem_biUnion.1 hj
        exact ⟨r, Finset.mem_filter.2 ⟨hr, hjr⟩⟩
      let pick : ∀ j ∈ U, Fin R := fun j hj ↦
        ((I.filter fun r ↦ j ∈ S' r).exists_max_image (fun r ↦ f' r j) (hI_ne j hj)).choose
      have hpick_spec (j : ℕ) (hj : j ∈ U) :
          pick j hj ∈ I.filter (fun r ↦ j ∈ S' r) ∧
          ∀ r ∈ I.filter (fun r ↦ j ∈ S' r), f' r j ≤ f' (pick j hj) j :=
        ((I.filter fun r ↦ j ∈ S' r).exists_max_image (fun r ↦ f' r j) (hI_ne j hj)).choose_spec
      let E (r : Fin R) : Finset ℕ := U.filter fun j ↦ ∃ hj : j ∈ U, pick j hj = r
      let I' : Finset (Fin R) := I.filter fun r ↦ (E r).Nonempty
      have hI'_ne : I'.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hU
        let r₀ := pick j₀ hj₀
        have hr₀I : r₀ ∈ I := (Finset.mem_filter.1 (hpick_spec j₀ hj₀).1).1
        exact ⟨r₀, Finset.mem_filter.2 ⟨hr₀I, ⟨j₀, Finset.mem_filter.2 ⟨hj₀, hj₀, rfl⟩⟩⟩⟩
      let k := I'.card
      let eqv : Fin k ≃ I' := (Fintype.equivFinOfCardEq (by simp [k])).symm
      let E' : Fin k → Finset ℕ := fun i ↦ E (eqv i).val
      let g' : Fin k → ℕ → ℝ := fun i ↦ Tsirelson.restrict (E' i) (f' (eqv i).val)
      have hk_le_R : k ≤ R := by simpa [k] using Finset.card_le_univ I'
      have hE'_sub (i : Fin k) : E' i ⊆ S' (eqv i).val := fun j hj ↦ by
        obtain ⟨hjU, hjU', hpeq⟩ := Finset.mem_filter.1 hj
        have := (Finset.mem_filter.1 (hpick_spec j hjU').1).2
        rwa [hpeq] at this
      have hE'_adm : IsModAdmissible E' := by
        refine ⟨Finset.Nonempty.card_pos hI'_ne, fun i ↦ (Finset.mem_filter.1 (eqv i).property).2,
          fun i j hj ↦ hk_le_R.trans (Finset.mem_filter.1 (Finset.mem_inter.1 (hE'_sub i hj)).2).2,
          fun i₁ i₂ hine ↦ ?_⟩
        dsimp only; rw [Finset.disjoint_left]; intro j h1 h2
        obtain ⟨_, hjU1, hp1⟩ := Finset.mem_filter.1 h1
        obtain ⟨_, hjU2, hp2⟩ := Finset.mem_filter.1 h2
        exact hine (eqv.injective (Subtype.ext (hp1.symm.trans hp2)))
      have hg'_M (i : Fin k) : MPlus (g' i) (E' i) := by
        have hM : MPlus (f' (eqv i).val) (S' (eqv i).val) :=
          (hf (eqv i).val).restrict (Finset.mem_filter.1 (Finset.mem_filter.1 (eqv i).property).1).2
        have hEq : S' (eqv i).val ∩ E' i = E' i := Finset.inter_eq_right.2 (hE'_sub i)
        have hne : (S' (eqv i).val ∩ E' i).Nonempty := by
          rw [hEq]; exact (Finset.mem_filter.1 (eqv i).property).2
        have hres := hM.restrict hne
        rw [hEq] at hres
        exact hres
      let F : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * ∑ i : Fin k, g' i j
      have hFM : MPlus F (Finset.univ.biUnion E') := MPlus.avg hE'_adm hg'_M
      have hU_eq : Finset.univ.biUnion E' = U := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E', E, Finset.mem_filter]
        constructor
        · rintro ⟨_, hjU, _, _⟩; exact hjU
        · intro hjU
          let r₀ := pick j hjU
          have hr₀I : r₀ ∈ I := (Finset.mem_filter.1 (hpick_spec j hjU).1).1
          have hr₀I' : r₀ ∈ I' :=
            Finset.mem_filter.2 ⟨hr₀I, ⟨j, Finset.mem_filter.2 ⟨hjU, hjU, rfl⟩⟩⟩
          exact ⟨eqv.symm ⟨r₀, hr₀I'⟩, hjU, hjU, by simp [r₀]⟩
      have hF_dom : ∀ r ∈ I, ∀ j ∈ S' r, f' r j ≤ 2 * F j := by
        intro r hr j hjS'
        have hjU : j ∈ U := Finset.mem_biUnion.2 ⟨r, hr, hjS'⟩
        let r₀ := pick j hjU
        have hr₀I : r₀ ∈ I := (Finset.mem_filter.1 (hpick_spec j hjU).1).1
        have hr₀I' : r₀ ∈ I' :=
          Finset.mem_filter.2 ⟨hr₀I, ⟨j, Finset.mem_filter.2 ⟨hjU, hjU, rfl⟩⟩⟩
        let i₀ : Fin k := eqv.symm ⟨r₀, hr₀I'⟩
        have hmemE : j ∈ E' i₀ := Finset.mem_filter.2 ⟨hjU, hjU, by simp [i₀, r₀]⟩
        have hFj : F j = (1 / 2 : ℝ) * f' r₀ j := by
          dsimp only [F]
          rw [Finset.sum_eq_single i₀]
          · simp [g', restrict_apply, hmemE, i₀, r₀]
          · intro i _ hne
            have hnot : j ∉ E' i := Finset.disjoint_left.1 (hE'_adm.2.2.2 hne.symm) hmemE
            simp [g', restrict_apply, hnot]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hmax := (hpick_spec j hjU).2 r (Finset.mem_filter.2 ⟨hr, hjS'⟩)
        linarith
      have hreal : ∑ r : Fin R, ∑ j ∈ S r, f r j * w r j ≤
          2 * ∑ j ∈ U, F j * (∑ r : Fin R, w r j) := by
        calc ∑ r : Fin R, ∑ j ∈ S r, f r j * w r j
            = ∑ r ∈ I, ∑ j ∈ S' r, f' r j * w r j := by
              rw [← Finset.sum_subset (Finset.subset_univ I) (fun r _ hr ↦ hterm_zero r hr)]
              exact Finset.sum_congr rfl fun r hr ↦ hterm_eq r hr
          _ ≤ ∑ r ∈ I, ∑ j ∈ S' r, (2 * F j) * w r j :=
              Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum fun j hj ↦
                mul_le_mul_of_nonneg_right (hF_dom r hr j hj) (hw r j)
          _ ≤ ∑ r ∈ I, ∑ j ∈ U, (2 * F j) * w r j :=
              Finset.sum_le_sum fun r hr ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_biUnion_of_mem S' hr) fun j _ _ ↦
                  mul_nonneg (mul_nonneg (by norm_num) (hFM.nonneg j)) (hw r j)
          _ = ∑ j ∈ U, (2 * F j) * (∑ r ∈ I, w r j) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum I _ _).symm
          _ ≤ ∑ j ∈ U, (2 * F j) * (∑ r : Fin R, w r j) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
                  fun r _ _ ↦ hw r j) (mul_nonneg (by norm_num) (hFM.nonneg j))
          _ = 2 * ∑ j ∈ U, F j * (∑ r : Fin R, w r j) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc ∑ r : Fin R, ENNReal.ofReal (∑ j ∈ S r, f r j * w r j)
          = ENNReal.ofReal (∑ r : Fin R, ∑ j ∈ S r, f r j * w r j) :=
            (ENNReal.ofReal_sum_of_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg ((hf r).nonneg j) (hw r j)).symm
        _ ≤ ENNReal.ofReal (2 * ∑ j ∈ U, F j * (∑ r : Fin R, w r j)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = 2 * ∑ j ∈ Finset.univ.biUnion E', ENNReal.ofReal (F j) * ‖∑ r : Fin R, w r j‖ₑ := by
            rw [hU_eq, ENNReal.ofReal_mul (by norm_num),
              show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
              ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hFM.nonneg j)
                (Finset.sum_nonneg fun r _ ↦ hw r j)]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [ENNReal.ofReal_mul (hFM.nonneg j), ← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ hw r j)]
        _ ≤ 2 * modENorm (fun j ↦ ∑ r : Fin R, w r j) :=
            mul_le_mul_right (hFM.sum_le_modENorm _) _
    · have hzero : ∀ r : Fin R, ∑ j ∈ S r, f r j * w r j = 0 := fun r ↦ by
        by_cases hr : r ∈ I
        · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hr).2
          exact absurd ⟨j, Finset.mem_biUnion.2 ⟨r, hr, hj⟩⟩ hU
        · exact hterm_zero r hr
      simp [hzero]
  have hlift : ∀ (s : Finset (Fin R)),
      ∑ r ∈ s, modENorm (w r) ≤
        ⨆ (f : Fin R → ℕ → ℝ) (S : Fin R → Finset ℕ) (_ : ∀ r, MPlus (f r) (S r)),
          ∑ r ∈ s, ENNReal.ofReal (∑ j ∈ S r, f r j * w r j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact bot_le
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, modENorm_eq_iSup_mPlus (hw0 a) (hw a)]
      refine (add_le_add le_rfl ih).trans ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun fa ↦ ?_
      rw [ENNReal.iSup_add]; refine iSup_le fun Sa ↦ ?_
      by_cases hfa : MPlus fa Sa
      · simp only [iSup_pos hfa]
        rw [ENNReal.add_iSup]; refine iSup_le fun f ↦ ?_
        rw [ENNReal.add_iSup]; refine iSup_le fun S ↦ ?_
        by_cases hf : ∀ r, MPlus (f r) (S r)
        · simp only [iSup_pos hf]
          let f' : Fin R → ℕ → ℝ := fun r ↦ if r = a then fa else f r
          let S' : Fin R → Finset ℕ := fun r ↦ if r = a then Sa else S r
          have hf' : ∀ r, MPlus (f' r) (S' r) := fun r ↦ by
            dsimp only [f', S']; split_ifs <;> [exact hfa; exact hf r]
          refine le_iSup_of_le f' <| le_iSup_of_le S' <| le_iSup_of_le hf' ?_
          rw [Finset.sum_insert ha]
          refine le_of_eq (congrArg₂ (· + ·) (by simp [f', S'])
            (Finset.sum_congr rfl fun r hr ↦ ?_))
          have hne : r ≠ a := fun h ↦ ha (h ▸ hr)
          simp [f', S', hne]
        · simp only [iSup_neg hf, bot_eq_zero, add_zero]
          let f' : Fin R → ℕ → ℝ := fun r ↦ if r = a then fa else fun j ↦ if j = 1 then 1 else 0
          let S' : Fin R → Finset ℕ := fun r ↦ if r = a then Sa else {1}
          have hf' : ∀ r, MPlus (f' r) (S' r) := fun r ↦ by
            dsimp only [f', S']; split_ifs <;> [exact hfa; exact MPlus.single 1 le_rfl]
          refine le_iSup_of_le f' <| le_iSup_of_le S' <| le_iSup_of_le hf' ?_
          rw [Finset.sum_insert ha]
          simp [f', S']
      · simp only [iSup_neg hfa, bot_eq_zero, zero_add]
        refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦
          le_iSup_of_le f <| le_iSup_of_le S <| le_iSup_of_le hf ?_
        rw [Finset.sum_insert ha]
        exact le_add_self
  exact (hlift Finset.univ).trans (iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ hfixed f S hf)

private lemma modENorm_mul_nonneg {a : ℝ} (ha : 0 ≤ a) {v : ℕ → ℝ} (hv0 : v 0 = 0)
    (hv : ∀ j, 0 ≤ v j) :
    ENNReal.ofReal a * modENorm v ≤ modENorm (fun j ↦ a * v j) := by
  rw [modENorm_eq_iSup_mPlus hv0 hv,
    modENorm_eq_iSup_mPlus (by simp [hv0]) (fun j ↦ mul_nonneg ha (hv j))]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  refine le_iSup_of_le f <| le_iSup_of_le S <| le_iSup_of_le hf ?_
  rw [← ENNReal.ofReal_mul ha, Finset.mul_sum]
  exact le_of_eq (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun j _ ↦ by ring))

/-- **Right-Supported Lower Bound Master Lemma**: if `s ⊆ [1, ∞)` is finite and each `v k`
(`k ∈ s`) is nonnegative, supported in `[k, ∞)`, and has `1 ≤ modENorm (v k)`, then for any
nonnegative `c`, `tENorm (restrict s c) ≤ modENorm (∑ k ∈ s, c k • v k)`. -/
theorem tENorm_le_modENorm_sum_of_right_supported {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k)
    {v : ℕ → ℕ → ℝ} (hv_nn : ∀ k ∈ s, ∀ j, 0 ≤ v k j)
    (hv_supp : ∀ k ∈ s, ∀ j, j < k → v k j = 0)
    (hv_norm : ∀ k ∈ s, 1 ≤ modENorm (v k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) :
    tENorm (Tsirelson.restrict s c) ≤ modENorm (fun j ↦ ∑ k ∈ s, c k * v k j) := by
  classical
  have hcs0 : Tsirelson.restrict s c 0 = 0 := by
    simp only [restrict_apply]; split_ifs with h0
    · have := hs 0 h0; omega
    · rfl
  have hcs_nn : ∀ k, 0 ≤ Tsirelson.restrict s c k := fun k ↦ by
    simp only [restrict_apply]; split_ifs <;> [exact hc k; exact le_rfl]
  have hind : ∀ {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ}, KPlusD d f S →
      ENNReal.ofReal (∑ k ∈ S, f k * Tsirelson.restrict s c k) ≤
        modENorm (fun j ↦ ∑ k ∈ S ∩ s, c k * v k j) := by
    intro d f S hfd
    induction hfd with
    | single d p hp =>
      by_cases hps : p ∈ s
      · have hEqS : ({p} : Finset ℕ) ∩ s = {p} := by ext k; simp [hps]
        rw [hEqS]
        simp only [Finset.sum_singleton, ↓reduceIte, one_mul, restrict_apply, hps]
        have hv0 : v p 0 = 0 := hv_supp p hps 0 (by omega)
        calc ENNReal.ofReal (c p) = ENNReal.ofReal (c p) * 1 := (mul_one _).symm
          _ ≤ ENNReal.ofReal (c p) * modENorm (v p) := mul_le_mul_right (hv_norm p hps) _
          _ ≤ modENorm (fun j ↦ c p * v p j) := modENorm_mul_nonneg (hc p) hv0 (hv_nn p hps)
      · simp [restrict_apply, hps]
    | @avg d R f S hS hfm ih =>
      let w (r : Fin R) (j : ℕ) : ℝ := ∑ k ∈ S r ∩ s, c k * v k j
      have hw_nn (r : Fin R) (j : ℕ) : 0 ≤ w r j :=
        Finset.sum_nonneg fun k hk ↦ mul_nonneg (hc k) (hv_nn k (Finset.mem_inter.1 hk).2 j)
      have hw_supp (r : Fin R) (j : ℕ) (hj : j < R) : w r j = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkR : R ≤ k := hS.le_of_mem r (Finset.mem_inter.1 hk).1
          rw [hv_supp k (Finset.mem_inter.1 hk).2 j (lt_of_lt_of_le hj hkR), mul_zero]
      have hdisj : Pairwise (Disjoint on S) := hS.isModAdmissible.2.2.2
      have hsum_w (j : ℕ) :
          ∑ r : Fin R, w r j = ∑ k ∈ Finset.univ.biUnion S ∩ s, c k * v k j := by
        have hEqU : Finset.univ.biUnion S ∩ s = Finset.univ.biUnion (fun r : Fin R ↦ S r ∩ s) := by
          ext k; simp
        rw [hEqU, Finset.sum_biUnion]
        intro r₁ _ r₂ _ hne
        exact (hdisj hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsum_f : ∑ k ∈ Finset.univ.biUnion S,
            ((1 / 2 : ℝ) * ∑ r : Fin R, f r k) * Tsirelson.restrict s c k =
          (1 / 2 : ℝ) * ∑ r : Fin R, ∑ k ∈ S r, f r k * Tsirelson.restrict s c k := by
        calc ∑ k ∈ Finset.univ.biUnion S,
                ((1 / 2 : ℝ) * ∑ r : Fin R, f r k) * Tsirelson.restrict s c k
            = (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.biUnion S,
                ∑ r : Fin R, f r k * Tsirelson.restrict s c k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [mul_assoc, Finset.sum_mul]
          _ = (1 / 2 : ℝ) * ∑ r : Fin R,
                ∑ k ∈ Finset.univ.biUnion S, f r k * Tsirelson.restrict s c k := by
              rw [Finset.sum_comm]
          _ = (1 / 2 : ℝ) * ∑ r : Fin R, ∑ k ∈ S r, f r k * Tsirelson.restrict s c k := by
              congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
              symm; refine Finset.sum_subset (Finset.subset_biUnion_of_mem S (Finset.mem_univ r))
                fun k _ hkSr ↦ by rw [(hfm r).mPlus.eq_zero_of_not_mem hkSr, zero_mul]
      rw [hsum_f, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun r _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg ((hfm r).mPlus.nonneg k) (hcs_nn k)]
      have hhalf2 : ENNReal.ofReal (1 / 2 : ℝ) * 2 = 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      calc ENNReal.ofReal (1 / 2 : ℝ) *
              ∑ r : Fin R, ENNReal.ofReal (∑ k ∈ S r, f r k * Tsirelson.restrict s c k)
          ≤ ENNReal.ofReal (1 / 2 : ℝ) * ∑ r : Fin R, modENorm (w r) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ ↦ ih r) _
        _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (2 * modENorm (fun j ↦ ∑ r : Fin R, w r j)) :=
            mul_le_mul_right (sum_modENorm_le_two_mul_modENorm_sum hS.one_le hw_nn hw_supp) _
        _ = (ENNReal.ofReal (1 / 2 : ℝ) * 2) * modENorm (fun j ↦ ∑ r : Fin R, w r j) := by
            rw [mul_assoc]
        _ = modENorm (fun j ↦ ∑ k ∈ Finset.univ.biUnion S ∩ s, c k * v k j) := by
            rw [hhalf2, one_mul]; congr 1; ext j; exact hsum_w j
  rw [tENorm_eq_iSup_kPlus hcs0 hcs_nn]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun ⟨d, hfd⟩ ↦ (hind hfd).trans ?_
  refine modENorm_mono fun j ↦ ?_
  have h1 : 0 ≤ ∑ k ∈ S ∩ s, c k * v k j :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hc k) (hv_nn k (Finset.mem_inter.1 hk).2 j)
  have h2 : 0 ≤ ∑ k ∈ s, c k * v k j :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hc k) (hv_nn k hk j)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun k hk _ ↦ mul_nonneg (hc k) (hv_nn k hk j)

private lemma tENorm_le_tENorm_dilate {L : ℕ} (hL : 1 ≤ L) {x : ℕ → ℝ}
    (hx0 : x 0 = 0) (hx : ∀ q, 0 ≤ x q) :
    tENorm x ≤ tENorm (fun j ↦ if L ∣ j then x (j / L) else 0) := by
  classical
  let y : ℕ → ℝ := fun j ↦ if L ∣ j then x (j / L) else 0
  rw [tENorm_eq_iSup_kPlus hx0 hx]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  let A : Finset ℕ := S.image (L * ·)
  have hA1 : ∀ n ∈ A, 1 ≤ n := fun n hn ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    have hq1 := hf.one_le_of_mem hq
    exact Nat.mul_le_mul hL hq1
  have hφ_mono : ∀ a ∈ A, ∀ b ∈ A, a < b → a / L < b / L := fun a ha b hb hab ↦ by
    obtain ⟨qa, _, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨qb, _, rfl⟩ := Finset.mem_image.1 hb
    rw [Nat.mul_div_cancel_left qa (by omega), Nat.mul_div_cancel_left qb (by omega)]
    exact (Nat.mul_lt_mul_left (by omega : 0 < L)).1 hab
  have hφ_pos : ∀ n ∈ A, 1 ≤ n / L := fun n hn ↦ by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
    rw [Nat.mul_div_cancel_left q (by omega)]
    exact hf.one_le_of_mem hq
  have hφ_le : ∀ n ∈ A, n / L ≤ n := fun n _ ↦ Nat.div_le_self n L
  have hy_nn : ∀ n ∈ A, 0 ≤ y n := fun n _ ↦ by
    simp only [y]; split_ifs <;> [exact hx _; exact le_rfl]
  have hshift := tENorm_left_shift_le hA1 hφ_mono hφ_pos hφ_le hy_nn
  have hEq : (fun m ↦ ∑ n ∈ A, if m = n / L then y n else 0) = Tsirelson.restrict S x := by
    ext m
    simp only [restrict_apply]
    by_cases hm : m ∈ S
    · simp only [hm, ↓reduceIte]
      have hLm : L * m ∈ A := Finset.mem_image.2 ⟨m, hm, rfl⟩
      rw [Finset.sum_eq_single (L * m)]
      · simp [y, Nat.mul_div_cancel_left m (by omega : 0 < L)]
      · intro n hn hne
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hn
        rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
        have hqm : m ≠ q := fun h ↦ hne (h ▸ rfl)
        simp [hqm]
      · intro h; exact absurd hLm h
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hn
      rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
      have hmq : m ≠ q := fun h ↦ hm (h ▸ hq)
      simp [hmq]
  rw [hEq] at hshift
  calc ENNReal.ofReal (∑ q ∈ S, f q * x q)
      = ∑ q ∈ S, ENNReal.ofReal (f q) * ‖Tsirelson.restrict S x q‖ₑ := by
        rw [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ mul_nonneg (hf.nonneg q) (hx q)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [ENNReal.ofReal_mul (hf.nonneg q), ← ofReal_norm, Real.norm_eq_abs]
        simp [restrict_apply, hq, abs_of_nonneg (hx q)]
    _ ≤ tENorm (Tsirelson.restrict S x) := hf.sum_le_tENorm _
    _ ≤ tENorm (Tsirelson.restrict A y) := hshift
    _ ≤ tENorm y := tENorm_mono fun n ↦ by simp only [restrict_apply]; split_ifs <;> simp

private lemma sq_le_two_pow_sub_one {B : ℕ} (hB : 5 ≤ B) : B * B ≤ 2 ^ B - 1 := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 * k + 1 ≤ k * k := by nlinarith
    have hstep : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

section LowerBound

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Squared norm of a finite linear combination of permuted canonical basis vectors of
`TsirelsonConvexified 𝕜 2` expressed via `tNorm`. -/
theorem norm_sq_basisVec_perm_eq_tNorm
    (π : ℕ ≃ ℕ) (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (π n)‖ ^ 2 =
      tNorm (fun k ↦ if π.symm k ∈ A then ‖a (π.symm k)‖ ^ 2 else 0) := by
  rw [norm_sq_eq_tNorm]
  congr 1; ext k
  have hcoord : (∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (π n)) k =
      if π.symm k ∈ A then a (π.symm k) else 0 := by
    simp only [TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : π.symm k ∈ A
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (π.symm k)]
      · simp
      · intro n _ hne
        have hne' : k ≠ π n := fun h ↦ hne (π.injective (by simp [h]))
        simp [hne']
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne' : k ≠ π n := fun h ↦ hk (by simpa [h] using hn)
      simp [hne']
  rw [hcoord]
  split_ifs <;> simp

/-- **BCLT Lower Bound**: for every normalized unconditional basis `u` of
`TsirelsonConvexified 𝕜 2`, there exists `C > 0` such that for all finite `A` and scalars `a`,
`‖∑ n ∈ A, a n • e_{π n}‖ ^ 2 ≤ C * ‖∑ n ∈ A, a n • u n‖ ^ 2`, where `π = permEquiv u hu`. -/
theorem bclt_two_lower_bound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) :
    ∃ C > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜),
      ‖∑ n ∈ A, a n • TsirelsonConvexified.basisVec 𝕜 2 (permEquiv u hu n)‖ ^ 2 ≤
        C * ‖∑ n ∈ A, a n • u n‖ ^ 2 := by
  classical
  set π := permEquiv u hu
  set m := medianIdx u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound u
  set L : ℕ := 2 * countFactor u
  have hL1 : 1 ≤ L := by have := one_le_countFactor u; omega
  set B : ℕ := max 5 L
  have hB1 : 1 ≤ B := by omega
  have hBL : B * L ≤ 2 ^ B - 1 :=
    (Nat.mul_le_mul_left B (le_max_right 5 L)).trans (sq_le_two_pow_sub_one (le_max_left 5 L))
  set C_rt : ℝ := 138368 * K ^ 2
  have hCrt_pos : 0 < C_rt := by positivity
  let C : ℝ := ((countFactor u + 1 : ℕ) : ℝ) * K ^ 2 +
    6 * (B : ℝ) * C_rt * (2 * K) ^ 2
  refine ⟨C, by positivity, fun A a ↦ ?_⟩
  set x : TsirelsonConvexified 𝕜 2 := ∑ n ∈ A, a n • u n
  let c (k : ℕ) : ℝ := if π.symm k ∈ A then ‖a (π.symm k)‖ ^ 2 else 0
  have hc_nn (k : ℕ) : 0 ≤ c k := by simp only [c]; split_ifs <;> positivity
  have hc_fin : tENorm c < ⊤ := by
    have hEq : c = Tsirelson.restrict (A.image π) c := by
      ext k; simp only [restrict_apply, c]
      by_cases hk : π.symm k ∈ A
      · have hmem : k ∈ A.image π := Finset.mem_image.2 ⟨π.symm k, hk, by simp⟩
        simp [hk, hmem]
      · simp [hk]
    rw [hEq]; exact tENorm_restrict_lt_top _ _
  rw [norm_sq_basisVec_perm_eq_tNorm π A a]
  let A_bad : Finset ℕ := A.filter fun n ↦ π n = 0 ∨ m n = 0
  let A_good : Finset ℕ := A.filter fun n ↦ 1 ≤ π n ∧ 1 ≤ m n
  let s_bad : Finset ℕ := A_bad.image π
  let s_good : Finset ℕ := A_good.image π
  -- Split `c ≤ restrict s_bad c + restrict s_good c`.
  have hc_split (k : ℕ) :
      c k ≤ Tsirelson.restrict s_bad c k + Tsirelson.restrict s_good c k := by
    by_cases hk : π.symm k ∈ A
    · by_cases hbad : π (π.symm k) = 0 ∨ m (π.symm k) = 0
      · have hmem : k ∈ s_bad :=
          Finset.mem_image.2 ⟨π.symm k, Finset.mem_filter.2 ⟨hk, hbad⟩, by simp⟩
        have hbad_eq : Tsirelson.restrict s_bad c k = c k := by simp [restrict_apply, hmem]
        have hnn : 0 ≤ Tsirelson.restrict s_good c k := by
          simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl]
        linarith
      · push Not at hbad
        have hgood : 1 ≤ π (π.symm k) ∧ 1 ≤ m (π.symm k) := by omega
        have hmem : k ∈ s_good :=
          Finset.mem_image.2 ⟨π.symm k, Finset.mem_filter.2 ⟨hk, hgood⟩, by simp⟩
        have hgood_eq : Tsirelson.restrict s_good c k = c k := by simp [restrict_apply, hmem]
        have hnn : 0 ≤ Tsirelson.restrict s_bad c k := by
          simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl]
        linarith
    · have h0 : c k = 0 := by simp [c, hk]
      have h1 : 0 ≤ Tsirelson.restrict s_bad c k := by
        simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl]
      have h2 : 0 ≤ Tsirelson.restrict s_good c k := by
        simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl]
      linarith
  have htNorm_split :
      tNorm c ≤ tNorm (Tsirelson.restrict s_bad c) + tNorm (Tsirelson.restrict s_good c) := by
    have hadd_fin : tENorm (Tsirelson.restrict s_bad c + Tsirelson.restrict s_good c) < ⊤ :=
      lt_of_le_of_lt (tENorm_add_le _ _)
        (ENNReal.add_lt_top.2 ⟨tENorm_restrict_lt_top _ _, tENorm_restrict_lt_top _ _⟩)
    calc tNorm c ≤ tNorm (Tsirelson.restrict s_bad c + Tsirelson.restrict s_good c) :=
          tNorm_mono hadd_fin fun k ↦ by
            rw [abs_of_nonneg (hc_nn k), Pi.add_apply,
              abs_of_nonneg (add_nonneg
                (by simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl])
                (by simp only [restrict_apply]; split_ifs <;> [exact hc_nn k; exact le_rfl]))]
            exact hc_split k
      _ ≤ tNorm (Tsirelson.restrict s_bad c) + tNorm (Tsirelson.restrict s_good c) :=
          tNorm_add_le (tENorm_restrict_lt_top _ _) (tENorm_restrict_lt_top _ _)
  -- Bound on `s_bad`: at most `countFactor u + 1` terms, each `≤ K ^ 2 * ‖x‖ ^ 2`.
  have ha_le (n : ℕ) (hn : n ∈ A) : ‖a n‖ ≤ K * ‖x‖ := by
    have hcoord : u.coord n x = a n := by
      simp only [x, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single n]
      · simp [u.ortho]
      · intro i _ hni; simp [u.ortho, hni]
      · intro h; exact absurd hn h
    rw [← hcoord]
    exact ((u.coord n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_coord_le u hu n) (norm_nonneg x))
  have hbad_card : A_bad.card ≤ countFactor u + 1 := by
    have hsub : A_bad ⊆ insert (π.symm 0) (A.filter fun n ↦ m n = 0) := by
      intro n hn
      rcases (Finset.mem_filter.1 hn).2 with h0 | hm0
      · exact Finset.mem_insert.2 (Or.inl (by rw [← h0]; simp))
      · exact Finset.mem_insert.2 (Or.inr (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hn).1, hm0⟩))
    have hm0_card : (A.filter fun n ↦ m n = 0).card ≤ countFactor u := by
      have := card_medianIdx_le u hu 0 (A.filter fun n ↦ m n = 0)
        (fun n hn ↦ (Finset.mem_filter.1 hn).2.le)
      simpa using this
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  have hbad_bound :
      tNorm (Tsirelson.restrict s_bad c) ≤ ((countFactor u + 1 : ℕ) : ℝ) * K ^ 2 * ‖x‖ ^ 2 := by
    have hsum_eq : Tsirelson.restrict s_bad c =
        fun k ↦ ∑ r ∈ s_bad, (Pi.single r (c r) : ℕ → ℝ) k := by
      ext k; simp only [restrict_apply, Pi.single_apply]
      by_cases hk : k ∈ s_bad
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrk; simp [hrk.symm]
        · intro h; exact absurd hk h
      · simp only [hk, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrk : k ≠ r := fun h ↦ hk (h ▸ hr)
        simp [hrk]
    rw [hsum_eq]
    calc tNorm (fun k ↦ ∑ r ∈ s_bad, (Pi.single r (c r) : ℕ → ℝ) k)
        ≤ ∑ r ∈ s_bad, tNorm (Pi.single r (c r) : ℕ → ℝ) :=
          tNorm_finset_sum_le s_bad fun r _ ↦ by rw [tENorm_single]; exact ENNReal.ofReal_lt_top
      _ = ∑ r ∈ s_bad, c r := Finset.sum_congr rfl fun r _ ↦ by
          rw [tNorm_single, abs_of_nonneg (hc_nn r)]
      _ = ∑ n ∈ A_bad, ‖a n‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [c, (Finset.mem_filter.1 hn).1]
      _ ≤ ∑ _n ∈ A_bad, (K ^ 2 * ‖x‖ ^ 2) := Finset.sum_le_sum fun n hn ↦ by
          have := pow_le_pow_left₀ (norm_nonneg _) (ha_le n (Finset.mem_filter.1 hn).1) 2
          linarith [mul_pow K ‖x‖ 2]
      _ = (A_bad.card : ℝ) * (K ^ 2 * ‖x‖ ^ 2) := by simp
      _ ≤ ((countFactor u + 1 : ℕ) : ℝ) * (K ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card)
            (mul_nonneg (sq_nonneg K) (sq_nonneg ‖x‖))
      _ = ((countFactor u + 1 : ℕ) : ℝ) * K ^ 2 * ‖x‖ ^ 2 := by ring
  -- Bound on `s_good`: apply Right-Supported Master Lemma + `modENorm ≤ 6 tENorm` + `L`-dilation.
  have hs_good_pos : ∀ k ∈ s_good, 1 ≤ k := fun k hk ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
    exact (Finset.mem_filter.1 hn).2.1
  have hs_good_mpos : ∀ k ∈ s_good, 1 ≤ m (π.symm k) := fun k hk ↦ by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hk
    simpa using (Finset.mem_filter.1 hn).2.2
  let v0 (k q : ℕ) : ℝ := C_rt * (if m (π.symm k) ≤ q then ‖u (π.symm k) q‖ ^ 2 else 0)
  let v (k j : ℕ) : ℝ := if L ∣ j then v0 k (j / L) else 0
  have hv0_nn (k q : ℕ) : 0 ≤ v0 k q := by
    simp only [v0]; split_ifs <;> positivity
  have hv_nn (k : ℕ) (_ : k ∈ s_good) (j : ℕ) : 0 ≤ v k j := by
    simp only [v]; split_ifs <;> [exact hv0_nn k _; exact le_rfl]
  have hv_supp (k : ℕ) (hk : k ∈ s_good) (j : ℕ) (hj : j < k) : v k j = 0 := by
    simp only [v]
    split_ifs with hdiv
    · obtain ⟨q, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left q (by omega : 0 < L)]
      have hm1 : 1 ≤ m (π.symm k) := hs_good_mpos k hk
      have hadd : k + 1 ≤ countFactor u * (m (π.symm k) + 1) := by
        simpa [π, m] using permEquiv_add_one_le u hu (π.symm k)
      have hk_le : k ≤ L * m (π.symm k) := by
        have : m (π.symm k) + 1 ≤ 2 * m (π.symm k) := by omega
        calc k ≤ k + 1 := Nat.le_succ k
          _ ≤ countFactor u * (m (π.symm k) + 1) := hadd
          _ ≤ countFactor u * (2 * m (π.symm k)) := Nat.mul_le_mul_left _ this
          _ = L * m (π.symm k) := by dsimp only [L]; ring
      have hq_lt : q < m (π.symm k) := by
        by_contra hge; push Not at hge
        have : L * m (π.symm k) ≤ L * q := Nat.mul_le_mul_left L hge
        omega
      simp [v0, not_le.2 hq_lt]
    · rfl
  have hv_norm (k : ℕ) (hk : k ∈ s_good) : 1 ≤ modENorm (v k) := by
    have hrt := one_div_le_tNorm_rightTail u hu (π.symm k)
    have hv0_fin : tENorm (v0 k) < ⊤ := by
      have hsub : tENorm (fun q ↦ if m (π.symm k) ≤ q then ‖u (π.symm k) q‖ ^ 2 else 0) < ⊤ :=
        lt_of_le_of_lt (tENorm_mono fun q ↦ by split_ifs <;> simp)
          (tENorm_sq_lt_top (u (π.symm k)))
      change tENorm (C_rt • fun q ↦ if m (π.symm k) ≤ q then ‖u (π.symm k) q‖ ^ 2 else 0) < ⊤
      rw [show tENorm (C_rt • _) = ‖C_rt‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _]
      exact ENNReal.mul_lt_top eNorm_lt_top hsub
    have h1_le_tNorm : 1 ≤ tNorm (v0 k) := by
      change 1 ≤ tNorm (C_rt • fun q ↦ if m (π.symm k) ≤ q then ‖u (π.symm k) q‖ ^ 2 else 0)
      rw [tNorm_smul, abs_of_pos hCrt_pos]
      have h1 := (div_le_iff₀ hCrt_pos).1 hrt
      linarith
    have h1_le_tENorm : 1 ≤ tENorm (v0 k) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hv0_fin.ne]
      exact ENNReal.ofReal_le_ofReal h1_le_tNorm
    have hv0_0 : v0 k 0 = 0 := by
      have hm1 := hs_good_mpos k hk
      simp [v0, show ¬ m (π.symm k) ≤ 0 by omega]
    exact h1_le_tENorm.trans
      ((tENorm_le_tENorm_dilate hL1 hv0_0 (hv0_nn k)).trans (tENorm_le_modENorm (v k)))
  let W0 (q : ℕ) : ℝ := ∑ k ∈ s_good, c k * v0 k q
  have hW0_0 : W0 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hm1 := hs_good_mpos k hk
    simp [v0, show ¬ m (π.symm k) ≤ 0 by omega]
  have hW0_nn (q : ℕ) : 0 ≤ W0 q :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_nn k) (hv0_nn k q)
  have hsum_v_eq : (fun j ↦ ∑ k ∈ s_good, c k * v k j) =
      fun j ↦ if L ∣ j then W0 (j / L) else 0 := by
    ext j; simp only [v, W0]; split_ifs <;> simp
  have hW0_le_sqFunc (q : ℕ) :
      W0 q ≤ C_rt * ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2 := by
    have h1 : W0 q = C_rt * ∑ k ∈ s_good,
        if m (π.symm k) ≤ q then c k * ‖u (π.symm k) q‖ ^ 2 else 0 := by
      simp only [W0, v0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ hCrt_pos.le
    calc ∑ k ∈ s_good, (if m (π.symm k) ≤ q then c k * ‖u (π.symm k) q‖ ^ 2 else 0)
        ≤ ∑ k ∈ s_good, c k * ‖u (π.symm k) q‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (hc_nn k) (sq_nonneg _)]
      _ = ∑ n ∈ A_good, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ π.injective h)]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          simp [c, (Finset.mem_filter.1 hn).1]
      _ ≤ ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A)
            fun n _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hgood_enorm :
      tENorm (Tsirelson.restrict s_good c) ≤
        ENNReal.ofReal (6 * (B : ℝ) * C_rt * (2 * K) ^ 2 * ‖x‖ ^ 2) := by
    have hsq_bound := tNorm_sqFunc_le u A a
    have hsq_fin := tENorm_sqFunc_lt_top u A a
    have hsq_enorm : tENorm (fun q ↦ ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2) ≤
        ENNReal.ofReal ((2 * K) ^ 2 * ‖x‖ ^ 2) := by
      rw [← ENNReal.ofReal_toReal hsq_fin.ne]
      exact ENNReal.ofReal_le_ofReal hsq_bound
    have hW0_enorm : tENorm W0 ≤ ENNReal.ofReal (C_rt * ((2 * K) ^ 2 * ‖x‖ ^ 2)) := by
      calc tENorm W0
          ≤ tENorm (C_rt • fun q ↦ ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2) :=
            tENorm_mono fun q ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]
              rw [abs_of_nonneg (hW0_nn q),
                abs_of_nonneg (mul_nonneg hCrt_pos.le
                  (Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
              exact hW0_le_sqFunc q
        _ = ENNReal.ofReal C_rt * tENorm (fun q ↦ ∑ n ∈ A, ‖a n‖ ^ 2 * ‖u n q‖ ^ 2) := by
            rw [show tENorm (C_rt • _) = ‖C_rt‖ₑ * tENorm _ from convexENorm_smul (p := 1) _ _,
              ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hCrt_pos]
        _ ≤ ENNReal.ofReal C_rt * ENNReal.ofReal ((2 * K) ^ 2 * ‖x‖ ^ 2) :=
            mul_le_mul_right hsq_enorm _
        _ = ENNReal.ofReal (C_rt * ((2 * K) ^ 2 * ‖x‖ ^ 2)) :=
            (ENNReal.ofReal_mul hCrt_pos.le).symm
    calc tENorm (Tsirelson.restrict s_good c)
        ≤ modENorm (fun j ↦ ∑ k ∈ s_good, c k * v k j) :=
          tENorm_le_modENorm_sum_of_right_supported hs_good_pos hv_nn hv_supp hv_norm hc_nn
      _ ≤ 6 * tENorm (fun j ↦ ∑ k ∈ s_good, c k * v k j) := modENorm_le_six_mul_tENorm _
      _ = 6 * tENorm (fun j ↦ if L ∣ j then W0 (j / L) else 0) := by rw [hsum_v_eq]
      _ ≤ 6 * ((B : ℝ≥0∞) * tENorm W0) :=
          mul_le_mul_right (tENorm_dilation_le hL1 hB1 hBL hW0_0 hW0_nn) _
      _ ≤ 6 * ((B : ℝ≥0∞) * ENNReal.ofReal (C_rt * ((2 * K) ^ 2 * ‖x‖ ^ 2))) :=
          mul_le_mul_right (mul_le_mul_right hW0_enorm _) _
      _ = ENNReal.ofReal (6 * (B : ℝ) * C_rt * (2 * K) ^ 2 * ‖x‖ ^ 2) := by
          rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
            show (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) by simp,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg B),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have hgood_bound :
      tNorm (Tsirelson.restrict s_good c) ≤ 6 * (B : ℝ) * C_rt * (2 * K) ^ 2 * ‖x‖ ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hgood_enorm
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  calc tNorm c
      ≤ tNorm (Tsirelson.restrict s_bad c) + tNorm (Tsirelson.restrict s_good c) := htNorm_split
    _ ≤ ((countFactor u + 1 : ℕ) : ℝ) * K ^ 2 * ‖x‖ ^ 2 +
          6 * (B : ℝ) * C_rt * (2 * K) ^ 2 * ‖x‖ ^ 2 := add_le_add hbad_bound hgood_bound
    _ = C * ‖x‖ ^ 2 := by dsimp only [C]; ring

end LowerBound

end Tsirelson
