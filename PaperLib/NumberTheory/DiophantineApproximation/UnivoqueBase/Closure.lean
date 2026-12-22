module

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Components

/-!
# Closure of Univoque Bases and Connected Component Decomposition

Establishes the topological closure characterization of the set of univoque bases
$\overline{\mathcal{U}(M)} = W(M)$, together with the connected component decomposition of
$(1, M + 1] \setminus \overline{\mathcal{U}(M)}$ into $(1, q'(M))$ and the pairwise disjoint open
intervals $(q_0(t), q_0^*(t))$ indexed by component blocks `IsComponentBlock t`.

## Main declarations

* `PaperLib.Real.BetaExpansion.IsComponentBlock`,
  `PaperLib.Real.BetaExpansion.isComponentBlock_def`,
  `PaperLib.Real.BetaExpansion.isComponentBlock_iff`: predicate characterizing admissible blocks $t$
  whose periodic left endpoint $q_0(t)$ is shift-bounded, together with projections
  `IsComponentBlock.isAdmissibleBlock`, `IsComponentBlock.isShiftBoundedBase_left`,
  `IsComponentBlock.length_pos`, `IsComponentBlock.komornikLoretiConst_lt_left`, and
  `IsComponentBlock.left_mem_closure_diff`.
* `PaperLib.Real.BetaExpansion.exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase`: every
  non-univoque shift-bounded base is uniquely realized as `univoqueComponentLeft M t` for an
  admissible block (hence component block) `t`.
* `PaperLib.Real.BetaExpansion.exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases`,
  `PaperLib.Real.BetaExpansion.exists_strictAnti_univoqueComponentRight_tendsto`: right
  approximation of any univoque base $q < M + 1$ by component right endpoints $q_0^*(t)$.
* `PaperLib.Real.BetaExpansion.exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase`,
  `PaperLib.Real.BetaExpansion.exists_strictMono_univoqueComponentRight_tendsto`: left
  approximation of shift-bounded bases that are neither $q'(M)$ nor right endpoints $q_0^*(t)$.
* `PaperLib.Real.BetaExpansion.closure_univoqueBases_eq_isShiftBoundedBase`,
  `PaperLib.Real.BetaExpansion.mem_closure_univoqueBases_iff`,
  `PaperLib.Real.BetaExpansion.closure_univoqueBases_diff_eq_range_univoqueComponentLeft`,
  `PaperLib.Real.BetaExpansion.Ioc_diff_closure_univoqueBases_eq`,
  `PaperLib.Real.BetaExpansion.pairwiseDisjoint_univoqueComponent_Ioo`,
  `PaperLib.Real.BetaExpansion.disjoint_Ioo_komornikLoreti_univoqueComponent`,
  `PaperLib.Real.BetaExpansion.interior_closure_univoqueBases`: characterization of
  $\overline{\mathcal{U}(M)}$, the complement decomposition, pairwise disjointness of connected
  components, and nowhere density of $\overline{\mathcal{U}(M)}$.

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

/-! ### Component Blocks and Basic Helpers -/

section Helpers

private lemma pos_of_isAdmissibleBlock {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) : 0 < M := by
  have hlast := ht.getLast_lt
  rw [List.getLast_eq_getElem] at hlast
  exact Nat.zero_lt_of_lt hlast

private lemma fin_val_add_one_lt {M : ℕ} {a : Fin (M + 1)} (ha : a < Fin.last M) :
    (a + 1 : Fin (M + 1)).val = a.val + 1 := by
  rw [Fin.lt_def, Fin.val_last] at ha
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega))
  rw [Fin.val_add, h1]
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ ha)

private lemma list_ofFn_le_of_lexLe {M : ℕ} {α β : ℕ → Fin (M + 1)} {k : ℕ}
    (h : toLex α ≤ toLex β) :
    wordLe (List.ofFn fun i : Fin k ↦ α i) (List.ofFn fun i : Fin k ↦ β i) := by
  rw [wordLe_def, lexLe_iff_prefix]
  intro n hpre
  by_cases hn : n < k
  · have hn' : ∀ i < n, α i = β i := fun i hi ↦ by
      have hi_k : i < k := hi.trans hn
      have h1 := hpre i hi
      rw [appendZeroSeq_of_lt _ (by simp [hi_k]), appendZeroSeq_of_lt _ (by simp [hi_k]),
        List.getElem_ofFn, List.getElem_ofFn] at h1
      exact h1
    have hle := Pi.apply_le_of_toLex h hn'
    rw [appendZeroSeq_of_lt _ (by simp [hn]), appendZeroSeq_of_lt _ (by simp [hn]),
      List.getElem_ofFn, List.getElem_ofFn]
    exact hle
  · have hge : k ≤ n := Nat.le_of_not_lt hn
    rw [appendZeroSeq_of_le _ (by simp [hge]), appendZeroSeq_of_le _ (by simp [hge])]

private lemma toLex_lt_of_wordLt_ofFn {M : ℕ} {α β : ℕ → Fin (M + 1)} {k : ℕ}
    (h : wordLt (List.ofFn fun i : Fin k ↦ α i) (List.ofFn fun i : Fin k ↦ β i)) :
    toLex α < toLex β := by
  obtain ⟨i, hi, hpre, hlt⟩ := (wordLt_iff_of_length_eq (by simp)).mp h
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hj' := hpre j hj
    simpa [List.getElem_ofFn] using hj'
  · simpa [List.getElem_ofFn] using hlt

private lemma reflect_wordSucc_lt_of_ge_div_two_add_one {M : ℕ} {t : List (Fin (M + 1))}
    (ht_ne : t ≠ []) (ht_last : t.getLast ht_ne < Fin.last M)
    (h0 : M / 2 + 1 ≤ (t[0]'(List.length_pos_of_ne_nil ht_ne) : ℕ)) :
    wordLt (reflectWord (wordSucc t)) (wordSucc t) := by
  have hp := List.length_pos_of_ne_nil ht_ne
  have hlen : (reflectWord (wordSucc t)).length = (wordSucc t).length := by simp
  rw [wordLt_iff_of_length_eq hlen]
  have hpos_succ : 0 < (reflectWord (wordSucc t)).length := by simpa using hp
  have h0_ge : M / 2 + 1 ≤ ((wordSucc t)[0]'(by simpa using hp) : ℕ) := by
    by_cases hp1 : 1 < t.length
    · rwa [wordSucc_getElem_of_lt _ hp1]
    · have hlen1 : t.length = 1 := by omega
      have hnot : ¬ (0 + 1 < t.length) := by omega
      have ht0_lt : t[0] < Fin.last M := by
        simpa [List.getLast_eq_getElem, hlen1] using ht_last
      simp only [wordSucc_getElem, hnot, ↓reduceIte, ht0_lt]
      rw [fin_val_add_one_lt ht0_lt]
      omega
  refine ⟨0, hpos_succ, fun _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
  rw [reflectWord_getElem, Fin.lt_def, Fin.val_rev]
  have hle_M : ((wordSucc t)[0]'(by simpa using hp) : ℕ) ≤ M :=
    Nat.le_of_lt_succ ((wordSucc t)[0]'(by simpa using hp)).isLt
  omega

end Helpers

section ComponentBlock

/-- An admissible block `t` whose periodic left endpoint `univoqueComponentLeft M t` is a
shift-bounded base (`IsShiftBoundedBase M`). These blocks index the bounded connected components
of the complement of `closure (univoqueBases M)` in `(1, M + 1]`. -/
def IsComponentBlock {M : ℕ} (t : List (Fin (M + 1))) : Prop :=
  IsAdmissibleBlock t ∧ IsShiftBoundedBase M (univoqueComponentLeft M t)

/-- Definitional unfolding of `IsComponentBlock`. -/
lemma isComponentBlock_def {M : ℕ} (t : List (Fin (M + 1))) :
    IsComponentBlock t ↔
      IsAdmissibleBlock t ∧ IsShiftBoundedBase M (univoqueComponentLeft M t) :=
  Iff.rfl

/-- Characterization of `IsComponentBlock` in terms of admissibility and shift-boundedness of the
left endpoint. -/
lemma isComponentBlock_iff {M : ℕ} {t : List (Fin (M + 1))} :
    IsComponentBlock t ↔
      IsAdmissibleBlock t ∧ IsShiftBoundedBase M (univoqueComponentLeft M t) :=
  Iff.rfl

/-- Every component block is an admissible block. -/
lemma IsComponentBlock.isAdmissibleBlock {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) : IsAdmissibleBlock t :=
  ht.1

/-- The left endpoint `univoqueComponentLeft M t` of a component block is shift-bounded. -/
lemma IsComponentBlock.isShiftBoundedBase_left {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) : IsShiftBoundedBase M (univoqueComponentLeft M t) :=
  ht.2

/-- Every component block is nonempty. -/
lemma IsComponentBlock.length_pos {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) : 0 < t.length :=
  ht.1.length_pos

/-- The left endpoint of any component block lies strictly above the Komornik–Loreti constant. -/
theorem IsComponentBlock.komornikLoretiConst_lt_left {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) : komornikLoretiConst M < univoqueComponentLeft M t := by
  have hM : 0 < M := pos_of_isAdmissibleBlock ht.isAdmissibleBlock
  have hle := komornikLoretiConst_le_of_isShiftBoundedBase hM ht.isShiftBoundedBase_left
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem := komornikLoretiConst_mem_univoqueBases hM
  rw [heq] at hmem
  exact univoqueComponentLeft_notMem_univoqueBases hM ht.isAdmissibleBlock hmem

end ComponentBlock

/-! ### Left Endpoints Realize Non-Univoque Shift-Bounded Bases -/

section LeftRealization

private lemma last_lt_of_minimal_period {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : IsShiftBoundedBase M q) (hqM : q < (M : ℝ) + 1) {p : ℕ} (hp : 1 ≤ p)
    (hper : shiftSeq^[p] (quasiGreedyExp M q) = quasiGreedyExp M q) :
    quasiGreedyExp M q (p - 1) < Fin.last M := by
  by_contra hnot
  have hlast : quasiGreedyExp M q (p - 1) = Fin.last M :=
    le_antisymm (Fin.le_last _) (le_of_not_gt hnot)
  have hper_add : ∀ m : ℕ, quasiGreedyExp M q (m + p) = quasiGreedyExp M q m := fun m ↦ by
    have := congrFun hper m
    simpa [shiftSeq_iterate] using this
  have hall : ∀ k : ℕ, quasiGreedyExp M q k = Fin.last M := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | m
      · have hle := Pi.apply_le_of_toLex (shift_le_of_isShiftBoundedBase hM hq (p - 1)) (i := 0)
          (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
        rw [shiftSeq_iterate, zero_add, hlast] at hle
        exact le_antisymm (Fin.le_last _) hle
      · have hpre : ∀ j < m + 1,
            shiftSeq^[p - 1] (quasiGreedyExp M q) j = quasiGreedyExp M q j := fun j hj ↦ by
          rcases j with _ | r
          · rw [shiftSeq_iterate, zero_add, hlast, ih 0 hj]
          · rw [shiftSeq_iterate, show r + 1 + (p - 1) = r + p by omega, hper_add r,
              ih r (by omega), ih (r + 1) hj]
        have hle := Pi.apply_le_of_toLex (shift_le_of_isShiftBoundedBase hM hq (p - 1))
          (i := m + 1) hpre
        rw [shiftSeq_iterate, show m + 1 + (p - 1) = m + p by omega, hper_add m,
          ih m (Nat.lt_succ_self m)] at hle
        exact le_antisymm (Fin.le_last _) hle
  have hfun : quasiGreedyExp M q = quasiGreedyExp M ((M : ℝ) + 1) := by
    rw [quasiGreedyExp_add_one hM]
    exact funext hall
  have hqIoc := ((isShiftBoundedBase_def M q).mp hq).1
  have hlt := (strictMono_quasiGreedyExp_lt_iff hM ⟨hqIoc.1.le, hqIoc.2⟩
    ⟨by linarith [hqIoc.1], le_rfl⟩).mpr hqM
  rw [← hfun] at hlt
  exact lt_irrefl _ hlt

/-- Every shift-bounded base outside `univoqueBases M` is uniquely realized as
`univoqueComponentLeft M t` for an admissible block `t` (which is hence a component block). -/
theorem exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : IsShiftBoundedBase M q) (hq_not : q ∉ univoqueBases M) :
    ∃! t : List (Fin (M + 1)), IsAdmissibleBlock t ∧ univoqueComponentLeft M t = q := by
  have hq1 : 1 < q := ((isShiftBoundedBase_def M q).mp hq).1.1
  have hqM : q < (M : ℝ) + 1 :=
    lt_of_le_of_ne ((isShiftBoundedBase_def M q).mp hq).1.2 fun heq ↦ by
    rw [heq] at hq_not
    exact hq_not (add_one_mem_univoqueBases hM)
  set α := quasiGreedyExp M q
  have hex : ∃ p : ℕ, 1 ≤ p ∧ shiftSeq^[p] α = α := by
    by_contra hnone
    push Not at hnone
    have hmem : q ∈ univoqueBases M := by
      rw [mem_univoqueBases_iff_shift hM hq1 hqM]
      intro n hn
      refine ⟨reflect_lt_shift_of_isShiftBoundedBase hM hq n, ?_⟩
      exact lt_of_le_of_ne (shift_le_of_isShiftBoundedBase hM hq n) fun heq ↦
        hnone n hn (toLex.injective heq)
    exact hq_not hmem
  classical
  let p : ℕ := Nat.find hex
  have hp_spec : 1 ≤ p ∧ shiftSeq^[p] α = α := Nat.find_spec hex
  have hp1 : 1 ≤ p := hp_spec.1
  have hp_per : shiftSeq^[p] α = α := hp_spec.2
  have hp_min : ∀ i : ℕ, 1 ≤ i → i < p → shiftSeq^[i] α ≠ α := fun i hi1 hi2 ↦
    fun heq ↦ Nat.find_min hex hi2 ⟨hi1, heq⟩
  let t : List (Fin (M + 1)) := List.ofFn fun i : Fin p ↦ α i
  have ht_len : t.length = p := List.length_ofFn
  have ht_ne : t ≠ [] := by rw [← List.length_pos_iff_ne_nil, ht_len]; exact hp1
  have ht_last : t.getLast ht_ne < Fin.last M := by
    rw [List.getLast_eq_getElem]
    simpa [t, ht_len] using last_lt_of_minimal_period hM hq hqM hp1 hp_per
  have ht_refl : wordLt (reflectWord (wordSucc t)) (wordSucc t) := by
    refine reflect_wordSucc_lt_of_ge_div_two_add_one ht_ne ht_last ?_
    simpa [t] using isShiftBoundedBase_zero_ge_div_two_add_one hM hq
  have ht_drop : ∀ i : ℕ, 1 ≤ i → i < t.length →
      wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
        wordLt (t.drop i) (t.take (t.length - i)) := by
    intro i hi1 hi2
    rw [ht_len] at hi2 ⊢
    have htake : t.take (p - i) = List.ofFn fun j : Fin (p - i) ↦ α j := by
      refine List.ext_getElem (by simp [ht_len]) fun j hj _ ↦ ?_
      simp [t, List.getElem_take, List.getElem_ofFn]
    have hdrop : t.drop i = List.ofFn fun j : Fin (p - i) ↦ (shiftSeq^[i] α) j := by
      refine List.ext_getElem (by simp [ht_len]) fun j hj _ ↦ ?_
      simp [t, List.getElem_drop, List.getElem_ofFn, shiftSeq_iterate, Nat.add_comm]
    have href : reflectWord (t.take (p - i)) =
        List.ofFn fun j : Fin (p - i) ↦ reflectSeq α j := by
      rw [htake]
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp [reflectWord_getElem, List.getElem_ofFn, reflectSeq_apply]
    refine ⟨?_, ?_⟩
    · rw [href, hdrop]
      exact list_ofFn_le_of_lexLe (reflect_lt_shift_of_isShiftBoundedBase hM hq i).le
    · have hle : wordLe (t.drop i) (t.take (p - i)) := by
        rw [hdrop, htake]
        exact list_ofFn_le_of_lexLe (shift_le_of_isShiftBoundedBase hM hq i)
      have hlen_dt : (t.drop i).length = (t.take (p - i)).length := by simp [ht_len]
      rcases (wordLe_iff_eq_or_wordLt hlen_dt).mp hle with heq | hlt
      · exfalso
        have hpre : ∀ j < p - i, shiftSeq^[i] α j = α j := fun j hj ↦ by
          have hget := congrArg (fun l ↦ l[j]?) heq
          rw [hdrop, htake, List.getElem?_eq_getElem (by simpa using hj),
            List.getElem?_eq_getElem (by simpa using hj)] at hget
          simpa [List.getElem_ofFn] using Option.some.inj hget
        have hshift_lt : toLex (shiftSeq^[i] α) < toLex α :=
          lt_of_le_of_ne (shift_le_of_isShiftBoundedBase hM hq i)
            fun hEq ↦ hp_min i hi1 hi2 (toLex.injective hEq)
        have hlt_pi := shiftSeq_lexLt_of_eq_prefix hpre hshift_lt
        rw [← Function.iterate_add_apply, show p - i + i = p by omega, hp_per] at hlt_pi
        exact not_lt_of_ge (shift_le_of_isShiftBoundedBase hM hq (p - i)) hlt_pi
      · exact hlt
  have ht_adm : IsAdmissibleBlock t :=
    (isAdmissibleBlock_iff).mpr ⟨ht_ne, ht_last, ht_refl, ht_drop⟩
  have hper_eq : periodicSeq t ht_adm.length_pos = α := by
    have hmul : ∀ k r : ℕ, α (k * p + r) = α r := fun k ↦ by
      induction k with
      | zero => intro r; simp
      | succ k ih =>
        intro r
        have h1 : (k + 1) * p + r = (k * p + r) + p := by ring
        have h2 : α ((k * p + r) + p) = α (k * p + r) := by
          simpa [shiftSeq_iterate] using congrFun hp_per (k * p + r)
        rw [h1, h2, ih]
    ext n
    have hdiv := Nat.div_add_mod n p
    have hmod_lt : n % p < p := Nat.mod_lt n hp1
    rw [periodicSeq_apply]
    calc (t[n % t.length]'(Nat.mod_lt n ht_adm.length_pos) : ℕ)
        = (α (n % p) : ℕ) := by simp [t, ht_len]
      _ = (α (p * (n / p) + n % p) : ℕ) := by rw [Nat.mul_comm p (n / p), hmul (n / p) (n % p)]
      _ = (α n : ℕ) := by rw [hdiv]
  have hleft : univoqueComponentLeft M t = q := by
    have hl_Icc := univoqueComponentLeft_mem_Icc hM ht_adm
    have hq_Icc : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) := ⟨hq1.le, hqM.le⟩
    refine (strictMonoOn_toLex_quasiGreedyExp hM).injOn hl_Icc hq_Icc ?_
    rw [univoqueComponentLeft_quasiGreedyExp hM ht_adm, hper_eq]
  refine ⟨t, ⟨ht_adm, hleft⟩, fun t' ⟨ht'_adm, ht'_left⟩ ↦ ?_⟩
  exact univoqueComponentLeft_injOn M ht'_adm ht_adm (ht'_left.trans hleft.symm)

end LeftRealization

/-! ### Right Approximation of Univoque Bases -/

section RightApproximation

private lemma exists_lt_last_ge {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : q ∈ univoqueBases M)
    (hqM : q < (M : ℝ) + 1) (N : ℕ) : ∃ m ≥ N, quasiGreedyExp M q m < Fin.last M := by
  have hq1 : 1 < q := (univoqueBases_subset_Ioc M hq).1
  by_contra hnone
  push Not at hnone
  have hge1 : max N 1 ≥ 1 := le_max_right N 1
  have hconst : shiftSeq^[max N 1] (quasiGreedyExp M q) = fun _ ↦ Fin.last M := by
    ext k
    rw [shiftSeq_iterate]
    exact le_antisymm (Fin.le_last _) (hnone (k + max N 1) ((le_max_left N 1).trans (by omega)))
  have hshift := ((mem_univoqueBases_iff_shift hM hq1 hqM).mp hq (max N 1) hge1).2
  rw [hconst] at hshift
  have hle : toLex (quasiGreedyExp M q) ≤ toLex (fun _ ↦ Fin.last M) := by
    rw [lexLe_iff_prefix]
    intro n _
    exact Fin.le_last _
  exact not_lt_of_ge hle hshift

private lemma right_mem_Ioo_of_ofFn_admissible {M : ℕ} (hM : 0 < M) {q r : ℝ}
    (hq : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1)) (hr : r ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1))
    {n₀ L : ℕ} (hn₀_lt : n₀ + 1 < L)
    (hpre_r : ∀ i < n₀, quasiGreedyExp M q i = quasiGreedyExp M r i)
    (hlt_r : quasiGreedyExp M q n₀ < quasiGreedyExp M r n₀)
    (ht₀ : IsAdmissibleBlock (List.ofFn fun j : Fin L ↦ quasiGreedyExp M q j)) :
    univoqueComponentRight M (List.ofFn fun j : Fin L ↦ quasiGreedyExp M q j) ∈ Set.Ioo q r := by
  set t₀ : List (Fin (M + 1)) := List.ofFn fun j : Fin L ↦ quasiGreedyExp M q j
  have ht_len : t₀.length = L := List.length_ofFn
  have hr₀_Ioc := univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht₀)
  have hr₀_Icc : univoqueComponentRight M t₀ ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) :=
    ⟨hr₀_Ioc.1.le, hr₀_Ioc.2⟩
  have hgtm_lt : ∀ j < L - 1, gtmLimit t₀ j = quasiGreedyExp M q j := fun j hj ↦ by
    rw [gtmLimit_eq_wordSucc_gtmIter ht₀.ne_nil 0 j (by rw [ht_len]; omega)]
    simp only [gtmIter_zero]
    rw [wordSucc_getElem_of_lt _ (by rw [ht_len]; omega)]
    simp only [t₀, List.getElem_ofFn]
  have hlast_lt : quasiGreedyExp M q (L - 1) < gtmLimit t₀ (L - 1) := by
    rw [gtmLimit_eq_wordSucc_gtmIter ht₀.ne_nil 0 (L - 1) (by rw [ht_len]; omega)]
    simp only [gtmIter_zero, wordSucc_getElem]
    have hnot : ¬ (L - 1 + 1 < t₀.length) := by rw [ht_len]; omega
    have ht_last : t₀[L - 1]'(by rw [ht_len]; omega) < Fin.last M := by
      simpa only [List.getLast_eq_getElem, ht_len] using ht₀.getLast_lt
    simp only [hnot, ↓reduceIte, ht_last]
    have ht_val : t₀[L - 1]'(by rw [ht_len]; omega) = quasiGreedyExp M q (L - 1) := by
      simp only [t₀, List.getElem_ofFn]
    rw [ht_val, Fin.lt_def, fin_val_add_one_lt (by rwa [← ht_val])]
    exact Nat.lt_succ_self _
  have hq_lt : q < univoqueComponentRight M t₀ := by
    rw [← strictMono_quasiGreedyExp_lt_iff hM hq hr₀_Icc,
      univoqueComponentRight_quasiGreedyExp hM ht₀]
    refine ⟨L - 1, fun j hj ↦ ?_, hlast_lt⟩
    dsimp only [Pi.toLex_apply]
    exact (hgtm_lt j hj).symm
  have hr_lt : univoqueComponentRight M t₀ < r := by
    rw [← strictMono_quasiGreedyExp_lt_iff hM hr₀_Icc hr,
      univoqueComponentRight_quasiGreedyExp hM ht₀]
    refine ⟨n₀, fun j hj ↦ ?_, ?_⟩
    · dsimp only [Pi.toLex_apply]
      rw [hgtm_lt j (by omega), hpre_r j hj]
    · dsimp only [Pi.toLex_apply]
      rw [hgtm_lt n₀ (by omega)]
      exact hlt_r
  exact ⟨hq_lt, hr_lt⟩

private lemma exists_isAdmissibleBlock_right_mem_Ioo_of_mem_univoqueBases {M : ℕ} (hM : 0 < M)
    {q r : ℝ} (hq : q ∈ univoqueBases M) (hqM : q < (M : ℝ) + 1) (hqr : q < r) :
    ∃ t : List (Fin (M + 1)), IsAdmissibleBlock t ∧ univoqueComponentRight M t ∈ Set.Ioo q r := by
  classical
  have hq_Ioc := univoqueBases_subset_Ioc M hq
  have hq_Icc : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) := ⟨hq_Ioc.1.le, hqM.le⟩
  let r' : ℝ := min r ((M : ℝ) + 1)
  have hqr' : q < r' := lt_min hqr hqM
  have hr'_Icc : r' ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) :=
    ⟨by linarith [hq_Ioc.1, hqr'], min_le_right _ _⟩
  set α := quasiGreedyExp M q
  obtain ⟨n₀, hpre_r', hlt_r'⟩ :=
    lexLt_iff.mp ((strictMono_quasiGreedyExp_lt_iff hM hq_Icc hr'_Icc).mpr hqr')
  let K : ℕ := n₀ + 2
  have hshift := (mem_univoqueBases_iff_shift hM hq_Ioc.1 hqM).mp hq
  have hdiff : ∀ i : ℕ, 1 ≤ i →
      ∃ k : ℕ, (∀ j < k, α (i + j) = α j) ∧ α (i + k) < α k := fun i hi ↦ by
    simpa [shiftSeq_iterate, Nat.add_comm] using lexLt_iff.mp (hshift i hi).2
  let kOf : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i then (hdiff i hi).choose else 0
  let N₁ : ℕ := (Finset.Icc 1 K).sup (fun i ↦ i + kOf i + 1) + K + 1
  obtain ⟨m, hm_ge, hm_lt⟩ := exists_lt_last_ge hM hq hqM N₁
  have hm_lt' : α m < Fin.last M := hm_lt
  have hKm : K < m := by omega
  let tM : List (Fin (M + 1)) := List.ofFn fun j : Fin (m + 1) ↦ α j
  have htM_len : tM.length = m + 1 := List.length_ofFn
  let w : List (Fin (M + 1)) := wordSucc tM
  have hw_len : w.length = m + 1 := by simp [w, htM_len]
  have hw_lt : ∀ j (hj : j < m), w[j]'(by omega) = α j := fun j hj ↦ by
    simp only [w]
    rw [wordSucc_getElem_of_lt _ (by rw [htM_len]; omega)]
    simp only [tM, List.getElem_ofFn]
  have hw_last : w[m]'(by omega) = α m + 1 := by
    simp only [w, wordSucc_getElem]
    have hnot : ¬ (m + 1 < tM.length) := by rw [htM_len]; omega
    have htm : tM[m]'(by rw [htM_len]; omega) = α m := by simp only [tM, List.getElem_ofFn]
    simp only [hnot, ↓reduceIte, htm, hm_lt']
  let P : ℕ → Prop := fun i ↦ 1 ≤ i ∧ i ≤ m ∧ wordLe (w.take (m + 1 - i)) (w.drop i)
  have drop_refl_le : ∀ (L : ℕ) (hLm : L ≤ m + 1) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < L),
      let t := List.ofFn fun j : Fin L ↦ α j
      wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
        wordLe (t.drop i) (t.take (t.length - i)) := fun L hLm i hi1 hi2 ↦ by
    dsimp only
    let t := List.ofFn fun j : Fin L ↦ α j
    have ht_len : t.length = L := List.length_ofFn
    have htake : t.take (t.length - i) = List.ofFn fun j : Fin (L - i) ↦ α j := by
      refine List.ext_getElem (by simp [ht_len]) fun j hj _ ↦ ?_
      simp [t, ht_len, List.getElem_take, List.getElem_ofFn]
    have hdrop : t.drop i = List.ofFn fun j : Fin (L - i) ↦ (shiftSeq^[i] α) j := by
      refine List.ext_getElem (by simp [ht_len]) fun j hj _ ↦ ?_
      simp [t, List.getElem_drop, List.getElem_ofFn, shiftSeq_iterate, Nat.add_comm]
    have href : reflectWord (t.take (t.length - i)) =
        List.ofFn fun j : Fin (L - i) ↦ reflectSeq α j := by
      rw [htake]
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp [reflectWord_getElem, List.getElem_ofFn, reflectSeq_apply]
    rw [href, hdrop, htake]
    exact ⟨list_ofFn_le_of_lexLe (hshift i hi1).1.le, list_ofFn_le_of_lexLe (hshift i hi1).2.le⟩
  by_cases hex : ∃ i, P i
  · let i₀ : ℕ := Nat.find hex
    have hi₀_spec : P i₀ := Nat.find_spec hex
    have hi₀_1 : 1 ≤ i₀ := hi₀_spec.1
    have hi₀_m : i₀ ≤ m := hi₀_spec.2.1
    have hi₀_le : wordLe (w.take (m + 1 - i₀)) (w.drop i₀) := hi₀_spec.2.2
    have hi₀_min : ∀ i, 1 ≤ i → i < i₀ → wordLt (w.drop i) (w.take (m + 1 - i)) :=
      fun i hi1 hi2 ↦ not_wordLe_iff_wordLt.mp fun hle ↦
        Nat.find_min hex hi2 ⟨hi1, hi2.le.trans hi₀_m, hle⟩
    have hK_lt : K < i₀ := by
      by_contra hnot
      have hi₀_K : i₀ ≤ K := Nat.le_of_not_lt hnot
      have hk_spec := (hdiff i₀ hi₀_1).choose_spec
      set k := (hdiff i₀ hi₀_1).choose
      have hk_eq : kOf i₀ = k := by dsimp only [kOf]; exact dite_eq_left hi₀_1
      have hsup : i₀ + k + 1 ≤ N₁ := by
        have hmem : i₀ ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hi₀_1, hi₀_K⟩
        have hle := Finset.le_sup (f := fun i ↦ i + kOf i + 1) hmem
        rw [hk_eq] at hle
        omega
      have hlen_eq : (w.drop i₀).length = (w.take (m + 1 - i₀)).length := by
        simp [hw_len]
      have hlt_w : wordLt (w.drop i₀) (w.take (m + 1 - i₀)) := by
        rw [wordLt_iff_of_length_eq hlen_eq]
        refine ⟨k, by simp [hw_len]; omega, fun j hj ↦ ?_, ?_⟩
        · simp only [List.getElem_drop, List.getElem_take]
          rw [hw_lt (i₀ + j) (by omega), hw_lt j (by omega)]
          exact hk_spec.1 j hj
        · simp only [List.getElem_drop, List.getElem_take]
          rw [hw_lt (i₀ + k) (by omega), hw_lt k (by omega)]
          exact hk_spec.2
      exact not_lt_of_ge ((wordLe_def _ _).mp hi₀_le) ((wordLt_def _ _).mp hlt_w)
    have hi₀_2 : 2 ≤ i₀ := by omega
    have hi₀_last : α (i₀ - 1) < Fin.last M := by
      by_contra hnot
      have hlast_eq : α (i₀ - 1) = Fin.last M := le_antisymm (Fin.le_last _) (le_of_not_gt hnot)
      have hlen_pred : (w.take (m + 1 - (i₀ - 1))).length = (w.drop (i₀ - 1)).length := by
        simp [hw_len]
      have hle_pred : wordLe (w.take (m + 1 - (i₀ - 1))) (w.drop (i₀ - 1)) := by
        have hw0 : (w.take (m + 1 - (i₀ - 1)))[0]'(by simp [hw_len]; omega) = α 0 := by
          rw [List.getElem_take, hw_lt 0 (by omega)]
        have hd0 : (w.drop (i₀ - 1))[0]'(by simp [hw_len]; omega) = Fin.last M := by
          simp only [List.getElem_drop, Nat.add_zero]
          rw [hw_lt (i₀ - 1) (by omega), hlast_eq]
        rcases lt_or_eq_of_le (Fin.le_last (α 0)) with h0_lt | h0_eq
        · apply wordLe_of_wordLt
          rw [wordLt_iff_of_length_eq hlen_pred]
          exact ⟨0, by simp [hw_len]; omega, fun _ h ↦ (Nat.not_lt_zero _ h).elim, by
            rw [hw0, hd0]; exact h0_lt⟩
        · have htake_split : w.take (m + 1 - (i₀ - 1)) =
              [α 0] ++ (w.drop 1).take (m + 1 - i₀) := by
            refine List.ext_getElem (by simp [hw_len]; omega) fun j hj _ ↦ ?_
            rcases j with _ | j
            · simpa [List.getElem_take] using hw0
            · rw [List.getElem_append_right (by simp), List.getElem_take, List.getElem_take,
                List.getElem_drop]
              congr 1; simp; omega
          have hdrop_split : w.drop (i₀ - 1) = [Fin.last M] ++ w.drop i₀ := by
            refine List.ext_getElem (by simp [hw_len]; omega) fun j hj _ ↦ ?_
            rcases j with _ | j
            · simpa [List.getElem_drop] using hd0
            · rw [List.getElem_append_right (by simp), List.getElem_drop, List.getElem_drop]
              congr 1; simp; omega
          rw [htake_split, hdrop_split, h0_eq]
          refine wordLe_append_right (by simp [hw_len]; omega) ?_
          have h1 : (w.drop 1).take (m + 1 - i₀) =
              List.ofFn fun j : Fin (m + 1 - i₀) ↦ shiftSeq α j := by
            refine List.ext_getElem (by simp [hw_len]; omega) fun j hj _ ↦ ?_
            rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn,
              hw_lt (1 + j) (by simp [hw_len] at hj; omega), shiftSeq_apply, Nat.add_comm 1 j]
          have h2 : w.take (m + 1 - i₀) = List.ofFn fun j : Fin (m + 1 - i₀) ↦ α j := by
            refine List.ext_getElem (by simp [hw_len]) fun j hj _ ↦ ?_
            rw [List.getElem_take, List.getElem_ofFn,
              hw_lt j (by simp [hw_len] at hj; omega)]
          have hshift1 : wordLe ((w.drop 1).take (m + 1 - i₀)) (w.take (m + 1 - i₀)) := by
            rw [h1, h2]
            exact list_ofFn_le_of_lexLe (hshift 1 le_rfl).2.le
          exact hshift1.trans hi₀_le
      exact not_lt_of_ge ((wordLe_def _ _).mp hle_pred)
        ((wordLt_def _ _).mp (hi₀_min (i₀ - 1) (by omega) (by omega)))
    let t₀ : List (Fin (M + 1)) := List.ofFn fun j : Fin i₀ ↦ α j
    have ht₀_len : t₀.length = i₀ := List.length_ofFn
    have ht₀_ne : t₀ ≠ [] := by rw [← List.length_pos_iff_ne_nil, ht₀_len]; omega
    have ht₀_last : t₀.getLast ht₀_ne < Fin.last M := by
      rw [List.getLast_eq_getElem]
      simpa [t₀, ht₀_len] using hi₀_last
    have ht₀_refl : wordLt (reflectWord (wordSucc t₀)) (wordSucc t₀) := by
      refine reflect_wordSucc_lt_of_ge_div_two_add_one ht₀_ne ht₀_last ?_
      have h0_sb := isShiftBoundedBase_zero_ge_div_two_add_one hM
        (mem_univoqueBases_subset_isShiftBoundedBase hM hq)
      simpa [t₀] using h0_sb
    have ht₀_drop : ∀ i, 1 ≤ i → i < t₀.length →
        wordLe (reflectWord (t₀.take (t₀.length - i))) (t₀.drop i) ∧
          wordLt (t₀.drop i) (t₀.take (t₀.length - i)) := by
      intro i hi1 hi2
      rw [ht₀_len] at hi2
      have hboth := drop_refl_le i₀ (by omega) i hi1 hi2
      refine ⟨hboth.1, ?_⟩
      have hlen_dt : (t₀.drop i).length = (t₀.take (t₀.length - i)).length := by
        simp [ht₀_len]
      rcases (wordLe_iff_eq_or_wordLt hlen_dt).mp hboth.2 with heq | hlt
      · exfalso
        set d : ℕ := i₀ - i
        have hd1 : 1 ≤ d := by omega
        have hpre : ∀ j < d, α (i + j) = α j := fun j hj ↦ by
          have hget := congrArg (fun l ↦ l[j]?) heq
          rw [List.getElem?_eq_getElem (by simp [ht₀_len]; omega),
            List.getElem?_eq_getElem (by simp [ht₀_len]; omega)] at hget
          simpa [t₀, List.getElem_drop, List.getElem_take, List.getElem_ofFn] using
            Option.some.inj hget
        have hlt_i := hi₀_min i hi1 hi2
        have hdrop_split : w.drop i = w.take d ++ w.drop i₀ := by
          refine List.ext_getElem (by simp [hw_len]; omega) fun j hj _ ↦ ?_
          by_cases hjd : j < d
          · rw [List.getElem_append_left (by simp [hw_len]; omega),
              List.getElem_drop, List.getElem_take, hw_lt (i + j) (by omega), hw_lt j (by omega),
              hpre j hjd]
          · rw [List.getElem_append_right (by simp [hw_len]; omega),
              List.getElem_drop, List.getElem_drop]
            congr 1; simp [hw_len]; omega
        have htake_split : w.take (m + 1 - i) =
            w.take d ++ List.ofFn fun j : Fin (m + 1 - i₀) ↦ α (d + j) := by
          have hlen_td : (w.take d).length = d := by simp [hw_len]; omega
          refine List.ext_getElem (by simp [hw_len]; omega) fun j hj _ ↦ ?_
          by_cases hjd : j < d
          · rw [List.getElem_append_left (by simp [hw_len]; omega),
              List.getElem_take, List.getElem_take]
          · have hw_td : (w.take d).length ≤ j := by rw [hlen_td]; exact Nat.le_of_not_lt hjd
            rw [List.getElem_append_right hw_td, List.getElem_ofFn, List.getElem_take]
            have hj_m : j < m := by simp [hw_len] at hj; omega
            rw [hw_lt j hj_m]
            congr 1; simp [hlen_td]; omega
        rw [hdrop_split, htake_split, wordLt_append_iff rfl (by simp [hw_len])] at hlt_i
        rcases hlt_i with h_self | ⟨_, htail_lt⟩
        · exact lt_irrefl _ ((wordLt_def _ _).mp h_self)
        · have htake_i₀ : w.take (m + 1 - i₀) = List.ofFn fun j : Fin (m + 1 - i₀) ↦ α j := by
            refine List.ext_getElem (by simp [hw_len]) fun j hj _ ↦ ?_
            rw [List.getElem_take, List.getElem_ofFn,
              hw_lt j (by simp [hw_len] at hj; omega)]
          have hlt_a : wordLt (List.ofFn fun j : Fin (m + 1 - i₀) ↦ α j)
              (List.ofFn fun j : Fin (m + 1 - i₀) ↦ (shiftSeq^[d] α) j) := by
            rw [← htake_i₀]
            have h1 := wordLt_of_wordLe_of_wordLt hi₀_le htail_lt
            simpa [shiftSeq_iterate, Nat.add_comm] using h1
          exact not_lt_of_ge (hshift d hd1).2.le (toLex_lt_of_wordLt_ofFn hlt_a)
      · exact hlt
    have ht₀_adm : IsAdmissibleBlock t₀ :=
      (isAdmissibleBlock_iff).mpr ⟨ht₀_ne, ht₀_last, ht₀_refl, ht₀_drop⟩
    exact ⟨t₀, ht₀_adm,
      right_mem_Ioo_of_ofFn_admissible hM hq_Icc hr'_Icc (by omega) hpre_r' hlt_r' ht₀_adm |>.imp
        id (fun h ↦ lt_of_lt_of_le h (min_le_left _ _))⟩
  · let t₀ : List (Fin (M + 1)) := List.ofFn fun j : Fin (m + 1) ↦ α j
    have ht₀_len : t₀.length = m + 1 := List.length_ofFn
    have ht₀_ne : t₀ ≠ [] := by rw [← List.length_pos_iff_ne_nil, ht₀_len]; omega
    have ht₀_last : t₀.getLast ht₀_ne < Fin.last M := by
      rw [List.getLast_eq_getElem]
      simp only [t₀, List.length_ofFn, List.getElem_ofFn]
      exact hm_lt
    have ht₀_refl : wordLt (reflectWord (wordSucc t₀)) (wordSucc t₀) := by
      refine reflect_wordSucc_lt_of_ge_div_two_add_one ht₀_ne ht₀_last ?_
      have h0_sb := isShiftBoundedBase_zero_ge_div_two_add_one hM
        (mem_univoqueBases_subset_isShiftBoundedBase hM hq)
      simpa [t₀] using h0_sb
    have ht₀_drop : ∀ i, 1 ≤ i → i < t₀.length →
        wordLe (reflectWord (t₀.take (t₀.length - i))) (t₀.drop i) ∧
          wordLt (t₀.drop i) (t₀.take (t₀.length - i)) := by
      intro i hi1 hi2
      rw [ht₀_len] at hi2
      have hboth := drop_refl_le (m + 1) le_rfl i hi1 hi2
      refine ⟨hboth.1, ?_⟩
      have hlen_dt : (t₀.drop i).length = (t₀.take (t₀.length - i)).length := by
        simp [ht₀_len]
      rcases (wordLe_iff_eq_or_wordLt hlen_dt).mp hboth.2 with heq | hlt
      · exfalso
        have hpre : ∀ j < m + 1 - i, α (i + j) = α j := fun j hj ↦ by
          have hget := congrArg (fun l ↦ l[j]?) heq
          rw [List.getElem?_eq_getElem (by simp [ht₀_len]; omega),
            List.getElem?_eq_getElem (by simp [ht₀_len]; omega)] at hget
          have hget' := Option.some.inj hget
          simp only [t₀, List.getElem_drop, List.getElem_take, List.length_ofFn,
            List.getElem_ofFn] at hget'
          exact hget'
        have hlt_w : wordLt (w.take (m + 1 - i)) (w.drop i) := by
          rw [wordLt_iff_of_length_eq (by simp [hw_len])]
          refine ⟨m - i, by simp [hw_len]; omega, fun j hj ↦ ?_, ?_⟩
          · simp only [List.getElem_take, List.getElem_drop]
            rw [hw_lt j (by omega), hw_lt (i + j) (by omega), hpre j (by omega)]
          · simp only [List.getElem_take, List.getElem_drop]
            have hmi : i + (m - i) = m := by omega
            rw [hw_lt (m - i) (by omega), ← hpre (m - i) (by omega)]
            simp only [hmi, hw_last, Fin.lt_def, fin_val_add_one_lt hm_lt']
            exact Nat.lt_succ_self _
        exact hex ⟨i, hi1, by omega, wordLe_of_wordLt hlt_w⟩
      · exact hlt
    have ht₀_adm : IsAdmissibleBlock t₀ :=
      (isAdmissibleBlock_iff).mpr ⟨ht₀_ne, ht₀_last, ht₀_refl, ht₀_drop⟩
    exact ⟨t₀, ht₀_adm,
      right_mem_Ioo_of_ofFn_admissible hM hq_Icc hr'_Icc (by omega) hpre_r' hlt_r' ht₀_adm |>.imp
        id (fun h ↦ lt_of_lt_of_le h (min_le_left _ _))⟩

private lemma exists_isComponentBlock_of_sSup_lt {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hkl : komornikLoretiConst M < q) (hqM : q ≤ (M : ℝ) + 1)
    (hp₀_lt : sSup ({x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 q) < q) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧
      univoqueComponentLeft M t =
        sSup ({x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 q) ∧
      q ≤ univoqueComponentRight M t := by
  let S : Set ℝ := {x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 q
  have hkl_mem : komornikLoretiConst M ∈ S :=
    ⟨mem_univoqueBases_subset_isShiftBoundedBase hM (komornikLoretiConst_mem_univoqueBases hM),
      (one_lt_komornikLoretiConst hM).le, hkl⟩
  have hS_ne : S.Nonempty := ⟨komornikLoretiConst M, hkl_mem⟩
  have hS_bdd : BddAbove S := ⟨q, fun _ hx ↦ hx.2.2.le⟩
  let p₀ : ℝ := sSup S
  have hp₀_sb : IsShiftBoundedBase M p₀ :=
    (isClosed_isShiftBoundedBase hM).closure_subset
      (closure_mono Set.inter_subset_left (csSup_mem_closure hS_ne hS_bdd))
  have hp₀_not_uni : p₀ ∉ univoqueBases M := by
    intro hp₀_uni
    have hp₀_ltM : p₀ < (M : ℝ) + 1 := lt_of_lt_of_le hp₀_lt hqM
    obtain ⟨t₁, ht₁, ht₁_mem⟩ :=
      exists_isAdmissibleBlock_right_mem_Ioo_of_mem_univoqueBases hM hp₀_uni hp₀_ltM hp₀_lt
    have ht₁_S : univoqueComponentRight M t₁ ∈ S :=
      ⟨mem_univoqueBases_subset_isShiftBoundedBase hM
          (univoqueComponentRight_mem_univoqueBases hM ht₁),
        (univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht₁)).1.le,
        ht₁_mem.2⟩
    exact not_lt_of_ge (le_csSup hS_bdd ht₁_S) ht₁_mem.1
  obtain ⟨t, ⟨ht_adm, ht_left⟩, _⟩ :=
    exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase hM hp₀_sb hp₀_not_uni
  have ht_comp : IsComponentBlock t := ⟨ht_adm, by rwa [ht_left]⟩
  refine ⟨t, ht_comp, ht_left, ?_⟩
  by_contra hlt
  have h_S : univoqueComponentRight M t ∈ S :=
    ⟨mem_univoqueBases_subset_isShiftBoundedBase hM
        (univoqueComponentRight_mem_univoqueBases hM ht_adm),
      (univoqueBases_subset_Ioc M (univoqueComponentRight_mem_univoqueBases hM ht_adm)).1.le,
      lt_of_not_ge hlt⟩
  have hle_p₀ : univoqueComponentRight M t ≤ p₀ := le_csSup hS_bdd h_S
  rw [← ht_left] at hle_p₀
  exact not_lt_of_ge hle_p₀ (univoqueComponentLeft_lt_univoqueComponentRight hM ht_adm)

private lemma exists_isComponentBlock_right_eq_of_isAdmissibleBlock {M : ℕ} (hM : 0 < M)
    {t₀ : List (Fin (M + 1))} (ht₀ : IsAdmissibleBlock t₀)
    (hkl : komornikLoretiConst M < univoqueComponentRight M t₀) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧
      univoqueComponentRight M t = univoqueComponentRight M t₀ := by
  set qstar := univoqueComponentRight M t₀
  let S : Set ℝ := {x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 qstar
  have hS_ne : S.Nonempty := ⟨komornikLoretiConst M,
    mem_univoqueBases_subset_isShiftBoundedBase hM (komornikLoretiConst_mem_univoqueBases hM),
    (one_lt_komornikLoretiConst hM).le, hkl⟩
  have hp₀_le_left : sSup S ≤ univoqueComponentLeft M t₀ := by
    refine csSup_le hS_ne fun x hx ↦ ?_
    by_contra hlt
    exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht₀ ⟨lt_of_not_ge hlt, hx.2.2⟩ hx.1
  have hp₀_lt_qstar : sSup S < qstar :=
    lt_of_le_of_lt hp₀_le_left (univoqueComponentLeft_lt_univoqueComponentRight hM ht₀)
  have hqstar_le : qstar ≤ (M : ℝ) + 1 :=
    (univoqueComponentRight_lt_add_one hM ht₀).le
  obtain ⟨t, ht_comp, ht_left, hle⟩ :=
    exists_isComponentBlock_of_sSup_lt hM hkl hqstar_le hp₀_lt_qstar
  refine ⟨t, ht_comp, le_antisymm ?_ hle⟩
  by_contra hlt
  have hqstar_sb : IsShiftBoundedBase M qstar :=
    mem_univoqueBases_subset_isShiftBoundedBase hM
      (univoqueComponentRight_mem_univoqueBases hM ht₀)
  exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht_comp.isAdmissibleBlock
    ⟨ht_left.symm ▸ hp₀_lt_qstar, lt_of_not_ge hlt⟩ hqstar_sb

/-- For any univoque base `q < M + 1` and any `r > q`, there exists a component block `t` whose
right endpoint `univoqueComponentRight M t` lies strictly in `(q, r)`. -/
theorem exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases {M : ℕ} (hM : 0 < M)
    {q r : ℝ} (hq : q ∈ univoqueBases M) (hqM : q < (M : ℝ) + 1) (hqr : q < r) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧ univoqueComponentRight M t ∈ Set.Ioo q r := by
  obtain ⟨t₀, ht₀, ht₀_mem⟩ :=
    exists_isAdmissibleBlock_right_mem_Ioo_of_mem_univoqueBases hM hq hqM hqr
  have hkl : komornikLoretiConst M < univoqueComponentRight M t₀ :=
    lt_of_le_of_lt (komornikLoretiConst_le_of_mem_univoqueBases hM hq) ht₀_mem.1
  obtain ⟨t, ht_comp, heq⟩ :=
    exists_isComponentBlock_right_eq_of_isAdmissibleBlock hM ht₀ hkl
  exact ⟨t, ht_comp, heq ▸ ht₀_mem⟩

/-- Any univoque base `q < M + 1` is the limit of a strictly decreasing sequence of component right
endpoints `univoqueComponentRight M (t n)`. -/
theorem exists_strictAnti_univoqueComponentRight_tendsto {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M) (hqM : q < (M : ℝ) + 1) :
    ∃ t : ℕ → List (Fin (M + 1)),
      (∀ n, IsComponentBlock (t n)) ∧
      StrictAnti (fun n ↦ univoqueComponentRight M (t n)) ∧
      Tendsto (fun n ↦ univoqueComponentRight M (t n)) atTop (𝓝 q) := by
  classical
  let RecPair := {t : List (Fin (M + 1)) // IsComponentBlock t ∧ q < univoqueComponentRight M t}
  let base_ex := exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM hq hqM
    (by linarith : q < q + 1)
  let base : RecPair := ⟨base_ex.choose, base_ex.choose_spec.1, base_ex.choose_spec.2.1⟩
  let step : ℕ → RecPair → RecPair := fun k prev ↦
    let r : ℝ := min (univoqueComponentRight M prev.val) (q + 1 / ((k : ℝ) + 2))
    have hqr : q < r := lt_min prev.property.2 (by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
    let ex := exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM hq hqM hqr
    ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.1⟩
  have hstep_lt : ∀ k prev, univoqueComponentRight M (step k prev).val <
      min (univoqueComponentRight M prev.val) (q + 1 / ((k : ℝ) + 2)) := fun k prev ↦ by
    dsimp only [step]
    let r : ℝ := min (univoqueComponentRight M prev.val) (q + 1 / ((k : ℝ) + 2))
    have hqr : q < r := lt_min prev.property.2 (by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
    exact (exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM hq hqM hqr).choose_spec.2.2
  let seq : ℕ → RecPair := Nat.rec base step
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property.1, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    change univoqueComponentRight M (step n (seq n)).val < univoqueComponentRight M (seq n).val
    exact lt_of_lt_of_le (hstep_lt n (seq n)) (min_le_left _ _)
  · have h_ub : ∀ n : ℕ, univoqueComponentRight M (seq n).val ≤ q + 1 / ((n : ℝ) + 1) := by
      intro n
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_add, div_one]
        exact base_ex.choose_spec.2.2.le
      | succ k =>
        have hle : univoqueComponentRight M (seq (k + 1)).val ≤ q + 1 / ((k : ℝ) + 2) :=
          le_trans (hstep_lt k (seq k)).le (min_le_right _ _)
        push_cast
        rwa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (seq n).property.2.le) h_ub
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Backwards-compatible alias for `exists_strictAnti_univoqueComponentRight_tendsto`. -/
theorem exists_antitone_univoqueComponentRight_tendsto {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M) (hqM : q < (M : ℝ) + 1) :
    ∃ t : ℕ → List (Fin (M + 1)),
      (∀ n, IsComponentBlock (t n)) ∧
      StrictAnti (fun n ↦ univoqueComponentRight M (t n)) ∧
      Tendsto (fun n ↦ univoqueComponentRight M (t n)) atTop (𝓝 q) :=
  exists_strictAnti_univoqueComponentRight_tendsto hM hq hqM

end RightApproximation

/-! ### Left Approximation of Shift-Bounded Bases -/

section LeftApproximation

/-- If `q` is shift-bounded, distinct from `komornikLoretiConst M`, and not equal to any
`univoqueComponentRight M t` for a component block `t`, then every left neighborhood `(p, q)`
contains some component right endpoint `univoqueComponentRight M t`. -/
theorem exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase {M : ℕ} (hM : 0 < M)
    {q p : ℝ} (hq : IsShiftBoundedBase M q) (hq_kl : q ≠ komornikLoretiConst M)
    (hq_right : ∀ t : List (Fin (M + 1)), IsComponentBlock t → q ≠ univoqueComponentRight M t)
    (hp : p < q) :
    ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧ univoqueComponentRight M t ∈ Set.Ioo p q := by
  have hkl_lt : komornikLoretiConst M < q :=
    lt_of_le_of_ne (komornikLoretiConst_le_of_isShiftBoundedBase hM hq) hq_kl.symm
  let S : Set ℝ := {x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 q
  have hS_ne : S.Nonempty := ⟨komornikLoretiConst M,
    mem_univoqueBases_subset_isShiftBoundedBase hM (komornikLoretiConst_mem_univoqueBases hM),
    (one_lt_komornikLoretiConst hM).le, hkl_lt⟩
  have hp₀_eq_q : sSup S = q := by
    refine le_antisymm (csSup_le hS_ne fun _ hx ↦ hx.2.2.le) ?_
    by_contra hnot
    have hp₀_lt_q : sSup S < q := lt_of_not_ge hnot
    obtain ⟨t, ht_comp, ht_left, hle⟩ :=
      exists_isComponentBlock_of_sSup_lt hM hkl_lt
        ((isShiftBoundedBase_def M q).mp hq).1.2 hp₀_lt_q
    have hq_lt_right : q < univoqueComponentRight M t :=
      lt_of_le_of_ne hle (hq_right t ht_comp)
    exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht_comp.isAdmissibleBlock
      ⟨ht_left.symm ▸ hp₀_lt_q, hq_lt_right⟩ hq
  obtain ⟨x, hx_S, hpx⟩ := exists_lt_of_lt_csSup hS_ne (hp₀_eq_q.symm ▸ hp)
  have hx_sb : IsShiftBoundedBase M x := hx_S.1
  have hxq : x < q := hx_S.2.2
  by_cases hx_uni : x ∈ univoqueBases M
  · have hx_ltM : x < (M : ℝ) + 1 := lt_of_lt_of_le hxq ((isShiftBoundedBase_def M q).mp hq).1.2
    obtain ⟨t, ht_comp, ht_mem⟩ :=
      exists_univoqueComponentRight_mem_Ioo_of_mem_univoqueBases hM hx_uni hx_ltM hxq
    exact ⟨t, ht_comp, hpx.trans ht_mem.1, ht_mem.2⟩
  · obtain ⟨t, ⟨ht_adm, ht_left⟩, _⟩ :=
      exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase hM hx_sb hx_uni
    have ht_comp : IsComponentBlock t := ⟨ht_adm, by rwa [ht_left]⟩
    have hq_not_lt : ¬ q < univoqueComponentRight M t := fun hgt ↦
      not_isShiftBoundedBase_of_mem_Ioo_component hM ht_adm ⟨ht_left.symm ▸ hxq, hgt⟩ hq
    have hlt_q : univoqueComponentRight M t < q :=
      lt_of_le_of_ne (le_of_not_gt hq_not_lt) (fun heq ↦ hq_right t ht_comp heq.symm)
    have hpx_r : p < univoqueComponentRight M t :=
      hpx.trans (ht_left ▸ univoqueComponentLeft_lt_univoqueComponentRight hM ht_adm)
    exact ⟨t, ht_comp, hpx_r, hlt_q⟩

/-- Any shift-bounded base `q` that is neither `komornikLoretiConst M` nor a component right
endpoint `univoqueComponentRight M t` is the limit of a strictly increasing sequence of component
right endpoints `univoqueComponentRight M (t n)`. -/
theorem exists_strictMono_univoqueComponentRight_tendsto {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : IsShiftBoundedBase M q) (hq_kl : q ≠ komornikLoretiConst M)
    (hq_right : ∀ t : List (Fin (M + 1)), IsComponentBlock t → q ≠ univoqueComponentRight M t) :
    ∃ t : ℕ → List (Fin (M + 1)),
      (∀ n, IsComponentBlock (t n)) ∧
      StrictMono (fun n ↦ univoqueComponentRight M (t n)) ∧
      Tendsto (fun n ↦ univoqueComponentRight M (t n)) atTop (𝓝 q) := by
  classical
  let RecPair := {t : List (Fin (M + 1)) // IsComponentBlock t ∧ univoqueComponentRight M t < q}
  let base_ex := exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase hM hq hq_kl hq_right
    (by linarith : q - 1 < q)
  let base : RecPair := ⟨base_ex.choose, base_ex.choose_spec.1, base_ex.choose_spec.2.2⟩
  let step : ℕ → RecPair → RecPair := fun k prev ↦
    let p : ℝ := max (univoqueComponentRight M prev.val) (q - 1 / ((k : ℝ) + 2))
    have hpq : p < q := max_lt prev.property.2 (by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
    let ex := exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase hM hq hq_kl hq_right hpq
    ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.2⟩
  have hstep_gt : ∀ (k : ℕ) (prev : RecPair),
      max (univoqueComponentRight M prev.val) (q - 1 / ((k : ℝ) + 2)) <
        univoqueComponentRight M (step k prev).val := fun k prev ↦ by
    dsimp only [step]
    let p : ℝ := max (univoqueComponentRight M prev.val) (q - 1 / ((k : ℝ) + 2))
    have hpq : p < q := max_lt prev.property.2 (by
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith)
    exact (exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase
      hM hq hq_kl hq_right hpq).choose_spec.2.1
  let seq : ℕ → RecPair := Nat.rec base step
  refine ⟨fun n ↦ (seq n).val, fun n ↦ (seq n).property.1, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change univoqueComponentRight M (seq n).val < univoqueComponentRight M (step n (seq n)).val
    exact lt_of_le_of_lt (le_max_left _ _) (hstep_gt n (seq n))
  · have h_lb : ∀ n : ℕ, q - 1 / ((n : ℝ) + 1) ≤ univoqueComponentRight M (seq n).val := by
      intro n
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_add, div_one]
        exact base_ex.choose_spec.2.1.le
      | succ k =>
        have hle : q - 1 / ((k : ℝ) + 2) ≤ univoqueComponentRight M (seq (k + 1)).val :=
          le_trans (le_max_right _ _) (hstep_gt k (seq k)).le
        push_cast
        rwa [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      h_lb (fun n ↦ (seq n).property.2.le)
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end LeftApproximation

/-! ### Closure of Univoque Bases, Complement Components, and Nowhere Density -/

section ClosureAndComponents

/-- The topological closure of `univoqueBases M` in `ℝ` coincides with the set of shift-bounded
bases `{q : ℝ | IsShiftBoundedBase M q}`. -/
theorem closure_univoqueBases_eq_isShiftBoundedBase {M : ℕ} (hM : 0 < M) :
    closure (univoqueBases M) = {q : ℝ | IsShiftBoundedBase M q} := by
  refine subset_antisymm
    (closure_minimal (fun _ hq ↦ mem_univoqueBases_subset_isShiftBoundedBase hM hq)
      (isClosed_isShiftBoundedBase hM))
    fun q hq ↦ ?_
  by_cases hkl : q = komornikLoretiConst M
  · subst hkl
    exact subset_closure (komornikLoretiConst_mem_univoqueBases hM)
  · by_cases hright : ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧ q = univoqueComponentRight M t
    · obtain ⟨t, ht, rfl⟩ := hright
      exact subset_closure (univoqueComponentRight_mem_univoqueBases hM ht.isAdmissibleBlock)
    · push Not at hright
      obtain ⟨t, ht_comp, _, ht_tend⟩ :=
        exists_strictMono_univoqueComponentRight_tendsto hM hq hkl hright
      exact mem_closure_of_tendsto ht_tend
        (Eventually.of_forall fun n ↦
          univoqueComponentRight_mem_univoqueBases hM (ht_comp n).isAdmissibleBlock)

/-- Characterization of membership in `closure (univoqueBases M)` via `IsShiftBoundedBase M`. -/
theorem mem_closure_univoqueBases_iff {M : ℕ} (hM : 0 < M) {q : ℝ} :
    q ∈ closure (univoqueBases M) ↔ IsShiftBoundedBase M q := by
  rw [closure_univoqueBases_eq_isShiftBoundedBase hM]
  rfl

/-- The left endpoint of a component block lies in `closure (univoqueBases M) \ univoqueBases M`. -/
theorem IsComponentBlock.left_mem_closure_diff {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) :
    univoqueComponentLeft M t ∈ closure (univoqueBases M) \ univoqueBases M := by
  have hM : 0 < M := pos_of_isAdmissibleBlock ht.isAdmissibleBlock
  exact ⟨(mem_closure_univoqueBases_iff hM).mpr ht.isShiftBoundedBase_left,
    univoqueComponentLeft_notMem_univoqueBases hM ht.isAdmissibleBlock⟩

/-- The points added when taking the closure of `univoqueBases M` are precisely the left
endpoints `univoqueComponentLeft M t` of component blocks `t`. -/
theorem closure_univoqueBases_diff_eq_range_univoqueComponentLeft {M : ℕ} (hM : 0 < M) :
    closure (univoqueBases M) \ univoqueBases M =
      Set.range fun t : {t : List (Fin (M + 1)) // IsComponentBlock t} ↦
        univoqueComponentLeft M t.val := by
  ext q
  simp only [Set.mem_sdiff, mem_closure_univoqueBases_iff hM, Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨hq_sb, hq_not⟩
    obtain ⟨t, ⟨ht_adm, ht_left⟩, _⟩ :=
      exists_isAdmissibleBlock_left_eq_of_isShiftBoundedBase hM hq_sb hq_not
    exact ⟨t, ⟨ht_adm, by rwa [ht_left]⟩, ht_left⟩
  · rintro ⟨t, ht_comp, rfl⟩
    have hmem := ht_comp.left_mem_closure_diff
    rw [Set.mem_sdiff, mem_closure_univoqueBases_iff hM] at hmem
    exact hmem

/-- The unbounded lower component `(1, komornikLoretiConst M)` is disjoint from every bounded
component `(univoqueComponentLeft M t, univoqueComponentRight M t)`. -/
theorem disjoint_Ioo_komornikLoreti_univoqueComponent {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsComponentBlock t) :
    Disjoint (Set.Ioo (1 : ℝ) (komornikLoretiConst M))
      (Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact absurd (hx1.2.trans ht.komornikLoretiConst_lt_left) (not_lt_of_gt hx2.1)

/-- Distinct component blocks generate pairwise disjoint open intervals
`(univoqueComponentLeft M t, univoqueComponentRight M t)`. -/
theorem pairwiseDisjoint_univoqueComponent_Ioo (M : ℕ) :
    {t : List (Fin (M + 1)) | IsComponentBlock t}.PairwiseDisjoint
      (fun t ↦ Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t)) := by
  intro t₁ ht₁ t₂ ht₂ hne
  dsimp only [Function.onFun]
  have hM : 0 < M := pos_of_isAdmissibleBlock ht₁.isAdmissibleBlock
  have hleft_ne : univoqueComponentLeft M t₁ ≠ univoqueComponentLeft M t₂ := fun heq ↦
    hne (univoqueComponentLeft_injOn M ht₁.isAdmissibleBlock ht₂.isAdmissibleBlock heq)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hleft_ne with h12 | h21
  · exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht₁.isAdmissibleBlock
      ⟨h12, hx₂.1.trans hx₁.2⟩ ht₂.isShiftBoundedBase_left
  · exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht₂.isAdmissibleBlock
      ⟨h21, hx₁.1.trans hx₂.2⟩ ht₁.isShiftBoundedBase_left

/-- Connected component decomposition of `(1, M + 1] \ closure (univoqueBases M)` into
`(1, komornikLoretiConst M)` and the union of intervals
`(univoqueComponentLeft M t, univoqueComponentRight M t)` over all component blocks `t`. -/
theorem Ioc_diff_closure_univoqueBases_eq {M : ℕ} (hM : 0 < M) :
    Set.Ioc (1 : ℝ) ((M : ℝ) + 1) \ closure (univoqueBases M) =
      Set.Ioo (1 : ℝ) (komornikLoretiConst M) ∪
        ⋃ t ∈ {t : List (Fin (M + 1)) | IsComponentBlock t},
          Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t) := by
  ext q
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq,
    mem_closure_univoqueBases_iff hM]
  constructor
  · rintro ⟨hq_Ioc, hq_not⟩
    by_cases hlt_kl : q < komornikLoretiConst M
    · exact Or.inl ⟨hq_Ioc.1, hlt_kl⟩
    · right
      have hkl_lt : komornikLoretiConst M < q := by
        refine lt_of_le_of_ne (le_of_not_gt hlt_kl) fun heq ↦ ?_
        rw [← heq] at hq_not
        exact hq_not (mem_univoqueBases_subset_isShiftBoundedBase hM
          (komornikLoretiConst_mem_univoqueBases hM))
      let S : Set ℝ := {x : ℝ | IsShiftBoundedBase M x} ∩ Set.Ico 1 q
      have hkl_mem : komornikLoretiConst M ∈ S :=
        ⟨mem_univoqueBases_subset_isShiftBoundedBase hM (komornikLoretiConst_mem_univoqueBases hM),
          (one_lt_komornikLoretiConst hM).le, hkl_lt⟩
      have hS_ne : S.Nonempty := ⟨komornikLoretiConst M, hkl_mem⟩
      have hp₀_sb : IsShiftBoundedBase M (sSup S) :=
        (isClosed_isShiftBoundedBase hM).closure_subset
          (closure_mono Set.inter_subset_left
            (csSup_mem_closure hS_ne ⟨q, fun _ hx ↦ hx.2.2.le⟩))
      have hp₀_lt_q : sSup S < q := by
        refine lt_of_le_of_ne (csSup_le hS_ne fun _ hx ↦ hx.2.2.le) fun heq ↦ ?_
        rw [heq] at hp₀_sb
        exact hq_not hp₀_sb
      obtain ⟨t, ht_comp, ht_left, hle⟩ :=
        exists_isComponentBlock_of_sSup_lt hM hkl_lt hq_Ioc.2 hp₀_lt_q
      refine ⟨t, ht_comp, ht_left.symm ▸ hp₀_lt_q, lt_of_le_of_ne hle fun heq ↦ ?_⟩
      have hq_sb := mem_univoqueBases_subset_isShiftBoundedBase hM
        (univoqueComponentRight_mem_univoqueBases hM ht_comp.isAdmissibleBlock)
      rw [← heq] at hq_sb
      exact hq_not hq_sb
  · rintro (⟨hq1, hq_kl⟩ | ⟨t, ht_comp, hq_mem⟩)
    · exact ⟨⟨hq1, hq_kl.le.trans (komornikLoretiConst_lt_add_one hM).le⟩, fun hsb ↦
        not_lt_of_ge (komornikLoretiConst_le_of_isShiftBoundedBase hM hsb) hq_kl⟩
    · have hleft1 := ((isShiftBoundedBase_def M _).mp ht_comp.isShiftBoundedBase_left).1.1
      refine ⟨⟨hleft1.trans hq_mem.1, ?_⟩,
        not_isShiftBoundedBase_of_mem_Ioo_component hM ht_comp.isAdmissibleBlock hq_mem⟩
      exact hq_mem.2.le.trans (univoqueComponentRight_lt_add_one hM ht_comp.isAdmissibleBlock).le

/-- The closure of `univoqueBases M` has empty interior (so `univoqueBases M` is nowhere
dense in `ℝ`). -/
theorem interior_closure_univoqueBases {M : ℕ} (hM : 0 < M) :
    interior (closure (univoqueBases M)) = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq_int
  obtain ⟨a, b, hq_ab, hab_sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hq_int)
  have hq_sb : IsShiftBoundedBase M q :=
    (mem_closure_univoqueBases_iff hM).mp (hab_sub hq_ab)
  by_cases hkl : q = komornikLoretiConst M
  · let x : ℝ := (a + q) / 2
    have hx_def : x = (a + q) / 2 := rfl
    have hx_ab : x ∈ Set.Ioo a b :=
      ⟨by linarith [hq_ab.1, hx_def], by linarith [hq_ab.1, hq_ab.2, hx_def]⟩
    have hx_sb : IsShiftBoundedBase M x := (mem_closure_univoqueBases_iff hM).mp (hab_sub hx_ab)
    have hle := komornikLoretiConst_le_of_isShiftBoundedBase hM hx_sb
    have hx_lt : x < komornikLoretiConst M := by rw [← hkl, hx_def]; linarith [hq_ab.1]
    exact not_lt_of_ge hle hx_lt
  · by_cases hright : ∃ t : List (Fin (M + 1)), IsComponentBlock t ∧ q = univoqueComponentRight M t
    · obtain ⟨t, ht_comp, rfl⟩ := hright
      let x : ℝ := (max a (univoqueComponentLeft M t) + univoqueComponentRight M t) / 2
      have hx_def : x = (max a (univoqueComponentLeft M t) + univoqueComponentRight M t) / 2 := rfl
      have hmax_lt : max a (univoqueComponentLeft M t) < univoqueComponentRight M t :=
        max_lt hq_ab.1
          (univoqueComponentLeft_lt_univoqueComponentRight hM ht_comp.isAdmissibleBlock)
      have hx_ab : x ∈ Set.Ioo a b :=
        ⟨by linarith [le_max_left a (univoqueComponentLeft M t), hmax_lt, hx_def],
          by linarith [hq_ab.2, hmax_lt, hx_def]⟩
      have hx_sb : IsShiftBoundedBase M x := (mem_closure_univoqueBases_iff hM).mp (hab_sub hx_ab)
      have hx_comp : x ∈ Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t) :=
        ⟨by linarith [le_max_right a (univoqueComponentLeft M t), hmax_lt, hx_def],
          by linarith [hmax_lt, hx_def]⟩
      exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht_comp.isAdmissibleBlock hx_comp hx_sb
    · push Not at hright
      obtain ⟨t, ht_comp, ht_mem⟩ :=
        exists_univoqueComponentRight_mem_Ioo_of_isShiftBoundedBase hM hq_sb hkl hright hq_ab.1
      let x : ℝ := (max a (univoqueComponentLeft M t) + univoqueComponentRight M t) / 2
      have hx_def : x = (max a (univoqueComponentLeft M t) + univoqueComponentRight M t) / 2 := rfl
      have hmax_lt : max a (univoqueComponentLeft M t) < univoqueComponentRight M t :=
        max_lt ht_mem.1
          (univoqueComponentLeft_lt_univoqueComponentRight hM ht_comp.isAdmissibleBlock)
      have hx_ab : x ∈ Set.Ioo a b :=
        ⟨by linarith [le_max_left a (univoqueComponentLeft M t), hmax_lt, hx_def],
          by linarith [ht_mem.2, hq_ab.2, hmax_lt, hx_def]⟩
      have hx_sb : IsShiftBoundedBase M x := (mem_closure_univoqueBases_iff hM).mp (hab_sub hx_ab)
      have hx_comp : x ∈ Set.Ioo (univoqueComponentLeft M t) (univoqueComponentRight M t) :=
        ⟨by linarith [le_max_right a (univoqueComponentLeft M t), hmax_lt, hx_def],
          by linarith [hmax_lt, hx_def]⟩
      exact not_isShiftBoundedBase_of_mem_Ioo_component hM ht_comp.isAdmissibleBlock hx_comp hx_sb

end ClosureAndComponents

end PaperLib.Real.BetaExpansion
