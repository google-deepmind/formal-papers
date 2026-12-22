module

public import PaperLib.GroupTheory.RightAngledArtin.ConjugacyReduction

/-!
# Conjugacy Invariance and Power Stability of Cyclically Reduced Elements

For a simple graph `Γ : SimpleGraph V` on an arbitrary vertex type `V`, this module proves that
conjugating a cyclically reduced element in `Γ.RightAngledArtinGroup` never decreases its syllable
length, characterizes cyclically reduced elements via syllable-length minimization over their
conjugacy classes, proves conjugacy invariance of syllable length and vertex support on cyclically
reduced elements, and proves that any element with a cyclically reduced nonzero power is itself
cyclically reduced.

## Main declarations
- `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.syllableLength_le_conj`,
  `SimpleGraph.RightAngledArtinGroup.isCyclicallyReduced_iff_forall_le_syllableLength_conj`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.syllableLength_eq_of_isConj`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.support_eq_of_isConj`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.conj_decomp_of_syllableLength_le`,
  `SimpleGraph.RightAngledArtinGroup.IsCyclicallyReduced.of_zpow`

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section ConjugacyInvariance

variable {V : Type*}

private def invSyl (s : Syllable V) : Syllable V :=
  (s.1, ⟨-s.2.val, neg_ne_zero.mpr s.2.property⟩)

private def invWord (W : List (Syllable V)) : List (Syllable V) :=
  W.reverse.map invSyl

@[simp] private lemma invWord_append (W₁ W₂ : List (Syllable V)) :
    invWord (W₁ ++ W₂) = invWord W₂ ++ invWord W₁ := by
  simp [invWord]

@[simp] private lemma invWord_invWord (W : List (Syllable V)) :
    invWord (invWord W) = W := by
  simp only [invWord, List.map_reverse, List.reverse_reverse, List.map_map]
  exact List.map_id'' (fun ⟨_, _, _⟩ ↦ by ext <;> simp [invSyl]) W

private lemma evalSyllableWord_invWord {Γ : SimpleGraph V} (W : List (Syllable V)) :
    evalSyllableWord Γ (invWord W) = (evalSyllableWord Γ W)⁻¹ := by
  induction W with
  | nil => simp [invWord]
  | cons s W ih =>
    rw [show invWord (s :: W) = invWord W ++ [invSyl s] by simp [invWord],
      evalSyllableWord_append, ih, evalSyllableWord_singleton, evalSyllableWord_cons]
    simp [invSyl, zpow_neg, mul_inv_rev]

private lemma syllableShuffleEquiv_invWord_iff {Γ : SimpleGraph V}
    {W₁ W₂ : List (Syllable V)} :
    SyllableShuffleEquiv Γ (invWord W₁) (invWord W₂) ↔ SyllableShuffleEquiv Γ W₁ W₂ := by
  have fwd {A B : List (Syllable V)} (h : SyllableShuffleEquiv Γ A B) :
      SyllableShuffleEquiv Γ (invWord A) (invWord B) := by
    rw [syllableShuffleEquiv_def] at h
    refine h.rec (fun _ _ ⟨pre, suf, s, t, hadj⟩ ↦ .of_step ?_)
      (fun _ ↦ .refl _) (fun _ _ _ ih ↦ ih.symm) fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂
    simpa [invWord, List.append_assoc] using
      SyllableShuffleStep.swap (invWord suf) (invWord pre) (invSyl t) (invSyl s) hadj.symm
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

private lemma isReducedSyllableWord_invWord_iff {Γ : SimpleGraph V} {W : List (Syllable V)} :
    IsReducedSyllableWord Γ (invWord W) ↔ IsReducedSyllableWord Γ W := by
  have fwd {U : List (Syllable V)} (hU : IsReducedSyllableWord Γ U) :
      IsReducedSyllableWord Γ (invWord U) := by
    rw [isReducedSyllableWord_iff] at hU ⊢
    have hlen : (invWord U).length = U.length := by simp [invWord]
    have hfst (t : ℕ) (ht : t < U.length) : ((invWord U)[t]'(hlen.symm ▸ ht)).1 =
        (U[U.length - 1 - t]'(by omega)).1 := by simp [invWord, invSyl]
    intro i j hij hv
    have hi_lt : i.val < U.length := hlen ▸ i.isLt; have hj_lt : j.val < U.length := hlen ▸ j.isLt
    have hij_nat : i.val < j.val := hij
    have hv' : (U[U.length - 1 - j.val]'(by omega)).1 = (U[U.length - 1 - i.val]'(by omega)).1 :=
      ((hfst j.val hj_lt).symm.trans hv.symm).trans (hfst i.val hi_lt)
    obtain ⟨k', hik', hkj', _⟩ :=
        hU ⟨U.length - 1 - j.val, by omega⟩ ⟨U.length - 1 - i.val, by omega⟩
      (by change U.length - 1 - j.val < U.length - 1 - i.val; omega) hv'
    let k : Fin (invWord U).length := ⟨U.length - 1 - k'.val, by omega⟩
    refine ⟨k, by change i.val < U.length - 1 - k'.val; change k'.val < U.length - 1 -
        i.val at hkj'; omega,
      by change U.length - 1 - k'.val < j.val; change U.length - 1 -
          j.val < k'.val at hik'; omega, ?_⟩
    have hk_eq : ((invWord U)[k]).1 = (U[k']).1 := by
      simpa [k, show U.length - 1 - (U.length - 1 - k'.val) = k'.val by omega] using
        hfst (U.length - 1 - k'.val) (by omega)
    rwa [show ((invWord U)[i]).1 = _ from hfst i.val hi_lt, hk_eq, ← hv']
  exact ⟨fun h ↦ by simpa using fwd h, fwd⟩

private lemma isCyclicallyReducedSyllableWord_invWord_iff {Γ : SimpleGraph V}
    {W : List (Syllable V)} :
    IsCyclicallyReducedSyllableWord Γ (invWord W) ↔ IsCyclicallyReducedSyllableWord Γ W := by
  rw [isCyclicallyReducedSyllableWord_iff, isCyclicallyReducedSyllableWord_iff,
    isReducedSyllableWord_invWord_iff]
  refine and_congr Iff.rfl ⟨fun h W' hsh s t M hW' ↦ ?_, fun h W' hsh s t M hW' ↦ ?_⟩
  · have hsh' : SyllableShuffleEquiv Γ (invWord W) (invWord W') :=
      syllableShuffleEquiv_invWord_iff.mpr hsh
    have hW'' : invWord W' = invSyl t :: invWord M ++ [invSyl s] := by simp [hW', invWord]
    exact (h (invWord W') hsh' (invSyl t) (invSyl s) (invWord M) hW'').symm
  · have hsh' : SyllableShuffleEquiv Γ W (invWord W') := by
      rw [← invWord_invWord W]; exact syllableShuffleEquiv_invWord_iff.mpr hsh
    have hW'' : invWord W' = invSyl t :: invWord M ++ [invSyl s] := by simp [hW', invWord]
    exact (h (invWord W') hsh' (invSyl t) (invSyl s) (invWord M) hW'').symm

private lemma conj_analysis_step {Γ : SimpleGraph V} {W Wh Wh' W₁ : List (Syllable V)}
    {s : Syllable V} (hsh_Wh' : SyllableShuffleEquiv Γ Wh (s :: Wh'))
    (hlen₁ : W₁.length = W.length)
    (heval₁ : evalSyllableWord Γ W₁ =
      (evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ [s])
    (hsupp₁ : support (evalSyllableWord Γ W₁) = support (evalSyllableWord Γ W))
    (hs_mem : s.1 ∈ support (evalSyllableWord Γ W) ∨
      s.1 ∈ {v | ∀ u ∈ support (evalSyllableWord Γ W), Γ.Adj u v})
    (ih : W₁.length ≤ syllableLength ((evalSyllableWord Γ Wh')⁻¹ * evalSyllableWord Γ W₁ *
        evalSyllableWord Γ Wh') ∧
      (syllableLength ((evalSyllableWord Γ Wh')⁻¹ * evalSyllableWord Γ W₁ *
          evalSyllableWord Γ Wh') ≤ W₁.length →
        ∃ c z : Γ.RightAngledArtinGroup,
          c ∈ parabolicSubgroup Γ (support (evalSyllableWord Γ W₁) : Set V) ∧
          z ∈ parabolicSubgroup Γ {v | ∀ u ∈ support (evalSyllableWord Γ W₁), Γ.Adj u v} ∧
          evalSyllableWord Γ Wh' = c * z ∧
          support ((evalSyllableWord Γ Wh')⁻¹ * evalSyllableWord Γ W₁ *
            evalSyllableWord Γ Wh') = support (evalSyllableWord Γ W₁))) :
    W.length ≤ syllableLength ((evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
        evalSyllableWord Γ Wh) ∧
      (syllableLength ((evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
          evalSyllableWord Γ Wh) ≤ W.length →
        ∃ c z : Γ.RightAngledArtinGroup,
          c ∈ parabolicSubgroup Γ (support (evalSyllableWord Γ W) : Set V) ∧
          z ∈ parabolicSubgroup Γ {v | ∀ u ∈ support (evalSyllableWord Γ W), Γ.Adj u v} ∧
          evalSyllableWord Γ Wh = c * z ∧
          support ((evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
            evalSyllableWord Γ Wh) = support (evalSyllableWord Γ W)) := by
  classical
  have hconj_eq : (evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W * evalSyllableWord Γ Wh =
      (evalSyllableWord Γ Wh')⁻¹ * evalSyllableWord Γ W₁ * evalSyllableWord Γ Wh' := by
    rw [hsh_Wh'.evalSyllableWord_eq, show s :: Wh' = [s] ++ Wh' from rfl,
      evalSyllableWord_append, heval₁]
    simp [mul_assoc, mul_inv_rev]
  rw [hconj_eq, ← hlen₁, ← hsupp₁]
  refine ⟨ih.1, fun hle ↦ ?_⟩
  obtain ⟨c', z', hc', hz', hWh'_cz, hsupp_eq⟩ := ih.2 hle
  refine ⟨if s.1 ∈ support (evalSyllableWord Γ W) then evalSyllableWord Γ [s] * c' else c',
    if s.1 ∈ support (evalSyllableWord Γ W) then z' else evalSyllableWord Γ [s] * z',
    ?_, ?_, ?_, hsupp_eq⟩
  · split_ifs with hs_supp
    · exact Subgroup.mul_mem _ (by
        rw [mem_parabolicSubgroup_iff_support_subset, evalSyllableWord_singleton,
          support_raagGen_zpow s.2.property]
        simpa [hsupp₁] using hs_supp) hc'
    · exact hc'
  · split_ifs with hs_supp
    · exact hz'
    · have hsZ : s.1 ∈ {v | ∀ u ∈ support (evalSyllableWord Γ W), Γ.Adj u v} :=
        hs_mem.resolve_left hs_supp
      exact Subgroup.mul_mem _ (by
        rw [mem_parabolicSubgroup_iff_support_subset, evalSyllableWord_singleton,
          support_raagGen_zpow s.2.property]
        simpa [hsupp₁] using hsZ) hz'
  · rw [hsh_Wh'.evalSyllableWord_eq, evalSyllableWord_cons, ← evalSyllableWord_singleton, hWh'_cz]
    split_ifs with hs_supp
    · simp [mul_assoc]
    · have hsZ : s.1 ∈ {v | ∀ u ∈ support (evalSyllableWord Γ W), Γ.Adj u v} :=
        hs_mem.resolve_left hs_supp
      have hc'_supp : (support c' : Set V) ⊆ support (evalSyllableWord Γ W) := by
        rw [← mem_parabolicSubgroup_iff_support_subset, ← hsupp₁]; exact hc'
      have hcomm_sc : Commute (evalSyllableWord Γ [s]) c' := by
        obtain ⟨Wc, hWc, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq c'
        rw [evalSyllableWord_singleton]
        exact commute_raagGen_zpow_evalSyllableWord fun a ha _ ↦
          (hsZ a.1 (Finset.mem_coe.mp (hc'_supp
            ((mem_support_evalSyllableWord_of_isReducedSyllableWord hWc).mpr ⟨a, ha, rfl⟩)))).symm
      rw [← mul_assoc, hcomm_sc.eq, mul_assoc]

private lemma conj_analysis_aux {Γ : SimpleGraph V} :
    ∀ (n : ℕ) (W Wh : List (Syllable V)),
      Wh.length ≤ n →
      IsCyclicallyReducedSyllableWord Γ W →
      IsReducedSyllableWord Γ Wh →
      let g := evalSyllableWord Γ W
      let h := evalSyllableWord Γ Wh
      W.length ≤ syllableLength (h⁻¹ * g * h) ∧
      (syllableLength (h⁻¹ * g * h) ≤ W.length →
        ∃ c z : Γ.RightAngledArtinGroup,
          c ∈ parabolicSubgroup Γ (support g : Set V) ∧
          z ∈ parabolicSubgroup Γ {v | ∀ u ∈ support g, Γ.Adj u v} ∧
          h = c * z ∧
          support (h⁻¹ * g * h) = support g)
  | 0, W, Wh, hlen, hW, _ => by
    have hnil : Wh = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    refine ⟨by simp [syllableLength_evalSyllableWord_of_isReducedSyllableWord
      hW.isReducedSyllableWord], fun _ ↦ ?_⟩
    exact ⟨1, 1, Subgroup.one_mem _, Subgroup.one_mem _, by simp, by simp⟩
  | n + 1, W, Wh, hlen, hW, hWh => by
    rcases eq_or_ne Wh [] with rfl | hWh_ne
    · refine ⟨by simp [syllableLength_evalSyllableWord_of_isReducedSyllableWord
        hW.isReducedSyllableWord], fun _ ↦ ?_⟩
      exact ⟨1, 1, Subgroup.one_mem _, Subgroup.one_mem _, by simp, by simp⟩
    rcases hW.conj_peel_or_syllableLength_gt hWh hWh_ne with
      ⟨s, Wh', hsh_Wh', hWh'_red, hWh'_len, hcond⟩ | hgt
    · have hWh'_le : Wh'.length ≤ n := by omega
      rcases hcond with hcomm_s | ⟨M, hsh_front⟩ | ⟨M, hsh_back⟩
      · refine conj_analysis_step hsh_Wh' rfl ?_ rfl ?_
          (conj_analysis_aux n W Wh' hWh'_le hW hWh'_red)
        · have hcomm : Commute (evalSyllableWord Γ [s]) (evalSyllableWord Γ W) := by
            rw [evalSyllableWord_singleton]
            exact commute_raagGen_zpow_evalSyllableWord fun w hw hne ↦ hcomm_s w hw hne
          rw [mul_assoc (evalSyllableWord Γ [s])⁻¹, ← hcomm.eq, ← mul_assoc, inv_mul_cancel,
            one_mul]
        · by_cases hsW : s.1 ∈ support (evalSyllableWord Γ W)
          · exact Or.inl hsW
          · refine Or.inr fun u hu ↦ ?_
            obtain ⟨w, hwW, rfl⟩ :=
              (mem_support_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord).mp hu
            exact (hcomm_s w hwW fun heq ↦ hsW (heq ▸ hu)).symm
      · have hW₁_cyc : IsCyclicallyReducedSyllableWord Γ (M ++ [s]) :=
          ((hsh_front.isCyclicallyReducedSyllableWord_iff).mp hW).append_singleton_of_cons
        refine conj_analysis_step hsh_Wh'
          (by have := hsh_front.length_eq; simp at this ⊢; omega) ?_ ?_ (Or.inl ?_)
          (conj_analysis_aux n (M ++ [s]) Wh' hWh'_le hW₁_cyc hWh'_red)
        · rw [hsh_front.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_cons,
            ← evalSyllableWord_singleton]
          simp
        · ext v
          rw [mem_support_evalSyllableWord_of_isReducedSyllableWord hW₁_cyc.isReducedSyllableWord,
            hsh_front.evalSyllableWord_eq,
            mem_support_evalSyllableWord_of_isReducedSyllableWord
              ((hsh_front.isReducedSyllableWord_iff).mp hW.isReducedSyllableWord)]
          simp [or_comm]
        · rw [hsh_front.evalSyllableWord_eq,
            mem_support_evalSyllableWord_of_isReducedSyllableWord
              ((hsh_front.isReducedSyllableWord_iff).mp hW.isReducedSyllableWord)]
          exact ⟨s, List.mem_cons_self, rfl⟩
      · have hW₁_cyc : IsCyclicallyReducedSyllableWord Γ (invSyl s :: M) :=
          ((hsh_back.isCyclicallyReducedSyllableWord_iff).mp hW).cons_of_append_singleton
        refine conj_analysis_step hsh_Wh'
          (by have := hsh_back.length_eq; simp at this ⊢; omega) ?_ ?_ (Or.inl ?_)
          (conj_analysis_aux n (invSyl s :: M) Wh' hWh'_le hW₁_cyc hWh'_red)
        · rw [hsh_back.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_cons,
            evalSyllableWord_singleton, evalSyllableWord_singleton, invSyl, zpow_neg]
          simp [mul_assoc]
        · ext v
          rw [mem_support_evalSyllableWord_of_isReducedSyllableWord hW₁_cyc.isReducedSyllableWord,
            hsh_back.evalSyllableWord_eq,
            mem_support_evalSyllableWord_of_isReducedSyllableWord
              ((hsh_back.isReducedSyllableWord_iff).mp hW.isReducedSyllableWord)]
          simp [invSyl, or_comm]
        · rw [hsh_back.evalSyllableWord_eq,
            mem_support_evalSyllableWord_of_isReducedSyllableWord
              ((hsh_back.isReducedSyllableWord_iff).mp hW.isReducedSyllableWord)]
          exact ⟨invSyl s, by simp [invSyl], rfl⟩
    · exact ⟨Nat.le_of_lt hgt, fun hle ↦ (Nat.not_lt.mpr hle hgt).elim⟩

/-- Conjugating a cyclically reduced element never decreases its syllable length. -/
theorem IsCyclicallyReduced.syllableLength_le_conj {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g) (h : Γ.RightAngledArtinGroup) :
    syllableLength g ≤ syllableLength (h⁻¹ * g * h) := by
  obtain ⟨W, hW, rfl⟩ := isCyclicallyReduced_iff.mp hg
  obtain ⟨Wh, hWh, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h
  rw [syllableLength_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord]
  exact (conj_analysis_aux Wh.length W Wh le_rfl hW hWh).1

/-- An element `g` is cyclically reduced iff it minimizes syllable length in its conjugacy class. -/
theorem isCyclicallyReduced_iff_forall_le_syllableLength_conj {Γ : SimpleGraph V}
    {g : Γ.RightAngledArtinGroup} :
    IsCyclicallyReduced Γ g ↔ ∀ h : Γ.RightAngledArtinGroup,
      syllableLength g ≤ syllableLength (h⁻¹ * g * h) := by
  refine ⟨fun hg ↦ hg.syllableLength_le_conj, fun hmin ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq g
  by_cases hcyc : IsCyclicallyReducedSyllableWord Γ W
  · exact isCyclicallyReduced_iff.mpr ⟨W, hcyc, rfl⟩
  · exfalso
    simp only [isCyclicallyReducedSyllableWord_iff, hW, true_and, not_forall, not_not] at hcyc
    obtain ⟨W', hsh, s, t, M, rfl, hst⟩ := hcyc
    let h₀ := Γ.raagGen s.1 ^ s.2.val
    have hx' : h₀⁻¹ * evalSyllableWord Γ W * h₀ =
        evalSyllableWord Γ M * Γ.raagGen s.1 ^ (t.2.val + s.2.val) := by
      rw [hsh.evalSyllableWord_eq]
      simp only [List.cons_append, evalSyllableWord_cons, evalSyllableWord_append,
        evalSyllableWord_nil, mul_one, h₀, hst, mul_assoc, inv_mul_cancel_left]
      rw [← zpow_add]
    have hlt : syllableLength (h₀⁻¹ * evalSyllableWord Γ W * h₀) <
        syllableLength (evalSyllableWord Γ W) := by
      rw [syllableLength_evalSyllableWord_of_isReducedSyllableWord hW, hsh.length_eq]
      simp only [List.length_cons, List.length_append]
      by_cases hsum : t.2.val + s.2.val = 0
      · rw [hx', hsum, zpow_zero, mul_one]
        exact lt_of_le_of_lt (syllableLength_evalSyllableWord_le M) (by omega)
      · have hle : syllableLength (h₀⁻¹ * evalSyllableWord Γ W * h₀) ≤ M.length + 1 := by
          rw [hx', ← evalSyllableWord_singleton Γ (s.1, ⟨t.2.val + s.2.val, hsum⟩),
            ← evalSyllableWord_append]
          exact (syllableLength_evalSyllableWord_le _).trans (by simp)
        omega
    exact Nat.not_le.mpr hlt (hmin h₀)

/-- Conjugate cyclically reduced elements have equal syllable length. -/
theorem IsCyclicallyReduced.syllableLength_eq_of_isConj {Γ : SimpleGraph V}
    {g₁ g₂ : Γ.RightAngledArtinGroup} (hg₁ : IsCyclicallyReduced Γ g₁)
    (hg₂ : IsCyclicallyReduced Γ g₂) (hconj : IsConj g₁ g₂) :
    syllableLength g₁ = syllableLength g₂ := by
  obtain ⟨h, hh⟩ := isConj_iff.mp hconj
  have h1 : syllableLength g₁ ≤ syllableLength g₂ := by
    simpa [← hh] using hg₁.syllableLength_le_conj h⁻¹
  have h2 : syllableLength g₂ ≤ syllableLength g₁ := by
    have hh' : h⁻¹ * g₂ * h = g₁ := by rw [← hh]; simp [mul_assoc]
    simpa [hh'] using hg₂.syllableLength_le_conj h
  exact Nat.le_antisymm h1 h2

/-- Conjugate cyclically reduced elements have identical vertex support. -/
theorem IsCyclicallyReduced.support_eq_of_isConj {Γ : SimpleGraph V}
    {g₁ g₂ : Γ.RightAngledArtinGroup} (hg₁ : IsCyclicallyReduced Γ g₁)
    (hg₂ : IsCyclicallyReduced Γ g₂) (hconj : IsConj g₁ g₂) :
    support g₁ = support g₂ := by
  obtain ⟨h, hh⟩ := isConj_iff.mp hconj
  obtain ⟨W, hW, rfl⟩ := isCyclicallyReduced_iff.mp hg₁
  obtain ⟨Wh, hWh, hWh_eq⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq (h⁻¹)
  have hle : syllableLength ((evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
      evalSyllableWord Γ Wh) ≤ W.length := by
    have hconj_eq : (evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
        evalSyllableWord Γ Wh = g₂ := by
      simpa [hWh_eq] using hh
    rw [hconj_eq, ← syllableLength_evalSyllableWord_of_isReducedSyllableWord
      hW.isReducedSyllableWord]
    exact (hg₁.syllableLength_eq_of_isConj hg₂ hconj).symm.le
  obtain ⟨_, _, _, _, _, hsupp⟩ := (conj_analysis_aux Wh.length W Wh le_rfl hW hWh).2 hle
  have hconj_eq : (evalSyllableWord Γ Wh)⁻¹ * evalSyllableWord Γ W *
      evalSyllableWord Γ Wh = g₂ := by
    simpa [hWh_eq] using hh
  exact hsupp.symm.trans (by rw [hconj_eq])

/-- If conjugation by `h` does not strictly increase the syllable length of a cyclically reduced
element `g`, then `h` factors as `c * z` with `c ∈ parabolicSubgroup Γ (support g)` and
`z ∈ parabolicSubgroup Γ {v | ∀ u ∈ support g, Γ.Adj u v}`. -/
theorem IsCyclicallyReduced.conj_decomp_of_syllableLength_le {Γ : SimpleGraph V}
    {g h : Γ.RightAngledArtinGroup} (hg : IsCyclicallyReduced Γ g)
    (hle : syllableLength (h⁻¹ * g * h) ≤ syllableLength g) :
    ∃ c z : Γ.RightAngledArtinGroup,
      c ∈ parabolicSubgroup Γ (support g : Set V) ∧
      z ∈ parabolicSubgroup Γ {v | ∀ u ∈ support g, Γ.Adj u v} ∧
      h = c * z := by
  obtain ⟨W, hW, rfl⟩ := isCyclicallyReduced_iff.mp hg
  obtain ⟨Wh, hWh, rfl⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq h
  rw [syllableLength_evalSyllableWord_of_isReducedSyllableWord hW.isReducedSyllableWord] at hle
  obtain ⟨c, z, hc, hz, heq, _⟩ := (conj_analysis_aux Wh.length W Wh le_rfl hW hWh).2 hle
  exact ⟨c, z, hc, hz, heq⟩

private lemma of_zpow_pos_aux {Γ : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n) :
    ∀ (m : ℕ) (b₀ : Γ.RightAngledArtinGroup) (Wu : List (Syllable V)),
      Wu.length ≤ m → IsCyclicallyReduced Γ b₀ → IsReducedSyllableWord Γ Wu →
      IsCyclicallyReduced Γ ((evalSyllableWord Γ Wu)⁻¹ * b₀ ^ n * evalSyllableWord Γ Wu) →
      IsCyclicallyReduced Γ ((evalSyllableWord Γ Wu)⁻¹ * b₀ * evalSyllableWord Γ Wu)
  | 0, _, Wu, hm, hb₀, _, _ => by
    have hnil : Wu = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    subst hnil; simpa using hb₀
  | m + 1, b₀, Wu, hm, hb₀, hWu, hbn => by
    rcases eq_or_ne Wu [] with rfl | hWu_ne
    · simpa using hb₀
    obtain ⟨W₀, hW₀, rfl⟩ := isCyclicallyReduced_iff.mp hb₀
    obtain ⟨Wn, hWn, heval_Wn⟩ := isCyclicallyReduced_iff.mp (hb₀.pow n)
    rcases hWn.conj_peel_or_syllableLength_gt hWu hWu_ne with
      ⟨s, Wu', hsh_Wu', hWu'_red, hWu'_len, hcond⟩ | hgt
    · have hWu'_le : Wu'.length ≤ m := by omega
      have hWu_eval : evalSyllableWord Γ Wu = evalSyllableWord Γ [s] * evalSyllableWord Γ Wu' := by
        rw [hsh_Wu'.evalSyllableWord_eq, evalSyllableWord_cons, evalSyllableWord_singleton]
      by_cases hcomm₀ : ∀ w ∈ W₀, w.1 ≠ s.1 → Γ.Adj s.1 w.1
      · have hcomm : Commute (evalSyllableWord Γ [s]) (evalSyllableWord Γ W₀) := by
          rw [evalSyllableWord_singleton]; exact commute_raagGen_zpow_evalSyllableWord hcomm₀
        have hconj_s : (evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W₀ *
            evalSyllableWord Γ [s] = evalSyllableWord Γ W₀ := by
          rw [mul_assoc, ← hcomm.eq, inv_mul_cancel_left]
        have hconj₁ : (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ Wu =
            (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ Wu' := by
          calc (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ Wu
              = (evalSyllableWord Γ Wu')⁻¹ * ((evalSyllableWord Γ [s])⁻¹ *
                  evalSyllableWord Γ W₀ * evalSyllableWord Γ [s]) * evalSyllableWord Γ Wu' := by
                simp [hWu_eval, mul_assoc]
            _ = (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ Wu' := by
                rw [hconj_s]
        have hconjn : (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ ^ n *
            evalSyllableWord Γ Wu =
            (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₀ ^ n * evalSyllableWord Γ Wu' := by
          have hconj_sn : (evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W₀ ^ n *
              evalSyllableWord Γ [s] = evalSyllableWord Γ W₀ ^ n := by
            rw [mul_assoc, ← (hcomm.pow_right n).eq, inv_mul_cancel_left]
          calc (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ ^ n * evalSyllableWord Γ Wu
              = (evalSyllableWord Γ Wu')⁻¹ * ((evalSyllableWord Γ [s])⁻¹ *
                  evalSyllableWord Γ W₀ ^ n * evalSyllableWord Γ [s]) * evalSyllableWord Γ Wu' := by
                simp [hWu_eval, mul_assoc]
            _ = (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₀ ^ n *
                  evalSyllableWord Γ Wu' := by
                rw [hconj_sn]
        rw [hconj₁]
        exact of_zpow_pos_aux hn m (evalSyllableWord Γ W₀) Wu' hWu'_le hb₀ hWu'_red
          (hconjn ▸ hbn)
      · push Not at hcomm₀
        have step_from : ∀ W₁ : List (Syllable V), IsCyclicallyReducedSyllableWord Γ W₁ →
            evalSyllableWord Γ W₁ =
              (evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ [s] →
            IsCyclicallyReduced Γ ((evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ *
              evalSyllableWord Γ Wu) := fun W₁ hW₁ heval₁ ↦ by
          have hb₁ : IsCyclicallyReduced Γ (evalSyllableWord Γ W₁) :=
            isCyclicallyReduced_iff.mpr ⟨W₁, hW₁, rfl⟩
          have hconj₁ : (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ * evalSyllableWord Γ Wu =
              (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₁ * evalSyllableWord Γ Wu' := by
            rw [hWu_eval, heval₁, mul_inv_rev]; simp [mul_assoc]
          have hcp : ((evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W₀ *
              evalSyllableWord Γ [s]) ^ n =
              (evalSyllableWord Γ [s])⁻¹ * evalSyllableWord Γ W₀ ^ n * evalSyllableWord Γ [s] := by
            simpa using conj_pow (a := (evalSyllableWord Γ [s])⁻¹)
              (b := evalSyllableWord Γ W₀) (i := n)
          have hconjn : (evalSyllableWord Γ Wu')⁻¹ * evalSyllableWord Γ W₁ ^ n *
              evalSyllableWord Γ Wu' =
              (evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ W₀ ^ n * evalSyllableWord Γ Wu := by
            rw [heval₁, hcp, hWu_eval, mul_inv_rev]; simp [mul_assoc]
          rw [hconj₁]
          exact of_zpow_pos_aux hn m (evalSyllableWord Γ W₁) Wu' hWu'_le hb₁ hWu'_red
            (hconjn ▸ hbn)
        rcases hcond with hcomm_n | ⟨M, hsh_f⟩ | ⟨M, hsh_b⟩
        · exfalso
          obtain ⟨w, hwW₀, hws, hna⟩ := hcomm₀
          have hw_supp : w.1 ∈ support (evalSyllableWord Γ Wn) := by
            rw [heval_Wn, hb₀.support_pow (by omega),
              mem_support_evalSyllableWord_of_isReducedSyllableWord hW₀.isReducedSyllableWord]
            exact ⟨w, hwW₀, rfl⟩
          obtain ⟨w', hw'Wn, hw'eq⟩ :=
            (mem_support_evalSyllableWord_of_isReducedSyllableWord
              hWn.isReducedSyllableWord).mp hw_supp
          exact hna (hw'eq ▸ hcomm_n w' hw'Wn (hw'eq.symm ▸ hws))
        · obtain ⟨M₀, hsh₀⟩ :=
            hW₀.shuffle_cons_of_pow hWn.isReducedSyllableWord hn heval_Wn hsh_f hcomm₀
          refine step_from (M₀ ++ [s])
            (((hsh₀.isCyclicallyReducedSyllableWord_iff).mp hW₀).append_singleton_of_cons) ?_
          rw [hsh₀.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_cons,
            ← evalSyllableWord_singleton]
          simp
        · have hW₀_rev : IsCyclicallyReducedSyllableWord Γ (invWord W₀) :=
            isCyclicallyReducedSyllableWord_invWord_iff.mpr hW₀
          have hWn_rev : IsReducedSyllableWord Γ (invWord Wn) :=
            isReducedSyllableWord_invWord_iff.mpr hWn.isReducedSyllableWord
          have heval_rev : evalSyllableWord Γ (invWord Wn) =
              evalSyllableWord Γ (invWord W₀) ^ n := by
            rw [evalSyllableWord_invWord, evalSyllableWord_invWord, heval_Wn, inv_pow]
          have hsh_rev : SyllableShuffleEquiv Γ (invWord Wn) (s :: invWord M) := by
            have h1 := syllableShuffleEquiv_invWord_iff.mpr hsh_b
            simpa [invWord, invSyl] using h1
          have hno_rev : ∃ w ∈ invWord W₀, w.1 ≠ s.1 ∧ ¬ Γ.Adj s.1 w.1 := by
            obtain ⟨w, hwW₀, hws, hna⟩ := hcomm₀
            exact ⟨invSyl w, List.mem_map.mpr ⟨w, List.mem_reverse.mpr hwW₀, rfl⟩, hws, hna⟩
          obtain ⟨M₀_rev, hsh₀_rev⟩ :=
            hW₀_rev.shuffle_cons_of_pow hWn_rev hn heval_rev hsh_rev hno_rev
          have hsh₀ : SyllableShuffleEquiv Γ W₀ (invWord M₀_rev ++ [invSyl s]) := by
            rw [← syllableShuffleEquiv_invWord_iff, invWord_append, invWord_invWord]
            simpa [invWord, invSyl] using hsh₀_rev
          refine step_from (invSyl s :: invWord M₀_rev)
            (((hsh₀.isCyclicallyReducedSyllableWord_iff).mp hW₀).cons_of_append_singleton) ?_
          rw [hsh₀.evalSyllableWord_eq, evalSyllableWord_append, evalSyllableWord_cons,
            evalSyllableWord_singleton, evalSyllableWord_singleton, invSyl, zpow_neg]
          simp [mul_assoc]
    · exfalso
      have hconj : IsConj (evalSyllableWord Γ Wn)
          ((evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ Wn * evalSyllableWord Γ Wu) :=
        isConj_iff.mpr ⟨(evalSyllableWord Γ Wu)⁻¹, by simp [mul_assoc]⟩
      have hconj_len : syllableLength ((evalSyllableWord Γ Wu)⁻¹ * evalSyllableWord Γ Wn *
          evalSyllableWord Γ Wu) = Wn.length := by
        rw [← (hb₀.pow n).syllableLength_eq_of_isConj (heval_Wn ▸ hbn) (heval_Wn ▸ hconj),
          ← heval_Wn,
          syllableLength_evalSyllableWord_of_isReducedSyllableWord hWn.isReducedSyllableWord]
      omega

/-- If a nonzero integer power `b ^ t` (`t ≠ 0`) is cyclically reduced, then `b` itself is
cyclically reduced. -/
theorem IsCyclicallyReduced.of_zpow {Γ : SimpleGraph V} {b : Γ.RightAngledArtinGroup} {t : ℤ}
    (hbt : IsCyclicallyReduced Γ (b ^ t)) (ht : t ≠ 0) : IsCyclicallyReduced Γ b := by
  have hn : 1 ≤ t.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr ht)
  have hbn : IsCyclicallyReduced Γ (b ^ t.natAbs) := by
    cases t with
    | ofNat n => simpa using hbt
    | negSucc n =>
      rw [zpow_negSucc] at hbt
      simpa [Int.natAbs_negSucc] using isCyclicallyReduced_inv_iff.mp hbt
  obtain ⟨u, hb₀⟩ := exists_conj_isCyclicallyReduced Γ b
  let b₀ := u⁻¹ * b * u
  obtain ⟨Wu, hWu, hWu_eq⟩ := exists_isReducedSyllableWord_evalSyllableWord_eq (u⁻¹)
  have hb_eq : b = (evalSyllableWord Γ Wu)⁻¹ * b₀ * evalSyllableWord Γ Wu := by
    simp [b₀, hWu_eq, mul_assoc]
  have hcp : ((evalSyllableWord Γ Wu)⁻¹ * b₀ * evalSyllableWord Γ Wu) ^ t.natAbs =
      (evalSyllableWord Γ Wu)⁻¹ * b₀ ^ t.natAbs * evalSyllableWord Γ Wu := by
    simpa using conj_pow (a := (evalSyllableWord Γ Wu)⁻¹) (b := b₀) (i := t.natAbs)
  rw [hb_eq]
  refine of_zpow_pos_aux hn Wu.length b₀ Wu le_rfl hb₀ hWu ?_
  rwa [← hcp, ← hb_eq]

end ConjugacyInvariance

end RightAngledArtinGroup

end SimpleGraph

end
