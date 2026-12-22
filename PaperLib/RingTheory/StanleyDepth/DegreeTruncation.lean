module

public import PaperLib.RingTheory.StanleyDepth.IntervalPartition

/-!
# Degree-Layer Truncation and Matching for Squarefree Interval Partitions

Combinatorial characterization of `(k + 1 : ℕ∞) ≤ stanleyDepth` for finite Boolean posets and
squarefree monomial subquotients whose elements all have degree at least `k`: an interval partition
of depth at least `k + 1` exists if and only if the degree-`k` layer admits an injective
inclusion-matching into the degree-`(k + 1)` layer.

## Main declarations

- `MvPolynomial.exists_injOn_card_succ_of_isIntervalPartition`,
  `MvPolynomial.isIntervalPartition_of_forall_card_ge_of_injOn`: equivalence between interval
  partitions of depth at least `k + 1` and injective inclusion-matchings from the degree-`k` layer
  to the degree-`(k + 1)` layer when all subsets in `P` have cardinality at least `k`.
- `MvPolynomial.succ_le_stanleyDepth_monomialSubquotient_iff`,
  `MvPolynomial.ncard_card_eq_le_succ_of_le_stanleyDepth`,
  `MvPolynomial.le_stanleyDepth_monomialSubquotient_of_forall_card_ge`: transfer to `stanleyDepth`
  of squarefree monomial subquotients `I / (I ⊓ J)` and layer-size inequality `|P_k| ≤ |P_{k + 1}|`.
- `MvPolynomial.exists_matching_and_not_finThree_rat`: concrete `[Nontrivial]` positive and
  negative matching witnesses on `ℚ[X₀, X₁, X₂]`.

## References

* Dorin Popescu, Andrei Zarojanu, *Depth of some special monomial ideals*, arXiv:1301.5171
  (2013) (source licensed under CC-PDDC).
-/

public section

namespace MvPolynomial

/-! ### 1. Interval partitions and degree-layer inclusion matchings -/

section MatchingCharacterization

variable {σ : Type*}

/-- If every member of `P : Set (Finset σ)` has cardinality at least `k` and `(u, v)` is an
interval partition of `P` with every upper endpoint of cardinality at least `k + 1`, then there is
an injective map `φ` on `{w ∈ P | w.card = k}` such that `φ w ∈ P`, `w ⊆ φ w`, and
`(φ w).card = k + 1`. -/
theorem exists_injOn_card_succ_of_isIntervalPartition
    {P : Set (Finset σ)} {k : ℕ} (hk : ∀ w ∈ P, k ≤ w.card)
    {r : ℕ} {u v : Fin r → Finset σ} (hP : IsIntervalPartition P u v)
    (hdepth : ∀ i : Fin r, k + 1 ≤ (v i).card) :
    ∃ φ : Finset σ → Finset σ,
      Set.InjOn φ {w : Finset σ | w ∈ P ∧ w.card = k} ∧
      ∀ w ∈ P, w.card = k → φ w ∈ P ∧ w ⊆ φ w ∧ (φ w).card = k + 1 := by
  classical
  have hchoice : ∀ w : Finset σ, w ∈ P → w.card = k →
      ∃ i : Fin r, u i = w ∧ ∃ x ∈ v i \ w, insert x w ∈ P ∧ (insert x w).card = k + 1 := by
    intro w hwP hwk
    obtain ⟨i, hi, _⟩ := hP.2 w hwP
    have hui_mem : u i ∈ P := hP.left_mem i
    have hui_le : k ≤ (u i).card := hk (u i) hui_mem
    have hui_eq : u i = w :=
      Finset.eq_of_subset_of_card_le hi.1 (by rw [hwk]; exact hui_le)
    have hlt : w.card < (v i).card := by rw [hwk]; exact hdepth i
    have hdiff : (v i \ w).Nonempty := Finset.sdiff_nonempty.mpr fun hvw ↦
      Nat.not_lt_of_ge (Finset.card_le_card hvw) hlt
    obtain ⟨x, hx⟩ := hdiff
    have hx_mem : x ∈ v i := (Finset.mem_sdiff.mp hx).1
    have hx_not : x ∉ w := (Finset.mem_sdiff.mp hx).2
    have hsub_ins : insert x w ⊆ v i := Finset.insert_subset_iff.mpr ⟨hx_mem, hi.2⟩
    have hins_P : insert x w ∈ P :=
      (hP.1 i).2 (insert x w) (hui_eq ▸ Finset.subset_insert x w) hsub_ins
    refine ⟨i, hui_eq, x, hx, hins_P, ?_⟩
    rw [Finset.card_insert_of_notMem hx_not, hwk]
  let nextOf : Finset σ → Finset σ := fun w ↦
    if h : w ∈ P ∧ w.card = k then
      insert (hchoice w h.1 h.2).choose_spec.2.choose w
    else w
  refine ⟨nextOf, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Set.mem_ofPred_eq] at hw₁ hw₂
    simp only [nextOf, hw₁.1, hw₁.2, hw₂.1, hw₂.2, and_self, ↓reduceDIte] at heq
    set i₁ := (hchoice w₁ hw₁.1 hw₁.2).choose
    set i₂ := (hchoice w₂ hw₂.1 hw₂.2).choose
    have hi₁ := (hchoice w₁ hw₁.1 hw₁.2).choose_spec
    have hi₂ := (hchoice w₂ hw₂.1 hw₂.2).choose_spec
    set x₁ := hi₁.2.choose
    set x₂ := hi₂.2.choose
    have hx₁ := hi₁.2.choose_spec
    have hx₂ := hi₂.2.choose_spec
    have hx₁_v : x₁ ∈ v i₁ := (Finset.mem_sdiff.mp hx₁.1).1
    have hx₂_v : x₂ ∈ v i₂ := (Finset.mem_sdiff.mp hx₂.1).1
    have hmem₁ : insert x₁ w₁ ∈ P := hx₁.2.1
    have hmem_int₁ : u i₁ ⊆ insert x₁ w₁ ∧ insert x₁ w₁ ⊆ v i₁ :=
      ⟨hi₁.1 ▸ Finset.subset_insert x₁ w₁,
        Finset.insert_subset_iff.mpr ⟨hx₁_v, hi₁.1 ▸ (hP.1 i₁).1⟩⟩
    have hmem_int₂ : u i₂ ⊆ insert x₁ w₁ ∧ insert x₁ w₁ ⊆ v i₂ := by
      rw [heq]
      exact ⟨hi₂.1 ▸ Finset.subset_insert x₂ w₂,
        Finset.insert_subset_iff.mpr ⟨hx₂_v, hi₂.1 ▸ (hP.1 i₂).1⟩⟩
    obtain ⟨j, _, hj_uniq⟩ := hP.2 (insert x₁ w₁) hmem₁
    have hij : i₁ = i₂ := (hj_uniq i₁ hmem_int₁).trans (hj_uniq i₂ hmem_int₂).symm
    exact hi₁.1.symm.trans ((congrArg u hij).trans hi₂.1)
  · intro w hwP hwk
    dsimp only [nextOf]
    simp only [hwP, hwk, and_self, ↓reduceDIte]
    have hx := (hchoice w hwP hwk).choose_spec.2.choose_spec
    exact ⟨hx.2.1, Finset.subset_insert _ _, hx.2.2⟩

/-- Conversely, if every member of `P : Set (Finset σ)` (over `[Finite σ]`) has cardinality at
least `k` and there exists an injective inclusion-matching from `{w ∈ P | w.card = k}` into
`{c ∈ P | c.card = k + 1}`, then `P` admits an interval partition `(u, v)` of depth at least
`k + 1`. -/
theorem isIntervalPartition_of_forall_card_ge_of_injOn [Finite σ]
    {P : Set (Finset σ)} {k : ℕ} (hk : ∀ w ∈ P, k ≤ w.card) {φ : Finset σ → Finset σ}
    (hφ_inj : Set.InjOn φ {w : Finset σ | w ∈ P ∧ w.card = k})
    (hφ_mem : ∀ w ∈ P, w.card = k → φ w ∈ P ∧ w ⊆ φ w ∧ (φ w).card = k + 1) :
    ∃ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition P u v ∧ ((k + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v := by
  classical
  cases nonempty_fintype σ
  let Pfin : Finset (Finset σ) := Finset.univ.filter (· ∈ P)
  let Pk : Finset (Finset σ) := Pfin.filter (·.card = k)
  let matched : Finset (Finset σ) := Pk.image φ
  let Prem : Finset (Finset σ) := (Pfin \ Pk) \ matched
  have hPk_sub : ∀ w ∈ Pk, w ∈ P ∧ w.card = k := fun w hw ↦ by
    simp only [Pk, Pfin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hw
  let sumEquiv : Fin (Pk.card + Prem.card) ≃ (↥Pk ⊕ ↥Prem) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr Pk.equivFin.symm Prem.equivFin.symm)
  let u : Fin (Pk.card + Prem.card) → Finset σ := fun i ↦
    match sumEquiv i with
    | Sum.inl w => w.val
    | Sum.inr t => t.val
  let v : Fin (Pk.card + Prem.card) → Finset σ := fun i ↦
    match sumEquiv i with
    | Sum.inl w => φ w.val
    | Sum.inr t => t.val
  have h_in_pair : ∀ w ∈ Pk, ∀ t : Finset σ, w ⊆ t → t ⊆ φ w → t = w ∨ t = φ w := by
    intro w hw t hwt htφ
    obtain ⟨hwP, hwk⟩ := hPk_sub w hw
    have hφc := (hφ_mem w hwP hwk).2.2
    have hc₁ : k ≤ t.card := hwk ▸ Finset.card_le_card hwt
    have hc₂ : t.card ≤ k + 1 := hφc ▸ Finset.card_le_card htφ
    rcases Nat.le_or_eq_of_le_succ hc₂ with hle | heq
    · exact Or.inl (Finset.eq_of_subset_of_card_le hwt (by rw [hwk]; exact hle)).symm
    · exact Or.inr (Finset.eq_of_subset_of_card_le htφ (by rw [hφc, heq]))
  refine ⟨Pk.card + Prem.card, u, v, ?_, le_decompStanleyDepth_iff.mpr fun i ↦ ?_⟩
  · rw [isIntervalPartition_iff]
    refine ⟨fun i ↦ ?_, fun t htP ↦ ?_⟩
    · cases hs : sumEquiv i with
      | inl w =>
        obtain ⟨hwP, hwk⟩ := hPk_sub w.val w.property
        obtain ⟨hφP, hwφ, _⟩ := hφ_mem w.val hwP hwk
        refine ⟨by simp [u, v, hs, hwφ], fun t hwt htφ ↦ ?_⟩
        simp only [u, v, hs] at hwt htφ
        rcases h_in_pair w.val w.property t hwt htφ with rfl | rfl
        · exact hwP
        · exact hφP
      | inr z =>
        have hzP : z.val ∈ P := by
          have hz := z.property
          simp only [Prem, Pfin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and] at hz
          exact hz.1.1
        refine ⟨by simp [u, v, hs], fun t hzt htz ↦ ?_⟩
        simp only [u, v, hs] at hzt htz
        exact Finset.Subset.antisymm htz hzt ▸ hzP
    · have htfin : t ∈ Pfin := Finset.mem_filter.mpr ⟨Finset.mem_univ t, htP⟩
      by_cases htk : t.card = k
      · have htPk : t ∈ Pk := Finset.mem_filter.mpr ⟨htfin, htk⟩
        let i₀ : Fin (Pk.card + Prem.card) := sumEquiv.symm (Sum.inl ⟨t, htPk⟩)
        refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
        · simp only [i₀, u, v, Equiv.apply_symm_apply]
          exact ⟨Finset.Subset.rfl, (hφ_mem t htP htk).2.1⟩
        · cases hs : sumEquiv i with
          | inl w =>
            simp only [u, v, hs] at hi
            rcases h_in_pair w.val w.property t hi.1 hi.2 with rfl | hteq
            · exact sumEquiv.injective (hs.trans (Equiv.apply_symm_apply _ _).symm)
            · exfalso
              obtain ⟨hwP, hwk⟩ := hPk_sub w.val w.property
              have hφc := (hφ_mem w.val hwP hwk).2.2
              rw [hteq] at htk
              omega
          | inr z =>
            simp only [u, v, hs] at hi
            have htz : t = z.val := Finset.Subset.antisymm hi.2 hi.1
            exfalso
            have hz := z.property
            simp only [Prem, Finset.mem_sdiff] at hz
            exact hz.1.2 (htz ▸ htPk)
      · by_cases htm : t ∈ matched
        · obtain ⟨w, hwPk, hwφ⟩ := Finset.mem_image.mp htm
          let i₀ : Fin (Pk.card + Prem.card) := sumEquiv.symm (Sum.inl ⟨w, hwPk⟩)
          refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
          · obtain ⟨hwP, hwk⟩ := hPk_sub w hwPk
            simp only [i₀, u, v, Equiv.apply_symm_apply, ← hwφ]
            exact ⟨(hφ_mem w hwP hwk).2.1, Finset.Subset.rfl⟩
          · cases hs : sumEquiv i with
            | inl w' =>
              simp only [u, v, hs] at hi
              rcases h_in_pair w'.val w'.property t hi.1 hi.2 with rfl | hw't
              · exact absurd (hPk_sub w'.val w'.property).2 htk
              · have hweq : w'.val = w := hφ_inj (hPk_sub w'.val w'.property) (hPk_sub w hwPk)
                  (hw't.symm.trans hwφ.symm)
                exact sumEquiv.injective (hs.trans
                  (by rw [Equiv.apply_symm_apply]; exact congrArg Sum.inl (Subtype.ext hweq)))
            | inr z =>
              simp only [u, v, hs] at hi
              have htz : t = z.val := Finset.Subset.antisymm hi.2 hi.1
              exfalso
              have hz := z.property
              simp only [Prem, Finset.mem_sdiff] at hz
              exact hz.2 (htz ▸ htm)
        · have htPrem : t ∈ Prem := by
            simp only [Prem, Finset.mem_sdiff]
            exact ⟨⟨htfin, fun h ↦ htk (hPk_sub t h).2⟩, htm⟩
          let i₀ : Fin (Pk.card + Prem.card) := sumEquiv.symm (Sum.inr ⟨t, htPrem⟩)
          refine ⟨i₀, ?_, fun i hi ↦ ?_⟩
          · simp [i₀, u, v]
          · cases hs : sumEquiv i with
            | inl w =>
              simp only [u, v, hs] at hi
              rcases h_in_pair w.val w.property t hi.1 hi.2 with rfl | hteq
              · exact absurd (hPk_sub w.val w.property).2 htk
              · exfalso
                exact htm (hteq ▸ Finset.mem_image_of_mem φ w.property)
            | inr z =>
              simp only [u, v, hs] at hi
              have htz : z.val = t := Finset.Subset.antisymm hi.1 hi.2
              exact sumEquiv.injective (hs.trans
                (by rw [Equiv.apply_symm_apply]; exact congrArg Sum.inr (Subtype.ext htz)))
  · cases hs : sumEquiv i with
    | inl w =>
      obtain ⟨hwP, hwk⟩ := hPk_sub w.val w.property
      simp only [v, hs, (hφ_mem w.val hwP hwk).2.2, le_refl]
    | inr z =>
      have hz := z.property
      simp only [Prem, Finset.mem_sdiff] at hz
      have hzPfin := Finset.mem_filter.mp hz.1.1
      have hz_ge : k ≤ z.val.card := hk z.val hzPfin.2
      have hz_ne : z.val.card ≠ k := fun h ↦ hz.1.2 (Finset.mem_filter.mpr ⟨hz.1.1, h⟩)
      simp only [v, hs, Nat.cast_le]
      omega

end MatchingCharacterization

/-! ### 2. Transfer to Stanley depth of squarefree monomial subquotients -/

section SubquotientTransfer

variable {K σ : Type*} [Field K] [Finite σ]

/-- Every squarefree monomial subquotient `I / (I ⊓ J)` whose squarefree elements in `I \ J` all
have degree at least `k` satisfies `(k : ℕ∞) ≤ stanleyDepth (I / (I ⊓ J))`. -/
theorem le_stanleyDepth_monomialSubquotient_of_forall_card_ge
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {k : ℕ}
    (hk : ∀ w : Finset σ, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → k ≤ w.card) :
    (k : ℕ∞) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) := by
  cases nonempty_fintype σ
  obtain ⟨r, u, hP⟩ := exists_isIntervalPartition_singleton
    (Set.toFinite {w : Finset σ | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J})
  refine le_trans ?_ (hP.le_stanleyDepth_monomialSubquotient hJ hI)
  rw [le_decompStanleyDepth_iff]
  intro i
  have hi := hP.left_mem i
  exact Nat.cast_le.mpr (hk (u i) hi.1 hi.2)

/-- Matching characterization of `k + 1 ≤ stanleyDepth (I / (I ⊓ J))` when every squarefree
monomial in `I \ J` has degree at least `k`. -/
theorem succ_le_stanleyDepth_monomialSubquotient_iff
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {k : ℕ}
    (hk : ∀ w : Finset σ, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → k ≤ w.card) :
    ((k + 1 : ℕ) : ℕ∞) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) ↔
      ∃ φ : Finset σ → Finset σ,
        Set.InjOn φ
          {w : Finset σ | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k} ∧
        ∀ w : Finset σ, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → w.card = k →
          squarefreeMonomial K (φ w) ∈ I ∧ squarefreeMonomial K (φ w) ∉ J ∧
            w ⊆ φ w ∧ (φ w).card = k + 1 := by
  classical
  let P : Set (Finset σ) :=
    {w : Finset σ | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
  have hkP : ∀ w ∈ P, k ≤ w.card := fun w hw ↦ hk w hw.1 hw.2
  rw [stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition hJ hI]
  refine ⟨fun hle ↦ ?_, fun ⟨φ, hφ_inj, hφ_mem⟩ ↦ ?_⟩
  · have hex : ∃ (r : ℕ) (u v : Fin r → Finset σ),
        IsIntervalPartition P u v ∧ ((k + 1 : ℕ) : ℕ∞) ≤ decompStanleyDepth v := by
      by_contra! hno
      have hsSup : sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
          IsIntervalPartition P u v ∧ d = decompStanleyDepth v} ≤ (k : ℕ∞) := by
        refine sSup_le ?_
        rintro _ ⟨r, u, v, hP, rfl⟩
        have hlt : decompStanleyDepth v < ((k + 1 : ℕ) : ℕ∞) := hno r u v hP
        cases hd : decompStanleyDepth v with
        | top => rw [hd] at hlt; exact absurd hlt not_top_lt
        | coe n =>
          rw [hd, Nat.cast_lt] at hlt
          exact Nat.cast_le.mpr (Nat.le_of_lt_succ hlt)
      have hlt' : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hle.trans hsSup
      rw [Nat.cast_le] at hlt'
      omega
    obtain ⟨r, u, v, hP, hv⟩ := hex
    rw [le_decompStanleyDepth_iff] at hv
    obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
      exists_injOn_card_succ_of_isIntervalPartition hkP hP fun i ↦ Nat.cast_le.mp (hv i)
    refine ⟨φ, ?_, fun w hwI hwJ hwk ↦ ?_⟩
    · simpa [P, and_assoc] using hφ_inj
    · obtain ⟨hφP, hwφ, hφc⟩ := hφ_mem w ⟨hwI, hwJ⟩ hwk
      exact ⟨hφP.1, hφP.2, hwφ, hφc⟩
  · obtain ⟨r, u, v, hP, hv⟩ := isIntervalPartition_of_forall_card_ge_of_injOn hkP
      (by simpa [P, and_assoc] using hφ_inj)
      fun w hw hwk ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hφ_mem w hw.1 hw.2 hwk
        exact ⟨⟨h1, h2⟩, h3, h4⟩
    exact hv.trans (le_sSup ⟨r, u, v, hP, rfl⟩)

/-- If every squarefree monomial in `I \ J` has degree at least `k` and
`k + 1 ≤ stanleyDepth (I / (I ⊓ J))`, then the degree-`k` squarefree layer has cardinality at most
that of the degree-`(k + 1)` squarefree layer. -/
theorem ncard_card_eq_le_succ_of_le_stanleyDepth
    {I J : Ideal (MvPolynomial σ K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {k : ℕ}
    (hk : ∀ w : Finset σ, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → k ≤ w.card)
    (hs : ((k + 1 : ℕ) : ℕ∞) ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))))) :
    Set.ncard {w : Finset σ |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k} ≤
      Set.ncard {w : Finset σ |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k + 1} := by
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (succ_le_stanleyDepth_monomialSubquotient_iff hI hJ hk).mp hs
  refine Set.ncard_le_ncard_of_injOn φ ?_ hφ_inj (Set.toFinite _)
  intro w ⟨hwI, hwJ, hwk⟩
  obtain ⟨h1, h2, -, h4⟩ := hφ_mem w hwI hwJ hwk
  exact ⟨h1, h2, h4⟩

end SubquotientTransfer

/-! ### 3. Concrete `[Nontrivial]` matching witnesses on `ℚ[X₀, X₁, X₂]` -/

section Witnesses

private lemma mem_span_pair_X_zero_one_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) ↔
      (0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w := by
  have hI : Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0} : Finset (Fin 3)), finsetExp {1}}) := by
    congr 1; ext p
    simp [X, finsetExp_def]
  rw [hI, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
    rcases hα with rfl | rfl
    · left
      have hsub := finsetExp_le_iff.mp hle
      rw [support_finsetExp, Finset.coe_subset] at hsub
      exact hsub (Finset.mem_singleton_self 0)
    · right
      have hsub := finsetExp_le_iff.mp hle
      rw [support_finsetExp, Finset.coe_subset] at hsub
      exact hsub (Finset.mem_singleton_self 1)
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h0 | h1
    · refine ⟨finsetExp ({0} : Finset (Fin 3)), Set.mem_insert _ _, finsetExp_le_iff.mpr ?_⟩
      simpa using h0
    · refine ⟨finsetExp ({1} : Finset (Fin 3)), Set.mem_insert_of_mem _ rfl,
        finsetExp_le_iff.mpr ?_⟩
      simpa using h1

private lemma mem_span_J1_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3))}) ↔
      ({0, 1} : Finset (Fin 3)) ⊆ w := by
  have hJ : Ideal.span ({squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3))}) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1} : Finset (Fin 3))}) := by
    simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hJ, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rw [Set.mem_singleton_iff] at hα
    subst hα
    have hsub := finsetExp_le_iff.mp hle
    rwa [support_finsetExp, Finset.coe_subset] at hsub
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    exact ⟨finsetExp ({0, 1} : Finset (Fin 3)), rfl,
      finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩

private lemma mem_span_J2_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
          squarefreeMonomial ℚ {0, 2}}) ↔
      ({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({0, 2} : Finset (Fin 3)) ⊆ w := by
  have hJ : Ideal.span ({squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
        squarefreeMonomial ℚ {0, 2}}) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1} : Finset (Fin 3)), finsetExp {0, 2}}) := by
    congr 1; ext p
    simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hJ, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
    rcases hα with rfl | rfl
    · left
      have hsub := finsetExp_le_iff.mp hle
      rwa [support_finsetExp, Finset.coe_subset] at hsub
    · right
      have hsub := finsetExp_le_iff.mp hle
      rwa [support_finsetExp, Finset.coe_subset] at hsub
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h1 | h2
    · exact ⟨finsetExp ({0, 1} : Finset (Fin 3)), Set.mem_insert _ _,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩
    · exact ⟨finsetExp ({0, 2} : Finset (Fin 3)), Set.mem_insert_of_mem _ rfl,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩

/-- Concrete `[Nontrivial]` matching witnesses on `ℚ[X₀, X₁, X₂]`: for `I = (X₀, X₁)`, the
subquotient `I / (X₀ X₁)` admits a matching `{0} ↦ {0, 2}, {1} ↦ {1, 2}` giving `2 ≤ sdepth`,
whereas `I / (X₀ X₁, X₀ X₂)` has `|P₁| = 2 > 1 = |P₂|` and hence `sdepth < 2`. -/
theorem exists_matching_and_not_finThree_rat :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0, X 1}
    let J₁ : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {squarefreeMonomial ℚ {0, 1}}
    let J₂ : Ideal (MvPolynomial (Fin 3) ℚ) :=
      Ideal.span {squarefreeMonomial ℚ {0, 1}, squarefreeMonomial ℚ {0, 2}}
    (2 : ℕ∞) ≤ stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece ℚ (Fin 3))
        (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))
      (Submodule.comap (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)).subtype
        (J₁ : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))) ∧
    stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece ℚ (Fin 3))
        (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))
      (Submodule.comap (I : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)).subtype
        (J₂ : Submodule (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)))) < 2 := by
  classical
  intro I J₁ J₂
  have hI : IsSquarefreeMonomialIdeal I := by
    have h : I = Ideal.span ((squarefreeMonomial ℚ) '' {({0} : Finset (Fin 3)), {1}}) := by
      simp [I, squarefreeMonomial_def]
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ₁ : IsSquarefreeMonomialIdeal J₁ := by
    have h : J₁ = Ideal.span ((squarefreeMonomial ℚ) '' {({0, 1} : Finset (Fin 3))}) := by
      simp [J₁]
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ₂ : IsSquarefreeMonomialIdeal J₂ := by
    have h : J₂ = Ideal.span ((squarefreeMonomial ℚ) ''
        {({0, 1} : Finset (Fin 3)), {0, 2}}) := by
      simp [J₂]
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hdeg : ∀ (J : Ideal (MvPolynomial (Fin 3) ℚ)) (w : Finset (Fin 3)),
      squarefreeMonomial ℚ w ∈ I → squarefreeMonomial ℚ w ∉ J → 1 ≤ w.card := by
    intro J w hwI _
    rcases (mem_span_pair_X_zero_one_iff w).mp hwI with h0 | h1
    · exact Finset.card_pos.mpr ⟨0, h0⟩
    · exact Finset.card_pos.mpr ⟨1, h1⟩
  refine ⟨?_, ?_⟩
  · refine (succ_le_stanleyDepth_monomialSubquotient_iff hI hJ₁ (hdeg J₁)).mpr ?_
    refine ⟨fun w ↦ insert 2 w, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun w hwI hwJ hwk ↦ ?_⟩
    · have hw1_2 : (2 : Fin 3) ∉ w₁ := fun h2 ↦ by
        rcases Finset.card_eq_one.mp hw₁.2.2 with ⟨a, rfl⟩
        have ha : a = 2 := (Finset.mem_singleton.mp h2).symm
        subst ha
        have h01 := (mem_span_pair_X_zero_one_iff {2}).mp hw₁.1
        simp at h01
      have hw2_2 : (2 : Fin 3) ∉ w₂ := fun h2 ↦ by
        rcases Finset.card_eq_one.mp hw₂.2.2 with ⟨a, rfl⟩
        have ha : a = 2 := (Finset.mem_singleton.mp h2).symm
        subst ha
        have h01 := (mem_span_pair_X_zero_one_iff {2}).mp hw₂.1
        simp at h01
      have he := congrArg (fun s : Finset (Fin 3) ↦ s.erase 2) heq
      rwa [Finset.erase_insert hw1_2, Finset.erase_insert hw2_2] at he
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hwk
      rcases (mem_span_pair_X_zero_one_iff {a}).mp hwI with ha | ha
      · have ha0 : a = 0 := (Finset.mem_singleton.mp ha).symm
        subst ha0
        refine ⟨(mem_span_pair_X_zero_one_iff _).mpr (Or.inl (by decide)), ?_,
          Finset.subset_insert 2 {0}, by decide⟩
        rw [mem_span_J1_iff]; decide
      · have ha1 : a = 1 := (Finset.mem_singleton.mp ha).symm
        subst ha1
        refine ⟨(mem_span_pair_X_zero_one_iff _).mpr (Or.inr (by decide)), ?_,
          Finset.subset_insert 2 {1}, by decide⟩
        rw [mem_span_J1_iff]; decide
  · by_contra! hge
    have hcard := ncard_card_eq_le_succ_of_le_stanleyDepth hI hJ₂ (hdeg J₂) hge
    have h1 : {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I ∧ squarefreeMonomial ℚ w ∉ J₂ ∧ w.card = 1} =
        ({({0} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))) := by
      ext w
      dsimp only [I, J₂]
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        mem_span_pair_X_zero_one_iff, mem_span_J2_iff]
      refine ⟨fun ⟨h01, _, hwc⟩ ↦ ?_, ?_⟩
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hwc
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp at h01
      · rintro (rfl | rfl)
        · refine ⟨Or.inl (by decide), fun h ↦ ?_, by decide⟩
          rcases h with hsub | hsub <;>
            have hc := Finset.card_le_card hsub <;> revert hc <;> decide
        · refine ⟨Or.inr (by decide), fun h ↦ ?_, by decide⟩
          rcases h with hsub | hsub <;>
            have hc := Finset.card_le_card hsub <;> revert hc <;> decide
    have h2 : {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I ∧ squarefreeMonomial ℚ w ∉ J₂ ∧ w.card = 2} =
        ({({1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
      ext w
      dsimp only [I, J₂]
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_singleton,
        mem_span_pair_X_zero_one_iff, mem_span_J2_iff]
      refine ⟨fun ⟨h01, hnot, hwc⟩ ↦ ?_, ?_⟩
      · by_cases h0 : (0 : Fin 3) ∈ w
        · exfalso
          by_cases h1 : (1 : Fin 3) ∈ w
          · exact hnot (Or.inl (Finset.insert_subset_iff.mpr
              ⟨h0, Finset.singleton_subset_iff.mpr h1⟩))
          · have h2mem : (2 : Fin 3) ∈ w := by
              by_contra h2n
              have hw_sub : w ⊆ {0} := fun x hx ↦ by fin_cases x <;> simp_all
              have hc := Finset.card_le_card hw_sub
              simp only [Finset.card_singleton, hwc] at hc
              omega
            exact hnot (Or.inr (Finset.insert_subset_iff.mpr
              ⟨h0, Finset.singleton_subset_iff.mpr h2mem⟩))
        · have hw_sub : w ⊆ {1, 2} := fun x hx ↦ by fin_cases x <;> simp_all
          exact Finset.eq_of_subset_of_card_le hw_sub (by rw [hwc]; decide)
      · rintro rfl
        refine ⟨Or.inr (by decide), fun h ↦ ?_, by decide⟩
        rcases h with hsub | hsub
        · exact absurd (hsub (by decide) : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) (by decide)
        · exact absurd (hsub (by decide) : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3))) (by decide)
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset] at hcard
    have hc1 : ({({0} : Finset (Fin 3)), {1}} : Finset (Finset (Fin 3))).card = 2 := by decide
    have hc2 : ({({1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))).card = 1 := by decide
    omega

end Witnesses

end MvPolynomial
