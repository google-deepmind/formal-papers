module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareCanon

@[expose] public section

/-!
# Branch 2B Tower Reflection for $\Box_\kappa$ in $L$

This file establishes the Branch 2B tower reflection theorems (`branch2B_reflection_eq` for `β = α`
and `branch2B_reflection_lt` for `α < β`), lifting a bounded $\Sigma_1$-elementary submodel
`H ≺_{Σ₁} ⟨jensen α, A_n⟩` (`α₀ = hullSupOrd H < α`) to a collapsed singularizing level `β₀`
whose reduct tower at stage `n = singReductOf β α` coincides with `(α₀, A_n ∩ jensen α₀)`.
-/

namespace ZFSet

universe u

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le α

private lemma pos_add_one (δ : Ordinal.{u}) : 0 < δ + 1 := by
  rw [← Order.succ_eq_add_one]; exact Order.bot_lt_succ δ

/-- For any limit ordinal `α₀`, `StrictHullA ρ A (jensen α₀ ∪ P)` equals the directed union over
`0 < δ < α₀` of `StrictHullA ρ A (jensen δ ∪ P)`. -/
theorem strictHullA_jensen_union_eq_iUnion {ρ α₀ : Ordinal.{u}} {A P : Set ZFSet.{u}}
    (hLim : Order.IsSuccLimit α₀) :
    StrictHullA ρ A ({z | z ∈ jensen α₀} ∪ P) =
      ⋃ γ : {δ : Ordinal.{u} // 0 < δ ∧ δ < α₀},
        StrictHullA ρ A ({z | z ∈ jensen γ.val} ∪ P) := by
  have h1lt : (1 : Ordinal.{u}) < α₀ := by
    rw [← zero_add (1 : Ordinal.{u}), ← Order.succ_eq_add_one]
    exact hLim.succ_lt hLim.bot_lt
  let hNE : Nonempty {δ : Ordinal.{u} // 0 < δ ∧ δ < α₀} := ⟨⟨1, zero_lt_one, h1lt⟩⟩
  have hUnion : ({z | z ∈ jensen α₀} ∪ P) =
      ⋃ γ : {δ : Ordinal.{u} // 0 < δ ∧ δ < α₀}, ({z | z ∈ jensen γ.val} ∪ P) := by
    ext z; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro (hz | hP)
      · rw [jensen_of_isSuccLimit hLim, mem_iUnion] at hz
        obtain ⟨⟨δ, hδα₀⟩, hzδ⟩ := hz
        refine ⟨⟨δ + 1, pos_add_one δ, by
          rw [← Order.succ_eq_add_one]; exact hLim.succ_lt hδα₀⟩,
          Or.inl (jensen_subset_of_le (Order.le_succ δ) hzδ)⟩
      · exact ⟨⟨1, zero_lt_one, h1lt⟩, Or.inr hP⟩
    · rintro ⟨γ, hz | hP⟩
      · exact Or.inl (jensen_subset_of_le γ.property.2.le hz)
      · exact Or.inr hP
  rw [hUnion]
  exact @strictHullA_iUnion_directed _ _ _ hNE _ fun a b ↦
    ⟨⟨max a.val b.val, lt_max_of_lt_left a.property.1, max_lt a.property.2 b.property.2⟩,
      Set.union_subset_union_left _ (fun _ hz ↦ jensen_subset_of_le (le_max_left _ _) hz),
      Set.union_subset_union_left _ (fun _ hz ↦ jensen_subset_of_le (le_max_right _ _) hz)⟩

/-- Helper lemma: if `H ≺_{Σ₁} ⟨jensen α, A_n⟩` is bounded with `α₀ = hullSupOrd H < α`, then
for any stage `j < n` where `(reductTower β j).1 = α`, the hull
`StrictHullA α A_j (jensen α₀ ∪ p_j)` stays inside `jensen α₀`. -/
private lemma same_level_hull_subset_jensen {α β : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α) (hβ : 0 < β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {j : ℕ} (hj : j < singReductOf β α) (hρj : (reductTower β j).1 = α)
    (hρn : (reductTower β (singReductOf β α)).1 = α)
    (hH : IsSigma1SubA α (reductTower β (singReductOf β α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H) (hα₀lt : hullSupOrd H < α) :
    ∀ y, y ∈ StrictHullA α (reductTower β j).2
      ({z | z ∈ jensen (hullSupOrd H)} ∪
        {z | ∃ o ∈ reductParam (reductTower β j).1 (reductTower β j).2, z = o.toZFSet}) →
      y ∈ jensen (hullSupOrd H) := by
  set α₀ := hullSupOrd H
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hα₀M : Ordinal.IsMultIndec α₀ := isMultIndec_hullSupOrd hM hH hα₀lt
  intro y hy
  rw [strictHullA_jensen_union_eq_iUnion hα₀M.isSuccLimit, Set.mem_iUnion] at hy
  obtain ⟨⟨δ, hδPos, hδα₀⟩, hyδ⟩ := hy
  obtain ⟨e, heδ, z, hzα, hDec⟩ := exists_reductDecForm_of_mem_strictHullA hαPos
    (hρj ▸ reductTower_amenable hβ j) hδPos (hδα₀.le.trans hα₀lt.le)
    (hρj ▸ reductParam_lt _ _) hyδ
  obtain ⟨γ, _, hωδγ, hγH⟩ := hullSupOrd_ords_cofinal hαPos hH hα₀lt
    (Ordinal.omega0 * δ) (mul_lt_mul_of_pos_left hδα₀ Ordinal.omega0_pos)
  have heS : e ∈ sStage γ := sStage_subset_of_le hωδγ (sStage_omega0_mul δ ▸ heδ)
  obtain ⟨η₀, hη₀lt, hBnd⟩ := exists_escape_bound_same_level hM hβ hEx hj hρj hρn hH hJ1 hα₀lt hγH
  exact sStage_omega0_mul α₀ ▸
    sStage_subset_of_le (hα₀M.omega0_mul_eq.symm ▸ hη₀lt.le) (hBnd e heS y hyδ.1 z hzα hDec)

/-- Helper lemma: if `j < n`, `(reductTower β j).1 = α`, `(reductTower β₀ j).1 = α₀`, and
`π₀ : ⟨jensen α₀, A₀_j⟩ ≺_{Σ₁} ⟨jensen α, A_j⟩` is the identity on `jensen α₀`, then
`¬ IsSigma1SingA (reductTower β₀ j).1 (reductTower β₀ j).2 α₀`. -/
private lemma not_isSigma1SingA_same_level_of_emb {α β β₀ : Ordinal.{u}} {H : Set ZFSet.{u}}
    {π₀ : ZFSet.{u} → ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α) (hβ : 0 < β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {j : ℕ} (hj : j < singReductOf β α) (hρj : (reductTower β j).1 = α)
    (hρn : (reductTower β (singReductOf β α)).1 = α)
    (hH : IsSigma1SubA α (reductTower β (singReductOf β α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H) (hα₀lt : hullSupOrd H < α)
    (hρ0j : (reductTower β₀ j).1 = hullSupOrd H)
    (hEmbJ : IsSigma1EmbA (reductTower β₀ j).1 (reductTower β₀ j).2
      (reductTower β j).1 (reductTower β j).2 π₀)
    (hIdα₀ : ∀ x ∈ jensen (hullSupOrd H), π₀ x = x) :
    ¬ IsSigma1SingA (reductTower β₀ j).1 (reductTower β₀ j).2 (hullSupOrd H) := by
  set α₀ := hullSupOrd H
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hα₀M : Ordinal.IsMultIndec α₀ := isMultIndec_hullSupOrd hM hH hα₀lt
  intro hSingJ
  obtain ⟨δ, q, hδα₀, hq, hCof⟩ := hSingJ
  have hqLt : ∀ o ∈ q, o < α₀ := fun o ho ↦ hα₀M.omega0_mul_eq ▸ hρ0j ▸ hq o ho
  have hMaxQ : ∃ μ < α₀, δ ≤ μ ∧ ∀ o ∈ q, o < μ := by
    clear hCof hq
    induction q with
    | nil => exact ⟨δ, hδα₀, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons a rest ih =>
      obtain ⟨μ, hμα₀, hδμ, hrest⟩ := ih (fun o ho ↦ hqLt o (by simp [ho]))
      refine ⟨max μ (a + 1), max_lt hμα₀ (by
        rw [← Order.succ_eq_add_one]; exact hα₀M.isSuccLimit.succ_lt (hqLt a (by simp))),
        hδμ.trans (le_max_left _ _), fun o ho ↦ ?_⟩
      rcases List.mem_cons.mp ho with rfl | hmem
      · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le (le_max_right _ _)
      · exact (hrest o hmem).trans_le (le_max_left _ _)
  obtain ⟨μ, hμα₀, hδμ, hqμ⟩ := hMaxQ
  have hμ1lt : μ + 1 < α₀ := by
    rw [← Order.succ_eq_add_one]; exact hα₀M.isSuccLimit.succ_lt hμα₀
  obtain ⟨γ, _, hμγ, hγH⟩ := hullSupOrd_ords_cofinal hαPos hH hα₀lt
    (Ordinal.omega0 * (μ + 1)) (mul_lt_mul_of_pos_left hμ1lt Ordinal.omega0_pos)
  obtain ⟨η₀, hη₀lt, hBnd⟩ := exists_escape_bound_same_level hM hβ hEx hj hρj hρn hH hJ1 hα₀lt hγH
  have hωη₀lt : Ordinal.omega0 * η₀ < α₀ := hα₀M.2 hα₀M.1 hη₀lt
  obtain ⟨η, hηα₀, hη₀η, hηHull⟩ := hCof (Ordinal.omega0 * η₀) hωη₀lt
  have hPush := strictHullA_pushforward hEmbJ ⟨η.toZFSet, hηHull, rfl⟩
  rw [hIdα₀ η.toZFSet (toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hηα₀)), hρj] at hPush
  have hηIn : η.toZFSet ∈ StrictHullA α (reductTower β j).2
      ({z | z ∈ jensen (μ + 1)} ∪
        {z | ∃ o ∈ reductParam (reductTower β j).1 (reductTower β j).2, z = o.toZFSet}) := by
    refine strictHullA_mono (Set.Subset.trans ?_ Set.subset_union_left) hPush
    rintro _ ⟨x, hxX, rfl⟩
    rcases hxX with ⟨ζ, hζδ, rfl⟩ | ⟨o, hoq, rfl⟩
    · have hζlt : ζ < μ + 1 :=
        (hζδ.trans_le hδμ).trans (Order.succ_eq_add_one μ ▸ Order.lt_succ μ)
      rw [hIdα₀ _ (toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ (hζδ.trans hδα₀)))]
      exact toZFSet_mem_jensen_iff.mpr (hζlt.trans_le (le_omega0_mul (μ + 1)))
    · have holt : o < μ + 1 :=
        (hqμ o hoq).trans (Order.succ_eq_add_one μ ▸ Order.lt_succ μ)
      rw [hIdα₀ _ (toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hqLt o hoq))]
      exact toZFSet_mem_jensen_iff.mpr (holt.trans_le (le_omega0_mul (μ + 1)))
  obtain ⟨e, heJ, z, hzα, hDec⟩ := exists_reductDecForm_of_mem_strictHullA hαPos
    (hρj ▸ reductTower_amenable hβ j) (pos_add_one μ) (hμ1lt.le.trans hα₀lt.le)
    (hρj ▸ reductParam_lt _ _) hηIn
  have heS : e ∈ sStage γ := sStage_subset_of_le hμγ (sStage_omega0_mul (μ + 1) ▸ heJ)
  have hηS := hBnd e heS η.toZFSet
    (toZFSet_mem_jensen_iff.mpr (hM.omega0_mul_eq.symm ▸ (hηα₀.trans hα₀lt))) z hzα hDec
  have hηJ : η.toZFSet ∈ jensen η₀ :=
    sStage_omega0_mul η₀ ▸ sStage_subset_of_le (le_omega0_mul η₀) hηS
  exact (toZFSet_mem_jensen_iff.mp hηJ).not_ge hη₀η

/-- **Branch 2B Tower Reflection Theorem (Subcase B1: `β = α` and `n ≥ 0`)**:
for any bounded `H ≺_{Σ₁} ⟨jensen α, A_n⟩` (`α₀ = hullSupOrd H < α`, `jensen 1 ⊆ H`) with
`IsSigma1SingA α₀ (A_n ∩ jensen α₀) α₀`, we have `singLevel α₀ = α₀`, `singReductOf α₀ α₀ = n`,
and `reductTower α₀ n = (α₀, A_n ∩ jensen α₀)`. -/
theorem branch2B_reflection_eq {α : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower α k).1 (reductTower α k).2 α)
    (hρn : (reductTower α (singReductOf α α)).1 = α)
    (hH : IsSigma1SubA α (reductTower α (singReductOf α α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H) (hα₀lt : hullSupOrd H < α)
    (hSing0 : IsSigma1SingA (hullSupOrd H)
      ((reductTower α (singReductOf α α)).2 ∩ {z | z ∈ jensen (hullSupOrd H)}) (hullSupOrd H)) :
    let α₀ := hullSupOrd H
    let n := singReductOf α α
    let A₀ := (reductTower α n).2 ∩ {z | z ∈ jensen α₀}
    Ordinal.IsMultIndec α₀ ∧
    (∃ β', ¬ IsRegularInJensen α₀ (β' + 1)) ∧
    singLevel α₀ = α₀ ∧
    singReductOf α₀ α₀ = n ∧
    reductTower α₀ n = (α₀, A₀) := by
  set α₀ := hullSupOrd H
  set n := singReductOf α α
  set An := (reductTower α n).2
  set A₀ : Set ZFSet.{u} := An ∩ {z | z ∈ jensen α₀}
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hα₀M : Ordinal.IsMultIndec α₀ := isMultIndec_hullSupOrd hM hH hα₀lt
  have hα₀Pos : 0 < α₀ := Ordinal.omega0_pos.trans hα₀M.1
  have hA₀am : IsAmenable α₀ A₀ := isAmenable_inter_hullSupOrd hαPos
    (hρn ▸ reductTower_amenable hαPos n) (by simpa [hρn] using hH) (by simpa [hρn] using hα₀lt)
  cases hn : n with
  | zero =>
    have hA₀e : A₀ = ∅ := by
      ext z; simp only [A₀, An, hn, reductTower_zero, Set.empty_inter]
    have hNotReg : ¬ IsRegularInJensen α₀ (α₀ + 1) := by
      refine exists_not_isRegularInJensen_succ_of_isSigma1SingA hα₀M hα₀Pos 0 ?_
      rw [reductTower_zero, ← hA₀e]; exact hSing0
    have hSingLv : singLevel α₀ = α₀ :=
      le_antisymm (csInf_le' hNotReg) (singLevel_spec hα₀M ⟨α₀, hNotReg⟩).2.2.1
    have hSingRed : singReductOf α₀ α₀ = 0 := by
      have hEx0 : ∃ k, IsSigma1SingA (reductTower α₀ k).1 (reductTower α₀ k).2 α₀ :=
        ⟨0, by rw [reductTower_zero, ← hA₀e]; exact hSing0⟩
      by_contra hne
      have h0lt : 0 < singReductOf α₀ α₀ := Nat.pos_of_ne_zero hne
      exact (singReductOf_spec hEx0).2 0 h0lt (by rw [reductTower_zero, ← hA₀e]; exact hSing0)
    exact ⟨hα₀M, ⟨α₀, hNotReg⟩, hSingLv, hSingRed, by
      rw [reductTower_zero, ← hA₀e]; simp [A₀, An, hn]⟩
  | succ k =>
    have hIdEmb : IsSigma1EmbA α₀ A₀ α₀ A₀ id := ⟨fun _ h ↦ h, fun _ _ _ _ ↦ Iff.rfl⟩
    obtain ⟨β0, π₀, hβ0pos, hβ0le, hπ₀, hTowN, hAgree, hEmb, hMap, hRan⟩ :=
      exists_iterated_upward_extension_succ_ranges (β := α) hαPos k hα₀Pos
        (by rw [← hn, hρn]; exact hα₀lt.le) (by rw [← hn]) hA₀am hα₀Pos hA₀am.1 hIdEmb
    have hρjEq : ∀ j ≤ n, (reductTower α j).1 = α := fun j hj ↦
      le_antisymm (by simpa [reductTower_zero] using reductTower_le hαPos (Nat.zero_le j))
        (hρn.symm.le.trans (reductTower_le hαPos hj))
    have hIdα₀ : ∀ x ∈ jensen α₀, π₀ x = x := fun x hx ↦ (hAgree x hx).2
    have hDown : ∀ d ≤ n, (reductTower β0 (n - d)).1 = α₀ := by
      intro d
      induction d with
      | zero => intro _; rw [Nat.sub_zero, hn, hTowN]
      | succ d ih =>
        intro hd1
        have hNext : (reductTower β0 (n - d)).1 = α₀ := ih (Nat.le_of_succ_le hd1)
        set j := n - (d + 1)
        have hjLt : j < n := Nat.sub_lt (by omega) (Nat.succ_pos d)
        have hj1Eq : j + 1 = n - d := by omega
        have hjLeK : j ≤ k := by omega
        have hRanJ := hRan j hjLeK
        rw [hj1Eq, hNext] at hRanJ
        have hImgId : π₀ '' {z | z ∈ jensen α₀} = {z | z ∈ jensen α₀} := by
          ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hIdα₀ x hx], fun hw ↦ ⟨w, hw, hIdα₀ w hw⟩⟩
        rw [hImgId, hρjEq j hjLt.le] at hRanJ
        have hSubα₀ := same_level_hull_subset_jensen hM hαPos hEx hjLt (hρjEq j hjLt.le) hρn
          hH hJ1 hα₀lt
        rw [hρjEq j hjLt.le] at hSubα₀
        have hρ0jLe : (reductTower β0 j).1 ≤ α₀ := by
          by_contra hgt
          have hα₀lt' : α₀ < (reductTower β0 j).1 := lt_of_not_ge hgt
          have hα₀J : α₀.toZFSet ∈ jensen (reductTower β0 j).1 :=
            toZFSet_mem_jensen_iff.mpr (hα₀lt'.trans_le (le_omega0_mul _))
          have hπIn : π₀ α₀.toZFSet ∈ jensen α₀ := hSubα₀ _ ((hRanJ _).mp ⟨α₀.toZFSet, hα₀J, rfl⟩)
          have hMapR := (hEmb j hjLeK).map_rank_toZFSet (reductTower_pos hβ0pos j)
            (hα₀lt'.trans_le (le_omega0_mul _))
          have h1 := (hEmb j hjLeK).ord_le_map (reductTower_pos hβ0pos j)
            (hα₀lt'.trans_le (le_omega0_mul _)) hMapR.2.symm
          have h2 : (π₀ α₀.toZFSet).rank < α₀ := by
            rw [← hMapR.2] at hπIn
            have h := toZFSet_mem_jensen_iff.mp hπIn
            rwa [hα₀M.omega0_mul_eq] at h
          exact h2.not_ge h1
        exact le_antisymm hρ0jLe (hNext ▸ hj1Eq ▸ reductTower_le_succ hβ0pos j)
    have hβ0Eq : β0 = α₀ := by
      have h0 := hDown n le_rfl
      rw [Nat.sub_self, reductTower_zero] at h0; exact h0
    subst hβ0Eq
    have hNotReg : ¬ IsRegularInJensen α₀ (α₀ + 1) := by
      refine exists_not_isRegularInJensen_succ_of_isSigma1SingA hα₀M hα₀Pos n ?_
      rw [hn, hTowN]; exact hSing0
    have hSingLv : singLevel α₀ = α₀ :=
      le_antisymm (csInf_le' hNotReg) (singLevel_spec hα₀M ⟨α₀, hNotReg⟩).2.2.1
    have hNoSing : ∀ j < n, ¬ IsSigma1SingA (reductTower α₀ j).1 (reductTower α₀ j).2 α₀ := by
      intro j hj
      have hρ0j : (reductTower α₀ j).1 = α₀ := by
        have h1 := hDown (n - j) (Nat.sub_le n j)
        rwa [Nat.sub_sub_self hj.le] at h1
      exact not_isSigma1SingA_same_level_of_emb hM hαPos hEx hj (hρjEq j hj.le) hρn
        hH hJ1 hα₀lt hρ0j (hEmb j (by omega)) hIdα₀
    have hSingRed : singReductOf α₀ α₀ = n := by
      have hEx0 : ∃ m, IsSigma1SingA (reductTower α₀ m).1 (reductTower α₀ m).2 α₀ :=
        ⟨n, by rw [hn, hTowN]; exact hSing0⟩
      refine le_antisymm ?_ ?_
      · by_contra hgt
        exact (singReductOf_spec hEx0).2 n (lt_of_not_ge hgt) (by rw [hn, hTowN]; exact hSing0)
      · by_contra hlt
        exact hNoSing (singReductOf α₀ α₀) (lt_of_not_ge hlt) (singReductOf_spec hEx0).1
    exact ⟨hα₀M, ⟨α₀, hNotReg⟩, hSingLv, hSingRed.trans hn, by
      rw [hTowN]; simp [A₀, An, hn]⟩

/-- **Branch 2B Tower Reflection Theorem (Subcase B2: `α < β`, drop stage `jStar < n`)**:
lifts `id : ⟨jensen α₀, A_n ∩ jensen α₀⟩ → ⟨jensen α₀, A_n ∩ jensen α₀⟩` to
`π₀ : jensen β₀ ≺_{Σ₁} jensen β` with `singLevel α₀ = β₀`, `singReductOf β₀ α₀ = n`,
`reductTower β₀ n = (α₀, A_n ∩ jensen α₀)`, `(reductTower β₀ j).1 = α₀` for `jStar < j ≤ n`,
`α₀ < (reductTower β₀ jStar).1`, and `π₀ α₀.toZFSet = α.toZFSet`. -/
theorem branch2B_reflection_lt {α β : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : Ordinal.IsMultIndec α) (hβ : 0 < β) (hReg : IsRegularInJensen α β)
    (hEx : ∃ k : ℕ, IsSigma1SingA (reductTower β k).1 (reductTower β k).2 α)
    {jStar : ℕ} (hjStar : jStar < singReductOf β α)
    (hDrop : (reductTower β (jStar + 1)).1 = α) (hLt : α < (reductTower β jStar).1)
    (hρn : (reductTower β (singReductOf β α)).1 = α)
    {Q₀ : List Ordinal.{u}}
    (hαGen : α.toZFSet ∈ StrictHullA (reductTower β jStar).1 (reductTower β jStar).2
      ({z | ∃ o ∈ Q₀, z = o.toZFSet} ∪
        {z | ∃ o ∈ reductParam (reductTower β jStar).1 (reductTower β jStar).2, z = o.toZFSet}))
    (hH : IsSigma1SubA α (reductTower β (singReductOf β α)).2 H)
    (hJ1 : ∀ w ∈ jensen (1 : Ordinal.{u}), w ∈ H)
    (hQ₀H : ordListToTuple Q₀ ∈ H) (hQ₀lt : ∀ o ∈ Q₀, o < hullSupOrd H)
    (hα₀lt : hullSupOrd H < α)
    (hSing0 : IsSigma1SingA (hullSupOrd H)
      ((reductTower β (singReductOf β α)).2 ∩ {z | z ∈ jensen (hullSupOrd H)}) (hullSupOrd H)) :
    let α₀ := hullSupOrd H
    let n := singReductOf β α
    let A₀ := (reductTower β n).2 ∩ {z | z ∈ jensen α₀}
    ∃ (β₀ : Ordinal.{u}) (π₀ : ZFSet.{u} → ZFSet.{u}),
      Ordinal.IsMultIndec α₀ ∧ 0 < β₀ ∧ α₀ < β₀ ∧
      (∃ β', ¬ IsRegularInJensen α₀ (β' + 1)) ∧
      singLevel α₀ = β₀ ∧
      singReductOf β₀ α₀ = n ∧
      reductTower β₀ n = (α₀, A₀) ∧
      (∀ j, jStar < j → j ≤ n → (reductTower β₀ j).1 = α₀) ∧
      α₀ < (reductTower β₀ jStar).1 ∧
      IsSigma1EmbA (reductTower β₀ jStar).1 (reductTower β₀ jStar).2
        (reductTower β jStar).1 (reductTower β jStar).2 π₀ ∧
      mapOrdList π₀ (reductParam (reductTower β₀ jStar).1 (reductTower β₀ jStar).2) =
        reductParam (reductTower β jStar).1 (reductTower β jStar).2 ∧
      (∀ x ∈ jensen α₀, π₀ x = x) ∧
      π₀ α₀.toZFSet = α.toZFSet := by
  set α₀ := hullSupOrd H
  set n := singReductOf β α
  set An := (reductTower β n).2
  set A₀ : Set ZFSet.{u} := An ∩ {z | z ∈ jensen α₀}
  have hαPos : 0 < α := Ordinal.omega0_pos.trans hM.1
  have hα₀M : Ordinal.IsMultIndec α₀ := isMultIndec_hullSupOrd hM hH hα₀lt
  have hα₀Pos : 0 < α₀ := Ordinal.omega0_pos.trans hα₀M.1
  have hA₀am : IsAmenable α₀ A₀ := isAmenable_inter_hullSupOrd hαPos
    (hρn ▸ reductTower_amenable hβ n) hH hα₀lt
  obtain ⟨k, hn⟩ : ∃ k : ℕ, n = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hIdEmb : IsSigma1EmbA α₀ A₀ α₀ A₀ id := ⟨fun _ h ↦ h, fun _ _ _ _ ↦ Iff.rfl⟩
  obtain ⟨β₀, π₀, hβ₀pos, hβ₀le, hπ₀, hTowN, hAgree, hEmb, hMap, hRan⟩ :=
    exists_iterated_upward_extension_succ_ranges (β := β) hβ k hα₀Pos
      (by rw [← hn, hρn]; exact hα₀lt.le) (by rw [← hn]) hA₀am hα₀Pos hA₀am.1 hIdEmb
  have hρjEq : ∀ j, jStar < j → j ≤ n → (reductTower β j).1 = α := fun j h1 h2 ↦
    le_antisymm (hDrop ▸ reductTower_le hβ (Nat.succ_le_of_lt h1))
      (hρn.symm.le.trans (reductTower_le hβ h2))
  have hIdα₀ : ∀ x ∈ jensen α₀, π₀ x = x := fun x hx ↦ (hAgree x hx).2
  have hImgId : π₀ '' {z | z ∈ jensen α₀} = {z | z ∈ jensen α₀} := by
    ext w; simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hIdα₀ x hx], fun hw ↦ ⟨w, hw, hIdα₀ w hw⟩⟩
  have hDown : ∀ d ≤ n - (jStar + 1), (reductTower β₀ (n - d)).1 = α₀ := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.sub_zero, hn, hTowN]
    | succ d ih =>
      intro hd1
      have hNext : (reductTower β₀ (n - d)).1 = α₀ := ih (Nat.le_of_succ_le hd1)
      set j := n - (d + 1)
      have hjGt : jStar < j := by omega
      have hjLt : j < n := by omega
      have hj1Eq : j + 1 = n - d := by omega
      have hjLeK : j ≤ k := by omega
      have hRanJ := hRan j hjLeK
      rw [hj1Eq, hNext, hImgId, hρjEq j hjGt hjLt.le] at hRanJ
      have hSubα₀ := same_level_hull_subset_jensen hM hβ hEx hjLt (hρjEq j hjGt hjLt.le) hρn
        hH hJ1 hα₀lt
      rw [hρjEq j hjGt hjLt.le] at hSubα₀
      have hρ0jLe : (reductTower β₀ j).1 ≤ α₀ := by
        by_contra hgt
        have hα₀lt' : α₀ < (reductTower β₀ j).1 := lt_of_not_ge hgt
        have hα₀J : α₀.toZFSet ∈ jensen (reductTower β₀ j).1 :=
          toZFSet_mem_jensen_iff.mpr (hα₀lt'.trans_le (le_omega0_mul _))
        have hπIn : π₀ α₀.toZFSet ∈ jensen α₀ := hSubα₀ _ ((hRanJ _).mp ⟨α₀.toZFSet, hα₀J, rfl⟩)
        have hMapR := (hEmb j hjLeK).map_rank_toZFSet (reductTower_pos hβ₀pos j)
          (hα₀lt'.trans_le (le_omega0_mul _))
        have h1 := (hEmb j hjLeK).ord_le_map (reductTower_pos hβ₀pos j)
          (hα₀lt'.trans_le (le_omega0_mul _)) hMapR.2.symm
        have h2 : (π₀ α₀.toZFSet).rank < α₀ := by
          rw [← hMapR.2] at hπIn
          have h := toZFSet_mem_jensen_iff.mp hπIn
          rwa [hα₀M.omega0_mul_eq] at h
        exact h2.not_ge h1
      exact le_antisymm hρ0jLe (hNext ▸ hj1Eq ▸ reductTower_le_succ hβ₀pos j)
  have hAbove : ∀ j, jStar < j → j ≤ n → (reductTower β₀ j).1 = α₀ := fun j h1 h2 ↦ by
    have hd := hDown (n - j) (by omega)
    rwa [Nat.sub_sub_self h2] at hd
  have hDrop0 : (reductTower β₀ (jStar + 1)).1 = α₀ := hAbove (jStar + 1) (Nat.lt_succ_self _)
    (Nat.succ_le_of_lt hjStar)
  have hRanS := hRan jStar (by omega)
  rw [hDrop0, hImgId] at hRanS
  have hαInRan : α.toZFSet ∈ StrictHullA (reductTower β jStar).1 (reductTower β jStar).2
      ({z | z ∈ jensen α₀} ∪ {z | ∃ o ∈ reductParam (reductTower β jStar).1
        (reductTower β jStar).2, z = o.toZFSet}) := by
    refine strictHullA_mono (Set.union_subset_union_left _ ?_) hαGen
    rintro z ⟨o, hoQ, rfl⟩
    exact toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hQ₀lt o hoQ)
  obtain ⟨x_α, hx_αJ, hπx_α⟩ := (hRanS α.toZFSet).mpr hαInRan
  have hEmbS := hEmb jStar (by omega)
  have hρ0sPos : 0 < (reductTower β₀ jStar).1 := reductTower_pos hβ₀pos jStar
  have hx_αOrd : x_α.IsOrdinal := by
    have h1 : d0AIsOrdinal.{u}.Eval (reductTower β jStar).2 ![π₀ x_α] := by
      rw [hπx_α]; exact (eval_d0A_isOrdinal _).mpr (isOrdinal_toZFSet α)
    have hcomp : π₀ ∘ ![x_α] = ![π₀ x_α] := funext fun i ↦ by match i with | 0 => rfl
    rw [← hcomp] at h1
    exact (eval_d0A_isOrdinal _).mp ((hEmbS.eval_delta0 hρ0sPos d0AIsOrdinal
      (fun i ↦ by match i with | 0 => exact hx_αJ)).mpr h1)
  obtain ⟨γ_α, hγEq⟩ : ∃ γ_α : Ordinal.{u}, γ_α.toZFSet = x_α := ⟨x_α.rank, hx_αOrd.toZFSet_rank_eq⟩
  subst hγEq
  have hRanInter : ∀ o < α, o.toZFSet ∈ StrictHullA (reductTower β jStar).1 (reductTower β jStar).2
      ({z | z ∈ jensen α₀} ∪ {z | ∃ o' ∈ reductParam (reductTower β jStar).1
        (reductTower β jStar).2, z = o'.toZFSet}) → o < α₀ := by
    intro o hoα hoRan
    rw [strictHullA_jensen_union_eq_iUnion hα₀M.isSuccLimit, Set.mem_iUnion] at hoRan
    obtain ⟨⟨δ, hδPos, hδα₀⟩, hoδ⟩ := hoRan
    obtain ⟨e, heδ, z, hzS, hDec⟩ := exists_reductDecForm_of_mem_strictHullA
      (reductTower_pos hβ jStar) (reductTower_amenable hβ jStar) hδPos
      (hδα₀.le.trans (hα₀lt.le.trans hLt.le)) (reductParam_lt _ _) hoδ
    obtain ⟨γ, _, hωδγ, hγH⟩ := hullSupOrd_ords_cofinal hαPos hH hα₀lt
      (Ordinal.omega0 * δ) (mul_lt_mul_of_pos_left hδα₀ Ordinal.omega0_pos)
    have heS : e ∈ sStage γ := sStage_subset_of_le hωδγ (sStage_omega0_mul δ ▸ heδ)
    obtain ⟨η₀, hη₀lt, hBnd⟩ := exists_escape_bound_drop_level hM hβ hEx hjStar hLt hρn
      hαGen hH hJ1 hQ₀H hα₀lt hγH
    exact (hBnd e heS o hoα z hzS hDec).trans hη₀lt
  have hγ_αEq : γ_α = α₀ := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hα₀ltγ : α₀ < γ_α := lt_of_not_ge hgt
      have h1 : α₀.toZFSet ∈ γ_α.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hα₀ltγ
      have hα₀J : α₀.toZFSet ∈ jensen (reductTower β₀ jStar).1 :=
        (isTransitive_jensen _).mem_trans h1 hx_αJ
      have h2 : π₀ α₀.toZFSet ∈ α.toZFSet :=
        hπx_α ▸ (hEmbS.mem_iff hρ0sPos hα₀J hx_αJ).mp h1
      obtain ⟨o, hoα, hπEq⟩ := Ordinal.mem_toZFSet_iff.mp h2
      have hoα₀ : o < α₀ := hRanInter o hoα ((hRanS o.toZFSet).mp ⟨α₀.toZFSet, hα₀J, hπEq.symm⟩)
      have hoJ : o.toZFSet ∈ jensen (reductTower β₀ jStar).1 :=
        jensen_subset_of_le (hDrop0 ▸ reductTower_le_succ hβ₀pos jStar)
          (toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hoα₀))
      have hEq : α₀.toZFSet = o.toZFSet := hEmbS.inj hρ0sPos hα₀J hoJ
        (hπEq.symm.trans (hIdα₀ o.toZFSet (toZFSet_mem_jensen_iff.mpr
          (hα₀M.omega0_mul_eq.symm ▸ hoα₀))).symm)
      exact hoα₀.ne' (Ordinal.toZFSet_injective hEq)
    · by_contra hlt
      have hγlt : γ_α < α₀ := lt_of_not_ge hlt
      have hγJ : γ_α.toZFSet ∈ jensen α₀ :=
        toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hγlt)
      have hEq : γ_α.toZFSet = α.toZFSet := (hIdα₀ _ hγJ).symm.trans hπx_α
      exact (hγlt.trans hα₀lt).ne (Ordinal.toZFSet_injective hEq)
  subst hγ_αEq
  have hα₀LtS : α₀ < (reductTower β₀ jStar).1 := by
    have h1 := toZFSet_mem_jensen_iff.mp hx_αJ
    by_contra hge
    have h2 : Ordinal.omega0 * (reductTower β₀ jStar).1 ≤ α₀ :=
      hα₀M.omega0_mul_eq ▸ mul_le_mul_right (not_lt.mp hge) Ordinal.omega0
    exact h1.not_ge h2
  have hα₀Ltβ₀ : α₀ < β₀ :=
    hα₀LtS.trans_le (by simpa [reductTower_zero] using reductTower_le hβ₀pos (Nat.zero_le jStar))
  have hReg0 : IsRegularInJensen α₀ β₀ :=
    isRegularInJensen_reflect_of_lt hβ₀pos hα₀M hM (hα₀Ltβ₀.trans_le (le_omega0_mul β₀))
      hπ₀ hπx_α hReg
  have hNotReg0 : ¬ IsRegularInJensen α₀ (β₀ + 1) := by
    refine exists_not_isRegularInJensen_succ_of_isSigma1SingA hα₀M hβ₀pos n ?_
    rw [hn, hTowN]; exact hSing0
  have hSingLv : singLevel α₀ = β₀ := by
    refine le_antisymm (csInf_le' hNotReg0) ?_
    by_contra hlt
    have h1 : singLevel α₀ + 1 ≤ β₀ := Order.succ_le_of_lt (lt_of_not_ge hlt)
    exact (singLevel_spec hα₀M ⟨β₀, hNotReg0⟩).1 (hReg0.mono h1)
  have hNoSing : ∀ j < n, ¬ IsSigma1SingA (reductTower β₀ j).1 (reductTower β₀ j).2 α₀ := by
    intro j hj hSingJ
    rcases lt_trichotomy j jStar with hjlt | hjEq | hjgt
    · have h1 := omega0_mul_reductOrd_le_of_isSigma1SingA hα₀M hβ₀pos hReg0 j hSingJ
      have h2 : (reductTower β₀ (j + 1)).1 ≤ α₀ := by
        by_contra hgt
        exact h1.not_gt (hα₀M.omega0_mul_eq ▸ mul_lt_mul_of_pos_left (lt_of_not_ge hgt)
          Ordinal.omega0_pos)
      have h3 : (reductTower β₀ jStar).1 ≤ (reductTower β₀ (j + 1)).1 :=
        reductTower_le hβ₀pos (Nat.succ_le_of_lt hjlt)
      exact (hα₀LtS.trans_le (h3.trans h2)).ne rfl
    · subst hjEq
      obtain ⟨δ, q, hδα₀, hq, hCof⟩ := hSingJ
      have hp0Spec := reductParam_spec (reductTower_hasParam hβ₀pos j)
      have hGenQ : ∀ o ∈ q, ∃ μ < α₀, o.toZFSet ∈
          StrictHullA (reductTower β₀ j).1 (reductTower β₀ j).2
            ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β₀ j).1
              (reductTower β₀ j).2, z = r.toZFSet}) := by
        intro o hoq
        have hoJ : o.toZFSet ∈ jensen (reductTower β₀ j).1 :=
          toZFSet_mem_jensen_iff.mpr (hq o hoq)
        have hoHull := hp0Spec.2.2 o.toZFSet hoJ
        have hRedEq : reductOrd (reductTower β₀ j).1 (reductTower β₀ j).2 = α₀ := hDrop0
        rw [hRedEq, strictHullA_jensen_union_eq_iUnion hα₀M.isSuccLimit,
          Set.mem_iUnion] at hoHull
        obtain ⟨⟨μ, _, hμα₀⟩, hIn⟩ := hoHull
        exact ⟨μ, hμα₀, hIn⟩
      have hMaxμ : ∃ μ < α₀, δ < μ ∧ ∀ o ∈ q, o.toZFSet ∈
          StrictHullA (reductTower β₀ j).1 (reductTower β₀ j).2
            ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β₀ j).1
              (reductTower β₀ j).2, z = r.toZFSet}) := by
        clear hCof hq
        induction q with
        | nil =>
          exact ⟨δ + 1, by rw [← Order.succ_eq_add_one]; exact hα₀M.isSuccLimit.succ_lt hδα₀,
            Order.succ_eq_add_one δ ▸ Order.lt_succ δ, fun _ h ↦ (List.not_mem_nil h).elim⟩
        | cons a rest ih =>
          obtain ⟨μ₁, hμ₁α₀, hδμ₁, hrest⟩ := ih (fun o ho ↦ hGenQ o (by simp [ho]))
          obtain ⟨μ₂, hμ₂α₀, haμ₂⟩ := hGenQ a (by simp)
          refine ⟨max μ₁ μ₂, max_lt hμ₁α₀ hμ₂α₀, hδμ₁.trans_le (le_max_left _ _), fun o ho ↦ ?_⟩
          rcases List.mem_cons.mp ho with rfl | hmem
          · exact strictHullA_mono (Set.union_subset_union_left _
              (fun _ hz ↦ jensen_subset_of_le (le_max_right _ _) hz)) haμ₂
          · exact strictHullA_mono (Set.union_subset_union_left _
              (fun _ hz ↦ jensen_subset_of_le (le_max_left _ _) hz)) (hrest o hmem)
      obtain ⟨μ, hμα₀, hδμ, hqHull⟩ := hMaxμ
      obtain ⟨γ, _, hωμγ, hγH⟩ := hullSupOrd_ords_cofinal hαPos hH hα₀lt
        (Ordinal.omega0 * μ) (mul_lt_mul_of_pos_left hμα₀ Ordinal.omega0_pos)
      obtain ⟨η₀, hη₀lt, hBnd⟩ := exists_escape_bound_drop_level hM hβ hEx hjStar hLt hρn
        hαGen hH hJ1 hQ₀H hα₀lt hγH
      obtain ⟨η, hηα₀, hη₀η, hηHull⟩ := hCof η₀ hη₀lt
      have hSub0 : ({z | ∃ ζ < δ, z = ζ.toZFSet} ∪ {z | ∃ o ∈ q, z = o.toZFSet}) ⊆
          StrictHullA (reductTower β₀ j).1 (reductTower β₀ j).2
            ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β₀ j).1
              (reductTower β₀ j).2, z = r.toZFSet}) := by
        rintro z (⟨ζ, hζδ, rfl⟩ | ⟨o, hoq, rfl⟩)
        · exact subset_strictHullA hρ0sPos
            (Or.inl (toZFSet_mem_jensen_iff.mpr ((hζδ.trans hδμ).trans_le (le_omega0_mul μ))))
            (toZFSet_mem_jensen_iff.mpr (((hζδ.trans hδμ).trans hμα₀).trans
              (hα₀LtS.trans_le (le_omega0_mul _))))
        · exact hqHull o hoq
      have hηIn0 : η.toZFSet ∈ StrictHullA (reductTower β₀ j).1 (reductTower β₀ j).2
          ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β₀ j).1
            (reductTower β₀ j).2, z = r.toZFSet}) :=
        strictHullA_idem hρ0sPos ▸ strictHullA_mono hSub0 hηHull
      have hPush := strictHullA_pushforward hEmbS ⟨η.toZFSet, hηIn0, rfl⟩
      rw [hIdα₀ η.toZFSet (toZFSet_mem_jensen_iff.mpr (hα₀M.omega0_mul_eq.symm ▸ hηα₀))] at hPush
      have hPushSub : π₀ '' ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β₀ j).1
          (reductTower β₀ j).2, z = r.toZFSet}) ⊆
          ({z | z ∈ jensen μ} ∪ {z | ∃ r ∈ reductParam (reductTower β j).1
            (reductTower β j).2, z = r.toZFSet}) := by
        rintro _ ⟨x, hx | ⟨r, hr, rfl⟩, rfl⟩
        · exact Or.inl ((hIdα₀ x (jensen_subset_of_le hμα₀.le hx)).symm ▸ hx)
        · right
          rw [← hMap j (by omega)]
          have hSet := hEmbS.mapOrdList_set hρ0sPos
            (reductParam_lt (reductTower β₀ j).1 (reductTower β₀ j).2)
          have hIn : π₀ r.toZFSet ∈ {z | ∃ o ∈ mapOrdList π₀ (reductParam (reductTower β₀ j).1
              (reductTower β₀ j).2), z = o.toZFSet} := by
            rw [hSet]; exact ⟨r.toZFSet, ⟨r, hr, rfl⟩, rfl⟩
          exact hIn
      have hηIn := strictHullA_mono hPushSub hPush
      obtain ⟨e, heμ, z, hzS, hDec⟩ := exists_reductDecForm_of_mem_strictHullA
        (reductTower_pos hβ j) (reductTower_amenable hβ j)
        ((zero_le : (0 : Ordinal.{u}) ≤ δ).trans_lt hδμ) (hμα₀.le.trans (hα₀lt.le.trans hLt.le))
        (reductParam_lt _ _) hηIn
      have heS : e ∈ sStage γ := sStage_subset_of_le hωμγ (sStage_omega0_mul μ ▸ heμ)
      exact (hBnd e heS η (hηα₀.trans hα₀lt) z hzS hDec).not_ge hη₀η
    · exact not_isSigma1SingA_same_level_of_emb hM hβ hEx hj (hρjEq j hjgt hj.le) hρn
        hH hJ1 hα₀lt (hAbove j hjgt hj.le) (hEmb j (by omega)) hIdα₀ hSingJ
  have hSingRed : singReductOf β₀ α₀ = n := by
    have hEx0 : ∃ m, IsSigma1SingA (reductTower β₀ m).1 (reductTower β₀ m).2 α₀ :=
      ⟨n, by rw [hn, hTowN]; exact hSing0⟩
    refine le_antisymm ?_ ?_
    · by_contra hgt
      exact (singReductOf_spec hEx0).2 n (lt_of_not_ge hgt) (by rw [hn, hTowN]; exact hSing0)
    · by_contra hlt
      exact hNoSing (singReductOf β₀ α₀) (lt_of_not_ge hlt) (singReductOf_spec hEx0).1
  exact ⟨β₀, π₀, hα₀M, hβ₀pos, hα₀Ltβ₀, ⟨β₀, hNotReg0⟩, hSingLv, hSingRed,
    by rw [hn, hTowN]; simp [A₀, An, hn], hAbove, hα₀LtS, hEmbS, hMap jStar (by omega),
    hIdα₀, hπx_α⟩

end ZFSet
