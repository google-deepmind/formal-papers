module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Ferrers-Board Transversals and Stankova–West / Backelin–West–Xin Wilf-Equivalences

Ferrers boards on linearly ordered types, unique `12`-avoiding and `21`-in-board-avoiding
transversals between finite subsets admitting a board transversal, the upper-right inversion
Ferrers board and active region of a permutation `ω : Equiv.Perm (Fin n)`, replacement invariance
of the upper-right inversion board, active-region characterizations of `1243`- and `2143`-avoidance,
and explicit bijections establishing West's length-4 Wilf-equivalences `|S_n(1243)| = |S_n(2143)|`
and `|S_n(3412)| = |S_n(3421)|`.

## Main declarations

- `IsFerrersBoard`, `IsBoardTransversal`, `Avoids12Transversal`, `Avoids21InBoard`,
  `existsUnique_avoids12Transversal`, `existsUnique_avoids21InBoard`,
  `uniqueAvoids12Transversal`, `uniqueAvoids21InBoard`: Ferrers boards and unique extremal
  transversals.
- `Equiv.Perm.hasUpperRightInversion`, `Equiv.Perm.isFerrersBoard_hasUpperRightInversion`,
  `Equiv.Perm.activeRegion`, `Equiv.Perm.activeImageEquiv`,
  `Equiv.Perm.exists_white_upperRightInversion`, `Equiv.Perm.replaceActive`,
  `Equiv.Perm.hasUpperRightInversion_replaceActive`, `Equiv.Perm.activeRegion_replaceActive`,
  `Equiv.Perm.image_activeRegion_replaceActive`: upper-right inversion Ferrers decomposition and
  replacement invariance.
- `Equiv.Perm.avoidsPattern_perm1243_iff_avoids12_active`,
  `Equiv.Perm.avoidsPattern_perm2143_iff_avoids21_active`: pattern-avoidance characterizations on
  the active region.
- `Equiv.Perm.avoids1243Equiv2143`, `Equiv.Perm.avoids3412Equiv3421`,
  `Equiv.Perm.card_avoidsPattern_perm1243_eq_perm2143`,
  `Equiv.Perm.card_avoidsPattern_perm3412_eq_perm3421`,
  `PatternPerm.isWilfEquivalent_perm1243_perm2143`,
  `PatternPerm.isWilfEquivalent_perm3412_perm3421`: explicit bijections and length-4
  Wilf-equivalences.

## References

* Sittipong Thamrongpairoj, Jeffrey B. Remmel, *Positional Marked Patterns in Permutations*,
  arXiv:2102.03867 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Ferrers boards and unique 12/21-avoiding transversals -/

section BoardTransversalHelpers

variable {α β : Type*}

/-- A bijection `f : s ≃ t` between finite subsets is a board transversal of `F` when every
pair `(x, f x)` lies in `F`. -/
def IsBoardTransversal (F : α → β → Prop) {s : Finset α} {t : Finset β} (f : s ≃ t) :
    Prop :=
  ∀ x : s, F x.val (f x).val

theorem isBoardTransversal_def (F : α → β → Prop) {s : Finset α} {t : Finset β}
    (f : s ≃ t) :
    IsBoardTransversal F f ↔ ∀ x : s, F x.val (f x).val := Iff.rfl

private def eraseEquivOfApply [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ s) (hy₀ : y₀ ∈ t) (f : s ≃ t)
    (hf : f ⟨x₀, hx₀⟩ = ⟨y₀, hy₀⟩) :
    (s.erase x₀) ≃ (t.erase y₀) where
  toFun x := ⟨(f ⟨x.val, Finset.mem_of_mem_erase x.property⟩).val,
    Finset.mem_erase.mpr ⟨fun hEq ↦ by
      have h1 := f.injective (Subtype.ext (hEq.trans (congrArg Subtype.val hf).symm))
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h1),
     (f ⟨x.val, Finset.mem_of_mem_erase x.property⟩).property⟩⟩
  invFun y := ⟨(f.symm ⟨y.val, Finset.mem_of_mem_erase y.property⟩).val,
    Finset.mem_erase.mpr ⟨fun hEq ↦ by
      have h1 := f.symm.injective
        (Subtype.ext (hEq.trans (congrArg Subtype.val ((Equiv.symm_apply_eq f).mpr hf.symm)).symm))
      exact (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h1),
     (f.symm ⟨y.val, Finset.mem_of_mem_erase y.property⟩).property⟩⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

private def insertEquiv [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ s) (hy₀ : y₀ ∈ t) (f' : (s.erase x₀) ≃ (t.erase y₀)) : s ≃ t where
  toFun x :=
    if hx : x.val = x₀ then ⟨y₀, hy₀⟩
    else ⟨(f' ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).val,
      Finset.mem_of_mem_erase (f' ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).property⟩
  invFun y :=
    if hy : y.val = y₀ then ⟨x₀, hx₀⟩
    else ⟨(f'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩).val,
      Finset.mem_of_mem_erase (f'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩).property⟩
  left_inv x := by
    by_cases hx : x.val = x₀
    · simp only [hx, ↓reduceDIte]
      exact Subtype.ext hx.symm
    · have hne : (f' ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).val ≠ y₀ :=
        (Finset.mem_erase.mp (f' ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.property⟩⟩).property).1
      simp only [hx, ↓reduceDIte, hne, Subtype.coe_eta, f'.symm_apply_apply]
  right_inv y := by
    by_cases hy : y.val = y₀
    · simp only [hy, ↓reduceDIte]
      exact Subtype.ext hy.symm
    · have hne : (f'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩).val ≠ x₀ :=
        (Finset.mem_erase.mp (f'.symm ⟨y.val, Finset.mem_erase.mpr ⟨hy, y.property⟩⟩).property).1
      simp only [hy, ↓reduceDIte, hne, Subtype.coe_eta, f'.apply_symm_apply]

private lemma insertEquiv_eraseEquivOfApply [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {x₀ : α} {y₀ : β}
    (hx₀ : x₀ ∈ s) (hy₀ : y₀ ∈ t) (f : s ≃ t) (hf : f ⟨x₀, hx₀⟩ = ⟨y₀, hy₀⟩) :
    insertEquiv hx₀ hy₀ (eraseEquivOfApply hx₀ hy₀ f hf) = f := by
  ext x
  by_cases hx : x.val = x₀
  · have hx' : x = ⟨x₀, hx₀⟩ := Subtype.ext hx
    simp [insertEquiv, hx', hf]
  · simp [insertEquiv, eraseEquivOfApply, hx]

end BoardTransversalHelpers

section FerrersBoards

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A binary relation `F : α → β → Prop` is a Ferrers board when it is downward closed in both
coordinates. -/
def IsFerrersBoard (F : α → β → Prop) : Prop :=
  ∀ ⦃a₁ a₂ : α⦄ ⦃b₁ b₂ : β⦄,
    a₁ ≤ a₂ → b₁ ≤ b₂ → F a₂ b₂ → F a₁ b₁

theorem isFerrersBoard_def (F : α → β → Prop) :
    IsFerrersBoard F ↔
      ∀ ⦃a₁ a₂ : α⦄ ⦃b₁ b₂ : β⦄,
        a₁ ≤ a₂ → b₁ ≤ b₂ → F a₂ b₂ → F a₁ b₁ :=
  Iff.rfl

@[simp, grind =] theorem isFerrersBoard_iff (F : α → β → Prop) :
    IsFerrersBoard F ↔
      ∀ ⦃a₁ a₂ : α⦄ ⦃b₁ b₂ : β⦄,
        a₁ ≤ a₂ → b₁ ≤ b₂ → F a₂ b₂ → F a₁ b₁ :=
  Iff.rfl

/-- A bijection `f : s ≃ t` avoids the `12` pattern when it is strictly antitone. -/
def Avoids12Transversal {s : Finset α} {t : Finset β} (f : s ≃ t) : Prop :=
  ∀ x y : s, x < y → f y < f x

theorem avoids12Transversal_def {s : Finset α} {t : Finset β} (f : s ≃ t) :
    Avoids12Transversal f ↔ ∀ x y : s, x < y → f y < f x := Iff.rfl

/-- A bijection `f : s ≃ t` avoids the `12` pattern iff it is strictly antitone. -/
theorem avoids12Transversal_iff_strictAnti {s : Finset α} {t : Finset β} (f : s ≃ t) :
    Avoids12Transversal f ↔ StrictAnti f := Iff.rfl

/-- A bijection `f : s ≃ t` avoids the `21` pattern inside the board `F` when every inversion
`x < y` with `f y < f x` has upper-right cell `(y, f x)` outside `F`. -/
def Avoids21InBoard (F : α → β → Prop) {s : Finset α} {t : Finset β} (f : s ≃ t) : Prop :=
  ∀ x y : s, x < y → f y < f x → ¬ F y.val (f x).val

theorem avoids21InBoard_def (F : α → β → Prop) {s : Finset α} {t : Finset β} (f : s ≃ t) :
    Avoids21InBoard F f ↔ ∀ x y : s, x < y → f y < f x → ¬ F y.val (f x).val := Iff.rfl

private lemma strictMono_perm_eq_one {γ : Type*} [Finite γ] [LinearOrder γ]
    (φ : Equiv.Perm γ) (hφ : StrictMono φ) : φ = 1 := by
  have hle : ∀ (ψ : Equiv.Perm γ), StrictMono ψ → ∀ x : γ, x ≤ ψ x := by
    intro ψ hψ x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_contra hlt
      rw [not_le] at hlt
      have h1 : ψ (ψ x) < ψ x := hψ hlt
      exact (ih (ψ x) hlt).not_gt h1
  ext x
  have h1 : x ≤ φ x := hle φ hφ x
  have h2 : φ x ≤ x := by
    have hinv : StrictMono φ.symm := fun a b hab ↦ by
      by_contra hle'
      rw [not_lt] at hle'
      rcases eq_or_lt_of_le hle' with heq | hlt
      · exact hab.ne (by simpa using congrArg φ heq.symm)
      · exact hab.not_gt (by simpa using hφ hlt)
    simpa using hle φ.symm hinv (φ x)
  exact le_antisymm h2 h1

/-- If a Ferrers board `F` admits at least one transversal `s ≃ t`, then it admits a unique
`12`-avoiding (strictly antitone) transversal `s ≃ t`. -/
theorem existsUnique_avoids12Transversal {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    ∃! f : s ≃ t, IsBoardTransversal F f ∧ Avoids12Transversal f := by
  classical
  rcases hg with ⟨g, hg⟩
  have hcard : s.card = t.card := by simpa only [Fintype.card_coe] using Fintype.card_congr g
  let eS : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let eT : Fin s.card ≃o t := t.orderIsoOfFin hcard.symm
  let f : s ≃ t := (eS.symm.toEquiv.trans Fin.revPerm).trans eT.toEquiv
  have hf12 : Avoids12Transversal f := fun x y hxy ↦
    eT.lt_iff_lt.mpr (Fin.rev_lt_rev.mpr (eS.symm.lt_iff_lt.mpr hxy))
  have hf_trans : IsBoardTransversal F f := fun x ↦ by
    let r : Fin s.card := eS.symm x
    let ψ : Fin s.card ≃ Fin s.card := (eS.toEquiv.trans g).trans eT.symm.toEquiv
    let U : Finset (Fin s.card) := Finset.univ.filter (fun k ↦ r ≤ k)
    let V : Finset (Fin s.card) := Finset.univ.filter (fun j ↦ j < r.rev)
    have hV_img : V.image Fin.rev = Finset.univ.filter (fun k ↦ r < k) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, V]
      exact ⟨fun ⟨j, hj, hjk⟩ ↦ hjk ▸ (Fin.lt_rev_iff.mp hj),
        fun hk ↦ ⟨k.rev, Fin.lt_rev_iff.mpr (by simpa using hk), Fin.rev_rev k⟩⟩
    have hVU : V.card < U.card := by
      rw [← Finset.card_image_of_injective V Fin.rev_injective, hV_img]
      refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hk ⊢; exact hk.le
      · have hr : r ∈ U := by simp [U]
        have hr' := hsub hr
        simp at hr'
    have hnot : ∃ k ∈ U, ψ k ∉ V := by
      by_contra! hsub
      have himg : U.image ψ ⊆ V := Finset.image_subset_iff.mpr hsub
      exact hVU.not_ge ((Finset.card_image_of_injective U ψ.injective).symm ▸
        Finset.card_le_card himg)
    obtain ⟨k, hkU, hkV⟩ := hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U] at hkU
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, V] at hkV
    have hx_le : x.val ≤ (eS k).val := by
      have h1 : eS r ≤ eS k := eS.le_iff_le.mpr hkU
      simpa [r] using h1
    have hfx_le : (f x).val ≤ (g (eS k)).val := by
      have h1 : eT r.rev ≤ eT (ψ k) := eT.le_iff_le.mpr hkV
      simpa [f, r, ψ] using h1
    exact hF hx_le hfx_le (hg (eS k))
  refine ⟨f, ⟨hf_trans, hf12⟩, ?_⟩
  rintro h ⟨_, hh12⟩
  let φ : Equiv.Perm s := h.trans f.symm
  have hφ : StrictMono φ := fun x y hxy ↦ by
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact hxy.ne (φ.injective heq.symm)
    · have hlt' : f (φ x) < f (φ y) := hf12 (φ y) (φ x) hlt
      have hhyx : h y < h x := hh12 x y hxy
      have h1 : f (φ x) = h x := f.apply_symm_apply (h x)
      have h2 : f (φ y) = h y := f.apply_symm_apply (h y)
      rw [h1, h2] at hlt'
      exact hhyx.asymm hlt'
  have hφ_eq : φ = 1 := strictMono_perm_eq_one φ hφ
  ext x
  have hx : h x = f x := by
    have h1 := DFunLike.congr_fun hφ_eq x
    simpa [φ] using congrArg (fun z : s ↦ (f z).val) h1
  exact congrArg Subtype.val hx

private lemma existsUnique_avoids21InBoard_aux {F : α → β → Prop} (hF : IsFerrersBoard F) :
    ∀ (m : ℕ) (s : Finset α) (t : Finset β), s.card = m →
      (∃ g : s ≃ t, IsBoardTransversal F g) →
      ∃! f : s ≃ t, IsBoardTransversal F f ∧ Avoids21InBoard F f := by
  classical
  intro m
  induction m with
  | zero =>
    intro s t hs ⟨g, hg⟩
    have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    have hav : Avoids21InBoard F g := fun x _ _ _ ↦ absurd x.property (by simp [hs0])
    refine ⟨g, ⟨hg, hav⟩, fun h _ ↦ ?_⟩
    ext x
    exact absurd x.property (by simp [hs0])
  | succ m ih =>
    intro s t hs ⟨g, hg⟩
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have ht_card : t.card = m + 1 := by
      simpa only [Fintype.card_coe, hs] using (Fintype.card_congr g).symm
    have ht_ne : t.Nonempty := Finset.card_pos.mp (by omega)
    let y_max : β := t.max' ht_ne
    have hy_max : y_max ∈ t := Finset.max'_mem t ht_ne
    let S_y : Finset α := s.filter (fun x ↦ F x y_max)
    let a₁ : s := g.symm ⟨y_max, hy_max⟩
    have ha₁_Sy : a₁.val ∈ S_y := by
      refine Finset.mem_filter.mpr ⟨a₁.property, ?_⟩
      simpa [a₁] using hg a₁
    have hSy_ne : S_y.Nonempty := ⟨a₁.val, ha₁_Sy⟩
    let x_max : α := S_y.max' hSy_ne
    have hx_max_Sy : x_max ∈ S_y := Finset.max'_mem S_y hSy_ne
    have hx_max : x_max ∈ s := (Finset.mem_filter.mp hx_max_Sy).1
    have hF_max : F x_max y_max := (Finset.mem_filter.mp hx_max_Sy).2
    let a_x : s := ⟨x_max, hx_max⟩
    let g₀ : s ≃ t := (Equiv.swap a₁ a_x).trans g
    have hg₀_at : g₀ a_x = ⟨y_max, hy_max⟩ := by simp [g₀, a₁]
    have hg₀_trans : IsBoardTransversal F g₀ := fun z ↦ by
      by_cases hzx : z = a_x
      · subst hzx; simpa [hg₀_at] using hF_max
      · by_cases hz1 : z = a₁
        · subst hz1
          have hle : a₁.val ≤ x_max := S_y.le_max' a₁.val ha₁_Sy
          have hfx : g₀ a₁ = g a_x := by simp [g₀, Equiv.swap_apply_left]
          rw [hfx]
          exact hF hle le_rfl (hg a_x)
        · have hfx : g₀ z = g z := by simp [g₀, Equiv.swap_apply_of_ne_of_ne hz1 hzx]
          rw [hfx]; exact hg z
    let s' : Finset α := s.erase x_max
    let t' : Finset β := t.erase y_max
    let g' : s' ≃ t' := eraseEquivOfApply hx_max hy_max g₀ hg₀_at
    have hs'_card : s'.card = m := by
      rw [Finset.card_erase_of_mem hx_max, hs, Nat.add_sub_cancel]
    have hg'_trans : IsBoardTransversal F g' := fun z ↦ by
      simpa [g', eraseEquivOfApply] using hg₀_trans ⟨z.val, Finset.mem_of_mem_erase z.property⟩
    obtain ⟨f', ⟨hf'_trans, hf'_av⟩, hf'_uniq⟩ := ih s' t' hs'_card ⟨g', hg'_trans⟩
    let f : s ≃ t := insertEquiv hx_max hy_max f'
    have hf_trans : IsBoardTransversal F f := fun z ↦ by
      by_cases hz : z.val = x_max
      · have hfx : (f z).val = y_max := by simp [f, insertEquiv, hz]
        rw [hfx, hz]
        exact hF_max
      · simpa [f, insertEquiv, hz] using hf'_trans ⟨z.val, Finset.mem_erase.mpr ⟨hz, z.property⟩⟩
    have hf_av : Avoids21InBoard F f := fun x y hxy hfy ↦ by
      by_cases hx : x.val = x_max
      · have hfx : (f x).val = y_max := by simp [f, insertEquiv, hx]
        rw [hfx]
        intro hFy
        have hy_Sy : y.val ∈ S_y := Finset.mem_filter.mpr ⟨y.property, hFy⟩
        have hle : y.val ≤ x_max := S_y.le_max' y.val hy_Sy
        have hxy' : x_max < y.val := hx ▸ (Subtype.coe_lt_coe.mpr hxy)
        exact hxy'.not_ge hle
      · by_cases hy : y.val = x_max
        · have hfy_eq : (f y).val = y_max := by simp [f, insertEquiv, hy]
          have hle : (f x).val ≤ y_max := t.le_max' (f x).val (f x).property
          have hlt : y_max < (f x).val := hfy_eq ▸ (Subtype.coe_lt_coe.mpr hfy)
          exact False.elim (hlt.not_ge hle)
        · have hx' : x.val ∈ s' := Finset.mem_erase.mpr ⟨hx, x.property⟩
          have hy' : y.val ∈ s' := Finset.mem_erase.mpr ⟨hy, y.property⟩
          have hfx_eq : (f x).val = (f' ⟨x.val, hx'⟩).val := by simp [f, insertEquiv, hx]
          have hfy_eq : (f y).val = (f' ⟨y.val, hy'⟩).val := by simp [f, insertEquiv, hy]
          have hfy' : f' ⟨y.val, hy'⟩ < f' ⟨x.val, hx'⟩ :=
            Subtype.coe_lt_coe.mp (hfx_eq ▸ hfy_eq ▸ (Subtype.coe_lt_coe.mpr hfy))
          rw [hfx_eq]
          exact hf'_av ⟨x.val, hx'⟩ ⟨y.val, hy'⟩ hxy hfy'
    refine ⟨f, ⟨hf_trans, hf_av⟩, ?_⟩
    rintro h ⟨hh_trans, hh_av⟩
    let z₁ : s := h.symm ⟨y_max, hy_max⟩
    have hz₁_Sy : z₁.val ∈ S_y :=
      Finset.mem_filter.mpr ⟨z₁.property, by simpa [z₁] using hh_trans z₁⟩
    have hz₁_le : z₁.val ≤ x_max := S_y.le_max' z₁.val hz₁_Sy
    have hz₁_eq : z₁.val = x_max := by
      rcases eq_or_lt_of_le hz₁_le with heq | hlt
      · exact heq
      · have hne : h a_x ≠ ⟨y_max, hy_max⟩ := fun heq ↦ by
          have ha_eq : z₁ = a_x := (Equiv.symm_apply_eq h).mpr heq.symm
          exact hlt.ne (congrArg Subtype.val ha_eq)
        have hlt_val : (h a_x).val < y_max :=
          lt_of_le_of_ne (t.le_max' (h a_x).val (h a_x).property) (fun heq ↦ hne (Subtype.ext heq))
        have hhz₁ : (h z₁).val = y_max := by simp [z₁]
        have hlt_sub : h a_x < h z₁ := Subtype.coe_lt_coe.mp (hhz₁ ▸ hlt_val)
        exact absurd (hhz₁ ▸ hF_max) (hh_av z₁ a_x hlt hlt_sub)
    have hh_at : h a_x = ⟨y_max, hy_max⟩ := by
      have : a_x = z₁ := Subtype.ext hz₁_eq.symm
      simp [this, z₁]
    let h' : s' ≃ t' := eraseEquivOfApply hx_max hy_max h hh_at
    have hh'_trans : IsBoardTransversal F h' := fun z ↦ by
      simpa [h', eraseEquivOfApply] using hh_trans ⟨z.val, Finset.mem_of_mem_erase z.property⟩
    have hh'_av : Avoids21InBoard F h' := fun x y hxy hhy ↦ by
      have hhy' :
          h ⟨y.val, Finset.mem_of_mem_erase y.property⟩ < h ⟨x.val, Finset.mem_of_mem_erase
              x.property⟩ :=
        Subtype.coe_lt_coe.mp (by simpa [h', eraseEquivOfApply] using Subtype.coe_lt_coe.mpr hhy)
      simpa [h', eraseEquivOfApply] using
        hh_av ⟨x.val, Finset.mem_of_mem_erase x.property⟩ ⟨y.val, Finset.mem_of_mem_erase
            y.property⟩ hxy hhy'
    have hh'_eq : h' = f' := hf'_uniq h' ⟨hh'_trans, hh'_av⟩
    rw [← insertEquiv_eraseEquivOfApply hx_max hy_max h hh_at]
    exact congrArg (insertEquiv hx_max hy_max) hh'_eq

/-- If a Ferrers board `F` admits at least one transversal `s ≃ t`, then it admits a unique
`21`-in-board-avoiding transversal `s ≃ t`. -/
theorem existsUnique_avoids21InBoard {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    ∃! f : s ≃ t, IsBoardTransversal F f ∧ Avoids21InBoard F f :=
  existsUnique_avoids21InBoard_aux hF s.card s t rfl hg

/-- The unique `12`-avoiding transversal `s ≃ t` in a Ferrers board `F` admitting a
transversal. -/
noncomputable def uniqueAvoids12Transversal {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) : s ≃ t :=
  Classical.choose (existsUnique_avoids12Transversal hF hg)

/-- `uniqueAvoids12Transversal hF hg` is a transversal of `F`. -/
theorem isBoardTransversal_uniqueAvoids12Transversal {F : α → β → Prop}
    (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    IsBoardTransversal F (uniqueAvoids12Transversal hF hg) :=
  (Classical.choose_spec (existsUnique_avoids12Transversal hF hg)).1.1

/-- `uniqueAvoids12Transversal hF hg` avoids the `12` pattern. -/
theorem avoids12Transversal_uniqueAvoids12Transversal {F : α → β → Prop}
    (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    Avoids12Transversal (uniqueAvoids12Transversal hF hg) :=
  (Classical.choose_spec (existsUnique_avoids12Transversal hF hg)).1.2

/-- Any `12`-avoiding transversal of `F` equals `uniqueAvoids12Transversal hF hg`. -/
theorem eq_uniqueAvoids12Transversal {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g)
    {f : s ≃ t} (hf₁ : IsBoardTransversal F f) (hf₂ : Avoids12Transversal f) :
    f = uniqueAvoids12Transversal hF hg :=
  (Classical.choose_spec (existsUnique_avoids12Transversal hF hg)).2 f ⟨hf₁, hf₂⟩

/-- The unique `21`-in-board-avoiding transversal `s ≃ t` in a Ferrers board `F` admitting a
transversal. -/
noncomputable def uniqueAvoids21InBoard {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) : s ≃ t :=
  Classical.choose (existsUnique_avoids21InBoard hF hg)

/-- `uniqueAvoids21InBoard hF hg` is a transversal of `F`. -/
theorem isBoardTransversal_uniqueAvoids21InBoard {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    IsBoardTransversal F (uniqueAvoids21InBoard hF hg) :=
  (Classical.choose_spec (existsUnique_avoids21InBoard hF hg)).1.1

/-- `uniqueAvoids21InBoard hF hg` avoids the `21` pattern inside `F`. -/
theorem avoids21InBoard_uniqueAvoids21InBoard {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g) :
    Avoids21InBoard F (uniqueAvoids21InBoard hF hg) :=
  (Classical.choose_spec (existsUnique_avoids21InBoard hF hg)).1.2

/-- Any `21`-in-board-avoiding transversal of `F` equals `uniqueAvoids21InBoard hF hg`. -/
theorem eq_uniqueAvoids21InBoard {F : α → β → Prop} (hF : IsFerrersBoard F)
    {s : Finset α} {t : Finset β} (hg : ∃ g : s ≃ t, IsBoardTransversal F g)
    {f : s ≃ t} (hf₁ : IsBoardTransversal F f) (hf₂ : Avoids21InBoard F f) :
    f = uniqueAvoids21InBoard hF hg :=
  (Classical.choose_spec (existsUnique_avoids21InBoard hF hg)).2 f ⟨hf₁, hf₂⟩

end FerrersBoards

/-! ### Upper-right inversion Ferrers decomposition and West's Wilf-equivalences -/

namespace Equiv.Perm

section UpperRightInversion

variable {n : ℕ}

/-- Cell `(i, y)` lies in the upper-right inversion Ferrers board of `ω : Perm (Fin n)` when there
exist columns `i < j < k` with `y < ω k < ω j`. -/
def hasUpperRightInversion (ω : Perm (Fin n)) (i y : Fin n) : Prop :=
  ∃ j k : Fin n, i < j ∧ j < k ∧ y < ω k ∧ ω k < ω j

theorem hasUpperRightInversion_def (ω : Perm (Fin n)) (i y : Fin n) :
    hasUpperRightInversion ω i y ↔
      ∃ j k : Fin n, i < j ∧ j < k ∧ y < ω k ∧ ω k < ω j :=
  Iff.rfl

@[simp, grind =] theorem hasUpperRightInversion_iff (ω : Perm (Fin n)) (i y : Fin n) :
    hasUpperRightInversion ω i y ↔
      ∃ j k : Fin n, i < j ∧ j < k ∧ y < ω k ∧ ω k < ω j :=
  Iff.rfl

/-- Computable decidability of `Equiv.Perm.hasUpperRightInversion`. -/
instance instDecidableHasUpperRightInversion (ω : Perm (Fin n)) (i y : Fin n) :
    Decidable (hasUpperRightInversion ω i y) :=
  inferInstanceAs (Decidable (∃ j k : Fin n, i < j ∧ j < k ∧ y < ω k ∧ ω k < ω j))

/-- The upper-right inversion relation of any permutation is a Ferrers board. -/
theorem isFerrersBoard_hasUpperRightInversion (ω : Perm (Fin n)) :
    IsFerrersBoard (hasUpperRightInversion ω) := by
  rintro i₁ i₂ y₁ y₂ hi hy ⟨j, k, hij, hjk, hyk, hkj⟩
  exact ⟨j, k, lt_of_le_of_lt hi hij, hjk, lt_of_le_of_lt hy hyk, hkj⟩

/-- The active (blue-column) finset `{i : Fin n | hasUpperRightInversion ω i (ω i)}`. -/
def activeRegion (ω : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ hasUpperRightInversion ω i (ω i)

theorem activeRegion_def (ω : Perm (Fin n)) :
    activeRegion ω = Finset.univ.filter fun i ↦ hasUpperRightInversion ω i (ω i) := rfl

@[simp, grind =] theorem mem_activeRegion_iff (ω : Perm (Fin n)) (i : Fin n) :
    i ∈ activeRegion ω ↔ hasUpperRightInversion ω i (ω i) := by simp [activeRegion_def]

/-- Restriction of `ω : Perm (Fin n)` to a bijection `activeRegion ω ≃ (activeRegion ω).image ω`.
-/
def activeImageEquiv (ω : Perm (Fin n)) :
    activeRegion ω ≃ (activeRegion ω).image ω where
  toFun x := ⟨ω x.val, Finset.mem_image_of_mem ω x.property⟩
  invFun y := ⟨ω.symm y.val, by
    rcases Finset.mem_image.mp y.property with ⟨x, hx, hxy⟩
    rwa [← hxy, ω.symm_apply_apply]⟩
  left_inv x := Subtype.ext (ω.symm_apply_apply x.val)
  right_inv y := Subtype.ext (ω.apply_symm_apply y.val)

@[simp] theorem activeImageEquiv_apply (ω : Perm (Fin n)) (x : activeRegion ω) :
    (activeImageEquiv ω x).val = ω x.val := rfl

@[simp] theorem activeImageEquiv_symm_apply (ω : Perm (Fin n))
    (y : (activeRegion ω).image ω) :
    ((activeImageEquiv ω).symm y).val = ω.symm y.val := rfl

/-- `activeImageEquiv ω` is a board transversal of the upper-right inversion region. -/
theorem isBoardTransversal_activeImageEquiv (ω : Perm (Fin n)) :
    IsBoardTransversal (hasUpperRightInversion ω) (activeImageEquiv ω) := fun x ↦
  (mem_activeRegion_iff ω x.val).mp x.property

/-- Key white-witness lemma: every cell `(i, y)` in `hasUpperRightInversion ω` is witnessed by two
inactive (white) columns `j, k ∉ activeRegion ω`. -/
theorem exists_white_upperRightInversion (ω : Perm (Fin n)) {i y : Fin n}
    (h : hasUpperRightInversion ω i y) :
    ∃ j k : Fin n, j ∉ activeRegion ω ∧ k ∉ activeRegion ω ∧
      i < j ∧ j < k ∧ y < ω k ∧ ω k < ω j := by
  let W : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter
      (fun p ↦ i < p.1 ∧ p.1 < p.2 ∧ y < ω p.2 ∧ ω p.2 < ω p.1)
  have hW : W.Nonempty := by
    rcases h with ⟨j, k, hij, hjk, hyk, hkj⟩
    exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, hij, hjk, hyk, hkj⟩⟩
  obtain ⟨⟨j, k⟩, hjk_mem, hmax⟩ := Finset.exists_max_image W (fun p ↦ ω p.2) hW
  have hjkw := (Finset.mem_filter.mp hjk_mem).2
  refine ⟨j, k, ?_, ?_, hjkw.1, hjkw.2.1, hjkw.2.2.1, hjkw.2.2.2⟩
  · intro hj_act
    rcases (mem_activeRegion_iff ω j).mp hj_act with ⟨j', k', hjj', hj'k', hjk', hk'j'⟩
    have hmem' : (j', k') ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hjkw.1.trans hjj', hj'k', (hjkw.2.2.1.trans hjkw.2.2.2).trans hjk', hk'j'⟩
    exact (hjkw.2.2.2.trans hjk').not_ge (hmax (j', k') hmem')
  · intro hk_act
    rcases (mem_activeRegion_iff ω k).mp hk_act with ⟨j', k', hkj', hj'k', hkk', hk'j'⟩
    have hmem' : (j', k') ∈ W := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (hjkw.1.trans hjkw.2.1).trans hkj', hj'k', hjkw.2.2.1.trans hkk', hk'j'⟩
    exact hkk'.not_ge (hmax (j', k') hmem')

/-- Replace `ω` on `activeRegion ω` by a bijection
`f : activeRegion ω ≃ (activeRegion ω).image ω` while keeping `ω` fixed outside
`activeRegion ω`. -/
def replaceActive (ω : Perm (Fin n)) (f : activeRegion ω ≃ (activeRegion ω).image ω) :
    Perm (Fin n) where
  toFun x := if hx : x ∈ activeRegion ω then (f ⟨x, hx⟩).val else ω x
  invFun y := if hy : y ∈ (activeRegion ω).image ω then (f.symm ⟨y, hy⟩).val else ω.symm y
  left_inv x := by
    by_cases hx : x ∈ activeRegion ω
    · have hfx : (f ⟨x, hx⟩).val ∈ (activeRegion ω).image ω := (f ⟨x, hx⟩).property
      simp only [hx, ↓reduceDIte, hfx, Subtype.coe_eta, f.symm_apply_apply]
    · have hωx : ω x ∉ (activeRegion ω).image ω := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro a ha heq
        exact hx (ω.injective heq ▸ ha)
      simp only [hx, ↓reduceDIte, hωx, ω.symm_apply_apply]
  right_inv y := by
    by_cases hy : y ∈ (activeRegion ω).image ω
    · have hfy : (f.symm ⟨y, hy⟩).val ∈ activeRegion ω := (f.symm ⟨y, hy⟩).property
      simp only [hy, ↓reduceDIte, hfy, Subtype.coe_eta, f.apply_symm_apply]
    · have hωy : ω.symm y ∉ activeRegion ω := fun h ↦
        hy (Finset.mem_image.mpr ⟨ω.symm y, h, ω.apply_symm_apply y⟩)
      simp only [hy, ↓reduceDIte, hωy, ω.apply_symm_apply]

@[simp] theorem replaceActive_apply_mem (ω : Perm (Fin n))
    (f : activeRegion ω ≃ (activeRegion ω).image ω) {x : Fin n} (hx : x ∈ activeRegion ω) :
    replaceActive ω f x = (f ⟨x, hx⟩).val := by
  change (if h : x ∈ activeRegion ω then (f ⟨x, h⟩).val else ω x) = (f ⟨x, hx⟩).val
  split_ifs
  rfl

@[simp] theorem replaceActive_apply_notMem (ω : Perm (Fin n))
    (f : activeRegion ω ≃ (activeRegion ω).image ω) {x : Fin n} (hx : x ∉ activeRegion ω) :
    replaceActive ω f x = ω x := by
  change (if h : x ∈ activeRegion ω then (f ⟨x, h⟩).val else ω x) = ω x
  split_ifs
  rfl

/-- Replacing `ω` on `activeRegion ω` by any board transversal preserves `hasUpperRightInversion`.
-/
theorem hasUpperRightInversion_replaceActive {ω : Perm (Fin n)}
    {f : activeRegion ω ≃ (activeRegion ω).image ω}
    (hf : IsBoardTransversal (hasUpperRightInversion ω) f) :
    hasUpperRightInversion (replaceActive ω f) = hasUpperRightInversion ω := by
  have hfwd : ∀ i y, hasUpperRightInversion ω i y →
      hasUpperRightInversion (replaceActive ω f) i y := by
    intro i y h
    obtain ⟨j, k, hj, hk, hij, hjk, hyk, hkj⟩ := exists_white_upperRightInversion ω h
    rw [← replaceActive_apply_notMem ω f hk] at hyk hkj
    rw [← replaceActive_apply_notMem ω f hj] at hkj
    exact ⟨j, k, hij, hjk, hyk, hkj⟩
  ext i y
  refine ⟨fun h ↦ ?_, hfwd i y⟩
  obtain ⟨j, k, hj', hk', hij, hjk, hyk, hkj⟩ :=
    exists_white_upperRightInversion (replaceActive ω f) h
  have hnot : ∀ z : Fin n, z ∉ activeRegion (replaceActive ω f) → z ∉ activeRegion ω := by
    intro z hz' hz
    have hz_board : hasUpperRightInversion ω z ((replaceActive ω f) z) := by
      simpa only [replaceActive_apply_mem _ _ hz] using hf ⟨z, hz⟩
    exact hz' ((mem_activeRegion_iff _ _).mpr (hfwd z _ hz_board))
  have hj := hnot j hj'
  have hk := hnot k hk'
  rw [replaceActive_apply_notMem ω f hk] at hyk hkj
  rw [replaceActive_apply_notMem ω f hj] at hkj
  exact ⟨j, k, hij, hjk, hyk, hkj⟩

/-- Replacing `ω` on `activeRegion ω` by any board transversal preserves `activeRegion`. -/
theorem activeRegion_replaceActive {ω : Perm (Fin n)}
    {f : activeRegion ω ≃ (activeRegion ω).image ω}
    (hf : IsBoardTransversal (hasUpperRightInversion ω) f) :
    activeRegion (replaceActive ω f) = activeRegion ω := by
  ext i
  rw [mem_activeRegion_iff, hasUpperRightInversion_replaceActive hf]
  by_cases hi : i ∈ activeRegion ω
  · simp only [replaceActive_apply_mem _ _ hi, hi, iff_true]
    exact hf ⟨i, hi⟩
  · simp only [replaceActive_apply_notMem _ _ hi, mem_activeRegion_iff]

/-- Replacing `ω` on `activeRegion ω` by any board transversal preserves the image of
`activeRegion`. -/
theorem image_activeRegion_replaceActive {ω : Perm (Fin n)}
    {f : activeRegion ω ≃ (activeRegion ω).image ω}
    (hf : IsBoardTransversal (hasUpperRightInversion ω) f) :
    (activeRegion (replaceActive ω f)).image (replaceActive ω f) =
      (activeRegion ω).image ω := by
  rw [activeRegion_replaceActive hf]
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [replaceActive_apply_mem _ _ hx]
    exact Finset.mem_image.mp (f ⟨x, hx⟩).property
  · intro hy
    refine ⟨(f.symm ⟨y, Finset.mem_image.mpr hy⟩).val,
      (f.symm ⟨y, Finset.mem_image.mpr hy⟩).property, ?_⟩
    rw [replaceActive_apply_mem _ _ (f.symm ⟨y, Finset.mem_image.mpr hy⟩).property]
    simp

/-- `ω : Perm (Fin n)` avoids `1243` iff `ω` is strictly decreasing on `activeRegion ω`. -/
theorem avoidsPattern_perm1243_iff_avoids12_active (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm1243 ↔
      ∀ i ∈ activeRegion ω, ∀ j ∈ activeRegion ω, i < j → ω j < ω i := by
  rw [avoidsPattern_perm1243_iff]
  constructor
  · intro h i hi j hj hij
    obtain ⟨k, l, hjk, hkl, hjl, hlk⟩ := (mem_activeRegion_iff ω j).mp hj
    have hnot : ¬ (ω i < ω j ∧ ω j < ω l ∧ ω l < ω k) := h i j k l hij hjk hkl
    have hnlt : ¬ ω i < ω j := fun hlt ↦ hnot ⟨hlt, hjl, hlk⟩
    exact lt_of_le_of_ne (not_lt.mp hnlt) (fun heq ↦ hij.ne (ω.injective heq.symm))
  · rintro h i j k l hij hjk hkl ⟨hωij, hωjl, hωlk⟩
    have hj : j ∈ activeRegion ω :=
      (mem_activeRegion_iff ω j).mpr ⟨k, l, hjk, hkl, hωjl, hωlk⟩
    have hi : i ∈ activeRegion ω :=
      (mem_activeRegion_iff ω i).mpr ⟨k, l, hij.trans hjk, hkl, hωij.trans hωjl, hωlk⟩
    exact (h i hi j hj hij).asymm hωij

/-- `ω : Perm (Fin n)` avoids `2143` iff for every inversion `i < j` with `ω j < ω i` in
`activeRegion ω`, the cell `(j, ω i)` lies outside `hasUpperRightInversion ω`. -/
theorem avoidsPattern_perm2143_iff_avoids21_active (ω : Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm2143 ↔
      ∀ i ∈ activeRegion ω, ∀ j ∈ activeRegion ω, i < j → ω j < ω i →
        ¬ hasUpperRightInversion ω j (ω i) := by
  rw [avoidsPattern_perm2143_iff]
  constructor
  · rintro h i _ j _ hij hji ⟨k, l, hjk, hkl, hil, hlk⟩
    exact h i j k l hij hjk hkl ⟨hji, hil, hlk⟩
  · rintro h i j k l hij hjk hkl ⟨hωji, hωil, hωlk⟩
    have hj : j ∈ activeRegion ω :=
      (mem_activeRegion_iff ω j).mpr ⟨k, l, hjk, hkl, hωji.trans hωil, hωlk⟩
    have hi : i ∈ activeRegion ω :=
      (mem_activeRegion_iff ω i).mpr ⟨k, l, hij.trans hjk, hkl, hωil, hωlk⟩
    exact h i hi j hj hij hωji ⟨k, l, hjk, hkl, hωil, hωlk⟩

end UpperRightInversion

section Wilf1243And2143

/-- Replacing `ω` on `activeRegion ω` by the unique `21`-in-board-avoiding transversal produces a
`2143`-avoiding permutation. -/
theorem avoidsPattern_perm2143_replaceActive_uniqueAvoids21 {n : ℕ} (ω : Perm (Fin n)) :
    (replaceActive ω
      (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω)
        ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩)).AvoidsPattern
      PatternPerm.perm2143 := by
  let hF := isFerrersBoard_hasUpperRightInversion ω
  let hg : ∃ g : activeRegion ω ≃ (activeRegion ω).image ω,
      IsBoardTransversal (hasUpperRightInversion ω) g :=
    ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩
  let f := uniqueAvoids21InBoard hF hg
  have hf_trans : IsBoardTransversal (hasUpperRightInversion ω) f :=
    isBoardTransversal_uniqueAvoids21InBoard hF hg
  have hf_av : Avoids21InBoard (hasUpperRightInversion ω) f :=
    avoids21InBoard_uniqueAvoids21InBoard hF hg
  change (replaceActive ω f).AvoidsPattern PatternPerm.perm2143
  rw [avoidsPattern_perm2143_iff_avoids21_active]
  intro i hi' j hj' hij hji
  have hi : i ∈ activeRegion ω := (activeRegion_replaceActive hf_trans) ▸ hi'
  have hj : j ∈ activeRegion ω := (activeRegion_replaceActive hf_trans) ▸ hj'
  rw [hasUpperRightInversion_replaceActive hf_trans, replaceActive_apply_mem _ _ hi]
  rw [replaceActive_apply_mem _ _ hi, replaceActive_apply_mem _ _ hj] at hji
  exact hf_av ⟨i, hi⟩ ⟨j, hj⟩ hij hji

/-- Replacing `ω` on `activeRegion ω` by the unique `12`-avoiding transversal produces a
`1243`-avoiding permutation. -/
theorem avoidsPattern_perm1243_replaceActive_uniqueAvoids12 {n : ℕ} (ω : Perm (Fin n)) :
    (replaceActive ω
      (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω)
        ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩)).AvoidsPattern
      PatternPerm.perm1243 := by
  let hF := isFerrersBoard_hasUpperRightInversion ω
  let hg : ∃ g : activeRegion ω ≃ (activeRegion ω).image ω,
      IsBoardTransversal (hasUpperRightInversion ω) g :=
    ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩
  let f := uniqueAvoids12Transversal hF hg
  have hf_trans : IsBoardTransversal (hasUpperRightInversion ω) f :=
    isBoardTransversal_uniqueAvoids12Transversal hF hg
  have hf_av : Avoids12Transversal f := avoids12Transversal_uniqueAvoids12Transversal hF hg
  change (replaceActive ω f).AvoidsPattern PatternPerm.perm1243
  rw [avoidsPattern_perm1243_iff_avoids12_active]
  intro i hi' j hj' hij
  have hi : i ∈ activeRegion ω := (activeRegion_replaceActive hf_trans) ▸ hi'
  have hj : j ∈ activeRegion ω := (activeRegion_replaceActive hf_trans) ▸ hj'
  rw [replaceActive_apply_mem _ _ hi, replaceActive_apply_mem _ _ hj]
  exact hf_av ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- Left-inverse property of the active-region `1243` ↔ `2143` replacement maps. -/
theorem replaceActive_uniqueAvoids12_uniqueAvoids21 {n : ℕ} (ω : Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm1243) :
    replaceActive
        (replaceActive ω
          (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω)
            ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩))
        (uniqueAvoids12Transversal
          (isFerrersBoard_hasUpperRightInversion
            (replaceActive ω
              (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω)
                ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩)))
          ⟨activeImageEquiv _, isBoardTransversal_activeImageEquiv _⟩) = ω := by
  let hF := isFerrersBoard_hasUpperRightInversion ω
  let hg : ∃ g : activeRegion ω ≃ (activeRegion ω).image ω,
      IsBoardTransversal (hasUpperRightInversion ω) g :=
    ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩
  let f₂₁ := uniqueAvoids21InBoard hF hg
  have hf₂₁_trans : IsBoardTransversal (hasUpperRightInversion ω) f₂₁ :=
    isBoardTransversal_uniqueAvoids21InBoard hF hg
  let ω' := replaceActive ω f₂₁
  have hF_eq : hasUpperRightInversion ω' = hasUpperRightInversion ω :=
    hasUpperRightInversion_replaceActive hf₂₁_trans
  have hA_eq : activeRegion ω' = activeRegion ω := activeRegion_replaceActive hf₂₁_trans
  have hI_eq : (activeRegion ω').image ω' = (activeRegion ω).image ω :=
    image_activeRegion_replaceActive hf₂₁_trans
  let g₀ : activeRegion ω' ≃ (activeRegion ω').image ω' :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [hA_eq])).trans
      ((activeImageEquiv ω).trans (Equiv.subtypeEquivRight (fun y ↦ by rw [hI_eq])))
  have hg₀_trans : IsBoardTransversal (hasUpperRightInversion ω') g₀ := fun x ↦ by
    have hx : x.val ∈ activeRegion ω := hA_eq ▸ x.property
    have hcell : (g₀ x).val = ω x.val := rfl
    rw [hcell, hF_eq]
    exact (mem_activeRegion_iff ω x.val).mp hx
  have hg₀_av : Avoids12Transversal g₀ := fun x y hxy ↦ by
    have hx : x.val ∈ activeRegion ω := hA_eq ▸ x.property
    have hy : y.val ∈ activeRegion ω := hA_eq ▸ y.property
    exact (avoidsPattern_perm1243_iff_avoids12_active ω).mp hω x.val hx y.val hy hxy
  have hf₁₂_eq :
      uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω')
        ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩ = g₀ :=
    (eq_uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω')
      ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩ hg₀_trans hg₀_av).symm
  refine Equiv.ext fun x ↦ ?_
  change replaceActive ω'
      (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω')
        ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩) x = ω x
  rw [hf₁₂_eq]
  by_cases hx : x ∈ activeRegion ω
  · have hx' : x ∈ activeRegion ω' := hA_eq ▸ hx
    simp [replaceActive_apply_mem _ _ hx', g₀]
  · have hx' : x ∉ activeRegion ω' := hA_eq ▸ hx
    rw [replaceActive_apply_notMem _ _ hx']
    exact replaceActive_apply_notMem _ _ hx

/-- Right-inverse property of the active-region `1243` ↔ `2143` replacement maps. -/
theorem replaceActive_uniqueAvoids21_uniqueAvoids12 {n : ℕ} (ω : Perm (Fin n))
    (hω : ω.AvoidsPattern PatternPerm.perm2143) :
    replaceActive
        (replaceActive ω
          (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω)
            ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩))
        (uniqueAvoids21InBoard
          (isFerrersBoard_hasUpperRightInversion
            (replaceActive ω
              (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion ω)
                ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩)))
          ⟨activeImageEquiv _, isBoardTransversal_activeImageEquiv _⟩) = ω := by
  let hF := isFerrersBoard_hasUpperRightInversion ω
  let hg : ∃ g : activeRegion ω ≃ (activeRegion ω).image ω,
      IsBoardTransversal (hasUpperRightInversion ω) g :=
    ⟨activeImageEquiv ω, isBoardTransversal_activeImageEquiv ω⟩
  let f₁₂ := uniqueAvoids12Transversal hF hg
  have hf₁₂_trans : IsBoardTransversal (hasUpperRightInversion ω) f₁₂ :=
    isBoardTransversal_uniqueAvoids12Transversal hF hg
  let ω' := replaceActive ω f₁₂
  have hF_eq : hasUpperRightInversion ω' = hasUpperRightInversion ω :=
    hasUpperRightInversion_replaceActive hf₁₂_trans
  have hA_eq : activeRegion ω' = activeRegion ω := activeRegion_replaceActive hf₁₂_trans
  have hI_eq : (activeRegion ω').image ω' = (activeRegion ω).image ω :=
    image_activeRegion_replaceActive hf₁₂_trans
  let g₀ : activeRegion ω' ≃ (activeRegion ω').image ω' :=
    (Equiv.subtypeEquivRight (fun x ↦ by rw [hA_eq])).trans
      ((activeImageEquiv ω).trans (Equiv.subtypeEquivRight (fun y ↦ by rw [hI_eq])))
  have hg₀_trans : IsBoardTransversal (hasUpperRightInversion ω') g₀ := fun x ↦ by
    have hx : x.val ∈ activeRegion ω := hA_eq ▸ x.property
    have hcell : (g₀ x).val = ω x.val := rfl
    rw [hcell, hF_eq]
    exact (mem_activeRegion_iff ω x.val).mp hx
  have hg₀_av : Avoids21InBoard (hasUpperRightInversion ω') g₀ := fun x y hxy hgy ↦ by
    have hx : x.val ∈ activeRegion ω := hA_eq ▸ x.property
    have hy : y.val ∈ activeRegion ω := hA_eq ▸ y.property
    have hcx : (g₀ x).val = ω x.val := rfl
    have hcy : (g₀ y).val = ω y.val := rfl
    have hlt : ω y.val < ω x.val := by simpa [hcx, hcy] using Subtype.coe_lt_coe.mpr hgy
    rw [hF_eq, hcx]
    exact (avoidsPattern_perm2143_iff_avoids21_active ω).mp hω x.val hx y.val hy hxy hlt
  have hf₂₁_eq :
      uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω')
        ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩ = g₀ :=
    (eq_uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω')
      ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩ hg₀_trans hg₀_av).symm
  refine Equiv.ext fun x ↦ ?_
  change replaceActive ω'
      (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion ω')
        ⟨activeImageEquiv ω', isBoardTransversal_activeImageEquiv ω'⟩) x = ω x
  rw [hf₂₁_eq]
  by_cases hx : x ∈ activeRegion ω
  · have hx' : x ∈ activeRegion ω' := hA_eq ▸ hx
    simp [replaceActive_apply_mem _ _ hx', g₀]
  · have hx' : x ∉ activeRegion ω' := hA_eq ▸ hx
    rw [replaceActive_apply_notMem _ _ hx']
    exact replaceActive_apply_notMem _ _ hx

/-- Explicit Stankova–West / Backelin–West–Xin bijection between `1243`-avoiding and
`2143`-avoiding permutations in `Perm (Fin n)`. -/
noncomputable def avoids1243Equiv2143 (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm1243} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm2143} where
  toFun x := ⟨replaceActive x.val
      (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion x.val)
        ⟨activeImageEquiv x.val, isBoardTransversal_activeImageEquiv x.val⟩),
    avoidsPattern_perm2143_replaceActive_uniqueAvoids21 x.val⟩
  invFun y := ⟨replaceActive y.val
      (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion y.val)
        ⟨activeImageEquiv y.val, isBoardTransversal_activeImageEquiv y.val⟩),
    avoidsPattern_perm1243_replaceActive_uniqueAvoids12 y.val⟩
  left_inv x := Subtype.ext (replaceActive_uniqueAvoids12_uniqueAvoids21 x.val x.property)
  right_inv y := Subtype.ext (replaceActive_uniqueAvoids21_uniqueAvoids12 y.val y.property)

@[simp] theorem avoids1243Equiv2143_apply (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm1243}) :
    (avoids1243Equiv2143 n x).val = replaceActive x.val
      (uniqueAvoids21InBoard (isFerrersBoard_hasUpperRightInversion x.val)
        ⟨activeImageEquiv x.val, isBoardTransversal_activeImageEquiv x.val⟩) := rfl

@[simp] theorem avoids1243Equiv2143_symm_apply (n : ℕ)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm2143}) :
    ((avoids1243Equiv2143 n).symm y).val = replaceActive y.val
      (uniqueAvoids12Transversal (isFerrersBoard_hasUpperRightInversion y.val)
        ⟨activeImageEquiv y.val, isBoardTransversal_activeImageEquiv y.val⟩) := rfl

/-- Explicit bijection between `3412`-avoiding and `3421`-avoiding permutations in `Perm (Fin n)`
obtained by conjugating `avoids1243Equiv2143` with reversal. -/
noncomputable def avoids3412Equiv3421 (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3412} ≃
      {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3421} where
  toFun x :=
    ⟨((avoids1243Equiv2143 n).symm
        ⟨x.val * Fin.revPerm,
            (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩).val * Fin.revPerm,
      (avoidsPattern_mul_revPerm_perm3421 _).mpr
        ((avoids1243Equiv2143 n).symm
          ⟨x.val * Fin.revPerm,
              (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩).property⟩
  invFun y :=
    ⟨((avoids1243Equiv2143 n)
        ⟨y.val * Fin.revPerm,
            (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩).val * Fin.revPerm,
      (avoidsPattern_mul_revPerm_perm3412 _).mpr
        ((avoids1243Equiv2143 n)
          ⟨y.val * Fin.revPerm,
              (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩).property⟩
  left_inv x := Subtype.ext (by
    have h1 := congrArg Subtype.val ((avoids1243Equiv2143 n).apply_symm_apply
      ⟨x.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩)
    have h2 : (((avoids1243Equiv2143 n).symm
        ⟨x.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩).val *
        Fin.revPerm) * Fin.revPerm =
        ((avoids1243Equiv2143 n).symm
          ⟨x.val * Fin.revPerm,
              (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩).val := by
      ext i; simp
    simp only [h2]
    calc
      ((avoids1243Equiv2143 n) ((avoids1243Equiv2143 n).symm
          ⟨x.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩)).val *
          Fin.revPerm
          = (x.val * Fin.revPerm) * Fin.revPerm := by rw [h1]
      _ = x.val := by ext i; simp)
  right_inv y := Subtype.ext (by
    have h1 := congrArg Subtype.val ((avoids1243Equiv2143 n).symm_apply_apply
      ⟨y.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩)
    have h2 : (((avoids1243Equiv2143 n)
        ⟨y.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩).val *
        Fin.revPerm) * Fin.revPerm =
        ((avoids1243Equiv2143 n)
          ⟨y.val * Fin.revPerm,
              (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩).val := by
      ext i; simp
    simp only [h2]
    calc
      ((avoids1243Equiv2143 n).symm ((avoids1243Equiv2143 n)
          ⟨y.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩)).val *
          Fin.revPerm
          = (y.val * Fin.revPerm) * Fin.revPerm := by rw [h1]
      _ = y.val := by ext i; simp)

@[simp] theorem avoids3412Equiv3421_apply (n : ℕ)
    (x : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3412}) :
    (avoids3412Equiv3421 n x).val =
      ((avoids1243Equiv2143 n).symm
        ⟨x.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm2143 x.val).mpr x.property⟩).val *
        Fin.revPerm :=
  rfl

@[simp] theorem avoids3412Equiv3421_symm_apply (n : ℕ)
    (y : {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3421}) :
    ((avoids3412Equiv3421 n).symm y).val =
      ((avoids1243Equiv2143 n)
        ⟨y.val * Fin.revPerm, (avoidsPattern_mul_revPerm_perm1243 y.val).mpr y.property⟩).val *
        Fin.revPerm :=
  rfl

/-- Exact cardinality equality `|S_n(1243)| = |S_n(2143)|` for all `n : ℕ`. -/
theorem card_avoidsPattern_perm1243_eq_perm2143 (n : ℕ) :
    Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm1243} =
      Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm2143} :=
  Fintype.card_congr (avoids1243Equiv2143 n)

/-- Exact cardinality equality `|S_n(3412)| = |S_n(3421)|` for all `n : ℕ`. -/
theorem card_avoidsPattern_perm3412_eq_perm3421 (n : ℕ) :
    Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3412} =
      Fintype.card {ω : Perm (Fin n) // ω.AvoidsPattern PatternPerm.perm3421} :=
  Fintype.card_congr (avoids3412Equiv3421 n)

end Wilf1243And2143

end Equiv.Perm

namespace PatternPerm

/-- West's length-4 Wilf-equivalence between `1243` and `2143`. -/
theorem isWilfEquivalent_perm1243_perm2143 : IsWilfEquivalent perm1243 perm2143 :=
  isWilfEquivalent_of_equiv Equiv.Perm.avoids1243Equiv2143

/-- West's length-4 Wilf-equivalence between `3412` and `3421`. -/
theorem isWilfEquivalent_perm3412_perm3421 : IsWilfEquivalent perm3412 perm3421 :=
  isWilfEquivalent_of_equiv Equiv.Perm.avoids3412Equiv3421

end PatternPerm

/-! ### Non-vacuity and non-tautology witnesses -/

section FerrersWilfWitnesses

/-- Positive and negative witnesses for `IsFerrersBoard` on `ℤ` together with an active
board-transversal witness on `{0, 1} : Finset ℤ`. -/
theorem isFerrersBoard_witness_int :
    IsFerrersBoard (fun a b : ℤ ↦ a + b ≤ 2) ∧
      ¬ IsFerrersBoard (fun a b : ℤ ↦ a = b) ∧
      IsBoardTransversal (fun a b : ℤ ↦ a + b ≤ 2)
        (Equiv.refl ({0, 1} : Finset ℤ)) := by
  refine ⟨fun a₁ a₂ b₁ b₂ ha hb h ↦ by omega, fun h ↦ ?_, fun x ↦ ?_⟩
  · have h01 : (0 : ℤ) = 1 := h (show (0 : ℤ) ≤ 1 by omega) (le_refl 1) rfl
    omega
  · rcases Finset.mem_insert.mp x.property with hx | hx
    · simp [hx]
    · rw [Finset.mem_singleton] at hx; simp [hx]

/-- Positive and negative witnesses for `hasUpperRightInversion` and `activeRegion` on `Fin 4`
using `1243` (`Equiv.swap (2 : Fin 4) 3`, sending `0 ↦ 0, 1 ↦ 1, 2 ↦ 3, 3 ↦ 2`). -/
theorem Equiv.Perm.upperRightInversion_witness_fin4 :
    Equiv.Perm.hasUpperRightInversion (Equiv.swap (2 : Fin 4) 3) 0 0 ∧
      ¬ Equiv.Perm.hasUpperRightInversion (Equiv.swap (2 : Fin 4) 3) 2 2 ∧
      (Equiv.swap (2 : Fin 4) 3).activeRegion = {0, 1} := by decide

/-- Explicit non-trivial action of `avoids1243Equiv2143` and `avoids3412Equiv3421` on `Fin 4`:
`avoids1243Equiv2143 4` sends `2143` (`swap 0 1 * swap 2 3`) to `1243` (`swap 2 3`), and
`avoids3412Equiv3421 4` sends `3421` (`swap 0 2 * swap 1 3 * swap 2 3`) to `3412`
(`swap 0 2 * swap 1 3`). -/
theorem Equiv.Perm.ferrersWilf_equiv_witness_fin4 :
    (Equiv.Perm.avoids1243Equiv2143 4
        ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by decide⟩).val =
        Equiv.swap (2 : Fin 4) 3 ∧
      (Equiv.Perm.avoids3412Equiv3421 4
        ⟨(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) * Equiv.swap 2 3, by decide⟩).val =
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
  let w2143 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
  let w1243 : Equiv.Perm (Fin 4) := Equiv.swap (2 : Fin 4) 3
  let w3412 : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3
  let w3421 : Equiv.Perm (Fin 4) := w3412 * Equiv.swap 2 3
  have hact : w2143.activeRegion = {0, 1} := by decide
  have hmem0 : (0 : Fin 4) ∈ w2143.activeRegion := by rw [hact]; decide
  have hmem1 : (1 : Fin 4) ∈ w2143.activeRegion := by rw [hact]; decide
  have himg0 : (0 : Fin 4) ∈ w2143.activeRegion.image w2143 := by
    rw [hact]; exact Finset.mem_image.mpr ⟨1, by decide, by decide⟩
  have himg1 : (1 : Fin 4) ∈ w2143.activeRegion.image w2143 := by
    rw [hact]; exact Finset.mem_image.mpr ⟨0, by decide, by decide⟩
  have hF := Equiv.Perm.isFerrersBoard_hasUpperRightInversion w2143
  have hg : ∃ g : w2143.activeRegion ≃ w2143.activeRegion.image w2143,
      IsBoardTransversal w2143.hasUpperRightInversion g :=
    ⟨_, Equiv.Perm.isBoardTransversal_activeImageEquiv w2143⟩
  let g₁ : w2143.activeRegion ≃ w2143.activeRegion.image w2143 :=
    { toFun := fun x ↦ ⟨x.val, by
        have hx : x.val = 0 ∨ x.val = 1 := by simpa [hact] using x.property
        rcases hx with hx0 | hx1
        · rw [hx0]; exact himg0
        · rw [hx1]; exact himg1⟩
      invFun := fun y ↦ ⟨y.val, by
        rcases Finset.mem_image.mp y.property with ⟨z, hz, hzy⟩
        have hz' : z = 0 ∨ z = 1 := by simpa [hact] using hz
        rcases hz' with hz0 | hz1
        · rw [← hzy, hz0]; exact hmem1
        · rw [← hzy, hz1]; exact hmem0⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hg₁_trans : IsBoardTransversal w2143.hasUpperRightInversion g₁ := fun x ↦ by
    have hx : x.val = 0 ∨ x.val = 1 := by simpa [hact] using x.property
    rcases hx with hx0 | hx1
    · change w2143.hasUpperRightInversion x.val x.val; rw [hx0]; decide
    · change w2143.hasUpperRightInversion x.val x.val; rw [hx1]; decide
  have hg₁_av : Avoids21InBoard w2143.hasUpperRightInversion g₁ := fun x y hxy hgy ↦ by
    have hxy' : x.val < y.val := Subtype.coe_lt_coe.mpr hxy
    have hgy' : y.val < x.val := Subtype.coe_lt_coe.mpr hgy
    exact absurd (hxy'.trans hgy') (lt_irrefl _)
  have huniq := (eq_uniqueAvoids21InBoard hF hg hg₁_trans hg₁_av).symm
  have h1 : (Equiv.Perm.avoids1243Equiv2143 4 ⟨w2143, by decide⟩).val = w1243 := by
    refine Equiv.ext fun i ↦ ?_
    rw [Equiv.Perm.avoids1243Equiv2143_apply]
    dsimp only
    rw [huniq]
    fin_cases i <;> dsimp
    · rw [Equiv.Perm.replaceActive_apply_mem _ _ hmem0]
      change (0 : Fin 4) = w1243 0; decide
    · rw [Equiv.Perm.replaceActive_apply_mem _ _ hmem1]
      change (1 : Fin 4) = w1243 1; decide
    · rw [Equiv.Perm.replaceActive_apply_notMem _ _ (by rw [hact]; decide)]; decide
    · rw [Equiv.Perm.replaceActive_apply_notMem _ _ (by rw [hact]; decide)]; decide
  refine ⟨h1, ?_⟩
  have hrev1 : w3421 * Fin.revPerm = w1243 := by ext i; fin_cases i <;> decide
  have hrev2 : w2143 * Fin.revPerm = w3412 := by ext i; fin_cases i <;> decide
  have hsymm : ((Equiv.Perm.avoids1243Equiv2143 4).symm ⟨w1243, by decide⟩).val = w2143 := by
    have hsub : (Equiv.Perm.avoids1243Equiv2143 4) ⟨w2143, by decide⟩ = ⟨w1243, by decide⟩ :=
      Subtype.ext h1
    exact congrArg Subtype.val ((Equiv.Perm.avoids1243Equiv2143 4).symm_apply_eq.mpr hsub.symm)
  rw [Equiv.Perm.avoids3412Equiv3421_apply]
  have hpair : (⟨w3421 * Fin.revPerm,
      (Equiv.Perm.avoidsPattern_mul_revPerm_perm2143 _).mpr (by decide)⟩ :
      {ω : Equiv.Perm (Fin 4) // ω.AvoidsPattern PatternPerm.perm2143}) =
      ⟨w1243, by decide⟩ := Subtype.ext hrev1
  rw [hpair, hsymm, hrev2]

end FerrersWilfWitnesses
