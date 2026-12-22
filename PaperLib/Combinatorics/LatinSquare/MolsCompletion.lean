module

public import PaperLib.Combinatorics.Configuration.MOLS
public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# MOLS Completion at Deficiency One and Deficiency Two (Shrikhande's Theorem)

Extension and completion theorems for finite families of mutually orthogonal Latin squares (MOLS)
of deficiency `1` (`n - 2` MOLS of order `n` extend to `n - 1` MOLS for all `n`) and deficiency
`2` (Shrikhande's 1961 theorem: `n - 3` MOLS of order `n` extend to `n - 1` MOLS whenever
`n ≠ 4`), together with the sharpness witness `LatinSquare.add (ZMod 4)` showing the exclusion
`n ≠ 4` is necessary:

1. **Deficiency-`1` completion (`exists_orthogonal_mate_reducedRow_of_card_sub_two`,
   `exists_orthogonal_mate_of_card_sub_two`, `exists_extend_mols_sub_two_to_sub_one`)**:
   elementary pigeonhole construction completing any `|α| - 2` MOLS on a finite carrier `α` to
   `|α| - 1` MOLS.
2. **Parallel classes and non-collinearity strongly regular graph (`molsLineVal`,
   `nonCollinearGraph`, `isRegularOfDegree_nonCollinearGraph`,
   `card_commonNeighbors_nonCollinearGraph_of_adj`,
   `card_commonNeighbors_nonCollinearGraph_of_not_adj`, `isSRGWith_nonCollinearGraph`)**: the
   `(n - 1)` parallel classes of `α × α` induced by `n - 3` MOLS and the strongly regular graph
   `nonCollinearGraph F` with parameters `(n^2, 2(n - 1), n - 2, 2)` for `n ≥ 3`.
3. **Shrikhande's clique theorem and deficiency-`2` completion
   (`isClique_commonNeighbors_nonCollinearGraph`, `exists_two_orthogonal_mates_of_card_sub_three`,
   `exists_extend_mols_sub_three_to_sub_one`)**: for `n ≥ 5`, every neighborhood `N(p)` in
   `nonCollinearGraph F` decomposes as `K_{n-1} ⊔ K_{n-1}`, yielding two orthogonal `n`-clique
   partitions and hence two mutually orthogonal extensions; small cases `n ≤ 3` are handled by
   vacuity and finite-field constructions.
4. **Sharpness at order `4` (`not_exists_extend_add_zmod_four`)**: `LatinSquare.add (ZMod 4)`
   gives a `Fin (4 - 3)` MOLS family on `ZMod 4` admitting no extension to `Fin (4 - 1)`.

## Main declarations

- `LatinSquare.exists_orthogonal_mate_reducedRow_of_card_sub_two`,
  `LatinSquare.exists_orthogonal_mate_of_card_sub_two`,
  `LatinSquare.exists_extend_mols_sub_two_to_sub_one`: deficiency-`1` MOLS completion.
- `LatinSquare.molsLineVal`, `LatinSquare.bijective_molsLineVal_pair`,
  `LatinSquare.nonCollinearGraph`, `LatinSquare.isRegularOfDegree_nonCollinearGraph`,
  `LatinSquare.card_commonNeighbors_nonCollinearGraph_of_adj`,
  `LatinSquare.card_commonNeighbors_nonCollinearGraph_of_not_adj`,
  `LatinSquare.isSRGWith_nonCollinearGraph`: parallel classes and non-collinearity strongly
  regular graph of a deficiency-`2` MOLS family.
- `LatinSquare.isClique_commonNeighbors_nonCollinearGraph`,
  `LatinSquare.exists_two_orthogonal_mates_of_card_sub_three`,
  `LatinSquare.exists_extend_mols_sub_three_to_sub_one`: Shrikhande's 1961 completion theorem for
  deficiency-`2` MOLS (`n ≠ 4`).
- `LatinSquare.not_exists_extend_add_zmod_four`: sharpness counterexample at order `4`.
-/

public section

namespace LatinSquare

/-! ### Part 1: Deficiency-1 (`n - 2` to `n - 1`) MOLS completion -/

section DeficiencyOne

private lemma inj_eval_of_reducedRow {α : Type*} [Fintype α] {e : α}
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (hrow : ∀ r y, F r e y = y) {i j : α} (hi : i ≠ e) :
    Function.Injective (fun r : Fin (Fintype.card α - 2) ↦ F r i j) := by
  intro r s hrs
  dsimp only at hrs
  by_contra hne
  have hp : (F r i j, F s i j) = (F r e (F r i j), F s e (F r i j)) := by
    rw [hrow r (F r i j), hrow s (F r i j), hrs]
  have hij : (i, j) = (e, F r i j) := (orthogonal_iff.mp (hF hne)).injective hp
  exact hi (Prod.mk.inj hij).1

private lemma eval_ne_col_of_reducedRow {α : Type*} [Fintype α] {e : α}
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hrow : ∀ r y, F r e y = y)
    {i j : α} (hi : i ≠ e) (r : Fin (Fintype.card α - 2)) : F r i j ≠ j :=
  fun h ↦ hi ((F r).col_injective j (h.trans (hrow r j).symm))

private lemma card_sub_two_not_three_missing {α : Type*} [Fintype α] {s : Finset α}
    {a b c : α} (hs : s.card = Fintype.card α - 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) : False := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ Finset.univ \ s := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have hle := Finset.card_le_card hsub
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton, Finset.card_univ, hab, hac, hbc, or_self, not_false_eq_true,
      hs] at hle h1
  omega

private lemma card_sub_three_not_four_missing {α : Type*} [Fintype α] {s : Finset α}
    {a b c d : α} (hn : 3 ≤ Fintype.card α) (hs : s.card = Fintype.card α - 3)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∉ s) (hb : b ∉ s) (hc : c ∉ s) (hd : d ∉ s) : False := by
  classical
  have h1 : (insert a s).card = Fintype.card α - 2 := by
    rw [Finset.card_insert_of_notMem ha, hs]; omega
  exact card_sub_two_not_three_missing h1 hbc hbd hcd
    (by simp [hab.symm, hb]) (by simp [hac.symm, hc]) (by simp [had.symm, hd])

private lemma reducedRow_cand_card {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ Fintype.card α) {e : α} {F : Fin (Fintype.card α - 2) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (hrow : ∀ r y, F r e y = y) {i j : α} (hi : i ≠ e) :
    ((Finset.univ.erase j) \ Finset.univ.image (fun r ↦ F r i j)).card = 1 := by
  have hj : j ∉ Finset.univ.image (fun r ↦ F r i j) := by
    simp [eval_ne_col_of_reducedRow hrow hi]
  have himg : (Finset.univ.image (fun r ↦ F r i j)).card = Fintype.card α - 2 := by
    rw [Finset.card_image_of_injective _ (inj_eval_of_reducedRow hF hrow hi), Finset.card_fin]
  have hsub : Finset.univ.image (fun r ↦ F r i j) ⊆ Finset.univ.erase j := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hj (h ▸ hx), Finset.mem_univ _⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, himg] at h1; omega

private lemma reducedRow_row_inj {α : Type*} [Fintype α] {e : α}
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (hrow : ∀ r y, F r e y = y) {f : α → α → α} (hf_e : ∀ y, f e y = y)
    (hf_eq : ∀ {i j v : α}, i ≠ e → (f i j = v ↔ v ≠ j ∧ ∀ r, F r i j ≠ v)) (i : α) :
    Function.Injective (f i) := by
  classical
  intro j₁ j₂ hj
  by_cases hi : i = e
  · subst hi; rw [hf_e, hf_e] at hj; exact hj
  · by_contra hne
    set v := f i j₁
    have hv₁ : v ≠ j₁ ∧ ∀ r, F r i j₁ ≠ v := (hf_eq hi).mp rfl
    have hv₂ : v ≠ j₂ ∧ ∀ r, F r i j₂ ≠ v := (hf_eq hi).mp hj.symm
    let cols : Finset α := Finset.univ.image (fun r ↦ (F r).ldiv i v)
    have hcols_card : cols.card = Fintype.card α - 2 := by
      rw [Finset.card_image_of_injective _ fun r s hrs ↦
        inj_eval_of_reducedRow hF hrow hi (by
          dsimp only at hrs ⊢; rw [(F r).apply_ldiv, hrs, (F s).apply_ldiv]),
        Finset.card_fin]
    have hj_not : ∀ {j}, (∀ r, F r i j ≠ v) → j ∉ cols := fun hfor hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨r, -, hr⟩
      exact hfor r (by rw [← hr, (F r).apply_ldiv])
    have hv_not : v ∉ cols := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨r, -, hr⟩
      exact hi ((F r).col_injective ((F r).ldiv i v) (by
        change F r i ((F r).ldiv i v) = F r e ((F r).ldiv i v)
        rw [(F r).apply_ldiv, hrow r, hr]))
    exact card_sub_two_not_three_missing hcols_card hne hv₁.left.symm hv₂.left.symm
      (hj_not hv₁.right) (hj_not hv₂.right) hv_not

private lemma reducedRow_col_inj {α : Type*} [Fintype α] {e : α}
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (hrow : ∀ r y, F r e y = y) {f : α → α → α} (hf_e : ∀ y, f e y = y)
    (hf_eq : ∀ {i j v : α}, i ≠ e → (f i j = v ↔ v ≠ j ∧ ∀ r, F r i j ≠ v)) (j : α) :
    Function.Injective (fun i ↦ f i j) := by
  classical
  intro i₁ i₂ hj
  dsimp only at hj
  by_cases hi₁ : i₁ = e <;> by_cases hi₂ : i₂ = e
  · exact hi₁.trans hi₂.symm
  · subst hi₁; rw [hf_e] at hj; exact ((hf_eq hi₂).mp hj.symm).left rfl |>.elim
  · subst hi₂; rw [hf_e] at hj; exact ((hf_eq hi₁).mp hj).left rfl |>.elim
  · by_contra hne
    set v := f i₁ j
    obtain ⟨hvj, hv₁⟩ := (hf_eq hi₁).mp rfl
    obtain ⟨-, hv₂⟩ := (hf_eq hi₂).mp hj.symm
    let rows : Finset α := Finset.univ.image (fun r ↦ (F r).rdiv v j)
    have hne_e : ∀ r, (F r).rdiv v j ≠ e := fun r hr ↦ hvj (by
      calc v = F r ((F r).rdiv v j) j := ((F r).apply_rdiv v j).symm
        _ = F r e j := by rw [hr]
        _ = j := hrow r j)
    have hrows_card : rows.card = Fintype.card α - 2 := by
      rw [Finset.card_image_of_injective _ fun r s hrs ↦
        inj_eval_of_reducedRow hF hrow (hne_e r) (by
          dsimp only at hrs ⊢; rw [(F r).apply_rdiv, hrs, (F s).apply_rdiv]),
        Finset.card_fin]
    have hi_not : ∀ {i}, (∀ r, F r i j ≠ v) → i ∉ rows := fun hfor hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨r, -, hr⟩
      exact hfor r (by rw [← hr, (F r).apply_rdiv])
    exact card_sub_two_not_three_missing hrows_card hne hi₁ hi₂
      (hi_not hv₁) (hi_not hv₂) (by simp [rows, hne_e])

private lemma reducedRow_orth {α : Type*} [Fintype α] {e : α}
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    (hrow : ∀ r y, F r e y = y) {L : LatinSquare α} (hL_e : ∀ y, L e y = y)
    (hL_eq : ∀ {i j v : α}, i ≠ e → (L i j = v ↔ v ≠ j ∧ ∀ r, F r i j ≠ v))
    (r : Fin (Fintype.card α - 2)) : (F r).Orthogonal L := by
  classical
  rw [orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpair
  obtain ⟨hu, hv⟩ := Prod.mk.inj hpair
  dsimp only at hu hv
  by_cases hi₁ : i₁ = e <;> by_cases hi₂ : i₂ = e
  · rw [hi₁, hi₂] at hu
    exact Prod.ext (hi₁.trans hi₂.symm) ((hrow r j₁).symm.trans (hu.trans (hrow r j₂)))
  · have huv : F r e j₁ = L e j₁ := (hrow r j₁).trans (hL_e j₁).symm
    rw [hi₁] at hu hv
    exact (((hL_eq hi₂).mp hv.symm).right r (hu.symm.trans huv)).elim
  · have huv : F r e j₂ = L e j₂ := (hrow r j₂).trans (hL_e j₂).symm
    rw [hi₂] at hu hv
    exact (((hL_eq hi₁).mp rfl).right r (hu.trans (huv.trans hv.symm))).elim
  · by_contra hne_pair
    set u := F r i₁ j₁; set v := L i₁ j₁
    have hi₁₂ : i₁ ≠ i₂ := by
      rintro rfl; exact hne_pair (Prod.ext rfl ((F r).row_injective i₁ hu))
    have huv : u ≠ v := ((hL_eq hi₁).mp rfl).right r
    have hex : ∀ {s : Fin (Fintype.card α - 2)}, s ≠ r →
        ∃ p : α × α, F r p.fst p.snd = u ∧ F s p.fst p.snd = v := fun hs ↦ by
      obtain ⟨p, hp, _⟩ := (orthogonal_iff.mp (hF hs.symm)).existsUnique (u, v)
      exact ⟨p, Prod.mk.inj hp⟩
    let hitRow : Fin (Fintype.card α - 2) → α := fun s ↦
      if hs : s ≠ r then (hex hs).choose.fst else i₁
    let hitCol : Fin (Fintype.card α - 2) → α := fun s ↦
      if hs : s ≠ r then (hex hs).choose.snd else j₁
    have hhit_spec : ∀ {s} (hs : s ≠ r),
        F r (hitRow s) (hitCol s) = u ∧ F s (hitRow s) (hitCol s) = v := fun hs ↦ by
      simpa [hitRow, hitCol, hs] using (hex hs).choose_spec
    have hhit_ne_e : ∀ {s} (hs : s ≠ r), hitRow s ≠ e := fun {s} hs heq ↦ by
      have hsp := hhit_spec hs; rw [heq, hrow r, hrow s] at hsp
      exact huv (hsp.left.symm.trans hsp.right)
    have hhit_inj : Set.InjOn hitRow (Finset.univ.erase r : Finset _) := by
      intro s₁ hs₁ s₂ hs₂ hseq
      have hs₁' := (Finset.mem_erase.mp hs₁).left; have hs₂' := (Finset.mem_erase.mp hs₂).left
      have h1 := hhit_spec hs₁'; have h2 := hhit_spec hs₂'
      have hcol : hitCol s₁ = hitCol s₂ :=
        (F r).row_injective (hitRow s₁) (by rw [h1.left, hseq, h2.left])
      exact inj_eval_of_reducedRow hF hrow (hhit_ne_e hs₁')
        (by dsimp only; rw [h1.right, hcol, hseq, h2.right])
    have hbij_col : ∃ i_v : α, i_v ≠ e ∧ F r i_v v = u := by
      let jfn : α → α := fun i ↦ (F r).ldiv i u
      have hj_inj : Function.Injective jfn := fun a b hab ↦ (F r).col_injective (jfn a)
        (by change F r a (jfn a) = F r b (jfn a); rw [(F r).apply_ldiv, hab, (F r).apply_ldiv])
      obtain ⟨i_v, hiv⟩ := (Finite.injective_iff_bijective.mp hj_inj).surjective v
      refine ⟨i_v, fun heq ↦ huv ?_, (F r).ldiv_eq_iff.mp hiv⟩
      rw [← hiv, heq]; exact ((F r).ldiv_eq_iff.mpr (hrow r u)).symm
    obtain ⟨ivReal, hiv_ne_e, hiv_eq⟩ := hbij_col
    let S : Finset α := (Finset.univ.erase r).image hitRow
    have hiv_not_S : ivReal ∉ S := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
      have hs' := (Finset.mem_erase.mp hs).left; have hsp := hhit_spec hs'; rw [heq] at hsp
      have hcol := (F r).row_injective ivReal (hsp.left.trans hiv_eq.symm); rw [hcol] at hsp
      exact hhit_ne_e hs' (heq.trans ((F s).col_injective v (hsp.right.trans (hrow s v).symm)))
    have hi_not_S : ∀ {i j}, i ≠ e → F r i j = u → L i j = v → i ∉ S :=
      fun {i j} hi hu' hv' hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
        have hsp := hhit_spec (Finset.mem_erase.mp hs).left; rw [heq] at hsp
        have hcol := (F r).row_injective i (hsp.left.trans hu'.symm); rw [hcol] at hsp
        exact ((hL_eq hi).mp hv').right s hsp.right
    have hi_ne_iv : ∀ {i j}, i ≠ e → F r i j = u → L i j = v → i ≠ ivReal :=
      fun {i j} hi hu' hv' heq ↦ by
        rw [heq] at hu'
        exact ((hL_eq hi).mp hv').left ((F r).row_injective ivReal (hu'.trans hiv_eq.symm)).symm
    have he_not_S : e ∉ S := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
      exact hhit_ne_e (Finset.mem_erase.mp hs).left heq
    have hS_card : S.card = Fintype.card α - 3 := by
      rw [Finset.card_image_of_injOn hhit_inj, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_fin, Nat.sub_sub]
    have hn3 : 3 ≤ Fintype.card α := by have := r.isLt; omega
    exact card_sub_three_not_four_missing hn3 hS_card hi₁₂ (hi_ne_iv hi₁ rfl rfl) hi₁
      (hi_ne_iv hi₂ hu.symm hv.symm) hi₂ hiv_ne_e
      (hi_not_S hi₁ rfl rfl) (hi_not_S hi₂ hu.symm hv.symm) hiv_not_S he_not_S

/-- Any mutually orthogonal family of `|α| - 2` Latin squares on a finite carrier `α` with
`|α| ≥ 2` whose `e`-th row is normalized to the identity admits an orthogonal mate whose `e`-th
row is also the identity. -/
theorem exists_orthogonal_mate_reducedRow_of_card_sub_two {α : Type*} [Fintype α]
    (hn : 2 ≤ Fintype.card α) (e : α) {F : Fin (Fintype.card α - 2) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (hrow : ∀ r y, F r e y = y) :
    ∃ L : LatinSquare α, (∀ r, (F r).Orthogonal L) ∧ ∀ y, L e y = y := by
  classical
  have hcard : ∀ {i j : α}, i ≠ e →
      ((Finset.univ.erase j) \ Finset.univ.image (fun r ↦ F r i j)).card = 1 :=
    fun hi ↦ reducedRow_cand_card hn hF hrow hi
  let f : α → α → α := fun i j ↦
    if hi : i = e then j else (Finset.card_eq_one.mp (hcard (j := j) hi)).choose
  have hf_e : ∀ y, f e y = y := fun y ↦ by dsimp only [f]; simp
  have hf_eq : ∀ {i j v : α}, i ≠ e → (f i j = v ↔ v ≠ j ∧ ∀ r, F r i j ≠ v) := by
    intro i j v hi
    have hspec := (Finset.card_eq_one.mp (hcard (j := j) hi)).choose_spec
    have hf_def : f i j = (Finset.card_eq_one.mp (hcard (j := j) hi)).choose := by
      simp only [f, hi, ↓reduceDIte]
    have hmem : v ∈ (Finset.univ.erase j) \ Finset.univ.image (fun r ↦ F r i j) ↔ v = f i j := by
      rw [hspec, Finset.mem_singleton, hf_def]
    have hmem' : v ∈ (Finset.univ.erase j) \ Finset.univ.image (fun r ↦ F r i j) ↔
        v ≠ j ∧ ∀ r, F r i j ≠ v := by
      simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, eq_comm]
    rw [eq_comm, ← hmem, hmem']
  let L : LatinSquare α :=
    ⟨f, fun i ↦ Finite.injective_iff_bijective.mp (reducedRow_row_inj hF hrow hf_e hf_eq i),
      fun j ↦ Finite.injective_iff_bijective.mp (reducedRow_col_inj hF hrow hf_e hf_eq j)⟩
  exact ⟨L, fun r ↦ reducedRow_orth hF hrow hf_e hf_eq r, hf_e⟩

/-- Every mutually orthogonal family of `|α| - 2` Latin squares on a finite carrier `α` with
`|α| ≥ 2` admits an orthogonal mate. -/
theorem exists_orthogonal_mate_of_card_sub_two {α : Type*} [Fintype α]
    (hn : 2 ≤ Fintype.card α) {F : Fin (Fintype.card α - 2) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) : ∃ L : LatinSquare α, ∀ r, (F r).Orthogonal L := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  let F' : Fin (Fintype.card α - 2) → LatinSquare α := fun r ↦
    (F r).isotopicMap (Equiv.refl α) (Equiv.refl α) ((F r).rowEquiv e).symm
  have hF' : AreMutuallyOrthogonal F' := fun j k hjk ↦ (hF hjk).isotopicMap
    (Equiv.refl α) (Equiv.refl α) ((F j).rowEquiv e).symm ((F k).rowEquiv e).symm
  have hrow : ∀ r y, F' r e y = y := fun r y ↦ by
    simp only [F', isotopicMap_apply, Equiv.refl_symm, Equiv.refl_apply]
    exact ((F r).rowEquiv e).symm_apply_apply y
  obtain ⟨L, hL, -⟩ := exists_orthogonal_mate_reducedRow_of_card_sub_two hn e hF' hrow
  refine ⟨L, fun r ↦ ?_⟩
  have hback : F r = (F' r).isotopicMap (Equiv.refl α) (Equiv.refl α) ((F r).rowEquiv e) := by
    ext i j; simp [F']
  have hLback : L = L.isotopicMap (Equiv.refl α) (Equiv.refl α) (Equiv.refl α) := by
    ext i j; simp
  rw [hback, hLback]
  exact (hL r).isotopicMap (Equiv.refl α) (Equiv.refl α) ((F r).rowEquiv e) (Equiv.refl α)

/-- Every mutually orthogonal family of `|α| - 2` Latin squares on a finite carrier `α` extends to
a complete family of `|α| - 1` mutually orthogonal Latin squares on `α`. -/
theorem exists_extend_mols_sub_two_to_sub_one {α : Type*} [Fintype α]
    {F : Fin (Fintype.card α - 2) → LatinSquare α} (hF : AreMutuallyOrthogonal F) :
    ∃ G : Fin (Fintype.card α - 1) → LatinSquare α,
      AreMutuallyOrthogonal G ∧ ∀ r : Fin (Fintype.card α - 2), G ⟨r.val, by omega⟩ = F r := by
  by_cases hn : 2 ≤ Fintype.card α
  · obtain ⟨L, hL⟩ := exists_orthogonal_mate_of_card_sub_two hn hF
    let G : Fin (Fintype.card α - 1) → LatinSquare α := fun k ↦
      if hk : k.val < Fintype.card α - 2 then F ⟨k.val, hk⟩ else L
    refine ⟨G, fun j k hjk ↦ ?_, fun r ↦ by simp [G, r.isLt]⟩
    dsimp only [G]
    split_ifs with hj hk hk
    · exact hF (fun heq ↦ hjk (Fin.ext (Fin.mk.inj heq)))
    · exact hL ⟨j.val, hj⟩
    · exact (hL ⟨k.val, hk⟩).symm
    · have := j.isLt; have := k.isLt; exact (hjk (Fin.ext (by omega))).elim
  · refine ⟨fun k ↦ False.elim (by have := k.isLt; omega), fun j _ _ ↦ ?_, fun r ↦ ?_⟩
    · exact False.elim (by have := j.isLt; omega)
    · exact False.elim (by have := r.isLt; omega)

end DeficiencyOne

/-! ### Part 2: Parallel classes and non-collinearity strongly regular graph -/

section NonCollinearSRG

/-- Coordinate / symbol evaluation of the `2 + m` parallel line classes on `α × α` associated with
`F : Fin m → LatinSquare α`: `Sum.inl 0` selects the row `p.1`, `Sum.inl 1` selects the column
`p.2`, and `Sum.inr r` selects `F r p.1 p.2`. -/
@[expose] def molsLineVal {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) :
    Fin 2 ⊕ Fin m → α × α → α := fun c p ↦
  match c with
  | .inl ⟨0, _⟩ => p.1
  | .inl ⟨_ + 1, _⟩ => p.2
  | .inr r => F r p.1 p.2

/-- Definitional unfolding of `LatinSquare.molsLineVal`. -/
lemma molsLineVal_def {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) :
    molsLineVal F = fun c p ↦
      match c with
      | .inl ⟨0, _⟩ => p.1
      | .inl ⟨_ + 1, _⟩ => p.2
      | .inr r => F r p.1 p.2 := rfl

/-- Evaluation of `molsLineVal F` at `Sum.inl 0` is the row coordinate `p.1`. -/
@[simp, grind =]
lemma molsLineVal_inl_zero {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) (p : α × α) :
    molsLineVal F (Sum.inl 0) p = p.1 := rfl

/-- Evaluation of `molsLineVal F` at `Sum.inl 1` is the column coordinate `p.2`. -/
@[simp, grind =]
lemma molsLineVal_inl_one {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) (p : α × α) :
    molsLineVal F (Sum.inl 1) p = p.2 := rfl

/-- Evaluation of `molsLineVal F` at `Sum.inr r` is `F r p.1 p.2`. -/
@[simp, grind =]
lemma molsLineVal_inr {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) (r : Fin m)
    (p : α × α) : molsLineVal F (Sum.inr r) p = F r p.1 p.2 := rfl

/-- Any two distinct parallel classes of a mutually orthogonal family `F` define a bijection
`α × α → α × α` via `(molsLineVal F c₁ p, molsLineVal F c₂ p)`. -/
theorem bijective_molsLineVal_pair {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) {c₁ c₂ : Fin 2 ⊕ Fin m} (hne : c₁ ≠ c₂) :
    Function.Bijective (fun p : α × α ↦ (molsLineVal F c₁ p, molsLineVal F c₂ p)) := by
  classical
  rcases c₁ with i₁ | r₁ <;> rcases c₂ with i₂ | r₂
  · fin_cases i₁ <;> fin_cases i₂
    · exact (hne rfl).elim
    · exact Function.bijective_id
    · exact (Equiv.prodComm α α).bijective
    · exact (hne rfl).elim
  · fin_cases i₁
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨fun q ↦ (q.1, (F r₂).ldiv q.1 q.2), fun ⟨x, y⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨fun q ↦ ((F r₂).rdiv q.2 q.1, q.1), fun ⟨x, y⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
  · fin_cases i₂
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨fun q ↦ (q.2, (F r₁).ldiv q.2 q.1), fun ⟨x, y⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨fun q ↦ ((F r₁).rdiv q.1 q.2, q.2), fun ⟨x, y⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
  · exact hF (fun h ↦ hne (congrArg Sum.inr h))

/-- The non-collinearity simple graph on `α × α` associated with `F : Fin m → LatinSquare α`: two
cells `p, q : α × α` are adjacent iff they disagree on every parallel class `molsLineVal F c`. -/
@[expose] def nonCollinearGraph {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) :
    SimpleGraph (α × α) where
  Adj p q := ∀ c : Fin 2 ⊕ Fin m, molsLineVal F c p ≠ molsLineVal F c q
  symm := ⟨fun _ _ h c ↦ (h c).symm⟩
  loopless := ⟨fun _ h ↦ h (.inl 0) rfl⟩

/-- Definitional unfolding of `LatinSquare.nonCollinearGraph`. -/
lemma nonCollinearGraph_def {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) :
    nonCollinearGraph F =
      { Adj := fun p q ↦ ∀ c : Fin 2 ⊕ Fin m, molsLineVal F c p ≠ molsLineVal F c q
        symm := ⟨fun _ _ h c ↦ (h c).symm⟩
        loopless := ⟨fun _ h ↦ h (.inl 0) rfl⟩ } := rfl

/-- Adjacency in `nonCollinearGraph F` means disagreement on all `2 + m` parallel classes. -/
@[simp, grind =]
lemma nonCollinearGraph_adj {α : Type*} {m : ℕ} (F : Fin m → LatinSquare α) (p q : α × α) :
    (nonCollinearGraph F).Adj p q ↔
      ∀ c : Fin 2 ⊕ Fin m, molsLineVal F c p ≠ molsLineVal F c q := Iff.rfl

private lemma exists_ne_class {m : ℕ} (c : Fin 2 ⊕ Fin m) : ∃ c' : Fin 2 ⊕ Fin m, c' ≠ c := by
  cases c with
  | inl i => fin_cases i <;> [exact ⟨.inl 1, by simp⟩; exact ⟨.inl 0, by simp⟩]
  | inr _ => exact ⟨.inl 0, by simp⟩

private lemma fiber_card_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {F : Fin m → LatinSquare α} (hF : AreMutuallyOrthogonal F) (c : Fin 2 ⊕ Fin m)
    (p : α × α) :
    (Finset.univ.filter (fun q ↦ molsLineVal F c q = molsLineVal F c p)).card =
      Fintype.card α := by
  obtain ⟨c', hc'⟩ := exists_ne_class c
  have hbij := bijective_molsLineVal_pair hF hc'.symm
  rw [← Finset.card_univ (α := α)]
  refine Finset.card_bij (fun q _ ↦ molsLineVal F c' q) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro q₁ hq₁ q₂ hq₂ hval
    exact hbij.injective (Prod.ext
      ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm) hval)
  · intro y _
    obtain ⟨q, hq⟩ := hbij.surjective (molsLineVal F c p, y)
    obtain ⟨hq₁, hq₂⟩ := Prod.mk.inj hq
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq₁⟩, hq₂⟩

private lemma class_unique_of_ne {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) {p q : α × α} (hpq : p ≠ q) {c₁ c₂ : Fin 2 ⊕ Fin m}
    (h₁ : molsLineVal F c₁ p = molsLineVal F c₁ q)
    (h₂ : molsLineVal F c₂ p = molsLineVal F c₂ q) : c₁ = c₂ := by
  by_contra hne
  exact hpq ((bijective_molsLineVal_pair hF hne).injective (Prod.ext h₁ h₂))

private lemma card_offDiag_eq {γ : Type*} (s : Finset γ) :
    s.offDiag.card = s.card * (s.card - 1) := by
  classical
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

private lemma nonAdjFinset_card_eq {α : Type*} [Fintype α]
    (hn : 3 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) [DecidableRel (nonCollinearGraph F).Adj] (p : α × α) :
    (Finset.univ.filter (fun q ↦ ¬ (nonCollinearGraph F).Adj p q)).card =
      1 + (Fintype.card α - 1) * (Fintype.card α - 1) := by
  classical
  let S : Finset (α × α) := Finset.univ.filter (fun q ↦ ¬ (nonCollinearGraph F).Adj p q)
  let fib (c : Fin 2 ⊕ Fin (Fintype.card α - 3)) : Finset (α × α) :=
    (Finset.univ.filter (fun q ↦ molsLineVal F c q = molsLineVal F c p)).erase p
  have hpS : p ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (nonCollinearGraph F).loopless.irrefl p⟩
  have hS_erase : S.erase p = Finset.univ.biUnion fib := by
    ext q
    simp only [S, fib, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, nonCollinearGraph_adj, not_forall, Classical.not_not]
    grind
  have hdisj : ((Finset.univ : Finset (Fin 2 ⊕ Fin (Fintype.card α - 3))) :
      Set (Fin 2 ⊕ Fin (Fintype.card α - 3))).PairwiseDisjoint fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
    exact hne (class_unique_of_ne hF (Finset.mem_erase.mp hq₁).1.symm
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2.symm
      (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2.symm)
  have hfib_card : ∀ c, (fib c).card = Fintype.card α - 1 := fun c ↦ by
    have hp_mem : p ∈ Finset.univ.filter (fun q ↦ molsLineVal F c q = molsLineVal F c p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem hp_mem, fiber_card_eq hF c p]
  have hC_card : Fintype.card (Fin 2 ⊕ Fin (Fintype.card α - 3)) = Fintype.card α - 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rw [← Finset.card_erase_add_one hpS, hS_erase, Finset.card_biUnion hdisj]
  simp only [hfib_card, Finset.sum_const, Finset.card_univ, hC_card, smul_eq_mul]
  exact add_comm _ 1

/-- For `|α| ≥ 3`, the non-collinearity graph `nonCollinearGraph F` of `|α| - 3` MOLS on `α` is
regular of degree `2 * (|α| - 1)`. -/
theorem isRegularOfDegree_nonCollinearGraph {α : Type*} [Fintype α] (hn : 3 ≤ Fintype.card α)
    {F : Fin (Fintype.card α - 3) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    [DecidableRel (nonCollinearGraph F).Adj] :
    (nonCollinearGraph F).IsRegularOfDegree (2 * (Fintype.card α - 1)) := by
  classical
  intro p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset (α × α) := Finset.univ.filter (fun q ↦ ¬ (nonCollinearGraph F).Adj p q)
  have hpart : (nonCollinearGraph F).neighborFinset p = Finset.univ \ S := by
    ext q
    simp only [S, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_filter, true_and, not_not]
  have hcard_sum : ((nonCollinearGraph F).neighborFinset p).card + S.card =
      Fintype.card α * Fintype.card α := by
    rw [hpart, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_prod]
  rw [nonAdjFinset_card_eq hn hF p] at hcard_sum
  zify [show 1 ≤ Fintype.card α by omega] at hcard_sum ⊢
  linarith

private lemma commonNeighbors_nonAdj_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 3 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) [DecidableRel (nonCollinearGraph F).Adj] (p q : α × α) :
    Fintype.card ((nonCollinearGraph F).commonNeighbors p q) +
        (2 * (1 + (Fintype.card α - 1) * (Fintype.card α - 1))) =
      Fintype.card α * Fintype.card α +
        (Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj p x) ∩
          Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj q x)).card := by
  let Sp : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj p x)
  let Sq : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj q x)
  have hcn : Fintype.card ((nonCollinearGraph F).commonNeighbors p q) =
      (Finset.univ \ (Sp ∪ Sq)).card := by
    rw [← Set.toFinset_card]; congr 1; ext x
    simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Sp, Sq, not_or, not_not]
  rw [hcn]
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Sp ∪ Sq))
  have h2 := Finset.card_union_add_card_inter Sp Sq
  rw [Finset.card_univ, Fintype.card_prod] at h1
  rw [nonAdjFinset_card_eq hn hF p, nonAdjFinset_card_eq hn hF q] at h2
  change _ + _ = _ + (Sp ∩ Sq).card
  omega

private noncomputable def lineCrossPt {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (p q : α × α) {c₁ c₂ : Fin 2 ⊕ Fin m} (hc : c₁ ≠ c₂) :
    α × α :=
  ((bijective_molsLineVal_pair hF hc).existsUnique
    (molsLineVal F c₁ p, molsLineVal F c₂ q)).choose

private lemma lineCrossPt_spec {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) (p q : α × α) {c₁ c₂ : Fin 2 ⊕ Fin m} (hc : c₁ ≠ c₂) :
    molsLineVal F c₁ (lineCrossPt hF p q hc) = molsLineVal F c₁ p ∧
      molsLineVal F c₂ (lineCrossPt hF p q hc) = molsLineVal F c₂ q :=
  Prod.mk.inj ((bijective_molsLineVal_pair hF hc).existsUnique _).choose_spec.1

private lemma lineCrossPt_eq {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) {p q x : α × α} {c₁ c₂ : Fin 2 ⊕ Fin m} (hc : c₁ ≠ c₂)
    (h₁ : molsLineVal F c₁ p = molsLineVal F c₁ x)
    (h₂ : molsLineVal F c₂ q = molsLineVal F c₂ x) : lineCrossPt hF p q hc = x := by
  have hspec := lineCrossPt_spec hF p q hc
  exact (bijective_molsLineVal_pair hF hc).injective
    (Prod.ext (hspec.left.trans h₁) (hspec.right.trans h₂))

private lemma lineCrossPt_inj {α : Type*} {m : ℕ} {F : Fin m → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) {p q : α × α} {c d : (Fin 2 ⊕ Fin m) × (Fin 2 ⊕ Fin m)}
    (hc : c.fst ≠ c.snd) (hd : d.fst ≠ d.snd) (heq : lineCrossPt hF p q hc = lineCrossPt hF p q hd)
    (hxp : lineCrossPt hF p q hc ≠ p) (hxq : lineCrossPt hF p q hc ≠ q) : c = d := by
  have hcs := lineCrossPt_spec hF p q hc
  have hds := heq ▸ lineCrossPt_spec hF p q hd
  exact Prod.ext (class_unique_of_ne hF hxp hcs.left hds.left)
    (class_unique_of_ne hF hxq hcs.right hds.right)

/-- For `|α| ≥ 3`, every adjacent pair of vertices in `nonCollinearGraph F` has `|α| - 2` common
neighbors. -/
theorem card_commonNeighbors_nonCollinearGraph_of_adj {α : Type*} [Fintype α]
    (hn : 3 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) [DecidableRel (nonCollinearGraph F).Adj]
    {p q : α × α} (hpq : (nonCollinearGraph F).Adj p q) :
    Fintype.card ((nonCollinearGraph F).commonNeighbors p q) = Fintype.card α - 2 := by
  classical
  let C := Fin 2 ⊕ Fin (Fintype.card α - 3)
  let Sp : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj p x)
  let Sq : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj q x)
  have hinter_card : (Sp ∩ Sq).card = (Finset.univ : Finset C).offDiag.card := by
    symm
    refine Finset.card_bij (fun c hc ↦ lineCrossPt hF p q (Finset.mem_offDiag.mp hc).right.right)
      (fun c hc ↦ ?_) (fun c hc d hd heq ↦ ?_) (fun x hx ↦ ?_)
    · have hspec := lineCrossPt_spec hF p q (Finset.mem_offDiag.mp hc).right.right
      simp only [Sp, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        nonCollinearGraph_adj, not_forall, Classical.not_not]
      exact ⟨⟨c.fst, hspec.left.symm⟩, ⟨c.snd, hspec.right.symm⟩⟩
    · have hcs := lineCrossPt_spec hF p q (Finset.mem_offDiag.mp hc).right.right
      have hds := heq ▸ lineCrossPt_spec hF p q (Finset.mem_offDiag.mp hd).right.right
      exact lineCrossPt_inj hF _ _ heq
        (fun h ↦ hpq c.snd (h ▸ hcs.right)) (fun h ↦ hpq d.fst (h ▸ hds.left).symm)
    · simp only [Sp, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        nonCollinearGraph_adj, not_forall, Classical.not_not] at hx
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hx
      have hcne : c₁ ≠ c₂ := fun h ↦ hpq c₁ (hc₁.trans (h ▸ hc₂.symm))
      exact ⟨(c₁, c₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hcne⟩,
        lineCrossPt_eq hF hcne hc₁ hc₂⟩
  have hC_card : (Finset.univ : Finset C).card = Fintype.card α - 1 := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have heq := commonNeighbors_nonAdj_inter_eq hn hF p q
  rw [hinter_card, card_offDiag_eq, hC_card, Nat.sub_sub] at heq
  zify [show 1 ≤ Fintype.card α by omega, show 2 ≤ Fintype.card α by omega] at heq ⊢
  linarith

/-- For `|α| ≥ 3`, every pair of distinct non-adjacent vertices in `nonCollinearGraph F` has
exactly `2` common neighbors. -/
theorem card_commonNeighbors_nonCollinearGraph_of_not_adj {α : Type*} [Fintype α]
    (hn : 3 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) [DecidableRel (nonCollinearGraph F).Adj]
    {p q : α × α} (hne : p ≠ q) (hnot : ¬ (nonCollinearGraph F).Adj p q) :
    Fintype.card ((nonCollinearGraph F).commonNeighbors p q) = 2 := by
  classical
  let C := Fin 2 ⊕ Fin (Fintype.card α - 3)
  simp only [nonCollinearGraph_adj, not_forall, Classical.not_not] at hnot
  obtain ⟨c₀, hc₀⟩ := hnot
  let Sp : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj p x)
  let Sq : Finset (α × α) := Finset.univ.filter (fun x ↦ ¬ (nonCollinearGraph F).Adj q x)
  let L₀ : Finset (α × α) := Finset.univ.filter (fun x ↦ molsLineVal F c₀ x = molsLineVal F c₀ p)
  have hL₀_sub : L₀ ⊆ Sp ∩ Sq := fun x hx ↦ by
    have hx' := (Finset.mem_filter.mp hx).right
    simp only [Sp, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      nonCollinearGraph_adj, not_forall, Classical.not_not]
    exact ⟨⟨c₀, hx'.symm⟩, ⟨c₀, hc₀.symm.trans hx'.symm⟩⟩
  have hdiff_card : ((Sp ∩ Sq) \ L₀).card = ((Finset.univ : Finset C).erase c₀).offDiag.card := by
    symm
    refine Finset.card_bij (fun c hc ↦ lineCrossPt hF p q (Finset.mem_offDiag.mp hc).right.right)
      (fun c hc ↦ ?_) (fun c hc d hd heq ↦ ?_) (fun x hx ↦ ?_)
    · have hc_m := Finset.mem_offDiag.mp hc
      have hc₁ := (Finset.mem_erase.mp hc_m.left).left
      have hc₂ := (Finset.mem_erase.mp hc_m.right.left).left
      have hspec := lineCrossPt_spec hF p q hc_m.right.right
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · simp only [Sp, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          nonCollinearGraph_adj, not_forall, Classical.not_not]
        exact ⟨⟨c.fst, hspec.left.symm⟩, ⟨c.snd, hspec.right.symm⟩⟩
      · simp only [L₀, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hmem0
        have hxp := (bijective_molsLineVal_pair hF hc₁).injective (Prod.ext hspec.left hmem0)
        exact hc₂ (class_unique_of_ne hF hne (by simpa [hxp] using hspec.right) hc₀)
    · have hc_m := Finset.mem_offDiag.mp hc; have hd_m := Finset.mem_offDiag.mp hd
      have hcs := lineCrossPt_spec hF p q hc_m.right.right
      have hds := heq ▸ lineCrossPt_spec hF p q hd_m.right.right
      exact lineCrossPt_inj hF _ _ heq
        (fun h ↦ (Finset.mem_erase.mp hc_m.right.left).left
          (class_unique_of_ne hF hne (by simpa [h] using hcs.right) hc₀))
        (fun h ↦ (Finset.mem_erase.mp hd_m.left).left
          (class_unique_of_ne hF hne (by simpa [h] using hds.left.symm) hc₀))
    · rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxL⟩
      simp only [Sp, Sq, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        nonCollinearGraph_adj, not_forall, Classical.not_not] at hxI
      simp only [L₀, Finset.mem_filter, Finset.mem_univ, true_and] at hxL
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hxI
      have hc₁0 : c₁ ≠ c₀ := fun h ↦ hxL (by rw [← h, hc₁])
      have hc₂0 : c₂ ≠ c₀ := fun h ↦ hxL (by rw [h] at hc₂; exact hc₂.symm.trans hc₀.symm)
      have hcne : c₁ ≠ c₂ := fun h ↦
        hc₁0 (class_unique_of_ne hF hne (hc₁.trans (h ▸ hc₂.symm)) hc₀)
      exact ⟨(c₁, c₂), Finset.mem_offDiag.mpr
        ⟨Finset.mem_erase.mpr ⟨hc₁0, Finset.mem_univ _⟩,
          Finset.mem_erase.mpr ⟨hc₂0, Finset.mem_univ _⟩, hcne⟩,
        lineCrossPt_eq hF hcne hc₁ hc₂⟩
  have hC_card : ((Finset.univ : Finset C).erase c₀).card = Fintype.card α - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]; omega
  have hinter : (Sp ∩ Sq).card =
      Fintype.card α + (Fintype.card α - 2) * (Fintype.card α - 3) := by
    rw [← Finset.card_sdiff_add_card_eq_card hL₀_sub, hdiff_card, card_offDiag_eq, hC_card,
      Nat.sub_sub, fiber_card_eq hF c₀ p, add_comm]
  have heq := commonNeighbors_nonAdj_inter_eq hn hF p q
  rw [hinter] at heq
  zify [show 1 ≤ Fintype.card α by omega, show 2 ≤ Fintype.card α by omega,
    show 3 ≤ Fintype.card α by omega] at heq ⊢
  linarith

/-- For `|α| ≥ 3`, the non-collinearity graph `nonCollinearGraph F` of `|α| - 3` MOLS on `α` is
strongly regular with parameters `(|α| ^ 2, 2 * (|α| - 1), |α| - 2, 2)`. -/
theorem isSRGWith_nonCollinearGraph {α : Type*} [Fintype α] (hn : 3 ≤ Fintype.card α)
    {F : Fin (Fintype.card α - 3) → LatinSquare α} (hF : AreMutuallyOrthogonal F)
    [DecidableRel (nonCollinearGraph F).Adj] :
    (nonCollinearGraph F).IsSRGWith (Fintype.card α * Fintype.card α)
      (2 * (Fintype.card α - 1)) (Fintype.card α - 2) 2 where
  card := Fintype.card_prod α α
  regular := isRegularOfDegree_nonCollinearGraph hn hF
  of_adj _ _ h := card_commonNeighbors_nonCollinearGraph_of_adj hn hF h
  of_not_adj _ _ hne hna := card_commonNeighbors_nonCollinearGraph_of_not_adj hn hF hne hna

end NonCollinearSRG

/-! ### Part 3: Shrikhande's clique theorem and deficiency-2 MOLS completion -/

section ShrikhandeCompletion

private lemma nf_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} : y ∈ G.neighborFinset x ↔ G.Adj x y :=
  G.mem_neighborFinset x y

private lemma card_neighborFinset_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (G.neighborFinset x ∩ G.neighborFinset y).card = Fintype.card (G.commonNeighbors x y) := by
  rw [← Set.toFinset_card]; congr 1; ext z; simp [SimpleGraph.mem_commonNeighbors]

private lemma coe_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p x : V) :
    ((G.neighborFinset p ∩ G.neighborFinset x : Finset V) : Set V) = G.commonNeighbors p x := by
  ext z; simp [SimpleGraph.mem_commonNeighbors]

private lemma sum_inter_card_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    exact Finset.sum_congr rfl fun b _ ↦ by simp
  have hR : ∑ b ∈ B, (G.neighborFinset b ∩ A).card =
      ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [G.adj_comm]
  rw [hL, hR, Finset.sum_comm]

private lemma eq_pair_of_card_two {α : Type*} [DecidableEq α] {s : Finset α} {u v : α}
    (huv : u ≠ v) (hu : u ∈ s) (hv : v ∈ s) (hc : s.card = 2) : s = {u, v} :=
  (Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (Finset.mem_singleton.mp hx) ▸ hv)
    (by simp [huv, hc])).symm

private lemma card_add_le_card_sub_two {α : Type*} {s₁ s₂ A : Finset α}
    {a₁ a₂ : α} (h₁ : s₁ ⊆ A) (h₂ : s₂ ⊆ A) (hd : Disjoint s₁ s₂)
    (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂)
    (h11 : a₁ ∉ s₁) (h12 : a₁ ∉ s₂) (h21 : a₂ ∉ s₁) (h22 : a₂ ∉ s₂) :
    s₁.card + s₂.card + 2 ≤ A.card := by
  classical
  rw [← Finset.card_union_of_disjoint hd]
  have hsub : s₁ ∪ s₂ ⊆ A := Finset.union_subset h₁ h₂
  have hna₁ : a₁ ∉ s₁ ∪ s₂ := by simp [h11, h12]
  have hna₂ : a₂ ∉ s₁ ∪ s₂ := by simp [h21, h22]
  have hle := Finset.card_le_card (Finset.insert_subset ha₁ (Finset.insert_subset ha₂ hsub))
  rw [Finset.card_insert_of_notMem (by simp [hne, hna₁]), Finset.card_insert_of_notMem hna₂] at hle
  omega

private lemma card_erase_sdiff_inter {α : Type*} [DecidableEq α] {A N : Finset α} {a : α}
    (ha : a ∈ A) (haN : a ∉ N) : ((A.erase a) \ (N ∩ A)).card + (N ∩ A).card + 1 = A.card := by
  have hsub : N ∩ A ⊆ A.erase a := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ haN (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  have h2 := Finset.card_erase_add_one ha
  omega

private lemma card_erase_erase {α : Type*} [DecidableEq α] {A : Finset α} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : ((A.erase a).erase b).card + 2 = A.card := by
  have h1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, hb⟩)
  have h2 := Finset.card_erase_add_one ha
  omega

private lemma not_subset_of_mem_notMem_card_le {α : Type*} {C I : Finset α}
    {p : α} (hsub : C ⊆ I) (hpI : p ∈ I) (hpC : p ∉ C) (hle : I.card ≤ C.card) : False := by
  classical
  have h1 := Finset.card_le_card (Finset.insert_subset hpI hsub)
  rw [Finset.card_insert_of_notMem hpC] at h1
  omega

private lemma insert_eq_of_subset_card {α : Type*} [DecidableEq α] {I R : Finset α} {u : α}
    (hsub : insert u I ⊆ R) (hu : u ∉ I) (hcard : I.card + 1 = R.card) : insert u I = R :=
  Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hu]; omega)

private lemma erase_eq_insert_of_subset_card {α : Type*} [DecidableEq α] {Q I : Finset α}
    {q y : α} (hsub : Q.erase q ⊆ insert y I) (hq : q ∈ Q) (hy : y ∉ I)
    (hcard : I.card + 2 = Q.card) : Q.erase q = insert y I := by
  have h1 := Finset.card_erase_add_one hq
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hy]; omega)

private lemma ne_of_inter_eq_singleton {α : Type*} [DecidableEq α] {O Q : Finset α} {q : α}
    (hint : O ∩ Q = {q}) (hQ : 2 ≤ Q.card) : O ≠ Q := by
  rintro rfl
  simp only [Finset.inter_self] at hint
  rw [hint, Finset.card_singleton] at hQ
  omega

private lemma card_inter_sdiff_insert {α : Type*} [DecidableEq α] {H Nx Na : Finset α} {x : α}
    (hxH : x ∈ H) (hxNx : x ∉ Nx) (hxNa : x ∈ Na) :
    (Na ∩ (H ∩ Nx)).card + (Na ∩ (H \ insert x (H ∩ Nx))).card + 1 = (H ∩ Na).card := by
  have h1 : Na ∩ (H ∩ Nx) ∪ Na ∩ (H \ insert x (H ∩ Nx)) = (H ∩ Na).erase x := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro (⟨hNa, hH, hNx⟩ | ⟨hNa, hH, hnot⟩)
      · exact ⟨fun hy ↦ hxNx (hy ▸ hNx), hH, hNa⟩
      · exact ⟨fun hy ↦ hnot (Or.inl hy), hH, hNa⟩
    · rintro ⟨hne, hH, hNa⟩
      by_cases hNx : y ∈ Nx
      · exact Or.inl ⟨hNa, hH, hNx⟩
      · exact Or.inr ⟨hNa, hH, fun h ↦ h.elim (fun h ↦ hne h) (fun h ↦ hNx h.2)⟩
  have hd : Disjoint (Na ∩ (H ∩ Nx)) (Na ∩ (H \ insert x (H ∩ Nx))) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy1).2)
  rw [← Finset.card_union_of_disjoint hd, h1,
    Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxH, hxNa⟩)]

private lemma srg_A_split_and_nonadj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 5 ≤ n)
    (hl : ∀ x y : V, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = n - 2)
    (hm : ∀ x y : V, x ≠ y → ¬ G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = 2)
    {p x : V} (hpx : G.Adj p x) :
    let H := G.neighborFinset p
    let A := H ∩ G.neighborFinset x
    let B := H \ insert x A
    (∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card = n - 3) ∧
    (∀ {a₁ a₂ : V}, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ → ¬ G.Adj a₁ a₂ →
      n - 2 ≤ (G.neighborFinset a₁ ∩ B).card + (G.neighborFinset a₂ ∩ B).card) := by
  intro H A B
  have hxH : x ∈ H := (nf_iff G).mpr hpx
  have hA_card : A.card = n - 2 := hl p x hpx
  have hA_split : ∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card =
      n - 3 := fun a ha ↦ by
    obtain ⟨haH, hax⟩ := Finset.mem_inter.mp ha
    have hsum := card_inter_sdiff_insert hxH (G.notMem_neighborFinset_self x)
      ((nf_iff G).mpr ((nf_iff G).mp hax).symm)
    have hlen : (H ∩ G.neighborFinset a).card = n - 2 := hl p a ((nf_iff G).mp haH)
    dsimp only [A, B]; omega
  refine ⟨hA_split, fun {a₁ a₂} ha₁ ha₂ hne hnot ↦ ?_⟩
  obtain ⟨ha₁H, ha₁x⟩ := Finset.mem_inter.mp ha₁
  obtain ⟨ha₂H, ha₂x⟩ := Finset.mem_inter.mp ha₂
  have hpx_eq : G.neighborFinset a₁ ∩ G.neighborFinset a₂ = {p, x} :=
    eq_pair_of_card_two hpx.ne
      (Finset.mem_inter.mpr ⟨(nf_iff G).mpr ((nf_iff G).mp ha₁H).symm,
        (nf_iff G).mpr ((nf_iff G).mp ha₂H).symm⟩)
      (Finset.mem_inter.mpr ⟨(nf_iff G).mpr ((nf_iff G).mp ha₁x).symm,
        (nf_iff G).mpr ((nf_iff G).mp ha₂x).symm⟩)
      (hm a₁ a₂ hne hnot)
  have hdisj_A : Disjoint (G.neighborFinset a₁ ∩ A) (G.neighborFinset a₂ ∩ A) := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hz12 : z ∈ ({p, x} : Finset V) :=
      hpx_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz₁).left, (Finset.mem_inter.mp hz₂).left⟩
    rcases Finset.mem_insert.mp hz12 with rfl | hz'
    · exact G.notMem_neighborFinset_self z
        (Finset.mem_inter.mp (Finset.mem_inter.mp hz₁).right).left
    · rw [Finset.mem_singleton.mp hz'] at hz₁
      exact G.notMem_neighborFinset_self x
        (Finset.mem_inter.mp (Finset.mem_inter.mp hz₁).right).right
  have hle_A := card_add_le_card_sub_two Finset.inter_subset_right Finset.inter_subset_right
    hdisj_A ha₁ ha₂ hne
    (fun h ↦ G.notMem_neighborFinset_self a₁ (Finset.mem_inter.mp h).left)
    (fun h ↦ hnot ((nf_iff G).mp (Finset.mem_inter.mp h).left).symm)
    (fun h ↦ hnot ((nf_iff G).mp (Finset.mem_inter.mp h).left))
    (fun h ↦ G.notMem_neighborFinset_self a₂ (Finset.mem_inter.mp h).left)
  have hs₁ := hA_split a₁ ha₁; have hs₂ := hA_split a₂ ha₂
  omega

private lemma shrikhande_clique_ge_six {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn6 : 6 ≤ n)
    {A B : Finset V} (hA_card : A.card = n - 2)
    (he_AB : ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ n - 1)
    (hA_split : ∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card = n - 3)
    (hnonadj : ∀ {a₁ a₂ : V}, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ → ¬ G.Adj a₁ a₂ →
      n - 2 ≤ (G.neighborFinset a₁ ∩ B).card + (G.neighborFinset a₂ ∩ B).card)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) (hnot : ¬ G.Adj a₁ a₂) : False := by
  wlog hdeg : (G.neighborFinset a₂ ∩ B).card ≤ (G.neighborFinset a₁ ∩ B).card generalizing a₁ a₂
  · exact this ha₂ ha₁ hne.symm (fun h ↦ hnot h.symm) (Nat.le_of_not_ge hdeg)
  have hsum12 := hnonadj ha₁ ha₂ hne hnot
  set k := (G.neighborFinset a₁ ∩ B).card
  have hk2 : n - 2 ≤ 2 * k := by omega
  have hs₁ := hA_split a₁ ha₁
  have hk_le : k ≤ n - 3 := by omega
  have hk_ge2 : 2 ≤ k := by omega
  let U₁ : Finset V := (A.erase a₁) \ (G.neighborFinset a₁ ∩ A)
  have hU₁_card : U₁.card = k := by
    have := card_erase_sdiff_inter ha₁ (G.notMem_neighborFinset_self a₁)
    dsimp only [U₁]; omega
  have ha₁_not_U₁ : a₁ ∉ U₁ := by simp [U₁]
  have hsub_A : insert a₁ U₁ ⊆ A :=
    Finset.insert_subset ha₁ fun _ h ↦ Finset.mem_of_mem_erase (Finset.mem_sdiff.mp h).left
  have hU₁_bound : ∀ a ∈ U₁, n - 2 - k ≤ (G.neighborFinset a ∩ B).card := fun a ha ↦ by
    have ha_er := (Finset.mem_sdiff.mp ha).left
    have hnot_a : ¬ G.Adj a₁ a := fun h ↦ (Finset.mem_sdiff.mp ha).right
      (Finset.mem_inter.mpr ⟨(nf_iff G).mpr h, Finset.mem_of_mem_erase ha_er⟩)
    have := hnonadj ha₁ (Finset.mem_of_mem_erase ha_er) (Finset.mem_erase.mp ha_er).left.symm hnot_a
    omega
  let degB (a : V) : ℕ := (G.neighborFinset a ∩ B).card
  change ∑ a ∈ A, degB a ≤ n - 1 at he_AB
  have hlower : k * (n - 1 - k) ≤ ∑ a ∈ A, degB a := by
    calc k * (n - 1 - k) = k + k * (n - 2 - k) := by
          zify [show 1 ≤ n by omega, show 2 ≤ n by omega,
            show k ≤ n - 1 by omega, show k ≤ n - 2 by omega]; ring
      _ = degB a₁ + ∑ _a ∈ U₁, (n - 2 - k) := by simp [degB, k, hU₁_card]
      _ ≤ degB a₁ + ∑ a ∈ U₁, degB a := by gcongr with a ha; exact hU₁_bound a ha
      _ = ∑ a ∈ insert a₁ U₁, degB a := (Finset.sum_insert ha₁_not_U₁).symm
      _ ≤ ∑ a ∈ A, degB a := Finset.sum_le_sum_of_subset hsub_A
  have hquad : n ≤ k * (n - 1 - k) := by
    have hprod : 0 ≤ ((n : ℤ) - 3 - k) * ((k : ℤ) - 2) := mul_nonneg (by omega) (by omega)
    zify [show 1 ≤ n by omega, show k ≤ n - 1 by omega]
    linarith [show (k : ℤ) * ((n : ℤ) - 1 - k) - n =
      ((n : ℤ) - 3 - k) * (k - 2) + (n - 6) by ring, show (6 : ℤ) ≤ n by omega]
  omega

private lemma card_inter_sdiff_insert_notMem {α : Type*} [DecidableEq α] {H A Ny : Finset α}
    {x : α} (hA : A ⊆ H) (hxNy : x ∉ Ny) :
    (Ny ∩ A).card + (Ny ∩ (H \ insert x A)).card = (H ∩ Ny).card := by
  have h1 : Ny ∩ A ∪ Ny ∩ (H \ insert x A) = H ∩ Ny := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro (⟨hNy, hyA⟩ | ⟨hNy, hyH, _⟩)
      · exact ⟨hA hyA, hNy⟩
      · exact ⟨hyH, hNy⟩
    · rintro ⟨hyH, hNy⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hNy, hyA⟩
      · exact Or.inr ⟨hNy, hyH, fun h ↦ h.elim (fun h ↦ hxNy (h ▸ hNy)) (fun h ↦ hyA h)⟩
  have hd : Disjoint (Ny ∩ A) (Ny ∩ (H \ insert x A)) :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy1).2)
  rw [← Finset.card_union_of_disjoint hd, h1]

private lemma eq_erase_erase_of_card_two {α : Type*} [DecidableEq α] {B N : Finset α} {b b' : α}
    (hB : B.card = 4) (hN : (N ∩ B).card = 2) (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b')
    (hnb : b ∉ N) (hnb' : b' ∉ N) : N ∩ B = (B.erase b).erase b' := by
  have hsub : N ∩ B ⊆ (B.erase b).erase b' := fun x hx ↦
    Finset.mem_erase.mpr
      ⟨fun h ↦ hnb' (h ▸ (Finset.mem_inter.mp hx).1),
        Finset.mem_erase.mpr ⟨fun h ↦ hnb (h ▸ (Finset.mem_inter.mp hx).1),
          (Finset.mem_inter.mp hx).2⟩⟩
  have hc := card_erase_erase hb hb' hne
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma shrikhande_clique_eq_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hl : ∀ x y : V, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = 3)
    (hm : ∀ x y : V, x ≠ y → ¬ G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = 2)
    {p x : V} {A B : Finset V} (hA_def : A = G.neighborFinset p ∩ G.neighborFinset x)
    (hB_def : B = G.neighborFinset p \ insert x A) (hA_card : A.card = 3) (hB_card : B.card = 4)
    (hy_A_le : ∀ y ∈ B, (G.neighborFinset y ∩ A).card ≤ 1)
    (hA_split : ∀ a ∈ A, (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card = 2)
    (hnonadj : ∀ {a₁ a₂ : V}, a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ → ¬ G.Adj a₁ a₂ →
      3 ≤ (G.neighborFinset a₁ ∩ B).card + (G.neighborFinset a₂ ∩ B).card)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂) (hnot : ¬ G.Adj a₁ a₂) :
    False := by
  wlog hdeg : (G.neighborFinset a₂ ∩ B).card ≤ (G.neighborFinset a₁ ∩ B).card generalizing a₁ a₂
  · exact this ha₂ ha₁ hne.symm (fun h ↦ hnot h.symm) (Nat.le_of_not_ge hdeg)
  have hsum12 := hnonadj ha₁ ha₂ hne hnot
  have hs₁ := hA_split a₁ ha₁; have hs₂ := hA_split a₂ ha₂
  have hA_er_card : ((A.erase a₁).erase a₂).card = 1 := by
    have := card_erase_erase ha₁ ha₂ hne; omega
  obtain ⟨a₃, ha₃_eq⟩ := Finset.card_eq_one.mp hA_er_card
  have ha₃_mem : a₃ ∈ (A.erase a₁).erase a₂ := ha₃_eq ▸ Finset.mem_singleton_self a₃
  have ha₃₂ := (Finset.mem_erase.mp ha₃_mem).left
  have ha₃₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃_mem).right).left
  have ha₃A := Finset.mem_of_mem_erase (Finset.mem_erase.mp ha₃_mem).right
  have hnot₁₃ : ¬ G.Adj a₁ a₃ := fun hadj ↦ by
    have := Finset.card_pos.mpr ⟨a₃, Finset.mem_inter.mpr ⟨(nf_iff G).mpr hadj, ha₃A⟩⟩; omega
  have hsum13 := hnonadj ha₁ ha₃A ha₃₁.symm hnot₁₃
  have hA_eq : A = {a₁, a₂, a₃} := by
    ext z
    have hz := Finset.ext_iff.mp ha₃_eq z
    simp only [Finset.mem_erase, Finset.mem_singleton, Finset.mem_insert] at hz ⊢
    grind
  have hsum_ge4 : 4 ≤ ∑ y ∈ B, (G.neighborFinset y ∩ A).card := by
    rw [← sum_inter_card_comm, hA_eq, Finset.sum_insert (by simp [hne, ha₃₁.symm]),
      Finset.sum_insert (by simp [ha₃₂.symm]), Finset.sum_singleton]; omega
  have hyA_eq1 : ∀ y ∈ B, (G.neighborFinset y ∩ A).card = 1 := fun y hy ↦ by
    by_contra hne1
    have hlt0 : (G.neighborFinset y ∩ A).card = 0 := by have := hy_A_le y hy; omega
    have hle3 : ∑ z ∈ B, (G.neighborFinset z ∩ A).card ≤ 3 := by
      rw [← Finset.add_sum_erase B (fun z ↦ (G.neighborFinset z ∩ A).card) hy, hlt0, zero_add]
      calc ∑ z ∈ B.erase y, (G.neighborFinset z ∩ A).card ≤ ∑ _z ∈ B.erase y, 1 :=
            Finset.sum_le_sum fun z hz ↦ hy_A_le z (Finset.mem_of_mem_erase hz)
        _ = 3 := by simp [Finset.card_erase_of_mem hy, hB_card]
    omega
  have hyB_eq2 : ∀ y ∈ B, (G.neighborFinset y ∩ B).card = 2 := fun y hy ↦ by
    have hy' := Finset.mem_sdiff.mp (hB_def ▸ hy)
    have hyx : x ∉ G.neighborFinset y := fun h ↦ hy'.right (Finset.mem_insert_of_mem (hA_def ▸
      Finset.mem_inter.mpr ⟨hy'.left, (nf_iff G).mpr ((nf_iff G).mp h).symm⟩))
    have hsum := card_inter_sdiff_insert_notMem (hA_def ▸ Finset.inter_subset_left) hyx
    have hlen : (G.neighborFinset p ∩ G.neighborFinset y).card = 3 :=
      hl p y ((nf_iff G).mp hy'.left)
    have h1 := hyA_eq1 y hy
    rw [← hB_def] at hsum; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hsdiff_card : (B.erase b \ (G.neighborFinset b ∩ B)).card = 1 := by
    have := card_erase_sdiff_inter hb (G.notMem_neighborFinset_self b)
    have := hyB_eq2 b hb; omega
  obtain ⟨b', hb'_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hb'_mem : b' ∈ B.erase b \ (G.neighborFinset b ∩ B) := hb'_eq ▸ Finset.mem_singleton_self b'
  have hb'B := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb'_mem).left
  have hbb' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb'_mem).left).left.symm
  have hnot_bb' : ¬ G.Adj b b' := fun h ↦
    (Finset.mem_sdiff.mp hb'_mem).right (Finset.mem_inter.mpr ⟨(nf_iff G).mpr h, hb'B⟩)
  let C : Finset V := (B.erase b).erase b'
  have hC_card : C.card = 2 := by
    have := card_erase_erase hb hb'B hbb'; dsimp only [C]; omega
  have hnb_C : G.neighborFinset b ∩ B = C :=
    eq_erase_erase_of_card_two hB_card (hyB_eq2 b hb) hb hb'B hbb'
      (G.notMem_neighborFinset_self b) (fun h ↦ hnot_bb' ((nf_iff G).mp h))
  have hnb'_C : G.neighborFinset b' ∩ B = C :=
    eq_erase_erase_of_card_two hB_card (hyB_eq2 b' hb'B) hb hb'B hbb'
      (fun h ↦ hnot_bb' ((nf_iff G).mp h).symm) (G.notMem_neighborFinset_self b')
  have hC_sub : C ⊆ G.neighborFinset b ∩ G.neighborFinset b' := fun z hz ↦
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hnb_C ▸ hz)).left,
      (Finset.mem_inter.mp (hnb'_C ▸ hz)).left⟩
  have hp_in : p ∈ G.neighborFinset b ∩ G.neighborFinset b' := Finset.mem_inter.mpr
    ⟨(nf_iff G).mpr ((nf_iff G).mp (Finset.mem_sdiff.mp (hB_def ▸ hb)).left).symm,
      (nf_iff G).mpr ((nf_iff G).mp (Finset.mem_sdiff.mp (hB_def ▸ hb'B)).left).symm⟩
  have hp_not_C : p ∉ C := fun h ↦ G.notMem_neighborFinset_self p
    (Finset.mem_sdiff.mp (hB_def ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).left
  exact not_subset_of_mem_notMem_card_le hC_sub hp_in hp_not_C
    (by rw [hC_card, hm b b' hbb' hnot_bb'])

private lemma isClique_neighborFinset_inter_of_srg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 5 ≤ n)
    (hreg : ∀ x : V, (G.neighborFinset x).card = 2 * (n - 1))
    (hl : ∀ x y : V, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = n - 2)
    (hm : ∀ x y : V, x ≠ y → ¬ G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card = 2)
    {p x : V} (hpx : G.Adj p x) :
    G.IsClique ((G.neighborFinset p ∩ G.neighborFinset x : Finset V) : Set V) := by
  let H := G.neighborFinset p; let A := H ∩ G.neighborFinset x; let B := H \ insert x A
  have hxH : x ∈ H := (nf_iff G).mpr hpx
  have hxA : x ∉ A := fun h ↦ G.notMem_neighborFinset_self x (Finset.mem_inter.mp h).right
  have hA_card : A.card = n - 2 := hl p x hpx
  have hB_card : B.card = n - 1 := by
    have hH := hreg p
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.insert_subset hxH (Finset.inter_subset_left : A ⊆ H))
    rw [Finset.card_insert_of_notMem hxA, hA_card, hH] at h1
    change (H \ insert x (H ∩ G.neighborFinset x)).card = n - 1
    omega
  have hy_A_le : ∀ y ∈ B, (G.neighborFinset y ∩ A).card ≤ 1 := fun y hy ↦ by
    obtain ⟨hyH, hy_not⟩ := Finset.mem_sdiff.mp hy
    have hyx : y ≠ x := fun h ↦ hy_not (Finset.mem_insert.mpr (Or.inl h))
    have hnot : ¬ G.Adj x y := fun h ↦
      hy_not (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hyH, (nf_iff G).mpr h⟩))
    have hp_not_H : p ∉ H := G.notMem_neighborFinset_self p
    have hp_xy : p ∈ G.neighborFinset x ∩ G.neighborFinset y :=
      Finset.mem_inter.mpr ⟨(nf_iff G).mpr hpx.symm, (nf_iff G).mpr ((nf_iff G).mp hyH).symm⟩
    have hmxy := hm x y hyx.symm hnot
    have hsub : insert p (G.neighborFinset y ∩ A) ⊆ G.neighborFinset x ∩ G.neighborFinset y :=
      fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hp_xy
        · exact Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).2, (Finset.mem_inter.mp hw).1⟩
    have hpA : p ∉ G.neighborFinset y ∩ A := fun h ↦
      hp_not_H (Finset.mem_inter.mp (Finset.mem_inter.mp h).2).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hpA, hmxy] at hle
    omega
  have he_AB : ∑ a ∈ A, (G.neighborFinset a ∩ B).card ≤ n - 1 := by
    rw [sum_inter_card_comm]
    calc ∑ y ∈ B, (G.neighborFinset y ∩ A).card ≤ ∑ _y ∈ B, 1 :=
          Finset.sum_le_sum fun y hy ↦ hy_A_le y hy
      _ = n - 1 := by simp [hB_card]
  obtain ⟨hA_split, hnonadj⟩ := srg_A_split_and_nonadj G hn hl hm hpx
  by_contra hnot_clique
  simp only [SimpleGraph.IsClique, Set.Pairwise, Finset.mem_coe] at hnot_clique
  push Not at hnot_clique
  obtain ⟨a₁, ha₁, a₂, ha₂, hne₁₂, hnot₁₂⟩ := hnot_clique
  by_cases hn6 : 6 ≤ n
  · exact shrikhande_clique_ge_six G hn6 hA_card he_AB hA_split hnonadj ha₁ ha₂ hne₁₂ hnot₁₂
  · have hn5 : n = 5 := by omega
    subst hn5
    exact shrikhande_clique_eq_five G hl hm rfl rfl hA_card hB_card hy_A_le hA_split hnonadj
      ha₁ ha₂ hne₁₂ hnot₁₂

/-- Shrikhande's (1959/1961) neighborhood clique property for `|α| ≥ 5`: for any two adjacent
vertices `p, x` in `nonCollinearGraph F`, their common neighborhood in `nonCollinearGraph F` is a
clique. -/
theorem isClique_commonNeighbors_nonCollinearGraph {α : Type*} [Fintype α]
    (hn : 5 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) {p x : α × α} (hpx : (nonCollinearGraph F).Adj p x) :
    (nonCollinearGraph F).IsClique ((nonCollinearGraph F).commonNeighbors p x) := by
  classical
  let G := nonCollinearGraph F
  rw [← coe_neighborFinset_inter G p x]
  exact isClique_neighborFinset_inter_of_srg G hn
    (fun v ↦ by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact isRegularOfDegree_nonCollinearGraph (by omega) hF v)
    (fun u v huv ↦ by
      rw [card_neighborFinset_inter_eq]
      exact card_commonNeighbors_nonCollinearGraph_of_adj (by omega) hF huv)
    (fun u v hne hnot ↦ by
      rw [card_neighborFinset_inter_eq]
      exact card_commonNeighbors_nonCollinearGraph_of_not_adj (by omega) hF hne hnot) hpx

private lemma isClique_opposite_of_nClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : 5 ≤ n)
    (hreg : ∀ v : V, (G.neighborFinset v).card = 2 * (n - 1))
    (hl : ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = n - 2)
    (hlocal : ∀ p x : V, G.Adj p x →
      G.IsClique ((G.neighborFinset p ∩ G.neighborFinset x : Finset V) : Set V))
    {Q : Finset V} (hQ_clique : G.IsClique (Q : Set V)) (hQ_card : Q.card = n)
    {q : V} (hq : q ∈ Q) :
    G.IsClique ((insert q (G.neighborFinset q \ Q.erase q) : Finset V) : Set V) ∧
      (insert q (G.neighborFinset q \ Q.erase q)).card = n ∧
      (insert q (G.neighborFinset q \ Q.erase q)) ∩ Q = {q} := by
  let Rq := G.neighborFinset q \ Q.erase q
  have hQ_sub : Q.erase q ⊆ G.neighborFinset q := fun y hy ↦ (nf_iff G).mpr
    (hQ_clique hq (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).left.symm)
  have hq_not_Nq : q ∉ G.neighborFinset q := G.notMem_neighborFinset_self q
  have hreg_q := hreg q
  have hRq_card : Rq.card = n - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hQ_sub
    have h2 := Finset.card_erase_add_one hq
    change (G.neighborFinset q \ Q.erase q).card = n - 1
    omega
  have hcard_ins : (insert q Rq).card = n := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hq_not_Nq (Finset.mem_sdiff.mp h).1), hRq_card]
    omega
  have hinter : insert q Rq ∩ Q = {q} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_singleton, Rq]
    constructor
    · rintro ⟨rfl | ⟨_, hnot⟩, hwQ⟩
      · rfl
      · by_contra hne
        exact hnot ⟨hne, hwQ⟩
    · rintro rfl
      exact ⟨Or.inl rfl, hq⟩
  obtain ⟨y₀, hy₀⟩ : (Q.erase q).Nonempty :=
    Finset.card_pos.mp (by have := Finset.card_erase_add_one hq; omega)
  have hy₀_adj : G.Adj q y₀ := (nf_iff G).mp (hQ_sub hy₀)
  have hCy₀_eq : insert y₀ (G.neighborFinset q ∩ G.neighborFinset y₀) = Q.erase q :=
    (erase_eq_insert_of_subset_card (fun w hw ↦ by
      by_cases hwy : w = y₀
      · exact Finset.mem_insert.mpr (Or.inl hwy)
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hQ_sub hw, (nf_iff G).mpr
          (hQ_clique (Finset.mem_of_mem_erase hy₀) (Finset.mem_of_mem_erase hw) (Ne.symm hwy))⟩))
      hq (fun h ↦ G.notMem_neighborFinset_self y₀ (Finset.mem_inter.mp h).right)
      (by rw [hl q y₀ hy₀_adj, hQ_card]; omega)).symm
  have hRq_clique : G.IsClique (Rq : Set V) := by
    intro u hu v hv huv
    obtain ⟨huN, hu_not⟩ := Finset.mem_sdiff.mp hu
    have huv_q : G.Adj q u := (nf_iff G).mp huN
    have hu_not_y₀ : u ≠ y₀ ∧ ¬ G.Adj u y₀ := by
      rw [← hCy₀_eq, Finset.mem_insert, Finset.mem_inter, nf_iff G, nf_iff G] at hu_not
      push Not at hu_not; exact ⟨hu_not.left, fun h ↦ hu_not.right huv_q h.symm⟩
    let Cu := insert u (G.neighborFinset q ∩ G.neighborFinset u)
    have hCu_disj : Disjoint Cu (Q.erase q) := Finset.disjoint_left.mpr fun w hwCu hwQ ↦ by
      rw [← hCy₀_eq] at hwQ
      rcases Finset.mem_insert.mp hwCu with rfl | hwCu
      · exact hu_not (hCy₀_eq ▸ hwQ)
      · rcases Finset.mem_insert.mp hwQ with rfl | hwQ
        · exact hu_not_y₀.right ((nf_iff G).mp (Finset.mem_inter.mp hwCu).right)
        · have hqw := (nf_iff G).mp (Finset.mem_inter.mp hwCu).left
          have hu_in : u ∈ G.neighborFinset q ∩ G.neighborFinset w := Finset.mem_inter.mpr
            ⟨huN, (nf_iff G).mpr ((nf_iff G).mp (Finset.mem_inter.mp hwCu).right).symm⟩
          have hy_in : y₀ ∈ G.neighborFinset q ∩ G.neighborFinset w := Finset.mem_inter.mpr
            ⟨hQ_sub hy₀, (nf_iff G).mpr ((nf_iff G).mp (Finset.mem_inter.mp hwQ).right).symm⟩
          exact hu_not_y₀.right (hlocal q w hqw hu_in hy_in hu_not_y₀.left)
    have hCu_sub : Cu ⊆ Rq := fun w hw ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ huN) (fun h ↦ (Finset.mem_inter.mp h).left),
        Finset.disjoint_left.mp hCu_disj hw⟩
    have hu_not_inter : u ∉ G.neighborFinset q ∩ G.neighborFinset u :=
      fun h ↦ G.notMem_neighborFinset_self u (Finset.mem_inter.mp h).right
    have hCu_eq : Cu = Rq :=
      insert_eq_of_subset_card hCu_sub hu_not_inter (by rw [hl q u huv_q, hRq_card]; omega)
    rcases Finset.mem_insert.mp (hCu_eq ▸ hv) with rfl | hv_in
    · exact (huv rfl).elim
    · exact (nf_iff G).mp (Finset.mem_inter.mp hv_in).right
  refine ⟨?_, hcard_ins, hinter⟩
  rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem
    (fun h ↦ hq_not_Nq (Finset.mem_sdiff.mp h).left)]
  exact ⟨hRq_clique, fun w hw ↦ (nf_iff G).mp (Finset.mem_sdiff.mp hw).left⟩

private lemma two_nCliques_eq_of_inter_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hl : ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = n - 2)
    {C₁ C₂ : Finset V} (hC₁ : G.IsClique (C₁ : Set V)) (hC₂ : G.IsClique (C₂ : Set V))
    (hc₁ : C₁.card = n) (hc₂ : C₂.card = n) {u v : V} (hu₁ : u ∈ C₁) (hu₂ : u ∈ C₂)
    (hv₁ : v ∈ C₁) (hv₂ : v ∈ C₂) (huv : u ≠ v) : C₁ = C₂ := by
  have hadj : G.Adj u v := hC₁ hu₁ hv₁ huv
  have erase_eq : ∀ {C : Finset V}, G.IsClique (C : Set V) → C.card = n →
      u ∈ C → v ∈ C → (C.erase u).erase v = G.neighborFinset u ∩ G.neighborFinset v := by
    intro C hC hc hu hv
    have hsub : (C.erase u).erase v ⊆ G.neighborFinset u ∩ G.neighborFinset v := fun w hw ↦
      Finset.mem_inter.mpr
        ⟨(nf_iff G).mpr (hC hu (Finset.mem_of_mem_erase (Finset.mem_erase.mp hw).right)
            (Finset.mem_erase.mp (Finset.mem_erase.mp hw).right).left.symm),
          (nf_iff G).mpr (hC hv (Finset.mem_of_mem_erase (Finset.mem_erase.mp hw).right)
            (Finset.mem_erase.mp hw).left.symm)⟩
    have hlu := hl u v hadj
    have h1 := card_erase_erase hu hv huv
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have heq := (erase_eq hC₁ hc₁ hu₁ hv₁).trans (erase_eq hC₂ hc₂ hu₂ hv₂).symm
  ext w
  by_cases hwu : w = u
  · subst hwu; simp [hu₁, hu₂]
  · by_cases hwv : w = v
    · subst hwv; simp [hv₁, hv₂]
    · have := Finset.ext_iff.mp heq w
      simpa [Finset.mem_erase, hwu, hwv] using this

private lemma opp_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (hl : ∀ u v : V, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = n - 2)
    {Q : Finset V} (hQc : G.IsClique (Q : Set V)) (hQn : Q.card = n)
    {q₁ q₂ : V} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂) :
    Disjoint (insert q₁ (G.neighborFinset q₁ \ Q.erase q₁))
      (insert q₂ (G.neighborFinset q₂ \ Q.erase q₂)) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hz_ne1 : z ≠ q₁ := fun h ↦ (Finset.mem_insert.mp (h ▸ hz₂)).elim
    hne (fun hz₂' ↦ (Finset.mem_sdiff.mp hz₂').right (Finset.mem_erase.mpr ⟨hne, hq₁⟩))
  have hz_ne2 : z ≠ q₂ := fun h ↦ (Finset.mem_insert.mp (h ▸ hz₁)).elim
    hne.symm (fun hz₁' ↦ (Finset.mem_sdiff.mp hz₁').right (Finset.mem_erase.mpr ⟨hne.symm, hq₂⟩))
  have hz₁' := Finset.mem_sdiff.mp ((Finset.mem_insert.mp hz₁).resolve_left hz_ne1)
  have hz₂' := Finset.mem_sdiff.mp ((Finset.mem_insert.mp hz₂).resolve_left hz_ne2)
  have hQer_sub : Q.erase q₁ ⊆ insert q₂ (G.neighborFinset q₁ ∩ G.neighborFinset q₂) := fun w hw ↦
    by_cases (fun hw2 : w = q₂ ↦ Finset.mem_insert.mpr (Or.inl hw2)) fun hw2 ↦
      Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨(nf_iff G).mpr (hQc hq₁ (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).left.symm),
          (nf_iff G).mpr (hQc hq₂ (Finset.mem_of_mem_erase hw) (Ne.symm hw2))⟩)
  have hq₂_not : q₂ ∉ G.neighborFinset q₁ ∩ G.neighborFinset q₂ :=
    fun h ↦ G.notMem_neighborFinset_self q₂ (Finset.mem_inter.mp h).right
  have h2 : 2 ≤ n := hQn ▸ Finset.one_lt_card.mpr ⟨q₁, hq₁, q₂, hq₂, hne⟩
  have hQer_eq : Q.erase q₁ = insert q₂ (G.neighborFinset q₁ ∩ G.neighborFinset q₂) :=
    erase_eq_insert_of_subset_card hQer_sub hq₁ hq₂_not
      (by rw [hl q₁ q₂ (hQc hq₁ hq₂ hne), hQn]; omega)
  exact hz₁'.right
    (hQer_eq ▸ Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz₁'.left, hz₂'.left⟩))

/-- For `|α| ≥ 5`, any mutually orthogonal family `F` of `|α| - 3` Latin squares on `α` admits
two mutually orthogonal Latin squares `L₁, L₂` on `α`, each orthogonal to every `F r`. -/
theorem exists_two_orthogonal_mates_of_card_sub_three {α : Type*} [Fintype α]
    (hn : 5 ≤ Fintype.card α) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) :
    ∃ L₁ L₂ : LatinSquare α, L₁.Orthogonal L₂ ∧
      ∀ r, (F r).Orthogonal L₁ ∧ (F r).Orthogonal L₂ := by
  classical
  let n := Fintype.card α; let G := nonCollinearGraph F
  have hreg : ∀ v, (G.neighborFinset v).card = 2 * (n - 1) := fun v ↦ by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_nonCollinearGraph (by omega) hF v
  have hl : ∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card = n - 2 :=
    fun u v huv ↦ by
      rw [card_neighborFinset_inter_eq]
      exact card_commonNeighbors_nonCollinearGraph_of_adj (by omega) hF huv
  have hlocal : ∀ p x : α × α, G.Adj p x →
      G.IsClique ((G.neighborFinset p ∩ G.neighborFinset x : Finset (α × α)) : Set (α × α)) :=
    fun p x hpx ↦ (coe_neighborFinset_inter G p x).symm ▸
      isClique_commonNeighbors_nonCollinearGraph hn hF hpx
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  let p₀ : α × α := (a₀, a₀)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hreg p₀]; omega : 0 < (G.neighborFinset p₀).card)
  have hpx₀ : G.Adj p₀ x₀ := (nf_iff G).mp hx₀
  let Q₀ : Finset (α × α) := insert p₀ (insert x₀ (G.neighborFinset p₀ ∩ G.neighborFinset x₀))
  have hx₀_not : x₀ ∉ G.neighborFinset p₀ ∩ G.neighborFinset x₀ :=
    fun h ↦ G.notMem_neighborFinset_self x₀ (Finset.mem_inter.mp h).right
  have hp₀_not : p₀ ∉ insert x₀ (G.neighborFinset p₀ ∩ G.neighborFinset x₀) := by
    simp only [Finset.mem_insert, Finset.mem_inter, G.notMem_neighborFinset_self, false_and,
      or_false]; exact hpx₀.ne
  have hQ₀_card : Q₀.card = n := by
    dsimp only [Q₀]
    rw [Finset.card_insert_of_notMem hp₀_not, Finset.card_insert_of_notMem hx₀_not,
      hl p₀ x₀ hpx₀]; omega
  have hQ₀_clique : G.IsClique (Q₀ : Set (α × α)) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hp₀_not]
    refine ⟨?_, fun z hz ↦ (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hpx₀)
      (fun h ↦ (nf_iff G).mp (Finset.mem_inter.mp h).left)⟩
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem hx₀_not]
    exact ⟨hlocal p₀ x₀ hpx₀, fun z hz ↦ (nf_iff G).mp (Finset.mem_inter.mp hz).right⟩
  let opp (Q : Finset (α × α)) (q : α × α) : Finset (α × α) :=
    insert q (G.neighborFinset q \ Q.erase q)
  have hopp_cover : ∀ {Q : Finset (α × α)}, G.IsClique (Q : Set (α × α)) → Q.card = n →
      Q.biUnion (opp Q) = Finset.univ := fun {Q} hQc hQn ↦ by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion fun q₁ hq₁ q₂ hq₂ hne ↦
      opp_pairwiseDisjoint G hl hQc hQn hq₁ hq₂ hne]
    have hterm : ∀ q ∈ Q, (opp Q q).card = n :=
      fun q hq ↦ (isClique_opposite_of_nClique G hn hreg hl hlocal hQc hQn hq).right.left
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hQn, smul_eq_mul, Finset.card_univ,
      Fintype.card_prod]
  let R₀ : Finset (α × α) := opp Q₀ p₀
  have hR₀_prop := isClique_opposite_of_nClique G hn hreg hl hlocal hQ₀_clique hQ₀_card
    (Finset.mem_insert_self p₀ _)
  have hR₀_clique : G.IsClique (R₀ : Set (α × α)) := hR₀_prop.left
  have hR₀_card : R₀.card = n := hR₀_prop.right.left
  have hR₀_inter : R₀ ∩ Q₀ = {p₀} := hR₀_prop.right.right
  have hKp₀ : opp R₀ p₀ = Q₀ := by
    have hp₀R : p₀ ∈ R₀ := Finset.mem_insert_self p₀ _
    have hsub : Q₀ ⊆ opp R₀ p₀ := fun z hz ↦ by
      by_cases hzp : z = p₀
      · rw [hzp]; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
          ⟨(nf_iff G).mpr (hQ₀_clique (Finset.mem_insert_self p₀ _) hz (Ne.symm hzp)),
            fun hzR ↦ ?_⟩)
        have hmem : z ∈ R₀ ∩ Q₀ := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hzR, hz⟩
        rw [hR₀_inter] at hmem; exact hzp (Finset.mem_singleton.mp hmem)
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [hQ₀_card, (isClique_opposite_of_nClique G hn hreg hl hlocal hR₀_clique hR₀_card
        hp₀R).right.left])).symm
  have hcoord : ∀ {Q : Finset (α × α)}, G.IsClique (Q : Set (α × α)) → Q.card = n →
      ∀ p : α × α, ∃! q : α × α, q ∈ Q ∧ p ∈ opp Q q := fun hQc hQn p ↦ by
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp
      (by rw [hopp_cover hQc hQn]; exact Finset.mem_univ p)
    refine ⟨q, ⟨hq, hpq⟩, fun q' ⟨hq', hpq'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp
      (opp_pairwiseDisjoint G hl hQc hQn hq hq' (Ne.symm hne)) hpq hpq'
  let rowPt (p : α × α) : Q₀ :=
    ⟨(hcoord hQ₀_clique hQ₀_card p).choose, (hcoord hQ₀_clique hQ₀_card p).choose_spec.left.left⟩
  let colPt (p : α × α) : R₀ :=
    ⟨(hcoord hR₀_clique hR₀_card p).choose, (hcoord hR₀_clique hR₀_card p).choose_spec.left.left⟩
  have hrow_mem : ∀ p, p ∈ opp Q₀ (rowPt p).val :=
    fun p ↦ (hcoord hQ₀_clique hQ₀_card p).choose_spec.left.right
  have hcol_mem : ∀ p, p ∈ opp R₀ (colPt p).val :=
    fun p ↦ (hcoord hR₀_clique hR₀_card p).choose_spec.left.right
  have opp_ne_self : ∀ {Q : Finset (α × α)} {q : α × α},
      G.IsClique (Q : Set (α × α)) → Q.card = n → q ∈ Q → opp Q q ≠ Q := fun hQc hQn hq ↦
    ne_of_inter_eq_singleton
      (isClique_opposite_of_nClique G hn hreg hl hlocal hQc hQn hq).right.right (by omega)
  have hpair_inj : Function.Injective (fun p : α × α ↦ (rowPt p, colPt p)) := by
    intro p₁ p₂ heq
    let q := rowPt p₁; let r := colPt p₁
    have hp₂q : p₂ ∈ opp Q₀ q.val := (congrArg Subtype.val (Prod.mk.inj heq).left) ▸ hrow_mem p₂
    have hp₂r : p₂ ∈ opp R₀ r.val := (congrArg Subtype.val (Prod.mk.inj heq).right) ▸ hcol_mem p₂
    by_contra hpne
    have hRq := isClique_opposite_of_nClique G hn hreg hl hlocal hQ₀_clique hQ₀_card q.property
    have hKr := isClique_opposite_of_nClique G hn hreg hl hlocal hR₀_clique hR₀_card r.property
    have hcl_eq : opp Q₀ q.val = opp R₀ r.val :=
      two_nCliques_eq_of_inter_two G hl hRq.left hKr.left hRq.right.left hKr.right.left
        (hrow_mem p₁) (hcol_mem p₁) hp₂q hp₂r hpne
    by_cases hqp : q.val = p₀
    · exact opp_ne_self hR₀_clique hR₀_card r.property (by dsimp only [R₀]; rw [← hcl_eq, hqp])
    · have hrp : r.val = p₀ := by
        by_contra hrp
        have hq_Kr : q.val ∈ opp R₀ r.val := by rw [← hcl_eq]; exact Finset.mem_insert_self _ _
        have hq_Kp₀ : q.val ∈ opp R₀ p₀ := by rw [hKp₀]; exact q.property
        exact Finset.disjoint_left.mp
          (opp_pairwiseDisjoint G hl hR₀_clique hR₀_card r.property
            (Finset.mem_insert_self p₀ _) hrp) hq_Kr hq_Kp₀
      exact opp_ne_self hQ₀_clique hQ₀_card q.property (by rw [hcl_eq, hrp, hKp₀])
  have mkSquare : ∀ {Q : Finset (α × α)} (hQc : G.IsClique (Q : Set (α × α))) (hQn : Q.card = n)
      (pt : α × α → Q) (_ : ∀ p, p ∈ opp Q (pt p).val) (e : Q ≃ α),
      ∃ L : LatinSquare α, (∀ i j, L i j = e (pt (i, j))) ∧ ∀ r, (F r).Orthogonal L := by
    intro Q hQc hQn pt hmem e
    have hline : ∀ {c : Fin 2 ⊕ Fin (Fintype.card α - 3)} {p₁ p₂},
        pt p₁ = pt p₂ → molsLineVal F c p₁ = molsLineVal F c p₂ → p₁ = p₂ := by
      intro c p₁ p₂ hq hc
      by_contra hpne
      have hRq := isClique_opposite_of_nClique G hn hreg hl hlocal hQc hQn (pt p₁).property
      exact hRq.left (hmem p₁) ((congrArg Subtype.val hq) ▸ hmem p₂) hpne c hc
    refine ⟨⟨fun i j ↦ e (pt (i, j)),
      fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦
        (Prod.mk.inj (hline (c := .inl 0) (e.injective hj) rfl)).right,
      fun j ↦ Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦
        (Prod.mk.inj (hline (c := .inl 1) (e.injective hi) rfl)).left⟩,
      fun _ _ ↦ rfl, fun r ↦ ?_⟩
    rw [orthogonal_iff_injective]; intro p₁ p₂ heq
    exact hline (c := .inr r) (e.injective (Prod.mk.inj heq).right) (Prod.mk.inj heq).left
  let e₁ : Q₀ ≃ α := (Fintype.equivFinOfCardEq (by simp [hQ₀_card, n])).trans
    (Fintype.equivFin α).symm
  let e₂ : R₀ ≃ α := (Fintype.equivFinOfCardEq (by simp [hR₀_card, n])).trans
    (Fintype.equivFin α).symm
  obtain ⟨L₁, hL₁, hFL₁⟩ := mkSquare hQ₀_clique hQ₀_card rowPt hrow_mem e₁
  obtain ⟨L₂, hL₂, hFL₂⟩ := mkSquare hR₀_clique hR₀_card colPt hcol_mem e₂
  refine ⟨L₁, L₂, ?_, fun r ↦ ⟨hFL₁ r, hFL₂ r⟩⟩
  rw [orthogonal_iff_injective]; intro p₁ p₂ heq
  simp only [hL₁, hL₂, Prod.mk.injEq] at heq
  exact hpair_inj (Prod.ext (e₁.injective heq.left) (e₂.injective heq.right))

/-- Shrikhande's (1961) completion theorem for deficiency-`2` MOLS: on any finite carrier `α` with
`Fintype.card α ≠ 4`, every mutually orthogonal family of `|α| - 3` Latin squares extends to a
complete family of `|α| - 1` mutually orthogonal Latin squares. -/
theorem exists_extend_mols_sub_three_to_sub_one {α : Type*} [Fintype α]
    (hne4 : Fintype.card α ≠ 4) {F : Fin (Fintype.card α - 3) → LatinSquare α}
    (hF : AreMutuallyOrthogonal F) :
    ∃ G : Fin (Fintype.card α - 1) → LatinSquare α,
      AreMutuallyOrthogonal G ∧ ∀ r : Fin (Fintype.card α - 3), G ⟨r.val, by omega⟩ = F r := by
  have of_prime : ∀ {p : ℕ}, Nat.Prime p → Fintype.card α = p → p ≤ 3 →
      ∃ G : Fin (Fintype.card α - 1) → LatinSquare α,
        AreMutuallyOrthogonal G ∧ ∀ r : Fin (Fintype.card α - 3), G ⟨r.val, by omega⟩ = F r := by
    intro p hp hcard hle
    obtain ⟨G₀, hG₀⟩ := existsCompleteMOLS_of_prime hp
    exact ⟨fun k ↦ (G₀ (finCongr (by omega) k)).congr (Fintype.equivFinOfCardEq hcard).symm,
      hG₀.congr (finCongr (by omega)) (Fintype.equivFinOfCardEq hcard).symm,
      fun r ↦ False.elim (by have := r.isLt; omega)⟩
  by_cases hle1 : Fintype.card α ≤ 1
  · exact ⟨fun k ↦ False.elim (by have := k.isLt; omega),
      fun j _ _ ↦ False.elim (by have := j.isLt; omega),
      fun r ↦ False.elim (by have := r.isLt; omega)⟩
  · by_cases h2 : Fintype.card α = 2
    · exact of_prime Nat.prime_two h2 (by omega)
    · by_cases h3 : Fintype.card α = 3
      · exact of_prime Nat.prime_three h3 (by omega)
      · have hn5 : 5 ≤ Fintype.card α := by omega
        obtain ⟨L₁, L₂, h12, hFL⟩ := exists_two_orthogonal_mates_of_card_sub_three hn5 hF
        let G1 (k : Fin (Fintype.card α - 1)) : LatinSquare α :=
          if k.val = Fintype.card α - 3 then L₁ else L₂
        let G (k : Fin (Fintype.card α - 1)) : LatinSquare α :=
          if hk : k.val < Fintype.card α - 3 then F ⟨k.val, hk⟩ else G1 k
        have hG_lt : ∀ {j k : Fin (Fintype.card α - 1)},
            j.val < k.val → (G j).Orthogonal (G k) := by
          intro j k hjk
          dsimp only [G]
          split_ifs with hj hk
          · exact hF (Fin.ne_of_val_ne hjk.ne)
          · dsimp only [G1]; split_ifs
            · exact (hFL ⟨j.val, hj⟩).left
            · exact (hFL ⟨j.val, hj⟩).right
          · omega
          · have := k.isLt
            have hj1 : j.val = Fintype.card α - 3 := by omega
            have hk1 : k.val ≠ Fintype.card α - 3 := by omega
            dsimp only [G1]
            rw [ite_eq_left_iff.mpr fun h ↦ (h hj1).elim,
              ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim]
            exact h12
        refine ⟨G, fun j k hne ↦ (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim
          (fun h ↦ hG_lt h) (fun h ↦ (hG_lt h).symm), fun r ↦ by simp [G, r.isLt]⟩

end ShrikhandeCompletion

/-! ### Part 4: Sharpness witness for `n = 4` -/

section Sharpness

/-- Sharpness witness for `Fintype.card α ≠ 4` in Shrikhande's deficiency-`2` completion
theorem: the singleton family consisting of `LatinSquare.add (ZMod 4)` is mutually orthogonal of
size `4 - 3 = 1`, yet admits no extension to a complete family of `4 - 1 = 3` mutually orthogonal
Latin squares on `ZMod 4`. -/
theorem not_exists_extend_add_zmod_four :
    AreMutuallyOrthogonal
        (fun _ : Fin (Fintype.card (ZMod 4) - 3) ↦ LatinSquare.add (ZMod 4)) ∧
      ¬ ∃ G : Fin (Fintype.card (ZMod 4) - 1) → LatinSquare (ZMod 4),
          AreMutuallyOrthogonal G ∧
            ∀ r : Fin (Fintype.card (ZMod 4) - 3),
              G ⟨r.val, by omega⟩ = LatinSquare.add (ZMod 4) := by
  refine ⟨fun j k hjk ↦ ?_, ?_⟩
  · have hcard : Fintype.card (ZMod 4) = 4 := ZMod.card 4
    have := j.isLt; have := k.isLt
    exact (hjk (Fin.ext (by omega))).elim
  · rintro ⟨G, hG, hExt⟩
    let r₀ : Fin (Fintype.card (ZMod 4) - 3) := ⟨0, by rw [ZMod.card 4]; decide⟩
    let k₀ : Fin (Fintype.card (ZMod 4) - 1) := ⟨r₀.val, by omega⟩
    let k₁ : Fin (Fintype.card (ZMod 4) - 1) := ⟨1, by rw [ZMod.card 4]; decide⟩
    have hne : k₀ ≠ k₁ := fun h ↦ by
      have hv := congrArg Fin.val h
      simp [k₀, r₀, k₁] at hv
    have horth : (G k₀).Orthogonal (G k₁) := hG hne
    have hG0 : G k₀ = LatinSquare.add (ZMod 4) := hExt r₀
    rw [hG0] at horth
    exact not_exists_orthogonal_add_zmod_even 1 ⟨G k₁, horth⟩

end Sharpness

end LatinSquare
