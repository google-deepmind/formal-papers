module

public import PaperLib.Combinatorics.SetFamily.FranklPach

/-!
# The Erdős–Frankl–Pach Extremal Function and Ahlswede–Khachatrian Lower Bound

This module develops the extremal function `Finset.efpExtremalOn` / `Finset.efpExtremal` for the
uniform Erdős–Frankl–Pach problem, together with the missing-trace criterion for VC-dimension,
low-uniformity evaluations, the 1997 Ahlswede–Khachatrian lower-bound construction, and canonical
open conjectures:

1. **Extremal function API**: `Finset.efpExtremalOn d α` (maximum size of a `(d + 1)`-uniform
   family on `α` of VC-dimension at most `d`) and `Finset.efpExtremal d n`, with upper bound
   `Finset.card_le_efpExtremal`, attainment `Finset.exists_eq_efpExtremal`, bijection invariance
   `Finset.efpExtremalOn_congr`, the star lower bound `Finset.choose_pred_le_efpExtremal`, and
   the Frankl–Pach upper bound `Finset.efpExtremal_le_choose`.
2. **Low-uniformity evaluations**: exact formulas `Finset.efpExtremal_zero` (`M_0(n) = 1` for
   `1 ≤ n`) and `Finset.efpExtremal_one_of_four_le` (`M_1(n) = n - 1` for `4 ≤ n`), together with
   boundary evaluations `Finset.efpExtremal_zero_zero`, `Finset.efpExtremal_one_two`, and
   `Finset.efpExtremal_one_three` (`M_1(3) = 3`).
3. **Missing-trace criterion**: `Finset.vcDim_le_of_forall_exists_subset_notMem_trace` over
   arbitrary (possibly infinite) ground types.
4. **Ahlswede–Khachatrian lower bound**: `Finset.ahlswedeKhachatrianBound`,
   `Finset.ahlswedeKhachatrianFamily`, uniformity (`Finset.sized_ahlswedeKhachatrianFamily`),
   exact cardinality (`Finset.card_ahlswedeKhachatrianFamily`), VC-dimension bound
   (`Finset.vcDim_ahlswedeKhachatrianFamily_le`), and
   `Finset.ahlswedeKhachatrianBound_le_efpExtremal`.
5. **Open conjectures & nontrivial witnesses**: `Finset.MubayiZhaoConjectureAt`,
   `Finset.MubayiZhaoConjecture`, `Finset.ErdosFranklPachThreeUniformConjecture`, and concrete
   nontrivial witnesses on `Fin 5`, `Fin 4`, and `Fin 3`.

## Main declarations

* `Finset.efpExtremalOn`, `Finset.efpExtremal`, `Finset.efpExtremalOn_def`,
  `Finset.efpExtremal_def`, `Finset.card_le_efpExtremalOn`, `Finset.card_le_efpExtremal`,
  `Finset.exists_eq_efpExtremalOn`, `Finset.exists_eq_efpExtremal`,
  `Finset.efpExtremalOn_congr`, `Finset.efpExtremalOn_eq_of_card_eq`,
  `Finset.efpExtremal_le_choose`, `Finset.choose_pred_le_efpExtremal`.
* `Finset.efpExtremal_zero_zero`, `Finset.efpExtremal_zero`, `Finset.efpExtremal_one_two`,
  `Finset.efpExtremal_one_three`, `Finset.efpExtremal_one_of_four_le`.
* `Finset.vcDim_le_of_forall_exists_subset_notMem_trace`,
  `Finset.vcDim_le_of_forall_exists_subset_inter_coe_ne`.
* `Finset.ahlswedeKhachatrianBound`, `Finset.ahlswedeKhachatrianBound_def`,
  `Finset.ahlswedeKhachatrianFamily`, `Finset.ahlswedeKhachatrianFamily_def`,
  `Finset.sized_ahlswedeKhachatrianFamily`, `Finset.card_ahlswedeKhachatrianFamily`,
  `Finset.vcDim_ahlswedeKhachatrianFamily_le`,
  `Finset.ahlswedeKhachatrianBound_le_efpExtremal`.
* `Finset.MubayiZhaoConjectureAt`, `Finset.mubayiZhaoConjectureAt_def`,
  `Finset.mubayiZhaoConjectureAt_iff`, `Finset.MubayiZhaoConjecture`,
  `Finset.mubayiZhaoConjecture_def`, `Finset.mubayiZhaoConjecture_iff`,
  `Finset.ErdosFranklPachThreeUniformConjecture`,
  `Finset.erdosFranklPachThreeUniformConjecture_def`,
  `Finset.erdosFranklPachThreeUniformConjecture_iff`, `Finset.exists_nontrivial_efp_witnesses`.

## References

* Tuan Tran, Zixiang Xu, *Beating the Ahlswede--Khachatrian bound for the Erdős--Frankl--Pach
  problem*, arXiv:2606.23469 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat

namespace Finset

/-! ### Erdős–Frankl–Pach extremal function -/

section ExtremalFunction

private lemma vcDim_congr_decidableEq {α : Type*} (d₁ d₂ : DecidableEq α)
    (ℱ : Finset (Finset α)) : @Finset.vcDim α d₁ ℱ = @Finset.vcDim α d₂ ℱ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- The Erdős–Frankl–Pach extremal number `M_d(α)`: the maximum cardinality of a `(d + 1)`-uniform
family `ℱ : Finset (Finset α)` with `ℱ.vcDim ≤ d`. -/
noncomputable def efpExtremalOn (d : ℕ) (α : Type*) [Fintype α] : ℕ := by
  classical
  exact (((Finset.univ : Finset α).powersetCard (d + 1)).powerset.filter
    (fun ℱ : Finset (Finset α) ↦ ℱ.vcDim ≤ d)).sup Finset.card

/-- Definitional unfolding of `Finset.efpExtremalOn`. -/
theorem efpExtremalOn_def (d : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    efpExtremalOn d α =
      (((Finset.univ : Finset α).powersetCard (d + 1)).powerset.filter
        (fun ℱ : Finset (Finset α) ↦ ℱ.vcDim ≤ d)).sup Finset.card := by
  classical
  unfold efpExtremalOn
  congr 1
  ext ℱ
  simp only [mem_filter, mem_powerset]
  rw [vcDim_congr_decidableEq _ ‹DecidableEq α› ℱ]

/-- The Erdős–Frankl–Pach extremal number `M_d(n)` on `{0, ..., n - 1}`. -/
noncomputable def efpExtremal (d n : ℕ) : ℕ :=
  efpExtremalOn d (Fin n)

/-- Definitional unfolding of `Finset.efpExtremal`. -/
theorem efpExtremal_def (d n : ℕ) :
    efpExtremal d n = efpExtremalOn d (Fin n) :=
  rfl

/-- Every `(d + 1)`-uniform family `ℱ` on `α` with `ℱ.vcDim ≤ d` satisfies
`#ℱ ≤ efpExtremalOn d α`. -/
theorem card_le_efpExtremalOn {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ efpExtremalOn d α := by
  rw [efpExtremalOn_def]
  refine Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hvc⟩)
  intro F hF
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hℱ hF⟩

/-- Every `(d + 1)`-uniform family `ℱ` on `Fin n` with `ℱ.vcDim ≤ d` satisfies
`#ℱ ≤ efpExtremal d n`. -/
theorem card_le_efpExtremal {d n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized (d + 1)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ efpExtremal d n :=
  card_le_efpExtremalOn hℱ hvc

/-- For any finite type `α` and `d : ℕ`, there exists a `(d + 1)`-uniform family `ℱ` on `α`
with `ℱ.vcDim ≤ d` attaining `#ℱ = efpExtremalOn d α`. -/
theorem exists_eq_efpExtremalOn (d : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ ℱ : Finset (Finset α),
      (ℱ : Set (Finset α)).Sized (d + 1) ∧ ℱ.vcDim ≤ d ∧ #ℱ = efpExtremalOn d α := by
  rw [efpExtremalOn_def]
  let 𝒞 : Finset (Finset (Finset α)) :=
    ((Finset.univ : Finset α).powersetCard (d + 1)).powerset.filter
      (fun ℱ : Finset (Finset α) ↦ ℱ.vcDim ≤ d)
  have hne : 𝒞.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [vcDim_empty]⟩⟩
  obtain ⟨ℱ, hℱmem, hmax⟩ := Finset.exists_mem_eq_sup 𝒞 hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hℱmem
  refine ⟨ℱ, fun F hF ↦ (Finset.mem_powersetCard.mp (hℱmem.1 hF)).2, hℱmem.2, hmax.symm⟩

/-- For any `d n : ℕ`, there exists a `(d + 1)`-uniform family `ℱ` on `Fin n` with
`ℱ.vcDim ≤ d` attaining `#ℱ = efpExtremal d n`. -/
theorem exists_eq_efpExtremal (d n : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized (d + 1) ∧ ℱ.vcDim ≤ d ∧ #ℱ = efpExtremal d n :=
  exists_eq_efpExtremalOn d (Fin n)

private lemma vcDim_image_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ℱ : Finset (Finset α)) :
    (ℱ.image (Finset.map e.toEmbedding)).vcDim = ℱ.vcDim := by
  let ℱ' : Finset (Finset β) := ℱ.image (Finset.map e.toEmbedding)
  have hsh : ∀ S : Finset β, ℱ'.Shatters S ↔ ℱ.Shatters (S.map e.symm.toEmbedding) := by
    intro S
    refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
    · have hT' : T.map e.toEmbedding ⊆ S := by
        intro b hb
        obtain ⟨a, haT, rfl⟩ := Finset.mem_map.mp hb
        have haS := Finset.mem_map.mp (hT haT)
        rcases haS with ⟨b', hb'S, hb'eq⟩
        have hEq : e a = b' := by
          simpa using (congrArg e hb'eq).symm
        exact hEq ▸ hb'S
      obtain ⟨U, hU, hSU⟩ := h hT'
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hU
      refine ⟨F, hF, ?_⟩
      apply Finset.map_injective e.toEmbedding
      rw [Finset.map_inter]
      have hmapS : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
        ext b
        simp
      rw [hmapS, hSU]
    · have hT' : T.map e.symm.toEmbedding ⊆ S.map e.symm.toEmbedding :=
        Finset.map_subset_map.mpr hT
      obtain ⟨F, hF, hSF⟩ := h hT'
      refine ⟨F.map e.toEmbedding, Finset.mem_image.mpr ⟨F, hF, rfl⟩, ?_⟩
      apply Finset.map_injective e.symm.toEmbedding
      rw [Finset.map_inter]
      have hmapF : (F.map e.toEmbedding).map e.symm.toEmbedding = F := by
        ext a
        simp
      rw [hmapF, hSF]
  refine le_antisymm ?_ ?_
  · rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_shatterer, hsh S] at hS
    simpa [Finset.card_map] using hS.card_le_vcDim
  · rw [Finset.vcDim]
    refine Finset.sup_le fun S hS ↦ ?_
    rw [Finset.mem_shatterer] at hS
    have hS' : ℱ'.Shatters (S.map e.toEmbedding) := by
      rw [hsh]
      have hmap : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
        ext a
        simp
      rwa [hmap]
    simpa [Finset.card_map] using hS'.card_le_vcDim

/-- Bijection invariance of `efpExtremalOn d`: equivalent finite types have equal extremal
numbers. -/
theorem efpExtremalOn_congr {d : ℕ} {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    efpExtremalOn d α = efpExtremalOn d β := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, hvc, hcard⟩ := exists_eq_efpExtremalOn d α
    rw [← hcard]
    let ℱ' : Finset (Finset β) := ℱ.image (Finset.map e.toEmbedding)
    have hcard' : #ℱ = #ℱ' :=
      (Finset.card_image_of_injective ℱ (Finset.map_injective e.toEmbedding)).symm
    rw [hcard']
    refine card_le_efpExtremalOn (fun F hF ↦ ?_) ((vcDim_image_equiv e ℱ).trans_le hvc)
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.card_map, hℱ hA]
  · obtain ⟨ℱ, hℱ, hvc, hcard⟩ := exists_eq_efpExtremalOn d β
    rw [← hcard]
    let ℱ' : Finset (Finset α) := ℱ.image (Finset.map e.symm.toEmbedding)
    have hcard' : #ℱ = #ℱ' :=
      (Finset.card_image_of_injective ℱ (Finset.map_injective e.symm.toEmbedding)).symm
    rw [hcard']
    refine card_le_efpExtremalOn (fun F hF ↦ ?_) ((vcDim_image_equiv e.symm ℱ).trans_le hvc)
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.card_map, hℱ hA]

/-- Any finite ground type `α` of cardinality `n` satisfies
`efpExtremalOn d α = efpExtremal d n`. -/
theorem efpExtremalOn_eq_of_card_eq {d n : ℕ} {α : Type*} [Fintype α]
    (h : Fintype.card α = n) :
    efpExtremalOn d α = efpExtremal d n :=
  efpExtremalOn_congr (Fintype.equivFinOfCardEq h)

/-- **Frankl–Pach upper bound**: for all `d, n : ℕ`, `efpExtremal d n ≤ n.choose d`. -/
theorem efpExtremal_le_choose (d n : ℕ) :
    efpExtremal d n ≤ n.choose d := by
  obtain ⟨ℱ, hℱ, hvc, hcard⟩ := exists_eq_efpExtremal d n
  rw [← hcard]
  simpa using card_le_choose_of_sized_vcDim_le hℱ hvc

/-- **Star lower bound**: for all `d, n : ℕ` with `1 ≤ n`,
`(n - 1).choose d ≤ efpExtremal d n`. -/
theorem choose_pred_le_efpExtremal {d n : ℕ} (hn : 1 ≤ n) :
    (n - 1).choose d ≤ efpExtremal d n := by
  let x₀ : Fin n := ⟨0, hn⟩
  have hcard : #(PaperLib.Finset.starFamily x₀ (d + 1)) = (n - 1).choose d := by
    simpa using PaperLib.Finset.card_starFamily x₀ (Nat.succ_pos d)
  rw [← hcard]
  exact card_le_efpExtremal (PaperLib.Finset.sized_starFamily x₀ (d + 1))
    (vcDim_starFamily_le x₀ d)

/-- At `d = 0` and `n = 0`, `efpExtremal 0 0 = 0`. -/
@[simp]
theorem efpExtremal_zero_zero : efpExtremal 0 0 = 0 := by
  obtain ⟨ℱ, hℱ, _, hcard⟩ := exists_eq_efpExtremal 0 0
  rw [← hcard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro F hF
  have hle : #F ≤ #(Finset.univ : Finset (Fin 0)) := Finset.card_le_univ F
  rw [Finset.card_univ, Fintype.card_fin] at hle
  have hFcard : #F = 1 := hℱ hF
  omega

/-- For every `n ≥ 1`, `efpExtremal 0 n = 1`. -/
theorem efpExtremal_zero {n : ℕ} (hn : 1 ≤ n) : efpExtremal 0 n = 1 := by
  have hlo : 1 ≤ efpExtremal 0 n := by
    simpa using choose_pred_le_efpExtremal (d := 0) hn
  have hhi : efpExtremal 0 n ≤ 1 := by
    simpa using efpExtremal_le_choose 0 n
  omega

/-- At `d = 1` and `n = 2`, `efpExtremal 1 2 = 1`. -/
theorem efpExtremal_one_two : efpExtremal 1 2 = 1 := by
  have hlo : 1 ≤ efpExtremal 1 2 := by
    simpa using choose_pred_le_efpExtremal (d := 1) (by omega : 1 ≤ 2)
  obtain ⟨ℱ, hℱ, _, hcard⟩ := exists_eq_efpExtremal 1 2
  have hsub : ℱ ⊆ (Finset.univ : Finset (Fin 2)).powersetCard 2 := fun F hF ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ F, hℱ hF⟩
  have hhi : #ℱ ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

/-- At `d = 1` and `n = 3`, `efpExtremal 1 3 = 3` (attained by the triangle
`{{0, 1}, {0, 2}, {1, 2}}`, showing sharpness of the threshold `4 ≤ n` in
`efpExtremal_one_of_four_le`). -/
theorem efpExtremal_one_three : efpExtremal 1 3 = 3 := by
  have hhi : efpExtremal 1 3 ≤ 3 := by
    simpa using efpExtremal_le_choose 1 3
  let 𝒯 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  have hsz : (𝒯 : Set (Finset (Fin 3))).Sized 2 := by
    change ∀ A ∈ 𝒯, #A = 2
    decide
  have hvc : 𝒯.vcDim ≤ 1 := by decide
  have hcard : #𝒯 = 3 := by decide
  have hlo : 3 ≤ efpExtremal 1 3 := hcard ▸ card_le_efpExtremal hsz hvc
  omega

private lemma card_le_sub_one_of_sized_two_vcDim_le_one {n : ℕ} (hn : 4 ≤ n) :
    ∀ {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∀ {ℱ : Finset (Finset α)}, (ℱ : Set (Finset α)).Sized 2 → ℱ.vcDim ≤ 1 → #ℱ ≤ n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ hαcard ℱ hℱ hvc
    by_cases hint : (ℱ : Set (Finset α)).Intersecting
    · have h2d : 2 * 2 ≤ Fintype.card α := by omega
      have hle := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting
        (by omega : 0 < 2) h2d hℱ hint
      simpa [hαcard] using hle
    · rw [Set.Intersecting] at hint
      push Not at hint
      obtain ⟨e₁, he₁, e₂, he₂, hdisj⟩ := hint
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hℱ he₂)
      have hw : ∃ w ∈ ({u, v} : Finset α), ∀ e ∈ ℱ, w ∈ e → e = {u, v} := by
        by_contra! hno
        obtain ⟨eu, heu, hu_mem, heu_ne⟩ := hno u (Finset.mem_insert_self u {v})
        obtain ⟨ev, hev, hv_mem, hev_ne⟩ :=
          hno v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        have hu_not_ev : u ∉ ev := fun hu_ev ↦ by
          have hsub : ({u, v} : Finset α) ⊆ ev := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hu_ev
            · rw [Finset.mem_singleton.mp hx]
              exact hv_mem
          have hcard_eq : #{u, v} = #ev := by rw [Finset.card_pair huv, hℱ hev]
          exact hev_ne (Finset.eq_of_subset_of_card_le hsub hcard_eq.symm.le).symm
        have hv_not_eu : v ∉ eu := fun hv_eu ↦ by
          have hsub : ({u, v} : Finset α) ⊆ eu := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hu_mem
            · rw [Finset.mem_singleton.mp hx]
              exact hv_eu
          have hcard_eq : #{u, v} = #eu := by rw [Finset.card_pair huv, hℱ heu]
          exact heu_ne (Finset.eq_of_subset_of_card_le hsub hcard_eq.symm.le).symm
        have hsh : ℱ.Shatters ({u, v} : Finset α) := by
          intro t ht
          have hu_t_cases : u ∈ t ∨ u ∉ t := em (u ∈ t)
          have hv_t_cases : v ∈ t ∨ v ∉ t := em (v ∈ t)
          rcases hu_t_cases with hut | hut <;> rcases hv_t_cases with hvt | hvt
          · refine ⟨{u, v}, he₂, (Finset.inter_self _).trans (Finset.Subset.antisymm
              (Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hvt⟩) ht)⟩
          · refine ⟨eu, heu, ?_⟩
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxuv, hxeu⟩ ↦ ?_, fun hxt ↦ ⟨ht hxt, ?_⟩⟩
            · rcases Finset.mem_insert.mp hxuv with rfl | hx
              · exact hut
              · obtain rfl := Finset.mem_singleton.mp hx
                exact absurd hxeu hv_not_eu
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact hu_mem
              · rw [Finset.mem_singleton.mp hx] at hxt
                exact absurd hxt hvt
          · refine ⟨ev, hev, ?_⟩
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxuv, hxev⟩ ↦ ?_, fun hxt ↦ ⟨ht hxt, ?_⟩⟩
            · rcases Finset.mem_insert.mp hxuv with rfl | hx
              · exact absurd hxev hu_not_ev
              · obtain rfl := Finset.mem_singleton.mp hx
                exact hvt
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact absurd hxt hut
              · rw [Finset.mem_singleton.mp hx]
                exact hv_mem
          · refine ⟨e₁, he₁, ?_⟩
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxuv, hxe₁⟩ ↦ ?_, fun hxt ↦ ?_⟩
            · exact absurd hxe₁ (Finset.disjoint_right.mp hdisj hxuv)
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact absurd hxt hut
              · rw [Finset.mem_singleton.mp hx] at hxt
                exact absurd hxt hvt
        have hle := hsh.card_le_vcDim
        rw [Finset.card_pair huv] at hle
        omega
      obtain ⟨w, hw_mem, hw_uniq⟩ := hw
      let ℱ' : Finset (Finset {x : α // x ≠ w}) :=
        (ℱ.erase {u, v}).image (fun e ↦ e.subtype (· ≠ w))
      have hinj : Set.InjOn (fun e : Finset α ↦ e.subtype (· ≠ w)) (ℱ.erase {u, v}) := by
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_erase] at hA hB
        have hwA : w ∉ A := fun hw_in ↦ hA.1 (hw_uniq A hA.2 hw_in)
        have hwB : w ∉ B := fun hw_in ↦ hB.1 (hw_uniq B hB.2 hw_in)
        ext x
        by_cases hxw : x = w
        · subst hxw
          simp [hwA, hwB]
        · have := congrArg (fun s ↦ (⟨x, hxw⟩ : {y : α // y ≠ w}) ∈ s) hAB
          simpa [Finset.mem_subtype] using this
      have hcardℱ' : #ℱ' = #ℱ - 1 := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem he₂]
      have hℱ'_sz : (ℱ' : Set (Finset {x : α // x ≠ w})).Sized 2 := by
        intro A' hA'
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
        rw [Finset.mem_erase] at hA
        have hwA : w ∉ A := fun hw_in ↦ hA.1 (hw_uniq A hA.2 hw_in)
        have hsub : A.subtype (· ≠ w) =
            A.attach.image (fun x ↦ ⟨x.val, fun h ↦ hwA (h ▸ x.property)⟩) := by
          ext ⟨y, hy⟩
          simp [Finset.mem_subtype]
        have hinj_att : Function.Injective
            (fun x : {x // x ∈ A} ↦ (⟨x.val, fun h ↦ hwA (h ▸ x.property)⟩ : {y : α // y ≠ w})) :=
          fun _ _ hab ↦ Subtype.ext (congrArg (fun z : {y : α // y ≠ w} ↦ z.val) hab)
        rw [hsub, Finset.card_image_of_injective _ hinj_att, Finset.card_attach, hℱ hA.2]
      have hℱ'_vc : ℱ'.vcDim ≤ 1 := by
        rw [Finset.vcDim]
        refine Finset.sup_le fun S' hS' ↦ ?_
        rw [Finset.mem_shatterer] at hS'
        let S : Finset α := S'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hS_sh : ℱ.Shatters S := by
          intro T hTS
          let T' : Finset {x : α // x ≠ w} := T.subtype (· ≠ w)
          have hT'S' : T' ⊆ S' := fun ⟨x, hx⟩ hxT ↦ by
            have hxT' : x ∈ T := (Finset.mem_subtype).mp hxT
            have hxS : x ∈ S := hTS hxT'
            obtain ⟨⟨y, hy⟩, hyS', hyx⟩ := Finset.mem_map.mp hxS
            have hEq : (⟨y, hy⟩ : {z : α // z ≠ w}) = ⟨x, hx⟩ := Subtype.ext hyx
            exact hEq ▸ hyS'
          obtain ⟨A', hA', hS'A'⟩ := hS' hT'S'
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hA'
          rw [Finset.mem_erase] at hA
          refine ⟨A, hA.2, ?_⟩
          ext x
          rw [Finset.mem_inter]
          refine ⟨fun ⟨hxS, hxA⟩ ↦ ?_, fun hxT ↦ ⟨hTS hxT, ?_⟩⟩
          · obtain ⟨⟨y, hy⟩, hyS', rfl⟩ := Finset.mem_map.mp hxS
            have hyint : (⟨y, hy⟩ : {z : α // z ≠ w}) ∈ S' ∩ A.subtype (· ≠ w) :=
              Finset.mem_inter.mpr ⟨hyS', (Finset.mem_subtype).mpr hxA⟩
            rw [hS'A'] at hyint
            exact (Finset.mem_subtype).mp hyint
          · obtain ⟨⟨y, hy⟩, hyS', hyx⟩ := Finset.mem_map.mp (hTS hxT)
            have hxw : x ≠ w := hyx ▸ hy
            have hxint : (⟨x, hxw⟩ : {z : α // z ≠ w}) ∈ T' := (Finset.mem_subtype).mpr hxT
            rw [← hS'A', Finset.mem_inter, Finset.mem_subtype] at hxint
            exact hxint.2
        have hle := hS_sh.card_le_vcDim
        have hScard : #S = #S' := Finset.card_map _
        omega
      have hcardα' : Fintype.card {x : α // x ≠ w} = n - 1 := by
        rw [Fintype.card_subtype_compl (fun x : α ↦ x = w), Fintype.card_subtype_eq, hαcard]
      have hpos : 0 < #ℱ := Finset.card_pos.mpr ⟨e₁, he₁⟩
      by_cases hn4 : n = 4
      · subst hn4
        have hcard3 : Fintype.card {x : α // x ≠ w} = 3 := by simpa using hcardα'
        by_contra! hgt
        have hcardℱ'3 : #ℱ' = 3 := by
          have hsub : ℱ' ⊆ (Finset.univ : Finset {x : α // x ≠ w}).powersetCard 2 :=
            fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hℱ'_sz hA⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_powersetCard, Finset.card_univ, hcard3] at hle
          have h32 : Nat.choose 3 2 = 3 := by decide
          omega
        have hℱ'univ : ℱ' = (Finset.univ : Finset {x : α // x ≠ w}).powersetCard 2 := by
          refine Finset.eq_of_subset_of_card_le
            (fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hℱ'_sz hA⟩) ?_
          rw [Finset.card_powersetCard, Finset.card_univ, hcard3, hcardℱ'3]
          decide
        have he₁_ne : e₁ ≠ {u, v} := fun hEq ↦ by
          have hnon : e₁.Nonempty := Finset.card_pos.mp (by rw [hℱ he₁]; omega)
          obtain ⟨z, hz⟩ := hnon
          exact Finset.disjoint_left.mp hdisj hz (hEq ▸ hz)
        have he₁'mem : e₁.subtype (· ≠ w) ∈ ℱ' :=
          Finset.mem_image.mpr ⟨e₁, Finset.mem_erase.mpr ⟨he₁_ne, he₁⟩, rfl⟩
        obtain ⟨a, b, hab, he₁'eq⟩ := Finset.card_eq_two.mp (hℱ'_sz he₁'mem)
        have hrest : ((Finset.univ : Finset {x : α // x ≠ w}) \ {a, b}).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard3,
            Finset.card_pair hab]
        obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrest
        have hc_not : c ∉ ({a, b} : Finset {x : α // x ≠ w}) := by
          have hc_mem : c ∈ (Finset.univ : Finset {x : α // x ≠ w}) \ {a, b} := by
            rw [hc_eq]
            exact Finset.mem_singleton_self c
          exact (Finset.mem_sdiff.mp hc_mem).2
        have hca : c ≠ a := fun h ↦ hc_not (Finset.mem_insert.mpr (Or.inl h))
        have hcb : c ≠ b := fun h ↦
          hc_not (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
        have hac_mem : ({a, c} : Finset {x : α // x ≠ w}) ∈ ℱ' := by
          rw [hℱ'univ, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hca.symm⟩
        have hbc_mem : ({b, c} : Finset {x : α // x ≠ w}) ∈ ℱ' := by
          rw [hℱ'univ, Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair hcb.symm⟩
        obtain ⟨eac, heac_er, heac_sub⟩ := Finset.mem_image.mp hac_mem
        obtain ⟨ebc, hebc_er, hebc_sub⟩ := Finset.mem_image.mp hbc_mem
        rw [Finset.mem_erase] at heac_er hebc_er
        have hsh_e₁ : ℱ.Shatters e₁ := by
          intro t ht
          have ha_t : a.val ∈ t ∨ a.val ∉ t := em (a.val ∈ t)
          have hb_t : b.val ∈ t ∨ b.val ∉ t := em (b.val ∈ t)
          have he₁_pair : e₁ = ({a.val, b.val} : Finset α) := by
            have hwa : w ∉ e₁ := fun hw_in ↦ Finset.disjoint_left.mp hdisj hw_in hw_mem
            ext x
            simp only [Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
            · have hxw : x ≠ w := fun h ↦ hwa (h ▸ hx)
              have hx' : (⟨x, hxw⟩ : {y : α // y ≠ w}) ∈ e₁.subtype (· ≠ w) :=
                (Finset.mem_subtype).mpr hx
              rw [he₁'eq] at hx'
              rcases Finset.mem_insert.mp hx' with h | h
              · exact Or.inl (congrArg Subtype.val h)
              · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
            · rcases hx with rfl | rfl
              · have ha' : a ∈ e₁.subtype (· ≠ w) := by
                  rw [he₁'eq]
                  exact Finset.mem_insert_self a {b}
                exact (Finset.mem_subtype).mp ha'
              · have hb' : b ∈ e₁.subtype (· ≠ w) := by
                  rw [he₁'eq]
                  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                exact (Finset.mem_subtype).mp hb'
          rcases ha_t with hat | hat <;> rcases hb_t with hbt | hbt
          · refine ⟨e₁, he₁, (Finset.inter_self _).trans (Finset.Subset.antisymm
              (he₁_pair ▸ Finset.insert_subset_iff.mpr
                ⟨hat, Finset.singleton_subset_iff.mpr hbt⟩) ht)⟩
          · refine ⟨eac, heac_er.2, ?_⟩
            have ha_eac : a.val ∈ eac := (Finset.mem_subtype).mp
              (heac_sub ▸ Finset.mem_insert_self a {c})
            have hb_not_eac : b.val ∉ eac := fun hb_eac ↦ by
              have hb' : b ∈ ({a, c} : Finset {x : α // x ≠ w}) :=
                heac_sub ▸ (Finset.mem_subtype).mpr hb_eac
              rcases Finset.mem_insert.mp hb' with h | h
              · exact hab h.symm
              · exact hcb (Finset.mem_singleton.mp h).symm
            rw [he₁_pair] at ht ⊢
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxab, hxeac⟩ ↦ ?_, fun hxt ↦ ⟨ht hxt, ?_⟩⟩
            · rcases Finset.mem_insert.mp hxab with rfl | hx
              · exact hat
              · obtain rfl := Finset.mem_singleton.mp hx
                exact absurd hxeac hb_not_eac
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact ha_eac
              · rw [Finset.mem_singleton.mp hx] at hxt
                exact absurd hxt hbt
          · refine ⟨ebc, hebc_er.2, ?_⟩
            have hb_ebc : b.val ∈ ebc := (Finset.mem_subtype).mp
              (hebc_sub ▸ Finset.mem_insert_self b {c})
            have ha_not_ebc : a.val ∉ ebc := fun ha_ebc ↦ by
              have ha' : a ∈ ({b, c} : Finset {x : α // x ≠ w}) :=
                hebc_sub ▸ (Finset.mem_subtype).mpr ha_ebc
              rcases Finset.mem_insert.mp ha' with h | h
              · exact hab h
              · exact hca (Finset.mem_singleton.mp h).symm
            rw [he₁_pair] at ht ⊢
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxab, hxebc⟩ ↦ ?_, fun hxt ↦ ⟨ht hxt, ?_⟩⟩
            · rcases Finset.mem_insert.mp hxab with rfl | hx
              · exact absurd hxebc ha_not_ebc
              · obtain rfl := Finset.mem_singleton.mp hx
                exact hbt
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact absurd hxt hat
              · rw [Finset.mem_singleton.mp hx]
                exact hb_ebc
          · refine ⟨{u, v}, he₂, ?_⟩
            rw [he₁_pair] at ht ⊢
            ext x
            rw [Finset.mem_inter]
            refine ⟨fun ⟨hxab, hxuv⟩ ↦ ?_, fun hxt ↦ ?_⟩
            · have hx_e₁ : x ∈ e₁ := he₁_pair ▸ hxab
              exact absurd hxuv (Finset.disjoint_left.mp hdisj hx_e₁)
            · rcases Finset.mem_insert.mp (ht hxt) with rfl | hx
              · exact absurd hxt hat
              · rw [Finset.mem_singleton.mp hx] at hxt
                exact absurd hxt hbt
        have hle := hsh_e₁.card_le_vcDim
        rw [hℱ he₁] at hle
        omega
      · have hle := ih (n - 1) (by omega) (by omega) hcardα' hℱ'_sz hℱ'_vc
        omega

/-- For every `n ≥ 4`, `efpExtremal 1 n = n - 1`. -/
theorem efpExtremal_one_of_four_le {n : ℕ} (hn : 4 ≤ n) : efpExtremal 1 n = n - 1 := by
  have hlo : n - 1 ≤ efpExtremal 1 n := by
    simpa using choose_pred_le_efpExtremal (d := 1) (by omega : 1 ≤ n)
  obtain ⟨ℱ, hℱ, hvc, hcard⟩ := exists_eq_efpExtremal 1 n
  have hhi : #ℱ ≤ n - 1 :=
    card_le_sub_one_of_sized_two_vcDim_le_one hn (Fintype.card_fin n) hℱ hvc
  omega

end ExtremalFunction

/-! ### Missing-trace criterion for VC-dimension -/

section MissingTrace

/-- **Missing-trace criterion**: if `ℱ : Finset (Finset α)` is `(d + 1)`-uniform over an arbitrary
(possibly infinite) ground type `α` and every `F ∈ ℱ` contains a subset `T ⊆ F` with
`T ∉ ℱ.trace F`, then `ℱ.vcDim ≤ d`. -/
theorem vcDim_le_of_forall_exists_subset_notMem_trace {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hmiss : ∀ F ∈ ℱ, ∃ T ⊆ F, T ∉ ℱ.trace F) :
    ℱ.vcDim ≤ d := by
  by_contra! hgt
  have hne : ℱ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, vcDim_empty] at hgt
    omega
  obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim hne
  obtain ⟨F, hF, hSF⟩ := hS.exists_superset
  have hFcard : #F = d + 1 := hℱ hF
  have hFeq : S = F := Finset.eq_of_subset_of_card_le hSF (by omega)
  have hFsh : ℱ.Shatters F := hFeq ▸ hS
  obtain ⟨T, hTF, hTnot⟩ := hmiss F hF
  rw [shatters_iff_trace_eq_powerset] at hFsh
  exact hTnot (hFsh ▸ Finset.mem_powerset.mpr hTF)

/-- Set-intersection formulation of the missing-trace criterion for VC-dimension. -/
theorem vcDim_le_of_forall_exists_subset_inter_coe_ne {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hmiss : ∀ F ∈ ℱ, ∃ T ⊆ F, ∀ F' ∈ ℱ, (F' : Set α) ∩ (F : Set α) ≠ (T : Set α)) :
    ℱ.vcDim ≤ d := by
  refine vcDim_le_of_forall_exists_subset_notMem_trace hℱ fun F hF ↦ ?_
  obtain ⟨T, hTF, hTne⟩ := hmiss F hF
  refine ⟨T, hTF, fun hmem ↦ ?_⟩
  obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
  exact hTne F' hF' (by rw [← Finset.coe_inter, Finset.inter_comm, hFF'])

end MissingTrace

/-! ### Ahlswede–Khachatrian lower bound -/

section AhlswedeKhachatrian

/-- The Ahlswede–Khachatrian bound `AK_d(n) = (n - 1).choose d + (n - 4).choose (d - 2)`. -/
def ahlswedeKhachatrianBound (d n : ℕ) : ℕ :=
  (n - 1).choose d + (n - 4).choose (d - 2)

/-- Definitional unfolding of `Finset.ahlswedeKhachatrianBound`. -/
theorem ahlswedeKhachatrianBound_def (d n : ℕ) :
    ahlswedeKhachatrianBound d n = (n - 1).choose d + (n - 4).choose (d - 2) :=
  rfl

/-- The 1997 Ahlswede–Khachatrian `(d + 1)`-uniform family on `Fin n` (defined for `2 ≤ d`
and `4 ≤ n`, and `∅` otherwise). -/
def ahlswedeKhachatrianFamily (d n : ℕ) : Finset (Finset (Fin n)) :=
  if hn : 4 ≤ n then
    let v₀ : Fin n := ⟨0, by omega⟩
    let v₁ : Fin n := ⟨1, by omega⟩
    let v₂ : Fin n := ⟨2, by omega⟩
    let v₃ : Fin n := ⟨3, by omega⟩
    let V : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ {v₀, v₁}
    let part₁₂ := (V.powersetCard (d - 1)).image (fun H ↦ insert v₀ (insert v₁ H))
    let G₁ := (V.powersetCard d).filter (fun G ↦ ¬ (v₃ ∈ G ∧ v₂ ∉ G))
    let part₁ := G₁.image (insert v₀)
    let G₂ := (V.powersetCard d).filter (fun G ↦ v₃ ∈ G)
    let part₂ := G₂.image (insert v₁)
    part₁₂ ∪ part₁ ∪ part₂
  else
    ∅

/-- Definitional unfolding of `Finset.ahlswedeKhachatrianFamily` when `4 ≤ n`. -/
theorem ahlswedeKhachatrianFamily_def {d n : ℕ} (hn : 4 ≤ n) :
    ahlswedeKhachatrianFamily d n =
      let v₀ : Fin n := ⟨0, by omega⟩
      let v₁ : Fin n := ⟨1, by omega⟩
      let v₂ : Fin n := ⟨2, by omega⟩
      let v₃ : Fin n := ⟨3, by omega⟩
      let V : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ {v₀, v₁}
      let part₁₂ := (V.powersetCard (d - 1)).image (fun H ↦ insert v₀ (insert v₁ H))
      let G₁ := (V.powersetCard d).filter (fun G ↦ ¬ (v₃ ∈ G ∧ v₂ ∉ G))
      let part₁ := G₁.image (insert v₀)
      let G₂ := (V.powersetCard d).filter (fun G ↦ v₃ ∈ G)
      let part₂ := G₂.image (insert v₁)
      part₁₂ ∪ part₁ ∪ part₂ := by
  rw [ahlswedeKhachatrianFamily]
  split_ifs
  rfl

/-- For `2 ≤ d` and `4 ≤ n`, `ahlswedeKhachatrianFamily d n` is `(d + 1)`-uniform. -/
theorem sized_ahlswedeKhachatrianFamily {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    (ahlswedeKhachatrianFamily d n : Set (Finset (Fin n))).Sized (d + 1) := by
  rw [ahlswedeKhachatrianFamily_def hn]
  dsimp only
  intro F hF
  have hv₀V : (⟨0, by omega⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)) \
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by simp
  have hv₁V : (⟨1, by omega⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)) \
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by simp
  have hv₀₁ : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rcases Finset.mem_union.mp hF with hF | hF
  · rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hF
      rw [Finset.mem_powersetCard] at hH
      have hv₁H : (⟨1, by omega⟩ : Fin n) ∉ H := fun h ↦ hv₁V (hH.1 h)
      have hv₀H : (⟨0, by omega⟩ : Fin n) ∉ insert (⟨1, by omega⟩ : Fin n) H := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hv₀₁ h
        · exact hv₀V (hH.1 h)
      rw [Finset.card_insert_of_notMem hv₀H, Finset.card_insert_of_notMem hv₁H, hH.2]
      omega
    · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
      have hv₀G : (⟨0, by omega⟩ : Fin n) ∉ G := fun h ↦ hv₀V (hG.1.1 h)
      rw [Finset.card_insert_of_notMem hv₀G, hG.1.2]
  · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    have hv₁G : (⟨1, by omega⟩ : Fin n) ∉ G := fun h ↦ hv₁V (hG.1.1 h)
    rw [Finset.card_insert_of_notMem hv₁G, hG.1.2]

/-- For `2 ≤ d` and `4 ≤ n`, `#(ahlswedeKhachatrianFamily d n) = ahlswedeKhachatrianBound d n`. -/
theorem card_ahlswedeKhachatrianFamily {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    #(ahlswedeKhachatrianFamily d n) = ahlswedeKhachatrianBound d n := by
  rw [ahlswedeKhachatrianFamily_def hn, ahlswedeKhachatrianBound_def]
  dsimp only
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  let V : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ {v₀, v₁}
  let part₁₂ := (V.powersetCard (d - 1)).image (fun H ↦ insert v₀ (insert v₁ H))
  let G₁ := (V.powersetCard d).filter (fun G ↦ ¬ (v₃ ∈ G ∧ v₂ ∉ G))
  let part₁ := G₁.image (insert v₀)
  let G₂ := (V.powersetCard d).filter (fun G ↦ v₃ ∈ G)
  let part₂ := G₂.image (insert v₁)
  have hv₀V : v₀ ∉ V := by simp [V, v₀, v₁]
  have hv₁V : v₁ ∉ V := by simp [V, v₀, v₁]
  have hv₂V : v₂ ∈ V := by simp [V, v₀, v₁, v₂, Fin.ext_iff]
  have hv₃V : v₃ ∈ V := by simp [V, v₀, v₁, v₃, Fin.ext_iff]
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hv₂₃ : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
  have hVcard : #V = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hv₀₁]
  have hdisj₁ : Disjoint part₁₂ part₁ := by
    rw [Finset.disjoint_left]
    intro F hF₁₂ hF₁
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hF₁₂
    obtain ⟨G, hG, hEq⟩ := Finset.mem_image.mp hF₁
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    have hv₁_in : v₁ ∈ insert v₀ G :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ H)
    rcases Finset.mem_insert.mp hv₁_in with h | h
    · exact hv₀₁.symm h
    · exact hv₁V (hG.1.1 h)
  have hdisj₂ : Disjoint (part₁₂ ∪ part₁) part₂ := by
    rw [Finset.disjoint_left]
    intro F hF₁₂₁ hF₂
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF₂
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    have hv₀_not : v₀ ∉ insert v₁ G := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hv₀₁ h
      · exact hv₀V (hG.1.1 h)
    rcases Finset.mem_union.mp hF₁₂₁ with hF | hF
    · obtain ⟨H, _, hEq⟩ := Finset.mem_image.mp hF
      exact hv₀_not (hEq ▸ Finset.mem_insert_self v₀ _)
    · obtain ⟨G', _, hEq⟩ := Finset.mem_image.mp hF
      exact hv₀_not (hEq ▸ Finset.mem_insert_self v₀ _)
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁]
  have hinj₁₂ : Set.InjOn (fun H : Finset (Fin n) ↦ insert v₀ (insert v₁ H))
      (V.powersetCard (d - 1)) := by
    intro H₁ hH₁ H₂ hH₂ hEq
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hH₁ hH₂
    have hv₀H₁ : v₀ ∉ insert v₁ H₁ := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hv₀₁ h
      · exact hv₀V (hH₁.1 h)
    have hv₀H₂ : v₀ ∉ insert v₁ H₂ := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hv₀₁ h
      · exact hv₀V (hH₂.1 h)
    have h1 : insert v₁ H₁ = insert v₁ H₂ := by
      simpa [Finset.erase_insert hv₀H₁, Finset.erase_insert hv₀H₂] using
        congrArg (fun S ↦ Finset.erase S v₀) hEq
    have hv₁H₁ : v₁ ∉ H₁ := fun h ↦ hv₁V (hH₁.1 h)
    have hv₁H₂ : v₁ ∉ H₂ := fun h ↦ hv₁V (hH₂.1 h)
    simpa [Finset.erase_insert hv₁H₁, Finset.erase_insert hv₁H₂] using
      congrArg (fun S ↦ Finset.erase S v₁) h1
  have hinj₁ : Set.InjOn (insert v₀) (G₁ : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA hB
    have hv₀A : v₀ ∉ A := fun h ↦ hv₀V (hA.1.1 h)
    have hv₀B : v₀ ∉ B := fun h ↦ hv₀V (hB.1.1 h)
    simpa [Finset.erase_insert hv₀A, Finset.erase_insert hv₀B] using
      congrArg (fun S ↦ Finset.erase S v₀) hEq
  have hinj₂ : Set.InjOn (insert v₁) (G₂ : Set (Finset (Fin n))) := by
    intro A hA B hB hEq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA hB
    have hv₁A : v₁ ∉ A := fun h ↦ hv₁V (hA.1.1 h)
    have hv₁B : v₁ ∉ B := fun h ↦ hv₁V (hB.1.1 h)
    simpa [Finset.erase_insert hv₁A, Finset.erase_insert hv₁B] using
      congrArg (fun S ↦ Finset.erase S v₁) hEq
  have hcard₁₂ : #part₁₂ = (n - 2).choose (d - 1) := by
    rw [Finset.card_image_of_injOn hinj₁₂, Finset.card_powersetCard, hVcard]
  have hcard₁ : #part₁ = #G₁ := Finset.card_image_of_injOn hinj₁
  have hcard₂ : #part₂ = #G₂ := Finset.card_image_of_injOn hinj₂
  let Gbad := (V.powersetCard d).filter (fun G ↦ v₃ ∈ G ∧ v₂ ∉ G)
  have hsplit_Vd : #G₁ + #Gbad = (n - 2).choose d := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := V.powersetCard d) (p := fun G ↦ v₃ ∈ G ∧ v₂ ∉ G)
    rw [Finset.card_powersetCard, hVcard] at hsum
    simpa [G₁, Gbad, add_comm] using hsum
  let Ggood := (V.powersetCard d).filter (fun G ↦ v₃ ∈ G ∧ v₂ ∈ G)
  have hsplit_G₂ : #Gbad + #Ggood = #G₂ := by
    have hdisjG : Disjoint Gbad Ggood := by
      rw [Finset.disjoint_left]
      intro G hGb hGg
      rw [Finset.mem_filter] at hGb hGg
      exact hGb.2.2 hGg.2.2
    have hunionG : Gbad ∪ Ggood = G₂ := by
      ext G
      simp only [Finset.mem_union, Finset.mem_filter, Gbad, Ggood, G₂]
      tauto
    rw [← hunionG, Finset.card_union_of_disjoint hdisjG]
  let V₂₃ : Finset (Fin n) := V \ {v₂, v₃}
  have hV₂₃card : #V₂₃ = n - 4 := by
    have hsub : ({v₂, v₃} : Finset (Fin n)) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv₂V
      · rw [Finset.mem_singleton.mp hx]
        exact hv₃V
    rw [Finset.card_sdiff_of_subset hsub, hVcard, Finset.card_pair hv₂₃]
    omega
  have hGbad_eq : #Gbad = (n - 4).choose (d - 1) := by
    have him : Gbad = (V₂₃.powersetCard (d - 1)).image (insert v₃) := by
      ext G
      simp only [Gbad, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, V₂₃]
      refine ⟨fun ⟨⟨hGV, hGcard⟩, hv₃G, hv₂G⟩ ↦
          ⟨G.erase v₃, ⟨fun x hx ↦ ?_, ?_⟩, Finset.insert_erase hv₃G⟩, ?_⟩
      · rw [Finset.mem_erase] at hx
        refine Finset.mem_sdiff.mpr ⟨hGV hx.2, ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hv₂G hx.2
        · exact hx.1 rfl
      · rw [Finset.card_erase_of_mem hv₃G, hGcard]
      · rintro ⟨H, ⟨hHV₂₃, hHcard⟩, rfl⟩
        have hv₃H : v₃ ∉ H := fun h ↦ by
          have := (Finset.mem_sdiff.mp (hHV₂₃ h)).2
          exact this (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
        have hv₂H : v₂ ∉ H := fun h ↦ by
          have := (Finset.mem_sdiff.mp (hHV₂₃ h)).2
          exact this (Finset.mem_insert_self v₂ {v₃})
        refine ⟨⟨fun x hx ↦ ?_, ?_⟩, Finset.mem_insert_self v₃ H, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv₃V
          · exact (Finset.mem_sdiff.mp (hHV₂₃ hx)).1
        · rw [Finset.card_insert_of_notMem hv₃H, hHcard]
          omega
        · rw [Finset.mem_insert]
          rintro (h | h)
          · exact hv₂₃ h
          · exact hv₂H h
    have hinj : Set.InjOn (insert v₃) (V₂₃.powersetCard (d - 1) : Set (Finset (Fin n))) := by
      intro A hA B hB hEq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
      have hv₃A : v₃ ∉ A := fun h ↦
        (Finset.mem_sdiff.mp (hA.1 h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
      have hv₃B : v₃ ∉ B := fun h ↦
        (Finset.mem_sdiff.mp (hB.1 h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
      simpa [Finset.erase_insert hv₃A, Finset.erase_insert hv₃B] using
        congrArg (fun S ↦ Finset.erase S v₃) hEq
    rw [him, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hV₂₃card]
  have hGgood_eq : #Ggood = (n - 4).choose (d - 2) := by
    have him : Ggood = (V₂₃.powersetCard (d - 2)).image (fun H ↦ insert v₂ (insert v₃ H)) := by
      ext G
      simp only [Ggood, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, V₂₃]
      refine ⟨fun ⟨⟨hGV, hGcard⟩, hv₃G, hv₂G⟩ ↦
          ⟨(G.erase v₂).erase v₃, ⟨fun x hx ↦ ?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_erase] at hx
        refine Finset.mem_sdiff.mpr ⟨hGV hx.2.2, ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hx.2.1 rfl
        · exact hx.1 rfl
      · have hv₃_er : v₃ ∈ G.erase v₂ := Finset.mem_erase.mpr ⟨hv₂₃.symm, hv₃G⟩
        rw [Finset.card_erase_of_mem hv₃_er, Finset.card_erase_of_mem hv₂G, hGcard]
        omega
      · have hv₃_er : v₃ ∈ G.erase v₂ := Finset.mem_erase.mpr ⟨hv₂₃.symm, hv₃G⟩
        rw [Finset.insert_erase hv₃_er, Finset.insert_erase hv₂G]
      · rintro ⟨H, ⟨hHV₂₃, hHcard⟩, rfl⟩
        have hv₃H : v₃ ∉ H := fun h ↦
          (Finset.mem_sdiff.mp (hHV₂₃ h)).2
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
        have hv₂H : v₂ ∉ insert v₃ H := by
          rw [Finset.mem_insert]
          rintro (h | h)
          · exact hv₂₃ h
          · exact (Finset.mem_sdiff.mp (hHV₂₃ h)).2 (Finset.mem_insert_self v₂ {v₃})
        refine ⟨⟨fun x hx ↦ ?_, ?_⟩, Finset.mem_insert_of_mem (Finset.mem_insert_self v₃ H),
          Finset.mem_insert_self v₂ _⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hv₂V
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hv₃V
            · exact (Finset.mem_sdiff.mp (hHV₂₃ hx)).1
        · rw [Finset.card_insert_of_notMem hv₂H, Finset.card_insert_of_notMem hv₃H, hHcard]
          omega
    have hinj : Set.InjOn (fun H : Finset (Fin n) ↦ insert v₂ (insert v₃ H))
        (V₂₃.powersetCard (d - 2)) := by
      intro A hA B hB hEq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hA hB
      have hv₂A : v₂ ∉ insert v₃ A := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hv₂₃ h
        · exact (Finset.mem_sdiff.mp (hA.1 h)).2 (Finset.mem_insert_self v₂ {v₃})
      have hv₂B : v₂ ∉ insert v₃ B := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hv₂₃ h
        · exact (Finset.mem_sdiff.mp (hB.1 h)).2 (Finset.mem_insert_self v₂ {v₃})
      have h1 : insert v₃ A = insert v₃ B := by
        simpa [Finset.erase_insert hv₂A, Finset.erase_insert hv₂B] using
          congrArg (fun S ↦ Finset.erase S v₂) hEq
      have hv₃A : v₃ ∉ A := fun h ↦
        (Finset.mem_sdiff.mp (hA.1 h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
      have hv₃B : v₃ ∉ B := fun h ↦
        (Finset.mem_sdiff.mp (hB.1 h)).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
      simpa [Finset.erase_insert hv₃A, Finset.erase_insert hv₃B] using
        congrArg (fun S ↦ Finset.erase S v₃) h1
    rw [him, Finset.card_image_of_injOn hinj, Finset.card_powersetCard, hV₂₃card]
  have hpascal : (n - 2).choose (d - 1) + (n - 2).choose d = (n - 1).choose d := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    have hd1 : d = (d - 1).succ := by omega
    rw [hn1]
    conv_rhs => rw [hd1]
    rw [Nat.choose_succ_succ, ← hd1]
  omega

/-- For `2 ≤ d` and `4 ≤ n`, `ahlswedeKhachatrianFamily d n` has VC-dimension at most `d`. -/
theorem vcDim_ahlswedeKhachatrianFamily_le {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    (ahlswedeKhachatrianFamily d n).vcDim ≤ d := by
  refine vcDim_le_of_forall_exists_subset_notMem_trace (sized_ahlswedeKhachatrianFamily hd hn)
    fun F hF ↦ ?_
  rw [ahlswedeKhachatrianFamily_def hn] at hF ⊢
  dsimp only at hF ⊢
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  let V : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ {v₀, v₁}
  have hv₀V : v₀ ∉ V := by simp [V, v₀, v₁]
  have hv₁V : v₁ ∉ V := by simp [V, v₀, v₁]
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have hv₂₃ : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
  have hall_hit : ∀ F' ∈ ahlswedeKhachatrianFamily d n, v₀ ∈ F' ∨ v₁ ∈ F' := by
    intro F' hF'
    rw [ahlswedeKhachatrianFamily_def hn] at hF'
    dsimp only at hF'
    rcases Finset.mem_union.mp hF' with h | h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl (Finset.mem_insert_self v₀ _)
      · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp h
        exact Or.inl (Finset.mem_insert_self v₀ _)
    · obtain ⟨G, _, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (Finset.mem_insert_self v₁ _)
  rcases Finset.mem_union.mp hF with hF | hF
  · rcases Finset.mem_union.mp hF with hF | hF
    · obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨∅, Finset.empty_subset _, fun hmem ↦ ?_⟩
      obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
      have hF'mem : F' ∈ ahlswedeKhachatrianFamily d n := by
        rw [ahlswedeKhachatrianFamily_def hn]
        exact hF'
      rcases hall_hit F' hF'mem with hv₀ | hv₁
      · have h0 : v₀ ∈ insert v₀ (insert v₁ H) ∩ F' :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ _, hv₀⟩
        rw [hFF'] at h0
        exact Finset.notMem_empty v₀ h0
      · have h1 : v₁ ∈ insert v₀ (insert v₁ H) ∩ F' := Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ H), hv₁⟩
        rw [hFF'] at h1
        exact Finset.notMem_empty v₁ h1
    · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
      by_cases hv₃G : v₃ ∈ G
      · refine ⟨∅, Finset.empty_subset _, fun hmem ↦ ?_⟩
        obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
        rcases Finset.mem_union.mp hF' with h | h
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp h
            have h0 : v₀ ∈ insert v₀ G ∩ insert v₀ (insert v₁ H') :=
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ G, Finset.mem_insert_self v₀ _⟩
            rw [hFF'] at h0
            exact Finset.notMem_empty v₀ h0
          · obtain ⟨G', _, rfl⟩ := Finset.mem_image.mp h
            have h0 : v₀ ∈ insert v₀ G ∩ insert v₀ G' :=
              Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ G, Finset.mem_insert_self v₀ G'⟩
            rw [hFF'] at h0
            exact Finset.notMem_empty v₀ h0
        · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hG'
          have h3 : v₃ ∈ insert v₀ G ∩ insert v₁ G' := Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem hv₃G, Finset.mem_insert_of_mem hG'.2⟩
          rw [hFF'] at h3
          exact Finset.notMem_empty v₃ h3
      · refine ⟨G, Finset.subset_insert v₀ G, fun hmem ↦ ?_⟩
        obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
        have hv₀_not : v₀ ∉ F' := fun hv₀F' ↦ by
          have h0 : v₀ ∈ insert v₀ G ∩ F' :=
            Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₀ G, hv₀F'⟩
          rw [hFF'] at h0
          exact hv₀V (hG.1.1 h0)
        have hGF' : G ⊆ F' := fun x hx ↦ by
          have hxint : x ∈ insert v₀ G ∩ F' :=
            Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, ?_⟩
          swap
          · have hxG : x ∈ insert v₀ G ∩ F' := hFF'.symm ▸ hx
            exact (Finset.mem_inter.mp hxG).2
          exact (Finset.mem_inter.mp hxint).2
        rcases Finset.mem_union.mp hF' with h | h
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp h
            exact hv₀_not (Finset.mem_insert_self v₀ _)
          · obtain ⟨G', _, rfl⟩ := Finset.mem_image.mp h
            exact hv₀_not (Finset.mem_insert_self v₀ G')
        · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hG'
          have hGG' : G ⊆ G' := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hGF' hx) with rfl | h
            · exact absurd (hG.1.1 hx) hv₁V
            · exact h
          have hEq : G = G' :=
            Finset.eq_of_subset_of_card_le hGG' (by rw [hG.1.2, hG'.1.2])
          exact hv₃G (hEq ▸ hG'.2)
  · obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hF
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hG
    by_cases hv₂G : v₂ ∈ G
    · refine ⟨G.erase v₂, (Finset.erase_subset v₂ G).trans (Finset.subset_insert v₁ G),
        fun hmem ↦ ?_⟩
      obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
      have hv₁_not : v₁ ∉ F' := fun hv₁F' ↦ by
        have h1 : v₁ ∈ insert v₁ G ∩ F' :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₁ G, hv₁F'⟩
        rw [hFF'] at h1
        exact hv₁V (hG.1.1 (Finset.erase_subset v₂ G h1))
      have hv₂_not : v₂ ∉ F' := fun hv₂F' ↦ by
        have h2 : v₂ ∈ insert v₁ G ∩ F' :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hv₂G, hv₂F'⟩
        rw [hFF'] at h2
        exact Finset.notMem_erase v₂ G h2
      have hv₃F' : v₃ ∈ F' := by
        have h3 : v₃ ∈ G.erase v₂ := Finset.mem_erase.mpr ⟨hv₂₃.symm, hG.2⟩
        rw [← hFF', Finset.mem_inter] at h3
        exact h3.2
      rcases Finset.mem_union.mp hF' with h | h
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp h
          exact hv₁_not (Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ H'))
        · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hG'
          have hv₃G' : v₃ ∈ G' := by
            rcases Finset.mem_insert.mp hv₃F' with h | h
            · have hval : (3 : ℕ) = 0 := congrArg Fin.val h
              omega
            · exact h
          have hv₂G' : v₂ ∉ G' := fun h ↦ hv₂_not (Finset.mem_insert_of_mem h)
          exact hG'.2 ⟨hv₃G', hv₂G'⟩
      · obtain ⟨G', _, rfl⟩ := Finset.mem_image.mp h
        exact hv₁_not (Finset.mem_insert_self v₁ G')
    · refine ⟨G, Finset.subset_insert v₁ G, fun hmem ↦ ?_⟩
      obtain ⟨F', hF', hFF'⟩ := Finset.mem_trace.mp hmem
      have hv₁_not : v₁ ∉ F' := fun hv₁F' ↦ by
        have h1 : v₁ ∈ insert v₁ G ∩ F' :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self v₁ G, hv₁F'⟩
        rw [hFF'] at h1
        exact hv₁V (hG.1.1 h1)
      have hGF' : G ⊆ F' := fun x hx ↦ by
        have hxint : x ∈ insert v₁ G ∩ F' := hFF'.symm ▸ hx
        exact (Finset.mem_inter.mp hxint).2
      rcases Finset.mem_union.mp hF' with h | h
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp h
          exact hv₁_not (Finset.mem_insert_of_mem (Finset.mem_insert_self v₁ H'))
        · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.mp h
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hG'
          have hGG' : G ⊆ G' := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hGF' hx) with rfl | h
            · exact absurd (hG.1.1 hx) hv₀V
            · exact h
          have hEq : G = G' :=
            Finset.eq_of_subset_of_card_le hGG' (by rw [hG.1.2, hG'.1.2])
          exact hG'.2 ⟨hEq ▸ hG.2, fun hv₂G' ↦ hv₂G (hEq ▸ hv₂G')⟩
      · obtain ⟨G', _, rfl⟩ := Finset.mem_image.mp h
        exact hv₁_not (Finset.mem_insert_self v₁ G')

/-- **Ahlswede–Khachatrian lower bound**: for every `2 ≤ d` and `4 ≤ n`,
`(n - 1).choose d + (n - 4).choose (d - 2) ≤ efpExtremal d n`. -/
theorem ahlswedeKhachatrianBound_le_efpExtremal {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ahlswedeKhachatrianBound d n ≤ efpExtremal d n := by
  rw [← card_ahlswedeKhachatrianFamily hd hn]
  exact card_le_efpExtremal (sized_ahlswedeKhachatrianFamily hd hn)
    (vcDim_ahlswedeKhachatrianFamily_le hd hn)

end AhlswedeKhachatrian

/-! ### Open conjectures and nontrivial witnesses -/

section ConjecturesAndWitnesses

/-- Pointwise **Mubayi–Zhao conjecture** at `(d, n)`: for `2 * d ≤ n`,
`efpExtremal d n ≤ ahlswedeKhachatrianBound d n`. -/
def MubayiZhaoConjectureAt (d n : ℕ) : Prop :=
  2 * d ≤ n → efpExtremal d n ≤ ahlswedeKhachatrianBound d n

/-- Definitional unfolding of `Finset.MubayiZhaoConjectureAt`. -/
theorem mubayiZhaoConjectureAt_def (d n : ℕ) :
    MubayiZhaoConjectureAt d n = (2 * d ≤ n → efpExtremal d n ≤ ahlswedeKhachatrianBound d n) :=
  rfl

/-- Characterization of `Finset.MubayiZhaoConjectureAt` with `ahlswedeKhachatrianBound`
expanded. -/
@[simp, grind =]
theorem mubayiZhaoConjectureAt_iff (d n : ℕ) :
    MubayiZhaoConjectureAt d n ↔
      2 * d ≤ n → efpExtremal d n ≤ (n - 1).choose d + (n - 4).choose (d - 2) :=
  Iff.rfl

/-- The **Mubayi–Zhao conjecture** (2007): for every fixed `d ≥ 2`, `M_d(n) = AK_d(n)` for all
sufficiently large `n`. Disproved for every `d ≥ 3` by Tran and Xu (2026). -/
def MubayiZhaoConjecture : Prop :=
  ∀ d ≥ 2, ∃ N : ℕ, ∀ n ≥ N, efpExtremal d n = ahlswedeKhachatrianBound d n

/-- Definitional unfolding of `Finset.MubayiZhaoConjecture`. -/
theorem mubayiZhaoConjecture_def :
    MubayiZhaoConjecture =
      (∀ d ≥ 2, ∃ N : ℕ, ∀ n ≥ N, efpExtremal d n = ahlswedeKhachatrianBound d n) :=
  rfl

/-- Characterization of `Finset.MubayiZhaoConjecture`. -/
@[simp, grind =]
theorem mubayiZhaoConjecture_iff :
    MubayiZhaoConjecture ↔
      ∀ d ≥ 2, ∃ N : ℕ, ∀ n ≥ N, efpExtremal d n = (n - 1).choose d + (n - 4).choose (d - 2) :=
  Iff.rfl

/-- The **Tran–Xu 4-uniform Erdős–Frankl–Pach conjecture** (2026): for all sufficiently large
`n`, `M_3(n) = (n - 1).choose 3 + n - 3`. -/
def ErdosFranklPachThreeUniformConjecture : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, efpExtremal 3 n = (n - 1).choose 3 + n - 3

/-- Definitional unfolding of `Finset.ErdosFranklPachThreeUniformConjecture`. -/
theorem erdosFranklPachThreeUniformConjecture_def :
    ErdosFranklPachThreeUniformConjecture =
      (∃ N : ℕ, ∀ n ≥ N, efpExtremal 3 n = (n - 1).choose 3 + n - 3) :=
  rfl

/-- Characterization of `Finset.ErdosFranklPachThreeUniformConjecture`. -/
@[simp, grind =]
theorem erdosFranklPachThreeUniformConjecture_iff :
    ErdosFranklPachThreeUniformConjecture ↔
      ∃ N : ℕ, ∀ n ≥ N, efpExtremal 3 n = (n - 1).choose 3 + n - 3 :=
  Iff.rfl

/-- Concrete `[Nontrivial]` Erdős–Frankl–Pach witnesses on `Fin 5`, `Fin 4`, and `Fin 3`:
1. At `(d, n) = (2, 5)`, `ahlswedeKhachatrianBound 2 5 = 7 ≤ efpExtremal 2 5`, strictly beating
   the star lower bound `(5 - 1).choose 2 = 6`.
2. At `(d, n) = (1, 4)`, `efpExtremal 1 4 = 3 = 4 - 1`.
3. At `(d, n) = (1, 3)`, `efpExtremal 1 3 = 3 > 2`, demonstrating sharpness of `4 ≤ n` in
   `efpExtremal_one_of_four_le`. -/
theorem exists_nontrivial_efp_witnesses :
    Nontrivial (Fin 5) ∧
      ahlswedeKhachatrianBound 2 5 = 7 ∧
      7 ≤ efpExtremal 2 5 ∧
      efpExtremal 1 4 = 3 ∧
      efpExtremal 1 3 = 3 := by
  have hAK : ahlswedeKhachatrianBound 2 5 = 7 := by
    rw [ahlswedeKhachatrianBound_def]
    decide
  refine ⟨inferInstance, hAK, hAK ▸ ahlswedeKhachatrianBound_le_efpExtremal (by omega) (by omega),
    efpExtremal_one_of_four_le (by omega), efpExtremal_one_three⟩

end ConjecturesAndWitnesses

end Finset
