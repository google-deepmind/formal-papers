module

public import PaperLib.Logic.Temporal.Operations
import PaperLib.Logic.Temporal.NormalForms
import PaperLib.Logic.Temporal.EndomorphismClassification
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dichotomy for `pp`-Preserved Expansions of $(\mathbb{Q}; <)$

This module proves unconditionally under standard Lean axioms the Bodirsky–Kára classification of
binary polymorphisms violating $\le$ and first-order expansions of $(\mathbb{Q}; <)$ preserved by
`opPp` (Bodirsky and Kára 2009, Lemmas 10, 35, 36 and Propositions 27, 29):

1. **Binary witness against $\le$** (`exists_binary_polymorphism_not_relLe`): if a temporal
   structure admits a polymorphism of any finite arity violating $\le$, it admits a binary
   polymorphism violating $\le$.
2. **`opPp`-gluing and `mi`/`mx` extraction** (`pp_binary_not_relLe_implies_mi_or_mx`): every
   first-order expansion of $(\mathbb{Q}; <)$ preserved by `opPp` and by a binary polymorphism
   violating $\le$ is preserved by `opMi` or `opMx`.
3. **`opPp`-dichotomy** (`pp_preserved_temporal_dichotomy`): every first-order expansion of
   $(\mathbb{Q}; <)$ preserved by `opPp` either primitively positively defines $T_3$ (`relT3`), or
   is preserved by `opMi`, `opMx`, or `opMin`.

## Main results

* `PaperLib.Temporal.exists_binary_polymorphism_not_relLe`: Bodirsky–Kára Lemma 10.
* `PaperLib.Temporal.pp_binary_not_relLe_implies_mi_or_mx`: Bodirsky–Kára Lemma 35 and
  Propositions 27 and 29.
* `PaperLib.Temporal.pp_preserved_temporal_dichotomy`: Bodirsky–Kára Lemma 36.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010, Lemmas 10, 35, 36 and Propositions 27, 29,
  doi:10.1145/1667053.1667058.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

universe u v

private theorem fin2_fun_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext j; fin_cases j <;> rfl

/-- **Binary polymorphism violating `≤`** (Bodirsky and Kára 2009, Lemma 10). If a temporal
structure has a polymorphism of arbitrary finite arity that does not preserve `≤`, then it has a
binary polymorphism that does not preserve `≤`. -/
theorem exists_binary_polymorphism_not_relLe (L : Language.{u, v}) [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L]
    (h : ∃ (m : ℕ) (f : (Fin m → ℚ) → ℚ),
      IsStructurePolymorphism L f ∧ ¬IsPolymorphism f relLe) :
    ∃ g : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L g ∧ ¬IsPolymorphism g relLe := by
  obtain ⟨m, f, hf, hnot⟩ := h
  unfold IsPolymorphism at hnot
  push Not at hnot
  obtain ⟨rows, hrows, hgt⟩ := hnot
  have hlt_all : f (fun j => rows j 1) < f (fun j => rows j 0) := lt_of_not_ge hgt
  let stepTuple (k : ℕ) (i : Fin m) : ℚ := if i.val < k then rows i 1 else rows i 0
  have hstep0 : stepTuple 0 = fun i => rows i 0 := funext fun i => by simp [stepTuple]
  have hstepm : stepTuple m = fun i => rows i 1 := funext fun i => by simp [stepTuple, i.isLt]
  have hex_k : ∃ k : Fin m, f (stepTuple (k.val + 1)) < f (stepTuple k.val) := by
    by_contra hall
    push Not at hall
    have hmono : ∀ t : ℕ, t ≤ m → f (stepTuple 0) ≤ f (stepTuple t) := fun t => by
      induction t with
      | zero => intro _; exact le_rfl
      | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hall ⟨t, by omega⟩)
    have hle := hmono m le_rfl
    rw [hstep0, hstepm] at hle
    exact hlt_all.not_ge hle
  obtain ⟨k, hk_lt⟩ := hex_k
  let g : (Fin 2 → ℚ) → ℚ := fun p => f (fun i => if i = k then p 0 else p 1 + stepTuple k.val i)
  refine ⟨g, ?_, ?_⟩
  · rw [isStructurePolymorphism_iff_forall_rel]
    intro a r M hM
    let M' : Fin m → Fin a → ℚ := fun i =>
      if i = k then M 0 else (OrderIso.addRight (stepTuple k.val i)) ∘ M 1
    have hM' : ∀ i : Fin m, Structure.RelMap r (M' i) := fun i => by
      dsimp only [M']
      split_ifs
      · exact hM 0
      · exact (htemp.definable_rel r).map_orderIso (OrderIso.addRight (stepTuple k.val i)) (hM 1)
    have hres := (isStructurePolymorphism_iff_forall_rel.mp hf) r M' hM'
    convert hres using 1
    ext j; dsimp only [g]; congr 1; ext i; dsimp only [M']; split_ifs <;> rfl
  · intro hg_le
    let M : Fin 2 → Fin 2 → ℚ := ![![rows k 0, rows k 1], ![0, 0] ]
    have hM : ∀ b : Fin 2, M b ∈ relLe := fun b => by
      fin_cases b
      · exact hrows k
      · exact (le_rfl : (0 : ℚ) ≤ 0)
    have hres : g (fun b => M b 0) ≤ g (fun b => M b 1) := hg_le M hM
    have h0 : g (fun b => M b 0) = f (stepTuple k.val) := by
      dsimp only [g, M]; congr 1; ext i
      by_cases hik : i = k
      · subst hik; simp [stepTuple]
      · simp [hik]
    have h1 : g (fun b => M b 1) = f (stepTuple (k.val + 1)) := by
      dsimp only [g, M]; congr 1; ext i
      by_cases hik : i = k
      · subst hik; simp [stepTuple]
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        have hiff : i.val < k.val + 1 ↔ i.val < k.val := by omega
        simp [hik, stepTuple, hiff]
    rw [h0, h1] at hres
    exact hk_lt.not_ge hres

section PpMiMxExtraction

private theorem orderIso_mem_pol {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L] (α : ℚ ≃o ℚ) :
    IsStructurePolymorphism L (fun a : Fin 1 → ℚ => α (a 0)) := by
  rw [isStructurePolymorphism_iff_forall_rel]
  intro k r rows hrows
  exact (htemp.definable_rel r).map_orderIso α (hrows 0)

private theorem bin_comp_mem_pol {L : Language.{u, v}} [L.Structure ℚ]
    {f g₁ g₂ : (Fin 2 → ℚ) → ℚ}
    (hf : IsStructurePolymorphism L f)
    (hg₁ : IsStructurePolymorphism L g₁) (hg₂ : IsStructurePolymorphism L g₂) :
    IsStructurePolymorphism L (fun a => f ![g₁ a, g₂ a]) := by
  have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
  have hmem := hcl.comp_mem (f := f) hf (g := ![g₁, g₂])
    (fun i => by fin_cases i <;> assumption)
  have heq : (fun a => f ![g₁ a, g₂ a]) =
      fun a => f (fun i => (![g₁, g₂] : Fin 2 → (Fin 2 → ℚ) → ℚ) i a) := by
    ext a; congr 1; ext i; fin_cases i <;> rfl
  rw [heq]; exact hmem

private theorem unary_comp_bin_mem_pol {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] (α : ℚ ≃o ℚ) {f : (Fin 2 → ℚ) → ℚ}
    (hf : IsStructurePolymorphism L f) :
    IsStructurePolymorphism L (fun a => α (f a)) :=
  (isLocallyClosed_structurePolymorphisms L ℚ).1.comp_mem
    (f := fun u : Fin 1 → ℚ => α (u 0)) (orderIso_mem_pol α) (fun _ => hf)

private theorem swap_mem_pol {L : Language.{u, v}} [L.Structure ℚ]
    {f : (Fin 2 → ℚ) → ℚ} (hf : IsStructurePolymorphism L f) :
    IsStructurePolymorphism L (fun a : Fin 2 → ℚ => f ![a 1, a 0]) := by
  have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
  exact bin_comp_mem_pol hf (hcl.proj_mem (1 : Fin 2)) (hcl.proj_mem (0 : Fin 2))

private theorem pol_preserves_relLt {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L) {m : ℕ} {f : (Fin m → ℚ) → ℚ}
    (hf : IsStructurePolymorphism L f) : IsPolymorphism f relLt := by
  obtain ⟨r, hr⟩ := hexp.2
  intro rows hrows
  exact (hr _).mp ((isStructurePolymorphism_iff_forall_rel.mp hf) r rows
    fun j => (hr (rows j)).mpr (hrows j))

/-- Universal `opPp`-gluing lemma: if a temporal structure is preserved by `opPp` and by a binary
operation `g` that is constant on `{(0, 0)}`, `{(0, >0)}`, `{(>0, 0)}` with values strictly below
`g (>0, >0)`, then any binary operation `target` whose weak order compares `min (a 0) (a 1)` first
and breaks ties identically to `(g ![0, 0], g ![0, 1], g ![1, 0])` is a polymorphism of `(L, ℚ)`. -/
private theorem isStructurePolymorphism_of_pp_gadget {L : Language.{u, v}} [L.IsRelational]
    [L.Structure ℚ] [htemp : IsTemporalStructure L]
    (hpp : IsStructurePolymorphism L opPp)
    {g : (Fin 2 → ℚ) → ℚ} (hg : IsStructurePolymorphism L g)
    {v00 v01 v10 : ℚ}
    (hg00 : g ![0, 0] = v00)
    (hg01 : ∀ y : ℚ, 0 < y → g ![0, y] = v01)
    (hg10 : ∀ x : ℚ, 0 < x → g ![x, 0] = v10)
    (hg11 : ∀ x y : ℚ, 0 < x → 0 < y → max v00 (max v01 v10) < g ![x, y])
    {target : (Fin 2 → ℚ) → ℚ}
    (htarg : ∀ a b : Fin 2 → ℚ, target a ≤ target b ↔
      min (a 0) (a 1) < min (b 0) (b 1) ∨
        (min (a 0) (a 1) = min (b 0) (b 1) ∧
          (if a 0 = a 1 then v00 else if a 0 < a 1 then v01 else v10) ≤
          (if b 0 = b 1 then v00 else if b 0 < b 1 then v01 else v10))) :
    IsStructurePolymorphism L target := by
  classical
  have hlc := (isLocallyClosed_structurePolymorphisms L ℚ).2 2
  change target ∈ structurePolymorphisms L ℚ 2
  rw [← hlc]
  intro S
  let vals : List ℚ := S.sort (· ≤ ·)
  let r : ℕ := vals.length
  have hvals_mono : StrictMono vals.get := fun i j hij =>
    lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (S.pairwise_sort (· ≤ ·)) hij)
      ((List.nodup_iff_injective_get.mp (S.sort_nodup (· ≤ ·))).ne hij.ne)
  let M : ℚ := max v00 (max v01 v10)
  have hv00_le : v00 ≤ M := le_max_left _ _
  have hv01_le : v01 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hv10_le : v10 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hbuild : ∀ k : ℕ, k ≤ r →
      ∃ F : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L F ∧
        ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
          (∀ idx : Fin r, r - k ≤ idx.val → vals.get idx ≤ min (a 0) (a 1) →
            vals.get idx ≤ min (b 0) (b 1) → (F a ≤ F b ↔ target a ≤ target b)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun a => a 0, (isLocallyClosed_structurePolymorphisms L ℚ).1.proj_mem 0,
        fun _ _ _ _ idx hidx => absurd idx.isLt (not_lt_of_ge hidx)⟩
    | succ k ih =>
      intro hk
      obtain ⟨F, hF_pol, hF_ord⟩ := ih (Nat.le_of_succ_le hk)
      let kIdx : Fin r := ⟨r - (k + 1), by omega⟩
      let t : ℚ := vals.get kIdx
      let αt : ℚ ≃o ℚ := OrderIso.addRight (-t)
      let γM : ℚ ≃o ℚ := OrderIso.addRight (-M)
      have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
      have hshift_g : IsStructurePolymorphism L
          (fun a : Fin 2 → ℚ => γM (g ![αt (a 0), αt (a 1)])) :=
        unary_comp_bin_mem_pol γM (bin_comp_mem_pol hg
          (unary_comp_bin_mem_pol αt (hcl.proj_mem (0 : Fin 2)))
          (unary_comp_bin_mem_pol αt (hcl.proj_mem (1 : Fin 2))))
      let F' : (Fin 2 → ℚ) → ℚ := fun a => opPp ![γM (g ![αt (a 0), αt (a 1)]), F a]
      have hF'_pol : IsStructurePolymorphism L F' := bin_comp_mem_pol hpp hshift_g hF_pol
      have hval_at_t : ∀ a : Fin 2 → ℚ, min (a 0) (a 1) = t →
          γM (g ![αt (a 0), αt (a 1)]) =
            (if a 0 = a 1 then v00 else if a 0 < a 1 then v01 else v10) - M := by
        intro a ha
        rcases lt_trichotomy (a 0) (a 1) with hlt | heq | hgt
        · have ha0 : a 0 = t := by rw [min_eq_left hlt.le] at ha; exact ha
          have ha1 : 0 < αt (a 1) := by change 0 < a 1 + (-t); linarith
          have hα0 : αt (a 0) = 0 := by change a 0 + (-t) = 0; linarith
          rw [hα0, hg01 _ ha1]; simp [hlt.ne, hlt, γM]; ring
        · have ha0 : a 0 = t := by rw [heq, min_self] at ha; linarith
          have hα0 : αt (a 0) = 0 := by change a 0 + (-t) = 0; linarith
          have hα1 : αt (a 1) = 0 := by change a 1 + (-t) = 0; linarith
          rw [hα0, hα1, hg00]; simp [heq, γM]; ring
        · have ha1 : a 1 = t := by rw [min_eq_right hgt.le] at ha; exact ha
          have ha0 : 0 < αt (a 0) := by change 0 < a 0 + (-t); linarith
          have hα1 : αt (a 1) = 0 := by change a 1 + (-t) = 0; linarith
          rw [hα1, hg10 _ ha0]; simp [hgt.ne', hgt.not_gt, γM]; ring
      have hle0_at_t : ∀ a : Fin 2 → ℚ, min (a 0) (a 1) = t →
          γM (g ![αt (a 0), αt (a 1)]) ≤ 0 := fun a ha => by
        rw [hval_at_t a ha]; split_ifs <;> linarith
      have hpos_gt_t : ∀ a : Fin 2 → ℚ, t < min (a 0) (a 1) →
          0 < γM (g ![αt (a 0), αt (a 1)]) := fun a ha => by
        have h0 : 0 < αt (a 0) := by change 0 < a 0 + (-t); linarith [min_le_left (a 0) (a 1)]
        have h1 : 0 < αt (a 1) := by change 0 < a 1 + (-t); linarith [min_le_right (a 0) (a 1)]
        change 0 < g ![αt (a 0), αt (a 1)] + (-M)
        linarith [hg11 _ _ h0 h1]
      refine ⟨F', hF'_pol, fun a b haS hbS idx hidx hva hvb => ?_⟩
      have ht_le_idx : t ≤ vals.get idx :=
        hvals_mono.monotone (show kIdx ≤ idx by change r - (k + 1) ≤ idx.val; omega)
      have ha_ge : t ≤ min (a 0) (a 1) := ht_le_idx.trans hva
      have hb_ge : t ≤ min (b 0) (b 1) := ht_le_idx.trans hvb
      dsimp only [F']
      rw [opPp_le_iff, ppPreorder_iff, htarg]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases eq_or_lt_of_le ha_ge with ha_eq | ha_gt <;>
        rcases eq_or_lt_of_le hb_ge with hb_eq | hb_gt
      · have hleA := hle0_at_t a ha_eq.symm
        rw [← ha_eq, ← hb_eq]
        simp only [hleA, true_and, not_lt_of_ge hleA, false_and, or_false, lt_irrefl, false_or]
        rw [hval_at_t a ha_eq.symm, hval_at_t b hb_eq.symm, sub_le_sub_iff_right]
      · have hleA := hle0_at_t a ha_eq.symm
        have hposB := hpos_gt_t b hb_gt
        exact iff_of_true (Or.inl ⟨hleA, hleA.trans hposB.le⟩) (Or.inl (ha_eq ▸ hb_gt))
      · have hposA := hpos_gt_t a ha_gt
        have hleB := hle0_at_t b hb_eq.symm
        exact iff_of_false (by rintro (⟨h1, _⟩ | ⟨_, h2, _⟩) <;> linarith)
          (by rintro (h1 | ⟨h1, _⟩) <;> linarith)
      · have hposA := hpos_gt_t a ha_gt
        have hposB := hpos_gt_t b hb_gt
        have hmin_mem : ∀ c : Fin 2 → ℚ, (∀ i, c i ∈ S) → min (c 0) (c 1) ∈ vals := fun c hc => by
          rw [S.mem_sort (· ≤ ·)]
          rcases le_total (c 0) (c 1) with h | h
          · rw [min_eq_left h]; exact hc 0
          · rw [min_eq_right h]; exact hc 1
        obtain ⟨ia, hia⟩ := List.mem_iff_get.mp (hmin_mem a haS)
        obtain ⟨ib, hib⟩ := List.mem_iff_get.mp (hmin_mem b hbS)
        have hka : kIdx < ia := hvals_mono.lt_iff_lt.mp (hia.symm ▸ ha_gt)
        have hkb : kIdx < ib := hvals_mono.lt_iff_lt.mp (hib.symm ▸ hb_gt)
        let mIdx : Fin r := min ia ib
        have hkm : r - k ≤ mIdx.val := by
          have : kIdx < mIdx := lt_min hka hkb
          change r - k ≤ mIdx.val
          have : kIdx.val = r - (k + 1) := rfl; omega
        have hordF := hF_ord a b haS hbS mIdx hkm
          ((hvals_mono.monotone (min_le_left ia ib)).trans hia.le)
          ((hvals_mono.monotone (min_le_right ia ib)).trans hib.le)
        rw [htarg] at hordF
        simp only [not_le_of_gt hposA, false_and, false_or, hposA, hposB, true_and]
        exact hordF
  obtain ⟨F, hF_pol, hF_ord⟩ := hbuild r le_rfl
  by_cases hS : S.Nonempty
  · have hr_pos : 0 < r := by rw [show r = S.card from Finset.length_sort _]; exact hS.card_pos
    have hord_all : ∀ a b : Fin 2 → ℚ, (∀ i, a i ∈ S) → (∀ i, b i ∈ S) →
        (F a ≤ F b ↔ target a ≤ target b) := by
      intro a b ha hb
      have hmin_ge : ∀ c : Fin 2 → ℚ, (∀ i, c i ∈ S) →
          vals.get ⟨0, hr_pos⟩ ≤ min (c 0) (c 1) := by
        intro c hc
        have hle_i : ∀ i : Fin 2, vals.get ⟨0, hr_pos⟩ ≤ c i := fun i => by
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((S.mem_sort (· ≤ ·)).mpr (hc i))
          exact hidx ▸
            hvals_mono.monotone (show (⟨0, hr_pos⟩ : Fin r) ≤ idx from Nat.zero_le idx.val)
        exact le_min (hle_i 0) (hle_i 1)
      exact hF_ord a b ha hb ⟨0, hr_pos⟩ (by omega) (hmin_ge a ha) (hmin_ge b hb)
    -- Interpolate `β : ℚ ≃o ℚ` matching `F` to `target` on `S × S`!
    let dom2 : Finset (Fin 2 → ℚ) := Fintype.piFinset fun _ : Fin 2 => S
    let imgF : Finset ℚ := dom2.image F
    let listF : List ℚ := imgF.sort (· ≤ ·)
    let src : Fin listF.length → ℚ := listF.get
    have hsrc : StrictMono src := fun i j hij =>
      lt_of_le_of_ne (List.Pairwise.rel_get_of_lt (imgF.pairwise_sort (· ≤ ·)) hij)
        ((List.nodup_iff_injective_get.mp (imgF.sort_nodup (· ≤ ·))).ne hij.ne)
    have hex_pre : ∀ k : Fin listF.length, ∃ a ∈ dom2, F a = src k := fun k =>
      Finset.mem_image.mp ((imgF.mem_sort (· ≤ ·)).mp (List.get_mem listF k))
    choose pre hpre_mem hpre_eq using hex_pre
    let dst : Fin listF.length → ℚ := fun k => target (pre k)
    have hdst : StrictMono dst := fun i j hij => by
      have hflt : F (pre i) < F (pre j) := by rw [hpre_eq i, hpre_eq j]; exact hsrc hij
      have hpi := Fintype.mem_piFinset.mp (hpre_mem i)
      have hpj := Fintype.mem_piFinset.mp (hpre_mem j)
      exact lt_of_le_not_ge ((hord_all _ _ hpi hpj).mp hflt.le)
        (mt (hord_all _ _ hpj hpi).mpr hflt.not_ge)
    obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating src dst hsrc hdst
    refine ⟨fun a => β (F a), subset_cloneGenerated _ 2 (unary_comp_bin_mem_pol β hF_pol),
      fun a ha => ?_⟩
    have hfa_mem : F a ∈ listF := (imgF.mem_sort (· ≤ ·)).mpr
      (Finset.mem_image_of_mem F (Fintype.mem_piFinset.mpr ha))
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hfa_mem
    have hfa_eq : F a = F (pre k) := hk.symm.trans (hpre_eq k).symm
    have hpk := Fintype.mem_piFinset.mp (hpre_mem k)
    have hta_eq : target a = dst k := le_antisymm
      ((hord_all _ _ ha hpk).mp hfa_eq.le) ((hord_all _ _ hpk ha).mp hfa_eq.ge)
    have hsrc_k : src k = F a := hk
    dsimp only; rw [← hsrc_k, hβ k, hta_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    exact ⟨fun a => a 0, (isOpClone_cloneGenerated _).proj_mem 0,
      fun a ha => absurd (hS ▸ ha 0) (Finset.notMem_empty _)⟩

/-- **Dichotomy for `opPp` with a binary polymorphism violating `≤`** (Bodirsky and Kára 2009,
Lemma 35 and Propositions 27, 29). Every first-order expansion of `(ℚ; <)` preserved by `opPp`
and by a binary polymorphism violating `≤` is preserved by `opMi` or `opMx`. -/
theorem pp_binary_not_relLe_implies_mi_or_mx {L : Language.{u, v}} [L.IsRelational]
    [L.Structure ℚ] (hexp : IsFOExpansionOfRatLt L)
    (hpp : IsStructurePolymorphism L opPp)
    (hg : ∃ g : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L g ∧ ¬IsPolymorphism g relLe) :
    IsStructurePolymorphism L opMi ∨ IsStructurePolymorphism L opMx := by
  let _ : IsTemporalStructure L := hexp.1
  -- Helper: from `f ∈ Pol(L)` with `f ![0, 1] < f ![0, 0]`, collapse `{0, >0}²` via `opPp`!
  have hcollapse : ∀ f : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L f → f ![0, 1] < f ![0, 0] →
      ∃ g₃ : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L g₃ ∧
        g₃ ![0, 0] = f ![0, 0] ∧
        (∀ y : ℚ, 0 < y → g₃ ![0, y] = f ![0, 1]) ∧
        (∀ x : ℚ, 0 < x → g₃ ![x, 0] = f ![1, 0]) ∧
        (∀ x x' y : ℚ, 0 < x → 0 < x' → 0 < y → g₃ ![x, y] = g₃ ![x', y]) ∧
        (∀ x y₁ y₂ : ℚ, 0 < x → 0 < y₁ → y₁ < y₂ → g₃ ![x, y₁] < g₃ ![x, y₂]) ∧
        (∀ x y : ℚ, 0 < x → 0 < y →
          max (f ![0, 0]) (max (f ![0, 1]) (f ![1, 0])) < g₃ ![x, y]) := by
    intro f hf _
    have hf_lt : IsPolymorphism f relLt := pol_preserves_relLt hexp hf
    have hv02 : opPp ![0, 0] < opPp ![1, 0] :=
      (opPp_lt_iff _ _).mpr (Or.inl ⟨le_rfl, zero_lt_one⟩)
    obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating ![opPp ![0, 0], opPp ![1, 0] ] ![0, 1]
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hv02)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
    have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
    let h₁ : (Fin 2 → ℚ) → ℚ := fun a => β (opPp ![a 1, a 0])
    have hh₁_pol : IsStructurePolymorphism L h₁ :=
      unary_comp_bin_mem_pol β (swap_mem_pol hpp)
    have hh₁_y0 : ∀ x : ℚ, h₁ ![x, 0] = 0 := fun x => by
      have heq : opPp ![0, x] = opPp ![0, 0] :=
        le_antisymm ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
          ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
      dsimp [h₁]; rw [heq]; exact hβ 0
    have hh₁_x0 : ∀ y : ℚ, 0 < y → h₁ ![0, y] = 1 := fun y hy => by
      have heq : opPp ![y, 0] = opPp ![1, 0] :=
        le_antisymm ((opPp_le_iff _ _).mpr (Or.inr ⟨hy, zero_lt_one, le_rfl⟩))
          ((opPp_le_iff _ _).mpr (Or.inr ⟨zero_lt_one, hy, le_rfl⟩))
      dsimp [h₁]; rw [heq]; exact hβ 1
    have hh₁_indep : ∀ x y₁ y₂ : ℚ, 0 < x → 0 < y₁ → 0 < y₂ → h₁ ![x, y₁] = h₁ ![x, y₂] :=
      fun x y₁ y₂ _ hy₁ hy₂ => by
        have heq : opPp ![y₁, x] = opPp ![y₂, x] :=
          le_antisymm ((opPp_le_iff _ _).mpr (Or.inr ⟨hy₁, hy₂, le_rfl⟩))
            ((opPp_le_iff _ _).mpr (Or.inr ⟨hy₂, hy₁, le_rfl⟩))
        dsimp [h₁]; rw [heq]
    have hh₁_gt1 : ∀ x y : ℚ, 0 < x → 0 < y → 1 < h₁ ![x, y] := fun x y hx hy => by
      have hlt : opPp ![1, 0] < opPp ![y, x] :=
        (opPp_lt_iff _ _).mpr (Or.inr ⟨zero_lt_one, hy, hx⟩)
      have hβ1 : β (opPp ![1, 0]) = 1 := hβ 1
      dsimp [h₁]; rw [← hβ1]; exact β.lt_iff_lt.mpr hlt
    have hh₁_mono : ∀ x₁ x₂ y₁ y₂ : ℚ, 0 < x₁ → x₁ < x₂ → 0 < y₁ → 0 < y₂ →
        h₁ ![x₁, y₁] < h₁ ![x₂, y₂] := fun x₁ x₂ y₁ y₂ _ hx12 hy₁ hy₂ => by
      have hlt : opPp ![y₁, x₁] < opPp ![y₂, x₂] :=
        (opPp_lt_iff _ _).mpr (Or.inr ⟨hy₁, hy₂, hx12⟩)
      dsimp [h₁]; exact β.lt_iff_lt.mpr hlt
    let g₂ : (Fin 2 → ℚ) → ℚ := fun a => f ![a 0, h₁ a]
    have hg₂_pol : IsStructurePolymorphism L g₂ :=
      bin_comp_mem_pol hf (hcl.proj_mem (0 : Fin 2)) hh₁_pol
    let g₃ : (Fin 2 → ℚ) → ℚ := fun a => g₂ ![h₁ ![a 1, a 0], a 1]
    have hg₃_pol : IsStructurePolymorphism L g₃ :=
      bin_comp_mem_pol hg₂_pol (swap_mem_pol hh₁_pol) (hcl.proj_mem (1 : Fin 2))
    refine ⟨g₃, hg₃_pol, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [g₃, g₂]; rw [hh₁_y0, hh₁_y0]
    · intro y hy; dsimp [g₃, g₂]; rw [hh₁_y0, hh₁_x0 y hy]
    · intro x hx; dsimp [g₃, g₂]; rw [hh₁_x0 x hx, hh₁_y0]
    · intro x x' y hx hx' hy
      dsimp [g₃, g₂]
      rw [hh₁_indep y x x' hy hx hx']
    · intro x y₁ y₂ hx hy₁ hy12
      have hy₂ : 0 < y₂ := hy₁.trans hy12
      dsimp [g₃, g₂]
      have hu₁ : 1 < h₁ ![y₁, x] := hh₁_gt1 y₁ x hy₁ hx
      have hu₂ : 1 < h₁ ![y₂, x] := hh₁_gt1 y₂ x hy₂ hx
      have hu12 : h₁ ![y₁, x] < h₁ ![y₂, x] := hh₁_mono y₁ y₂ x x hy₁ hy12 hx hx
      have hv12 : h₁ ![h₁ ![y₁, x], y₁] < h₁ ![h₁ ![y₂, x], y₂] :=
        hh₁_mono _ _ y₁ y₂ (by linarith) hu12 hy₁ hy₂
      let M : Fin 2 → Fin 2 → ℚ :=
        ![![h₁ ![y₁, x], h₁ ![y₂, x] ], ![h₁ ![h₁ ![y₁, x], y₁], h₁ ![h₁ ![y₂, x], y₂] ] ]
      have hres := hf_lt M (fun b => by fin_cases b <;> assumption)
      have hc0 : (fun b : Fin 2 => M b 0) = ![h₁ ![y₁, x], h₁ ![h₁ ![y₁, x], y₁] ] := by
        ext b; fin_cases b <;> rfl
      have hc1 : (fun b : Fin 2 => M b 1) = ![h₁ ![y₂, x], h₁ ![h₁ ![y₂, x], y₂] ] := by
        ext b; fin_cases b <;> rfl
      change f (fun b => M b 0) < f (fun b => M b 1) at hres
      rwa [hc0, hc1] at hres
    · intro x y hx hy
      dsimp [g₃, g₂]
      have hu : 1 < h₁ ![y, x] := hh₁_gt1 y x hy hx
      have hv : 1 < h₁ ![h₁ ![y, x], y] := hh₁_gt1 _ y (by linarith) hy
      have hlt_pair : ∀ a b : ℚ, a < h₁ ![y, x] → b < h₁ ![h₁ ![y, x], y] →
          f ![a, b] < f ![h₁ ![y, x], h₁ ![h₁ ![y, x], y] ] := fun a b ha hb => by
        let M : Fin 2 → Fin 2 → ℚ := ![![a, h₁ ![y, x] ], ![b, h₁ ![h₁ ![y, x], y] ] ]
        have hres := hf_lt M (fun i => by fin_cases i <;> assumption)
        have hc0 : (fun i : Fin 2 => M i 0) = ![a, b] := by ext i; fin_cases i <;> rfl
        have hc1 : (fun i : Fin 2 => M i 1) = ![h₁ ![y, x], h₁ ![h₁ ![y, x], y] ] := by
          ext i; fin_cases i <;> rfl
        change f (fun i => M i 0) < f (fun i => M i 1) at hres
        rwa [hc0, hc1] at hres
      exact max_lt (hlt_pair 0 0 (by linarith) (by linarith))
        (max_lt (hlt_pair 0 1 (by linarith) hv) (hlt_pair 1 0 hu (by linarith)))
  -- Helper: from `B < C` on a collapsed gadget `g₃`, extract `opMi`!
  have hmi_of_lt : ∀ (f : (Fin 2 → ℚ) → ℚ), IsStructurePolymorphism L f →
      f ![0, 1] < f ![0, 0] → f ![0, 1] < f ![1, 0] → IsStructurePolymorphism L opMi := by
    intro f hf hBA hBC
    obtain ⟨g₃, hg₃_pol, hg00, hg01, hg10, hg_ind, hg_inc, hg_big⟩ := hcollapse f hf hBA
    let A := f ![0, 0]; let B := f ![0, 1]; let C := f ![1, 0]
    let αB : ℚ ≃o ℚ := OrderIso.addRight (-B)
    have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
    let q : (Fin 2 → ℚ) → ℚ := fun a => g₃ ![a 0, αB (g₃ a)]
    have hq_pol : IsStructurePolymorphism L q :=
      bin_comp_mem_pol hg₃_pol (hcl.proj_mem (0 : Fin 2)) (unary_comp_bin_mem_pol αB hg₃_pol)
    let qmi : (Fin 2 → ℚ) → ℚ := fun a => q ![a 1, a 0]
    have hqmi_pol : IsStructurePolymorphism L qmi := swap_mem_pol hq_pol
    have hαA : 0 < αB A := by change 0 < A + (-B); linarith
    have hαB : αB B = 0 := by change B + (-B) = 0; ring
    have hαC : 0 < αB C := by change 0 < C + (-B); linarith
    let D : ℚ := g₃ ![1, αB C]
    have hAD : A < D := (le_max_left A (max B C)).trans_lt (hg_big 1 (αB C) zero_lt_one hαC)
    have hqmi00 : qmi ![0, 0] = B := by
      dsimp [qmi, q]; rw [hg00]; exact hg01 (αB A) hαA
    have hqmi10 : ∀ x : ℚ, 0 < x → qmi ![x, 0] = A := fun x hx => by
      dsimp [qmi, q]; rw [hg01 x hx, hαB, hg00]
    have hqmi01 : ∀ y : ℚ, 0 < y → qmi ![0, y] = D := fun y hy => by
      dsimp [qmi, q]; rw [hg10 y hy]; exact hg_ind y 1 (αB C) hy zero_lt_one hαC
    have hqmi11 : ∀ x y : ℚ, 0 < x → 0 < y → max B (max D A) < qmi ![x, y] := fun x y hx hy => by
      dsimp [qmi, q]
      have hgtC : C < g₃ ![y, x] :=
        ((le_max_right B C).trans (le_max_right A _)).trans_lt (hg_big y x hy hx)
      have hα_gt : αB C < αB (g₃ ![y, x]) := αB.lt_iff_lt.mpr hgtC
      have hltD : D < g₃ ![y, αB (g₃ ![y, x])] := by
        rw [show D = g₃ ![y, αB C] from hg_ind 1 y (αB C) zero_lt_one hy hαC]
        exact hg_inc y (αB C) (αB (g₃ ![y, x])) hy hαC hα_gt
      exact max_lt (hBA.trans (hAD.trans hltD)) (max_lt hltD (hAD.trans hltD))
    refine isStructurePolymorphism_of_pp_gadget hpp hqmi_pol hqmi00 hqmi01 hqmi10 hqmi11 ?_
    intro a b
    rw [opMi_le_iff, miPreorder_iff]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    have hBD : B < D := hBA.trans hAD
    have hval_mi : ∀ u : Fin 2 → ℚ,
        (if u 0 = u 1 then B else if u 0 < u 1 then D else A) =
          if miRank u = 0 then B else if miRank u = 1 then A else D := fun u => by
      rcases lt_trichotomy (u 0) (u 1) with h | h | h
      · simp [miRank_eq, h, h.ne, h.not_gt]
      · simp [miRank_eq, h]
      · simp [miRank_eq, h, h.ne', h.not_gt]
    have hle2 : ∀ u : Fin 2 → ℚ, miRank u ≤ 2 := fun u => by
      simp only [miRank_eq]; split_ifs <;> omega
    rw [hval_mi a, hval_mi b]
    generalize ha_r : miRank a = ra; generalize hb_r : miRank b = rb
    have hra : ra ≤ 2 := ha_r ▸ hle2 a; have hrb : rb ≤ 2 := hb_r ▸ hle2 b
    rcases (by omega : ra = 0 ∨ ra = 1 ∨ ra = 2) with rfl | rfl | rfl <;>
      rcases (by omega : rb = 0 ∨ rb = 1 ∨ rb = 2) with rfl | rfl | rfl <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte]
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (by omega) hBA.le
    · exact iff_of_true (by omega) hBD.le
    · exact iff_of_false (by omega) hBA.not_ge
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (by omega) hAD.le
    · exact iff_of_false (by omega) hBD.not_ge
    · exact iff_of_false (by omega) hAD.not_ge
    · exact iff_of_true le_rfl le_rfl
  -- Extract `f ∈ Pol(L)` with `f ![0, 1] < f ![0, 0]` from `hg`:
  obtain ⟨g, hg_pol, hg_nle⟩ := hg
  have hg_lt : IsPolymorphism g relLt := pol_preserves_relLt hexp hg_pol
  unfold IsPolymorphism at hg_nle; push Not at hg_nle
  obtain ⟨rows, hrows, hgt⟩ := hg_nle
  have hlt_g : g ![rows 0 1, rows 1 1] < g ![rows 0 0, rows 1 0] := by
    have hgt' : ¬(g (fun j => rows j 0) ≤ g (fun j => rows j 1)) := hgt
    have h := lt_of_not_ge hgt'
    rwa [fin2_fun_eq_vec (fun j => rows j 1), fin2_fun_eq_vec (fun j => rows j 0)] at h
  have h0_le : rows 0 0 ≤ rows 0 1 := hrows 0
  have h1_le : rows 1 0 ≤ rows 1 1 := hrows 1
  have hf_ex : ∃ f : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L f ∧ f ![0, 1] < f ![0, 0] := by
    rcases eq_or_lt_of_le h0_le with h0eq | h0lt
    · have h1lt : rows 1 0 < rows 1 1 := lt_of_le_of_ne h1_le fun h1eq => by
        rw [h0eq, h1eq] at hlt_g; exact lt_irrefl _ hlt_g
      obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating ![0, 1] ![rows 1 0, rows 1 1]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h1lt)
      let α : ℚ ≃o ℚ := OrderIso.addRight (rows 0 0)
      have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
      refine ⟨fun a => g ![α (a 0), β (a 1)], bin_comp_mem_pol hg_pol
        (unary_comp_bin_mem_pol α (hcl.proj_mem (0 : Fin 2)))
        (unary_comp_bin_mem_pol β (hcl.proj_mem (1 : Fin 2))), ?_⟩
      have hα0 : α 0 = rows 0 0 := by change 0 + rows 0 0 = rows 0 0; ring
      have hβ0 : β 0 = rows 1 0 := hβ 0
      have hβ1 : β 1 = rows 1 1 := hβ 1
      simpa [hα0, hβ0, hβ1, h0eq] using hlt_g
    · have h1eq : rows 1 0 = rows 1 1 := le_antisymm h1_le (le_of_not_gt fun h1lt => by
        have hlt_out : g (fun j => rows j 0) < g (fun j => rows j 1) :=
          hg_lt rows (fun b => by fin_cases b <;> assumption)
        have hgt' : ¬(g (fun j => rows j 0) ≤ g (fun j => rows j 1)) := hgt
        exact hgt' hlt_out.le)
      obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating ![0, 1] ![rows 0 0, rows 0 1]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h0lt)
      let α : ℚ ≃o ℚ := OrderIso.addRight (rows 1 0)
      have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
      refine ⟨fun a => g ![β (a 1), α (a 0)], bin_comp_mem_pol hg_pol
        (unary_comp_bin_mem_pol β (hcl.proj_mem (1 : Fin 2)))
        (unary_comp_bin_mem_pol α (hcl.proj_mem (0 : Fin 2))), ?_⟩
      have hα0 : α 0 = rows 1 0 := by change 0 + rows 1 0 = rows 1 0; ring
      have hβ0 : β 0 = rows 0 0 := hβ 0
      have hβ1 : β 1 = rows 0 1 := hβ 1
      simpa [hα0, hβ0, hβ1, h1eq] using hlt_g
  obtain ⟨f, hf_pol, hBA⟩ := hf_ex
  rcases lt_trichotomy (f ![0, 1]) (f ![1, 0]) with hBC | hBC | hCB
  · exact Or.inl (hmi_of_lt f hf_pol hBA hBC)
  · obtain ⟨g₃, hg₃_pol, hg00, hg01, hg10, _, _, hg_big⟩ := hcollapse f hf_pol hBA
    right
    refine isStructurePolymorphism_of_pp_gadget hpp hg₃_pol hg00 hg01 hg10 hg_big ?_
    intro a b
    rw [opMx_le_iff, mxPreorder_iff]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    have hval_mx : ∀ u : Fin 2 → ℚ,
        (if u 0 = u 1 then f ![0, 0] else if u 0 < u 1 then f ![0, 1] else f ![1, 0]) =
          if mxRank u = 1 then f ![0, 0] else f ![0, 1] := fun u => by
      by_cases h : u 0 = u 1
      · simp [mxRank_eq, h]
      · simp [mxRank_eq, h, ← hBC]
    have hle1 : ∀ u : Fin 2 → ℚ, mxRank u ≤ 1 := fun u => by
      simp only [mxRank_eq]; split_ifs <;> omega
    rw [hval_mx a, hval_mx b]
    generalize ha_r : mxRank a = ra; generalize hb_r : mxRank b = rb
    have hra : ra ≤ 1 := ha_r ▸ hle1 a; have hrb : rb ≤ 1 := hb_r ▸ hle1 b
    rcases (by omega : ra = 0 ∨ ra = 1) with rfl | rfl <;>
      rcases (by omega : rb = 0 ∨ rb = 1) with rfl | rfl <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte]
    · exact iff_of_true le_rfl le_rfl
    · exact iff_of_true (by omega) hBA.le
    · exact iff_of_false (by omega) hBA.not_ge
    · exact iff_of_true le_rfl le_rfl
  · left
    exact hmi_of_lt (fun a => f ![a 1, a 0]) (swap_mem_pol hf_pol)
      (by simpa using hCB.trans hBA) (by simpa using hCB)

end PpMiMxExtraction

section PpDichotomy

private def relMinEq : Set (Fin 3 → ℚ) :=
  {x | (x 0 = x 1 ∧ x 0 ≤ x 2) ∨ (x 0 = x 2 ∧ x 0 ≤ x 1)}

private structure GenPpClause (n : ℕ) where
  head : Fin n
  geVars : List (Fin n)
  neVars : List (Fin n)
  gtVars : List (Fin n)

private def GenPpClause.Eval {n : ℕ} (c : GenPpClause n) (a : Fin n → ℚ) : Prop :=
  (∃ y ∈ c.geVars, a y ≤ a c.head) ∨
    (∃ z ∈ c.neVars, a c.head ≠ a z) ∨
    (∃ w ∈ c.gtVars, a w < a c.head)

private theorem exists_unreducible_genPpClause {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ))
    (hR_temp : IsTemporalRelation R) (hR_pp : IsPolymorphism opPp R)
    (hR_nmi : ¬IsPolymorphism opMi R) :
    ∃ c : GenPpClause n, c.geVars.Nodup ∧ (∀ t ∈ R, c.Eval t) ∧
      ∃ y₁ y₂ : Fin n, y₁ ∈ c.geVars ∧ y₂ ∈ c.geVars ∧ y₁ ≠ y₂ ∧
        (∃ t₁ ∈ R, t₁ c.head = t₁ y₁ ∧ (∀ y' ∈ c.geVars, y' ≠ y₁ → t₁ c.head < t₁ y') ∧
          (∀ z ∈ c.neVars, t₁ c.head = t₁ z) ∧ (∀ w ∈ c.gtVars, t₁ c.head ≤ t₁ w)) ∧
        (∃ t₂ ∈ R, t₂ c.head = t₂ y₂ ∧ (∀ y' ∈ c.geVars, y' ≠ y₂ → t₂ c.head < t₂ y') ∧
          (∀ z ∈ c.neVars, t₂ c.head = t₂ z) ∧ (∀ w ∈ c.gtVars, t₂ c.head ≤ t₂ w)) := by
  classical
  by_contra hno
  apply hR_nmi
  have hreduce : ∀ (k : ℕ) (c : GenPpClause n), c.geVars.length ≤ k → c.geVars.Nodup →
      (∀ t ∈ R, c.Eval t) →
      ∃ m : MiClause n, (∀ t ∈ R, m.Eval t) ∧ (∀ a, m.Eval a → c.Eval a) := by
    intro k
    induction k with
    | zero =>
      intro c hk _ hv
      have hemp : c.geVars = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hk)
      refine ⟨⟨c.head, none, c.neVars, c.gtVars⟩,
        fun t ht => by simpa [GenPpClause.Eval, MiClause.eval_iff, hemp] using hv t ht,
        fun a ha => by simpa [GenPpClause.Eval, MiClause.eval_iff, hemp] using ha⟩
    | succ k ih =>
      intro c hk hnd hv
      by_cases hle1 : c.geVars.length ≤ 1
      · cases hge : c.geVars with
        | nil =>
          refine ⟨⟨c.head, none, c.neVars, c.gtVars⟩,
            fun t ht => by simpa [GenPpClause.Eval, MiClause.eval_iff, hge] using hv t ht,
            fun a ha => by simpa [GenPpClause.Eval, MiClause.eval_iff, hge] using ha⟩
        | cons y ys =>
          rw [hge] at hle1
          have hys : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hle1)
          subst hys
          refine ⟨⟨c.head, some y, c.neVars, c.gtVars⟩,
            fun t ht => by simpa [GenPpClause.Eval, MiClause.eval_iff, hge] using hv t ht,
            fun a ha => by simpa [GenPpClause.Eval, MiClause.eval_iff, hge] using ha⟩
      · by_cases htight : ∃ y ∈ c.geVars, ∀ t ∈ R,
            (GenPpClause.mk c.head (c.geVars.erase y) c.neVars (y :: c.gtVars)).Eval t
        · obtain ⟨y, hy, hvalid'⟩ := htight
          let c' : GenPpClause n := ⟨c.head, c.geVars.erase y, c.neVars, y :: c.gtVars⟩
          have hlen' : c'.geVars.length ≤ k := by
            dsimp [c']; rw [List.length_erase_of_mem hy]
            have : 0 < c.geVars.length := List.length_pos_of_mem hy; omega
          obtain ⟨m, hm_R, hm_imp⟩ := ih c' hlen' (hnd.erase y) hvalid'
          refine ⟨m, hm_R, fun a ha => ?_⟩
          rcases hm_imp a ha with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
          · exact Or.inl ⟨y', List.mem_of_mem_erase hy', hle⟩
          · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · exact Or.inl ⟨w, hy, hlt.le⟩
            · exact Or.inr (Or.inr ⟨w, hw', hlt⟩)
        · exfalso
          obtain ⟨y₁, y₂, ys_rest, hge_eq⟩ : ∃ y₁ y₂ ys_rest, c.geVars = y₁ :: y₂ :: ys_rest := by
            rcases h1 : c.geVars with _ | ⟨y₁, _ | ⟨y₂, ys_rest⟩⟩
            · rw [h1] at hle1; simp at hle1
            · rw [h1] at hle1; simp at hle1
            · exact ⟨y₁, y₂, ys_rest, rfl⟩
          have hy₁ : y₁ ∈ c.geVars := by rw [hge_eq]; simp
          have hy₂ : y₂ ∈ c.geVars := by rw [hge_eq]; simp
          have hy₁₂ : y₁ ≠ y₂ := by
            rw [hge_eq] at hnd
            exact (List.nodup_cons.mp hnd).1 ∘ fun h => h ▸ List.mem_cons_self
          have hwit : ∀ y ∈ c.geVars, ∃ t ∈ R, t c.head = t y ∧
              (∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y') ∧
              (∀ z ∈ c.neVars, t c.head = t z) ∧ (∀ w ∈ c.gtVars, t c.head ≤ t w) := by
            intro y hy
            have hnot_all : ¬∀ t ∈ R,
                (GenPpClause.mk c.head (c.geVars.erase y) c.neVars (y :: c.gtVars)).Eval t :=
              fun h => htight ⟨y, hy, h⟩
            push Not at hnot_all
            obtain ⟨t, htR, hnt⟩ := hnot_all
            have hy_oth : ∀ y' ∈ c.geVars, y' ≠ y → t c.head < t y' := fun y' hy' hne =>
              lt_of_not_ge fun hle => hnt (Or.inl ⟨y', hnd.mem_erase_iff.mpr ⟨hne, hy'⟩, hle⟩)
            have hne_all : ∀ z ∈ c.neVars, t c.head = t z := fun z hz =>
              not_ne_iff.mp fun hne => hnt (Or.inr (Or.inl ⟨z, hz, hne⟩))
            have hgt_all : ∀ w ∈ c.gtVars, t c.head ≤ t w := fun w hw =>
              le_of_not_gt fun hlt => hnt (Or.inr (Or.inr ⟨w, List.mem_cons_of_mem y hw, hlt⟩))
            have hy_ge : t c.head ≤ t y :=
              le_of_not_gt fun hlt => hnt (Or.inr (Or.inr ⟨y, List.mem_cons_self, hlt⟩))
            have hy_le : t y ≤ t c.head := by
              rcases hv t htR with ⟨y', hy', hle⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
              · by_cases heq : y' = y
                · exact heq ▸ hle
                · linarith [hy_oth y' hy' heq]
              · exact False.elim (hne (hne_all z hz))
              · linarith [hgt_all w hw]
            exact ⟨t, htR, le_antisymm hy_ge hy_le, hy_oth, hne_all, hgt_all⟩
          exact hno ⟨c, hnd, hv, y₁, y₂, hy₁, hy₂, hy₁₂, hwit y₁ hy₁, hwit y₂ hy₂⟩
  obtain ⟨ppCs, hppCs⟩ := (isPolymorphism_opPp_iff_ppClauses R).mp ⟨hR_temp, hR_pp⟩
  let toGen (c : PpClause n) : GenPpClause n := ⟨c.head, c.geVars.dedup, c.neVars, []⟩
  have hgen_valid : ∀ idx : Fin ppCs.length, ∀ t ∈ R, (toGen (ppCs.get idx)).Eval t := by
    intro idx t ht
    have htc : (ppCs.get idx).Eval t := by rw [hppCs] at ht; exact ht _ (List.get_mem ppCs idx)
    rcases htc with ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩
    · exact Or.inl ⟨y, List.mem_dedup.mpr hy, hle⟩
    · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
  choose miOf hmi_R hmi_imp using fun idx : Fin ppCs.length =>
    hreduce (toGen (ppCs.get idx)).geVars.length (toGen (ppCs.get idx)) le_rfl
      (List.nodup_dedup _) (hgen_valid idx)
  have heq_mi : R = {a | ∀ m ∈ (List.finRange ppCs.length).map miOf, m.Eval a} := by
    refine Set.Subset.antisymm (fun t ht m hm => ?_) (fun a ha => ?_)
    · obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hm; exact hmi_R idx t ht
    · rw [hppCs]; intro c hc; obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hc
      rcases hmi_imp idx a (ha _ (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩)) with
        ⟨y, hy, hle⟩ | ⟨z, hz, hne⟩ | ⟨_, hw, _⟩
      · exact Or.inl ⟨y, List.mem_dedup.mp hy, hle⟩
      · exact Or.inr ⟨z, hz, hne⟩
      · exact nomatch hw
  exact ((isPolymorphism_opMi_iff_miClauses R).mpr ⟨_, heq_mi⟩).2

private theorem isPPDefinable_iInter_fin {L : Language.{u, v}} [L.Structure ℚ] {V : Type*}
    {m : ℕ} (Rs : Fin m → Set (V → ℚ)) (hRs : ∀ i, IsPPDefinable L ℚ (Rs i)) :
    IsPPDefinable L ℚ (⋂ i : Fin m, Rs i) := by
  induction m with
  | zero =>
    have heq : (⋂ i : Fin 0, Rs i) = Set.univ := by ext; simp
    rw [heq]; exact IsPPDefinable.univ
  | succ m ih =>
    have heq : (⋂ i : Fin (m + 1), Rs i) = Rs 0 ∩ ⋂ i : Fin m, Rs i.succ := by
      ext x; simp [Fin.forall_fin_succ]
    rw [heq]
    exact (hRs 0).inter (ih (fun i => Rs i.succ) (fun i => hRs i.succ))

private theorem isPPDefinable_relLt_of_exp {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L) : IsPPDefinable L ℚ relLt := by
  obtain ⟨r, hr⟩ := hexp.2
  have heq : relLt = {x : Fin 2 → ℚ | Structure.RelMap r (x ∘ id)} := by
    ext x; exact (hr x).symm
  rw [heq]; exact IsPPDefinable.rel r id

private theorem isPPDefinable_bin_on {L : Language.{u, v}} [L.Structure ℚ] {V : Type*}
    {R : Set (Fin 2 → ℚ)} (hR : IsPPDefinable L ℚ R) (u v : V) :
    IsPPDefinable L ℚ {x : V → ℚ | ![x u, x v] ∈ R} := by
  have heq : {x : V → ℚ | ![x u, x v] ∈ R} = {x : V → ℚ | x ∘ ![u, v] ∈ R} := by
    ext x; simp only [Set.mem_ofPred_eq]
    rw [show ![x u, x v] = x ∘ ![u, v] by ext i; fin_cases i <;> rfl]
  rw [heq]; exact hR.preimage_comp ![u, v]

private theorem isPPDefinable_tern_on {L : Language.{u, v}} [L.Structure ℚ] {V : Type*}
    {R : Set (Fin 3 → ℚ)} (hR : IsPPDefinable L ℚ R) (u v w : V) :
    IsPPDefinable L ℚ {x : V → ℚ | ![x u, x v, x w] ∈ R} := by
  have heq : {x : V → ℚ | ![x u, x v, x w] ∈ R} = {x : V → ℚ | x ∘ ![u, v, w] ∈ R} := by
    ext x; simp only [Set.mem_ofPred_eq]
    rw [show ![x u, x v, x w] = x ∘ ![u, v, w] by ext i; fin_cases i <;> rfl]
  rw [heq]; exact hR.preimage_comp ![u, v, w]

private theorem sameOrderProfile_fin2 (x y : Fin 2 → ℚ)
    (h01 : x 0 ≤ x 1 ↔ y 0 ≤ y 1) (h10 : x 1 ≤ x 0 ↔ y 1 ≤ y 0) :
    SameOrderProfile x y := fun i j => by
  fin_cases i <;> fin_cases j
  · exact iff_of_true le_rfl le_rfl
  · exact h01
  · exact h10
  · exact iff_of_true le_rfl le_rfl

private theorem sameOrderProfile_fin3 (x y : Fin 3 → ℚ)
    (h01 : x 0 ≤ x 1 ↔ y 0 ≤ y 1) (h10 : x 1 ≤ x 0 ↔ y 1 ≤ y 0)
    (h02 : x 0 ≤ x 2 ↔ y 0 ≤ y 2) (h20 : x 2 ≤ x 0 ↔ y 2 ≤ y 0)
    (h12 : x 1 ≤ x 2 ↔ y 1 ≤ y 2) (h21 : x 2 ≤ x 1 ↔ y 2 ≤ y 1) :
    SameOrderProfile x y := fun i j => by
  fin_cases i <;> fin_cases j
  · exact iff_of_true le_rfl le_rfl
  · exact h01
  · exact h02
  · exact h10
  · exact iff_of_true le_rfl le_rfl
  · exact h12
  · exact h20
  · exact h21
  · exact iff_of_true le_rfl le_rfl

/-- **Foundational dichotomy for `opPp`-preserved expansions of $(\mathbb{Q}; <)$** (Bodirsky and
Kára 2009, Lemma 36). Every first-order expansion of $(\mathbb{Q}; <)$ preserved by `opPp` either
primitively positively defines $T_3$, or is preserved by `opMi`, `opMx`, or `opMin`. -/
theorem pp_preserved_temporal_dichotomy {L : Language.{u, v}} [L.IsRelational]
    [L.Structure ℚ] (hexp : IsFOExpansionOfRatLt L)
    (hpp : IsStructurePolymorphism L opPp) :
    IsPPDefinable L ℚ relT3 ∨
    IsStructurePolymorphism L opMi ∨
    IsStructurePolymorphism L opMx ∨
    IsStructurePolymorphism L opMin := by
  classical
  let _ : IsTemporalStructure L := hexp.1
  by_cases hmi : IsStructurePolymorphism L opMi
  · exact Or.inr (Or.inl hmi)
  by_cases hmx : IsStructurePolymorphism L opMx
  · exact Or.inr (Or.inr (Or.inl hmx))
  by_cases hmin : IsStructurePolymorphism L opMin
  · exact Or.inr (Or.inr (Or.inr hmin))
  left
  have hlt_pp : IsPPDefinable L ℚ relLt := isPPDefinable_relLt_of_exp hexp
  have hle_pp : IsPPDefinable L ℚ relLe := by
    by_contra hnle
    have hnot_pol : ¬∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ f : (Fin m → ℚ) → ℚ,
        IsStructurePolymorphism L f → IsPolymorphism f relLe :=
      fun h => hnle ((isPPDefinable_iff_forall_polymorphism_of_temporal L relLe).mpr h)
    push Not at hnot_pol
    obtain ⟨m, _, f, hf, hnf⟩ := hnot_pol
    rcases pp_binary_not_relLe_implies_mi_or_mx hexp hpp
        (exists_binary_polymorphism_not_relLe L ⟨m, f, hf, hnf⟩) with h1 | h2
    · exact hmi h1
    · exact hmx h2
  -- Step 1: from `¬opMi`, obtain pp-definable `P` with `relT3 ⊆ P ⊆ relMinEq`!
  have hP_ex : ∃ P : Set (Fin 3 → ℚ), IsPPDefinable L ℚ P ∧ relT3 ⊆ P ∧ P ⊆ relMinEq := by
    have hnot_all : ¬∀ {k : ℕ} (r : L.Relations k),
        IsPolymorphism opMi {x : Fin k → ℚ | Structure.RelMap r x} :=
      fun h => hmi ((isStructurePolymorphism_iff_forall_rel (L := L)).mpr h)
    push Not at hnot_all
    obtain ⟨k, r, hnr⟩ := hnot_all
    let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
    have hk_ne : k ≠ 0 := by
      rintro rfl; apply hnr; intro rows hrows
      have heq : (fun i : Fin 0 => opMi (fun j => rows j i)) = rows 0 :=
        funext fun i => Fin.elim0 i
      exact heq ▸ hrows 0
    let _ : NeZero k := ⟨hk_ne⟩
    have hR_temp : IsTemporalRelation R := hexp.1.definable_rel r
    have hR_pp : IsPolymorphism opPp R := (isStructurePolymorphism_iff_forall_rel.mp hpp) r
    obtain ⟨c, _, hcR, y₁, y₂, hy₁, hy₂, hy₁₂, ⟨t₁, ht₁R, ht₁_eq, ht₁_ge, ht₁_ne, ht₁_gt⟩,
        ⟨t₂, ht₂R, ht₂_eq, ht₂_ge, ht₂_ne, ht₂_gt⟩⟩ :=
      exists_unreducible_genPpClause R hR_temp hR_pp hnr
    let geRest : List (Fin k) := c.geVars.filter fun y' => decide (y' ≠ y₁ ∧ y' ≠ y₂)
    let Body : Set ((Fin 3 ⊕ Fin k) → ℚ) :=
      {w | w ∘ Sum.inr ∈ R ∧
        w (.inr c.head) = w (.inl 0) ∧ w (.inr y₁) = w (.inl 1) ∧ w (.inr y₂) = w (.inl 2) ∧
        w (.inl 0) ≤ w (.inl 1) ∧ w (.inl 0) ≤ w (.inl 2) ∧
        (∀ y' ∈ geRest, w (.inl 0) < w (.inr y')) ∧
        (∀ z ∈ c.neVars, w (.inr z) = w (.inl 0)) ∧
        (∀ u ∈ c.gtVars, w (.inl 0) ≤ w (.inr u))}
    have hBody_pp : IsPPDefinable L ℚ Body := by
      have h1 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w ∘ Sum.inr ∈ R} :=
        IsPPDefinable.rel r Sum.inr
      have h2 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inr c.head) = w (.inl 0)} :=
        IsPPDefinable.varEq _ _
      have h3 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inr y₁) = w (.inl 1)} :=
        IsPPDefinable.varEq _ _
      have h4 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inr y₂) = w (.inl 2)} :=
        IsPPDefinable.varEq _ _
      have h5 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inl 0) ≤ w (.inl 1)} :=
        isPPDefinable_bin_on (V := Fin 3 ⊕ Fin k) hle_pp (.inl 0) (.inl 1)
      have h6 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inl 0) ≤ w (.inl 2)} :=
        isPPDefinable_bin_on (V := Fin 3 ⊕ Fin k) hle_pp (.inl 0) (.inl 2)
      have h7 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
          ∀ y' ∈ geRest, w (.inl 0) < w (.inr y')} := by
        have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ y' ∈ geRest, w (.inl 0) < w (.inr y')} =
            ⋂ idx : Fin geRest.length, {w | w (.inl 0) < w (.inr (geRest.get idx))} := by
          ext w; simp [List.mem_iff_get]
        rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
          isPPDefinable_bin_on (V := Fin 3 ⊕ Fin k) hlt_pp (.inl 0) (.inr (geRest.get idx))
      have h8 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
          ∀ z ∈ c.neVars, w (.inr z) = w (.inl 0)} := by
        have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ z ∈ c.neVars, w (.inr z) = w (.inl 0)} =
            ⋂ idx : Fin c.neVars.length, {w | w (.inr (c.neVars.get idx)) = w (.inl 0)} := by
          ext w; simp [List.mem_iff_get]
        rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
          IsPPDefinable.varEq (Sum.inr (c.neVars.get idx)) (Sum.inl (0 : Fin 3))
      have h9 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
          ∀ u ∈ c.gtVars, w (.inl 0) ≤ w (.inr u)} := by
        have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ u ∈ c.gtVars, w (.inl 0) ≤ w (.inr u)} =
            ⋂ idx : Fin c.gtVars.length, {w | w (.inl 0) ≤ w (.inr (c.gtVars.get idx))} := by
          ext w; simp [List.mem_iff_get]
        rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
          isPPDefinable_bin_on (V := Fin 3 ⊕ Fin k) hle_pp (.inl 0) (.inr (c.gtVars.get idx))
      have hEq : Body = {w | w ∘ Sum.inr ∈ R} ∩ ({w | w (.inr c.head) = w (.inl 0)} ∩
          ({w | w (.inr y₁) = w (.inl 1)} ∩ ({w | w (.inr y₂) = w (.inl 2)} ∩
          ({w | w (.inl 0) ≤ w (.inl 1)} ∩ ({w | w (.inl 0) ≤ w (.inl 2)} ∩
          ({w | ∀ y' ∈ geRest, w (.inl 0) < w (.inr y')} ∩
          ({w | ∀ z ∈ c.neVars, w (.inr z) = w (.inl 0)} ∩
          {w | ∀ u ∈ c.gtVars, w (.inl 0) ≤ w (.inr u)}))))))) := by
        ext w; simp only [Body, Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [hEq]
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))
    let P : Set (Fin 3 → ℚ) := {a | ∃ z : Fin k → ℚ, Sum.elim a z ∈ Body}
    have hP_pp : IsPPDefinable L ℚ P := hBody_pp.exists_fin
    have hP_temp : IsTemporalRelation P := by
      rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha
      obtain ⟨α, hα⟩ := (sameOrderProfile_iff_exists_orderIso a b).mp hab
      rw [← hα]
      have hpol := hP_pp.isPolymorphism le_rfl (orderIso_mem_pol α)
      exact hpol (fun _ => a) (fun _ => ha)
    refine ⟨P, hP_pp, ?_, ?_⟩
    · intro a ha
      rcases ha with ⟨h01, h12⟩ | ⟨h02, h21⟩
      · have h1in : ![t₁ c.head, t₁ y₁, t₁ y₂] ∈ P := by
          refine ⟨t₁, ht₁R, rfl, rfl, rfl, ht₁_eq.le, (ht₁_ge y₂ hy₂ hy₁₂.symm).le,
            fun y' hy' => ?_, fun z hz => (ht₁_ne z hz).symm, ht₁_gt⟩
          obtain ⟨hy'm, hy'ne⟩ := List.mem_filter.mp hy'
          exact ht₁_ge y' hy'm (of_decide_eq_true hy'ne).1
        have hlt12 : t₁ c.head < t₁ y₂ := ht₁_ge y₂ hy₂ hy₁₂.symm
        have hprof : SameOrderProfile ![t₁ c.head, t₁ y₁, t₁ y₂] a :=
          sameOrderProfile_fin3 _ _
            (iff_of_true ht₁_eq.le (by linarith)) (iff_of_true ht₁_eq.ge (by linarith))
            (iff_of_true hlt12.le (by linarith)) (iff_of_false hlt12.not_ge (by linarith))
            (iff_of_true (by change t₁ y₁ ≤ t₁ y₂; linarith) (by linarith))
            (iff_of_false (by change ¬(t₁ y₂ ≤ t₁ y₁); linarith) (by linarith))
        exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp) hprof h1in
      · have h2in : ![t₂ c.head, t₂ y₁, t₂ y₂] ∈ P := by
          refine ⟨t₂, ht₂R, rfl, rfl, rfl, (ht₂_ge y₁ hy₁ hy₁₂).le, ht₂_eq.le,
            fun y' hy' => ?_, fun z hz => (ht₂_ne z hz).symm, ht₂_gt⟩
          obtain ⟨hy'm, hy'ne⟩ := List.mem_filter.mp hy'
          exact ht₂_ge y' hy'm (of_decide_eq_true hy'ne).2
        have hlt21 : t₂ c.head < t₂ y₁ := ht₂_ge y₁ hy₁ hy₁₂
        have hprof : SameOrderProfile ![t₂ c.head, t₂ y₁, t₂ y₂] a :=
          sameOrderProfile_fin3 _ _
            (iff_of_true hlt21.le (by linarith)) (iff_of_false hlt21.not_ge (by linarith))
            (iff_of_true ht₂_eq.le (by linarith)) (iff_of_true ht₂_eq.ge (by linarith))
            (iff_of_false (by change ¬(t₂ y₁ ≤ t₂ y₂); linarith) (by linarith))
            (iff_of_true (by change t₂ y₂ ≤ t₂ y₁; linarith) (by linarith))
        exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp) hprof h2in
    · rintro a ⟨z, hzR, hzx, hzy1, hzy2, h01, h02, hge, hne, hgt⟩
      dsimp only [Sum.elim_inl, Sum.elim_inr] at hzx hzy1 hzy2 h01 h02 hge hne hgt
      have hcz : c.Eval z := hcR z hzR
      rcases hcz with ⟨y', hy', hle⟩ | ⟨u, hu, hneq⟩ | ⟨u, hu, hlt⟩
      · by_cases h1 : y' = y₁
        · subst h1; exact Or.inl ⟨le_antisymm h01 (by linarith), h02⟩
        · by_cases h2 : y' = y₂
          · subst h2; exact Or.inr ⟨le_antisymm h02 (by linarith), h01⟩
          · exfalso
            have hy'r : y' ∈ geRest := List.mem_filter.mpr ⟨hy', decide_eq_true ⟨h1, h2⟩⟩
            linarith [hge y' hy'r, hzx]
      · exact False.elim (hneq (hzx.trans (hne u hu).symm))
      · linarith [hgt u hu, hzx]
  obtain ⟨P, hP_pp, hT3_sub, hP_sub⟩ := hP_ex
  by_cases h000 : (![0, 0, 0] : Fin 3 → ℚ) ∈ P
  · -- `P = relMinEq`.
    have hP_eq_min : P = relMinEq := by
      refine Set.Subset.antisymm hP_sub fun a ha => ?_
      have hP_temp : IsTemporalRelation P := by
        rw [isTemporalRelation_iff_orderInvariant]
        intro u v huv hu
        obtain ⟨α, hα⟩ := (sameOrderProfile_iff_exists_orderIso u v).mp huv
        rw [← hα]
        exact (hP_pp.isPolymorphism le_rfl (orderIso_mem_pol α)) (fun _ => u) (fun _ => hu)
      rcases ha with ⟨h01, h02⟩ | ⟨h02, h01⟩
      · rcases eq_or_lt_of_le h02 with heq | hlt
        · have hprof : SameOrderProfile ![0, 0, 0] a :=
            sameOrderProfile_fin3 _ _
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
          exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp) hprof h000
        · exact hT3_sub (Or.inl ⟨h01, h01 ▸ hlt⟩)
      · rcases eq_or_lt_of_le h01 with heq | hlt
        · have hprof : SameOrderProfile ![0, 0, 0] a :=
            sameOrderProfile_fin3 _ _
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
              (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
          exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp) hprof h000
        · exact hT3_sub (Or.inr ⟨h02, h02 ▸ hlt⟩)
    have hmin_pp : IsPPDefinable L ℚ relMinEq := hP_eq_min ▸ hP_pp
    -- Step 2: from `¬opMin`, find `R` and `a, b ∈ R` with `opMin(a, b) ∉ R` violating `c`.
    have hnot_all : ¬∀ {k : ℕ} (r : L.Relations k),
        IsPolymorphism opMin {x : Fin k → ℚ | Structure.RelMap r x} :=
      fun h => hmin ((isStructurePolymorphism_iff_forall_rel (L := L)).mpr h)
    push Not at hnot_all
    obtain ⟨k, r, hnr⟩ := hnot_all
    let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
    have hk_ne : k ≠ 0 := by
      rintro rfl; apply hnr; intro rows hrows
      have heq : (fun i : Fin 0 => opMin (fun j => rows j i)) = rows 0 :=
        funext fun i => Fin.elim0 i
      exact heq ▸ hrows 0
    let _ : NeZero k := ⟨hk_ne⟩
    have hR_temp : IsTemporalRelation R := hexp.1.definable_rel r
    have hR_pp : IsPolymorphism opPp R := (isStructurePolymorphism_iff_forall_rel.mp hpp) r
    obtain ⟨cs, hcs⟩ := (isPolymorphism_opPp_iff_ppClauses R).mp ⟨hR_temp, hR_pp⟩
    unfold IsPolymorphism at hnr; push Not at hnr
    obtain ⟨rows, hrows, hnm⟩ := hnr
    have hex_c : ∃ c ∈ cs, ¬c.Eval (fun i => opMin (fun j => rows j i)) := by
      by_contra hall; push Not at hall
      change (fun i => opMin (fun j => rows j i)) ∉ R at hnm
      rw [hcs] at hnm; exact hnm hall
    obtain ⟨c, hc_mem, hnc⟩ := hex_c
    have hcR : ∀ t ∈ R, c.Eval t := fun t ht => by rw [hcs] at ht; exact ht c hc_mem
    -- WLOG `rows 0 c.head ≤ rows 1 c.head`; shift by `-min (rows 0 c.head) (rows 1 c.head)`.
    have hpair : ∃ a b : Fin k → ℚ, a ∈ R ∧ b ∈ R ∧ a c.head = 0 ∧ 0 ≤ b c.head ∧
        (∀ y ∈ c.geVars, 0 < a y ∧ 0 < b y) ∧
        (∀ z ∈ c.neVars, min (a z) (b z) = 0) := by
      let r0 := rows 0; let r1 := rows 1
      have hge_m : ∀ y ∈ c.geVars, min (r0 c.head) (r1 c.head) < min (r0 y) (r1 y) := fun y hy =>
        lt_of_not_ge fun hle => hnc (Or.inl ⟨y, hy, hle⟩)
      have hne_m : ∀ z ∈ c.neVars, min (r0 c.head) (r1 c.head) = min (r0 z) (r1 z) := fun z hz =>
        not_ne_iff.mp fun hne => hnc (Or.inr ⟨z, hz, hne⟩)
      let m0 := min (r0 c.head) (r1 c.head)
      let α : ℚ ≃o ℚ := OrderIso.addRight (-m0)
      rcases le_total (r0 c.head) (r1 c.head) with hle | hle
      · refine ⟨α ∘ r0, α ∘ r1, hR_temp.map_orderIso α (hrows 0), hR_temp.map_orderIso α (hrows 1),
          by change r0 c.head + (-m0) = 0; simp [m0, min_eq_left hle],
          by change 0 ≤ r1 c.head + (-m0); simp [m0, min_eq_left hle]; linarith,
          fun y hy => ⟨by change 0 < r0 y + (-m0); linarith [hge_m y hy, min_le_left (r0 y) (r1 y)],
            by change 0 < r1 y + (-m0); linarith [hge_m y hy, min_le_right (r0 y) (r1 y)]⟩,
          fun z hz => by
            have := hne_m z hz
            change min (r0 z + (-m0)) (r1 z + (-m0)) = 0
            rw [min_add_add_right]; linarith⟩
      · refine ⟨α ∘ r1, α ∘ r0, hR_temp.map_orderIso α (hrows 1), hR_temp.map_orderIso α (hrows 0),
          by change r1 c.head + (-m0) = 0; simp [m0, min_eq_right hle],
          by change 0 ≤ r0 c.head + (-m0); simp [m0, min_eq_right hle]; linarith,
          fun y hy => ⟨
            by change 0 < r1 y + (-m0); linarith [hge_m y hy, min_le_right (r0 y) (r1 y)],
            by change 0 < r0 y + (-m0); linarith [hge_m y hy, min_le_left (r0 y) (r1 y)]⟩,
          fun z hz => by
            have := hne_m z hz
            change min (r1 z + (-m0)) (r0 z + (-m0)) = 0
            rw [min_comm, min_add_add_right]; linarith⟩
    obtain ⟨a, b, haR, hbR, hax, hbx, hge_pos, hne_min0⟩ := hpair
    have hab_ge0 : ∀ z ∈ c.neVars, 0 ≤ a z ∧ 0 ≤ b z := fun z hz =>
      ⟨(hne_min0 z hz) ▸ min_le_left _ _, (hne_min0 z hz) ▸ min_le_right _ _⟩
    let v0 : ℚ := opPp ![0, 0]
    let v2 : ℚ := opPp ![1, 0]
    have hv02 : v0 < v2 := (opPp_lt_iff _ _).mpr (Or.inl ⟨le_rfl, zero_lt_one⟩)
    have hopPp_0 : ∀ y : ℚ, opPp ![0, y] = v0 := fun y =>
      le_antisymm ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
        ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
    have hopPp_p0 : ∀ x : ℚ, 0 < x → opPp ![x, 0] = v2 := fun x hx =>
      le_antisymm ((opPp_le_iff _ _).mpr (Or.inr ⟨hx, zero_lt_one, le_rfl⟩))
        ((opPp_le_iff _ _).mpr (Or.inr ⟨zero_lt_one, hx, le_rfl⟩))
    have hopPp_pp : ∀ x y : ℚ, 0 < x → 0 < y → v2 < opPp ![x, y] := fun x y hx hy =>
      (opPp_lt_iff _ _).mpr (Or.inr ⟨zero_lt_one, hx, hy⟩)
    rcases eq_or_lt_of_le hbx with hbx0 | hbx_pos
    · -- Case A: `a x = 0 = b x`; use `c₁ = opPp ![a, b]` and `c₂ = opPp ![b, a]`.
      let Z0 := c.neVars.filter fun z => decide (a z = 0 ∧ b z = 0)
      let Z1 := c.neVars.filter fun z => decide (0 < a z ∧ b z = 0)
      let Z2 := c.neVars.filter fun z => decide (a z = 0 ∧ 0 < b z)
      let BodyS : Set ((Fin 3 ⊕ Fin k) → ℚ) :=
        {w | w ∘ Sum.inr ∈ R ∧ w (.inr c.head) = w (.inl 0) ∧
          (∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)) ∧
          (∀ z ∈ Z0, w (.inr z) = w (.inl 0)) ∧
          (∀ z ∈ Z1, w (.inr z) = w (.inl 1)) ∧
          (∀ z ∈ Z2, w (.inr z) = w (.inl 2))}
      have hBodyS_pp : IsPPDefinable L ℚ BodyS := by
        have h1 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w ∘ Sum.inr ∈ R} :=
          IsPPDefinable.rel r Sum.inr
        have h2 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ | w (.inr c.head) = w (.inl 0)} :=
          IsPPDefinable.varEq _ _
        have h3 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
            ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} := by
          have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} =
              ⋂ idx : Fin c.geVars.length, {w | w (.inl 0) < w (.inr (c.geVars.get idx))} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            isPPDefinable_bin_on (V := Fin 3 ⊕ Fin k) hlt_pp (.inl 0) (.inr (c.geVars.get idx))
        have h4 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
            ∀ z ∈ Z0, w (.inr z) = w (.inl 0)} := by
          have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ z ∈ Z0, w (.inr z) = w (.inl 0)} =
              ⋂ idx : Fin Z0.length, {w | w (.inr (Z0.get idx)) = w (.inl 0)} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            IsPPDefinable.varEq (Sum.inr (Z0.get idx)) (Sum.inl (0 : Fin 3))
        have h5 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
            ∀ z ∈ Z1, w (.inr z) = w (.inl 1)} := by
          have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ z ∈ Z1, w (.inr z) = w (.inl 1)} =
              ⋂ idx : Fin Z1.length, {w | w (.inr (Z1.get idx)) = w (.inl 1)} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            IsPPDefinable.varEq (Sum.inr (Z1.get idx)) (Sum.inl (1 : Fin 3))
        have h6 : IsPPDefinable L ℚ {w : (Fin 3 ⊕ Fin k) → ℚ |
            ∀ z ∈ Z2, w (.inr z) = w (.inl 2)} := by
          have heq : {w : (Fin 3 ⊕ Fin k) → ℚ | ∀ z ∈ Z2, w (.inr z) = w (.inl 2)} =
              ⋂ idx : Fin Z2.length, {w | w (.inr (Z2.get idx)) = w (.inl 2)} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            IsPPDefinable.varEq (Sum.inr (Z2.get idx)) (Sum.inl (2 : Fin 3))
        have hEq : BodyS = {w | w ∘ Sum.inr ∈ R} ∩ ({w | w (.inr c.head) = w (.inl 0)} ∩
            ({w | ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} ∩
            ({w | ∀ z ∈ Z0, w (.inr z) = w (.inl 0)} ∩
            ({w | ∀ z ∈ Z1, w (.inr z) = w (.inl 1)} ∩
            {w | ∀ z ∈ Z2, w (.inr z) = w (.inl 2)})))) := by
          ext w; simp only [BodyS, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hEq]; exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
      let S : Set (Fin 3 → ℚ) := {u | ∃ z : Fin k → ℚ, Sum.elim u z ∈ BodyS}
      have hS_pp : IsPPDefinable L ℚ S := hBodyS_pp.exists_fin
      have hS_temp : IsTemporalRelation S := by
        rw [isTemporalRelation_iff_orderInvariant]
        intro u v huv hu
        obtain ⟨α, hα⟩ := (sameOrderProfile_iff_exists_orderIso u v).mp huv
        rw [← hα]
        exact (hS_pp.isPolymorphism le_rfl (orderIso_mem_pol α)) (fun _ => u) (fun _ => hu)
      let c₁ : Fin k → ℚ := fun i => opPp ![a i, b i]
      let c₂ : Fin k → ℚ := fun i => opPp ![b i, a i]
      have hc₁R : c₁ ∈ R := by
        have h := hR_pp ![a, b] (fun j => by fin_cases j <;> assumption)
        have heq : c₁ = fun i => opPp (fun j => ![a, b] j i) := funext fun i =>
          congrArg opPp (fin2_fun_eq_vec (fun j => ![a, b] j i)).symm
        exact heq ▸ h
      have hc₂R : c₂ ∈ R := by
        have h := hR_pp ![b, a] (fun j => by fin_cases j <;> assumption)
        have heq : c₂ = fun i => opPp (fun j => ![b, a] j i) := funext fun i =>
          congrArg opPp (fin2_fun_eq_vec (fun j => ![b, a] j i)).symm
        exact heq ▸ h
      have h020 : ![v0, v2, v0] ∈ S := by
        refine ⟨c₁, hc₁R, by dsimp [c₁]; rw [hax, hopPp_0], fun y hy => ?_, fun z hz => ?_,
          fun z hz => ?_, fun z hz => ?_⟩
        · exact hv02.trans (hopPp_pp _ _ (hge_pos y hy).1 (hge_pos y hy).2)
        · obtain ⟨_, h0⟩ := List.mem_filter.mp hz
          obtain ⟨ha0, _⟩ := of_decide_eq_true h0
          dsimp [c₁]; rw [ha0, hopPp_0]
        · obtain ⟨_, h1⟩ := List.mem_filter.mp hz
          obtain ⟨hap, hb0⟩ := of_decide_eq_true h1
          dsimp [c₁]; rw [hb0, hopPp_p0 _ hap]
        · obtain ⟨_, h2⟩ := List.mem_filter.mp hz
          obtain ⟨ha0, _⟩ := of_decide_eq_true h2
          dsimp [c₁]; rw [ha0, hopPp_0]
      have h002 : ![v0, v0, v2] ∈ S := by
        refine ⟨c₂, hc₂R, by dsimp [c₂]; rw [hbx0.symm, hopPp_0], fun y hy => ?_, fun z hz => ?_,
          fun z hz => ?_, fun z hz => ?_⟩
        · exact hv02.trans (hopPp_pp _ _ (hge_pos y hy).2 (hge_pos y hy).1)
        · obtain ⟨_, h0⟩ := List.mem_filter.mp hz
          obtain ⟨_, hb0⟩ := of_decide_eq_true h0
          dsimp [c₂]; rw [hb0, hopPp_0]
        · obtain ⟨_, h1⟩ := List.mem_filter.mp hz
          obtain ⟨_, hb0⟩ := of_decide_eq_true h1
          dsimp [c₂]; rw [hb0, hopPp_0]
        · obtain ⟨_, h2⟩ := List.mem_filter.mp hz
          obtain ⟨ha0, hbp⟩ := of_decide_eq_true h2
          dsimp [c₂]; rw [ha0, hopPp_p0 _ hbp]
      have heq_T3 : relT3 = S ∩ relMinEq := by
        ext u; simp only [Set.mem_inter_iff]
        constructor
        · rintro (⟨h01, h12⟩ | ⟨h02, h21⟩)
          · refine ⟨((isTemporalRelation_iff_orderInvariant S).mp hS_temp)
              (sameOrderProfile_fin3 ![v0, v0, v2] u
                (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
                (iff_of_true hv02.le (by linarith)) (iff_of_false hv02.not_ge (by linarith))
                (iff_of_true hv02.le (by linarith)) (iff_of_false hv02.not_ge (by linarith))) h002,
              Or.inl ⟨h01, h01 ▸ h12.le⟩⟩
          · refine ⟨((isTemporalRelation_iff_orderInvariant S).mp hS_temp)
              (sameOrderProfile_fin3 ![v0, v2, v0] u
                (iff_of_true hv02.le (by linarith)) (iff_of_false hv02.not_ge (by linarith))
                (iff_of_true le_rfl (by linarith)) (iff_of_true le_rfl (by linarith))
                (iff_of_false hv02.not_ge (by linarith)) (iff_of_true hv02.le (by linarith))) h020,
              Or.inr ⟨h02, h02 ▸ h21.le⟩⟩
        · rintro ⟨⟨z, hzR, hzx, hge, h0, h1, h2⟩, hmin⟩
          dsimp only [Sum.elim_inl, Sum.elim_inr] at hzx hge h0 h1 h2
          have hnot_all_eq : ¬(u 0 = u 1 ∧ u 0 = u 2) := by
            rintro ⟨hu01, hu02⟩
            rcases hcR z hzR with ⟨y, hy, hle⟩ | ⟨v, hv, hne⟩
            · linarith [hge y hy, hzx]
            · apply hne; rw [hzx]
              have hge0 := hab_ge0 v hv
              rcases eq_or_lt_of_le hge0.1 with ha0 | hap <;>
                rcases eq_or_lt_of_le hge0.2 with hb0 | hbp
              · exact (h0 v (List.mem_filter.mpr
                  ⟨hv, decide_eq_true ⟨ha0.symm, hb0.symm⟩⟩)).symm
              · exact (hu02.trans (h2 v (List.mem_filter.mpr
                  ⟨hv, decide_eq_true ⟨ha0.symm, hbp⟩⟩)).symm)
              · exact (hu01.trans (h1 v (List.mem_filter.mpr
                  ⟨hv, decide_eq_true ⟨hap, hb0.symm⟩⟩)).symm)
              · exfalso; have := lt_min hap hbp; linarith [hne_min0 v hv]
          rcases hmin with ⟨heq, hle⟩ | ⟨heq, hle⟩
          · exact Or.inl ⟨heq, heq ▸ lt_of_le_of_ne hle fun h => hnot_all_eq ⟨heq, h⟩⟩
          · exact Or.inr ⟨heq, heq ▸ lt_of_le_of_ne hle fun h => hnot_all_eq ⟨h, heq⟩⟩
      rw [heq_T3]; exact hS_pp.inter hmin_pp
    · -- Case B: `a x = 0 < b x`; pp-define `relNe`, then intersect with `relMinEq`.
      let Za0bp := c.neVars.filter fun z => decide (a z = 0 ∧ 0 < b z)
      let Zboth0 := c.neVars.filter fun z => decide (a z = 0 ∧ b z = 0)
      let Zap := c.neVars.filter fun z => decide (0 < a z)
      let BodyQ : Set ((Fin 2 ⊕ Fin k) → ℚ) :=
        {w | w ∘ Sum.inr ∈ R ∧ w (.inr c.head) = w (.inl 0) ∧
          (∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)) ∧
          (∀ z ∈ Za0bp, w (.inr z) = w (.inl 0)) ∧
          (∀ z ∈ Zboth0, ![w (.inr z), w (.inl 0), w (.inl 1)] ∈ relMinEq) ∧
          (∀ z ∈ Zap, w (.inr z) = w (.inl 1))}
      have hBodyQ_pp : IsPPDefinable L ℚ BodyQ := by
        have h1 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ | w ∘ Sum.inr ∈ R} :=
          IsPPDefinable.rel r Sum.inr
        have h2 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ | w (.inr c.head) = w (.inl 0)} :=
          IsPPDefinable.varEq _ _
        have h3 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ |
            ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} := by
          have heq : {w : (Fin 2 ⊕ Fin k) → ℚ | ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} =
              ⋂ idx : Fin c.geVars.length, {w | w (.inl 0) < w (.inr (c.geVars.get idx))} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            isPPDefinable_bin_on (V := Fin 2 ⊕ Fin k) hlt_pp (.inl 0) (.inr (c.geVars.get idx))
        have h4 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ |
            ∀ z ∈ Za0bp, w (.inr z) = w (.inl 0)} := by
          have heq : {w : (Fin 2 ⊕ Fin k) → ℚ | ∀ z ∈ Za0bp, w (.inr z) = w (.inl 0)} =
              ⋂ idx : Fin Za0bp.length, {w | w (.inr (Za0bp.get idx)) = w (.inl 0)} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            IsPPDefinable.varEq (Sum.inr (Za0bp.get idx)) (Sum.inl (0 : Fin 2))
        have h5 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ |
            ∀ z ∈ Zboth0, ![w (.inr z), w (.inl 0), w (.inl 1)] ∈ relMinEq} := by
          have heq : {w : (Fin 2 ⊕ Fin k) → ℚ |
              ∀ z ∈ Zboth0, ![w (.inr z), w (.inl 0), w (.inl 1)] ∈ relMinEq} =
              ⋂ idx : Fin Zboth0.length,
                {w | ![w (.inr (Zboth0.get idx)), w (.inl 0), w (.inl 1)] ∈ relMinEq} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            isPPDefinable_tern_on (V := Fin 2 ⊕ Fin k) hmin_pp
              (.inr (Zboth0.get idx)) (.inl 0) (.inl 1)
        have h6 : IsPPDefinable L ℚ {w : (Fin 2 ⊕ Fin k) → ℚ |
            ∀ z ∈ Zap, w (.inr z) = w (.inl 1)} := by
          have heq : {w : (Fin 2 ⊕ Fin k) → ℚ | ∀ z ∈ Zap, w (.inr z) = w (.inl 1)} =
              ⋂ idx : Fin Zap.length, {w | w (.inr (Zap.get idx)) = w (.inl 1)} := by
            ext w; simp [List.mem_iff_get]
          rw [heq]; exact isPPDefinable_iInter_fin _ fun idx =>
            IsPPDefinable.varEq (Sum.inr (Zap.get idx)) (Sum.inl (1 : Fin 2))
        have hEq : BodyQ = {w | w ∘ Sum.inr ∈ R} ∩ ({w | w (.inr c.head) = w (.inl 0)} ∩
            ({w | ∀ y ∈ c.geVars, w (.inl 0) < w (.inr y)} ∩
            ({w | ∀ z ∈ Za0bp, w (.inr z) = w (.inl 0)} ∩
            ({w | ∀ z ∈ Zboth0, ![w (.inr z), w (.inl 0), w (.inl 1)] ∈ relMinEq} ∩
            {w | ∀ z ∈ Zap, w (.inr z) = w (.inl 1)})))) := by
          ext w; simp only [BodyQ, Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hEq]; exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
      let Q : Set (Fin 2 → ℚ) := {u | ∃ z : Fin k → ℚ, Sum.elim u z ∈ BodyQ}
      have hQ_pp : IsPPDefinable L ℚ Q := hBodyQ_pp.exists_fin
      have hQ_temp : IsTemporalRelation Q := by
        rw [isTemporalRelation_iff_orderInvariant]
        intro u v huv hu
        obtain ⟨α, hα⟩ := (sameOrderProfile_iff_exists_orderIso u v).mp huv
        rw [← hα]
        exact (hQ_pp.isPolymorphism le_rfl (orderIso_mem_pol α)) (fun _ => u) (fun _ => hu)
      let c₁ : Fin k → ℚ := fun i => opPp ![a i, b i]
      let c₂ : Fin k → ℚ := fun i => opPp ![b i, a i]
      have hc₁R : c₁ ∈ R := by
        have h := hR_pp ![a, b] (fun j => by fin_cases j <;> assumption)
        have heq : c₁ = fun i => opPp (fun j => ![a, b] j i) := funext fun i =>
          congrArg opPp (fin2_fun_eq_vec (fun j => ![a, b] j i)).symm
        exact heq ▸ h
      have hc₂R : c₂ ∈ R := by
        have h := hR_pp ![b, a] (fun j => by fin_cases j <;> assumption)
        have heq : c₂ = fun i => opPp (fun j => ![b, a] j i) := funext fun i =>
          congrArg opPp (fin2_fun_eq_vec (fun j => ![b, a] j i)).symm
        exact heq ▸ h
      have h02 : ![v0, v2] ∈ Q := by
        refine ⟨c₁, hc₁R, by dsimp [c₁]; rw [hax, hopPp_0], fun y hy => ?_, fun z hz => ?_,
          fun z hz => ?_, fun z hz => ?_⟩
        · exact hv02.trans (hopPp_pp _ _ (hge_pos y hy).1 (hge_pos y hy).2)
        · obtain ⟨_, h⟩ := List.mem_filter.mp hz; obtain ⟨ha0, _⟩ := of_decide_eq_true h
          dsimp [c₁]; rw [ha0, hopPp_0]
        · obtain ⟨_, h⟩ := List.mem_filter.mp hz; obtain ⟨ha0, _⟩ := of_decide_eq_true h
          left; dsimp [c₁]; rw [ha0, hopPp_0]; exact ⟨rfl, hv02.le⟩
        · obtain ⟨hz_mem, h⟩ := List.mem_filter.mp hz; have hap := of_decide_eq_true h
          have hb0 : b z = 0 := by
            have := hne_min0 z hz_mem; have hge := (hab_ge0 z hz_mem).2
            rcases eq_or_lt_of_le hge with hb | hbp
            · exact hb.symm
            · linarith [lt_min hap hbp]
          dsimp [c₁]; rw [hb0, hopPp_p0 _ hap]
      have h20 : ![v2, v0] ∈ Q := by
        refine ⟨c₂, hc₂R, by dsimp [c₂]; rw [hax, hopPp_p0 _ hbx_pos], fun y hy => ?_,
          fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
        · exact hopPp_pp _ _ (hge_pos y hy).2 (hge_pos y hy).1
        · obtain ⟨_, h⟩ := List.mem_filter.mp hz; obtain ⟨ha0, hbp⟩ := of_decide_eq_true h
          dsimp [c₂]; rw [ha0, hopPp_p0 _ hbp]
        · obtain ⟨_, h⟩ := List.mem_filter.mp hz; obtain ⟨_, hb0⟩ := of_decide_eq_true h
          right; dsimp [c₂]; rw [hb0, hopPp_0]; exact ⟨rfl, hv02.le⟩
        · obtain ⟨hz_mem, h⟩ := List.mem_filter.mp hz; have hap := of_decide_eq_true h
          have hb0 : b z = 0 := by
            have := hne_min0 z hz_mem; have hge := (hab_ge0 z hz_mem).2
            rcases eq_or_lt_of_le hge with hb | hbp
            · exact hb.symm
            · linarith [lt_min hap hbp]
          dsimp [c₂]; rw [hb0, hopPp_0]
      have hQ_eq_ne : Q = relNe := by
        ext u
        constructor
        · rintro ⟨z, hzR, hzx, hge, ha0bp, hboth0, hap⟩ heq
          dsimp only [Sum.elim_inl, Sum.elim_inr] at hzx hge ha0bp hboth0 hap
          rcases hcR z hzR with ⟨y, hy, hle⟩ | ⟨v, hv, hne⟩
          · linarith [hge y hy, hzx]
          · apply hne; rw [hzx]
            have hge0 := hab_ge0 v hv
            rcases eq_or_lt_of_le hge0.1 with ha0 | hap'
            · rcases eq_or_lt_of_le hge0.2 with hb0 | hbp'
              · have hm := hboth0 v (List.mem_filter.mpr
                  ⟨hv, decide_eq_true ⟨ha0.symm, hb0.symm⟩⟩)
                rcases hm with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h1.symm
                · exact (heq.trans h1.symm)
              · exact (ha0bp v (List.mem_filter.mpr
                  ⟨hv, decide_eq_true ⟨ha0.symm, hbp'⟩⟩)).symm
            · exact heq.trans (hap v (List.mem_filter.mpr ⟨hv, decide_eq_true hap'⟩)).symm
        · intro hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ((isTemporalRelation_iff_orderInvariant Q).mp hQ_temp)
              (sameOrderProfile_fin2 ![v0, v2] u
                (iff_of_true hv02.le hlt.le) (iff_of_false hv02.not_ge hlt.not_ge)) h02
          · exact ((isTemporalRelation_iff_orderInvariant Q).mp hQ_temp)
              (sameOrderProfile_fin2 ![v2, v0] u
                (iff_of_false hv02.not_ge hgt.not_ge) (iff_of_true hv02.le hgt.le)) h20
      have hne_pp : IsPPDefinable L ℚ relNe := hQ_eq_ne ▸ hQ_pp
      have heq_T3 : relT3 = relMinEq ∩ {x : Fin 3 → ℚ | ![x 1, x 2] ∈ relNe} := by
        ext x; simp only [mem_relT3_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, relMinEq,
          mem_relNe_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro (⟨h01, h12⟩ | ⟨h02, h21⟩)
          · exact ⟨Or.inl ⟨h01, h01 ▸ h12.le⟩, h12.ne⟩
          · exact ⟨Or.inr ⟨h02, h02 ▸ h21.le⟩, h21.ne'⟩
        · rintro ⟨⟨h01, h02⟩ | ⟨h02, h01⟩, hne12⟩
          · exact Or.inl ⟨h01, lt_of_le_of_ne (h01 ▸ h02) hne12⟩
          · exact Or.inr ⟨h02, lt_of_le_of_ne (h02 ▸ h01) hne12.symm⟩
      rw [heq_T3]; exact hmin_pp.inter (isPPDefinable_bin_on hne_pp 1 2)
  · -- `(0, 0, 0) ∉ P`, so `P = relT3` directly.
    have hP_eq_T3 : P = relT3 := by
      refine Set.Subset.antisymm (fun a ha => ?_) hT3_sub
      have hP_temp : IsTemporalRelation P := by
        rw [isTemporalRelation_iff_orderInvariant]
        intro u v huv hu
        obtain ⟨α, hα⟩ := (sameOrderProfile_iff_exists_orderIso u v).mp huv
        rw [← hα]
        exact (hP_pp.isPolymorphism le_rfl (orderIso_mem_pol α)) (fun _ => u) (fun _ => hu)
      rcases hP_sub ha with ⟨h01, h02⟩ | ⟨h02, h01⟩
      · rcases eq_or_lt_of_le h02 with heq | hlt
        · exfalso; apply h000
          exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp)
            (sameOrderProfile_fin3 a ![0, 0, 0]
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)) ha
        · exact Or.inl ⟨h01, h01 ▸ hlt⟩
      · rcases eq_or_lt_of_le h01 with heq | hlt
        · exfalso; apply h000
          exact ((isTemporalRelation_iff_orderInvariant P).mp hP_temp)
            (sameOrderProfile_fin3 a ![0, 0, 0]
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)
              (iff_of_true (by linarith) le_rfl) (iff_of_true (by linarith) le_rfl)) ha
        · exact Or.inr ⟨h02, h02 ▸ hlt⟩
    exact hP_eq_T3 ▸ hP_pp

end PpDichotomy

end PaperLib.Temporal
