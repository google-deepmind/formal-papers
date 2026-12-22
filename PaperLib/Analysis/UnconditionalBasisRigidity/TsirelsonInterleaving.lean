module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonModified

import Mathlib.Data.Nat.Log

/-!
# Tsirelson Pullbacks, Dilation, Interleaving, and Casazza–Odell Equivalence

Establishes the combinatorial block inequalities built on `TsirelsonModified`:
- Left-Shift Monotonicity (`tENorm_left_shift_le`),
- Universal Pullback (`universal_pullback_hasBlocks`, `tENorm_universal_pullback_le`),
- Dilation Bound (`dilation_hasBlocks`, `tENorm_dilation_le`, `tENorm_dilation_two_le`),
- Singleton Insertion (`HasBlocks.insert_singleton`, `HasBlocks.insert_singletons`),
- Interleaving Bound (`interleaving_hasBlocks`: `r` disjoint `KPlusD` blocks have
  `HasBlocks (8 * r)`),
- Casazza–Odell Equivalence (`mPlus_hasBlocks_six`, `modENorm_le_six_mul_tENorm`).
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-! ### Part 1: Left-Shift Monotonicity, Universal Pullback, and Dilation -/

/-- **Left-Shift Monotonicity**: pushing coordinates to the left along a strictly increasing map
`φ` with `1 ≤ φ n ≤ n` never increases `tENorm`. -/
theorem tENorm_left_shift_le {A : Finset ℕ} (hA : ∀ n ∈ A, 1 ≤ n)
    {φ : ℕ → ℕ} (hφ_mono : ∀ a ∈ A, ∀ b ∈ A, a < b → φ a < φ b)
    (hφ_pos : ∀ n ∈ A, 1 ≤ φ n) (hφ_le : ∀ n ∈ A, φ n ≤ n)
    {x : ℕ → ℝ} (hx : ∀ n ∈ A, 0 ≤ x n) :
    tENorm (fun m ↦ ∑ n ∈ A, if m = φ n then x n else 0) ≤ tENorm (Tsirelson.restrict A x) := by
  classical
  let y : ℕ → ℝ := fun m ↦ ∑ n ∈ A, if m = φ n then x n else 0
  have hy0 : y 0 = 0 := Finset.sum_eq_zero fun n hn ↦ by
    have := hφ_pos n hn; split_ifs <;> [omega; rfl]
  have hy_nonneg : ∀ m, 0 ≤ y m := fun m ↦
    Finset.sum_nonneg fun n hn ↦ by split_ifs <;> [exact hx n hn; exact le_rfl]
  rw [tENorm_eq_iSup_kPlus hy0 hy_nonneg]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  have hinj : Set.InjOn φ A := fun a ha b hb hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hφ_mono a ha b hb h).ne
    · rfl
    · exact absurd hab.symm (hφ_mono b hb a ha h).ne
  have hpull : ∀ {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ}, KPlusD d f S →
      (A.filter fun n ↦ φ n ∈ S).Nonempty →
      KPlusD d (fun n ↦ if n ∈ A then f (φ n) else 0) (A.filter fun n ↦ φ n ∈ S) := by
    intro d f S hfd
    induction hfd with
    | single d p hp =>
      intro hne
      obtain ⟨n₀, hn₀⟩ := hne
      have hn₀A : n₀ ∈ A := (Finset.mem_filter.1 hn₀).1
      have hφn₀ : φ n₀ = p := Finset.mem_singleton.1 (Finset.mem_filter.1 hn₀).2
      have hEqS : A.filter (fun n ↦ φ n ∈ ({p} : Finset ℕ)) = {n₀} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hnA, hφn⟩ ↦ hinj hnA hn₀A (hφn.trans hφn₀.symm),
          fun h ↦ h ▸ ⟨hn₀A, hφn₀⟩⟩
      have hEqF : (fun n ↦ if n ∈ A then (if φ n = p then (1 : ℝ) else 0) else 0) =
          fun n ↦ if n = n₀ then 1 else 0 := by
        ext n
        by_cases h3 : n = n₀
        · subst h3; simp [hn₀A, hφn₀]
        · by_cases h1 : n ∈ A
          · by_cases h2 : φ n = p
            · exact absurd (hinj h1 hn₀A (h2.trans hφn₀.symm)) h3
            · simp [h1, h2, h3]
          · simp [h1, h3]
      rw [hEqS, hEqF]; exact KPlusD.single d n₀ (hA n₀ hn₀A)
    | @avg d k f S hS hfm ih =>
      intro hne
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦ (A.filter fun n ↦ φ n ∈ S i).Nonempty
      have hIne : I.Nonempty := by
        obtain ⟨n, hn⟩ := hne
        obtain ⟨hnA, hφn⟩ := Finset.mem_filter.1 hn
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hφn
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨n, Finset.mem_filter.2 ⟨hnA, hi⟩⟩⟩⟩
      let k' := I.card
      let e : Fin k' ↪o Fin k := I.orderEmbOfFin rfl
      let T' : Fin k' → Finset ℕ := fun j ↦ A.filter fun n ↦ φ n ∈ S (e j)
      let g' : Fin k' → ℕ → ℝ := fun j n ↦ if n ∈ A then f (e j) (φ n) else 0
      have hk'le : k' ≤ k := by simpa [k'] using Finset.card_le_univ I
      have hT'adm : IsAdmissible T' :=
        (isAdmissible_iff T').2 ⟨Finset.Nonempty.card_pos hIne,
          fun j ↦ (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2,
          fun j n hn ↦ hk'le.trans ((hS.le_of_mem (e j) (Finset.mem_filter.1 hn).2).trans
            (hφ_le n (Finset.mem_filter.1 hn).1)),
          fun hij a ha b hb ↦ by
            have hlt := hS.lt_of_lt (e.strictMono hij) (Finset.mem_filter.1 ha).2
              (Finset.mem_filter.1 hb).2
            by_contra hnot
            rcases eq_or_lt_of_le (not_lt.1 hnot) with rfl | hgt
            · exact hlt.ne rfl
            · exact hlt.not_gt (hφ_mono b (Finset.mem_filter.1 hb).1 a
                (Finset.mem_filter.1 ha).1 hgt)⟩
      have hEqS : A.filter (fun n ↦ φ n ∈ Finset.univ.biUnion S) = Finset.univ.biUnion T' := by
        ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, T']
        constructor
        · rintro ⟨hnA, ⟨i, hi⟩⟩
          have hiI : i ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i,
            ⟨n, Finset.mem_filter.2 ⟨hnA, hi⟩⟩⟩
          have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiI
          obtain ⟨j, rfl⟩ := this; exact ⟨j, hnA, hi⟩
        · rintro ⟨j, hnA, hi⟩; exact ⟨hnA, ⟨e j, hi⟩⟩
      have hEqF : (fun n ↦ if n ∈ A then (1 / 2 : ℝ) * ∑ i : Fin k, f i (φ n) else 0) =
          fun n ↦ (1 / 2 : ℝ) * ∑ j : Fin k', g' j n := by
        ext n; simp only [g']
        split_ifs with hnA
        · congr 1
          have hsumI : ∑ i : Fin k, f i (φ n) = ∑ i ∈ I, f i (φ n) := by
            symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hiI ↦ ?_
            apply (hfm i).mPlus.eq_zero_of_not_mem
            intro hin
            exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ i,
              ⟨n, Finset.mem_filter.2 ⟨hnA, hin⟩⟩⟩)
          have hImg : Finset.univ.image e = I := by
            ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem I rfl j, fun hi ↦ by
              have : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
              exact this⟩
          rw [hsumI, ← hImg, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
        · simp
      rw [hEqS, hEqF]
      exact KPlusD.avg hT'adm fun j ↦ ih (e j)
        (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem I rfl j)).2
  have hsum_eq : ∑ m ∈ S, f m * y m =
      ∑ n ∈ A.filter (fun n ↦ φ n ∈ S), f (φ n) * x n := by
    simp_rw [y, Finset.mul_sum, Finset.sum_comm (s := S) (t := A)]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [mul_ite, mul_zero]
    by_cases hmem : φ n ∈ S
    · simp only [hmem, ite_true]
      rw [Finset.sum_eq_single (φ n)]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd hmem h
    · simp only [hmem, ite_false]
      exact Finset.sum_eq_zero fun m hm ↦ by
        split_ifs with h
        · exact absurd (h ▸ hm) hmem
        · rfl
  rw [hsum_eq]
  by_cases hne : (A.filter fun n ↦ φ n ∈ S).Nonempty
  · have hfm := hf.mPlus
    obtain ⟨d, hfd⟩ := hf
    have hK : KPlus (fun n ↦ if n ∈ A then f (φ n) else 0) (A.filter fun n ↦ φ n ∈ S) :=
      ⟨d, hpull hfd hne⟩
    refine (le_of_eq ?_).trans (hK.sum_le_tENorm (Tsirelson.restrict A x))
    rw [ENNReal.ofReal_sum_of_nonneg fun n hn ↦
      mul_nonneg (hfm.nonneg (φ n)) (hx n (Finset.mem_filter.1 hn).1)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnA := (Finset.mem_filter.1 hn).1
    simp only [hnA, ite_true, restrict_apply]
    rw [ENNReal.ofReal_mul (hfm.nonneg (φ n)), ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (hx n hnA)]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- **Universal Pullback**: for strictly increasing `p, q : Fin (m + 1) → ℕ` with `q (j + 1) ≥ p j`,
pulling back a `KPlus` functional from `image p` to `image q` has `HasBlocks 3`. -/
theorem universal_pullback_hasBlocks {m : ℕ} {p q : Fin (m + 1) → ℕ}
    (hp : StrictMono p) (hq : StrictMono q) (hq1 : 1 ≤ q 0)
    (hdom : ∀ j : Fin m, p j.castSucc ≤ q j.succ)
    {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) (hSsub : S ⊆ Finset.univ.image p) :
    HasBlocks 3 (fun n ↦ ∑ j : Fin (m + 1), if n = q j then f (p j) else 0)
      ((Finset.univ.filter fun j : Fin (m + 1) ↦ p j ∈ S).image q) := by
  classical
  let pb (f : ℕ → ℝ) (A : Finset ℕ) (n : ℕ) : ℝ :=
    ∑ j : Fin (m + 1), if n = q j ∧ p j ∈ A then f (p j) else 0
  let T (A : Finset ℕ) : Finset ℕ :=
    (Finset.univ.filter fun j : Fin (m + 1) ↦ p j ∈ A).image q
  have hdrop : ∀ {d : ℕ} {f : ℕ → ℝ} {S : Finset ℕ} (hfd : KPlusD d f S),
      S ⊆ Finset.univ.image p →
      HasBlocks 2 (pb f (S.erase (S.min' hfd.mPlus.nonempty)))
        (T (S.erase (S.min' hfd.mPlus.nonempty))) := by
    intro d f S hfd
    induction hfd with
    | single d x hx =>
      intro _
      have her :
          ({x} : Finset ℕ).erase (({x} : Finset ℕ).min' (Finset.singleton_nonempty x)) = ∅ := by
        simp
      have hz : pb (fun n ↦ if n = x then 1 else 0) ∅ = 0 := by ext n; simp [pb]
      rw [her, hz]; exact HasBlocks.zero 2 _
    | @avg d k f S hS hfm ih =>
      intro hsub
      let U := Finset.univ.biUnion S
      have hUne : U.Nonempty := (KPlusD.avg hS hfm).mPlus.nonempty
      let smin := U.min' hUne
      have hsub_i (i : Fin k) : S i ⊆ Finset.univ.image p := fun x hx ↦
        hsub (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
      have hmin0 : smin = (S ⟨0, hS.one_le⟩).min' (hS.nonempty ⟨0, hS.one_le⟩) := by
        refine le_antisymm ?_ (Finset.le_min' _ _ _ fun x hx ↦ ?_)
        · exact Finset.min'_le U _ (Finset.mem_biUnion.2 ⟨⟨0, hS.one_le⟩, Finset.mem_univ _,
            Finset.min'_mem _ _⟩)
        · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hx
          by_cases hi0 : i = ⟨0, hS.one_le⟩
          · subst hi0; exact Finset.min'_le _ _ hi
          · have h0i : (⟨0, hS.one_le⟩ : Fin k) < i :=
              Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h))
            exact (hS.lt_of_lt h0i (Finset.min'_mem _ _) hi).le
      have hge_k : ∀ n ∈ T (U.erase smin), k ≤ n := by
        intro n hn
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
        have hpj := (Finset.mem_filter.1 hj).2
        have hpj_mem : p j ∈ U := Finset.mem_of_mem_erase hpj
        have hpj_gt : smin < p j :=
          lt_of_le_of_ne (Finset.min'_le U _ hpj_mem) (Finset.ne_of_mem_erase hpj).symm
        obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.1 (hsub (Finset.min'_mem U hUne))
        have hjlt : j₀ < j := hp.lt_iff_lt.1 (hj₀.symm ▸ hpj_gt)
        have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hjlt
        let j' : Fin m := ⟨j.val - 1, by omega⟩
        have hj_eq : j = j'.succ := by ext; simp [j']; omega
        have hj₀_le : j₀ ≤ j'.castSucc := by
          change j₀.val ≤ j.val - 1; exact Nat.le_sub_one_of_lt hjlt
        have hsmin_k : k ≤ smin := by
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 (Finset.min'_mem U hUne)
          exact hS.le_of_mem i hi
        calc k ≤ smin := hsmin_k
          _ = p j₀ := hj₀.symm
          _ ≤ p j'.castSucc := hp.monotone hj₀_le
          _ ≤ q j'.succ := hdom j'
          _ = q j := by rw [hj_eq]
      let B : Fin k → ℕ := fun i ↦ if i.val = 0 then 2 else 3
      let g_i : Fin k → ℕ → ℝ := fun i ↦ pb (f i) (S i ∩ U.erase smin)
      let T_i : Fin k → Finset ℕ := fun i ↦ T (S i ∩ U.erase smin)
      have hbi : ∀ i : Fin k, HasBlocks (B i) (g_i i) (T_i i) := fun i ↦ by
        by_cases hi0 : i.val = 0
        · have hiEq : i = ⟨0, hS.one_le⟩ := Fin.ext hi0
          have hset : S i ∩ U.erase smin = (S i).erase ((S i).min' (hS.nonempty i)) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase, hmin0, hiEq]
            constructor
            · rintro ⟨hxS, hne, _⟩; exact ⟨hne, hxS⟩
            · rintro ⟨hne, hxS⟩
              exact ⟨hxS, hne, Finset.mem_biUnion.2 ⟨⟨0, hS.one_le⟩, Finset.mem_univ _, hxS⟩⟩
          simp only [B, hi0, ite_true, g_i, T_i, hset]
          exact ih i (hsub_i i)
        · have hset : S i ∩ U.erase smin = S i := by
            refine Finset.inter_eq_left.2 fun x hx ↦ Finset.mem_erase.2 ⟨?_,
              Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩⟩
            have hlt := hS.lt_of_lt (show (⟨0, hS.one_le⟩ : Fin k) < i from
              Fin.mk_lt_mk.2 (Nat.pos_of_ne_zero hi0))
              (Finset.min'_mem (S ⟨0, hS.one_le⟩) (hS.nonempty ⟨0, hS.one_le⟩)) hx
            rw [hmin0]; exact hlt.ne'
          simp only [B, hi0, ite_false, g_i, T_i, hset]
          let mi := (S i).min' (hS.nonempty i)
          obtain ⟨jm, _, hjm⟩ :=
            Finset.mem_image.1 (hsub_i i (Finset.min'_mem (S i) (hS.nonempty i)))
          have hblk_min : HasBlocks 1 (pb (f i) {mi}) (T {mi}) := by
            have hTm : T {mi} = {q jm} := by
              ext n; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                Finset.mem_singleton, true_and]
              exact ⟨fun ⟨j, hj, hn⟩ ↦ hn ▸ congrArg q (hp.injective (hj.trans hjm.symm)),
                fun hn ↦ ⟨jm, hjm, hn.symm⟩⟩
            rw [hTm]
            refine (HasBlocks.of_kPlus (KPlus.single (q jm)
              (hq1.trans (hq.monotone (Fin.zero_le _))))).of_le fun n ↦ ?_
            simp only [pb, Finset.mem_singleton]
            by_cases hnq : n = q jm
            · subst hnq
              rw [Finset.sum_eq_single jm]
              · rw [ite_eq_left ⟨rfl, hjm⟩, ite_eq_left rfl]
                exact (hfm i).mPlus.le_one (p jm)
              · intro j _ hne; split_ifs with h
                · exact absurd (hq.injective h.1.symm) hne
                · rfl
              · intro h; exact absurd (Finset.mem_univ jm) h
            · simp only [hnq, ite_false]
              refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
              split_ifs with h
              · exact absurd (h.1.trans (congrArg q (hp.injective (h.2.trans hjm.symm)))) hnq
              · rfl
          have hblk_rest := ih i (hsub_i i)
          have hord_mr : ∀ a ∈ T {mi}, ∀ b ∈ T ((S i).erase mi), a < b := by
            intro a ha b hb
            obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.1 ha
            obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 hb
            have h1 : p j₁ = mi := Finset.mem_singleton.1 (Finset.mem_filter.1 hj₁).2
            have h2 := (Finset.mem_filter.1 hj₂).2
            have hlt : p j₁ < p j₂ :=
              h1 ▸ lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase h2))
                (Finset.ne_of_mem_erase h2).symm
            exact hq (hp.lt_iff_lt.1 hlt)
          have hcomb := hblk_min.append hblk_rest hord_mr
          have hEqG :
              (fun n ↦ pb (f i) {mi} n + pb (f i) ((S i).erase mi) n) = pb (f i) (S i) := by
            ext n; simp only [pb, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases h1 : n = q j
            · by_cases h2 : p j = mi
              · have h3 : p j ∈ S i := h2 ▸ Finset.min'_mem (S i) (hS.nonempty i)
                rw [ite_eq_left ⟨h1, Finset.mem_singleton.2 h2⟩,
                  ite_eq_right (fun h ↦ (Finset.mem_erase.1 h.2).1 h2),
                  ite_eq_left ⟨h1, h3⟩, add_zero]
              · by_cases h3 : p j ∈ S i
                · rw [ite_eq_right (fun h ↦ h2 (Finset.mem_singleton.1 h.2)),
                    ite_eq_left ⟨h1, Finset.mem_erase.2 ⟨h2, h3⟩⟩, ite_eq_left ⟨h1, h3⟩, zero_add]
                · rw [ite_eq_right (fun h ↦ h2 (Finset.mem_singleton.1 h.2)),
                    ite_eq_right (fun h ↦ h3 (Finset.mem_of_mem_erase h.2)),
                    ite_eq_right (fun h ↦ h3 h.2), add_zero]
            · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h1 h.1),
                ite_eq_right (fun h ↦ h1 h.1), add_zero]
          have hEqT : T {mi} ∪ T ((S i).erase mi) = T (S i) := by
            ext n; simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, Finset.mem_singleton, Finset.mem_erase, true_and]
            constructor
            · rintro (⟨j, hjm', rfl⟩ | ⟨j, ⟨_, hmem⟩, rfl⟩)
              · exact ⟨j, hjm'.symm ▸ Finset.min'_mem (S i) (hS.nonempty i), rfl⟩
              · exact ⟨j, hmem, rfl⟩
            · rintro ⟨j, hmem, rfl⟩
              by_cases heq : p j = mi
              · exact Or.inl ⟨j, heq, rfl⟩
              · exact Or.inr ⟨j, ⟨heq, hmem⟩, rfl⟩
          rw [hEqG, hEqT] at hcomb
          exact hcomb
      have hord_T : ∀ {i₁ i₂ : Fin k}, i₁ < i₂ → ∀ a ∈ T_i i₁, ∀ b ∈ T_i i₂, a < b := by
        intro i₁ i₂ hij a ha b hb
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 hb
        have hlt := hS.lt_of_lt hij (Finset.mem_inter.1 (Finset.mem_filter.1 hj₁).2).1
          (Finset.mem_inter.1 (Finset.mem_filter.1 hj₂).2).1
        exact hq (hp.lt_iff_lt.1 hlt)
      have hall := HasBlocks.biUnion hbi hord_T
      have hsumB : ∑ i : Fin k, B i ≤ (2 ^ 2 - 1) * k := by
        calc ∑ i : Fin k, B i ≤ ∑ _ : Fin k, 3 := Finset.sum_le_sum fun i _ ↦ by
              simp only [B]; split_ifs <;> omega
          _ = 3 * k := by simp [mul_comm]
          _ = (2 ^ 2 - 1) * k := by norm_num
      have hTu : Finset.univ.biUnion T_i ⊆ T (U.erase smin) := by
        refine Finset.biUnion_subset.2 fun i _ n hn ↦ ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j,
          (Finset.mem_inter.1 (Finset.mem_filter.1 hj).2).2⟩, rfl⟩
      have hch := (hall.subset hTu).half_chunking hS.one_le hsumB hge_k
      refine hch.of_le fun n ↦ le_of_eq ?_
      simp only [pb, g_i]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : n = q j ∧ p j ∈ U.erase smin
      · rw [ite_eq_left h1]; congr 1
        obtain ⟨i₀, _, hi₀⟩ := Finset.mem_biUnion.1 (Finset.mem_of_mem_erase h1.2)
        rw [Finset.sum_eq_single i₀, Finset.sum_eq_single i₀]
        · exact (ite_eq_left ⟨h1.1, Finset.mem_inter.2 ⟨hi₀, h1.2⟩⟩).symm
        · intro i _ hne
          exact ite_eq_right fun h ↦
            Finset.disjoint_left.1 (hS.disjoint hne.symm) hi₀ (Finset.mem_inter.1 h.2).1
        · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro i _ hne
          exact (hfm i).mPlus.eq_zero_of_not_mem
            (Finset.disjoint_left.1 (hS.disjoint hne.symm) hi₀)
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · rw [ite_eq_right h1]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact ite_eq_right fun h ↦ h1 ⟨h.1, (Finset.mem_inter.1 h.2).2⟩
  have hfm := hf.mPlus
  obtain ⟨d, hfd⟩ := hf
  let sm := S.min' hfm.nonempty
  obtain ⟨jm, _, hjm⟩ := Finset.mem_image.1 (hSsub (Finset.min'_mem S hfm.nonempty))
  have hblk_min : HasBlocks 1 (pb f {sm}) (T {sm}) := by
    have hTm : T {sm} = {q jm} := by
      ext n; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        Finset.mem_singleton, true_and]
      exact ⟨fun ⟨j, hj, hn⟩ ↦ hn ▸ congrArg q (hp.injective (hj.trans hjm.symm)),
        fun hn ↦ ⟨jm, hjm, hn.symm⟩⟩
    rw [hTm]
    refine (HasBlocks.of_kPlus
      (KPlus.single (q jm) (hq1.trans (hq.monotone (Fin.zero_le _))))).of_le fun n ↦ ?_
    simp only [pb, Finset.mem_singleton]
    by_cases hnq : n = q jm
    · subst hnq
      rw [Finset.sum_eq_single jm]
      · simp only [sm, true_and, hjm, ite_true]
        exact hfm.le_one _
      · intro j _ hne; split_ifs with h
        · exact absurd (hq.injective h.1.symm) hne
        · rfl
      · intro h; exact absurd (Finset.mem_univ jm) h
    · simp only [hnq, ite_false]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
      split_ifs with h
      · exact absurd (h.1.trans (congrArg q (hp.injective (h.2.trans hjm.symm)))) hnq
      · rfl
  have hblk_rest := hdrop hfd hSsub
  have hord_mr : ∀ a ∈ T {sm}, ∀ b ∈ T (S.erase sm), a < b := by
    intro a ha b hb
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.1 hb
    have h1 : p j₁ = sm := Finset.mem_singleton.1 (Finset.mem_filter.1 hj₁).2
    have h2 := (Finset.mem_filter.1 hj₂).2
    have hlt : p j₁ < p j₂ :=
      h1 ▸ lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase h2))
        (Finset.ne_of_mem_erase h2).symm
    exact hq (hp.lt_iff_lt.1 hlt)
  have hcomb := hblk_min.append hblk_rest hord_mr
  have hEqT : T {sm} ∪ T (S.erase sm) = T S := by
    ext n; simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_singleton, Finset.mem_erase, true_and]
    constructor
    · rintro (⟨j, hjm', rfl⟩ | ⟨j, ⟨_, hmem⟩, rfl⟩)
      · exact ⟨j, hjm'.symm ▸ Finset.min'_mem S hfm.nonempty, rfl⟩
      · exact ⟨j, hmem, rfl⟩
    · rintro ⟨j, hmem, rfl⟩
      by_cases heq : p j = sm
      · exact Or.inl ⟨j, heq, rfl⟩
      · exact Or.inr ⟨j, ⟨heq, hmem⟩, rfl⟩
  have hEqG : (fun n ↦ pb f {sm} n + pb f (S.erase sm) n) =
      fun n ↦ ∑ j : Fin (m + 1), if n = q j then f (p j) else 0 := by
    ext n; simp only [pb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h1 : n = q j
    · by_cases h2 : p j = sm
      · rw [ite_eq_left ⟨h1, Finset.mem_singleton.2 h2⟩,
          ite_eq_right (fun h ↦ (Finset.mem_erase.1 h.2).1 h2), ite_eq_left h1, add_zero]
      · by_cases h3 : p j ∈ S
        · rw [ite_eq_right (fun h ↦ h2 (Finset.mem_singleton.1 h.2)),
            ite_eq_left ⟨h1, Finset.mem_erase.2 ⟨h2, h3⟩⟩, ite_eq_left h1, zero_add]
        · rw [ite_eq_right (fun h ↦ h2 (Finset.mem_singleton.1 h.2)),
            ite_eq_right (fun h ↦ h3 (Finset.mem_of_mem_erase h.2)), ite_eq_left h1, add_zero]
          exact (hfm.eq_zero_of_not_mem h3).symm
    · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right (fun h ↦ h1 h.1),
        ite_eq_right h1, add_zero]
  rw [hEqT, hEqG] at hcomb
  exact hcomb

/-- **Universal Pullback norm inequality**: for strictly increasing `p, q : Fin (m + 1) → ℕ` with
`1 ≤ p 0`, `1 ≤ q 0`, and `p j ≤ q (j + 1)`, moving coefficients from `q` to `p` increases `tENorm`
by at most a factor of `3`. -/
theorem tENorm_universal_pullback_le {m : ℕ} {p q : Fin (m + 1) → ℕ}
    (hp : StrictMono p) (hq : StrictMono q) (hp1 : 1 ≤ p 0) (hq1 : 1 ≤ q 0)
    (hdom : ∀ j : Fin m, p j.castSucc ≤ q j.succ)
    {a : Fin (m + 1) → ℝ} (ha : ∀ j, 0 ≤ a j) :
    tENorm (fun n ↦ ∑ j : Fin (m + 1), if n = p j then a j else 0) ≤
      3 * tENorm (fun n ↦ ∑ j : Fin (m + 1), if n = q j then a j else 0) := by
  classical
  let xp : ℕ → ℝ := fun n ↦ ∑ j : Fin (m + 1), if n = p j then a j else 0
  let xq : ℕ → ℝ := fun n ↦ ∑ j : Fin (m + 1), if n = q j then a j else 0
  have hxp0 : xp 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have : 1 ≤ p j := hp1.trans (hp.monotone (Fin.zero_le j)); split_ifs <;> [omega; rfl]
  have hxp_nonneg : ∀ n, 0 ≤ xp n := fun n ↦
    Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact ha j; exact le_rfl]
  rw [tENorm_eq_iSup_kPlus hxp0 hxp_nonneg]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  by_cases hne : (S ∩ Finset.univ.image p).Nonempty
  · have hf' := hf.restrict hne
    have hsum : ∑ n ∈ S, f n * xp n =
        ∑ n ∈ S ∩ Finset.univ.image p, Tsirelson.restrict (Finset.univ.image p) f n * xp n := by
      symm
      refine (Finset.sum_congr rfl fun n hn ↦ by
          simp [restrict_apply, (Finset.mem_inter.1 hn).2]).trans
        (Finset.sum_subset Finset.inter_subset_left fun n hnS hnot ↦ ?_)
      have hxpz : xp n = 0 := Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · exact absurd
            (Finset.mem_inter.2 ⟨hnS, Finset.mem_image.2 ⟨j, Finset.mem_univ j, h.symm⟩⟩) hnot
        · rfl
      simp [hxpz]
    rw [hsum]
    have hpb := universal_pullback_hasBlocks hp hq hq1 hdom hf' Finset.inter_subset_right
    have hpair : ENNReal.ofReal (∑ n ∈ S ∩ Finset.univ.image p,
          Tsirelson.restrict (Finset.univ.image p) f n * xp n) =
        ∑ n ∈ (Finset.univ.filter fun j : Fin (m + 1) ↦ p j ∈ S ∩ Finset.univ.image p).image q,
          ENNReal.ofReal (∑ j : Fin (m + 1),
            if n = q j then Tsirelson.restrict (Finset.univ.image p) f (p j) else 0) * ‖xq n‖ₑ := by
      let S' := S ∩ Finset.univ.image p
      let f' := Tsirelson.restrict (Finset.univ.image p) f
      have hLHS : ∑ n ∈ S', f' n * xp n =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ p j ∈ S'), f' (p j) * a j := by
        simp_rw [xp, Finset.mul_sum, Finset.sum_comm (s := S')]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [mul_ite, mul_zero]
        by_cases hmem : p j ∈ S'
        · simp only [hmem, ite_true]
          rw [Finset.sum_eq_single (p j)]
          · simp
          · intro n _ hne'; simp [hne']
          · intro h; exact absurd hmem h
        · simp only [hmem, ite_false]
          exact Finset.sum_eq_zero fun n hn ↦ by
            split_ifs with h
            · exact absurd (h ▸ hn) hmem
            · rfl
      rw [hLHS,
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (hf'.mPlus.nonneg (p j)) (ha j),
        Finset.sum_image (fun _ _ _ _ h ↦ hq.injective h)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (∑ i : Fin (m + 1), if q j = q i then f' (p i) else 0) = f' (p j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne'; simp [hq.injective.ne hne'.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : xq (q j) = a j := by
        simp only [xq]; rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne'; simp [hq.injective.ne hne'.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [h1, h2, ENNReal.ofReal_mul (hf'.mPlus.nonneg (p j)), ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (ha j)]
    rw [hpair]
    simpa using hpb.sum_le_tENorm xq
  · have hsum : ∑ n ∈ S, f n * xp n = 0 := Finset.sum_eq_zero fun n hnS ↦ by
      have hxpz : xp n = 0 := Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h
        · exact absurd ⟨n, Finset.mem_inter.2 ⟨hnS, Finset.mem_image.2
            ⟨j, Finset.mem_univ j, h.symm⟩⟩⟩ hne
        · rfl
      simp [hxpz]
    rw [hsum]; simp

/-- **Dilation Pullback**: pulling back `KPlus` on multiples of `L ≥ 1` gives `HasBlocks B`
whenever `1 ≤ B` and `B * L ≤ 2 ^ B - 1`. -/
theorem dilation_hasBlocks {L B : ℕ} (hL : 1 ≤ L) (hB1 : 1 ≤ B) (hB : B * L ≤ 2 ^ B - 1)
    {f : ℕ → ℝ} {S : Finset ℕ} (hf : KPlus f S) :
    HasBlocks B (fun j ↦ if 1 ≤ j then f (L * j) else 0)
      ((S.filter fun n ↦ L ∣ n).image (· / L)) := by
  classical
  obtain ⟨d, hfd⟩ := hf
  induction hfd with
  | single d p hp =>
    by_cases hdiv : L ∣ p
    · obtain ⟨j, rfl⟩ := hdiv
      have hj1 : 1 ≤ j := by
        by_contra h0; have : j = 0 := by omega
        subst this; simp at hp
      have hmem : j ∈ (({L * j} : Finset ℕ).filter fun n ↦ L ∣ n).image (· / L) := by
        refine Finset.mem_image.2 ⟨L * j, Finset.mem_filter.2 ⟨Finset.mem_singleton_self _,
          ⟨j, rfl⟩⟩, Nat.mul_div_cancel_left j (by omega : 0 < L)⟩
      refine ((HasBlocks.of_kPlus (KPlus.single j hj1)).mono hB1).subset
        (Finset.singleton_subset_iff.2 hmem) |>.of_le fun n ↦ ?_
      have hmul_eq : (L * n = L * j) ↔ (n = j) :=
        mul_right_inj' (by omega : L ≠ 0)
      by_cases h1 : 1 ≤ n <;> by_cases h2 : n = j <;> simp [h1, h2, hmul_eq, hj1]
    · refine (HasBlocks.zero B _).of_le fun n ↦ ?_
      have hne : L * n ≠ p := fun h ↦ hdiv ⟨n, h.symm⟩
      simp only [hne, ite_false, ite_self, Pi.zero_apply, le_refl]
  | @avg d k f S hS hfm ih =>
    let a := (k + L - 1) / L
    have ha1 : 1 ≤ a := by
      have : 1 * L ≤ k + L - 1 := by have := hS.one_le; omega
      exact (Nat.le_div_iff_mul_le (by omega : 0 < L)).2 this
    have hk_le : k ≤ L * a := by
      have hdiv := Nat.div_add_mod (k + L - 1) L
      have hmod := Nat.mod_lt (k + L - 1) (by omega : 0 < L)
      dsimp only [a]; omega
    let T_i (i : Fin k) : Finset ℕ := ((S i).filter fun n ↦ L ∣ n).image (· / L)
    have hord_T : ∀ {i₁ i₂ : Fin k}, i₁ < i₂ → ∀ x ∈ T_i i₁, ∀ y ∈ T_i i₂, x < y := by
      intro i₁ i₂ hij x hx y hy
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h1S, ⟨q₁, hq₁⟩⟩ := Finset.mem_filter.1 hn₁
      obtain ⟨h2S, ⟨q₂, hq₂⟩⟩ := Finset.mem_filter.1 hn₂
      have hlt : n₁ < n₂ := hS.lt_of_lt hij h1S h2S
      rw [hq₁, hq₂, Nat.mul_div_cancel_left q₁ (by omega : 0 < L),
        Nat.mul_div_cancel_left q₂ (by omega : 0 < L)]
      rw [hq₁, hq₂] at hlt
      exact (Nat.mul_lt_mul_left (by omega : 0 < L)).1 hlt
    have hall := HasBlocks.biUnion ih hord_T
    have hsumB : ∑ _ : Fin k, B ≤ (2 ^ B - 1) * a := by
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      calc k * B ≤ (L * a) * B := Nat.mul_le_mul_right B hk_le
        _ = (B * L) * a := by ring
        _ ≤ (2 ^ B - 1) * a := Nat.mul_le_mul_right a hB
    have hTsub : Finset.univ.biUnion T_i ⊆
        ((Finset.univ.biUnion S).filter fun n ↦ L ∣ n).image (· / L) := by
      refine Finset.biUnion_subset.2 fun i _ x hx ↦ ?_
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hnS, hdiv⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_image.2 ⟨n, Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hnS⟩, hdiv⟩, rfl⟩
    have hge : ∀ x ∈ ((Finset.univ.biUnion S).filter fun n ↦ L ∣ n).image (· / L), a ≤ x := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hnU, ⟨q, hq⟩⟩ := Finset.mem_filter.1 hn
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hnU
      have hnk : k ≤ n := hS.le_of_mem i hi
      rw [hq, Nat.mul_div_cancel_left q (by omega : 0 < L)]
      rw [hq] at hnk
      have hkl : k + L ≤ L * (q + 1) := by
        calc k + L ≤ L * q + L := Nat.add_le_add_right hnk L
          _ = L * (q + 1) := by ring
      have hmul : k + L - 1 < L * (q + 1) := by omega
      have hdiv : a < q + 1 := Nat.div_lt_of_lt_mul hmul
      omega
    have hch := (hall.subset hTsub).half_chunking ha1 hsumB hge
    refine hch.of_le fun j ↦ le_of_eq ?_
    split_ifs with hj
    · rfl
    · simp

/-- **Dilation Norm Bound**: dilating a nonnegative sequence `x` with `x 0 = 0` by `L ≥ 1`
increases `tENorm` by at most `B` whenever `1 ≤ B` and `B * L ≤ 2 ^ B - 1`. -/
theorem tENorm_dilation_le {L B : ℕ} (hL : 1 ≤ L) (hB1 : 1 ≤ B) (hB : B * L ≤ 2 ^ B - 1)
    {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx : ∀ n, 0 ≤ x n) :
    tENorm (fun n ↦ if L ∣ n then x (n / L) else 0) ≤ (B : ℝ≥0∞) * tENorm x := by
  classical
  let y : ℕ → ℝ := fun n ↦ if L ∣ n then x (n / L) else 0
  have hy0 : y 0 = 0 := by simp [y, hx0]
  have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ by
    simp only [y]; split_ifs <;> [exact hx _; exact le_rfl]
  rw [tENorm_eq_iSup_kPlus hy0 hy_nonneg]
  refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
  have hfm := hf.mPlus
  have hdl := dilation_hasBlocks hL hB1 hB hf
  have hsum : ENNReal.ofReal (∑ n ∈ S, f n * y n) =
      ∑ j ∈ (S.filter fun n ↦ L ∣ n).image (· / L),
        ENNReal.ofReal (if 1 ≤ j then f (L * j) else 0) * ‖x j‖ₑ := by
    have h1 : ∑ n ∈ S, f n * y n = ∑ n ∈ S.filter (fun n ↦ L ∣ n), f n * x (n / L) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun n ↦ L ∣ n)]
      have h0 : ∑ n ∈ S.filter (fun n ↦ ¬ L ∣ n), f n * y n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [y, (Finset.mem_filter.1 hn).2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun n hn ↦ by simp [y, (Finset.mem_filter.1 hn).2]
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hfm.nonneg n) (hx _),
      Finset.sum_image]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hnS, ⟨q, hq⟩⟩ := Finset.mem_filter.1 hn
      have hnq : n / L = q := by rw [hq, Nat.mul_div_cancel_left q (by omega : 0 < L)]
      have hq1 : 1 ≤ q := by
        have hpos := hfm.one_le_of_mem hnS
        by_contra h0; have : q = 0 := by omega
        subst this; simp at hq; omega
      rw [hnq, ← hq]
      simp only [hq1, ite_true]
      rw [ENNReal.ofReal_mul (hfm.nonneg n), ← ofReal_norm, Real.norm_eq_abs,
        abs_of_nonneg (hx q)]
    · intro a ha b hb hab
      obtain ⟨_, ⟨qa, rfl⟩⟩ := Finset.mem_filter.1 ha
      obtain ⟨_, ⟨qb, rfl⟩⟩ := Finset.mem_filter.1 hb
      dsimp only at hab
      rw [Nat.mul_div_cancel_left qa (by omega : 0 < L),
        Nat.mul_div_cancel_left qb (by omega : 0 < L)] at hab
      rw [hab]
  rw [hsum]
  exact hdl.sum_le_tENorm x

/-- Specialized dilation bound for `L = 2` (`B = 3`). -/
theorem tENorm_dilation_two_le {x : ℕ → ℝ} (hx0 : x 0 = 0) (hx : ∀ n, 0 ≤ x n) :
    tENorm (fun n ↦ if 2 ∣ n then x (n / 2) else 0) ≤ 3 * tENorm x := by
  simpa using tENorm_dilation_le (L := 2) (B := 3) (by decide) (by decide) (by decide) hx0 hx

/-! ### Part 2: Singleton Insertion, Interleaving Bound (`≤ 8 r`), and Casazza–Odell (`≤ 6`) -/

/-- **Singleton Insertion**: adding a singleton `δ_p` (`p ∉ T`, `1 ≤ p`) to `HasBlocks B g T`
increases the block count by at most `2`. -/
theorem HasBlocks.insert_singleton {B : ℕ} {g : ℕ → ℝ} {T : Finset ℕ}
    (hg : HasBlocks B g T) {p : ℕ} (hp : 1 ≤ p) (hpT : p ∉ T) :
    HasBlocks (B + 2) (fun n ↦ g n + if n = p then 1 else 0) (insert p T) := by
  classical
  obtain ⟨m, u, U, hm, hu, hord, hsum, hU⟩ := hg
  have hmain : ∀ (m : ℕ) (T : Finset ℕ), p ∉ T →
      ∀ (u : Fin m → ℕ → ℝ) (U : Fin m → Finset ℕ),
      (∀ i, KPlus (u i) (U i)) →
      (∀ {i j : Fin m}, i < j → ∀ a ∈ U i, ∀ b ∈ U j, a < b) →
      (∀ i, U i ⊆ T) →
      HasBlocks (m + 2) (fun n ↦ (∑ i : Fin m, u i n) + if n = p then 1 else 0) (insert p T) := by
    intro m
    induction m with
    | zero =>
      intro T _ u U _ _ _
      refine ((HasBlocks.of_kPlus (KPlus.single p hp)).mono (by decide)).subset
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self p T)) |>.of_le fun n ↦ ?_
      simp
    | succ m ih =>
      intro T hpT' u U hu hord hU
      have hpU0 : p ∉ U 0 := fun h ↦ hpT' (hU 0 h)
      by_cases hlt : ∀ x ∈ U 0, x < p
      · let T' := T.filter fun x ↦ ∀ y ∈ U 0, y < x
        have hpT'' : p ∉ T' := fun h ↦ hpT' (Finset.mem_filter.1 h).1
        have hrem := ih T' hpT'' (fun i ↦ u i.succ) (fun i ↦ U i.succ) (fun i ↦ hu i.succ)
          (fun hij ↦ hord (Fin.succ_lt_succ_iff.2 hij))
          (fun i x hx ↦ Finset.mem_filter.2
            ⟨hU i.succ hx, fun y hy ↦ hord (Fin.succ_pos i) y hy x hx⟩)
        have hord0 : ∀ a ∈ U 0, ∀ b ∈ insert p T', a < b := by
          intro a ha b hb
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact hlt a ha
          · exact (Finset.mem_filter.1 hb').2 a ha
        have hcomb := (HasBlocks.of_kPlus (hu 0)).append hrem hord0
        have hsub : U 0 ∪ insert p T' ⊆ insert p T := by
          intro x hx
          rcases Finset.mem_union.1 hx with h1 | h2
          · exact Finset.mem_insert_of_mem (hU 0 h1)
          · rcases Finset.mem_insert.1 h2 with h | h3
            · rw [h]; exact Finset.mem_insert_self p T
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h3).1
        refine ((hcomb.mono (by omega)).subset hsub).of_le fun n ↦ le_of_eq ?_
        rw [Fin.sum_univ_succ, add_assoc]
      · by_cases hgt : ∀ x ∈ U 0, p < x
        · let T' := T.filter (p < ·)
          have hsub_all : ∀ i : Fin (m + 1), U i ⊆ T' := fun i x hx ↦ by
            refine Finset.mem_filter.2 ⟨hU i hx, ?_⟩
            by_cases hi0 : i = 0
            · subst hi0; exact hgt x hx
            · obtain ⟨y, hy⟩ := (hu 0).nonempty
              exact (hgt y hy).trans (hord (Fin.pos_iff_ne_zero.2 hi0) y hy x hx)
          have hall : HasBlocks (m + 1) (fun n ↦ ∑ i : Fin (m + 1), u i n) T' :=
            ⟨m + 1, u, U, le_rfl, hu, hord, fun _ ↦ le_rfl, hsub_all⟩
          have hordp : ∀ a ∈ ({p} : Finset ℕ), ∀ b ∈ T', a < b := by
            intro a ha b hb; rw [Finset.mem_singleton.1 ha]; exact (Finset.mem_filter.1 hb).2
          have hcomb := (HasBlocks.of_kPlus (KPlus.single p hp)).append hall hordp
          have hsub : ({p} : Finset ℕ) ∪ T' ⊆ insert p T := by
            intro x hx
            rcases Finset.mem_union.1 hx with h1 | h2
            · rw [Finset.mem_singleton.1 h1]; exact Finset.mem_insert_self p T
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h2).1
          refine ((hcomb.mono (by omega)).subset hsub).of_le fun n ↦ le_of_eq ?_
          ring
        · push Not at hlt hgt
          obtain ⟨y, hyU, hpy⟩ := hlt
          obtain ⟨x, hxU, hxp⟩ := hgt
          have hpy' : p < y := lt_of_le_of_ne hpy fun heq ↦ hpU0 (heq ▸ hyU)
          have hxp' : x < p := lt_of_le_of_ne hxp fun heq ↦ hpU0 (heq.symm ▸ hxU)
          let A_L := (U 0).filter (· < p)
          let A_R := (U 0).filter (p < ·)
          have hAL_ne : (U 0 ∩ A_L).Nonempty :=
            ⟨x, Finset.mem_inter.2 ⟨hxU, Finset.mem_filter.2 ⟨hxU, hxp'⟩⟩⟩
          have hAR_ne : (U 0 ∩ A_R).Nonempty :=
            ⟨y, Finset.mem_inter.2 ⟨hyU, Finset.mem_filter.2 ⟨hyU, hpy'⟩⟩⟩
          have hAL_eq : U 0 ∩ A_L = A_L := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
          have hAR_eq : U 0 ∩ A_R = A_R := Finset.inter_eq_right.2 (Finset.filter_subset _ _)
          have hKL : KPlus (Tsirelson.restrict A_L (u 0)) A_L := by
            have h := (hu 0).restrict hAL_ne; rwa [hAL_eq] at h
          have hKR : KPlus (Tsirelson.restrict A_R (u 0)) A_R := by
            have h := (hu 0).restrict hAR_ne; rwa [hAR_eq] at h
          let T' := T.filter fun z ↦ ∀ w ∈ A_R, w < z
          have hrem : HasBlocks m (fun n ↦ ∑ i : Fin m, u i.succ n) T' :=
            ⟨m, fun i ↦ u i.succ, fun i ↦ U i.succ, le_rfl, fun i ↦ hu i.succ,
              fun hij ↦ hord (Fin.succ_lt_succ_iff.2 hij), fun _ ↦ le_rfl,
              fun i z hz ↦ Finset.mem_filter.2 ⟨hU i.succ hz,
                fun w hw ↦ hord (Fin.succ_pos i) w (Finset.mem_filter.1 hw).1 z hz⟩⟩
          have h12 := (HasBlocks.of_kPlus hKL).append (HasBlocks.of_kPlus (KPlus.single p hp))
            (fun a ha b hb ↦ by rw [Finset.mem_singleton.1 hb]; exact (Finset.mem_filter.1 ha).2)
          have h34 := (HasBlocks.of_kPlus hKR).append hrem
            (fun a ha b hb ↦ (Finset.mem_filter.1 hb).2 a ha)
          have hord1234 : ∀ a ∈ A_L ∪ {p}, ∀ b ∈ A_R ∪ T', a < b := by
            intro a ha b hb
            have hap : a ≤ p := by
              rcases Finset.mem_union.1 ha with h1 | h2
              · exact (Finset.mem_filter.1 h1).2.le
              · rw [Finset.mem_singleton.1 h2]
            have hpb : p < b := by
              rcases Finset.mem_union.1 hb with h1 | h2
              · exact (Finset.mem_filter.1 h1).2
              · exact hpy'.trans ((Finset.mem_filter.1 h2).2 y (Finset.mem_filter.2 ⟨hyU, hpy'⟩))
            omega
          have hcomb := h12.append h34 hord1234
          have hsub : (A_L ∪ {p}) ∪ (A_R ∪ T') ⊆ insert p T := by
            intro z hz
            rcases Finset.mem_union.1 hz with h1 | h2
            · rcases Finset.mem_union.1 h1 with h1a | h1b
              · exact Finset.mem_insert_of_mem (hU 0 (Finset.mem_filter.1 h1a).1)
              · rw [Finset.mem_singleton.1 h1b]; exact Finset.mem_insert_self p T
            · rcases Finset.mem_union.1 h2 with h2a | h2b
              · exact Finset.mem_insert_of_mem (hU 0 (Finset.mem_filter.1 h2a).1)
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h2b).1
          refine ((hcomb.mono (by omega)).subset hsub).of_le fun n ↦ le_of_eq ?_
          have hu0_split :
              u 0 n = Tsirelson.restrict A_L (u 0) n + Tsirelson.restrict A_R (u 0) n := by
            by_cases hnU : n ∈ U 0
            · have hne : n ≠ p := fun h ↦ hpU0 (h ▸ hnU)
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · simp [restrict_apply, A_L, A_R, hnU, hlt', not_lt.2 hlt'.le]
              · simp [restrict_apply, A_L, A_R, hnU, hgt', not_lt.2 hgt'.le]
            · simp [restrict_apply, A_L, A_R, hnU, (hu 0).eq_zero_of_not_mem hnU]
          rw [Fin.sum_univ_succ, hu0_split]; ring
  refine ((hmain m T hpT u U hu hord hU).mono (by omega)).of_le fun n ↦ ?_
  gcongr; exact hsum n

/-- Inserting `s` pairwise distinct singletons outside `T` adds at most `2 * s` blocks. -/
theorem HasBlocks.insert_singletons {B s : ℕ} {g : ℕ → ℝ} {T : Finset ℕ}
    (hg : HasBlocks B g T) {p : Fin s → ℕ} (hp : ∀ i, 1 ≤ p i) (hinj : Function.Injective p)
    (hdisj : ∀ i, p i ∉ T) :
    HasBlocks (B + 2 * s) (fun n ↦ g n + ∑ i : Fin s, if n = p i then 1 else 0)
      (T ∪ Finset.univ.image p) := by
  classical
  induction s generalizing B g T with
  | zero =>
    have h0 : (fun n ↦ g n + ∑ i : Fin 0, if n = p i then (1 : ℝ) else 0) = g := by ext n; simp
    simpa [h0] using hg
  | succ s ih =>
    have hprev := ih hg (fun i ↦ hp i.castSucc)
      (fun a b h ↦ Fin.castSucc_injective s (hinj h)) (fun i ↦ hdisj i.castSucc)
    have hnot : p (Fin.last s) ∉ T ∪ Finset.univ.image (fun i : Fin s ↦ p i.castSucc) := by
      intro hmem
      rcases Finset.mem_union.1 hmem with h1 | h2
      · exact hdisj (Fin.last s) h1
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h2
        exact (Fin.castSucc_lt_last i).ne (hinj hi)
    have hins := hprev.insert_singleton (hp (Fin.last s)) hnot
    have hsub : insert (p (Fin.last s)) (T ∪ Finset.univ.image (fun i : Fin s ↦ p i.castSucc)) ⊆
        T ∪ Finset.univ.image p := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h1
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨Fin.last s, Finset.mem_univ _, rfl⟩)
      · rcases Finset.mem_union.1 h1 with h2 | h3
        · exact Finset.mem_union_left _ h2
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h3
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    refine ((hins.mono (by omega)).subset hsub).of_le fun n ↦ le_of_eq ?_
    rw [Fin.sum_univ_castSucc, add_assoc]

private lemma sixteen_mul_le_two_pow_sub_one (q : ℕ) : 16 * (q + 1) ≤ 2 ^ (5 + q) - 1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hpow : 1 ≤ 2 ^ (5 + q) := Nat.one_le_two_pow
    have hpow2 : 2 ^ (5 + (q + 1)) = 2 * 2 ^ (5 + q) := by
      rw [show 5 + (q + 1) = (5 + q) + 1 by omega, pow_succ, mul_comm]
    omega

private lemma geom_half_sum_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- **Interleaving Bound**: the sum of `r` pairwise disjoint `KPlusD d` functionals has
`HasBlocks (8 * r)`. -/
theorem interleaving_hasBlocks {d r : ℕ} {u : Fin r → ℕ → ℝ} {S : Fin r → Finset ℕ}
    (hu : ∀ i, KPlusD d (u i) (S i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    HasBlocks (8 * r) (fun n ↦ ∑ i : Fin r, u i n) (Finset.univ.biUnion S) := by
  classical
  induction d generalizing r with
  | zero =>
    have hsing : ∀ i : Fin r,
        ∃ p, 1 ≤ p ∧ u i = (fun n ↦ if n = p then 1 else 0) ∧ S i = {p} := by
      intro i
      have hi := hu i
      generalize hfu : u i = fi at hi
      generalize hSu : S i = Si at hi
      cases hi with
      | single _ p hp => exact ⟨p, hp, rfl, rfl⟩
    choose p hp1 hpu hpS using hsing
    have hinj : Function.Injective p := fun i j hEq ↦ by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) (hpS i ▸ Finset.mem_singleton_self (p i))
        (hpS j ▸ hEq ▸ Finset.mem_singleton_self (p i))
    let P : Finset ℕ := Finset.univ.image p
    have hcardP : P.card = r := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    let e : Fin r ↪o ℕ := P.orderEmbOfFin hcardP
    have he_mem (j : Fin r) : e j ∈ P := Finset.orderEmbOfFin_mem P hcardP j
    refine ⟨r, fun j n ↦ if n = e j then 1 else 0, fun j ↦ {e j}, by omega,
      fun j ↦ ?_, fun hij a ha b hb ↦ ?_, fun n ↦ le_of_eq ?_, fun j ↦ ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (he_mem j)
      exact KPlus.single (e j) (hi ▸ hp1 i)
    · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]; exact e.strictMono hij
    · dsimp only
      have h1 : (∑ i : Fin r, u i n) = ∑ x ∈ P, if n = x then (1 : ℝ) else 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hpu i]
      have hImg : Finset.univ.image e = P := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ he_mem j, fun hx ↦ by
          have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact this⟩
      rw [h1]
      conv_lhs => rw [← hImg]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (he_mem j)
      exact Finset.singleton_subset_iff.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
        hpS i ▸ Finset.mem_singleton.2 hi.symm⟩)
  | succ d ih =>
    let IsSing (i : Fin r) : Prop :=
      ∃ p, 1 ≤ p ∧ u i = (fun n ↦ if n = p then 1 else 0) ∧ S i = {p}
    let IsAvg (i : Fin r) : Prop :=
      ∃ (k : ℕ) (f : Fin k → ℕ → ℝ) (T : Fin k → Finset ℕ),
        IsAdmissible T ∧ (∀ c, KPlusD d (f c) (T c)) ∧
        u i = (fun n ↦ (1 / 2 : ℝ) * ∑ c : Fin k, f c n) ∧
        S i = Finset.univ.biUnion T
    have hcase : ∀ i : Fin r, IsSing i ∨ IsAvg i := fun i ↦ by
      have hi := hu i
      generalize hfu : u i = fi at hi
      generalize hSu : S i = Si at hi
      cases hi with
      | single _ p hp => exact Or.inl ⟨p, hp, hfu, hSu⟩
      | avg hS hfm => exact Or.inr ⟨_, _, _, hS, hfm, hfu, hSu⟩
    let I_sing : Finset (Fin r) := Finset.univ.filter IsSing
    let I_avg : Finset (Fin r) := Finset.univ.filter (fun i ↦ ¬ IsSing i)
    have hcard_split : I_avg.card + I_sing.card = r := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r)) IsSing
        (fun _ ↦ (1 : ℕ))
      simpa [I_avg, I_sing, add_comm] using h
    have havg_blk : HasBlocks (7 * I_avg.card) (fun n ↦ ∑ i ∈ I_avg, u i n) (I_avg.biUnion S) := by
      by_cases hIavg_empty : I_avg = ∅
      · rw [hIavg_empty]
        simp only [Finset.card_empty, mul_zero, Finset.sum_empty, Finset.biUnion_empty]
        exact HasBlocks.zero 0 ∅
      · have hIavg_ne : I_avg.Nonempty := Finset.ne_empty_iff_nonempty.1 hIavg_empty
        have havg_wit (i : I_avg) : IsAvg i.val :=
          (hcase i.val).resolve_left (Finset.mem_filter.1 i.property).2
        choose k f T hTadm hfK huf hST using havg_wit
        let j : I_avg → ℕ := fun i ↦ Nat.log 2 ((S i.val).min' (hu i.val).mPlus.nonempty)
        let J : Finset ℕ := Finset.univ.image j
        let L := J.card
        have hL_pos : 1 ≤ L := Finset.Nonempty.card_pos <| by
          obtain ⟨i₀, hi₀⟩ := hIavg_ne
          exact ⟨j ⟨i₀, hi₀⟩, Finset.mem_image.2 ⟨⟨i₀, hi₀⟩, Finset.mem_univ _, rfl⟩⟩
        have hL_le : L ≤ I_avg.card := by
          simpa [L, J] using Finset.card_image_le (f := j) (s := Finset.univ)
        let e : Fin L ↪o ℕ := J.orderEmbOfFin rfl
        have he_mem (ℓ : Fin L) : e ℓ ∈ J := Finset.orderEmbOfFin_mem J rfl ℓ
        let top := (I_avg.biUnion S).sup id + 1
        let upper (ℓ : Fin L) : ℕ :=
          if h : ℓ.val + 1 < L then 2 ^ e ⟨ℓ.val + 1, h⟩ else max top (2 ^ e ℓ)
        let I (ℓ : Fin L) : Finset ℕ := Finset.Ico (2 ^ e ℓ) (upper ℓ)
        let T_loc (ℓ : Fin L) : Finset ℕ := I_avg.biUnion S ∩ I ℓ
        have hI_ord : ∀ {ℓ₁ ℓ₂ : Fin L}, ℓ₁ < ℓ₂ → ∀ a ∈ I ℓ₁, ∀ b ∈ I ℓ₂, a < b := by
          intro ℓ₁ ℓ₂ hlt a ha b hb
          have h1 : ℓ₁.val + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) ℓ₂.isLt
          have ha_lt : a < 2 ^ e ⟨ℓ₁.val + 1, h1⟩ := by
            have := (Finset.mem_Ico.1 ha).2; simp only [upper, h1, dite_true] at this; exact this
          have hb_ge : 2 ^ e ℓ₂ ≤ b := (Finset.mem_Ico.1 hb).1
          have hpow_le : 2 ^ e ⟨ℓ₁.val + 1, h1⟩ ≤ 2 ^ e ℓ₂ :=
            Nat.pow_le_pow_right (by decide) (e.monotone (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hlt)))
          omega
        have hTloc_ord : ∀ {ℓ₁ ℓ₂ : Fin L}, ℓ₁ < ℓ₂ →
            ∀ a ∈ T_loc ℓ₁, ∀ b ∈ T_loc ℓ₂, a < b :=
          fun hij a ha b hb ↦ hI_ord hij a (Finset.mem_inter.1 ha).2 b (Finset.mem_inter.1 hb).2
        have hTloc_cover : Finset.univ.biUnion T_loc = I_avg.biUnion S := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, T_loc, Finset.mem_inter]
          constructor
          · rintro ⟨_, h1, _⟩; exact h1
          · intro hx
            obtain ⟨i, hi, hxi⟩ := hx
            have hxU : x ∈ I_avg.biUnion S := Finset.mem_biUnion.2 ⟨i, hi, hxi⟩
            have hxmin : 2 ^ j ⟨i, hi⟩ ≤ x := by
              have hmin_pos : (S i).min' (hu i).mPlus.nonempty ≠ 0 := by
                have := (hu i).mPlus.one_le_of_mem (Finset.min'_mem (S i) (hu i).mPlus.nonempty)
                omega
              exact (Nat.pow_log_le_self 2 hmin_pos).trans (Finset.min'_le (S i) x hxi)
            have hxtop : x < top :=
              Nat.lt_succ_of_le (Finset.le_sup (f := id) hxU)
            let Sx := Finset.univ.filter fun ℓ : Fin L ↦ 2 ^ e ℓ ≤ x
            have hSx_ne : Sx.Nonempty := by
              have hjJ : j ⟨i, hi⟩ ∈ Set.range e := by
                rw [Finset.range_orderEmbOfFin]
                exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
              obtain ⟨ℓ₀, hℓ₀⟩ := hjJ
              exact ⟨ℓ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓ₀.symm ▸ hxmin⟩⟩
            let ℓ := Sx.max' hSx_ne
            have hℓ_le : 2 ^ e ℓ ≤ x := (Finset.mem_filter.1 (Finset.max'_mem Sx hSx_ne)).2
            have hℓ_lt : x < upper ℓ := by
              dsimp only [upper]
              split_ifs with hnext
              · by_contra hnot; push Not at hnot
                have hmem : (⟨ℓ.val + 1, hnext⟩ : Fin L) ∈ Sx :=
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
                have hle := Finset.le_max' Sx ⟨ℓ.val + 1, hnext⟩ hmem
                have : ℓ.val + 1 ≤ ℓ.val := hle
                omega
              · exact lt_of_lt_of_le hxtop (le_max_left _ _)
            exact ⟨ℓ, ⟨i, hi, hxi⟩, Finset.mem_Ico.2 ⟨hℓ_le, hℓ_lt⟩⟩
        let Child := Σ i : I_avg, Fin (k i)
        let A (ℓ : Fin L) : Finset Child :=
          Finset.univ.filter fun ac : Child ↦ (T ac.1 ac.2 ∩ I ℓ).Nonempty
        have hA_jle : ∀ (ℓ : Fin L) (ac : Child), ac ∈ A ℓ → j ac.1 ≤ e ℓ := by
          intro ℓ ac hac
          obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hac).2
          obtain ⟨hxT, hxI⟩ := Finset.mem_inter.1 hx
          have hxS : x ∈ S ac.1.val := by
            rw [hST ac.1]; exact Finset.mem_biUnion.2 ⟨ac.2, Finset.mem_univ _, hxT⟩
          have hxmin : 2 ^ j ac.1 ≤ x := by
            have hmin_pos : (S ac.1.val).min' (hu ac.1.val).mPlus.nonempty ≠ 0 := by
              have := (hu ac.1.val).mPlus.one_le_of_mem
                (Finset.min'_mem (S ac.1.val) (hu ac.1.val).mPlus.nonempty)
              omega
            exact (Nat.pow_log_le_self 2 hmin_pos).trans (Finset.min'_le _ x hxS)
          by_contra hgt; push Not at hgt
          have hjJ : j ac.1 ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_image.2 ⟨ac.1, Finset.mem_univ _, rfl⟩
          obtain ⟨t₀, ht₀⟩ := hjJ
          have hlt_t : ℓ < t₀ := e.lt_iff_lt.1 (ht₀.symm ▸ hgt)
          have hnext : ℓ.val + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt hlt_t) t₀.isLt
          have hx_lt : x < 2 ^ e ⟨ℓ.val + 1, hnext⟩ := by
            have := (Finset.mem_Ico.1 hxI).2
            simp only [upper, hnext, dite_true] at this
            exact this
          have hpow_le : 2 ^ e ⟨ℓ.val + 1, hnext⟩ ≤ 2 ^ j ac.1 := by
            rw [← ht₀]
            exact Nat.pow_le_pow_right (by decide)
              (e.monotone (Fin.mk_le_mk.2 (Nat.succ_le_of_lt hlt_t)))
          omega
        let n_b (t : Fin L) : ℕ := (Finset.univ.filter fun i : I_avg ↦ j i = e t).card
        have hA_card : ∀ ℓ : Fin L, (A ℓ).card ≤
            ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ), n_b t * 2 ^ (e t + 1) := by
          intro ℓ
          have hsubA : A ℓ ⊆ Finset.univ.filter fun ac : Child ↦ j ac.1 ≤ e ℓ := fun ac hac ↦
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hA_jle ℓ ac hac⟩
          have hcard_sig : (Finset.univ.filter fun ac : Child ↦ j ac.1 ≤ e ℓ).card =
              ∑ i ∈ Finset.univ.filter (fun i : I_avg ↦ j i ≤ e ℓ), k i := by
            have heq : (Finset.univ.filter fun ac : Child ↦ j ac.1 ≤ e ℓ) =
                (Finset.univ.filter fun i : I_avg ↦ j i ≤ e ℓ).sigma
                  (fun i ↦ (Finset.univ : Finset (Fin (k i)))) := by
              ext ⟨i, c⟩
              rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, and_true]
            rw [heq, Finset.card_sigma]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.card_fin (k i)
          have hk_lt (i : I_avg) : k i ≤ 2 ^ (j i + 1) := by
            set m0 := (S i.val).min' (hu i.val).mPlus.nonempty
            have hmin : m0 ∈ S i.val := Finset.min'_mem _ _
            rw [hST i] at hmin
            obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 hmin
            have hk_le : k i ≤ m0 := (hTadm i).le_of_mem c hc
            exact hk_le.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
          calc (A ℓ).card ≤ (Finset.univ.filter fun ac : Child ↦ j ac.1 ≤ e ℓ).card :=
                Finset.card_le_card hsubA
            _ = ∑ i ∈ Finset.univ.filter (fun i : I_avg ↦ j i ≤ e ℓ), k i := hcard_sig
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : I_avg ↦ j i ≤ e ℓ), 2 ^ (j i + 1) :=
                Finset.sum_le_sum fun i _ ↦ hk_lt i
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                  ∑ i ∈ Finset.univ.filter (fun i : I_avg ↦ j i = e t), 2 ^ (j i + 1) := by
                rw [← Finset.sum_biUnion]
                · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
                  constructor
                  · intro hle
                    have hjJ : j i ∈ Set.range e := by
                      rw [Finset.range_orderEmbOfFin]
                      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
                    obtain ⟨t, ht⟩ := hjJ
                    exact ⟨t, e.le_iff_le.1 (ht.symm ▸ hle), ht.symm⟩
                  · rintro ⟨t, htl, hji⟩; rw [hji]; exact e.monotone htl
                · intro t₁ _ t₂ _ hne
                  change Disjoint _ _
                  rw [Finset.disjoint_left]; intro i h1 h2
                  exact hne (e.injective
                    ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ), n_b t * 2 ^ (e t + 1) := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                have hconst : ∑ i ∈ Finset.univ.filter (fun i : I_avg ↦ j i = e t), 2 ^ (j i + 1) =
                    ∑ _ ∈ Finset.univ.filter (fun i : I_avg ↦ j i = e t), 2 ^ (e t + 1) :=
                  Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
                rw [hconst, Finset.sum_const, smul_eq_mul]
        let b (ℓ : Fin L) : ℕ := 5 + (8 * (A ℓ).card) / (16 * 2 ^ e ℓ)
        have hloc : ∀ ℓ : Fin L, HasBlocks (b ℓ)
            (Tsirelson.restrict (I ℓ) (fun n ↦ ∑ i ∈ I_avg, u i n)) (T_loc ℓ) := by
          intro ℓ
          let m := (A ℓ).card
          let eqv : Fin m ≃ A ℓ := (Fintype.equivFinOfCardEq (Fintype.card_coe (A ℓ))).symm
          let uc : Fin m → ℕ → ℝ :=
            fun idx ↦ Tsirelson.restrict (I ℓ) (f (eqv idx).val.1 (eqv idx).val.2)
          let Sc : Fin m → Finset ℕ := fun idx ↦ T (eqv idx).val.1 (eqv idx).val.2 ∩ I ℓ
          have huc : ∀ idx : Fin m, KPlusD d (uc idx) (Sc idx) := fun idx ↦
            (hfK (eqv idx).val.1 (eqv idx).val.2).restrict (Finset.mem_filter.1
                (eqv idx).property).2
          have hSc_disj : Pairwise (fun a b : Fin m ↦ Disjoint (Sc a) (Sc b)) := by
            intro a b hab
            have hne : (eqv a).val ≠ (eqv b).val := fun h ↦ hab (eqv.injective (Subtype.ext h))
            refine Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left ?_
            by_cases hi : (eqv a).val.1 = (eqv b).val.1
            · rcases h1 : eqv a with ⟨⟨ia, ca⟩, ha⟩
              rcases h2 : eqv b with ⟨⟨ib, cb⟩, hb⟩
              rw [h1, h2] at hi hne
              dsimp only at hi hne ⊢
              subst hi
              have hcne : ca ≠ cb := fun hc ↦ hne (by subst hc; rfl)
              exact (hTadm ia).disjoint hcne
            · have hSdisj := hdisj (fun h ↦ hi (Subtype.ext h))
              have hsub1 : T (eqv a).val.1 (eqv a).val.2 ⊆ S (eqv a).val.1.val := by
                rw [hST (eqv a).val.1]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)
              have hsub2 : T (eqv b).val.1 (eqv b).val.2 ⊆ S (eqv b).val.1.val := by
                rw [hST (eqv b).val.1]; exact Finset.subset_biUnion_of_mem _ (Finset.mem_univ _)
              exact hSdisj.mono hsub1 hsub2
          have hih := ih huc hSc_disj
          have hsub_loc : Finset.univ.biUnion Sc ⊆ T_loc ℓ := by
            refine Finset.biUnion_subset.2 fun idx _ x hx ↦ ?_
            obtain ⟨hxT, hxI⟩ := Finset.mem_inter.1 hx
            refine Finset.mem_inter.2
              ⟨Finset.mem_biUnion.2 ⟨(eqv idx).val.1.val, (eqv idx).val.1.property, ?_⟩, hxI⟩
            rw [hST (eqv idx).val.1]
            exact Finset.mem_biUnion.2 ⟨(eqv idx).val.2, Finset.mem_univ _, hxT⟩
          have hge_loc : ∀ x ∈ T_loc ℓ, 2 ^ e ℓ ≤ x := fun x hx ↦
            (Finset.mem_Ico.1 (Finset.mem_inter.1 hx).2).1
          have hM_le : 8 * m ≤ (2 ^ b ℓ - 1) * 2 ^ e ℓ := by
            set a := 2 ^ e ℓ
            set q := (8 * m) / (16 * a)
            have ha_pos : 0 < a := Nat.two_pow_pos _
            have h16a : 0 < 16 * a := by positivity
            have hdiv_lt : 8 * m < 16 * (q + 1) * a := by
              have hlt : 8 * m < 16 * a * (q + 1) := Nat.lt_mul_div_succ (8 * m) h16a
              have heq : 16 * a * (q + 1) = 16 * (q + 1) * a := by ring
              exact heq ▸ hlt
            have h16 := sixteen_mul_le_two_pow_sub_one q
            have hmul := Nat.mul_le_mul_right a h16
            dsimp only [b]
            have : 8 * m ≤ 16 * (q + 1) * a := hdiv_lt.le
            exact this.trans hmul
          have hch := (hih.subset hsub_loc).half_chunking Nat.one_le_two_pow hM_le hge_loc
          refine hch.of_le fun n ↦ le_of_eq ?_
          rw [restrict_apply]
          split_ifs with hnI
          · have hsum_avg : ∑ i ∈ I_avg, u i n =
                (1 / 2 : ℝ) * ∑ ac : Child, f ac.1 ac.2 n := by
              rw [← Finset.sum_attach I_avg, Fintype.sum_sigma, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [huf i]
            rw [hsum_avg]; congr 1
            have hsumA : ∑ ac : Child, f ac.1 ac.2 n = ∑ ac ∈ A ℓ, f ac.1 ac.2 n := by
              symm; refine Finset.sum_subset (Finset.subset_univ _) fun ac _ hnot ↦ ?_
              apply (hfK ac.1 ac.2).mPlus.eq_zero_of_not_mem
              intro hmem
              exact hnot (Finset.mem_filter.2
                ⟨Finset.mem_univ _, ⟨n, Finset.mem_inter.2 ⟨hmem, hnI⟩⟩⟩)
            rw [hsumA, ← Finset.sum_coe_sort (A ℓ), ← Equiv.sum_comp eqv]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            simp [uc, restrict_apply, hnI]
          · symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun idx _ ↦ ?_)
            simp [uc, restrict_apply, hnI]
        have hconc := HasBlocks.biUnion hloc hTloc_ord
        have hsum_b : ∑ ℓ : Fin L, b ℓ ≤ 7 * I_avg.card := by
          have hreal : (∑ ℓ : Fin L, (b ℓ : ℝ)) ≤ 7 * (I_avg.card : ℝ) := by
            have hb_le (ℓ : Fin L) : (b ℓ : ℝ) ≤
                5 + ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                  (n_b t : ℝ) * ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) := by
              dsimp only [b]
              push_cast
              have hdiv_le : ((8 * (A ℓ).card / (16 * 2 ^ e ℓ) : ℕ) : ℝ) ≤
                  (8 * ((A ℓ).card : ℝ)) / (16 * (2 : ℝ) ^ e ℓ) := by
                have hpos : (0 : ℝ) < 16 * (2 : ℝ) ^ e ℓ := by positivity
                rw [le_div_iff₀ hpos]
                have hnat := Nat.div_mul_le_self (8 * (A ℓ).card) (16 * 2 ^ e ℓ)
                exact_mod_cast hnat
              have hcardR : ((A ℓ).card : ℝ) ≤
                  ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                    (n_b t : ℝ) * (2 : ℝ) ^ (e t + 1) := by
                exact_mod_cast hA_card ℓ
              have hpos : (0 : ℝ) < 16 * (2 : ℝ) ^ e ℓ := by positivity
              have hstep : (8 * ((A ℓ).card : ℝ)) / (16 * (2 : ℝ) ^ e ℓ) ≤
                  ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                    (n_b t : ℝ) * ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) := by
                calc (8 * ((A ℓ).card : ℝ)) / (16 * (2 : ℝ) ^ e ℓ)
                    ≤ (8 * ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                        (n_b t : ℝ) * (2 : ℝ) ^ (e t + 1)) / (16 * (2 : ℝ) ^ e ℓ) := by
                      gcongr
                  _ = ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                        (8 * ((n_b t : ℝ) * (2 : ℝ) ^ (e t + 1))) / (16 * (2 : ℝ) ^ e ℓ) := by
                      rw [Finset.mul_sum, Finset.sum_div]
                  _ = ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                        (n_b t : ℝ) * ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) := by
                      refine Finset.sum_congr rfl fun t _ ↦ ?_
                      rw [pow_succ]; ring
              linarith
            have hswap : ∑ ℓ : Fin L, ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                  (n_b t : ℝ) * ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) =
                ∑ t : Fin L, (n_b t : ℝ) *
                  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                    ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) := by
              simp_rw [Finset.sum_filter, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
              split_ifs <;> simp
            have hgeom (t : Fin L) :
                ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                  ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) ≤ 2 := by
              have hterm : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                  (2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ ≤ (1 / 2 : ℝ) ^ (ℓ.val - t.val) := by
                intro ℓ hℓ
                have htl : t ≤ ℓ := (Finset.mem_filter.1 hℓ).2
                have hdiff : e t + (ℓ.val - t.val) ≤ e ℓ := by
                  have hmono_diff :
                      ∀ (d : ℕ) (hd : t.val + d < L), e t + d ≤ e ⟨t.val + d, hd⟩ := by
                    intro d
                    induction d with
                    | zero => intro hd; simp
                    | succ d ihd =>
                      intro hd
                      have hlt := e.strictMono
                        (show (⟨t.val + d, by omega⟩ : Fin L) < ⟨t.val + (d + 1), hd⟩ from
                          Fin.mk_lt_mk.2 (by omega))
                      have := ihd (by omega)
                      omega
                  have hEq : (⟨t.val + (ℓ.val - t.val), by omega⟩ : Fin L) = ℓ :=
                    Fin.ext (by dsimp only; omega)
                  have := hmono_diff (ℓ.val - t.val) (by omega)
                  rwa [hEq] at this
                have hpow : (2 : ℝ) ^ (e t + (ℓ.val - t.val)) ≤ (2 : ℝ) ^ e ℓ :=
                  pow_le_pow_right₀ (by norm_num) hdiff
                rw [pow_add] at hpow
                rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
                simpa [one_mul] using hpow
              have hinj_sub : Set.InjOn (fun ℓ : Fin L ↦ ℓ.val - t.val)
                  (Finset.univ.filter fun ℓ : Fin L ↦ t ≤ ℓ) := by
                intro a ha b hb hab
                dsimp only at hab
                have hta : t.val ≤ a.val := (Finset.mem_filter.1 ha).2
                have htb : t.val ≤ b.val := (Finset.mem_filter.1 hb).2
                ext; omega
              have himg_sub : (Finset.univ.filter fun ℓ : Fin L ↦ t ≤ ℓ).image
                  (fun ℓ : Fin L ↦ ℓ.val - t.val) ⊆ Finset.range L := by
                intro x hx
                obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.1 hx
                exact Finset.mem_range.2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ℓ.isLt)
              calc ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                      ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ)
                  ≤ ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                      (1 / 2 : ℝ) ^ (ℓ.val - t.val) := Finset.sum_le_sum hterm
                _ = ∑ m ∈ (Finset.univ.filter fun ℓ : Fin L ↦ t ≤ ℓ).image
                      (fun ℓ : Fin L ↦ ℓ.val - t.val), (1 / 2 : ℝ) ^ m :=
                    (Finset.sum_image hinj_sub).symm
                _ ≤ ∑ m ∈ Finset.range L, (1 / 2 : ℝ) ^ m :=
                    Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
                _ ≤ 2 := geom_half_sum_le_two L
            have hsum_nb : ∑ t : Fin L, n_b t = I_avg.card := by
              rw [← Finset.card_biUnion]
              · have heq : Finset.univ.biUnion (fun t : Fin L ↦
                    Finset.univ.filter fun i : I_avg ↦ j i = e t) = Finset.univ := by
                  ext i
                  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
                    true_and, iff_true]
                  have hjJ : j i ∈ Set.range e := by
                    rw [Finset.range_orderEmbOfFin]
                    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
                  obtain ⟨t, ht⟩ := hjJ
                  exact ⟨t, ht.symm⟩
                rw [heq]; simp
              · intro t₁ _ t₂ _ hne
                change Disjoint _ _
                rw [Finset.disjoint_left]; intro i h1 h2
                exact hne (e.injective
                  ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2))
            calc (∑ ℓ : Fin L, (b ℓ : ℝ))
                ≤ ∑ ℓ : Fin L, (5 + ∑ t ∈ Finset.univ.filter (fun t : Fin L ↦ t ≤ ℓ),
                    (n_b t : ℝ) * ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ)) :=
                  Finset.sum_le_sum fun ℓ _ ↦ hb_le ℓ
              _ = 5 * (L : ℝ) + ∑ t : Fin L, (n_b t : ℝ) *
                    ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ t ≤ ℓ),
                      ((2 : ℝ) ^ e t / (2 : ℝ) ^ e ℓ) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                    mul_comm (L : ℝ) 5, hswap]
              _ ≤ 5 * (L : ℝ) + ∑ t : Fin L, (n_b t : ℝ) * 2 := by
                  gcongr with t _; exact hgeom t
              _ = 5 * (L : ℝ) + 2 * (I_avg.card : ℝ) := by
                  rw [← Finset.sum_mul, mul_comm _ 2]
                  have : (∑ t : Fin L, (n_b t : ℝ)) = (I_avg.card : ℝ) := by
                    exact_mod_cast hsum_nb
                  rw [this]
              _ ≤ 5 * (I_avg.card : ℝ) + 2 * (I_avg.card : ℝ) := by
                  have : (L : ℝ) ≤ (I_avg.card : ℝ) := by exact_mod_cast hL_le
                  linarith
              _ = 7 * (I_avg.card : ℝ) := by ring
          exact_mod_cast hreal
        rw [hTloc_cover] at hconc
        refine (hconc.mono hsum_b).of_le fun n ↦ le_of_eq ?_
        by_cases hnU : n ∈ I_avg.biUnion S
        · have hmem : n ∈ Finset.univ.biUnion T_loc := hTloc_cover.symm ▸ hnU
          obtain ⟨ℓ₀, _, hℓ₀⟩ := Finset.mem_biUnion.1 hmem
          have hnI₀ : n ∈ I ℓ₀ := (Finset.mem_inter.1 hℓ₀).2
          rw [Finset.sum_eq_single ℓ₀]
          · simp [restrict_apply, hnI₀]
          · intro ℓ _ hne
            have hnot : n ∉ I ℓ := fun hnI ↦ by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact (hI_ord hlt n hnI n hnI₀).ne rfl
              · exact (hI_ord hgt n hnI₀ n hnI).ne rfl
            simp [restrict_apply, hnot]
          · intro h; exact absurd (Finset.mem_univ ℓ₀) h
        · have hz : ∑ i ∈ I_avg, u i n = 0 := Finset.sum_eq_zero fun i hi ↦
            (hu i).mPlus.eq_zero_of_not_mem fun h ↦ hnU (Finset.mem_biUnion.2 ⟨i, hi, h⟩)
          rw [hz]; symm; refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          simp [restrict_apply, hz]
    -- Now insert the `I_sing.card` singletons into `havg_blk`:
    let s := I_sing.card
    let eqvS : Fin s ≃ I_sing := (Fintype.equivFinOfCardEq (Fintype.card_coe I_sing)).symm
    have hsing_wit (j : Fin s) : ∃ p, 1 ≤ p ∧ u (eqvS j).val = (fun n ↦ if n = p then 1 else 0) ∧
        S (eqvS j).val = {p} := (Finset.mem_filter.1 (eqvS j).property).2
    choose ps hps1 hpsu hpsS using hsing_wit
    have hps_inj : Function.Injective ps := fun j₁ j₂ hEq ↦ by
      by_contra hne
      have hi : (eqvS j₁).val ≠ (eqvS j₂).val := fun h ↦ hne (eqvS.injective (Subtype.ext h))
      exact Finset.disjoint_left.1 (hdisj hi) (hpsS j₁ ▸ Finset.mem_singleton_self _)
        (hpsS j₂ ▸ hEq ▸ Finset.mem_singleton_self _)
    have hps_disj : ∀ j : Fin s, ps j ∉ I_avg.biUnion S := fun j hmem ↦ by
      obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hmem
      have hne : (eqvS j).val ≠ i := fun h ↦ by
        have h1 := (Finset.mem_filter.1 (eqvS j).property).2
        have h2 := (Finset.mem_filter.1 hi).2
        exact h2 (h ▸ h1)
      exact Finset.disjoint_left.1 (hdisj hne) (hpsS j ▸ Finset.mem_singleton_self _) hpi
    have hins := havg_blk.insert_singletons hps1 hps_inj hps_disj
    have hB_le : 7 * I_avg.card + 2 * s ≤ 8 * r := by dsimp only [s]; omega
    have hT_sub : I_avg.biUnion S ∪ Finset.univ.image ps ⊆ Finset.univ.biUnion S := by
      intro x hx
      rcases Finset.mem_union.1 hx with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 h1
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hi⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
        exact Finset.mem_biUnion.2
          ⟨(eqvS j).val, Finset.mem_univ _, hpsS j ▸ Finset.mem_singleton_self _⟩
    refine ((hins.mono hB_le).subset hT_sub).of_le fun n ↦ le_of_eq ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsSing, add_comm]
    congr 1
    rw [← Finset.sum_coe_sort I_sing, ← Equiv.sum_comp eqvS]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hpsu j]

/-- **Casazza–Odell Block Decomposition**: every `MPlus` functional has `HasBlocks 6`. -/
theorem mPlus_hasBlocks_six {f : ℕ → ℝ} {S : Finset ℕ} (hf : MPlus f S) :
    HasBlocks 6 f S := by
  classical
  induction hf with
  | single p hp => exact (HasBlocks.of_kPlus (KPlus.single p hp)).mono (by decide)
  | @avg k f S hS hfm ih =>
    choose m u U hm hu hord hsum hU using ih
    let Idx := Σ i : Fin k, Fin (m i)
    let r := Fintype.card Idx
    let eqv : Fin r ≃ Idx := (Fintype.equivFin Idx).symm
    have hKall : ∀ idx : Fin r, KPlus (u (eqv idx).1 (eqv idx).2) (U (eqv idx).1 (eqv idx).2) :=
      fun idx ↦ hu (eqv idx).1 (eqv idx).2
    choose d hd using hKall
    let D := Finset.univ.sup d
    have hKD : ∀ idx : Fin r, KPlusD D (u (eqv idx).1 (eqv idx).2) (U (eqv idx).1 (eqv idx).2) :=
      fun idx ↦ (hd idx).mono (Finset.le_sup (Finset.mem_univ idx))
    have hdisj : Pairwise (fun a b : Fin r ↦
        Disjoint (U (eqv a).1 (eqv a).2) (U (eqv b).1 (eqv b).2)) := by
      intro a b hab
      have hne : eqv a ≠ eqv b := fun h ↦ hab (eqv.injective h)
      by_cases hi : (eqv a).1 = (eqv b).1
      · rcases h1 : eqv a with ⟨ia, ja⟩
        rcases h2 : eqv b with ⟨ib, jb⟩
        rw [h1, h2] at hi hne
        dsimp only at hi hne ⊢
        subst hi
        have hjne : ja ≠ jb := fun h ↦ hne (by subst h; rfl)
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact (hord ia hlt x hx1 x hx2).ne rfl
        · exact (hord ia hgt x hx2 x hx1).ne rfl
      · exact (hS.2.2.2 hi).mono (hU _ _) (hU _ _)
    have hint := interleaving_hasBlocks hKD hdisj
    have hr_le : r ≤ 6 * k := by
      calc r = ∑ i : Fin k, m i := by simp [r, Idx]
        _ ≤ ∑ _ : Fin k, 6 := Finset.sum_le_sum fun i _ ↦ hm i
        _ = 6 * k := by simp [mul_comm]
    have h8r : 8 * r ≤ (2 ^ 6 - 1) * k := by omega
    have hsub : Finset.univ.biUnion (fun idx : Fin r ↦ U (eqv idx).1 (eqv idx).2) ⊆
        Finset.univ.biUnion S := by
      refine Finset.biUnion_subset.2 fun idx _ ↦
        (hU (eqv idx).1 (eqv idx).2).trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ _))
    have hge : ∀ x ∈ Finset.univ.biUnion S, k ≤ x := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hx
      exact hS.2.2.1 i x hi
    have hch := (hint.subset hsub).half_chunking hS.1 h8r hge
    refine hch.of_le fun n ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ i : Fin k, f i n
        ≤ ∑ i : Fin k, ∑ j : Fin (m i), u i j n := Finset.sum_le_sum fun i _ ↦ hsum i n
      _ = ∑ idx : Idx, u idx.1 idx.2 n := (Fintype.sum_sigma (fun idx : Idx ↦ u idx.1 idx.2 n)).symm
      _ = ∑ idx : Fin r, u (eqv idx).1 (eqv idx).2 n := (Equiv.sum_comp eqv _).symm

/-- **Casazza–Odell Norm Equivalence**: `modENorm x ≤ 6 * tENorm x` for every real sequence `x`. -/
theorem modENorm_le_six_mul_tENorm (x : ℕ → ℝ) : modENorm x ≤ 6 * tENorm x := by
  rw [modENorm_eq_max_zero x, tENorm_eq_max_zero x]
  refine max_le ?_ ?_
  · calc ‖x 0‖ₑ = 1 * ‖x 0‖ₑ := (one_mul _).symm
      _ ≤ 6 * ‖x 0‖ₑ := by gcongr; norm_num
      _ ≤ 6 * max ‖x 0‖ₑ (tENorm (restrictPos x)) := by gcongr; exact le_max_left _ _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right ‖x 0‖ₑ (tENorm (restrictPos x))) (6 : ℝ≥0∞))
    let y : ℕ → ℝ := fun n ↦ |restrictPos x n|
    have hy0 : y 0 = 0 := by simp [y]
    have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ abs_nonneg _
    have hEq1 : modENorm (restrictPos x) = modENorm y :=
      le_antisymm (modENorm_mono fun n ↦ by simp [y]) (modENorm_mono fun n ↦ by simp [y])
    have hEq2 : tENorm (restrictPos x) = tENorm y :=
      le_antisymm (convexENorm_mono fun n ↦ by simp [y]) (convexENorm_mono fun n ↦ by simp [y])
    rw [hEq1, hEq2, modENorm_eq_iSup_mPlus hy0 hy_nonneg]
    refine iSup_le fun f ↦ iSup_le fun S ↦ iSup_le fun hf ↦ ?_
    have h6 := mPlus_hasBlocks_six hf
    refine (le_of_eq ?_).trans (h6.sum_le_tENorm y)
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hf.nonneg n) (hy_nonneg n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ENNReal.ofReal_mul (hf.nonneg n), ← ofReal_norm, Real.norm_eq_abs,
      abs_of_nonneg (hy_nonneg n)]

end Tsirelson
