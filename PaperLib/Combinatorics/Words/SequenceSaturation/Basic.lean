module

public import PaperLib.Combinatorics.Words.SequenceSaturation.Defs
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Extremal and Saturation Numbers for Sequence Saturation

Finiteness of the generalized Davenport–Schinzel extremal function `Ex(n, u)`, existence and
attainment of `Sat(n, u)` and `Ssat(n, u)`, pattern-isomorphism invariance, finite-alphabet
transport, and the Anand–Geneson–Kaustav–Tsai linear sequence saturation conjecture.

## Main declarations

* `Combinatorics.SequenceSaturation.exists_bound_isRSparse_of_avoidsSeq`: constructive bound on
  the length of any `r`-sparse `u`-free sequence over `Fin n`.
* `Combinatorics.SequenceSaturation.seqEx`, `Combinatorics.SequenceSaturation.seqSat`,
  `Combinatorics.SequenceSaturation.seqSsat`: extremal, saturation, and semisaturation functions.
* `Combinatorics.SequenceSaturation.bddAbove_seqEx_set`,
  `Combinatorics.SequenceSaturation.exists_isSeqSaturated`,
  `Combinatorics.SequenceSaturation.seqSsat_le_seqSat`,
  `Combinatorics.SequenceSaturation.seqSat_le_seqEx`: attainment and ordering inequalities.
* `Combinatorics.SequenceSaturation.SeqSatLinearConjecture`,
  `Combinatorics.SequenceSaturation.seqSatLinearConjecture_iff_forall_type`: canonical `Prop`
  formulation of the linear sequence saturation conjecture.

## References

* Shihan Kanungo, *Upper Bounds for Sequence Saturation*, arXiv:2512.17683 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.SequenceSaturation

open scoped List

/-! ### 1. Finiteness Bound for `r`-Sparse `u`-Free Words -/

/-- Elementary recursive upper bound on the length of an `r`-sparse `u`-free word over `Fin n`. -/
private def seqExBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | _, 0 => 0
  | l + 2, n + 1 => seqExBound (l + 1) (n + 1) + 1 + max (seqExBound (l + 2) n) (l + 1)

private theorem seqExBound_aux :
    ∀ l n : ℕ, ∀ {β : Type*} (u : List β), u.length = l → u ≠ [] →
      ∀ s : List (Fin n), IsRSparse (distinctLetterCount u) s → AvoidsSeq s u →
        s.length ≤ seqExBound l n
  | 0, _, _, u, hl, hne, _, _, _ => by
    exfalso; exact hne (List.eq_nil_of_length_eq_zero hl)
  | 1, _, _, u, hl, _, s, _, hav => by
    cases s with
    | nil => simp [seqExBound]
    | cons a t =>
      exfalso; apply hav
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hl
      subst hb
      exact ⟨[a], List.cons_sublist_cons.mpr (List.nil_sublist t),
        ⟨rfl, fun i j ↦ by simp [Fin.eq_zero i, Fin.eq_zero j]⟩⟩
  | _ + 2, 0, _, _, _, _, s, _, _ => by
    cases s with
    | nil => simp [seqExBound]
    | cons a _ => exact Fin.elim0 a
  | l + 2, n + 1, β, u, hl, _, s, hsp, hav => by
    classical
    have hne_u : u ≠ [] := List.ne_nil_of_length_eq_add_one hl
    let u₀ : List β := u.dropLast
    let a : β := u.getLast hne_u
    have hu_eq : u₀ ++ [a] = u := List.dropLast_append_getLast hne_u
    have hu₀_len : u₀.length = l + 1 := by
      have : (u₀ ++ [a]).length = l + 2 := hu_eq ▸ hl
      simp at this; omega
    have hu₀_ne : u₀ ≠ [] := List.ne_nil_of_length_eq_add_one hu₀_len
    rw [← hu_eq] at hsp hav
    by_cases ha_in : a ∈ u₀
    · have hrc : distinctLetterCount (u₀ ++ [a]) = distinctLetterCount u₀ := by
        simp only [distinctLetterCount_def]
        congr 1; ext x; simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
        exact ⟨fun h ↦ h.elim id (fun heq ↦ heq ▸ ha_in), Or.inl⟩
      have hrsp₀ : IsRSparse (distinctLetterCount u₀) s := hrc ▸ hsp
      by_cases hcont₀ : ContainsSeqCopy s u₀
      · have hex : ∃ k : ℕ, ContainsSeqCopy (s.take k) u₀ :=
          ⟨s.length, by simpa using hcont₀⟩
        let p := Nat.find hex
        have hp_spec : ContainsSeqCopy (s.take p) u₀ := Nat.find_spec hex
        have hp_le : p ≤ s.length := Nat.find_min' hex (by simpa using hcont₀)
        have hp_pos : 0 < p := by
          by_contra hp0
          have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
          rw [hpz, List.take_zero, containsSeqCopy_nil_left_iff] at hp_spec
          exact hu₀_ne hp_spec
        have hprev : AvoidsSeq (s.take (p - 1)) u₀ :=
          Nat.find_min hex (Nat.sub_lt hp_pos Nat.zero_lt_one)
        have hp_sub1 : (s.take (p - 1)).length ≤ seqExBound (l + 1) (n + 1) :=
          seqExBound_aux (l + 1) (n + 1) u₀ hu₀_len hu₀_ne (s.take (p - 1))
            (hrsp₀.take (p - 1)) hprev
        have hp_bound : p ≤ seqExBound (l + 1) (n + 1) + 1 := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_trans (Nat.sub_le p 1) hp_le)] at hp_sub1
          omega
        obtain ⟨f, hf, hsub⟩ := (containsSeqCopy_iff_exists_sublist_map_of_ne_nil hu₀_ne).mp hp_spec
        let c : Fin (n + 1) := f a
        have hc_not_drop : c ∉ s.drop p := fun hc_mem ↦ by
          apply hav
          rw [containsSeqCopy_iff_exists_sublist_map_of_ne_nil (by simp)]
          have hf' : Set.InjOn f {x | x ∈ u₀ ++ [a]} := by
            intro x hx y hy hxy
            simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx hy
            exact hf (hx.elim id (fun h ↦ h ▸ ha_in)) (hy.elim id (fun h ↦ h ▸ ha_in)) hxy
          refine ⟨f, hf', ?_⟩
          rw [List.map_append, List.map_singleton, ← List.take_append_drop p s]
          exact hsub.append (List.singleton_sublist.mpr hc_mem)
        have hdrop_len : (s.drop p).length ≤ seqExBound (l + 2) n := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have hdrop_nil : s.drop p = [] :=
              List.eq_nil_iff_forall_not_mem.mpr fun y hy ↦
                hc_not_drop ((Fin.ext (by omega) : c = y) ▸ hy)
            simp [hdrop_nil]
          · let f_drop : Fin (n + 1) → Fin n := fun x ↦
              if hx : x.val < c.val then ⟨x.val, by have := c.isLt; omega⟩
              else if hgt : c.val < x.val then ⟨x.val - 1, by have := x.isLt; omega⟩
              else ⟨0, hn⟩
            let s_drop' : List (Fin n) := (s.drop p).map f_drop
            have hinj_drop : Set.InjOn f_drop {x | x ∈ s.drop p} := fun x hx y hy hxy ↦ by
              have hxc : x.val ≠ c.val := fun h ↦ hc_not_drop (Fin.ext h ▸ hx)
              have hyc : y.val ≠ c.val := fun h ↦ hc_not_drop (Fin.ext h ▸ hy)
              have hval : (f_drop x).val = (f_drop y).val := congrArg Fin.val hxy
              dsimp only [f_drop] at hval
              split_ifs at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
            have hiso_drop : IsSeqIso (s.drop p) s_drop' := isSeqIso_of_injOn hinj_drop
            have hdrop_sp : IsRSparse (distinctLetterCount (u₀ ++ [a])) s_drop' :=
              (hsp.drop p).of_isSeqIso hiso_drop
            have hdrop_av : AvoidsSeq s_drop' (u₀ ++ [a]) := by
              rw [AvoidsSeq.congr_left hiso_drop.symm]
              exact hav.anti_sublist (List.drop_sublist p s)
            have hlen_sd : s_drop'.length = (s.drop p).length := by simp [s_drop']
            rw [← hlen_sd]
            exact seqExBound_aux (l + 2) n (u₀ ++ [a]) (by simp [hu₀_len]) (by simp)
              s_drop' hdrop_sp hdrop_av
        rw [← List.take_append_drop p s, List.length_append, List.length_take,
          Nat.min_eq_left hp_le]
        simp only [seqExBound]; omega
      · have hs_le := seqExBound_aux (l + 1) (n + 1) u₀ hu₀_len hu₀_ne s hrsp₀ hcont₀
        simp only [seqExBound]; omega
    · have hrc : distinctLetterCount (u₀ ++ [a]) = distinctLetterCount u₀ + 1 := by
        rw [distinctLetterCount_eq_toFinset_card, distinctLetterCount_eq_toFinset_card]
        have htf : (u₀ ++ [a]).toFinset = insert a u₀.toFinset := by
          ext x; simp
        rw [htf, Finset.card_insert_of_notMem (by simpa using ha_in)]
      have hrsp₀ : IsRSparse (distinctLetterCount u₀) s :=
        hsp.mono (by rw [hrc]; exact Nat.le_succ _)
      by_cases hcont₀ : ContainsSeqCopy s u₀
      · have hex : ∃ k : ℕ, ContainsSeqCopy (s.take k) u₀ :=
          ⟨s.length, by simpa using hcont₀⟩
        let p := Nat.find hex
        have hp_spec : ContainsSeqCopy (s.take p) u₀ := Nat.find_spec hex
        have hp_le : p ≤ s.length := Nat.find_min' hex (by simpa using hcont₀)
        have hp_pos : 0 < p := by
          by_contra hp0
          have hpz : p = 0 := Nat.eq_zero_of_not_pos hp0
          rw [hpz, List.take_zero, containsSeqCopy_nil_left_iff] at hp_spec
          exact hu₀_ne hp_spec
        have hprev : AvoidsSeq (s.take (p - 1)) u₀ :=
          Nat.find_min hex (Nat.sub_lt hp_pos Nat.zero_lt_one)
        have hp_sub1 : (s.take (p - 1)).length ≤ seqExBound (l + 1) (n + 1) :=
          seqExBound_aux (l + 1) (n + 1) u₀ hu₀_len hu₀_ne (s.take (p - 1))
            (hrsp₀.take (p - 1)) hprev
        have hp_bound : p ≤ seqExBound (l + 1) (n + 1) + 1 := by
          rw [List.length_take, Nat.min_eq_left (Nat.le_trans (Nat.sub_le p 1) hp_le)] at hp_sub1
          omega
        obtain ⟨f, hf, hsub⟩ := (containsSeqCopy_iff_exists_sublist_map_of_ne_nil hu₀_ne).mp hp_spec
        let T : Finset (Fin (n + 1)) := u₀.toFinset.image f
        have hT_sub : ∀ d ∈ s.drop p, d ∈ T := fun d hd ↦ by
          by_contra hdT
          apply hav
          rw [containsSeqCopy_iff_exists_sublist_map_of_ne_nil (by simp)]
          let f' : β → Fin (n + 1) := fun x ↦ if x = a then d else f x
          have hf' : Set.InjOn f' {x | x ∈ u₀ ++ [a]} := by
            intro x hx y hy hxy
            simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hx hy
            rcases hx with hx | rfl <;> rcases hy with hy | rfl
            · have hxn : x ≠ a := fun h ↦ ha_in (h ▸ hx)
              have hyn : y ≠ a := fun h ↦ ha_in (h ▸ hy)
              exact hf hx hy (by simpa [f', hxn, hyn] using hxy)
            · have hxn : x ≠ a := fun h ↦ ha_in (h ▸ hx)
              simp only [f', ↓reduceIte, hxn] at hxy
              exact absurd (hxy ▸ Finset.mem_image_of_mem f (List.mem_toFinset.mpr hx)) hdT
            · have hyn : y ≠ a := fun h ↦ ha_in (h ▸ hy)
              simp only [f', ↓reduceIte, hyn] at hxy
              exact absurd (hxy.symm ▸ Finset.mem_image_of_mem f (List.mem_toFinset.mpr hy)) hdT
            · rfl
          have hmap_u₀ : u₀.map f' = u₀.map f :=
            List.map_congr_left fun x hx ↦ by simp [f', show x ≠ a from fun h ↦ ha_in (h ▸ hx)]
          refine ⟨f', hf', ?_⟩
          rw [List.map_append, List.map_singleton, hmap_u₀, show f' a = d by simp [f'],
            ← List.take_append_drop p s]
          exact hsub.append (List.singleton_sublist.mpr hd)
        have hdrop_len : (s.drop p).length ≤ l + 1 := by
          by_contra hgt
          have hge : distinctLetterCount (u₀ ++ [a]) ≤ (s.drop p).length := by
            have hd0 : distinctLetterCount u₀ ≤ l + 1 :=
              (distinctLetterCount_le_length u₀).trans (le_of_eq hu₀_len)
            omega
          have hnd : ((s.drop p).take (distinctLetterCount (u₀ ++ [a]))).Nodup :=
            (hsp.drop p) 0
          have hsub_T : ((s.drop p).take (distinctLetterCount (u₀ ++ [a]))).toFinset ⊆ T := by
            intro x hx
            exact hT_sub x (List.mem_of_mem_take (List.mem_toFinset.mp hx))
          have hcard1 :
              ((s.drop p).take (distinctLetterCount (u₀ ++ [a]))).length ≤ T.card := by
            rw [← List.toFinset_card_of_nodup hnd]
            exact Finset.card_le_card hsub_T
          rw [List.length_take, Nat.min_eq_left hge, hrc] at hcard1
          have hT_card' : T.card ≤ distinctLetterCount u₀ := by
            rw [distinctLetterCount_eq_toFinset_card]
            exact Finset.card_image_le
          omega
        rw [← List.take_append_drop p s, List.length_append, List.length_take,
          Nat.min_eq_left hp_le]
        simp only [seqExBound]; omega
      · have hs_le := seqExBound_aux (l + 1) (n + 1) u₀ hu₀_len hu₀_ne s hrsp₀ hcont₀
        simp only [seqExBound]; omega

/-! ### 2. `seqEx`, `seqSat`, `seqSsat`, and Open Conjecture -/

section Functions

variable {α β γ : Type*}

/-- Every `r`-sparse `u`-free sequence on `Fin n` has length bounded uniformly in `(n, u)`
whenever `u ≠ []`. -/
theorem exists_bound_isRSparse_of_avoidsSeq {n : ℕ} {u : List β} (hu : u ≠ []) :
    ∃ B : ℕ, ∀ s : List (Fin n), IsRSparse (distinctLetterCount u) s → AvoidsSeq s u →
      s.length ≤ B :=
  ⟨seqExBound u.length n, fun s hsp hav ↦ seqExBound_aux u.length n u rfl hu s hsp hav⟩

/-- The generalized Davenport–Schinzel extremal function `Ex(n, u)` on `Fin n`. -/
noncomputable def seqEx (n : ℕ) (u : List β) : ℕ :=
  sSup {k : ℕ | ∃ s : List (Fin n), s.length = k ∧
    IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u}

theorem seqEx_def (n : ℕ) (u : List β) : seqEx n u =
    sSup {k : ℕ | ∃ s : List (Fin n), s.length = k ∧
      IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u} := rfl

/-- The sequence saturation function `Sat(n, u)` on `Fin n`. -/
noncomputable def seqSat (n : ℕ) (u : List β) : ℕ :=
  sInf {k : ℕ | ∃ s : List (Fin n), s.length = k ∧ IsSeqSaturated Set.univ u s}

theorem seqSat_def (n : ℕ) (u : List β) : seqSat n u =
    sInf {k : ℕ | ∃ s : List (Fin n), s.length = k ∧ IsSeqSaturated Set.univ u s} := rfl

/-- The sequence semisaturation function `Ssat(n, u)` on `Fin n`. -/
noncomputable def seqSsat (n : ℕ) (u : List β) : ℕ :=
  sInf {k : ℕ | ∃ s : List (Fin n), s.length = k ∧ IsSeqSemisaturated Set.univ u s}

theorem seqSsat_def (n : ℕ) (u : List β) : seqSsat n u =
    sInf {k : ℕ | ∃ s : List (Fin n), s.length = k ∧ IsSeqSemisaturated Set.univ u s} := rfl

theorem bddAbove_seqEx_set {n : ℕ} {u : List β} (hu : u ≠ []) :
    BddAbove {k : ℕ | ∃ s : List (Fin n), s.length = k ∧
      IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u} := by
  obtain ⟨B, hB⟩ := exists_bound_isRSparse_of_avoidsSeq (n := n) hu
  exact ⟨B, fun _ ⟨s, hs, hsp, hav⟩ ↦ hs ▸ hB s hsp hav⟩

theorem seqEx_set_nonempty {n : ℕ} {u : List β} (hu : u ≠ []) :
    ({k : ℕ | ∃ s : List (Fin n), s.length = k ∧
      IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u}).Nonempty :=
  ⟨0, [], rfl, isRSparse_nil _, avoidsSeq_nil_left_iff.mpr hu⟩

theorem length_le_seqEx {n : ℕ} {u : List β} (hu : u ≠ []) {s : List (Fin n)}
    (hsp : IsRSparse (distinctLetterCount u) s) (hav : AvoidsSeq s u) :
    s.length ≤ seqEx n u :=
  le_csSup (bddAbove_seqEx_set hu) ⟨s, rfl, hsp, hav⟩

/-- Attainment of `seqEx n u` for every nonempty pattern `u`. -/
theorem exists_isRSparse_avoidsSeq_length_eq_seqEx {n : ℕ} {u : List β} (hu : u ≠ []) :
    ∃ s : List (Fin n), s.length = seqEx n u ∧
      IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u :=
  Nat.sSup_mem (seqEx_set_nonempty hu) (bddAbove_seqEx_set hu)

/-- A maximum-length `r`-sparse `u`-free sequence is automatically `u`-saturated. -/
theorem isSeqSaturated_of_length_eq_seqEx {n : ℕ} {u : List β} (hu : u ≠ []) {s : List (Fin n)}
    (hlen : s.length = seqEx n u) (hsp : IsRSparse (distinctLetterCount u) s)
    (hav : AvoidsSeq s u) : IsSeqSaturated Set.univ u s := by
  refine ⟨⟨hsp, fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, hav⟩
  by_contra hboth
  push Not at hboth
  have hle := length_le_seqEx hu hboth.1 hboth.2
  rw [length_insertAt, hlen] at hle
  omega

/-- Every `n` and nonempty `u` admits a `u`-saturated sequence over `Fin n`. -/
theorem exists_isSeqSaturated {n : ℕ} {u : List β} (hu : u ≠ []) :
    ∃ s : List (Fin n), IsSeqSaturated Set.univ u s := by
  obtain ⟨s, hlen, hsp, hav⟩ := exists_isRSparse_avoidsSeq_length_eq_seqEx (n := n) hu
  exact ⟨s, isSeqSaturated_of_length_eq_seqEx hu hlen hsp hav⟩

/-- Any `u`-saturated sequence on `Fin n` yields an upper bound on `seqSat n u`. -/
theorem seqSat_le_length_of_isSeqSaturated {n : ℕ} {u : List β} {s : List (Fin n)}
    (hs : IsSeqSaturated Set.univ u s) : seqSat n u ≤ s.length :=
  Nat.sInf_le ⟨s, rfl, hs⟩

/-- Any `u`-semisaturated sequence on `Fin n` yields an upper bound on `seqSsat n u`. -/
theorem seqSsat_le_length_of_isSeqSemisaturated {n : ℕ} {u : List β} {s : List (Fin n)}
    (hs : IsSeqSemisaturated Set.univ u s) : seqSsat n u ≤ s.length :=
  Nat.sInf_le ⟨s, rfl, hs⟩

/-- Lower bound on `seqSat n u` whenever a `u`-saturated sequence exists on `Fin n`. -/
theorem le_seqSat_of_forall {n k : ℕ} {u : List β} (hu : u ≠ [])
    (hk : ∀ s : List (Fin n), IsSeqSaturated Set.univ u s → k ≤ s.length) :
    k ≤ seqSat n u := by
  obtain ⟨s₀, hs₀⟩ := exists_isSeqSaturated (n := n) hu
  exact le_csInf ⟨s₀.length, s₀, rfl, hs₀⟩ fun m ⟨s, hm, hs⟩ ↦ hm ▸ hk s hs

/-- Any `u`-saturated sequence on an alphabet `α` with `e : α ≃ Fin n` bounds `seqSat n u`. -/
theorem seqSat_le_length_of_isSeqSaturated_equiv {n : ℕ} (e : α ≃ Fin n)
    {u : List β} {s : List α} (hs : IsSeqSaturated Set.univ u s) :
    seqSat n u ≤ s.length := by
  have hs' := hs.map_equiv e (A₂ := Set.univ) (fun _ ↦ by simp)
  simpa using seqSat_le_length_of_isSeqSaturated hs'

/-- Any `u`-saturated sequence on a finite set `A : Set α` of cardinality `n` bounds `seqSat`. -/
theorem seqSat_le_length_of_isSeqSaturated_set {A : Set α} {u : List β} {s : List α}
    (hfin : A.Finite) (hs : IsSeqSaturated A u s) : seqSat A.ncard u ≤ s.length := by
  classical
  let F := hfin.toFinset
  have hF_card : F.card = A.ncard := by rw [← Set.ncard_coe_finset, hfin.coe_toFinset]
  let eF : ↥F ≃ Fin A.ncard := F.equivFin.trans (Fin.castOrderIso hF_card).toEquiv
  let eA : ↥A ≃ ↥F := Equiv.subtypeEquivRight fun x ↦ by simp [F]
  let eFin : ↥A ≃ Fin A.ncard := eA.trans eF
  let inc : ↥A → α := Subtype.val
  let s₀ : List ↥A :=
      s.attach.map fun x ↦ ⟨x.val, (isSeqSaturated_iff.mp hs).1.2.1 x.val x.property⟩
  have hattach : s₀.map inc = s := by simp [s₀, inc]
  have hlen_s₀ : s₀.length = s.length := by simp [s₀]
  have hiso_s : IsSeqIso s s₀ := by
    rw [← hattach]
    exact (isSeqIso_map_of_injective Subtype.val_injective _).symm
  have hsat_s : IsRSparse (distinctLetterCount u) s₀ :=
    (isSeqSaturated_iff.mp hs).1.1.of_isSeqIso hiso_s
  have hav_s : AvoidsSeq s₀ u :=
    (avoidsSeq_map_of_injOn (fun _ _ _ _ h ↦ Subtype.val_injective h)).mp
      (by rw [hattach]; exact (isSeqSaturated_iff.mp hs).2)
  have hs_sub : IsSeqSaturated (Set.univ : Set ↥A) u s₀ := by
    refine ⟨⟨hsat_s, fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, hav_s⟩
    let i' : Fin (s.length + 1) := Fin.cast (by rw [hlen_s₀]) i
    have hmap_ins : (insertAt s₀ i a).map inc = insertAt s i' a.val := by
      simp only [insertAt_def, List.map_append, List.map_cons, List.map_take, List.map_drop,
        hattach, i', inc, Fin.val_cast]
    have hstep := (isSeqSaturated_iff.mp hs).1.2.2 i' a.val a.property
    have hinj : Set.InjOn inc {x | x ∈ insertAt s₀ i a} :=
      fun _ _ _ _ h ↦ Subtype.val_injective h
    rcases hstep with hsp | hcont
    · left; exact fun hc ↦ hsp (hc.of_isSeqIso (hmap_ins ▸ isSeqIso_of_injOn hinj))
    · right; rwa [← hmap_ins, containsSeqCopy_map_of_injOn hinj] at hcont
  have hle := seqSat_le_length_of_isSeqSaturated_equiv eFin hs_sub
  simpa [s₀] using hle

/-- Attainment of `seqSat n u` for every nonempty pattern `u`. -/
theorem exists_isSeqSaturated_length_eq_seqSat {n : ℕ} {u : List β} (hu : u ≠ []) :
    ∃ s : List (Fin n), s.length = seqSat n u ∧ IsSeqSaturated Set.univ u s := by
  obtain ⟨s₀, hs₀⟩ := exists_isSeqSaturated (n := n) hu
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ s : List (Fin n), s.length = k ∧ IsSeqSaturated Set.univ u s})
    ⟨s₀.length, s₀, rfl, hs₀⟩

theorem seqSsat_le_seqSat {n : ℕ} {u : List β} (hu : u ≠ []) : seqSsat n u ≤ seqSat n u := by
  obtain ⟨s, hlen, hs⟩ := exists_isSeqSaturated_length_eq_seqSat (n := n) hu
  exact hlen ▸ seqSsat_le_length_of_isSeqSemisaturated hs.1

theorem seqSat_le_seqEx {n : ℕ} {u : List β} (hu : u ≠ []) : seqSat n u ≤ seqEx n u := by
  obtain ⟨s, hlen, hsp, hav⟩ := exists_isRSparse_avoidsSeq_length_eq_seqEx (n := n) hu
  exact hlen ▸
    seqSat_le_length_of_isSeqSaturated (isSeqSaturated_of_length_eq_seqEx hu hlen hsp hav)

@[simp]
theorem seqSat_zero (u : List β) : seqSat 0 u = 0 := by
  by_cases hu : u = []
  · subst hu
    refine Nat.eq_zero_of_le_zero (le_of_not_gt fun hpos ↦ ?_)
    have hne := Nat.nonempty_of_pos_sInf hpos
    obtain ⟨s, _, _, hav⟩ := Nat.sInf_mem hne
    cases s with
    | nil => exact hav (containsSeqCopy_nil_right [])
    | cons a _ => exact Fin.elim0 a
  · exact Nat.eq_zero_of_le_zero <| seqSat_le_length_of_isSeqSaturated
      ⟨⟨isRSparse_nil _, fun _ hx ↦ by simp at hx, fun _ a _ ↦ Fin.elim0 a⟩,
       avoidsSeq_nil_left_iff.mpr hu⟩

theorem seqEx_congr {n : ℕ} {u₁ : List β} {u₂ : List γ} (h : IsSeqIso u₁ u₂) :
    seqEx n u₁ = seqEx n u₂ := by
  simp only [seqEx, h.distinctLetterCount_eq, AvoidsSeq.congr_right h]

theorem seqSat_congr {n : ℕ} {u₁ : List β} {u₂ : List γ} (h : IsSeqIso u₁ u₂) :
    seqSat n u₁ = seqSat n u₂ := by
  simp only [seqSat, IsSeqSaturated.congr_pattern h]

theorem seqSsat_congr {n : ℕ} {u₁ : List β} {u₂ : List γ} (h : IsSeqIso u₁ u₂) :
    seqSsat n u₁ = seqSsat n u₂ := by
  simp only [seqSsat, IsSeqSemisaturated.congr_pattern h]

theorem seqSat_reverse {n : ℕ} (u : List β) : seqSat n u.reverse = seqSat n u := by
  by_cases hu : u = []
  · subst hu; simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨s, hlen, hs⟩ := exists_isSeqSaturated_length_eq_seqSat (n := n) hu
      rw [← hlen, ← List.length_reverse]
      exact seqSat_le_length_of_isSeqSaturated hs.reverse
    · obtain ⟨s, hlen, hs⟩ :=
        exists_isSeqSaturated_length_eq_seqSat (n := n) (List.reverse_ne_nil_iff.mpr hu)
      have hs' := hs.reverse
      rw [List.reverse_reverse] at hs'
      rw [← hlen, ← List.length_reverse]
      exact seqSat_le_length_of_isSeqSaturated hs'

/-- Every `u : List β` is sequence-isomorphic to a list over `ℕ`. -/
theorem exists_isSeqIso_nat (u : List β) : ∃ u' : List ℕ, IsSeqIso u u' := by
  classical
  let L := u.dedup
  let f : β → ℕ := fun x ↦ L.idxOf x
  have hinj : Set.InjOn f {x | x ∈ u} := fun x hx y hy hxy ↦ by
    have hxL : x ∈ L := List.mem_dedup.mpr hx
    have hyL : y ∈ L := List.mem_dedup.mpr hy
    have hidx : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hxL
    have hidy : L.idxOf y < L.length := List.idxOf_lt_length_iff.mpr hyL
    have heqx : L[L.idxOf x]'hidx = x := List.getElem_idxOf hidx
    have heqy : L[L.idxOf y]'hidy = y := List.getElem_idxOf hidy
    have hidx_eq : L.idxOf x = L.idxOf y := hxy
    calc x = L[L.idxOf x]'hidx := heqx.symm
      _ = L[L.idxOf y]'hidy := by congr 1
      _ = y := heqy
  exact ⟨u.map f, isSeqIso_of_injOn hinj⟩

/-- **Linear Sequence Saturation Conjecture** (Anand–Geneson–Kaustav–Tsai 2025): for every
sequence `u`, $\Sat(n, u) = O(n)$ as $n \to \infty$. Defined strictly as a `Prop` predicate. -/
def SeqSatLinearConjecture : Prop :=
  ∀ u : List ℕ, (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))

theorem seqSatLinearConjecture_def :
    SeqSatLinearConjecture =
      ∀ u : List ℕ, (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := rfl

@[simp, grind =]
theorem seqSatLinearConjecture_iff :
    SeqSatLinearConjecture ↔
      ∀ u : List ℕ, (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Characterization of `SeqSatLinearConjecture` across arbitrary alphabet types `β : Type*`. -/
theorem seqSatLinearConjecture_iff_forall_type :
    SeqSatLinearConjecture ↔
      ∀ {β : Type*} (u : List β),
        (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [seqSatLinearConjecture_iff]
  refine ⟨fun h β u ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u', hiso⟩ := exists_isSeqIso_nat u
    have heq : (fun n : ℕ ↦ (seqSat n u : ℝ)) = (fun n : ℕ ↦ (seqSat n u' : ℝ)) := by
      ext n; exact congrArg Nat.cast (seqSat_congr hiso)
    rw [heq]
    exact h u'
  · have hiso := isSeqIso_map_of_injective ULift.up_injective u
    have heq : (fun n : ℕ ↦ (seqSat n u : ℝ)) =
        (fun n : ℕ ↦ (seqSat n (u.map ULift.up) : ℝ)) := by
      ext n; exact congrArg Nat.cast (seqSat_congr hiso)
    rw [heq]
    exact h (u.map ULift.up)

/-- Equivalence between `O(n)` growth of `f : ℕ → ℕ` (with `f 0 = 0`) and a uniform linear bound
`∃ C : ℕ, ∀ n : ℕ, f n ≤ C * n`. -/
theorem isBigO_nat_iff_exists_linear_bound {f : ℕ → ℕ} (hf0 : f 0 = 0) :
    ((fun n : ℕ ↦ (f n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ↔
      ∃ C : ℕ, ∀ n : ℕ, f n ≤ C * n := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.bound
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
    let M := (Finset.range (max N 1)).sup f
    let K := Nat.ceil (max c 0) + M
    refine ⟨K, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf0]
    · by_cases hlt : n < max N 1
      · have hleM : f n ≤ M := Finset.le_sup (Finset.mem_range.mpr hlt)
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
        calc f n ≤ M := hleM
          _ ≤ K := Nat.le_add_left _ _
          _ = K * 1 := (Nat.mul_one K).symm
          _ ≤ K * n := Nat.mul_le_mul_left K hn1
      · have hn_ge : N ≤ n := le_trans (le_max_left N 1) (Nat.le_of_not_lt hlt)
        have hbn := hN n hn_ge
        rw [Real.norm_natCast, Real.norm_natCast] at hbn
        have hceil : (c : ℝ) ≤ (Nat.ceil (max c 0) : ℝ) :=
          (le_max_left c 0).trans (Nat.le_ceil _)
        have hreal : (f n : ℝ) ≤ ((K : ℕ) : ℝ) * (n : ℝ) := by
          have hk_le : (Nat.ceil (max c 0) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_add_right _ M
          exact hbn.trans (mul_le_mul_of_nonneg_right (hceil.trans hk_le) (Nat.cast_nonneg n))
        exact_mod_cast hreal
  · rintro ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_natCast, Real.norm_natCast]
    exact_mod_cast hC n

end Functions

end Combinatorics.SequenceSaturation
