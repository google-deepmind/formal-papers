module

public import PaperLib.GroupTheory.Perm.Bruhat
public import PaperLib.GroupTheory.Perm.BruhatCover

/-!
# The $m$-Bruhat Order, Pieri Relation, Cyclic Pieri Permutations, and Left-Descent Dichotomy

Domain-agnostic Coxeter-combinatorial infrastructure on `Equiv.Perm (Fin n)` equipped with
`TauCeti.permCoxeterSystem n`, parameterized by a cut position $m \in \mathbb{N}$ separating
indices $a < m$ from $b \ge m$: $m$-Bruhat covers and partial order (`KBruhatCover`, `KBruhatLE`),
the Pieri distinct-endpoint relation (`PieriKBruhat`) and Sottile's decreasing-index
characterization, Sottile support sets (`pieriSupport`, `pieriRevSupport`), cyclic Pieri
permutations (`pieriCycle`) with their strong Bruhat criterion, and the exact five-case
left-descent dichotomy (`pieriKBruhat_left_dichotomy`).

## Main declarations

- `Equiv.Perm.KBruhatCover`, `Equiv.Perm.kBruhatCover_def`, `Equiv.Perm.kBruhatCover_iff`,
  `Equiv.Perm.kBruhatCover_iff_bruhatCover`, `Equiv.Perm.KBruhatCover.length_eq`,
  `Equiv.Perm.KBruhatCover.bruhatLE`, `Equiv.Perm.KBruhatCover.unique_swap`.
- `Equiv.Perm.KBruhatLE`, `Equiv.Perm.kBruhatLE_def`, `Equiv.Perm.kBruhatLE_iff_exists_list`,
  `Equiv.Perm.KBruhatLE.refl`, `Equiv.Perm.KBruhatLE.trans`, `Equiv.Perm.KBruhatLE.bruhatLE`,
  `Equiv.Perm.KBruhatLE.length_le`, `Equiv.Perm.KBruhatLE.antisymm`,
  `Equiv.Perm.KBruhatLE.apply_le_of_lt`, `Equiv.Perm.KBruhatLE.le_apply_of_le`,
  `Equiv.Perm.KBruhatLE.card_decreasing_le`.
- `Equiv.Perm.PieriKBruhat`, `Equiv.Perm.pieriKBruhat_def`, `Equiv.Perm.PieriKBruhat.refl`,
  `Equiv.Perm.PieriKBruhat.kBruhatLE`, `Equiv.Perm.PieriKBruhat.bruhatLE`,
  `Equiv.Perm.PieriKBruhat.length_le`, `Equiv.Perm.PieriKBruhat.step_length_eq`,
  `Equiv.Perm.PieriKBruhat.mem_snd_iff_gt`, `Equiv.Perm.PieriKBruhat.card_decreasing_eq`,
  `Equiv.Perm.pieriKBruhat_iff_kBruhatLE_and_card_decreasing`.
- `Equiv.Perm.pieriSupport`, `Equiv.Perm.pieriRevSupport`,
  `Equiv.Perm.card_pieriSupport_of_pieriKBruhat`,
  `Equiv.Perm.card_pieriRevSupport_of_pieriKBruhat`,
  `Equiv.Perm.apply_mem_pieriSupport_of_pieriKBruhat`,
  `Equiv.Perm.le_max_prefix_of_mem_pieriSupport`,
  `Equiv.Perm.exists_lt_m_le_iff_exists_mem_pieriSupport`,
  `Equiv.Perm.exists_lt_m_le_iff_exists_mem_pieriRevSupport`.
- `Equiv.Perm.pieriCycle`, `Equiv.Perm.pieriCycle_zero`, `Equiv.Perm.pieriCycle_one`,
  `Equiv.Perm.pieriCycle_length`, `Equiv.Perm.pieriCycle_bruhatLE_iff`,
  `Equiv.Perm.pieriCycle_bruhatLE_iff_pieriRevSupport_filter_nonempty`.
- `Equiv.Perm.pieriKBruhat_left_dichotomy`, `Equiv.Perm.pieriRevSupport_image_conj_revPerm_eq`.
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup PaperLib.GroupTheory.Perm

namespace Equiv.Perm

/-! ### Section 1: $m$-Bruhat Covering Steps (`KBruhatCover`) -/

section KBruhatCover

variable {n : ℕ}

/-- An **$m$-Bruhat covering step** $w \lessdot_m u$ in `Equiv.Perm (Fin n)`: there exist
$a, b \in \mathrm{Fin}\,n$ with $a < m \le b$ such that $u = w \cdot (a\,b)$ and
$\ell(u) = \ell(w) + 1$. -/
def KBruhatCover (m : ℕ) (w u : Perm (Fin n)) : Prop :=
  ∃ a b : Fin n, a.val < m ∧ m ≤ b.val ∧ u = w * Equiv.swap a b ∧
    (permCoxeterSystem n).length u = (permCoxeterSystem n).length w + 1

theorem kBruhatCover_def (m : ℕ) (w u : Perm (Fin n)) :
    KBruhatCover m w u ↔
      ∃ a b : Fin n, a.val < m ∧ m ≤ b.val ∧ u = w * Equiv.swap a b ∧
        (permCoxeterSystem n).length u = (permCoxeterSystem n).length w + 1 := Iff.rfl

/-- **Björner–Brenti characterization of $m$-Bruhat covers**: $w \lessdot_m u$ iff
$u = w \cdot (a\,b)$ for some $a < m \le b$ with $w(a) < w(b)$ and no $k \in (a, b)$ satisfying
$w(a) < w(k) < w(b)$. -/
theorem kBruhatCover_iff {m : ℕ} {w u : Perm (Fin n)} :
    KBruhatCover m w u ↔
      ∃ a b : Fin n, a.val < m ∧ m ≤ b.val ∧ u = w * Equiv.swap a b ∧ w a < w b ∧
        ∀ k : Fin n, a < k → k < b → ¬ (w a < w k ∧ w k < w b) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl, hlen⟩
    have hab : a < b := Fin.lt_def.mpr (by omega)
    have hwab : w a < w b := (permCoxeterSystem_length_lt_mul_swap_iff w hab).mp (by omega)
    have hshift := permCoxeterSystem_length_mul_swap_of_lt w hab hwab
    have hc : (Finset.univ.filter fun k : Fin n ↦
        a < k ∧ k < b ∧ w a < w k ∧ w k < w b).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
    exact ⟨a, b, ha, hb, rfl, hwab, fun k hak hkb h ↦ hc (Finset.mem_univ k) ⟨hak, hkb, h.1, h.2⟩⟩
  · rintro ⟨a, b, ha, hb, rfl, hwab, hnobet⟩
    have hab : a < b := Fin.lt_def.mpr (by omega)
    have hc : (Finset.univ.filter fun k : Fin n ↦
        a < k ∧ k < b ∧ w a < w k ∧ w k < w b).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ⟨h1, h2, h3, h4⟩ ↦
        hnobet k h1 h2 ⟨h3, h4⟩)
    have hshift := permCoxeterSystem_length_mul_swap_of_lt w hab hwab
    rw [hc, mul_zero, add_zero] at hshift; exact ⟨a, b, ha, hb, rfl, hshift⟩

/-- An $m$-Bruhat cover is a strong Bruhat cover via a transposition crossing the cut $m$. -/
theorem kBruhatCover_iff_bruhatCover {m : ℕ} {w u : Perm (Fin n)} :
    KBruhatCover m w u ↔
      (permCoxeterSystem n).BruhatLE w u ∧
      (permCoxeterSystem n).length u = (permCoxeterSystem n).length w + 1 ∧
      ∃ a b : Fin n, a.val < m ∧ m ≤ b.val ∧ u = w * Equiv.swap a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hlen, a, b, ha, hb, heq⟩ ↦ ⟨a, b, ha, hb, heq, hlen⟩⟩
  obtain ⟨a, b, ha, hb, rfl, hwab, hnobet⟩ := kBruhatCover_iff.mp h
  obtain ⟨hle, hlen⟩ := permCoxeterSystem_bruhatCover_iff.mpr
    ⟨a, b, Fin.lt_def.mpr (by omega), rfl, hwab, hnobet⟩
  exact ⟨hle, hlen.symm, a, b, ha, hb, rfl⟩

theorem KBruhatCover.length_eq {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatCover m w u) :
    (permCoxeterSystem n).length u = (permCoxeterSystem n).length w + 1 :=
  (kBruhatCover_iff_bruhatCover.mp h).2.1

theorem KBruhatCover.bruhatLE {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatCover m w u) :
    (permCoxeterSystem n).BruhatLE w u := (kBruhatCover_iff_bruhatCover.mp h).1

/-- The endpoints $(a, b)$ with $a < m \le b$ witnessing an $m$-Bruhat cover are unique. -/
theorem KBruhatCover.unique_swap {m : ℕ} {w : Perm (Fin n)} {a b a' b' : Fin n}
    (ha : a.val < m) (hb : m ≤ b.val) (ha' : a'.val < m) (hb' : m ≤ b'.val)
    (h : w * Equiv.swap a b = w * Equiv.swap a' b') : a = a' ∧ b = b' :=
  eq_of_mul_swap_eq_mul_swap (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) h

/-- An $m$-Bruhat cover weakly increases every value at indices $a < m$. -/
theorem KBruhatCover.apply_le_of_lt {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatCover m w u)
    {x : Fin n} (hx : x.val < m) : w x ≤ u x := by
  obtain ⟨a, b, _, hb, rfl, hwab, _⟩ := kBruhatCover_iff.mp h; rw [mul_apply]
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left]; exact hwab.le
  · rw [Equiv.swap_apply_of_ne_of_ne hxa (fun h' ↦ by subst h'; omega)]

/-- An $m$-Bruhat cover weakly decreases every value at indices $b \ge m$. -/
theorem KBruhatCover.le_apply_of_le {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatCover m w u)
    {y : Fin n} (hy : m ≤ y.val) : u y ≤ w y := by
  obtain ⟨a, b, ha, _, rfl, hwab, _⟩ := kBruhatCover_iff.mp h; rw [mul_apply]
  by_cases hyb : y = b
  · subst hyb; rw [Equiv.swap_apply_right]; exact hwab.le
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h' ↦ by subst h'; omega) hyb]

end KBruhatCover

/-! ### Internal chain API for saturated $m$-Bruhat chains -/

section ChainHelpers

variable {n : ℕ}

private def swapProd (L : List (Fin n × Fin n)) : Perm (Fin n) :=
  (L.map fun p ↦ Equiv.swap p.1 p.2).prod

private theorem swapProd_nil : swapProd ([] : List (Fin n × Fin n)) = 1 := rfl
private theorem swapProd_cons (p : Fin n × Fin n) (L : List (Fin n × Fin n)) :
    swapProd (p :: L) = Equiv.swap p.1 p.2 * swapProd L := by simp [swapProd]
private theorem swapProd_append (L₁ L₂ : List (Fin n × Fin n)) :
    swapProd (L₁ ++ L₂) = swapProd L₁ * swapProd L₂ := by simp [swapProd]
private theorem swapProd_singleton (p : Fin n × Fin n) :
    swapProd [p] = Equiv.swap p.1 p.2 := by simp [swapProd]
private theorem swapProd_take_succ {L : List (Fin n × Fin n)} {i : ℕ} (hi : i < L.length) :
    swapProd (L.take (i + 1)) = swapProd (L.take i) * Equiv.swap L[i].1 L[i].2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, swapProd_append,
    swapProd_singleton]

private def IsKBruhatChain (m : ℕ) (w : Perm (Fin n)) (L : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val) ∧
  ∀ i : ℕ, i < L.length →
    (permCoxeterSystem n).length (w * swapProd (L.take (i + 1))) =
      (permCoxeterSystem n).length (w * swapProd (L.take i)) + 1

private theorem isKBruhatChain_nil (m : ℕ) (w : Perm (Fin n)) : IsKBruhatChain m w [] :=
  ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
private theorem isKBruhatChain_cons_iff {m : ℕ} {w : Perm (Fin n)} {p : Fin n × Fin n}
    {L : List (Fin n × Fin n)} :
    IsKBruhatChain m w (p :: L) ↔
      p.1.val < m ∧ m ≤ p.2.val ∧
      (permCoxeterSystem n).length (w * Equiv.swap p.1 p.2) = (permCoxeterSystem n).length w + 1 ∧
      IsKBruhatChain m (w * Equiv.swap p.1 p.2) L := by
  constructor
  · rintro ⟨hmem, hlen⟩
    have h0 := hlen 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, swapProd_nil, swapProd_cons, mul_one] at h0
    refine ⟨(hmem p List.mem_cons_self).1, (hmem p List.mem_cons_self).2, h0,
      fun q hq ↦ hmem q (List.mem_cons_of_mem p hq), fun i hi ↦ ?_⟩
    simpa only [List.take_succ_cons, swapProd_cons, mul_assoc] using
      hlen (i + 1) (by simpa using Nat.add_lt_add_right hi 1)
  · rintro ⟨hp1, hp2, h0, hmem, hlen⟩
    refine ⟨fun q hq ↦ (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hp1, hp2⟩) (hmem q), fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa [List.take_succ_cons, swapProd_nil, swapProd_cons] using h0
    | succ i =>
      simpa only [List.take_succ_cons, swapProd_cons, mul_assoc] using hlen i (by simpa using hi)
private theorem isKBruhatChain_singleton_iff {m : ℕ} {w : Perm (Fin n)} {p : Fin n × Fin n} :
    IsKBruhatChain m w [p] ↔
      p.1.val < m ∧ m ≤ p.2.val ∧
      (permCoxeterSystem n).length (w * Equiv.swap p.1 p.2) =
        (permCoxeterSystem n).length w + 1 := by simp [isKBruhatChain_cons_iff, isKBruhatChain_nil]
private theorem isKBruhatChain_append_iff {m : ℕ} {w : Perm (Fin n)}
    {L₁ L₂ : List (Fin n × Fin n)} :
    IsKBruhatChain m w (L₁ ++ L₂) ↔
      IsKBruhatChain m w L₁ ∧ IsKBruhatChain m (w * swapProd L₁) L₂ := by
  induction L₁ generalizing w with
  | nil => simp [isKBruhatChain_nil, swapProd_nil]
  | cons p L₁ ih =>
    rw [List.cons_append, isKBruhatChain_cons_iff, isKBruhatChain_cons_iff, ih, swapProd_cons,
      mul_assoc]; tauto
private theorem isKBruhatChain_take {m : ℕ} {w : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hL : IsKBruhatChain m w L) (k : ℕ) : IsKBruhatChain m w (L.take k) :=
  (isKBruhatChain_append_iff.mp (by rwa [List.take_append_drop])).1
private theorem isKBruhatChain_cover_step {m : ℕ} {w : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hL : IsKBruhatChain m w L) {i : ℕ} (hi : i < L.length) :
    KBruhatCover m (w * swapProd (L.take i)) (w * swapProd (L.take (i + 1))) :=
  ⟨L[i].1, L[i].2, (hL.1 _ (List.getElem_mem hi)).1, (hL.1 _ (List.getElem_mem hi)).2,
    by rw [swapProd_take_succ hi, mul_assoc], hL.2 i hi⟩
private theorem isKBruhatChain_length_take {m : ℕ} {w : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hL : IsKBruhatChain m w L) {i : ℕ} (hi : i ≤ L.length) :
    (permCoxeterSystem n).length (w * swapProd (L.take i)) =
      (permCoxeterSystem n).length w + i := by
  induction i with
  | zero => simp [swapProd_nil]
  | succ i ih => rw [hL.2 i hi, ih (Nat.le_of_succ_le hi), add_assoc]
private theorem isKBruhatChain_length {m : ℕ} {w : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hL : IsKBruhatChain m w L) :
    (permCoxeterSystem n).length (w * swapProd L) = (permCoxeterSystem n).length w + L.length := by
  simpa using isKBruhatChain_length_take hL le_rfl
private theorem isKBruhatChain_apply_eq_of_not_mem_snd {m : ℕ} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L) {b : Fin n} (hb : m ≤ b.val)
    (hnot : b ∉ L.map Prod.snd) : (w * swapProd L) b = w b := by
  induction L generalizing w with
  | nil => simp [swapProd_nil]
  | cons p L ih =>
    obtain ⟨hp1, _, _, htail⟩ := isKBruhatChain_cons_iff.mp hL
    have hbp : b ≠ p.2 := fun h ↦ hnot (List.mem_map.mpr ⟨p, List.mem_cons_self, h.symm⟩)
    rw [swapProd_cons, ← mul_assoc, ih htail (fun h ↦ hnot (List.mem_cons_of_mem p.2 h)),
      mul_apply, Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) hbp]
private theorem isKBruhatChain_le_apply_of_le {m : ℕ} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L) {b : Fin n} (hb : m ≤ b.val) :
    (w * swapProd L) b ≤ w b := by
  induction L generalizing w with
  | nil => simp [swapProd_nil]
  | cons p L ih =>
    obtain ⟨hp1, hp2, hlen, htail⟩ := isKBruhatChain_cons_iff.mp hL
    have hcov : KBruhatCover m w (w * Equiv.swap p.1 p.2) := ⟨p.1, p.2, hp1, hp2, rfl, hlen⟩
    rw [swapProd_cons, ← mul_assoc]; exact (ih htail).trans (hcov.le_apply_of_le hb)
private theorem isKBruhatChain_mem_snd_iff_gt {m : ℕ} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L) {b : Fin n} (hb : m ≤ b.val) :
    b ∈ L.map Prod.snd ↔ (w * swapProd L) b < w b := by
  refine ⟨fun hmem ↦ ?_, fun hlt ↦ by_contra fun hnot ↦
    hlt.ne (isKBruhatChain_apply_eq_of_not_mem_snd hL hb hnot)⟩
  obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hmem; obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
  obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp hL
  obtain ⟨hp1, hp2, hlen, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; set w₁ := w * swapProd L₁
  obtain ⟨a', b', ha', hb', heq, hlt, _⟩ :=
    kBruhatCover_iff.mp (⟨p.1, p.2, hp1, hp2, rfl, hlen⟩ : KBruhatCover m w₁ _)
  obtain ⟨rfl, rfl⟩ := KBruhatCover.unique_swap hp1 hp2 ha' hb' heq
  have h2 : (w₁ * Equiv.swap p.1 p.2) p.2 < w₁ p.2 := by simpa [mul_apply] using hlt
  have heq' : w * swapProd (L₁ ++ p :: L₂) = w₁ * Equiv.swap p.1 p.2 * swapProd L₂ := by
    simp [w₁, swapProd_append, swapProd_cons, mul_assoc]
  rw [heq']
  exact ((isKBruhatChain_le_apply_of_le hL₂ hb).trans_lt h2).trans_le
    (isKBruhatChain_le_apply_of_le hL₁ hb)
private theorem isKBruhatChain_decreasing_finset_eq {m : ℕ} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L) :
    (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ (w * swapProd L) b < w b) =
      (L.map Prod.snd).toFinset := by
  ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  refine ⟨fun ⟨hb, hlt⟩ ↦ (isKBruhatChain_mem_snd_iff_gt hL hb).mpr hlt, fun hmem ↦ ?_⟩
  obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hmem
  exact ⟨(hL.1 p hpL).2, (isKBruhatChain_mem_snd_iff_gt hL (hL.1 p hpL).2).mp hmem⟩
private theorem exists_first_snd {L : List (Fin n × Fin n)} {b : Fin n} (hb : b ∈ L.map Prod.snd) :
    ∃ (L₁ : List (Fin n × Fin n)) (a : Fin n) (L₂ : List (Fin n × Fin n)),
      L = L₁ ++ (a, b) :: L₂ ∧ b ∉ L₁.map Prod.snd := by
  induction L with
  | nil => simp at hb
  | cons q L ih =>
    rcases q with ⟨a, c⟩
    by_cases hcb : c = b
    · subst hcb; exact ⟨[], a, L, rfl, by simp⟩
    · obtain ⟨L₁, a', L₂, rfl, hnot⟩ := ih ((List.mem_cons.mp hb).resolve_left (Ne.symm hcb))
      exact ⟨(a, c) :: L₁, a', L₂, rfl, by simp [hnot, Ne.symm hcb]⟩
private theorem nodup_split_of_mem_snd {L : List (Fin n × Fin n)}
    (hnd : (L.map Prod.snd).Nodup) {b : Fin n} (hb : b ∈ L.map Prod.snd) :
    ∃ (L₁ : List (Fin n × Fin n)) (a : Fin n) (L₂ : List (Fin n × Fin n)),
      L = L₁ ++ (a, b) :: L₂ ∧ b ∉ L₁.map Prod.snd ∧ b ∉ L₂.map Prod.snd := by
  obtain ⟨⟨a, c⟩, hpL, hcb⟩ := List.mem_map.mp hb; dsimp only at hcb; subst hcb
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
  obtain ⟨hnot, _⟩ := List.nodup_cons.mp (List.nodup_middle.mp (by simpa using hnd))
  exact ⟨L₁, a, L₂, rfl, fun h ↦ hnot (List.mem_append_left _ h),
    fun h ↦ hnot (List.mem_append_right _ h)⟩
private theorem nodup_snd_insert_middle {L₁ L₂ : List (Fin n × Fin n)} {p q : Fin n × Fin n}
    (hnd : ((L₁ ++ p :: L₂).map Prod.snd).Nodup) (hq : q.2 ∉ (L₁ ++ p :: L₂).map Prod.snd) :
    ((L₁ ++ p :: q :: L₂).map Prod.snd).Nodup := by
  have h1 : (L₁ ++ p :: q :: L₂).map Prod.snd =
      (L₁.map Prod.snd ++ [p.2]) ++ q.2 :: L₂.map Prod.snd := by simp
  rw [h1, List.nodup_middle]; exact List.nodup_cons.mpr ⟨by simpa using hq, by simpa using hnd⟩
private theorem nodup_snd_delete_middle {L₁ L₂ : List (Fin n × Fin n)} {p : Fin n × Fin n}
    (hnd : ((L₁ ++ p :: L₂).map Prod.snd).Nodup) :
    ((L₁ ++ L₂).map Prod.snd).Nodup ∧ p.2 ∉ (L₁ ++ L₂).map Prod.snd := by
  obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp (List.nodup_middle.mp (by simpa using hnd))
  exact ⟨by simpa using hrest, by simpa using hnot⟩

end ChainHelpers

/-! ### Section 2: The $m$-Bruhat Partial Order (`KBruhatLE`) -/

section KBruhatLE

variable {n : ℕ}

/-- The **$m$-Bruhat order** $w \le_m u$ on `Equiv.Perm (Fin n)`: the reflexive transitive closure
of the $m$-Bruhat covering relation `KBruhatCover m`. -/
def KBruhatLE (m : ℕ) (w u : Perm (Fin n)) : Prop := Relation.ReflTransGen (KBruhatCover m) w u

theorem kBruhatLE_def (m : ℕ) (w u : Perm (Fin n)) :
    KBruhatLE m w u ↔ Relation.ReflTransGen (KBruhatCover m) w u := Iff.rfl

@[refl] theorem KBruhatLE.refl (m : ℕ) (w : Perm (Fin n)) : KBruhatLE m w w :=
  Relation.ReflTransGen.refl

theorem KBruhatLE.single {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatCover m w u) :
    KBruhatLE m w u := Relation.ReflTransGen.single h

@[trans] theorem KBruhatLE.trans {m : ℕ} {w v u : Perm (Fin n)}
    (h₁ : KBruhatLE m w v) (h₂ : KBruhatLE m v u) : KBruhatLE m w u :=
  Relation.ReflTransGen.trans h₁ h₂

/-- The $m$-Bruhat order refines strong Bruhat order. -/
theorem KBruhatLE.bruhatLE {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatLE m w u) :
    (permCoxeterSystem n).BruhatLE w u := by
  induction h with
  | refl => exact (permCoxeterSystem n).bruhatLE_refl w
  | tail _ hcov ih => exact ih.trans hcov.bruhatLE

/-- If $w \le_m u$, then $\ell(w) \le \ell(u)$. -/
theorem KBruhatLE.length_le {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatLE m w u) :
    (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length u := h.bruhatLE.length_le

/-- The $m$-Bruhat order is antisymmetric. -/
theorem KBruhatLE.antisymm {m : ℕ} {w u : Perm (Fin n)}
    (h₁ : KBruhatLE m w u) (h₂ : KBruhatLE m u w) : w = u := h₁.bruhatLE.antisymm h₂.bruhatLE

/-- Monotonicity below the cut: if $w \le_m u$ and $a < m$, then $w(a) \le u(a)$. -/
theorem KBruhatLE.apply_le_of_lt {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatLE m w u)
    {a : Fin n} (ha : a.val < m) : w a ≤ u a := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcov ih => exact ih.trans (hcov.apply_le_of_lt ha)

/-- Monotonicity at or above the cut: if $w \le_m u$ and $m \le b$, then $u(b) \le w(b)$. -/
theorem KBruhatLE.le_apply_of_le {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatLE m w u)
    {b : Fin n} (hb : m ≤ b.val) : u b ≤ w b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcov ih => exact (hcov.le_apply_of_le hb).trans ih

private theorem kBruhatLE_iff_exists_isKBruhatChain {m : ℕ} {w u : Perm (Fin n)} :
    KBruhatLE m w u ↔ ∃ L : List (Fin n × Fin n), IsKBruhatChain m w L ∧ w * swapProd L = u := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], isKBruhatChain_nil m w, by simp [swapProd_nil]⟩
    | tail _ hcov ih =>
      obtain ⟨L, hL, rfl⟩ := ih; obtain ⟨a, b, ha, hb, rfl, hlen⟩ := hcov
      exact ⟨L ++ [(a, b)], isKBruhatChain_append_iff.mpr ⟨hL,
        isKBruhatChain_singleton_iff.mpr ⟨ha, hb, hlen⟩⟩,
        by simp [swapProd_append, swapProd_singleton, mul_assoc]⟩
  · rintro ⟨L, hL, rfl⟩
    induction L generalizing w with
    | nil => simpa [swapProd_nil] using KBruhatLE.refl m w
    | cons p L ih =>
      obtain ⟨hp1, hp2, hlen, htail⟩ := isKBruhatChain_cons_iff.mp hL
      rw [swapProd_cons, ← mul_assoc]
      exact (KBruhatLE.single ⟨p.1, p.2, hp1, hp2, rfl, hlen⟩).trans (ih htail)

/-- **List-chain characterization of $m$-Bruhat order**: $w \le_m u$ if and only if there exists
a list of transpositions $(a_1, b_1), \dots, (a_s, b_s)$ with $a_i < m \le b_i$ whose partial
products from $w$ increase Coxeter length by $1$ at each step and terminate at $u$. -/
theorem kBruhatLE_iff_exists_list {m : ℕ} {w u : Perm (Fin n)} :
    KBruhatLE m w u ↔
      ∃ L : List (Fin n × Fin n),
        (∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val) ∧
        (∀ i : ℕ, i < L.length →
          (permCoxeterSystem n).length
              (w * ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
            (permCoxeterSystem n).length
              (w * ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1) ∧
        w * (L.map fun p ↦ Equiv.swap p.1 p.2).prod = u := by
  rw [kBruhatLE_iff_exists_isKBruhatChain]
  exact exists_congr fun L ↦ by simp only [IsKBruhatChain, swapProd, and_assoc]

/-- **Sottile decreasing-index inequality**: if $w \le_m u$, the number of indices $b \ge m$ with
$u(b) < w(b)$ is at most $\ell(u) - \ell(w)$. -/
theorem KBruhatLE.card_decreasing_le {m : ℕ} {w u : Perm (Fin n)} (h : KBruhatLE m w u) :
    (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).card ≤
      (permCoxeterSystem n).length u - (permCoxeterSystem n).length w := by
  obtain ⟨L, hL, rfl⟩ := kBruhatLE_iff_exists_isKBruhatChain.mp h
  rw [isKBruhatChain_decreasing_finset_eq hL, isKBruhatChain_length hL, Nat.add_sub_cancel_left]
  exact (List.toFinset_card_le (L.map Prod.snd)).trans_eq (List.length_map Prod.snd)

end KBruhatLE

/-! ### Section 3: Pieri $m$-Bruhat Distinct-Endpoint Relation (`PieriKBruhat`) -/

section PieriKBruhat

variable {n : ℕ}

/-- The **Pieri $m$-Bruhat relation** $w \xrightarrow{r_m} u$: there exists a saturated $m$-Bruhat
chain $L = [(a_1, b_1), \dots, (a_s, b_s)]$ from $w$ to $u$ whose upper endpoints $b_i \ge m$ are
pairwise distinct. -/
def PieriKBruhat (m : ℕ) (w u : Perm (Fin n)) : Prop :=
  ∃ L : List (Fin n × Fin n),
    (∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val) ∧ (L.map Prod.snd).Nodup ∧
    (∀ i : ℕ, i < L.length →
      (permCoxeterSystem n).length (w * ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
        (permCoxeterSystem n).length (w * ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1) ∧
    w * (L.map fun p ↦ Equiv.swap p.1 p.2).prod = u

theorem pieriKBruhat_def (m : ℕ) (w u : Perm (Fin n)) :
    PieriKBruhat m w u ↔
      ∃ L : List (Fin n × Fin n),
        (∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val) ∧ (L.map Prod.snd).Nodup ∧
        (∀ i : ℕ, i < L.length →
          (permCoxeterSystem n).length
              (w * ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
            (permCoxeterSystem n).length
              (w * ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1) ∧
        w * (L.map fun p ↦ Equiv.swap p.1 p.2).prod = u := Iff.rfl

private theorem pieriKBruhat_iff_exists_isKBruhatChain {m : ℕ} {w u : Perm (Fin n)} :
    PieriKBruhat m w u ↔
      ∃ L : List (Fin n × Fin n),
        IsKBruhatChain m w L ∧ (L.map Prod.snd).Nodup ∧ w * swapProd L = u := by
  rw [pieriKBruhat_def]; exact exists_congr fun L ↦ by simp only [IsKBruhatChain, swapProd]; tauto

@[refl] theorem PieriKBruhat.refl (m : ℕ) (w : Perm (Fin n)) : PieriKBruhat m w w :=
  pieriKBruhat_iff_exists_isKBruhatChain.mpr
    ⟨[], isKBruhatChain_nil m w, List.nodup_nil, by simp [swapProd_nil]⟩

theorem PieriKBruhat.kBruhatLE {m : ℕ} {w u : Perm (Fin n)} (h : PieriKBruhat m w u) :
    KBruhatLE m w u :=
  let ⟨L, hL, _, heq⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp h
  kBruhatLE_iff_exists_isKBruhatChain.mpr ⟨L, hL, heq⟩

theorem PieriKBruhat.bruhatLE {m : ℕ} {w u : Perm (Fin n)} (h : PieriKBruhat m w u) :
    (permCoxeterSystem n).BruhatLE w u := h.kBruhatLE.bruhatLE

theorem PieriKBruhat.length_le {m : ℕ} {w u : Perm (Fin n)} (h : PieriKBruhat m w u) :
    (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length u := h.kBruhatLE.length_le

/-- Every witnessing list $L$ for a saturated $m$-Bruhat chain from $w$ to $u$ satisfies
$|L| + \ell(w) = \ell(u)$. -/
theorem PieriKBruhat.step_length_eq {m : ℕ} {w u : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hmem : ∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val)
    (hlen : ∀ i : ℕ, i < L.length →
      (permCoxeterSystem n).length (w * ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
        (permCoxeterSystem n).length (w * ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1)
    (heq : w * (L.map fun p ↦ Equiv.swap p.1 p.2).prod = u) :
    L.length + (permCoxeterSystem n).length w = (permCoxeterSystem n).length u := by
  have h := isKBruhatChain_length (m := m) (w := w) (L := L) ⟨hmem, hlen⟩
  rw [swapProd, heq] at h; omega

/-- Along any saturated $m$-Bruhat chain $L$ from $w$ to $u$, an index $b \ge m$ appears as a
second coordinate of $L$ if and only if $u(b) < w(b)$. -/
theorem PieriKBruhat.mem_snd_iff_gt {m : ℕ} {w u : Perm (Fin n)} {L : List (Fin n × Fin n)}
    (hmem : ∀ p ∈ L, p.1.val < m ∧ m ≤ p.2.val)
    (hlen : ∀ i : ℕ, i < L.length →
      (permCoxeterSystem n).length (w * ((L.take (i + 1)).map fun p ↦ Equiv.swap p.1 p.2).prod) =
        (permCoxeterSystem n).length (w * ((L.take i).map fun p ↦ Equiv.swap p.1 p.2).prod) + 1)
    (heq : w * (L.map fun p ↦ Equiv.swap p.1 p.2).prod = u)
    {b : Fin n} (hb : m ≤ b.val) : b ∈ L.map Prod.snd ↔ u b < w b := by
  simpa [swapProd, heq] using
    isKBruhatChain_mem_snd_iff_gt (m := m) (w := w) (L := L) ⟨hmem, hlen⟩ hb

/-- Under $w \xrightarrow{r_m} u$, the number of indices $b \ge m$ with $u(b) < w(b)$ equals
$\ell(u) - \ell(w)$. -/
theorem PieriKBruhat.card_decreasing_eq {m : ℕ} {w u : Perm (Fin n)} (h : PieriKBruhat m w u) :
    (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).card =
      (permCoxeterSystem n).length u - (permCoxeterSystem n).length w := by
  obtain ⟨L, hL, hnd, rfl⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp h
  rw [isKBruhatChain_decreasing_finset_eq hL, isKBruhatChain_length hL, Nat.add_sub_cancel_left,
    List.toFinset_card_of_nodup hnd, List.length_map]

/-- **Sottile's characterization of the Pieri $m$-Bruhat relation**: $w \xrightarrow{r_m} u$ holds
if and only if $w \le_m u$ and $|\{b \ge m \mid u(b) < w(b)\}| = \ell(u) - \ell(w)$. -/
theorem pieriKBruhat_iff_kBruhatLE_and_card_decreasing {m : ℕ} {w u : Perm (Fin n)} :
    PieriKBruhat m w u ↔
      KBruhatLE m w u ∧
        (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).card =
          (permCoxeterSystem n).length u - (permCoxeterSystem n).length w := by
  refine ⟨fun h ↦ ⟨h.kBruhatLE, h.card_decreasing_eq⟩, fun ⟨hle, hcard⟩ ↦ ?_⟩
  obtain ⟨L, hL, rfl⟩ := kBruhatLE_iff_exists_isKBruhatChain.mp hle
  rw [isKBruhatChain_decreasing_finset_eq hL, isKBruhatChain_length hL,
    Nat.add_sub_cancel_left] at hcard
  have hnd : (L.map Prod.snd).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    exact hcard.trans (List.length_map Prod.snd).symm
  exact pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L, hL, hnd, rfl⟩

end PieriKBruhat

/-! ### Section 4: Sottile Support Sets (`pieriSupport` and `pieriRevSupport`) -/

section PieriSupport

variable {n : ℕ}

/-- The **Sottile support set** $\tilde{\nu}(w, u, m)$: the union of $\{w(a) \mid a < m\}$ and
$\{w(b) \mid b \ge m,\; u(b) < w(b)\}$. -/
def pieriSupport (m : ℕ) (w u : Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter fun a : Fin n ↦ a.val < m).image w ∪
    (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).image w

/-- The **reversed Sottile support set** $\nu(w, u, m) = \mathrm{rev}(\tilde{\nu}(w, u, m))$. -/
def pieriRevSupport (m : ℕ) (w u : Perm (Fin n)) : Finset (Fin n) :=
  (pieriSupport m w u).image Fin.rev

theorem pieriSupport_def (m : ℕ) (w u : Perm (Fin n)) :
    pieriSupport m w u =
      (Finset.univ.filter fun a : Fin n ↦ a.val < m).image w ∪
        (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).image w := rfl

theorem pieriRevSupport_def (m : ℕ) (w u : Perm (Fin n)) :
    pieriRevSupport m w u = (pieriSupport m w u).image Fin.rev := rfl

@[simp] theorem mem_pieriSupport_iff {m : ℕ} {w u : Perm (Fin n)} {x : Fin n} :
    x ∈ pieriSupport m w u ↔ (w⁻¹ x).val < m ∨ (m ≤ (w⁻¹ x).val ∧ u (w⁻¹ x) < x) := by
  simp only [pieriSupport, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, hwa⟩ ↦ Or.inl (by subst hwa; simpa using ha))
      (fun ⟨b, ⟨hb, hlt⟩, hwb⟩ ↦ Or.inr ⟨by subst hwb; simpa using hb,
        by subst hwb; simpa using hlt⟩),
    fun h ↦ h.elim (fun ha ↦ Or.inl ⟨w⁻¹ x, ha, by simp⟩)
      (fun ⟨hb, hlt⟩ ↦ Or.inr ⟨w⁻¹ x, ⟨hb, by simpa using hlt⟩, by simp⟩)⟩

@[simp] theorem mem_pieriRevSupport_iff {m : ℕ} {w u : Perm (Fin n)} {y : Fin n} :
    y ∈ pieriRevSupport m w u ↔ y.rev ∈ pieriSupport m w u := by
  simp only [pieriRevSupport, Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, Fin.rev_rev]; exact hx,
    fun hy ↦ ⟨y.rev, hy, Fin.rev_rev y⟩⟩

/-- Cardinality of $\tilde{\nu}(w, u, m)$ under $w \xrightarrow{r_m} u$ and $m \le n$. -/
theorem card_pieriSupport_of_pieriKBruhat {m : ℕ} {w u : Perm (Fin n)}
    (hm : m ≤ n) (h : PieriKBruhat m w u) :
    (pieriSupport m w u).card =
      m + ((permCoxeterSystem n).length u - (permCoxeterSystem n).length w) := by
  have hdisj : _root_.Disjoint ((Finset.univ.filter fun a : Fin n ↦ a.val < m).image w)
      ((Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).image w) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
      have := w.injective hba; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      omega
  rw [pieriSupport, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ w.injective, Finset.card_image_of_injective _ w.injective,
    Fin.card_filter_val_lt, Nat.min_eq_right hm, h.card_decreasing_eq]

/-- Cardinality of $\nu(w, u, m)$ under $w \xrightarrow{r_m} u$ and $m \le n$. -/
theorem card_pieriRevSupport_of_pieriKBruhat {m : ℕ} {w u : Perm (Fin n)}
    (hm : m ≤ n) (h : PieriKBruhat m w u) :
    (pieriRevSupport m w u).card =
      m + ((permCoxeterSystem n).length u - (permCoxeterSystem n).length w) := by
  rw [pieriRevSupport, Finset.card_image_of_injective _ Fin.rev_injective,
    card_pieriSupport_of_pieriKBruhat hm h]

/-- Under $w \le_m u$, every prefix value $u(a)$ ($a < m$) belongs to $\tilde{\nu}(w, u, m)$. -/
theorem apply_mem_pieriSupport_of_kBruhatLE {m : ℕ} {w u : Perm (Fin n)}
    (h : KBruhatLE m w u) {a : Fin n} (ha : a.val < m) : u a ∈ pieriSupport m w u := by
  rw [mem_pieriSupport_iff]
  by_cases hc : (w⁻¹ (u a)).val < m
  · exact Or.inl hc
  · have hge : m ≤ (w⁻¹ (u a)).val := Nat.le_of_not_lt hc
    exact Or.inr ⟨hge, lt_of_le_of_ne (by simpa using h.le_apply_of_le hge)
      (u.injective.ne fun heq ↦ by omega)⟩

/-- Under $w \xrightarrow{r_m} u$, every prefix value $u(a)$ ($a < m$) belongs to
$\tilde{\nu}(w, u, m)$. -/
theorem apply_mem_pieriSupport_of_pieriKBruhat {m : ℕ} {w u : Perm (Fin n)}
    (h : PieriKBruhat m w u) {a : Fin n} (ha : a.val < m) : u a ∈ pieriSupport m w u :=
  apply_mem_pieriSupport_of_kBruhatLE h.kBruhatLE ha

/-- Under $w \le_m u$, every element $x \in \tilde{\nu}(w, u, m)$ is bounded above by $u(a)$ for
some $a < m$. -/
theorem le_max_prefix_of_mem_pieriSupport {m : ℕ} {w u : Perm (Fin n)}
    (h : KBruhatLE m w u) {x : Fin n} (hx : x ∈ pieriSupport m w u) :
    ∃ a : Fin n, a.val < m ∧ x ≤ u a := by
  rcases mem_pieriSupport_iff.mp hx with ha | ⟨hb, hlt⟩
  · exact ⟨w⁻¹ x, ha, by simpa using h.apply_le_of_lt ha⟩
  · obtain ⟨L, hL, rfl⟩ := kBruhatLE_iff_exists_isKBruhatChain.mp h
    set b := w⁻¹ x; have hwb : w b = x := by simp [b]
    obtain ⟨L₁, a, L₂, rfl, hnot⟩ := exists_first_snd
      ((isKBruhatChain_mem_snd_iff_gt hL hb).mpr (by simpa [hwb] using hlt))
    obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp hL
    obtain ⟨ha, _, _, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest
    have hpre : (w * swapProd L₁) b = x := by
      rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hb hnot, hwb]
    have hpost : KBruhatLE m (w * swapProd L₁ * Equiv.swap a b)
        (w * swapProd (L₁ ++ (a, b) :: L₂)) :=
      kBruhatLE_iff_exists_isKBruhatChain.mpr
        ⟨L₂, hL₂, by simp [swapProd_append, swapProd_cons, mul_assoc]⟩
    exact ⟨a, ha, by simpa [mul_apply, hpre] using hpost.apply_le_of_lt ha⟩

/-- Under $w \le_m u$, the prefix values $\{u(a) \mid a < m\}$ and the support set
$\tilde{\nu}(w, u, m)$ share the same upper-threshold predicate. -/
theorem exists_lt_m_le_iff_exists_mem_pieriSupport {m : ℕ} {w u : Perm (Fin n)}
    (h : KBruhatLE m w u) (k : Fin n) :
    (∃ a : Fin n, a.val < m ∧ k ≤ u a) ↔ (∃ x ∈ pieriSupport m w u, k ≤ x) :=
  ⟨fun ⟨a, ha, hka⟩ ↦ ⟨u a, apply_mem_pieriSupport_of_kBruhatLE h ha, hka⟩,
   fun ⟨_, hx, hkx⟩ ↦ let ⟨a, ha, hxa⟩ := le_max_prefix_of_mem_pieriSupport h hx
     ⟨a, ha, hkx.trans hxa⟩⟩

/-- Reversed-support reformulation of `exists_lt_m_le_iff_exists_mem_pieriSupport`. -/
theorem exists_lt_m_le_iff_exists_mem_pieriRevSupport {m : ℕ} {w u : Perm (Fin n)}
    (h : KBruhatLE m w u) (k : Fin n) :
    (∃ a : Fin n, a.val < m ∧ k ≤ u a) ↔ (∃ y ∈ pieriRevSupport m w u, y ≤ k.rev) := by
  rw [exists_lt_m_le_iff_exists_mem_pieriSupport h k]
  exact ⟨fun ⟨x, hx, hkx⟩ ↦ ⟨x.rev, mem_pieriRevSupport_iff.mpr (by simpa using hx),
      Fin.rev_le_rev.mpr hkx⟩,
    fun ⟨y, hy, hyk⟩ ↦ ⟨y.rev, mem_pieriRevSupport_iff.mp hy,
      by simpa using Fin.rev_le_rev.mpr hyk⟩⟩

end PieriSupport

/-! ### Section 5: Cyclic Pieri Permutations (`pieriCycle`) -/

section PieriCycle

/-- The **cyclic Pieri permutation** $r(m, p) \in \mathfrak{S}_n$ (0-indexed): when $1 \le m$ and
$m + p \le n$, it sends $m - 1 \mapsto m + p - 1$, sends $k \mapsto k - 1$ for $m \le k < m + p$,
and fixes all other elements of `Fin n`; outside this range it defaults to `1`. -/
def pieriCycle (n m p : ℕ) : Perm (Fin n) :=
  if h : 1 ≤ m ∧ m + p ≤ n then
    { toFun := fun k ↦
        if k.val = m - 1 then ⟨m + p - 1, by have := h.1; have := h.2; omega⟩
        else if hk : m ≤ k.val ∧ k.val < m + p then ⟨k.val - 1, by have := h.2; omega⟩
        else k
      invFun := fun k ↦
        if k.val = m + p - 1 then ⟨m - 1, by have := h.1; have := h.2; omega⟩
        else if hk : m - 1 ≤ k.val ∧ k.val < m + p - 1 then
          ⟨k.val + 1, by have := h.2; have := hk.2; omega⟩
        else k
      left_inv := fun k ↦ by ext; dsimp only; split_ifs <;> simp_all <;> omega
      right_inv := fun k ↦ by ext; dsimp only; split_ifs <;> simp_all <;> omega }
  else 1

private theorem val_pieriCycle_apply {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n) (k : Fin n) :
    (pieriCycle n m p k).val =
      if k.val = m - 1 then m + p - 1
      else if m ≤ k.val ∧ k.val < m + p then k.val - 1 else k.val := by
  unfold pieriCycle; simp only [hm, hmp, and_self, dite_true, Equiv.coe_fn_mk]; split_ifs <;> rfl

@[simp] theorem pieriCycle_zero (n m : ℕ) : pieriCycle n m 0 = 1 := by
  by_cases h : 1 ≤ m ∧ m + 0 ≤ n
  · ext k; rw [val_pieriCycle_apply h.1 h.2]; simp only [coe_one, id_eq]; split_ifs <;> omega
  · unfold pieriCycle; exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h

theorem pieriCycle_apply_pred {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n) :
    pieriCycle n m p ⟨m - 1, by omega⟩ = ⟨m + p - 1, by omega⟩ :=
  Fin.ext (by rw [val_pieriCycle_apply hm hmp]; simp)

theorem pieriCycle_apply_of_mem_Ico {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n)
    {k : Fin n} (hk1 : m ≤ k.val) (hk2 : k.val < m + p) :
    pieriCycle n m p k = ⟨k.val - 1, by omega⟩ :=
  Fin.ext (by rw [val_pieriCycle_apply hm hmp]; dsimp only; split_ifs <;> omega)

theorem pieriCycle_apply_of_lt {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n)
    {k : Fin n} (hk : k.val < m - 1) : pieriCycle n m p k = k :=
  Fin.ext (by rw [val_pieriCycle_apply hm hmp]; split_ifs <;> omega)

theorem pieriCycle_apply_of_ge {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n)
    {k : Fin n} (hk : m + p ≤ k.val) : pieriCycle n m p k = k :=
  Fin.ext (by rw [val_pieriCycle_apply hm hmp]; split_ifs <;> omega)

theorem pieriCycle_one {n m : ℕ} (hm : 1 ≤ m) (hm1 : m + 1 ≤ n) :
    pieriCycle n m 1 = Equiv.swap ⟨m - 1, by omega⟩ ⟨m, by omega⟩ := by
  ext k
  rw [val_pieriCycle_apply hm hm1, Equiv.swap_apply_def, apply_ite Fin.val, apply_ite Fin.val]
  simp only [Fin.ext_iff]; split_ifs <;> omega

/-- The Coxeter length of `pieriCycle n m p` (for $1 \le m$ and $m + p \le n$) is $p$. -/
theorem pieriCycle_length {n m p : ℕ} (hm : 1 ≤ m) (hmp : m + p ≤ n) :
    (permCoxeterSystem n).length (pieriCycle n m p) = p := by
  rw [permCoxeterSystem_length_eq_card_inversion]
  have hset : (Finset.univ.filter fun q : Fin n × Fin n ↦
        q.1 < q.2 ∧ pieriCycle n m p q.2 < pieriCycle n m p q.1) =
      (Finset.Ico m (m + p)).attach.image fun j ↦
        (⟨m - 1, by omega⟩, ⟨j.val, by have := (Finset.mem_Ico.mp j.property).2; omega⟩) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, val_pieriCycle_apply hm hmp]
    refine ⟨?_, ?_⟩
    · rintro ⟨hij, hinv⟩; split_ifs at hinv <;> try omega
      exact ⟨⟨j.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega, rfl⟩
    · rintro ⟨⟨jv, hjv⟩, hi, hj⟩; have hmem := Finset.mem_Ico.mp hjv; dsimp only at hi hj
      refine ⟨by omega, ?_⟩; split_ifs <;> omega
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by
      simpa using congrArg (fun q : Fin n × Fin n ↦ q.2.val) h)),
    Finset.card_attach, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **Bruhat lower-bound criterion for `pieriCycle n m p`**: for $1 \le m$, $1 \le p$, and
$m + p \le n$, one has $r(m, p) \le u$ in strong Bruhat order if and only if some $a < m$
satisfies $m + p - 1 \le u(a)$. -/
theorem pieriCycle_bruhatLE_iff {n m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hmp : m + p ≤ n)
    (u : Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE (pieriCycle n m p) u ↔
      ∃ a : Fin n, a.val < m ∧ m + p - 1 ≤ (u a).val := by
  rw [bruhatLE_permCoxeterSystem_iff_rank_le]
  have h1u := (bruhatLE_permCoxeterSystem_iff_rank_le (1 : Perm (Fin n)) u).mp
    ((permCoxeterSystem n).one_bruhatLE u)
  constructor
  · intro hrank
    let a₀ : Fin n := ⟨m - 1, by omega⟩; let b₀ : Fin n := ⟨m + p - 1, by omega⟩
    have hr : 1 ≤ (Finset.univ.filter fun i : Fin n ↦ i ≤ a₀ ∧ b₀ ≤ pieriCycle n m p i).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_rfl, by rw [pieriCycle_apply_pred hm hmp]⟩⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hr.trans (hrank a₀ b₀)))
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha1, ha2⟩
    exact ⟨a, by have : a.val ≤ m - 1 := ha1; omega, ha2⟩
  · rintro ⟨a₀, ha₀, hua₀⟩ a b
    have hfilt_eq :
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ pieriCycle n m p i).card =
          (((Finset.Iic a).image (pieriCycle n m p)).filter (b ≤ ·)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (pieriCycle n m p).injective]
      exact congrArg Finset.card (Finset.ext fun i ↦ by simp)
    have h1u_iic : ((Finset.Iic a).filter (b ≤ ·)).card ≤
        (Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ u i).card := by
      have heq : (Finset.Iic a).filter (b ≤ ·) =
          Finset.univ.filter fun i : Fin n ↦ i ≤ a ∧ b ≤ (1 : Perm (Fin n)) i := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Iic]
        simp only [Finset.mem_univ, true_and, coe_one, id_eq]
      rw [heq]; exact h1u a b
    by_cases hmid : m - 1 ≤ a.val ∧ a.val < m + p - 1
    · have himg : (Finset.Iic a).image (pieriCycle n m p) =
          insert ⟨m + p - 1, by omega⟩ (Finset.Iio a) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio,
          Fin.le_def, Fin.lt_def]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hia, hix⟩
          have hv : (pieriCycle n m p i).val = x.val := congrArg Fin.val hix
          rw [val_pieriCycle_apply hm hmp] at hv
          by_cases h1 : i.val = m - 1
          · left; exact Fin.ext (by simp only [h1, ite_true] at hv; exact hv.symm)
          · right; split_ifs at hv <;> omega
        · rintro (rfl | hxa)
          · exact ⟨⟨m - 1, by omega⟩, by simp; omega, pieriCycle_apply_pred hm hmp⟩
          · by_cases hx1 : x.val < m - 1
            · exact ⟨x, hxa.le, pieriCycle_apply_of_lt hm hmp hx1⟩
            · exact ⟨⟨x.val + 1, by omega⟩, by simp; omega,
                Fin.ext (by rw [val_pieriCycle_apply hm hmp]; dsimp only; split_ifs <;> omega)⟩
      rw [hfilt_eq, himg, Finset.filter_insert]
      by_cases hb1 : b.val ≤ a.val
      · have h2 : b ≤ (⟨m + p - 1, by omega⟩ : Fin n) := Fin.le_def.mpr (by simp; omega)
        have hnot1 : (⟨m + p - 1, by omega⟩ : Fin n) ∉ (Finset.Iio a).filter (b ≤ ·) := by
          simp [Fin.lt_def]; omega
        have hnot2 : a ∉ (Finset.Iio a).filter (b ≤ ·) := by simp
        have hiic : Finset.Iic a = insert a (Finset.Iio a) :=
          Finset.ext fun x ↦ by
            simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
        simp only [h2, ite_true, Finset.card_insert_of_notMem hnot1]
        have heq : ((Finset.Iic a).filter (b ≤ ·)).card =
            ((Finset.Iio a).filter (b ≤ ·)).card + 1 := by
          rw [hiic, Finset.filter_insert]
          simp only [Fin.le_def.mpr hb1, ite_true, Finset.card_insert_of_notMem hnot2]
        exact heq ▸ h1u_iic
      · have hemp : (Finset.Iio a).filter (b ≤ ·) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun x hx hbx ↦ by
            have hxa : x < a := Finset.mem_Iio.mp hx
            have : x.val < a.val := hxa; have : b.val ≤ x.val := hbx; omega
        rw [hemp]; split_ifs with h2
        · have : b.val ≤ m + p - 1 := h2
          exact (Finset.card_singleton _).le.trans (Finset.card_pos.mpr ⟨a₀,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by omega),
              Fin.le_def.mpr (by omega)⟩⟩)
        · simp
    · have himg : (Finset.Iic a).image (pieriCycle n m p) = Finset.Iic a := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [Finset.card_image_of_injective _ (pieriCycle n m p).injective])
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hia : i ≤ a := Finset.mem_Iic.mp hi; have : i.val ≤ a.val := hia
        rw [Finset.mem_Iic, Fin.le_def, val_pieriCycle_apply hm hmp]; split_ifs <;> omega
      rw [hfilt_eq, himg]; exact h1u_iic

/-- Under $w \le_m u$ (in particular $w \xrightarrow{r_m} u$), $r(m, p) \le u$ in strong Bruhat
order iff $\nu(w, u, m)$ contains an element $< n - m - p + 1$. -/
theorem pieriCycle_bruhatLE_iff_pieriRevSupport_filter_nonempty {n m p : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hmp : m + p ≤ n) {w u : Perm (Fin n)} (h : KBruhatLE m w u) :
    (permCoxeterSystem n).BruhatLE (pieriCycle n m p) u ↔
      ((pieriRevSupport m w u).filter fun x : Fin n ↦ x.val < n - m - p + 1).Nonempty := by
  let k : Fin n := ⟨m + p - 1, by omega⟩
  rw [pieriCycle_bruhatLE_iff hm hp hmp u]; change (∃ a : Fin n, a.val < m ∧ k ≤ u a) ↔ _
  rw [exists_lt_m_le_iff_exists_mem_pieriRevSupport h k]
  simp only [Finset.Nonempty, Finset.mem_filter, Fin.le_def, Fin.val_rev, k]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ by omega

end PieriCycle

/-! ### Section 6: Left-Descent Dichotomy for `PieriKBruhat` -/

section LeftDichotomy

variable {n : ℕ}

private theorem length_transposition_mul_eq_add_one_iff (r : Fin (n - 1)) (w : Perm (Fin n)) :
    (permCoxeterSystem n).length (transposition r * w) = (permCoxeterSystem n).length w + 1 ↔
      ¬ (permCoxeterSystem n).IsLeftDescent w r := by
  simpa [permCoxeterSystem_simple] using
    ((permCoxeterSystem n).not_isLeftDescent_iff (w := w) (i := r)).symm
private theorem length_transposition_mul_add_one_eq_iff (r : Fin (n - 1)) (w : Perm (Fin n)) :
    (permCoxeterSystem n).length (transposition r * w) + 1 = (permCoxeterSystem n).length w ↔
      (permCoxeterSystem n).IsLeftDescent w r := by
  simpa [permCoxeterSystem_simple] using
    ((permCoxeterSystem n).isLeftDescent_iff (w := w) (i := r)).symm
private theorem transposition_mul_cancel_left (r : Fin (n - 1)) (w : Perm (Fin n)) :
    transposition r * (transposition r * w) = w := by
  rw [← mul_assoc, transposition_mul_self, one_mul]
private theorem eq_strandSucc_of_transposition_lt {r : Fin (n - 1)} {x : Fin n}
    (h : transposition r x < x) : x = strandSucc r ∧ transposition r x = strand r := by
  have hval : (transposition r x).val < x.val := h; rw [val_transposition_apply] at hval
  split_ifs at hval with h1 h2
  · omega
  · have hx : x = strandSucc r := Fin.ext (by simp [h2])
    exact ⟨hx, by rw [hx, transposition_apply_strandSucc]⟩
  · omega
private theorem isLeftDescent_iff_lt_of_apply {r : Fin (n - 1)} {σ : Perm (Fin n)} (a b : Fin n)
    (ha : σ a = strandSucc r) (hb : σ b = strand r) :
    (permCoxeterSystem n).IsLeftDescent σ r ↔ a < b := by
  rw [isLeftDescent_permCoxeterSystem_iff,
    show σ⁻¹ (strandSucc r) = a from σ.injective (by simp [ha]),
    show σ⁻¹ (strand r) = b from σ.injective (by simp [hb])]
private theorem inv_strand_lt_inv_strandSucc_of_len {r : Fin (n - 1)} {w : Perm (Fin n)}
    (hw : (permCoxeterSystem n).length (transposition r * w) = (permCoxeterSystem n).length w + 1) :
    w⁻¹ (strand r) < w⁻¹ (strandSucc r) := by
  have hwnot := (length_transposition_mul_eq_add_one_iff r w).mp hw
  rw [isLeftDescent_permCoxeterSystem_iff] at hwnot
  exact lt_of_le_of_ne (not_lt.mp hwnot) (w⁻¹.injective.ne (strand_ne_strandSucc r))
private theorem isKBruhatChain_left_mul_of_not_isLeftDescent {m : ℕ} {r : Fin (n - 1)}
    {w : Perm (Fin n)} {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L)
    (hdesc : ∀ i : ℕ, i ≤ L.length →
      ¬ (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take i)) r) :
    IsKBruhatChain m (transposition r * w) L := by
  refine ⟨hL.1, fun i hi ↦ ?_⟩
  have h1 := (length_transposition_mul_eq_add_one_iff r _).mpr (hdesc i hi.le)
  have h2 := (length_transposition_mul_eq_add_one_iff r _).mpr (hdesc (i + 1) hi)
  rw [mul_assoc, mul_assoc, h1, h2, hL.2 i hi]
private theorem isKBruhatChain_left_mul_of_isLeftDescent {m : ℕ} {r : Fin (n - 1)}
    {w : Perm (Fin n)} {L : List (Fin n × Fin n)} (hL : IsKBruhatChain m w L)
    (hdesc : ∀ i : ℕ, i ≤ L.length →
      (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take i)) r) :
    IsKBruhatChain m (transposition r * w) L := by
  refine ⟨hL.1, fun i hi ↦ ?_⟩
  have h1 := (length_transposition_mul_add_one_eq_iff r _).mpr (hdesc i hi.le)
  have h2 := (length_transposition_mul_add_one_eq_iff r _).mpr (hdesc (i + 1) hi)
  have := hL.2 i hi; rw [mul_assoc, mul_assoc]; omega
private theorem list_split_at {α : Type*} (L : List α) {i : ℕ} (hi : i < L.length) :
    L = L.take i ++ L[i] :: L.drop (i + 1) := by
  have h1 := (List.take_append_drop i L).symm
  rw [← List.cons_getElem_drop_succ (h := hi)] at h1; exact h1

private theorem kBruhatCover_eq_left_mul_of_flip {m : ℕ} {r : Fin (n - 1)} {x : Perm (Fin n)}
    {a b : Fin n} (ha : a.val < m) (hb : m ≤ b.val)
    (hcov : KBruhatCover m x (x * Equiv.swap a b))
    (hx : ¬ (permCoxeterSystem n).IsLeftDescent x r)
    (hy : (permCoxeterSystem n).IsLeftDescent (x * Equiv.swap a b) r) :
    x a = strand r ∧ x b = strandSucc r ∧ x * Equiv.swap a b = transposition r * x := by
  obtain ⟨a', b', ha', hb', heq, hxlt, hnobet⟩ := kBruhatCover_iff.mp hcov
  obtain ⟨ha_eq, hb_eq⟩ := KBruhatCover.unique_swap ha hb ha' hb' heq; subst ha_eq hb_eq
  have hab : a < b := Fin.lt_def.mpr (by omega)
  rw [isLeftDescent_permCoxeterSystem_iff] at hx hy
  set p := x⁻¹ (strand r); set q := x⁻¹ (strandSucc r)
  have hpq : p < q := lt_of_le_of_ne (not_lt.mp hx) (x⁻¹.injective.ne (strand_ne_strandSucc r))
  have hxp : x p = strand r := by simp [p]
  have hxq : x q = strandSucc r := by simp [q]
  have hy' : Equiv.swap a b q < Equiv.swap a b p := by
    simpa [p, q, mul_inv_rev, Equiv.swap_inv, mul_apply] using hy
  have hp_eq : p = a := by
    by_contra hpa
    by_cases hpb : p = b
    · subst hpb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (hab.trans hpq).ne' hpq.ne'] at hy'
      exact lt_asymm (hab.trans hpq) hy'
    · rw [Equiv.swap_apply_of_ne_of_ne hpa hpb] at hy'
      by_cases hqa : q = a
      · subst hqa; rw [Equiv.swap_apply_left] at hy'; exact lt_asymm (hpq.trans hab) hy'
      · by_cases hqb : q = b
        · subst hqb; rw [Equiv.swap_apply_right] at hy'
          have h1 : (x a).val < r.val + 1 := by
            have : x a < strandSucc r := hxq ▸ hxlt; simpa [Fin.lt_def, val_strandSucc] using this
          have hne : (x a).val ≠ r.val := fun h ↦
            hpa (x.injective (hxp.trans (Fin.ext (by simp [h]))))
          exact hnobet p hy' hpq ⟨Fin.lt_def.mpr (by simp [hxp]; omega),
            Fin.lt_def.mpr (by simp [hxp, hxq])⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hqa hqb] at hy'; exact lt_asymm hpq hy'
  have hq_eq : q = b := by
    subst hp_eq; by_contra hqb
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hpq.ne' hqb] at hy'
    have h1 : r.val < (x b).val := by
      have : strand r < x b := hxp ▸ hxlt; simpa [Fin.lt_def, val_strand] using this
    have hne : (x b).val ≠ r.val + 1 := fun h ↦
      hqb (x.injective (hxq.trans (Fin.ext (by simp [h]))))
    exact hnobet q hpq hy' ⟨Fin.lt_def.mpr (by simp [hxp, hxq]),
      Fin.lt_def.mpr (by simp [hxq]; omega)⟩
  subst hp_eq hq_eq
  exact ⟨hxp, hxq, by rw [Equiv.mul_swap_eq_swap_mul, hxp, hxq, ← transposition_eq_swap]⟩

private theorem pieriKBruhat_left_of_p1_flip {m : ℕ} {r : Fin (n - 1)} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)} (hw : ¬ (permCoxeterSystem n).IsLeftDescent w r)
    (hL : IsKBruhatChain m w L) (hnd : (L.map Prod.snd).Nodup)
    (hflip : ∃ j : ℕ, j ≤ L.length ∧
      (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take j)) r) :
    let w' := transposition r * w; let u := w * swapProd L; let u' := transposition r * u
    PieriKBruhat m w' u ∧
      ¬ ((permCoxeterSystem n).length u' = (permCoxeterSystem n).length u + 1 ∧
          PieriKBruhat m w' u') ∧
      strand r ∉ pieriSupport m w' u ∧ strandSucc r ∈ pieriSupport m w' u ∧
      pieriSupport m w u = insert (strand r) (pieriSupport m w' u) := by
  classical
  intro w' u u'
  have hp1 : PieriKBruhat m w u := pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L, hL, hnd, rfl⟩
  set j₀ := Nat.find hflip
  have hj₀ : j₀ ≤ L.length ∧
      (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take j₀)) r := Nat.find_spec hflip
  have hj₀_pos : 0 < j₀ := by
    by_contra h0; have heq : j₀ = 0 := by omega
    have hd := hj₀.2; rw [heq, List.take_zero, swapProd_nil, mul_one] at hd; exact hw hd
  let i := j₀ - 1; have hi : i < L.length := by omega
  have hnot_before : ∀ k : ℕ, k ≤ i →
      ¬ (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take k)) r := fun k hk hd ↦
    Nat.find_min hflip (show k < j₀ by omega) ⟨by omega, hd⟩
  set L₁ := L.take i; set a := L[i].1; set b := L[i].2; set L₂ := L.drop (i + 1)
  have hsplit : L = L₁ ++ (a, b) :: L₂ := list_split_at L hi
  obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp (hsplit ▸ hL)
  obtain ⟨ha, hb, hlen_i, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; dsimp only at ha hb hlen_i hL₂
  set σ := w * swapProd L₁
  have hdesc_next : (permCoxeterSystem n).IsLeftDescent (σ * Equiv.swap a b) r := by
    have h := hj₀.2; rw [show j₀ = i + 1 by omega, swapProd_take_succ hi, ← mul_assoc] at h; exact h
  obtain ⟨hσa, hσb, hσeq⟩ := kBruhatCover_eq_left_mul_of_flip ha hb ⟨a, b, ha, hb, rfl, hlen_i⟩
    (hnot_before i le_rfl) hdesc_next
  have hL₁' : IsKBruhatChain m w' L₁ :=
    isKBruhatChain_left_mul_of_not_isLeftDescent hL₁ fun k hk ↦ by
      have hk' : k ≤ i := by simpa [L₁, List.length_take, Nat.min_eq_left hi.le] using hk
      simpa [L₁, List.take_take, Nat.min_eq_left hk'] using hnot_before k hk'
  have hL₂' : IsKBruhatChain m (w' * swapProd L₁) L₂ := by
    have : w' * swapProd L₁ = σ * Equiv.swap a b := by rw [hσeq]; simp [w', σ, mul_assoc]
    rwa [this]
  obtain ⟨hnd', hb_not_L'⟩ := nodup_snd_delete_middle (hsplit ▸ hnd)
  have hu_sp : u = (σ * Equiv.swap a b) * swapProd L₂ := by
    change w * swapProd L = _; rw [hsplit, swapProd_append, swapProd_cons]; simp [σ, mul_assoc]
  have hp2 : PieriKBruhat m w' u := pieriKBruhat_iff_exists_isKBruhatChain.mpr
    ⟨L₁ ++ L₂, isKBruhatChain_append_iff.mpr ⟨hL₁', hL₂'⟩, hnd',
      by rw [hu_sp, hσeq]; simp [w', σ, swapProd_append, mul_assoc]⟩
  have hwb : w b = strandSucc r := by
    rw [← isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hb (fun h ↦ hb_not_L' (by simp [h]))]
    exact hσb
  have hub : u b = strand r := by
    rw [hu_sp, isKBruhatChain_apply_eq_of_not_mem_snd hL₂ hb (fun h ↦ hb_not_L' (by simp [h])),
      mul_apply, Equiv.swap_apply_right, hσa]
  have hw'b : w' b = strand r := by simp [w', mul_apply, hwb]
  have hnot_in_r : strand r ∉ pieriSupport m w' u := by
    rw [mem_pieriSupport_iff, show w'⁻¹ (strand r) = b from w'.injective (by simp [hw'b])]
    push Not; exact ⟨hb, fun _ ↦ by simp [hub]⟩
  have hnot_p3 : ¬ ((permCoxeterSystem n).length u' = (permCoxeterSystem n).length u + 1 ∧
      PieriKBruhat m w' u') := by
    rintro ⟨_, hp3⟩; have hle := hp3.kBruhatLE.le_apply_of_le hb
    rw [show u' b = strandSucc r by simp [u', mul_apply, hub], hw'b] at hle
    exact not_lt_of_ge hle (Fin.lt_def.mpr (by simp))
  set pr := w⁻¹ (strand r); have hw_pr : w pr = strand r := by simp [pr]
  have hw'_pr : w' pr = strandSucc r := by simp [w', mul_apply, hw_pr]
  have hpr_mem : pr.val < m ∨ (m ≤ pr.val ∧ u pr < strand r) := by
    by_cases hpr : pr.val < m
    · exact Or.inl hpr
    · refine Or.inr ⟨Nat.le_of_not_lt hpr, lt_of_le_of_ne
        (by simpa [hw_pr] using hp1.kBruhatLE.le_apply_of_le (Nat.le_of_not_lt hpr)) fun heq ↦ ?_⟩
      exact strand_ne_strandSucc r (hw_pr.symm.trans ((u.injective (heq.trans hub.symm)) ▸ hwb))
  have hin_r1 : strandSucc r ∈ pieriSupport m w' u := by
    rw [mem_pieriSupport_iff, show w'⁻¹ (strandSucc r) = pr from w'.injective (by simp [hw'_pr])]
    exact hpr_mem.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2.trans (Fin.lt_def.mpr (by simp))⟩
  have hsupp_eq : pieriSupport m w u = insert (strand r) (pieriSupport m w' u) := by
    ext x; rw [Finset.mem_insert, mem_pieriSupport_iff, mem_pieriSupport_iff]
    by_cases hxr : x = strand r
    · subst hxr; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hpr_mem⟩
    · by_cases hxr1 : x = strandSucc r
      · subst hxr1; have hw_inv : w⁻¹ (strandSucc r) = b := w.injective (by simp [hwb])
        exact ⟨fun _ ↦ Or.inr (mem_pieriSupport_iff.mp hin_r1), fun _ ↦ Or.inr
          ⟨by rw [hw_inv]; exact hb, by rw [hw_inv, hub]; exact Fin.lt_def.mpr (by simp)⟩⟩
      · have hinv_eq : w'⁻¹ x = w⁻¹ x := w.injective (by
          have h1 : transposition r (w' (w'⁻¹ x)) = transposition r x := by simp
          rw [← mul_apply, transposition_mul_cancel_left, transposition_eq_swap,
            Equiv.swap_apply_of_ne_of_ne hxr hxr1] at h1; simpa using h1)
        simp [hxr, hinv_eq]
  exact ⟨hp2, hnot_p3, hnot_in_r, hin_r1, hsupp_eq⟩

private theorem pieriKBruhat_left_of_p1_no_flip {m : ℕ} {r : Fin (n - 1)} {w : Perm (Fin n)}
    {L : List (Fin n × Fin n)}
    (hw : (permCoxeterSystem n).length (transposition r * w) = (permCoxeterSystem n).length w + 1)
    (hL : IsKBruhatChain m w L) (hnd : (L.map Prod.snd).Nodup)
    (hno : ∀ j : ℕ, j ≤ L.length →
      ¬ (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take j)) r) :
    let w' := transposition r * w; let u := w * swapProd L; let u' := transposition r * u
    ¬ PieriKBruhat m w' u ∧ (permCoxeterSystem n).length u' = (permCoxeterSystem n).length u + 1 ∧
      PieriKBruhat m w' u' ∧
      pieriSupport m w u = (pieriSupport m w' u').image (transposition r) := by
  intro w' u u'
  have hp1 : PieriKBruhat m w u := pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L, hL, hnd, rfl⟩
  have hlen_u' : (permCoxeterSystem n).length u' = (permCoxeterSystem n).length u + 1 :=
    (length_transposition_mul_eq_add_one_iff r u).mpr (by simpa [u] using hno L.length le_rfl)
  have hL' : IsKBruhatChain m w' L := isKBruhatChain_left_mul_of_not_isLeftDescent hL hno
  have hw'L : w' * swapProd L = u' := by simp [w', u', u, mul_assoc]
  have hp3 : PieriKBruhat m w' u' := pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L, hL', hnd, hw'L⟩
  have hsupp_eq : pieriSupport m w u = (pieriSupport m w' u').image (transposition r) := by
    have hdec2 := isKBruhatChain_decreasing_finset_eq hL'; rw [hw'L] at hdec2
    rw [pieriSupport, pieriSupport, isKBruhatChain_decreasing_finset_eq hL, hdec2,
      Finset.image_union, Finset.image_image, Finset.image_image,
      show (transposition r : Fin n → Fin n) ∘ w' = w from funext fun x ↦ by
        change (transposition r * w') x = w x; rw [transposition_mul_cancel_left]]
  refine ⟨fun hp2 ↦ ?_, hlen_u', hp3, hsupp_eq⟩
  have hlt_card :
      (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w' b).card <
      (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w b).card := by
    have hw' : (permCoxeterSystem n).length w' = (permCoxeterSystem n).length w + 1 := hw
    have := hp2.length_le; rw [hp1.card_decreasing_eq, hp2.card_decreasing_eq]; omega
  obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp
    (fun hsub ↦ not_le_of_gt hlt_card (Finset.card_le_card hsub))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hb1 hb2
  have hwb_eq := eq_strandSucc_of_transposition_lt (x := w b)
    (by simpa [w', mul_apply] using (hb2 hb1.1).trans_lt hb1.2)
  have hub : u b = strand r :=
    le_antisymm (by simpa [w', mul_apply, hwb_eq.2] using hp2.kBruhatLE.le_apply_of_le hb1.1)
      (by simpa [w', mul_apply, hwb_eq.2] using hb2 hb1.1)
  obtain ⟨L₁, a, L₂, hLeq, hnot₁, hnot₂⟩ :=
    nodup_split_of_mem_snd hnd ((isKBruhatChain_mem_snd_iff_gt hL hb1.1).mpr hb1.2)
  obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp (hLeq ▸ hL)
  obtain ⟨ha, _, _, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; dsimp only at ha hL₂
  set σ := w * swapProd L₁
  have hσb : σ b = strandSucc r := by
    rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hb1.1 hnot₁, hwb_eq.1]
  have hσa : σ a = strand r := by
    have hu_sp : u = (σ * Equiv.swap a b) * swapProd L₂ := by
      change w * swapProd L = _; rw [hLeq, swapProd_append, swapProd_cons]; simp [σ, mul_assoc]
    rw [hu_sp, isKBruhatChain_apply_eq_of_not_mem_snd hL₂ hb1.1 hnot₂, mul_apply,
      Equiv.swap_apply_right] at hub; exact hub
  have hdesc : (permCoxeterSystem n).IsLeftDescent (σ * Equiv.swap a b) r :=
    (isLeftDescent_iff_lt_of_apply a b (by simp [mul_apply, hσb]) (by simp [mul_apply, hσa])).mpr
      (Fin.lt_def.mpr (by have := hb1.1; omega))
  have htake : L.take (L₁.length + 1) = L₁ ++ [(a, b)] := by
    rw [hLeq, List.take_append]; simp [List.take_succ_cons]
  have hcontrad := hno (L₁.length + 1) (by rw [hLeq]; simp)
  rw [htake, swapProd_append, swapProd_singleton, ← mul_assoc] at hcontrad; exact hcontrad hdesc

private theorem pieriKBruhat_of_p2_not_mem_mem {m : ℕ} {r : Fin (n - 1)} {w u : Perm (Fin n)}
    (hw : (permCoxeterSystem n).length (transposition r * w) = (permCoxeterSystem n).length w + 1)
    (hp2 : PieriKBruhat m (transposition r * w) u)
    (hr : strand r ∉ pieriSupport m (transposition r * w) u)
    (hr1 : strandSucc r ∈ pieriSupport m (transposition r * w) u) :
    PieriKBruhat m w u := by
  set w' := transposition r * w; set pr := w⁻¹ (strand r); set qr := w⁻¹ (strandSucc r)
  have hpr_lt_qr : pr < qr := inv_strand_lt_inv_strandSucc_of_len hw
  have hw_pr : w pr = strand r := by simp [pr]
  have hw_qr : w qr = strandSucc r := by simp [qr]
  have hw'_pr : w' pr = strandSucc r := by simp [w', mul_apply, hw_pr]
  have hw'_qr : w' qr = strand r := by simp [w', mul_apply, hw_qr]
  obtain ⟨L', hL', hnd', rfl⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp hp2
  rw [mem_pieriSupport_iff, show w'⁻¹ (strand r) = qr from w'.injective (by simp [hw'_qr])] at hr
  push Not at hr; have hqr_ge : m ≤ qr.val := hr.1
  have hqr_not_mem : qr ∉ L'.map Prod.snd := fun hmem ↦ not_lt_of_ge (hr.2 hqr_ge)
    (by simpa [hw'_qr] using (isKBruhatChain_mem_snd_iff_gt hL' hqr_ge).mp hmem)
  have hw'_eq_swap : w' = w * Equiv.swap pr qr := by
    rw [Equiv.mul_swap_eq_swap_mul, hw_pr, hw_qr, ← transposition_eq_swap]
  by_cases hpr_lt : pr.val < m
  · exact pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨(pr, qr) :: L',
      isKBruhatChain_cons_iff.mpr ⟨hpr_lt, hqr_ge, by simpa [← hw'_eq_swap] using hw,
        by simpa [← hw'_eq_swap] using hL'⟩,
      List.nodup_cons.mpr ⟨hqr_not_mem, hnd'⟩, by simp [swapProd_cons, ← mul_assoc, ← hw'_eq_swap]⟩
  · have hpr_ge : m ≤ pr.val := Nat.le_of_not_lt hpr_lt
    have hpr_mem : pr ∈ L'.map Prod.snd := by
      rw [mem_pieriSupport_iff,
        show w'⁻¹ (strandSucc r) = pr from w'.injective (by simp [hw'_pr])] at hr1
      exact (isKBruhatChain_mem_snd_iff_gt hL' hpr_ge).mpr
        (by simpa [hw'_pr] using (hr1.resolve_left hpr_lt).2)
    obtain ⟨L₁, a, L₂, hL'eq, hpr_not₁, _⟩ := nodup_split_of_mem_snd hnd' hpr_mem
    obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp (hL'eq ▸ hL')
    obtain ⟨ha, _, hlen_p, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; dsimp only at ha hlen_p hL₂
    have hqr_not₁ : qr ∉ L₁.map Prod.snd := fun h ↦ hqr_not_mem (by rw [hL'eq]; simp [h])
    have hdesc_L₁ : ∀ k : ℕ, k ≤ L₁.length →
        (permCoxeterSystem n).IsLeftDescent (w' * swapProd (L₁.take k)) r := fun k _ ↦ by
      have htk := isKBruhatChain_take hL₁ k
      have h1 : pr ∉ (L₁.take k).map Prod.snd := fun h ↦ let ⟨q, hq, heq⟩ := List.mem_map.mp h
        hpr_not₁ (List.mem_map.mpr ⟨q, List.mem_of_mem_take hq, heq⟩)
      have h2 : qr ∉ (L₁.take k).map Prod.snd := fun h ↦ let ⟨q, hq, heq⟩ := List.mem_map.mp h
        hqr_not₁ (List.mem_map.mpr ⟨q, List.mem_of_mem_take hq, heq⟩)
      exact (isLeftDescent_iff_lt_of_apply pr qr
        (by rw [isKBruhatChain_apply_eq_of_not_mem_snd htk hpr_ge h1, hw'_pr])
        (by rw [isKBruhatChain_apply_eq_of_not_mem_snd htk hqr_ge h2, hw'_qr])).mpr hpr_lt_qr
    have hL₁_w : IsKBruhatChain m w L₁ := by
      simpa [w', transposition_mul_cancel_left] using
        isKBruhatChain_left_mul_of_isLeftDescent hL₁ hdesc_L₁
    set τ := w' * swapProd L₁; set σ := w * swapProd L₁
    have hσ_eq : σ = transposition r * τ := by
      simp [σ, τ, w', mul_assoc, transposition_mul_cancel_left]
    have hτ_pr : τ pr = strandSucc r := by
      rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hpr_ge hpr_not₁, hw'_pr]
    have hτ_qr : τ qr = strand r := by
      rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hqr_ge hqr_not₁, hw'_qr]
    have hσ_pr : σ pr = strand r := by simp [hσ_eq, mul_apply, hτ_pr]
    have hσ_qr : σ qr = strandSucc r := by simp [hσ_eq, mul_apply, hτ_qr]
    have hτa_lt : τ a < strandSucc r := by
      obtain ⟨a', b', ha', hb', heq, hlt, _⟩ :=
        kBruhatCover_iff.mp (⟨a, pr, ha, hpr_ge, rfl, hlen_p⟩ : KBruhatCover m τ _)
      obtain ⟨rfl, rfl⟩ := KBruhatCover.unique_swap ha hpr_ge ha' hb' heq; simpa [hτ_pr] using hlt
    have hτa_ne : τ a ≠ strand r := fun h ↦ by have := τ.injective (h.trans hτ_qr.symm); omega
    have hσa_eq : σ a = τ a := by
      rw [hσ_eq, mul_apply, transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hτa_ne hτa_lt.ne
    have hbridge : σ * Equiv.swap a pr * Equiv.swap a qr = τ * Equiv.swap a pr := by
      have h1 : a ≠ pr := fun h ↦ by omega
      have h2 : a ≠ qr := fun h ↦ by omega
      ext x
      by_cases hx1 : x = a
      · subst hx1
        simp [mul_apply, Equiv.swap_apply_of_ne_of_ne h2.symm hpr_lt_qr.ne', hσ_qr, hτ_pr]
      · by_cases hx2 : x = pr
        · subst hx2; simp [mul_apply, Equiv.swap_apply_of_ne_of_ne h1.symm hpr_lt_qr.ne, hσa_eq]
        · by_cases hx3 : x = qr
          · subst hx3
            simp [mul_apply, Equiv.swap_apply_of_ne_of_ne h2.symm hpr_lt_qr.ne', hσ_pr, hτ_qr]
          · simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx1 hx3, hσ_eq, transposition_eq_swap,
              Equiv.swap_apply_of_ne_of_ne (fun h ↦ hx3 (τ.injective (h.trans hτ_qr.symm)))
                (fun h ↦ hx2 (τ.injective (h.trans hτ_pr.symm)))]
    have hlen_σ : (permCoxeterSystem n).length σ + 1 = (permCoxeterSystem n).length τ := by
      have h := hdesc_L₁ L₁.length le_rfl; rw [List.take_length] at h
      simpa [← hσ_eq] using (length_transposition_mul_add_one_eq_iff r τ).mpr h
    have hlt1 : (permCoxeterSystem n).length σ <
        (permCoxeterSystem n).length (σ * Equiv.swap a pr) := by
      refine (permCoxeterSystem_length_lt_mul_swap_iff σ (Fin.lt_def.mpr (by omega))).mpr ?_
      rw [hσa_eq, hσ_pr]
      have h1 : (τ a).val < r.val + 1 := by simpa [Fin.lt_def, val_strandSucc] using hτa_lt
      have h2 : (τ a).val ≠ r.val := fun h ↦ hτa_ne (Fin.ext (by simp [h]))
      exact Fin.lt_def.mpr (by simp; omega)
    have hlt2 : (permCoxeterSystem n).length (σ * Equiv.swap a pr) <
        (permCoxeterSystem n).length (σ * Equiv.swap a pr * Equiv.swap a qr) := by
      refine (permCoxeterSystem_length_lt_mul_swap_iff _ (Fin.lt_def.mpr (by omega))).mpr ?_
      simp only [mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (show qr ≠ a by intro h; omega) hpr_lt_qr.ne', hσ_pr, hσ_qr]
      exact Fin.lt_def.mpr (by simp)
    have hlen1 : (permCoxeterSystem n).length (σ * Equiv.swap a pr) =
        (permCoxeterSystem n).length σ + 1 := by
      rw [hbridge] at hlt2; have : (permCoxeterSystem n).length (τ * Equiv.swap a pr) =
        (permCoxeterSystem n).length τ + 1 := hlen_p; omega
    have hlen2 : (permCoxeterSystem n).length (σ * Equiv.swap a pr * Equiv.swap a qr) =
        (permCoxeterSystem n).length (σ * Equiv.swap a pr) + 1 := by
      rw [hbridge]; have : (permCoxeterSystem n).length (τ * Equiv.swap a pr) =
        (permCoxeterSystem n).length τ + 1 := hlen_p; omega
    refine pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L₁ ++ (a, pr) :: (a, qr) :: L₂,
      isKBruhatChain_append_iff.mpr ⟨hL₁_w, isKBruhatChain_cons_iff.mpr ⟨ha, hpr_ge, hlen1,
        isKBruhatChain_cons_iff.mpr ⟨ha, hqr_ge, hlen2, by
          change IsKBruhatChain m (σ * Equiv.swap a pr * Equiv.swap a qr) L₂
          rw [hbridge]; exact hL₂⟩⟩⟩,
      nodup_snd_insert_middle (hL'eq ▸ hnd') (hL'eq ▸ hqr_not_mem), ?_⟩
    conv_rhs => rw [hL'eq]
    simp only [swapProd_append, swapProd_cons, ← mul_assoc]
    change σ * Equiv.swap a pr * Equiv.swap a qr * swapProd L₂ = τ * Equiv.swap a pr * swapProd L₂
    rw [hbridge]

private theorem pieriKBruhat_mul_of_p2_mem_not_mem {m : ℕ} {r : Fin (n - 1)} {w u : Perm (Fin n)}
    (hw : (permCoxeterSystem n).length (transposition r * w) = (permCoxeterSystem n).length w + 1)
    (hp2 : PieriKBruhat m (transposition r * w) u)
    (hr : strand r ∈ pieriSupport m (transposition r * w) u)
    (hr1 : strandSucc r ∉ pieriSupport m (transposition r * w) u) :
    (permCoxeterSystem n).length (transposition r * u) = (permCoxeterSystem n).length u + 1 ∧
      PieriKBruhat m (transposition r * w) (transposition r * u) ∧
      pieriSupport m (transposition r * w) (transposition r * u) =
        insert (strandSucc r) (pieriSupport m (transposition r * w) u) := by
  set w' := transposition r * w; set pr := w⁻¹ (strand r); set qr := w⁻¹ (strandSucc r)
  have hpr_lt_qr : pr < qr := inv_strand_lt_inv_strandSucc_of_len hw
  have hw'_pr : w' pr = strandSucc r := by simp [w', mul_apply, pr]
  have hw'_qr : w' qr = strand r := by simp [w', mul_apply, qr]
  obtain ⟨L', hL', hnd', rfl⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp hp2
  rw [mem_pieriSupport_iff,
    show w'⁻¹ (strandSucc r) = pr from w'.injective (by simp [hw'_pr])] at hr1
  push Not at hr1; have hpr_ge : m ≤ pr.val := hr1.1
  have hqr_ge : m ≤ qr.val := hpr_ge.trans hpr_lt_qr.le
  have hpr_not_mem : pr ∉ L'.map Prod.snd := fun hmem ↦ not_lt_of_ge (hr1.2 hpr_ge)
    (by simpa [hw'_pr] using (isKBruhatChain_mem_snd_iff_gt hL' hpr_ge).mp hmem)
  have hqr_mem : qr ∈ L'.map Prod.snd := by
    rw [mem_pieriSupport_iff, show w'⁻¹ (strand r) = qr from w'.injective (by simp [hw'_qr])] at hr
    exact (isKBruhatChain_mem_snd_iff_gt hL' hqr_ge).mpr
      (by simpa [hw'_qr] using (hr.resolve_left (by omega)).2)
  obtain ⟨L₁, a, L₂, hL'eq, hqr_not₁, _⟩ := nodup_split_of_mem_snd hnd' hqr_mem
  obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp (hL'eq ▸ hL')
  obtain ⟨ha, _, hlen_p, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; dsimp only at ha hlen_p hL₂
  have hpr_not₁ : pr ∉ L₁.map Prod.snd := fun h ↦ hpr_not_mem (by rw [hL'eq]; simp [h])
  have hpr_not₂ : pr ∉ L₂.map Prod.snd := fun h ↦ hpr_not_mem (by rw [hL'eq]; simp [h])
  set τ₁ := w' * swapProd L₁; set τ₂ := τ₁ * Equiv.swap a qr
  have hτ₁_qr : τ₁ qr = strand r := by
    rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hqr_ge hqr_not₁, hw'_qr]
  have hτ₁_pr : τ₁ pr = strandSucc r := by
    rw [isKBruhatChain_apply_eq_of_not_mem_snd hL₁ hpr_ge hpr_not₁, hw'_pr]
  have hτ₂_a : τ₂ a = strand r := by simp [τ₂, mul_apply, hτ₁_qr]
  have hτ₂_pr : τ₂ pr = strandSucc r := by
    simp [τ₂, mul_apply, Equiv.swap_apply_of_ne_of_ne (show pr ≠ a by intro h; omega) hpr_lt_qr.ne,
      hτ₁_pr]
  have hstay : ∀ k : ℕ, k ≤ L₂.length →
      (τ₂ * swapProd (L₂.take k)) pr = strandSucc r ∧
      (τ₂ * swapProd (L₂.take k))⁻¹ (strand r) < pr := fun k hk ↦ by
    induction k with
    | zero =>
      exact ⟨by simpa [swapProd_nil] using hτ₂_pr,
        by simpa [swapProd_nil, show τ₂⁻¹ (strand r) = a from τ₂.injective (by simp [hτ₂_a])]
          using (Fin.lt_def.mpr (by omega) : a < pr)⟩
    | succ k ih =>
      obtain ⟨hpr_k, hr_lt⟩ := ih (Nat.le_of_succ_le hk)
      have hcov_k := isKBruhatChain_cover_step hL₂ hk
      set σ := τ₂ * swapProd (L₂.take k); set q := L₂[k]
      have hq1 := (hL₂.1 q (List.getElem_mem hk)).1; have hq2 := (hL₂.1 q (List.getElem_mem hk)).2
      have hq2_ne : q.2 ≠ pr := fun h ↦ hpr_not₂ (List.mem_map.mpr ⟨q, List.getElem_mem hk, h⟩)
      have hstep : τ₂ * swapProd (L₂.take (k + 1)) = σ * Equiv.swap q.1 q.2 := by
        rw [swapProd_take_succ hk, ← mul_assoc]
      rw [hstep]
      refine ⟨by simp [mul_apply, Equiv.swap_apply_of_ne_of_ne (show pr ≠ q.1 by intro h; omega)
        hq2_ne.symm, hpr_k], ?_⟩
      set pos := σ⁻¹ (strand r)
      rw [show (σ * Equiv.swap q.1 q.2)⁻¹ (strand r) = Equiv.swap q.1 q.2 pos by
        simp [pos, mul_inv_rev, Equiv.swap_inv, mul_apply]]
      by_cases hp1 : pos = q.1
      · rw [hp1, Equiv.swap_apply_left]; by_contra hnotlt; rw [hstep] at hcov_k
        obtain ⟨a', b', ha', hb', heq, hlt, hnobet⟩ := kBruhatCover_iff.mp hcov_k
        obtain ⟨ha_eq, hb_eq⟩ := KBruhatCover.unique_swap hq1 hq2 ha' hb' heq; subst ha_eq hb_eq
        have hσq1 : σ q.1 = strand r := by rw [← hp1]; simp [pos]
        have h1 : r.val < (σ q.2).val := by
          have : strand r < σ q.2 := hσq1 ▸ hlt; simpa [Fin.lt_def, val_strand] using this
        have hne : (σ q.2).val ≠ r.val + 1 := fun h ↦
          hq2_ne (σ.injective ((Fin.ext (by simp [h])).trans hpr_k.symm))
        exact hnobet pr (Fin.lt_def.mpr (by omega)) (lt_of_le_of_ne (not_lt.mp hnotlt) hq2_ne.symm)
          ⟨Fin.lt_def.mpr (by simp [hσq1, hpr_k]), Fin.lt_def.mpr (by simp [hpr_k]; omega)⟩
      · by_cases hp2 : pos = q.2
        · rw [hp2, Equiv.swap_apply_right]; exact Fin.lt_def.mpr (by omega)
        · rw [Equiv.swap_apply_of_ne_of_ne hp1 hp2]; exact hr_lt
  have hnot_desc_L₂ : ∀ k : ℕ, k ≤ L₂.length →
      ¬ (permCoxeterSystem n).IsLeftDescent (τ₂ * swapProd (L₂.take k)) r := fun k hk ↦ by
    obtain ⟨hpr_k, hr_lt⟩ := hstay k hk
    rw [isLeftDescent_permCoxeterSystem_iff,
      show (τ₂ * swapProd (L₂.take k))⁻¹ (strandSucc r) = pr from
        (τ₂ * swapProd (L₂.take k)).injective (by simp [hpr_k])]
    exact not_lt.mpr hr_lt.le
  have hu_eq : w' * swapProd L' = τ₂ * swapProd L₂ := by
    rw [hL'eq]; simp [τ₂, τ₁, swapProd_append, swapProd_cons, mul_assoc]
  have hlen_u' : (permCoxeterSystem n).length (transposition r * (w' * swapProd L')) =
      (permCoxeterSystem n).length (w' * swapProd L') + 1 := by
    rw [hu_eq]; exact (length_transposition_mul_eq_add_one_iff r _).mpr
      (by simpa using hnot_desc_L₂ L₂.length le_rfl)
  have hτ₂_swap : τ₂ * Equiv.swap a pr = transposition r * τ₂ := by
    rw [Equiv.mul_swap_eq_swap_mul, hτ₂_a, hτ₂_pr, ← transposition_eq_swap]
  let Lnew := L₁ ++ (a, qr) :: (a, pr) :: L₂
  have hLnew : IsKBruhatChain m w' Lnew :=
    isKBruhatChain_append_iff.mpr ⟨hL₁, isKBruhatChain_cons_iff.mpr ⟨ha, hqr_ge, hlen_p,
      isKBruhatChain_cons_iff.mpr ⟨ha, hpr_ge, by
        change (permCoxeterSystem n).length (τ₂ * Equiv.swap a pr) = _
        rw [hτ₂_swap]; exact (length_transposition_mul_eq_add_one_iff r τ₂).mpr
          (by simpa [swapProd_nil] using hnot_desc_L₂ 0 (Nat.zero_le _)), by
        change IsKBruhatChain m (τ₂ * Equiv.swap a pr) L₂
        rw [hτ₂_swap]; exact isKBruhatChain_left_mul_of_not_isLeftDescent hL₂ hnot_desc_L₂⟩⟩⟩
  have hprod_new : w' * swapProd Lnew = transposition r * (w' * swapProd L') := by
    rw [hu_eq]; simp only [Lnew, swapProd_append, swapProd_cons, ← mul_assoc]
    change τ₂ * Equiv.swap a pr * swapProd L₂ = transposition r * τ₂ * swapProd L₂; rw [hτ₂_swap]
  refine ⟨hlen_u', pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨Lnew, hLnew,
    nodup_snd_insert_middle (hL'eq ▸ hnd') (hL'eq ▸ hpr_not_mem), hprod_new⟩, ?_⟩
  have hdec2 := isKBruhatChain_decreasing_finset_eq hLnew; rw [hprod_new] at hdec2
  have htofin : (Lnew.map Prod.snd).toFinset = insert pr (L'.map Prod.snd).toFinset := by
    ext b; simp only [Lnew, hL'eq, List.mem_toFinset, Finset.mem_insert, List.map_append,
      List.map_cons, List.mem_append, List.mem_cons]; tauto
  rw [pieriSupport, pieriSupport, isKBruhatChain_decreasing_finset_eq hL', hdec2, htofin,
    Finset.image_insert, hw'_pr, Finset.union_insert]

private theorem pieriKBruhat_or_of_p3 {m : ℕ} {r : Fin (n - 1)} {w u : Perm (Fin n)}
    (hu : (permCoxeterSystem n).length (transposition r * u) = (permCoxeterSystem n).length u + 1)
    (hp3 : PieriKBruhat m (transposition r * w) (transposition r * u)) :
    PieriKBruhat m w u ∨ PieriKBruhat m (transposition r * w) u := by
  classical
  set w' := transposition r * w; set u' := transposition r * u
  obtain ⟨L, hL, hnd, hprod⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp hp3
  have hu'_desc : (permCoxeterSystem n).IsLeftDescent u' r :=
    (length_transposition_mul_add_one_eq_iff r u').mp (by
      simpa [u', transposition_mul_cancel_left] using hu.symm)
  by_cases hnot : ∃ j : ℕ, j ≤ L.length ∧
      ¬ (permCoxeterSystem n).IsLeftDescent (w' * swapProd (L.take j)) r
  · right
    let S := (Finset.range (L.length + 1)).filter fun j ↦
      ¬ (permCoxeterSystem n).IsLeftDescent (w' * swapProd (L.take j)) r
    have hSne : S.Nonempty := let ⟨j, hj, hjd⟩ := hnot
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hjd⟩⟩
    set i := S.max' hSne
    have hi_mem : i ∈ Finset.range (L.length + 1) ∧
        ¬ (permCoxeterSystem n).IsLeftDescent (w' * swapProd (L.take i)) r :=
      Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hi_le : i ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem.1)
    have hi_lt : i < L.length := lt_of_le_of_ne hi_le fun heq ↦
      hi_mem.2 (by rw [heq, List.take_length, hprod]; exact hu'_desc)
    have hdesc_after : ∀ k : ℕ, i < k → k ≤ L.length →
        (permCoxeterSystem n).IsLeftDescent (w' * swapProd (L.take k)) r := fun k hki hk ↦ by
      by_contra hnd_k
      exact not_lt_of_ge (Finset.le_max' S k
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hnd_k⟩)) hki
    set L₁ := L.take i; set a := L[i].1; set b := L[i].2; set L₂ := L.drop (i + 1)
    have hsplit : L = L₁ ++ (a, b) :: L₂ := list_split_at L hi_lt
    obtain ⟨hL₁, hrest⟩ := isKBruhatChain_append_iff.mp (hsplit ▸ hL)
    obtain ⟨ha, hb, hlen_i, hL₂⟩ := isKBruhatChain_cons_iff.mp hrest; dsimp only at ha hb hlen_i hL₂
    set τ := w' * swapProd L₁
    have hdesc_next : (permCoxeterSystem n).IsLeftDescent (τ * Equiv.swap a b) r := by
      have h := hdesc_after (i + 1) (Nat.lt_succ_self i) hi_lt
      rw [swapProd_take_succ hi_lt, ← mul_assoc] at h; exact h
    obtain ⟨_, _, hτeq⟩ :=
      kBruhatCover_eq_left_mul_of_flip ha hb ⟨a, b, ha, hb, rfl, hlen_i⟩ hi_mem.2 hdesc_next
    have hL₂' : IsKBruhatChain m τ L₂ := by
      have h := isKBruhatChain_left_mul_of_isLeftDescent (r := r) hL₂ fun k hk ↦ ?_
      · simpa only [hτeq, transposition_mul_cancel_left] using h
      · have hk' : i + 1 + k ≤ L.length := by simp only [L₂, List.length_drop] at hk; omega
        have htake_eq : L.take (i + 1 + k) = L₁ ++ (a, b) :: L₂.take k := by
          have hL₁_len : L₁.length = i := by simp [L₁, Nat.min_eq_left hi_lt.le]
          conv_lhs => rw [hsplit]
          rw [List.take_append, hL₁_len, List.take_of_length_le (by omega),
            show i + 1 + k - i = k + 1 by omega, List.take_succ_cons]
        have h := hdesc_after (i + 1 + k) (by omega) hk'
        rw [htake_eq, swapProd_append, swapProd_cons, ← mul_assoc, ← mul_assoc] at h; exact h
    have hprod' : w' * swapProd (L₁ ++ L₂) = u := by
      have h1 : w' * swapProd L = transposition r * (w' * swapProd (L₁ ++ L₂)) := by
        rw [hsplit, swapProd_append, swapProd_cons, swapProd_append]
        calc w' * (swapProd L₁ * (Equiv.swap a b * swapProd L₂))
            = (τ * Equiv.swap a b) * swapProd L₂ := by simp [τ, mul_assoc]
          _ = transposition r * τ * swapProd L₂ := by rw [hτeq]
          _ = transposition r * (w' * (swapProd L₁ * swapProd L₂)) := by simp [τ, mul_assoc]
      rw [hprod] at h1; exact mul_left_cancel h1.symm
    exact pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L₁ ++ L₂,
      isKBruhatChain_append_iff.mpr ⟨hL₁, hL₂'⟩, (nodup_snd_delete_middle (hsplit ▸ hnd)).1, hprod'⟩
  · left; push Not at hnot
    exact pieriKBruhat_iff_exists_isKBruhatChain.mpr ⟨L,
      by simpa [w', transposition_mul_cancel_left] using
        isKBruhatChain_left_mul_of_isLeftDescent hL hnot, hnd,
      by have h1 := congrArg (transposition r * ·) hprod
         simpa [w', u', ← mul_assoc, transposition_mul_self] using h1⟩

/-- **Five-case left-descent dichotomy for `PieriKBruhat`**: whenever $s_r = (r\,\,r+1)$ ascends
$w$ ($\ell(s_r w) = \ell(w) + 1$), letting $w' = s_r w$, $u' = s_r u$,
$P_1 = (w \xrightarrow{r_m} u)$, $P_2 = (w' \xrightarrow{r_m} u)$, and
$P_3 = (\ell(u') = \ell(u) + 1 \wedge w' \xrightarrow{r_m} u')$, exactly one of the five
mutually exclusive regimes holds, with the exact update law for `pieriSupport`. -/
theorem pieriKBruhat_left_dichotomy {m : ℕ} {r : Fin (n - 1)} {w u : Perm (Fin n)}
    (hw : (permCoxeterSystem n).length (transposition r * w) =
      (permCoxeterSystem n).length w + 1) :
    let w' := transposition r * w; let u' := transposition r * u
    let P1 := PieriKBruhat m w u; let P2 := PieriKBruhat m w' u
    let P3 := (permCoxeterSystem n).length u' = (permCoxeterSystem n).length u + 1 ∧
      PieriKBruhat m w' u'
    (P1 ∧ ¬ P2 ∧ P3 ∧ pieriSupport m w u = (pieriSupport m w' u').image (transposition r)) ∨
    (¬ P1 ∧ P2 ∧ ¬ P3 ∧ (strand r ∈ pieriSupport m w' u ↔ strandSucc r ∈ pieriSupport m w' u)) ∨
    (P1 ∧ P2 ∧ ¬ P3 ∧ strand r ∉ pieriSupport m w' u ∧ strandSucc r ∈ pieriSupport m w' u ∧
      pieriSupport m w u = insert (strand r) (pieriSupport m w' u)) ∨
    (¬ P1 ∧ P2 ∧ P3 ∧ strand r ∈ pieriSupport m w' u ∧ strandSucc r ∉ pieriSupport m w' u ∧
      pieriSupport m w' u' = insert (strandSucc r) (pieriSupport m w' u)) ∨
    (¬ P1 ∧ ¬ P2 ∧ ¬ P3) := by
  intro w' u' P1 P2 P3
  by_cases hp1 : P1
  · obtain ⟨L, hL, hnd, rfl⟩ := pieriKBruhat_iff_exists_isKBruhatChain.mp hp1
    by_cases hflip : ∃ j : ℕ, j ≤ L.length ∧
        (permCoxeterSystem n).IsLeftDescent (w * swapProd (L.take j)) r
    · obtain ⟨hp2, hnp3, hnr, hr1, hsupp⟩ := pieriKBruhat_left_of_p1_flip
        ((length_transposition_mul_eq_add_one_iff r w).mp hw) hL hnd hflip
      exact Or.inr (Or.inr (Or.inl ⟨hp1, hp2, hnp3, hnr, hr1, hsupp⟩))
    · push Not at hflip
      obtain ⟨hnp2, hlen, hp3, hsupp⟩ := pieriKBruhat_left_of_p1_no_flip hw hL hnd hflip
      exact Or.inl ⟨hp1, hnp2, ⟨hlen, hp3⟩, hsupp⟩
  · by_cases hp2 : P2
    · by_cases hr : strand r ∈ pieriSupport m w' u
      · by_cases hr1 : strandSucc r ∈ pieriSupport m w' u
        · refine Or.inr (Or.inl ⟨hp1, hp2, ?_, ⟨fun _ ↦ hr1, fun _ ↦ hr⟩⟩)
          rintro ⟨hlen_u', hp3⟩
          have hlt_card :
              (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u b < w' b).card <
              (Finset.univ.filter fun b : Fin n ↦ m ≤ b.val ∧ u' b < w' b).card := by
            have := hp2.length_le; rw [hp2.card_decreasing_eq, hp3.card_decreasing_eq, hlen_u']
            omega
          obtain ⟨b, hb1, hb2⟩ := Finset.not_subset.mp
            (fun hsub ↦ not_le_of_gt hlt_card (Finset.card_le_card hsub))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hb1 hb2
          have hub := eq_strandSucc_of_transposition_lt (x := u b)
            (by simpa [u', mul_apply] using hb1.2.trans_le (hb2 hb1.1))
          have hw'b : w' b = strandSucc r := by
            have h1 : (w' b).val ≤ r.val + 1 := by
              have : w' b ≤ strandSucc r := hub.1 ▸ hb2 hb1.1
              simpa [Fin.le_def, val_strandSucc] using this
            have h2 : r.val < (w' b).val := by
              have : strand r < w' b := by simpa [u', mul_apply, hub.2] using hb1.2
              simpa [Fin.lt_def, val_strand] using this
            exact Fin.ext (by simp; omega)
          rw [mem_pieriSupport_iff,
            show w'⁻¹ (strandSucc r) = b from w'.injective (by simp [hw'b])] at hr1
          rcases hr1 with hbad | ⟨_, hbad⟩
          · omega
          · rw [hub.1] at hbad; exact lt_irrefl _ hbad
        · obtain ⟨hlen_u', hp3, hsupp⟩ := pieriKBruhat_mul_of_p2_mem_not_mem hw hp2 hr hr1
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp1, hp2, ⟨hlen_u', hp3⟩, hr, hr1, hsupp⟩)))
      · by_cases hr1 : strandSucc r ∈ pieriSupport m w' u
        · exact absurd (pieriKBruhat_of_p2_not_mem_mem hw hp2 hr hr1) hp1
        · refine Or.inr (Or.inl ⟨hp1, hp2, ?_, ⟨fun h ↦ absurd h hr, fun h ↦ absurd h hr1⟩⟩)
          rintro ⟨_, hp3⟩; rw [mem_pieriSupport_iff] at hr; push Not at hr
          set qr := w'⁻¹ (strand r)
          have hu_qr : u qr = strand r :=
            le_antisymm (by simpa [qr] using hp2.kBruhatLE.le_apply_of_le hr.1) (hr.2 hr.1)
          have hle := hp3.kBruhatLE.le_apply_of_le hr.1
          rw [show u' qr = strandSucc r by simp [u', mul_apply, hu_qr],
            show w' qr = strand r by simp [qr]] at hle
          exact not_lt_of_ge hle (Fin.lt_def.mpr (by simp))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1, hp2, fun ⟨hlen_u', hp3⟩ ↦
        (pieriKBruhat_or_of_p3 hlen_u' hp3).elim hp1 hp2⟩)))

/-- Equivalence between `pieriSupport` equivariance under `transposition r` and `pieriRevSupport`
equivariance under `Fin.revPerm * transposition r * Fin.revPerm`. -/
theorem pieriRevSupport_image_conj_revPerm_eq {m : ℕ} {r : Fin (n - 1)} {w u w' u' : Perm (Fin n)} :
    pieriSupport m w u = (pieriSupport m w' u').image (transposition r) ↔
      pieriRevSupport m w u =
        (pieriRevSupport m w' u').image
          ((Fin.revPerm : Perm (Fin n)) * transposition r * (Fin.revPerm : Perm (Fin n))) := by
  have hcomm :
      (pieriRevSupport m w' u').image
          ((Fin.revPerm : Perm (Fin n)) * transposition r * (Fin.revPerm : Perm (Fin n))) =
        ((pieriSupport m w' u').image (transposition r)).image Fin.rev := by
    rw [pieriRevSupport, Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ ↦ by
      simp only [Function.comp_apply, mul_apply, Fin.revPerm_apply, Fin.rev_rev]
  rw [hcomm, pieriRevSupport]
  exact ⟨fun h ↦ congrArg (Finset.image Fin.rev) h, fun h ↦ by
    simpa [Finset.image_image, Function.comp_def] using congrArg (Finset.image Fin.rev) h⟩

end LeftDichotomy

/-! ### Section 7: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3`: `KBruhatCover 1 1 (swap 0 1)` holds. -/
theorem kBruhatCover_finThree_witness :
    KBruhatCover 1 (1 : Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 1) :=
  kBruhatCover_iff.mpr ⟨0, 1, by decide, by decide, by simp, by decide, fun k h1 h2 ↦ by omega⟩
/-- Negative witness on `Fin 3`: `swap 0 2` is not a `1`-Bruhat cover of `1` (length jump `3`). -/
theorem not_kBruhatCover_finThree_witness :
    ¬ KBruhatCover 1 (1 : Perm (Fin 3)) (Equiv.swap (0 : Fin 3) 2) := by
  rw [kBruhatCover_iff]; rintro ⟨a, b, ha, hb, heq, _, hnobet⟩
  obtain ⟨rfl, rfl⟩ := eq_of_mul_swap_eq_mul_swap (w' := (1 : Perm (Fin 3)))
    (by decide : (0 : Fin 3) < 2) (Fin.lt_def.mpr (by omega)) (by simpa using heq)
  exact hnobet 1 (by decide) (by decide) (by decide)
/-- Sharpness witness on `Fin 3` separating `KBruhatLE` from `PieriKBruhat`:
`1 ≤_2 (swap 1 2 * swap 0 2)` holds via two steps sharing endpoint `b = 2`. -/
theorem kBruhatLE_not_pieriKBruhat_finThree_witness :
    let u : Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 2
    KBruhatLE 2 (1 : Perm (Fin 3)) u ∧ ¬ PieriKBruhat 2 (1 : Perm (Fin 3)) u := by
  intro u
  have h1 : KBruhatCover 2 (1 : Perm (Fin 3)) (Equiv.swap 1 2) :=
    kBruhatCover_iff.mpr ⟨1, 2, by decide, by decide, by simp, by decide, fun k h1 h2 ↦ by omega⟩
  have h2 : KBruhatCover 2 (Equiv.swap (1 : Fin 3) 2) u :=
    kBruhatCover_iff.mpr ⟨0, 2, by decide, by decide, rfl, by decide, fun k h1 h2 ↦ by
      have hk : k = 1 := Fin.ext (by omega); subst hk; decide⟩
  refine ⟨(KBruhatLE.single h1).trans (KBruhatLE.single h2), fun hp ↦ ?_⟩
  have hcard := hp.card_decreasing_eq; have ha := h1.length_eq; have hb := h2.length_eq
  have hsub : (Finset.univ.filter fun b : Fin 3 ↦ 2 ≤ b.val ∧ u b < (1 : Perm (Fin 3)) b) ⊆
      {(2 : Fin 3)} := fun b hb ↦
    Finset.mem_singleton.mpr (Fin.ext (by have := (Finset.mem_filter.mp hb).2.1; omega))
  have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
  rw [CoxeterSystem.length_one] at ha hcard; omega
/-- Positive witness on `Fin 3` for `PieriKBruhat` and `pieriCycle`. -/
theorem pieriKBruhat_pieriCycle_finThree_witness :
    PieriKBruhat 1 (1 : Perm (Fin 3)) (pieriCycle 3 1 2) ∧
      (permCoxeterSystem 3).length (pieriCycle 3 1 2) = 2 := by
  have heq : pieriCycle 3 1 2 = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 := by
    ext k; fin_cases k <;> decide
  have h2 : KBruhatCover 1 (Equiv.swap (0 : Fin 3) 1) (pieriCycle 3 1 2) :=
    kBruhatCover_iff.mpr ⟨0, 2, by decide, by decide, heq, by decide, fun k h1 h2 ↦ by
      have hk : k = 1 := Fin.ext (by omega); subst hk; decide⟩
  have hlen : (permCoxeterSystem 3).length (pieriCycle 3 1 2) = 2 :=
    pieriCycle_length (by decide) (by decide)
  refine ⟨pieriKBruhat_iff_kBruhatLE_and_card_decreasing.mpr
    ⟨(KBruhatLE.single kBruhatCover_finThree_witness).trans (KBruhatLE.single h2), ?_⟩, hlen⟩
  rw [hlen, CoxeterSystem.length_one]
  have hfilt : (Finset.univ.filter fun b : Fin 3 ↦
      1 ≤ b.val ∧ pieriCycle 3 1 2 b < (1 : Perm (Fin 3)) b) = {1, 2} := by
    ext b; fin_cases b <;> decide
  rw [hfilt]; decide

end Witnesses

end Equiv.Perm
