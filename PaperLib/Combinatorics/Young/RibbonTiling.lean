module

public import PaperLib.Combinatorics.Young.CoreTranspose

import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.Data.Finset.Sort

/-!
# Characterization of Ribbon Tileability and the Ribbon Sign Theorem

This module proves the core–quotient characterization of $t$-ribbon tileability of skew Young
diagrams and the invariance and conjugate duality of the $t$-ribbon sign `YoungDiagram.ribbonSign`
in terms of Macdonald's runner-sorting permutations `YoungDiagram.runnerSortPerm`.

Re-exports `PaperLib.Combinatorics.Young.RunnerPerm` and
`PaperLib.Combinatorics.Young.CoreTranspose`.

## Main declarations

- `YoungDiagram.sign_runnerSortPerm_of_isRimHook`,
  `YoungDiagram.sign_runnerSortPerm_eq_neg_one_pow_totalHeight_mul`: runner-sorting permutation
  sign change under single $t$-rim-hook addition and along arbitrary $t$-ribbon decompositions.
- `YoungDiagram.ribbonSign`, `YoungDiagram.ribbonSign_eq_neg_one_pow_totalHeight`,
  `YoungDiagram.ribbonSign_eq_sign_mul_sign`, `YoungDiagram.neg_one_pow_totalHeight_eq_of_decomp`:
  well-definedness and decomposition/bound invariance of the $t$-ribbon sign.
- `YoungDiagram.isRibbonTileable_iff`: characterization of $t$-ribbon tileability by equality of
  $t$-cores and componentwise containment of Macdonald $t$-quotients.
- `YoungDiagram.ribbonSign_mul_transpose`: conjugate sign relation between `μ / ν` and
  `μ.transpose / ν.transpose`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

local macro "update_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try simp only [Function.update_self, Function.update_of_ne, Function.update_apply,
      ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte] $(loc)?
    all_goals try (split_ifs $(loc)? <;> first | rfl | (exfalso; omega) | skip)
    all_goals try rfl))

local macro "update_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    try simp only [Function.update_self, Function.update_of_ne, Function.update_apply,
      ne_eq, not_false_eq_true, ↓reduceIte, ↓reduceDIte, $xs,*] $(loc)?
    all_goals try (split_ifs $(loc)? <;> first | rfl | (exfalso; omega) | skip)
    all_goals try rfl))

section RibbonTilingAndSign

private lemma image_range_of_range_eq_update {N : ℕ} {f g : ℕ → ℕ}
    (hf : Set.InjOn f (Set.Iio N)) {b : ℕ} (hbr : b < N) (val : ℕ)
    (hrange : Set.range (fun i : Fin N ↦ g i) =
      Set.range (Function.update (fun i : Fin N ↦ f i) ⟨b, hbr⟩ val)) :
    (Finset.range N).image g = insert val (((Finset.range N).image f).erase (f b)) := by
  ext x
  have hmem_ran : x ∈ (Finset.range N).image g ↔ x ∈ Set.range (fun i : Fin N ↦ g i) := by
    simp [Finset.mem_image, Finset.mem_range, Set.mem_range, Fin.exists_iff]
  rw [hmem_ran, hrange]
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_range,
    Set.mem_range]
  constructor
  · rintro ⟨i, hi_eq⟩
    rcases eq_or_ne i ⟨b, hbr⟩ with rfl | hib
    · update_simp at hi_eq; exact Or.inl hi_eq.symm
    · update_simp at hi_eq
      exact Or.inr ⟨fun hEq ↦ hib (Fin.ext (hf i.isLt hbr (hi_eq.trans hEq))), i.val, i.isLt, hi_eq⟩
  · rintro (rfl | ⟨hne, i, hi, rfl⟩)
    · exact ⟨⟨b, hbr⟩, by update_simp⟩
    · have hib : (⟨i, hi⟩ : Fin N) ≠ ⟨b, hbr⟩ := fun hEq ↦ hne (congrArg f (Fin.mk.inj hEq))
      exact ⟨⟨i, hi⟩, by update_simp⟩

private lemma image_betaNumber_of_isRimHook {t N a b : ℕ} {μ ν : YoungDiagram}
    (h : IsRimHook μ ν) (hcard : μ.card = ν.card + t)
    (hab : rimHookRows μ ν = Finset.Icc a b) (hbr : b < N) :
    (Finset.range N).image (μ.betaNumber N) =
      insert (ν.betaNumber N b + t)
        (((Finset.range N).image (ν.betaNumber N)).erase (ν.betaNumber N b)) := by
  have hcyc := h.update_betaNumber_eq_comp_cycleIcc hab hbr (r := N)
  rw [show μ.card - ν.card = t by omega] at hcyc
  exact image_range_of_range_eq_update (ν.injOn_betaNumber N) hbr _
    (by rw [hcyc, EquivLike.range_comp])

private lemma betaNumber_head_of_isRimHook {t N a b : ℕ} {μ ν : YoungDiagram}
    (h : IsRimHook μ ν) (hcard : μ.card = ν.card + t)
    (hab_le : a ≤ b) (hab : rimHookRows μ ν = Finset.Icc a b) (hbr : b < N) :
    μ.betaNumber N a = ν.betaNumber N b + t := by
  have : NeZero N := ⟨by omega⟩
  have hcyc0 := congrFun (h.update_betaNumber_eq_comp_cycleIcc hab hbr (r := N)) ⟨b, hbr⟩
  simp only [Function.update_self, Function.comp_apply] at hcyc0
  rw [Fin.cycleIcc_of_last (Fin.mk_le_mk.mpr hab_le), show μ.card - ν.card = t by omega] at hcyc0
  exact hcyc0.symm

private lemma card_filter_betaNumber_eq_image (d : YoungDiagram) (N : ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    ((Finset.range N).filter fun i ↦ P (d.betaNumber N i)).card =
      (((Finset.range N).image (d.betaNumber N)).filter P).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn]
  intro i₁ hi₁ i₂ hi₂ heq
  exact d.injOn_betaNumber N
    (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).left)
    (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).left) heq

private lemma eq_of_image_betaNumber_eq {m : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ m) (hν : ν.colLen 0 ≤ m)
    (himg : (Finset.range m).image (μ.betaNumber m) = (Finset.range m).image (ν.betaNumber m)) :
    μ = ν := by
  have hrange : Set.range (fun k : Fin m ↦ μ.betaNumber m k) =
      Set.range (fun k : Fin m ↦ ν.betaNumber m k) := by
    ext q
    have h1 (d : YoungDiagram) : q ∈ Set.range (fun k : Fin m ↦ d.betaNumber m k) ↔
        q ∈ (Finset.range m).image (d.betaNumber m) := by simp [Fin.exists_iff]
    rw [h1 μ, h1 ν, himg]
  have hfun := ((μ.strictAnti_betaNumber m).range_inj_of_wellFoundedGT
    (ν.strictAnti_betaNumber m)).mp hrange
  exact eq_of_betaNumber_eq hμ hν fun k hk ↦ congrFun hfun ⟨k, hk⟩

private lemma exists_quot_index_of_betaNumber {t n : ℕ} (ht : 1 ≤ t) {d : YoungDiagram}
    (hdN : d.colLen 0 ≤ n * t) {s : Fin t} {i : ℕ} (hi : i < n * t)
    (hmod : d.betaNumber (n * t) i % t = s.val) :
    ∃ k < d.runnerCount t (n * t) s.val,
      d.betaNumber (n * t) i =
        t * (d.macdonaldQuotient t s).betaNumber (d.runnerCount t (n * t) s.val) k + s.val := by
  have hi_mem : i ∈ Set.range ⇑((d.runnerIndexSet t (n * t) s.val).orderEmbOfFin
      (card_runnerIndexSet t d (n * t) s.val)) := by
    rw [Finset.range_orderEmbOfFin]; exact mem_runnerIndexSet_iff.mpr ⟨hi, hmod⟩
  obtain ⟨k, hk_eq⟩ := hi_mem
  have hrun := runner_betaNumber_eq ht hdN s.isLt k.isLt
  rw [macdonaldQuot_val] at hrun
  exact ⟨k.val, k.isLt, by simpa [hk_eq] using hrun⟩

private lemma filter_Ioo_insert_erase (S : Finset ℕ) (v t : ℕ) :
    ((insert (v + t) (S.erase v)).filter fun x ↦ v < x ∧ x < v + t) =
      S.filter fun x ↦ v < x ∧ x < v + t := by
  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
  exact ⟨fun ⟨hx_or, h1, h2⟩ ↦ hx_or.elim (fun heq ↦ absurd h2 (heq ▸ lt_irrefl _))
      (fun ⟨_, hx⟩ ↦ ⟨hx, h1, h2⟩),
    fun ⟨hx, h1, h2⟩ ↦ ⟨Or.inr ⟨h1.ne', hx⟩, h1, h2⟩⟩

/-- **Runner-sorting sign change under a single $t$-rim-hook addition**:
if `μ.IsRimHook ν`, `μ.card = ν.card + t` with `1 ≤ t`, and `μ.colLen 0 ≤ N`, then
`sgn(w_t(μ; N)) = (-1) ^ (μ.rimHookHeight ν) * sgn(w_t(ν; N))`. -/
theorem sign_runnerSortPerm_of_isRimHook {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram}
    (h : IsRimHook μ ν) (hcard : μ.card = ν.card + t) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    Equiv.Perm.sign (μ.runnerSortPerm t N) =
      (-1 : ℤˣ) ^ (μ.rimHookHeight ν) * Equiv.Perm.sign (ν.runnerSortPerm t N) := by
  obtain ⟨a, b, hab_le, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hbr : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hN
  have har : a < N := hab_le.trans_lt hbr
  have : NeZero N := ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hbr)⟩
  have hcyc := h.update_betaNumber_eq_comp_cycleIcc hab hbr (r := N)
  rw [show μ.card - ν.card = t by omega] at hcyc
  let af : Fin N := ⟨a, har⟩
  let bf : Fin N := ⟨b, hbr⟩
  let τ : Equiv.Perm (Fin N) := Fin.cycleIcc af bf
  have hab_f : af ≤ bf := Fin.mk_le_mk.mpr hab_le
  have hsign_τ : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (μ.rimHookHeight ν) := by
    rw [Fin.sign_cycleIcc_of_le hab_f, rimHookHeight_eq_sub hab]
  have hval_add_one (x : Fin N) (hx : x.val + 1 < N) : (x + 1 : Fin N).val = x.val + 1 := by
    simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hx]
  have hmod_τ (i : Fin N) : μ.betaNumber N (τ i) % t = ν.betaNumber N i % t := by
    have hi := congrFun hcyc i
    dsimp only [Function.comp_apply] at hi
    rcases eq_or_ne i bf with rfl | hib <;> update_simp at hi
    · rw [← hi, Nat.add_mod_right]
    · rw [← hi]
  have hperm_eq : τ * ν.runnerSortPerm t N = μ.runnerSortPerm t N := by
    rw [eq_runnerSortPerm_iff_mod_mono]
    refine ⟨fun j₁ j₂ hj ↦ by
        simp only [Equiv.Perm.mul_apply, hmod_τ]
        exact mod_betaNumber_runnerSortPerm_mono t ν N hj,
      fun j₁ j₂ hj hmod ↦ ?_⟩
    simp only [Equiv.Perm.mul_apply] at hmod ⊢
    have hmod2 : ν.betaNumber N (ν.runnerSortPerm t N j₁) % t =
        ν.betaNumber N (ν.runnerSortPerm t N j₂) % t := by
      simpa only [hmod_τ] using hmod
    have hlt_val := val_runnerSortPerm_lt_of_mod_eq hj hmod2
    set i₁ := ν.runnerSortPerm t N j₁
    set i₂ := ν.runnerSortPerm t N j₂
    have hnot_mid : ¬ (af ≤ i₁ ∧ i₁ < bf ∧ i₂ = bf) := by
      rintro ⟨ha1, h1b, hi2b⟩
      have h1 : ν.betaNumber N bf < ν.betaNumber N i₁ :=
        ν.betaNumber_lt_betaNumber (hi2b ▸ hlt_val) hbr
      have hsucc_lt : i₁.val + 1 < N := by have : i₁.val < b := h1b; omega
      have hupdate_a := congrFun hcyc bf
      have hupdate_1 := congrFun hcyc i₁
      dsimp only [Function.comp_apply] at hupdate_a hupdate_1
      update_simp [h1b.ne] at hupdate_a hupdate_1
      rw [Fin.cycleIcc_of_last hab_f] at hupdate_a
      rw [Fin.cycleIcc_of_ge_of_lt ha1 h1b, hval_add_one i₁ hsucc_lt] at hupdate_1
      have h2 : μ.betaNumber N (i₁.val + 1) < μ.betaNumber N a :=
        μ.betaNumber_lt_betaNumber (by have : a ≤ i₁.val := ha1; omega) hsucc_lt
      have hlt_t : ν.betaNumber N i₁ < ν.betaNumber N bf + t := by
        change ν.betaNumber N bf + t = μ.betaNumber N a at hupdate_a; omega
      have hmod_eq : ν.betaNumber N i₁ % t = ν.betaNumber N bf % t := by simpa [hi2b] using hmod2
      have hd1 := Nat.div_add_mod (ν.betaNumber N i₁) t
      have hd2 := Nat.div_add_mod (ν.betaNumber N bf) t
      have hdiv_lt : ν.betaNumber N bf / t < ν.betaNumber N i₁ / t := by
        by_contra hge
        have := Nat.mul_le_mul_left t (Nat.not_lt.mp hge)
        omega
      have := Nat.mul_le_mul_left t hdiv_lt
      linarith
    change (τ i₁).val < (τ i₂).val
    rcases lt_trichotomy i₁ af with h1a | h1a_eq | ha1
    · rw [Fin.cycleIcc_of_lt h1a]
      rcases lt_trichotomy i₂ bf with h2b | h2b_eq | hb2
      · rcases lt_or_ge i₂ af with h2a | ha2
        · rw [Fin.cycleIcc_of_lt h2a]; exact hlt_val
        · rw [Fin.cycleIcc_of_ge_of_lt ha2 h2b,
            hval_add_one i₂ (by change i₂.val < b at h2b; omega)]
          have : i₁.val < a := h1a; omega
      · rw [h2b_eq, Fin.cycleIcc_of_last hab_f]; exact h1a
      · rw [Fin.cycleIcc_of_gt hb2]; exact hlt_val
    · have hlt' : af < i₂ := h1a_eq ▸ hlt_val
      rcases lt_trichotomy i₂ bf with h2b | h2b_eq | hb2
      · have hne : af ≠ bf := (h2b.trans_le' hlt'.le).ne
        rw [h1a_eq, Fin.cycleIcc_of_ge_of_lt le_rfl (lt_of_le_of_ne hab_f hne),
          Fin.cycleIcc_of_ge_of_lt hlt'.le h2b,
          hval_add_one af (by change a < i₂.val at hlt'; change i₂.val < b at h2b; omega),
          hval_add_one i₂ (by change i₂.val < b at h2b; omega)]
        change a < i₂.val at hlt'; omega
      · exact absurd ⟨h1a_eq.symm.le, h1a_eq ▸ hlt'.trans_eq h2b_eq, h2b_eq⟩ hnot_mid
      · rcases eq_or_lt_of_le hab_f with heq_ab | hlt_ab
        · rw [h1a_eq, heq_ab]; dsimp only [τ]
          rw [heq_ab, Fin.cycleIcc_of_last le_rfl, Fin.cycleIcc_of_gt hb2]; exact hb2
        · rw [h1a_eq, Fin.cycleIcc_of_ge_of_lt le_rfl hlt_ab, Fin.cycleIcc_of_gt hb2,
            hval_add_one af (by change a < b at hlt_ab; change a + 1 < N; omega)]
          change a < b at hlt_ab; change b < i₂.val at hb2; dsimp only [af]; omega
    · rcases lt_trichotomy i₁ bf with h1b | h1b_eq | hb1
      · rw [Fin.cycleIcc_of_ge_of_lt ha1.le h1b,
          hval_add_one i₁ (by change i₁.val < b at h1b; omega)]
        rcases lt_trichotomy i₂ bf with h2b | h2b_eq | hb2
        · rw [Fin.cycleIcc_of_ge_of_lt (ha1.le.trans hlt_val.le) h2b,
            hval_add_one i₂ (by change i₂.val < b at h2b; omega)]
          change i₁.val < i₂.val at hlt_val; omega
        · exact absurd ⟨ha1.le, h1b, h2b_eq⟩ hnot_mid
        · rw [Fin.cycleIcc_of_gt hb2]
          change i₁.val < b at h1b; change b < i₂.val at hb2; omega
      · have hb2 : bf < i₂ := h1b_eq ▸ hlt_val
        rw [h1b_eq, Fin.cycleIcc_of_last hab_f, Fin.cycleIcc_of_gt hb2]
        exact hab_f.trans_lt hb2
      · rw [Fin.cycleIcc_of_gt hb1, Fin.cycleIcc_of_gt (hb1.trans hlt_val)]; exact hlt_val
  rw [← hperm_eq, map_mul, hsign_τ]

/-- Telescoping runner-sorting sign identity along a `RibbonDecomposition t μ ν`:
`sgn(w_t(μ; N)) = (-1) ^ D.totalHeight * sgn(w_t(ν; N))` whenever `1 ≤ t` and `μ.colLen 0 ≤ N`. -/
theorem sign_runnerSortPerm_eq_neg_one_pow_totalHeight_mul {t : ℕ} (ht : 1 ≤ t)
    {μ ν : YoungDiagram} (D : RibbonDecomposition t μ ν) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    Equiv.Perm.sign (μ.runnerSortPerm t N) =
      (-1 : ℤˣ) ^ D.totalHeight * Equiv.Perm.sign (ν.runnerSortPerm t N) := by
  have hgen : ∀ k : ℕ, (hk : k ≤ D.length) →
      Equiv.Perm.sign ((D.seq ⟨k, Nat.lt_succ_of_le hk⟩).runnerSortPerm t N) =
        (-1 : ℤˣ) ^ (∑ i : Fin D.length,
          if (i : ℕ) < k then (D.seq i.succ).rimHookHeight (D.seq i.castSucc) else 0) *
          Equiv.Perm.sign (ν.runnerSortPerm t N) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le D.length)⟩ : Fin (D.length + 1)) = 0 := rfl
      simp [h0, D.seq_zero]
    | succ k ih =>
      intro hk
      have hstep := sign_runnerSortPerm_of_isRimHook ht (D.step_isRimHook ⟨k, hk⟩)
        (D.step_card ⟨k, hk⟩) ((colLen_le_of_le (D.le_seq_and_seq_le _).right 0).trans hN)
      have hih := ih (by omega)
      change Equiv.Perm.sign ((D.seq ⟨k + 1, Nat.lt_succ_of_le hk⟩).runnerSortPerm t N) =
          (-1 : ℤˣ) ^ ((D.seq ⟨k + 1, Nat.lt_succ_of_le hk⟩).rimHookHeight
            (D.seq ⟨k, Nat.lt_succ_of_le (by omega)⟩)) *
            Equiv.Perm.sign ((D.seq ⟨k, Nat.lt_succ_of_le (by omega)⟩).runnerSortPerm t N) at hstep
      have hsum_split :
          (∑ i : Fin D.length,
            if (i : ℕ) < k + 1 then (D.seq i.succ).rimHookHeight (D.seq i.castSucc) else 0) =
            (D.seq ⟨k + 1, Nat.lt_succ_of_le hk⟩).rimHookHeight
              (D.seq ⟨k, Nat.lt_succ_of_le (by omega)⟩) +
            ∑ i : Fin D.length,
              if (i : ℕ) < k then (D.seq i.succ).rimHookHeight (D.seq i.castSucc) else 0 := by
        have hcongr (i : Fin D.length) :
            (if i.val < k + 1 then (D.seq i.succ).rimHookHeight (D.seq i.castSucc) else 0) =
              (if i = ⟨k, hk⟩ then (D.seq ⟨k + 1, Nat.lt_succ_of_le hk⟩).rimHookHeight
                (D.seq ⟨k, Nat.lt_succ_of_le (by omega)⟩) else 0) +
              (if i.val < k then (D.seq i.succ).rimHookHeight (D.seq i.castSucc) else 0) := by
          rcases eq_or_ne i ⟨k, hk⟩ with rfl | hik
          · simp
          · have hne : i.val ≠ k := fun h ↦ hik (Fin.ext h)
            simp [hik, show i.val < k + 1 ↔ i.val < k by omega]
        rw [Finset.sum_congr rfl fun i _ ↦ hcongr i, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin D.length)]
        simp
      rw [hstep, hih, ← mul_assoc, ← pow_add, hsum_split]
  have hlast := hgen D.length le_rfl
  rw [show D.seq ⟨D.length, Nat.lt_succ_of_le le_rfl⟩ = μ from D.seq_last] at hlast
  rw [hlast, RibbonDecomposition.totalHeight_def]
  simp only [Fin.is_lt, ↓reduceIte]

/-- **The ribbon sign** $\mathrm{sgn}_t(\mu / \nu) \in \mathbb{Z}^\times$ of a skew shape `μ / ν`,
defined via the runner-sorting permutation parity `sgn(w_t(μ; N)) * sgn(w_t(ν; N))` at any
row bound `N ≥ μ.colLen 0` (taken specifically at `N = μ.colLen 0`). -/
def ribbonSign (t : ℕ) (μ ν : YoungDiagram) : ℤˣ :=
  Equiv.Perm.sign (μ.runnerSortPerm t (μ.colLen 0)) *
    Equiv.Perm.sign (ν.runnerSortPerm t (μ.colLen 0))

/-- Definitional formula for `YoungDiagram.ribbonSign`. -/
theorem ribbonSign_def (t : ℕ) (μ ν : YoungDiagram) :
    ribbonSign t μ ν =
      Equiv.Perm.sign (μ.runnerSortPerm t (μ.colLen 0)) *
        Equiv.Perm.sign (ν.runnerSortPerm t (μ.colLen 0)) := (rfl)

/-- For any `1 ≤ t`, any `RibbonDecomposition t μ ν`, and ANY `N ≥ μ.colLen 0`,
`ribbonSign t μ ν = (-1) ^ D.totalHeight = sgn(w_t(μ; N)) * sgn(w_t(ν; N))`. -/
theorem ribbonSign_eq_neg_one_pow_totalHeight {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram}
    (D : RibbonDecomposition t μ ν) :
    ribbonSign t μ ν = (-1 : ℤˣ) ^ D.totalHeight := by
  rw [ribbonSign_def, sign_runnerSortPerm_eq_neg_one_pow_totalHeight_mul ht D le_rfl,
    mul_assoc, Int.units_mul_self, mul_one]

/-- **Independence of row bound `N ≥ μ.colLen 0`** for the ribbon sign of any $t$-ribbon tileable
skew shape `μ / ν`: `ribbonSign t μ ν = sgn(w_t(μ; N)) * sgn(w_t(ν; N))` for `N ≥ μ.colLen 0`. -/
theorem ribbonSign_eq_sign_mul_sign {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram}
    (h : IsRibbonTileable t μ ν) {N : ℕ} (hN : μ.colLen 0 ≤ N) :
    ribbonSign t μ ν =
      Equiv.Perm.sign (μ.runnerSortPerm t N) * Equiv.Perm.sign (ν.runnerSortPerm t N) := by
  obtain ⟨D⟩ := h
  rw [ribbonSign_eq_neg_one_pow_totalHeight ht D,
    sign_runnerSortPerm_eq_neg_one_pow_totalHeight_mul ht D hN,
    mul_assoc, Int.units_mul_self, mul_one]

/-- **Well-definedness (decomposition-invariance) of the ribbon sign**: any two $t$-ribbon
decompositions of `μ / ν` (`1 ≤ t`) have the same parity of total height. -/
theorem neg_one_pow_totalHeight_eq_of_decomp {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram}
    (D₁ D₂ : RibbonDecomposition t μ ν) :
    (-1 : ℤˣ) ^ D₁.totalHeight = (-1 : ℤˣ) ^ D₂.totalHeight := by
  rw [← ribbonSign_eq_neg_one_pow_totalHeight ht D₁,
    ← ribbonSign_eq_neg_one_pow_totalHeight ht D₂]

/-- Helper: adding a single $t$-rim hook `μ / ν` preserves `macdonaldCore t` and adds one cell to a
single Macdonald quotient `ν.macdonaldQuotient t r₀`, leaving all other quotients unchanged. -/
private theorem macdonaldCore_and_macdonaldQuot_of_isRimHook {t : ℕ} (ht : 1 ≤ t)
    {μ ν : YoungDiagram}
    (h : IsRimHook μ ν) (hcard : μ.card = ν.card + t) :
    μ.macdonaldCore t = ν.macdonaldCore t ∧
      ∃ r : Fin t,
        ν.macdonaldQuotient t r ≤ μ.macdonaldQuotient t r ∧
        (μ.macdonaldQuotient t r).card = (ν.macdonaldQuotient t r).card + 1 ∧
        ∀ s : Fin t, s ≠ r → μ.macdonaldQuotient t s = ν.macdonaldQuotient t s := by
  obtain ⟨a, b, hab_le, hab⟩ := h.exists_rimHookRows_eq_Icc
  let n := max (μ.colLen 0) (ν.colLen 0) + 1
  let N := n * t
  have hμN : μ.colLen 0 ≤ N := (le_max_left _ _).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht))
  have hνN : ν.colLen 0 ≤ N := (le_max_right _ _).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht))
  have hbr : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hμN
  let r₀ : Fin t := ⟨ν.betaNumber N b % t, Nat.mod_lt _ ht⟩
  have hset_μ := image_betaNumber_of_isRimHook h hcard hab hbr
  have hnot_mem : ν.betaNumber N b + t ∉ (Finset.range N).image (ν.betaNumber N) := by
    intro hm
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact h.betaNumber_ne_betaNumber_add hab (Finset.mem_range.mp hi) hbr (by omega)
  have hrc_eq (s : ℕ) : μ.runnerCount t N s = ν.runnerCount t N s := by
    rw [runnerCount_def, runnerCount_def,
      card_filter_betaNumber_eq_image μ N (fun x ↦ x % t = s),
      card_filter_betaNumber_eq_image ν N (fun x ↦ x % t = s), hset_μ]
    have hmem_erase : ν.betaNumber N b ∈ (Finset.range N).image (ν.betaNumber N) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hbr)
    have hnot_mem_erase : ν.betaNumber N b + t ∉
        ((Finset.range N).image (ν.betaNumber N)).erase (ν.betaNumber N b) :=
      fun hm ↦ hnot_mem (Finset.erase_subset _ _ hm)
    by_cases hmod : ν.betaNumber N b % t = s
    · have hmod_t : (ν.betaNumber N b + t) % t = s := by simpa [Nat.add_mod_right] using hmod
      rw [Finset.filter_insert, ite_eq_left hmod_t,
        Finset.card_insert_of_notMem (fun hm ↦ hnot_mem_erase (Finset.mem_filter.mp hm).left)]
      have hfil : (((Finset.range N).image (ν.betaNumber N)).erase (ν.betaNumber N b)).filter
          (fun x ↦ x % t = s) =
          (((Finset.range N).image (ν.betaNumber N)).filter fun x ↦ x % t = s).erase
            (ν.betaNumber N b) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfil, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hmem_erase, hmod⟩)]
      have hpos : 0 < (((Finset.range N).image (ν.betaNumber N)).filter fun x ↦ x % t = s).card :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hmem_erase, hmod⟩⟩
      omega
    · have hmod' : (ν.betaNumber N b + t) % t ≠ s := by simpa [Nat.add_mod_right] using hmod
      rw [Finset.filter_insert, ite_eq_right hmod']
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hxm⟩ ↦ ⟨hx, hxm⟩,
        fun ⟨hx, hxm⟩ ↦ ⟨⟨fun heq ↦ hmod (heq ▸ hxm), hx⟩, hxm⟩⟩
  have hcharge : μ.pAbacusCharge t ht = ν.pAbacusCharge t ht := by
    funext s
    let r := (macdonaldIdxEquiv t).symm s
    have hrs : macdonaldIdxEquiv t r = s := (macdonaldIdxEquiv t).apply_symm_apply s
    obtain ⟨h1, _, hc1⟩ := runnerCount_eq_toNat_macdonaldChargeShift ht μ n hμN r
    obtain ⟨h2, _, hc2⟩ := runnerCount_eq_toNat_macdonaldChargeShift ht ν n hνN r
    have hrc := hrc_eq r.val
    rw [macdonaldChargeShift_def, hrs] at h1 hc1 h2 hc2
    have h_eq : ((μ.pAbacusCharge t ht s + ↑n - (if r.val + 1 = t then 1 else 0) + 1).toNat : ℤ) =
        ((ν.pAbacusCharge t ht s + ↑n - (if r.val + 1 = t then 1 else 0) + 1).toNat : ℤ) := by
      exact_mod_cast h1.symm.trans (hrc.trans h2)
    rw [Int.toNat_of_nonneg hc1, Int.toNat_of_nonneg hc2] at h_eq
    linarith
  have hcore : μ.macdonaldCore t = ν.macdonaldCore t := by
    have hβ_eq : (μ.macdonaldCore t).shiftedBetaSet 0 = (ν.macdonaldCore t).shiftedBetaSet 0 := by
      rw [← Abacus.interleaveRunners_abacusRunner ht (μ.macdonaldCore t),
        ← Abacus.interleaveRunners_abacusRunner ht (ν.macdonaldCore t)]
      congr 1; funext s
      rw [abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht (isCore_macdonaldCore ht μ) s,
        abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht (isCore_macdonaldCore ht ν) s,
        pAbacusCharge_macdonaldCore ht μ, pAbacusCharge_macdonaldCore ht ν, hcharge]
    exact (shiftedBetaSet_inj.mp hβ_eq).right
  have himg_quot (d : YoungDiagram) (hdN : d.colLen 0 ≤ N) (s : Fin t) :
      (Finset.range (d.runnerCount t N s.val)).image
          ((d.macdonaldQuotient t s).betaNumber (d.runnerCount t N s.val)) =
        (((Finset.range N).image (d.betaNumber N)).filter (fun x ↦ x % t = s.val)).image
          (fun x ↦ x / t) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hrun := runner_betaNumber_eq ht hdN s.isLt hk
      let ik := (d.runnerIndexSet t N s.val).orderEmbOfFin (card_runnerIndexSet t d N s.val)
        ⟨k, hk⟩
      have hik := mem_runnerIndexSet_iff.mp ((d.runnerIndexSet t N s.val).orderEmbOfFin_mem
        (card_runnerIndexSet t d N s.val) ⟨k, hk⟩)
      rw [macdonaldQuot_val] at hrun
      refine ⟨d.betaNumber N ik, ⟨⟨ik, hik.left, rfl⟩, hik.right⟩, ?_⟩
      change d.betaNumber N ik =
        t * ((d.macdonaldQuotient t s).betaNumber (d.runnerCount t N s.val) k) + s.val at hrun
      rw [hrun, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ ht,
        Nat.div_eq_of_lt s.isLt, zero_add]
    · rintro ⟨_, ⟨⟨i, hi, rfl⟩, hmod⟩, rfl⟩
      obtain ⟨k, hk, hrun⟩ := exists_quot_index_of_betaNumber ht hdN hi hmod
      refine ⟨k, hk, ?_⟩
      rw [hrun, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_right _ _ ht,
        Nat.div_eq_of_lt s.isLt, zero_add]
  have hother : ∀ s : Fin t, s ≠ r₀ → μ.macdonaldQuotient t s = ν.macdonaldQuotient t s := by
    intro s hsr
    let m := μ.runnerCount t N s.val
    have hm_eq : ν.runnerCount t N s.val = m := (hrc_eq s.val).symm
    have hset_s : (Finset.range m).image ((μ.macdonaldQuotient t s).betaNumber m) =
        (Finset.range m).image ((ν.macdonaldQuotient t s).betaNumber m) := by
      rw [himg_quot μ hμN s, ← hm_eq, himg_quot ν hνN s]
      congr 1; rw [hset_μ]
      have hmod_ne : ν.betaNumber N b % t ≠ s.val := fun hmod ↦ hsr (Fin.ext hmod.symm)
      have hmod_ne' : (ν.betaNumber N b + t) % t ≠ s.val := by
        simpa [Nat.add_mod_right] using hmod_ne
      rw [Finset.filter_insert, ite_eq_right hmod_ne']
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hx⟩, hxm⟩ ↦ ⟨hx, hxm⟩,
        fun ⟨hx, hxm⟩ ↦ ⟨⟨fun heq ↦ hmod_ne (heq ▸ hxm), hx⟩, hxm⟩⟩
    have hcol1 : (μ.macdonaldQuotient t s).colLen 0 ≤ m := by
      simpa [macdonaldQuot_val] using colLen_macdonaldQuot_le_runnerCount ht hμN s.isLt
    have hcol2 : (ν.macdonaldQuotient t s).colLen 0 ≤ m := by
      rw [← hm_eq]
      simpa [macdonaldQuot_val] using colLen_macdonaldQuot_le_runnerCount ht hνN s.isLt
    exact eq_of_image_betaNumber_eq hcol1 hcol2 hset_s
  let m := μ.runnerCount t N r₀.val
  have hm_eq : ν.runnerCount t N r₀.val = m := (hrc_eq r₀.val).symm
  have hcol1 : (μ.macdonaldQuotient t r₀).colLen 0 ≤ m := by
    simpa [macdonaldQuot_val] using colLen_macdonaldQuot_le_runnerCount ht hμN r₀.isLt
  have hcol2 : (ν.macdonaldQuotient t r₀).colLen 0 ≤ m := by
    rw [← hm_eq]; simpa [macdonaldQuot_val] using colLen_macdonaldQuot_le_runnerCount ht hνN r₀.isLt
  have hq₀ : (Finset.range m).image ((μ.macdonaldQuotient t r₀).betaNumber m) =
      insert (ν.betaNumber N b / t + 1)
        (((Finset.range m).image ((ν.macdonaldQuotient t r₀).betaNumber m)).erase
          (ν.betaNumber N b / t)) := by
    rw [himg_quot μ hμN r₀, ← hm_eq, himg_quot ν hνN r₀, hset_μ]
    have hfil : (((Finset.range N).image (ν.betaNumber N)).erase (ν.betaNumber N b)).filter
        (fun x ↦ x % t = r₀.val) =
        (((Finset.range N).image (ν.betaNumber N)).filter fun x ↦ x % t = r₀.val).erase
          (ν.betaNumber N b) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hmod_bt : (ν.betaNumber N b + t) % t = r₀.val := by simp [r₀, Nat.add_mod_right]
    rw [Finset.filter_insert, ite_eq_left hmod_bt, hfil, Finset.image_insert,
      Nat.add_div_right _ ht]
    congr 1; ext q
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨hne, ⟨i, hi, rfl⟩, hmod⟩, rfl⟩
      refine ⟨fun hq ↦ hne ?_, ν.betaNumber N i, ⟨⟨i, hi, rfl⟩, hmod⟩, rfl⟩
      rw [← Nat.div_add_mod (ν.betaNumber N i) t, ← Nat.div_add_mod (ν.betaNumber N b) t, hq, hmod]
    · rintro ⟨hne, _, ⟨⟨i, hi, rfl⟩, hmod⟩, rfl⟩
      exact ⟨ν.betaNumber N i, ⟨fun hxeq ↦ hne (congrArg (· / t) hxeq), ⟨i, hi, rfl⟩, hmod⟩, rfl⟩
  have hquot_r₀ : ν.macdonaldQuotient t r₀ ≤ μ.macdonaldQuotient t r₀ ∧
      (μ.macdonaldQuotient t r₀).card = (ν.macdonaldQuotient t r₀).card + 1 := by
    let μq := μ.macdonaldQuotient t r₀
    let νq := ν.macdonaldQuotient t r₀
    let v := ν.betaNumber N b / t
    have hv_mem : v ∈ (Finset.range m).image (νq.betaNumber m) := by
      have h1 : v ∈ (Finset.range (ν.runnerCount t N r₀.val)).image
          ((ν.macdonaldQuotient t r₀).betaNumber (ν.runnerCount t N r₀.val)) := by
        rw [himg_quot ν hνN r₀]
        exact Finset.mem_image.mpr ⟨ν.betaNumber N b,
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hbr), rfl⟩, rfl⟩
      simpa [hm_eq, νq] using h1
    have hv1_not : v + 1 ∉ (Finset.range m).image (νq.betaNumber m) := by
      have h1 : v + 1 ∉ (Finset.range (ν.runnerCount t N r₀.val)).image
          ((ν.macdonaldQuotient t r₀).betaNumber (ν.runnerCount t N r₀.val)) := by
        rw [himg_quot ν hνN r₀]; intro hm
        obtain ⟨_, hx, hxq⟩ := Finset.mem_image.mp hm
        have hx' := Finset.mem_filter.mp hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx'.left
        have hdiv_i := Nat.div_add_mod (ν.betaNumber N i) t
        have hdiv_b := Nat.div_add_mod (ν.betaNumber N b) t
        have hbt : ν.betaNumber N i = ν.betaNumber N b + t := by
          have hmod : ν.betaNumber N i % t = ν.betaNumber N b % t := hx'.right
          have hq : ν.betaNumber N i / t = ν.betaNumber N b / t + 1 := hxq
          rw [← hdiv_i, hq, hmod]; linarith
        exact hnot_mem (hbt ▸ Finset.mem_image_of_mem _ hi)
      simpa [hm_eq, νq] using h1
    obtain ⟨k₀, hk₀, hvk₀⟩ := Finset.mem_image.mp hv_mem
    have hk₀_lt : k₀ < m := Finset.mem_range.mp hk₀
    let k₀f : Fin m := ⟨k₀, hk₀_lt⟩
    let g : Fin m → ℕ := Function.update (fun k : Fin m ↦ νq.betaNumber m k) k₀f (v + 1)
    have hg_anti : StrictAnti g := by
      intro k₁ k₂ hk12
      dsimp only [g]
      rcases eq_or_ne k₁ k₀f with rfl | h1
      · update_simp [hk12.ne']
        have hlt' := νq.betaNumber_lt_betaNumber (show k₀ < k₂.val from hk12) k₂.isLt
        rw [hvk₀] at hlt'; omega
      · rcases eq_or_ne k₂ k₀f with rfl | h2
        · update_simp
          have hlt' := νq.betaNumber_lt_betaNumber (show k₁.val < k₀ from hk12) hk₀_lt
          rw [hvk₀] at hlt'
          have hne : νq.betaNumber m k₁.val ≠ v + 1 := fun heq ↦
            hv1_not (Finset.mem_image.mpr ⟨k₁.val, Finset.mem_range.mpr k₁.isLt, heq⟩)
          omega
        · update_simp; exact νq.betaNumber_lt_betaNumber hk12 k₂.isLt
    have hg_range : Set.range g = Set.range (fun k : Fin m ↦ μq.betaNumber m k) := by
      have himg_g : (Finset.range m).image (fun k ↦ if hk : k < m then g ⟨k, hk⟩ else 0) =
          insert (v + 1) (((Finset.range m).image (νq.betaNumber m)).erase v) := by
        simpa only [hvk₀] using image_range_of_range_eq_update
          (g := fun k ↦ if hk : k < m then g ⟨k, hk⟩ else 0)
          (νq.injOn_betaNumber m) hk₀_lt (v + 1) (by congr 1; funext k; simp [k.isLt, g, k₀f])
      have himg_eq := himg_g.trans hq₀.symm
      ext q
      have h1 : q ∈ Set.range g ↔
          q ∈ (Finset.range m).image (fun k ↦ if hk : k < m then g ⟨k, hk⟩ else 0) := by
        simp only [Set.mem_range, Finset.mem_image, Finset.mem_range, Fin.exists_iff]
        constructor <;> rintro ⟨k, hk, h⟩ <;> exact ⟨k, hk, by simpa [hk] using h⟩
      have h2 : q ∈ Set.range (fun k : Fin m ↦ μq.betaNumber m k) ↔
          q ∈ (Finset.range m).image (μq.betaNumber m) := by simp [Fin.exists_iff]
      exact h1.trans ((Finset.ext_iff.mp himg_eq q).trans h2.symm)
    have hfun := (hg_anti.range_inj_of_wellFoundedGT (μq.strictAnti_betaNumber m)).mp hg_range
    have hrow_eq (k : ℕ) (hk : k < m) :
        μq.rowLen k = if k = k₀ then νq.rowLen k + 1 else νq.rowLen k := by
      have hgk := congrFun hfun ⟨k, hk⟩
      dsimp only [g] at hgk
      have h1 : μq.betaNumber m k = μq.rowLen k + (m - 1 - k) := betaNumber_def μq m k
      have h2 : νq.betaNumber m k = νq.rowLen k + (m - 1 - k) := betaNumber_def νq m k
      rcases eq_or_ne k k₀ with rfl | hkk₀
      · update_simp [show (⟨k, hk⟩ : Fin m) = k₀f from rfl] at hgk; simp only [↓reduceIte]; omega
      · update_simp [show (⟨k, hk⟩ : Fin m) ≠ k₀f from fun e ↦ hkk₀ (Fin.mk.inj e)] at hgk
        rw [ite_eq_right hkk₀]; omega
    have hle : νq ≤ μq := le_of_forall_rowLen_le fun k ↦ by
      by_cases hk : k < m
      · rw [hrow_eq k hk]; split_ifs <;> omega
      · have h0 : νq.rowLen k = 0 := by
          by_contra hne
          have hmem : (k, 0) ∈ νq := νq.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
          have hlt : k < νq.colLen 0 := νq.mem_iff_lt_colLen.mp hmem
          exact absurd (lt_of_lt_of_le hlt hcol2) hk
        rw [h0]; exact Nat.zero_le _
    have hcard_q : μq.card = νq.card + 1 := by
      rw [card_eq_sum_range_rowLen μq hcol1, card_eq_sum_range_rowLen νq hcol2,
        Finset.sum_congr rfl fun k hk ↦ hrow_eq k (Finset.mem_range.mp hk)]
      have hf_eq : ∀ k ∈ Finset.range m,
          (if k = k₀ then νq.rowLen k + 1 else νq.rowLen k) =
            (if k = k₀ then 1 else 0) + νq.rowLen k := fun k _ ↦ by split_ifs <;> omega
      rw [Finset.sum_congr rfl hf_eq, Finset.sum_add_distrib,
        Finset.sum_ite_eq' (Finset.range m) k₀]
      simp [hk₀_lt, add_comm]
    exact ⟨hle, hcard_q⟩
  exact ⟨hcore, r₀, hquot_r₀.left, hquot_r₀.right, hother⟩

/-- Helper: adding one cell to a single quotient diagram `ν.macdonaldQuotient t r` while leaving
the $t$-core and all other quotient diagrams fixed is realized by adding a $t$-rim hook. -/
private theorem isRibbonTileable_of_macdonaldCore_eq_of_quot_le {t : ℕ} (ht : 1 ≤ t)
    {μ ν : YoungDiagram}
    (hcore : μ.macdonaldCore t = ν.macdonaldCore t)
    (hquot : ∀ r : Fin t, ν.macdonaldQuotient t r ≤ μ.macdonaldQuotient t r) :
    IsRibbonTileable t μ ν := by
  let D : YoungDiagram → YoungDiagram → ℕ := fun μ ν ↦
    ∑ r : Fin t, ((μ.macdonaldQuotient t r).card - (ν.macdonaldQuotient t r).card)
  suffices hmain : ∀ k : ℕ, ∀ μ ν : YoungDiagram,
      μ.macdonaldCore t = ν.macdonaldCore t →
      (∀ r : Fin t, ν.macdonaldQuotient t r ≤ μ.macdonaldQuotient t r) →
      D μ ν = k →
      IsRibbonTileable t μ ν from
    hmain (D μ ν) μ ν hcore hquot rfl
  intro k
  induction k with
  | zero =>
    intro μ ν hcore hquot hk0
    have hq_eq : ∀ r : Fin t, μ.macdonaldQuotient t r = ν.macdonaldQuotient t r := fun r ↦ by
      have hcard_le : (μ.macdonaldQuotient t r).card - (ν.macdonaldQuotient t r).card = 0 := by
        have hsum0 :
            ∑ s : Fin t, ((μ.macdonaldQuotient t s).card - (ν.macdonaldQuotient t s).card) = 0 :=
          hk0
        exact Finset.sum_eq_zero_iff.mp hsum0 r (Finset.mem_univ r)
      have hle_card :
          (μ.macdonaldQuotient t r).cells.card ≤ (ν.macdonaldQuotient t r).cells.card := by
        change (μ.macdonaldQuotient t r).card ≤ (ν.macdonaldQuotient t r).card
        omega
      exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun c hc ↦ hquot r hc) hle_card).symm
    have heq : μ = ν := by
      apply (tCoreMacdonaldQuotientEquiv t ht).injective
      ext1
      · apply Subtype.ext
        simpa only [tCoreMacdonaldQuotientEquiv_fst] using hcore
      · funext r
        simpa only [tCoreMacdonaldQuotientEquiv_snd] using hq_eq r
    rw [heq]
    exact isRibbonTileable_self t ν
  | succ k ih =>
    intro μ ν hcore hquot hk_succ
    have hex_r : ∃ r : Fin t, ν.macdonaldQuotient t r < μ.macdonaldQuotient t r := by
      by_contra hno
      push Not at hno
      have hq_eq : ∀ r : Fin t,
          (μ.macdonaldQuotient t r).card - (ν.macdonaldQuotient t r).card = 0 := fun r ↦ by
        have hle : μ.macdonaldQuotient t r ≤ ν.macdonaldQuotient t r := by
          intro c hc
          by_contra hnot
          have hlt : ν.macdonaldQuotient t r < μ.macdonaldQuotient t r :=
            lt_of_le_of_ne (hquot r) fun heq ↦ hnot (heq ▸ hc)
          exact hno r hlt
        have heq : μ.macdonaldQuotient t r = ν.macdonaldQuotient t r := le_antisymm hle (hquot r)
        rw [heq]; simp
      have hsum0 : D μ ν = 0 := Finset.sum_eq_zero fun r _ ↦ hq_eq r
      omega
    obtain ⟨r₀, hr₀_lt⟩ := hex_r
    let μq := μ.macdonaldQuotient t r₀
    let νq := ν.macdonaldQuotient t r₀
    have hs_ne : (μq.cells \ νq.cells).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hr₀_lt.not_ge (fun c hc ↦ hempty hc)
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
      (μq.cells \ νq.cells).exists_max_image (fun c ↦ c.1 + c.2) hs_ne
    have hc₀_μ : c₀ ∈ μq := (Finset.mem_sdiff.mp hc₀_mem).1
    have hc₀_ν : c₀ ∉ νq := (Finset.mem_sdiff.mp hc₀_mem).2
    have hdown_not : (c₀.1 + 1, c₀.2) ∉ μq := by
      intro hmem
      have hnot_ν : (c₀.1 + 1, c₀.2) ∉ νq := fun hν ↦ hc₀_ν (νq.up_left_mem (by omega) le_rfl hν)
      have hmax := hc₀_max (c₀.1 + 1, c₀.2) (Finset.mem_sdiff.mpr ⟨hmem, hnot_ν⟩)
      dsimp at hmax; omega
    have hright_not : (c₀.1, c₀.2 + 1) ∉ μq := by
      intro hmem
      have hnot_ν : (c₀.1, c₀.2 + 1) ∉ νq := fun hν ↦ hc₀_ν (νq.up_left_mem le_rfl (by omega) hν)
      have hmax := hc₀_max (c₀.1, c₀.2 + 1) (Finset.mem_sdiff.mpr ⟨hmem, hnot_ν⟩)
      dsimp at hmax; omega
    let μq' : YoungDiagram :=
      { cells := μq.cells.erase c₀
        isLowerSet := fun x y hxy hx ↦ by
          rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
          have hy_μ : y ∈ μq := μq.isLowerSet hxy hx.2
          refine ⟨fun hyc ↦ ?_, hy_μ⟩
          have hx_ne : x ≠ c₀ := hx.1
          have hxy1 : y.1 ≤ x.1 := hxy.1
          have hxy2 : y.2 ≤ x.2 := hxy.2
          rw [hyc] at hxy1 hxy2
          rcases lt_or_eq_of_le hxy1 with h1 | h1
          · exact hdown_not (μq.up_left_mem (Nat.succ_le_of_lt h1) hxy2 hx.2)
          · have h2 : c₀.2 < x.2 :=
              lt_of_le_of_ne hxy2 (fun h2eq ↦ hx_ne (Prod.ext h1.symm h2eq.symm))
            exact hright_not (μq.up_left_mem h1.le (Nat.succ_le_of_lt h2) hx.2) }
    have hμq'_le : μq' ≤ μq := fun c hc ↦ (Finset.mem_erase.mp hc).2
    have hνq_le : νq ≤ μq' := fun c hc ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hc₀_ν (heq ▸ hc), hquot r₀ hc⟩
    have hcard_q : μq.card = μq'.card + 1 := by
      change μq.cells.card = (μq.cells.erase c₀).card + 1
      rw [Finset.card_erase_of_mem hc₀_μ]
      have hpos : 0 < μq.cells.card := Finset.card_pos.mpr ⟨c₀, hc₀_μ⟩
      omega
    let μ' : YoungDiagram :=
      (tCoreMacdonaldQuotientEquiv t ht).symm
        (⟨μ.macdonaldCore t, isCore_macdonaldCore ht μ⟩,
          Function.update (fun r ↦ μ.macdonaldQuotient t r) r₀ μq')
    have hμ'_core : μ'.macdonaldCore t = μ.macdonaldCore t :=
      macdonaldCore_tCoreMacdonaldQuotientEquiv_symm t ht _
    have hμ'_quot : ∀ r : Fin t, μ'.macdonaldQuotient t r =
        Function.update (fun r ↦ μ.macdonaldQuotient t r) r₀ μq' r := fun r ↦
      macdonaldQuotient_tCoreMacdonaldQuotientEquiv_symm t ht _ r
    have hquot' : ∀ r : Fin t, ν.macdonaldQuotient t r ≤ μ'.macdonaldQuotient t r := fun r ↦ by
      rw [hμ'_quot r]
      rcases eq_or_ne r r₀ with rfl | hrr₀ <;> update_simp
      · exact hνq_le
      · exact hquot r
    have hD_μ' : D μ' ν = k := by
      have hsum : D μ ν = D μ' ν + 1 := by
        dsimp only [D]
        have hf_eq (r : Fin t) :
            ((μ.macdonaldQuotient t r).card - (ν.macdonaldQuotient t r).card) =
              (if r = r₀ then 1 else 0) +
                ((μ'.macdonaldQuotient t r).card - (ν.macdonaldQuotient t r).card) := by
          rw [hμ'_quot r]
          rcases eq_or_ne r r₀ with rfl | hrr₀ <;> update_simp
          · have hle1 : νq.card ≤ μq'.card := Finset.card_le_card hνq_le
            change μq.card - νq.card = 1 + (μq'.card - νq.card)
            omega
          · simp
        rw [Finset.sum_congr rfl fun r _ ↦ hf_eq r, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ r₀]
        simp [add_comm]
      omega
    obtain ⟨D'⟩ := ih μ' ν (hμ'_core.trans hcore) hquot' hD_μ'
    let n := max (μ.colLen 0) (μ'.colLen 0) + 1
    let N := n * t
    have hμN : μ.colLen 0 ≤ N := (le_max_left _ _).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht))
    have hμ'N : μ'.colLen 0 ≤ N := (le_max_right _ _).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht))
    have hrc_eq' (s : Fin t) : μ.runnerCount t N s.val = μ'.runnerCount t N s.val := by
      have h1 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hμN s).1
      have h2 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ' n hμ'N s).1
      have hc1 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hμN s).2.2
      have hc2 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ' n hμ'N s).2.2
      have hch : μ.pAbacusCharge t ht = μ'.pAbacusCharge t ht := by
        have hch1 := pAbacusCharge_macdonaldCore ht μ
        have hch2 := pAbacusCharge_macdonaldCore ht μ'
        rw [← hch1, ← hch2, hμ'_core]
      rw [macdonaldChargeShift_def] at h1 hc1
      rw [macdonaldChargeShift_def] at h2 hc2
      rw [hch] at h1
      change μ.runnerCount t N s.val = μ'.runnerCount t N s.val
      change μ.runnerCount t (n * t) s.val = _ at h1
      change μ'.runnerCount t (n * t) s.val = _ at h2
      rw [h1, h2]
    let m := μ.runnerCount t N r₀.val
    have hm_eq' : μ'.runnerCount t N r₀.val = m := (hrc_eq' r₀).symm
    have hcol_q1 : μq.colLen 0 ≤ m := by
      have := colLen_macdonaldQuot_le_runnerCount ht hμN r₀.isLt
      simpa [macdonaldQuot_val] using this
    have hcol_q2 : μq'.colLen 0 ≤ m := by
      have := colLen_macdonaldQuot_le_runnerCount ht hμ'N r₀.isLt
      rw [macdonaldQuot_val, hμ'_quot r₀, Function.update_self] at this
      change μq'.colLen 0 ≤ μ'.runnerCount t N r₀.val at this
      rwa [hm_eq'] at this
    have hi₀_lt : c₀.1 < m := by
      have hlt_col : c₀.1 < μq.colLen 0 :=
        mem_iff_lt_colLen.mp (μq.up_left_mem le_rfl (Nat.zero_le _) hc₀_μ)
      exact hlt_col.trans_le hcol_q1
    have hrow_q (j : ℕ) : μq.rowLen j = if j = c₀.1 then μq'.rowLen j + 1 else μq'.rowLen j := by
      have hle_row : μq'.rowLen j ≤ μq.rowLen j := rowLen_le_of_le hμq'_le j
      by_cases hjc : j = c₀.1
      · subst hjc
        have hmem_row : ∀ x, x < μq'.rowLen c₀.1 ↔ x < μq.rowLen c₀.1 ∧ x ≠ c₀.2 := fun x ↦ by
          rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen]
          change (c₀.1, x) ∈ μq.cells.erase c₀ ↔ (c₀.1, x) ∈ μq.cells ∧ x ≠ c₀.2
          rw [Finset.mem_erase, ne_eq, Prod.mk.injEq, and_comm]
          simp
        have hx_eq : μq.rowLen c₀.1 = c₀.2 + 1 := by
          have h1 : c₀.2 < μq.rowLen c₀.1 := mem_iff_lt_rowLen.mp hc₀_μ
          have h2 : ¬ c₀.2 + 1 < μq.rowLen c₀.1 := fun h ↦ hright_not (mem_iff_lt_rowLen.mpr h)
          omega
        have hx'_eq : μq'.rowLen c₀.1 = c₀.2 := by
          have h1 : ¬ c₀.2 < μq'.rowLen c₀.1 := fun h ↦ ((hmem_row c₀.2).mp h).2 rfl
          have h2 : ∀ x < c₀.2, x < μq'.rowLen c₀.1 := fun x hx ↦
            (hmem_row x).mpr ⟨hx.trans (mem_iff_lt_rowLen.mp hc₀_μ), hx.ne⟩
          by_cases hc0 : c₀.2 = 0
          · omega
          · have := h2 (c₀.2 - 1) (by omega); omega
        simp [hx_eq, hx'_eq]
      · rw [ite_eq_right (fun h ↦ absurd h hjc)]
        have hiff : ∀ x, x < μq'.rowLen j ↔ x < μq.rowLen j := fun x ↦ by
          rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen]
          change (j, x) ∈ μq.cells.erase c₀ ↔ (j, x) ∈ μq.cells
          rw [Finset.mem_erase, and_iff_right (fun heq ↦ hjc (congrArg Prod.fst heq))]
        by_contra hne
        have hlt : μq'.rowLen j < μq.rowLen j := lt_of_le_of_ne hle_row (Ne.symm hne)
        have := (hiff (μq'.rowLen j)).mpr hlt
        exact lt_irrefl _ this
    have hβq (j : ℕ) :
        μq.betaNumber m j = if j = c₀.1 then μq'.betaNumber m j + 1 else μq'.betaNumber m j := by
      rw [betaNumber_def, betaNumber_def, hrow_q j]
      split_ifs <;> omega
    let j₀ := (μ'.runnerIndexSet t N r₀.val).orderEmbOfFin (card_runnerIndexSet t μ' N r₀.val)
      ⟨c₀.1, hm_eq'.symm ▸ hi₀_lt⟩
    have hj₀_mem : j₀ ∈ μ'.runnerIndexSet t N r₀.val :=
      (μ'.runnerIndexSet t N r₀.val).orderEmbOfFin_mem (card_runnerIndexSet t μ' N r₀.val)
        ⟨c₀.1, hm_eq'.symm ▸ hi₀_lt⟩
    have hj₀_lt : j₀ < N := (mem_runnerIndexSet_iff.mp hj₀_mem).1
    have hj₀_mod : μ'.betaNumber N j₀ % t = r₀.val := (mem_runnerIndexSet_iff.mp hj₀_mem).2
    have hj₀_run : μ'.betaNumber N j₀ = t * μq'.betaNumber m c₀.1 + r₀.val := by
      have hr := runner_betaNumber_eq ht hμ'N r₀.isLt (hm_eq'.symm ▸ hi₀_lt)
      rw [macdonaldQuot_val, hμ'_quot r₀, Function.update_self] at hr
      change μ'.betaNumber N j₀ =
          t * μq'.betaNumber (μ'.runnerCount t N r₀.val) c₀.1 + r₀.val at hr
      rw [hm_eq'] at hr
      exact hr
    have hfree : ∀ i < N, μ'.betaNumber N i ≠ μ'.betaNumber N j₀ + t := by
      intro i hi heq
      have himod : μ'.betaNumber N i % t = r₀.val := by rw [heq, Nat.add_mod_right, hj₀_mod]
      obtain ⟨j₁, hj₁, hj₁_run⟩ := exists_quot_index_of_betaNumber ht hμ'N hi himod
      rw [hμ'_quot r₀, Function.update_self, hm_eq'] at hj₁_run
      have hq_eq : μq'.betaNumber m j₁ = μq'.betaNumber m c₀.fst + 1 := by
        have hmul : t * μq'.betaNumber m j₁ = t * (μq'.betaNumber m c₀.fst + 1) := by
          have : t * μq'.betaNumber m j₁ + r₀.val =
              t * (μq'.betaNumber m c₀.fst + 1) + r₀.val := by
            rw [← hj₁_run, heq, hj₀_run]; ring
          omega
        exact Nat.eq_of_mul_eq_mul_left ht hmul
      have hj₁_lt_m : j₁ < m := hm_eq' ▸ hj₁
      have hne_j : j₁ ≠ c₀.fst := fun hEq ↦ by rw [hEq] at hq_eq; omega
      have hμq_eq : μq.betaNumber m j₁ = μq.betaNumber m c₀.fst := by
        rw [hβq, hβq, ite_eq_right hne_j, ite_eq_left rfl]; exact hq_eq
      exact hne_j (μq.injOn_betaNumber m hj₁_lt_m hi₀_lt hμq_eq)
    obtain ⟨μ'', hrim'', hμ''N, hcard'', a'', hab''⟩ :=
      exists_isRimHook_rimHookRows_eq_Icc (s := t) hμ'N hj₀_lt hfree
    have hset_μ'' := image_betaNumber_of_isRimHook hrim'' hcard'' hab'' hj₀_lt
    have hset_μ_μ' : (Finset.range N).image (μ.betaNumber N) =
        insert (μ'.betaNumber N j₀ + t)
          (((Finset.range N).image (μ'.betaNumber N)).erase (μ'.betaNumber N j₀)) := by
      have himg_d (d : YoungDiagram) (hdN : d.colLen 0 ≤ N) :
          (Finset.range N).image (d.betaNumber N) =
            (Finset.univ : Finset (Fin t)).biUnion fun s ↦
              (Finset.range (d.runnerCount t N s.val)).image fun j ↦
                t * (d.macdonaldQuotient t s).betaNumber (d.runnerCount t N s.val) j + s.val := by
        ext x
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          let s : Fin t := ⟨d.betaNumber N i % t, Nat.mod_lt _ ht⟩
          obtain ⟨j, hj, hrun⟩ := exists_quot_index_of_betaNumber ht hdN hi (s := s) rfl
          exact ⟨s, j, hj, hrun.symm⟩
        · rintro ⟨s, j, hj, rfl⟩
          have hrun := runner_betaNumber_eq ht hdN s.isLt hj
          rw [macdonaldQuot_val] at hrun
          let i := (d.runnerIndexSet t N s.val).orderEmbOfFin (card_runnerIndexSet t d N s.val)
            ⟨j, hj⟩
          exact ⟨i, (mem_runnerIndexSet_iff.mp ((d.runnerIndexSet t N s.val).orderEmbOfFin_mem
            (card_runnerIndexSet t d N s.val) ⟨j, hj⟩)).left, hrun⟩
      rw [himg_d μ hμN, himg_d μ' hμ'N]
      have htarget1 : μ'.betaNumber N j₀ + t = t * (μq'.betaNumber m c₀.fst + 1) + r₀.val := by
        rw [hj₀_run]; ring
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨s, j, hj, rfl⟩
        rcases eq_or_ne s r₀ with rfl | hrs
        · rcases eq_or_ne j c₀.fst with rfl | hjc₀
          · refine Or.inl ?_
            change t * μq.betaNumber m c₀.fst + s.val = _
            rw [htarget1, hβq, ite_eq_left rfl]
          · refine Or.inr ⟨fun heq ↦ hjc₀ ?_, s, j, hm_eq'.symm ▸ hj, ?_⟩
            · change t * μq.betaNumber m j + s.val = _ at heq
              rw [hj₀_run, hβq, ite_eq_right hjc₀] at heq
              exact μq'.injOn_betaNumber m hj hi₀_lt (Nat.eq_of_mul_eq_mul_left ht (by omega))
            · rw [hμ'_quot s]; update_simp
              change t * μq'.betaNumber (μ'.runnerCount t N s.val) j + s.val =
                t * μq.betaNumber m j + s.val
              rw [hm_eq', hβq, ite_eq_right hjc₀]
        · refine Or.inr ⟨fun heq ↦ hrs ?_, s, j, (hrc_eq' s).symm ▸ hj, ?_⟩
          · rw [hj₀_run] at heq
            have hmod := congrArg (· % t) heq
            rw [Nat.add_comm (t * _), Nat.add_comm (t * _), Nat.add_mul_mod_self_left,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt, Nat.mod_eq_of_lt r₀.isLt] at hmod
            exact Fin.ext hmod
          · rw [hμ'_quot s, hrc_eq' s]; update_simp
      · rintro (rfl | ⟨hne, s, j, hj, rfl⟩)
        · refine ⟨r₀, c₀.fst, hi₀_lt, ?_⟩
          change t * μq.betaNumber m c₀.fst + r₀.val = _
          rw [htarget1, hβq, ite_eq_left rfl]
        · refine ⟨s, j, (hrc_eq' s) ▸ hj, ?_⟩
          rcases eq_or_ne s r₀ with rfl | hrs
          · rw [hμ'_quot s] at hne ⊢; update_simp at hne ⊢
            have hjc₀ : j ≠ c₀.fst := fun heq ↦ hne (by
              subst heq; rw [hm_eq']; exact hj₀_run.symm)
            change t * μq.betaNumber m j + s.val =
              t * μq'.betaNumber (μ'.runnerCount t N s.val) j + s.val
            rw [hm_eq', hβq, ite_eq_right hjc₀]
          · rw [hμ'_quot s, hrc_eq' s]; update_simp
    have hμ''_eq : μ'' = μ := eq_of_image_betaNumber_eq hμ''N hμN (hset_μ''.trans hset_μ_μ'.symm)
    rw [hμ''_eq] at hrim'' hcard''
    exact ⟨D'.snoc hrim'' hcard''⟩

/-- **Main $t$-ribbon tileability characterization**: for `1 ≤ t`, `μ / ν` is $t$-ribbon tileable
if and only if `μ.macdonaldCore t = ν.macdonaldCore t` and `ν.macdonaldQuot t r ≤
μ.macdonaldQuot t r` for all `r < t`. -/
theorem isRibbonTileable_iff {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram} :
    IsRibbonTileable t μ ν ↔
      μ.macdonaldCore t = ν.macdonaldCore t ∧
        ∀ r < t, ν.macdonaldQuot t r ≤ μ.macdonaldQuot t r := by
  constructor
  · rintro ⟨D⟩
    have hgen : ∀ k : ℕ, (hk : k ≤ D.length) →
        (D.seq ⟨k, Nat.lt_succ_of_le hk⟩).macdonaldCore t = ν.macdonaldCore t ∧
          ∀ r < t, ν.macdonaldQuot t r ≤ (D.seq ⟨k, Nat.lt_succ_of_le hk⟩).macdonaldQuot t r := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le D.length)⟩ : Fin (D.length + 1)) = 0 := rfl
        rw [h0, D.seq_zero]
        exact ⟨rfl, fun _ _ ↦ le_rfl⟩
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        let kf : Fin D.length := ⟨k, hk⟩
        have hstep := macdonaldCore_and_macdonaldQuot_of_isRimHook ht (D.step_isRimHook kf)
          (D.step_card kf)
        have hk_cast : kf.castSucc = ⟨k, Nat.lt_succ_of_le (by omega)⟩ := rfl
        have hk_succ : kf.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
        refine ⟨(hk_succ ▸ hk_cast ▸ hstep.1).trans hih.1, fun r hr ↦ ?_⟩
        refine (hih.2 r hr).trans ?_
        obtain ⟨r₀, hr₀_le, _, hother⟩ := hstep.2
        have hval1 := macdonaldQuot_val t (D.seq kf.castSucc) ⟨r, hr⟩
        have hval2 := macdonaldQuot_val t (D.seq kf.succ) ⟨r, hr⟩
        rw [← hk_cast, ← hk_succ, hval1, hval2]
        by_cases hrr₀ : (⟨r, hr⟩ : Fin t) = r₀
        · exact hrr₀ ▸ hr₀_le
        · rw [hother ⟨r, hr⟩ hrr₀]
    have hlast := hgen D.length le_rfl
    have hseq : D.seq ⟨D.length, Nat.lt_succ_of_le le_rfl⟩ = μ := by
      change D.seq (Fin.last D.length) = μ; exact D.seq_last
    rwa [hseq] at hlast
  · rintro ⟨hcore, hquot⟩
    exact isRibbonTileable_of_macdonaldCore_eq_of_quot_le ht hcore fun r ↦ by
      simpa only [macdonaldQuot_val] using hquot r.val r.isLt

/-- For a single $t$-rim hook `μ / ν` with `μ.card = ν.card + t` (`1 ≤ t`),
`μ.rimHookHeight ν + μ.transpose.rimHookHeight ν.transpose = t - 1`. -/
private theorem rimHookHeight_add_transpose_of_isRimHook {t : ℕ} (ht : 1 ≤ t)
    {μ ν : YoungDiagram} (h : IsRimHook μ ν) (hcard : μ.card = ν.card + t) :
    μ.rimHookHeight ν + μ.transpose.rimHookHeight ν.transpose = t - 1 := by
  obtain ⟨a, b, hab_le, hab⟩ := h.exists_rimHookRows_eq_Icc
  let N := max (μ.colLen 0) (ν.colLen 0) + 1
  let M := max (μ.rowLen 0) (ν.rowLen 0) + 1
  have hμN : μ.colLen 0 ≤ N := (le_max_left _ _).trans (Nat.le_succ _)
  have hνN : ν.colLen 0 ≤ N := (le_max_right _ _).trans (Nat.le_succ _)
  have hμM : μ.rowLen 0 ≤ M := (le_max_left _ _).trans (Nat.le_succ _)
  have hνM : ν.rowLen 0 ≤ M := (le_max_right _ _).trans (Nat.le_succ _)
  have hb_lt : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hμN
  have hsub : μ.card - ν.card = t := by omega
  have hht : ((Finset.range N).filter fun i ↦
      ν.betaNumber N b < μ.betaNumber N i ∧ μ.betaNumber N i < μ.betaNumber N a).card =
      μ.rimHookHeight ν := by
    have h1 := h.card_filter_betaNumber hab hb_lt
    simpa [hsub] using h1
  have htr : IsRimHook μ.transpose ν.transpose := isRimHook_transpose_iff.mpr h
  obtain ⟨a', b', ha'b', hab'⟩ := htr.exists_rimHookRows_eq_Icc
  have hb'_lt : b' < M := (htr.lt_colLen_of_rimHookRows_eq_Icc hab').trans_le
    (by simpa [colLen_transpose] using hμM)
  have hsub' : μ.transpose.card - ν.transpose.card = t := by
    simp only [card_transpose]; exact hsub
  have hht' : ((Finset.range M).filter fun i ↦
      ν.transpose.betaNumber M b' < μ.transpose.betaNumber M i ∧
        μ.transpose.betaNumber M i < μ.transpose.betaNumber M a').card =
      μ.transpose.rimHookHeight ν.transpose := by
    have h1 := htr.card_filter_betaNumber hab' hb'_lt
    simpa [hsub'] using h1
  have hμa_eq := betaNumber_head_of_isRimHook h hcard hab_le hab hb_lt
  have hcard' : μ.transpose.card = ν.transpose.card + t := by simp [card_transpose, hcard]
  have hμa'_eq := betaNumber_head_of_isRimHook htr hcard' ha'b' hab' hb'_lt
  have hu_μ := image_betaNumber_union_image_sub_transpose hμN hμM
  have hu_ν := image_betaNumber_union_image_sub_transpose hνN hνM
  have hset_μ := image_betaNumber_of_isRimHook h hcard hab hb_lt
  have hset_μ' := image_betaNumber_of_isRimHook htr hcard' hab' hb'_lt
  have hbt_lt : ν.betaNumber N b + t < N + M := by
    have hmem : ν.betaNumber N b + t ∈ (Finset.range N).image (μ.betaNumber N) := by
      rw [hset_μ]; exact Finset.mem_insert_self _ _
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hi_lt : i < N := Finset.mem_range.mp hi
    rw [← heq]
    have hrow := (μ.rowLen_anti 0 i i.zero_le).trans hμM
    rw [betaNumber_def]; omega
  have hnot_μ : ν.betaNumber N b ∉ (Finset.range N).image (μ.betaNumber N) := by
    rw [hset_μ, Finset.mem_insert, not_or]
    exact ⟨by omega, Finset.notMem_erase _ _⟩
  have hmem_tr_μ : ν.betaNumber N b ∈
      (Finset.range M).image (fun j ↦ N + M - 1 - μ.transpose.betaNumber M j) := by
    have hmem_U : ν.betaNumber N b ∈ Finset.range (N + M) := by
      rw [Finset.mem_range]; omega
    rw [← hu_μ, Finset.mem_union] at hmem_U
    exact hmem_U.resolve_left hnot_μ
  have hnot_tr_ν : ν.betaNumber N b ∉
      (Finset.range M).image (fun j ↦ N + M - 1 - ν.transpose.betaNumber M j) := by
    intro hm
    exact (Finset.disjoint_left.mp
      (disjoint_image_betaNumber_image_sub_transpose (M := M) hνN))
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hb_lt)) hm
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := Finset.mem_image.mp hmem_tr_μ
  have hj₁_lt : j₁ < M := Finset.mem_range.mp hj₁
  have hμ'_mem : μ.transpose.betaNumber M j₁ ∈ (Finset.range M).image (μ.transpose.betaNumber M) :=
    Finset.mem_image_of_mem _ hj₁
  have hμ'_not_ν :
      μ.transpose.betaNumber M j₁ ∉ (Finset.range M).image (ν.transpose.betaNumber M) := by
    intro hm
    rw [Finset.mem_image] at hm
    obtain ⟨j₂, hj₂, hj₂_eq⟩ := hm
    apply hnot_tr_ν
    refine Finset.mem_image.mpr ⟨j₂, hj₂, ?_⟩
    rw [hj₂_eq, hj₁_eq]
  rw [hset_μ', Finset.mem_insert] at hμ'_mem
  have hμ'_eq : μ.transpose.betaNumber M j₁ = ν.transpose.betaNumber M b' + t :=
    hμ'_mem.resolve_right fun hm ↦ hμ'_not_ν (Finset.erase_subset _ _ hm)
  have hcol_j₁ : μ.transpose.rowLen j₁ ≤ N := by
    rw [rowLen_transpose]; exact (μ.colLen_anti 0 j₁ j₁.zero_le).trans hμN
  have hβ_j₁_le : μ.transpose.betaNumber M j₁ ≤ N + M - 1 := by
    rw [betaNumber_def]; omega
  have hlink : ν.betaNumber N b = N + M - 1 - (ν.transpose.betaNumber M b' + t) := by
    rw [← hμ'_eq, hj₁_eq]
  let I := Finset.Ioo (ν.betaNumber N b) (ν.betaNumber N b + t)
  have hI_card : I.card = t - 1 := by simp [I, Nat.card_Ioo]
  let A_I := I.filter fun x ↦ ∃ i < N, ν.betaNumber N i = x
  let B_I := I.filter fun x ↦ ∃ j < M, N + M - 1 - ν.transpose.betaNumber M j = x
  have hI_disj : Disjoint A_I B_I := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨j, hj, hjeq⟩ := (Finset.mem_filter.mp hx2).2
    exact (Finset.disjoint_left.mp
      (disjoint_image_betaNumber_image_sub_transpose (M := M) hνN))
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj) |> fun hmem ↦ hjeq ▸ hmem)
  have hI_union : A_I ∪ B_I = I := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, A_I, B_I]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hx_lt : x < N + M := by
        have := (Finset.mem_Ioo.mp hx).2
        omega
      have hx_U : x ∈ Finset.range (N + M) := Finset.mem_range.mpr hx_lt
      rw [← hu_ν, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx_U
      rcases hx_U with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl ⟨hx, i, Finset.mem_range.mp hi, rfl⟩
      · exact Or.inr ⟨hx, j, Finset.mem_range.mp hj, rfl⟩
  have hA_card : A_I.card = μ.rimHookHeight ν := by
    rw [← hht, hμa_eq,
      card_filter_betaNumber_eq_image μ N (fun x ↦ ν.betaNumber N b < x ∧ x < ν.betaNumber N b + t),
      hset_μ, filter_Ioo_insert_erase]
    congr 1; ext x
    simp only [A_I, I, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]; tauto
  have hB_card : B_I.card = μ.transpose.rimHookHeight ν.transpose := by
    rw [← hht', hμa'_eq,
      card_filter_betaNumber_eq_image μ.transpose M
        (fun x ↦ ν.transpose.betaNumber M b' < x ∧ x < ν.transpose.betaNumber M b' + t),
      hset_μ', filter_Ioo_insert_erase]
    refine Finset.card_bij (fun x _ ↦ N + M - 1 - x) (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun y hy ↦ ?_)
    · have hx' := Finset.mem_filter.mp hx
      have hI := Finset.mem_Ioo.mp hx'.left
      obtain ⟨j, hj, hjeq⟩ := hx'.right
      have hcol : ν.transpose.rowLen j ≤ N := by
        rw [rowLen_transpose]; exact (ν.colLen_anti 0 j j.zero_le).trans hνN
      have hβle : ν.transpose.betaNumber M j ≤ N + M - 1 := by rw [betaNumber_def]; omega
      have hsubx : N + M - 1 - x = ν.transpose.betaNumber M j := by omega
      rw [hsubx]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj), by omega, by omega⟩
    · have hx₁' := Finset.mem_Ioo.mp (Finset.mem_filter.mp hx₁).left
      have hx₂' := Finset.mem_Ioo.mp (Finset.mem_filter.mp hx₂).left
      omega
    · have hy' := Finset.mem_filter.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy'.left
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hcol : ν.transpose.rowLen j ≤ N := by
        rw [rowLen_transpose]; exact (ν.colLen_anti 0 j j.zero_le).trans hνN
      have hβle : ν.transpose.betaNumber M j ≤ N + M - 1 := by rw [betaNumber_def]; omega
      exact ⟨N + M - 1 - ν.transpose.betaNumber M j,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, j, hj_lt, rfl⟩,
        by omega⟩
  rw [← hA_card, ← hB_card, ← Finset.card_union_of_disjoint hI_disj, hI_union, hI_card]

/-- **Transpose ribbon-sign relation**: for `1 ≤ t`, if `μ / ν` is $t$-ribbon tileable, then
`ribbonSign t μ ν * ribbonSign t μ.transpose ν.transpose` equals
`(-1) ^ ((t - 1) * ((μ.card - ν.card) / t))`. -/
theorem ribbonSign_mul_transpose {t : ℕ} (ht : 1 ≤ t) {μ ν : YoungDiagram}
    (h : IsRibbonTileable t μ ν) :
    ribbonSign t μ ν * ribbonSign t μ.transpose ν.transpose =
      (-1 : ℤˣ) ^ ((t - 1) * ((μ.card - ν.card) / t)) := by
  obtain ⟨D⟩ := h
  rw [ribbonSign_eq_neg_one_pow_totalHeight ht D,
    ribbonSign_eq_neg_one_pow_totalHeight ht D.transpose,
    ← pow_add, D.card_eq, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ ht]
  congr 1
  rw [RibbonDecomposition.totalHeight_def, RibbonDecomposition.totalHeight_def]
  have hcongr : ∀ i : Fin D.length,
      (D.seq i.succ).rimHookHeight (D.seq i.castSucc) +
        (D.transpose.seq i.succ).rimHookHeight (D.transpose.seq i.castSucc) = t - 1 := fun i ↦
    rimHookHeight_add_transpose_of_isRimHook ht (D.step_isRimHook i) (D.step_card i)
  calc (∑ i : Fin D.length, (D.seq i.succ).rimHookHeight (D.seq i.castSucc)) +
        ∑ i : Fin D.length, (D.transpose.seq i.succ).rimHookHeight (D.transpose.seq i.castSucc)
      = ∑ i : Fin D.length, ((D.seq i.succ).rimHookHeight (D.seq i.castSucc) +
          (D.transpose.seq i.succ).rimHookHeight (D.transpose.seq i.castSucc)) :=
        Finset.sum_add_distrib.symm
    _ = ∑ _i : Fin D.length, (t - 1) := Finset.sum_congr rfl fun i _ ↦ hcongr i
    _ = (t - 1) * D.length := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]

end RibbonTilingAndSign

end YoungDiagram

end
