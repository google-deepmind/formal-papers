module

public import PaperLib.GroupTheory.RightAngledArtin.ConjugacyInvariance

/-!
# Trace-Monoid Structure on Syllable Shuffle Equivalence

For a simple graph `Γ : SimpleGraph V`, this module establishes the trace-monoid theory of
`SyllableShuffleEquiv Γ` on `List (Syllable V)`:
- pair-projection characterization (`SyllableShuffleEquiv.iff_pairProj_eq`),
- Levi's splitting lemma (`SyllableShuffleEquiv.levi`),
- Fine–Wilf cancellation and commutation of powers (`SyllableShuffleEquiv.eq_of_replicate_eq`,
  `SyllableShuffleEquiv.comm_of_pow_eq`),
- Duboc's commutation theorem for connected complement-graph support
  (`SyllableShuffleEquiv.duboc_comm_of_connected`), and
- bounded-prefix reduction when multiplying by powers of a connected cyclically reduced word.

## References

* Laura Ciobanu, Albert Garreta, *Group equations with abelian predicates*, arXiv:2204.13946
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace SimpleGraph

namespace RightAngledArtinGroup

section TraceMonoid

variable {V : Type*}

private lemma list_mem_of_comm_append {α : Type*} :
    ∀ (n : ℕ) (A B : List α), A.length + B.length ≤ n →
      A ++ B = B ++ A → B ≠ [] → ∀ x ∈ A, x ∈ B
  | _, [], _, _, _, _, _, hx => by cases hx
  | 0, _ :: _, _, hlen, _, _, _, _ => by simp at hlen
  | n + 1, A, B, hlen, heq, hB, x, hx => by
    by_cases hAB : A.length ≤ B.length
    · have hpref : A = B.take A.length := by
        have h := congrArg (List.take A.length) heq
        simpa [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hAB] using h
      exact List.mem_of_mem_take (hpref ▸ hx)
    · have hBA : B.length < A.length := Nat.lt_of_not_le hAB
      have hA_eq : A = B ++ A.drop B.length := by
        have h := congrArg (List.take B.length) heq
        rw [List.take_append_of_le_length hBA.le, List.take_append_of_le_length le_rfl,
          List.take_length] at h
        exact (List.take_append_drop B.length A).symm.trans (by rw [h])
      have heq' : A.drop B.length ++ B = B ++ A.drop B.length := by
        have h := heq
        conv_lhs at h => rw [hA_eq, List.append_assoc]
        conv_rhs at h => rw [hA_eq]
        exact List.append_cancel_left h
      have hB_pos : 0 < B.length := List.length_pos_iff.mpr hB
      have hlen' : (A.drop B.length).length + B.length ≤ n := by
        simp only [List.length_drop]; omega
      rw [hA_eq, List.mem_append] at hx
      rcases hx with hxB | hxA'
      · exact hxB
      · exact list_mem_of_comm_append n (A.drop B.length) B hlen' heq' hB x hxA'

private lemma list_period_sub {α : Type*} {L : List α} {p q : ℕ}
    (hpq : p < q) (hpL : p + q ≤ L.length)
    (hp : ∀ (i : ℕ) (hi : i + p < L.length), L[i + p]'hi = L[i]'(Nat.lt_of_add_right_lt hi))
    (hq : ∀ (i : ℕ) (hi : i + q < L.length), L[i + q]'hi = L[i]'(Nat.lt_of_add_right_lt hi)) :
    ∀ (i : ℕ) (hi : i + (q - p) < L.length),
      L[i + (q - p)]'hi = L[i]'(Nat.lt_of_add_right_lt hi) := by
  intro i hi
  by_cases hiq : i + q < L.length
  · have h1 := hp (i + (q - p)) (by omega)
    have h2 := hq i hiq
    have hidx : i + (q - p) + p = i + q := by omega
    rw [← h1]; simp_rw [hidx]; exact h2
  · have hip : p ≤ i := by omega
    have h1 := hq (i - p) (by omega)
    have h2 := hp (i - p) (by omega)
    have hL1 : L[i + (q - p)]'hi = L[i - p + q]'(by omega) := by congr 1; omega
    have hL2 : L[i]'(Nat.lt_of_add_right_lt hi) = L[i - p + p]'(by omega) := by congr 1; omega
    rw [hL1, hL2, h1, h2]

private lemma fine_wilf_period {α : Type*} :
    ∀ (s : ℕ) (L : List α) (p q : ℕ), p + q ≤ s → 0 < p → 0 < q → p + q ≤ L.length →
      (∀ (i : ℕ) (hi : i + p < L.length), L[i + p]'hi = L[i]'(Nat.lt_of_add_right_lt hi)) →
      (∀ (i : ℕ) (hi : i + q < L.length), L[i + q]'hi = L[i]'(Nat.lt_of_add_right_lt hi)) →
      ∀ (i : ℕ) (hi : i + Nat.gcd p q < L.length),
        L[i + Nat.gcd p q]'hi = L[i]'(Nat.lt_of_add_right_lt hi)
  | 0, _, p, _, hs, hp0, _, _, _, _ => by omega
  | s + 1, L, p, q, hs, hp0, hq0, hpqL, hp, hq => by
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have hsub := list_period_sub hlt hpqL hp hq
      have hgcd : Nat.gcd p (q - p) = Nat.gcd p q := by
        rw [← Nat.gcd_sub_self_right hlt.le]
      have hstep := fine_wilf_period s L p (q - p) (by omega) hp0 (by omega) (by omega) hp hsub
      intro i hi
      simpa [hgcd] using hstep i (by simpa [hgcd] using hi)
    · simpa using hp
    · have hsub := list_period_sub hgt (by omega) hq hp
      have hgcd : Nat.gcd (p - q) q = Nat.gcd p q := by
        rw [← Nat.gcd_sub_self_left hgt.le]
      have hstep := fine_wilf_period s L (p - q) q (by omega) (by omega) hq0 (by omega) hsub hq
      intro i hi
      simpa [hgcd] using hstep i (by simpa [hgcd] using hi)

private lemma replicate_flatten_period {α : Type*} :
    ∀ (a : ℕ) (X : List α) (i : ℕ)
      (hi : i + X.length < (List.replicate a X).flatten.length),
      (List.replicate a X).flatten[i + X.length]'hi =
        (List.replicate a X).flatten[i]'(Nat.lt_of_add_right_lt hi)
  | 0, _, i, hi => by simp at hi
  | a + 1, X, i, hi => by
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases hlt : i < X.length
    · rw [List.getElem_append_left hlt]
      rcases a with _ | a'
      · simp at hi
      · simp only [List.replicate_succ, List.flatten_cons]
        rw [List.getElem_append_right (Nat.le_add_left _ _),
          List.getElem_append_left (by omega)]
        simp
    · have hle : X.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hle, List.getElem_append_right (by omega)]
      have hidx : i + X.length - X.length = (i - X.length) + X.length := by omega
      simp_rw [hidx]
      exact replicate_flatten_period a X (i - X.length) (by
        simp only [List.length_append] at hi; omega)

private lemma eq_replicate_take_of_period {α : Type*} :
    ∀ (m : ℕ) (L Z : List α), L.length = m * Z.length → 0 < Z.length →
      (∀ (i : ℕ) (hiZ : i < Z.length) (hiL : i < L.length), L[i]'hiL = Z[i]'hiZ) →
      (∀ (i : ℕ) (hi : i + Z.length < L.length),
        L[i + Z.length]'hi = L[i]'(Nat.lt_of_add_right_lt hi)) →
      L = (List.replicate m Z).flatten
  | 0, L, Z, hm, _, _, _ => by
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hm
    simp [hm]
  | m + 1, L, Z, hm, hZ0, hpref, hper => by
    have hZL : Z.length ≤ L.length := by rw [hm, Nat.succ_mul]; omega
    have htake : L.take Z.length = Z := by
      apply List.ext_getElem
      · simp [List.length_take, hZL]
      · intro i h1 h2
        rw [List.getElem_take]
        exact hpref i h2 (lt_of_lt_of_le h2 hZL)
    have hdrop : L.drop Z.length = (List.replicate m Z).flatten := by
      apply eq_replicate_take_of_period m (L.drop Z.length) Z
      · simp only [List.length_drop, hm, Nat.succ_mul]; omega
      · exact hZ0
      · intro i hi hidx
        have hidxL : i + Z.length < L.length := by simp only [List.length_drop] at hidx; omega
        have h1 := hper i hidxL
        rw [List.getElem_drop]
        have hcomm : Z.length + i = i + Z.length := add_comm Z.length i
        simp_rw [hcomm]
        exact h1.trans (hpref i hi (Nat.lt_of_add_right_lt hidxL))
      · intro i hi
        simp only [List.getElem_drop]
        have hidx1 : Z.length + (i + Z.length) = (Z.length + i) + Z.length := by omega
        simp_rw [hidx1]
        exact hper (Z.length + i) (by simp only [List.length_drop] at hi; omega)
    rw [← List.take_append_drop Z.length L, htake, hdrop, List.replicate_succ, List.flatten_cons]

private lemma list_comm_of_replicate_eq {α : Type*} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X Y : List α} (heq : (List.replicate a X).flatten = (List.replicate b Y).flatten) :
    X ++ Y = Y ++ X := by
  by_cases hX0 : X = []
  · subst hX0
    have hlen := congrArg List.length heq
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_nil, mul_zero] at hlen
    have hY0 : Y = [] := List.length_eq_zero_iff.mp (by
      rcases Nat.mul_eq_zero.mp hlen.symm with h | h
      · omega
      · exact h)
    simp [hY0]
  by_cases hY0 : Y = []
  · subst hY0
    have hlen := congrArg List.length heq
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.length_nil, mul_zero] at hlen
    have hX' : X = [] := List.length_eq_zero_iff.mp (by
      rcases Nat.mul_eq_zero.mp hlen with h | h
      · omega
      · exact h)
    simp [hX']
  have hXpos : 0 < X.length := List.length_pos_iff.mpr hX0
  have hYpos : 0 < Y.length := List.length_pos_iff.mpr hY0
  by_cases ha1 : a = 1
  · subst ha1; simp only [List.replicate_one, List.flatten_singleton] at heq; subst heq
    clear ha hX0 hXpos hY0 hYpos
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have ih' := ih (by omega)
        simp only [List.replicate_succ', List.flatten_append, List.flatten_singleton] at ih' ⊢
        rw [ih', List.append_assoc, ih']
  by_cases hb1 : b = 1
  · subst hb1; simp only [List.replicate_one, List.flatten_singleton] at heq; subst heq
    clear hb ha1 hX0 hXpos hY0 hYpos
    induction a with
    | zero => omega
    | succ a ih =>
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have ih' := ih (by omega)
        simp only [List.replicate_succ', List.flatten_append, List.flatten_singleton] at ih' ⊢
        rw [← List.append_assoc, ih', List.append_assoc]
  set L := (List.replicate a X).flatten
  have hLlen : L.length = a * X.length := by
    simp [L, List.length_flatten, List.map_replicate, List.sum_replicate]
  have hLlen' : L.length = b * Y.length := by
    simp [L, heq, List.length_flatten, List.map_replicate, List.sum_replicate]
  have hpqL : X.length + Y.length ≤ L.length := by
    have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    nlinarith
  have hperX : ∀ (i : ℕ) (hi : i + X.length < L.length),
      L[i + X.length]'hi = L[i]'(Nat.lt_of_add_right_lt hi) := fun i hi ↦
    replicate_flatten_period a X i hi
  have hperY : ∀ (i : ℕ) (hi : i + Y.length < L.length),
      L[i + Y.length]'hi = L[i]'(Nat.lt_of_add_right_lt hi) := fun i hi ↦ by
    have := replicate_flatten_period b Y i (by simpa [L, heq] using hi)
    simpa [L, heq] using this
  have hperD := fine_wilf_period (X.length + Y.length) L X.length Y.length le_rfl
    hXpos hYpos hpqL hperX hperY
  set d := Nat.gcd X.length Y.length
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left Y.length hXpos
  have hdX : d ∣ X.length := Nat.gcd_dvd_left _ _
  have hdY : d ∣ Y.length := Nat.gcd_dvd_right _ _
  have hdL : d ≤ L.length :=
    le_trans (Nat.le_of_dvd hXpos hdX) (le_trans (Nat.le_add_right _ _) hpqL)
  set Z := L.take d
  have hZlen : Z.length = d := by simp [Z, List.length_take, hdL]
  have hX_pref : ∀ (i : ℕ) (hiZ : i < Z.length) (hi : i < X.length), X[i]'hi = Z[i]'hiZ := by
    intro i hi hiX
    rw [hZlen] at hi
    have hL_eq : L = X ++ (List.replicate (a - 1) X).flatten := by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      simp [L, ha', List.replicate_succ, List.flatten_cons]
    simp only [Z, List.getElem_take]
    simp only [hL_eq, List.getElem_append_left hiX]
  have hY_pref : ∀ (i : ℕ) (hiZ : i < Z.length) (hi : i < Y.length), Y[i]'hi = Z[i]'hiZ := by
    intro i hi hiY
    rw [hZlen] at hi
    have hL_eq : L = Y ++ (List.replicate (b - 1) Y).flatten := by
      obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      simp [L, heq, hb', List.replicate_succ, List.flatten_cons]
    simp only [Z, List.getElem_take]
    simp only [hL_eq, List.getElem_append_left hiY]
  have hX_per : ∀ (i : ℕ) (hi : i + Z.length < X.length),
      X[i + Z.length]'hi = X[i]'(Nat.lt_of_add_right_lt hi) := by
    intro i hi
    have hi' : i + d < X.length := hZlen ▸ hi
    have hXleL : X.length ≤ L.length := le_trans (Nat.le_add_right _ _) hpqL
    have hL_eq : L = X ++ (List.replicate (a - 1) X).flatten := by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      simp [L, ha', List.replicate_succ, List.flatten_cons]
    have h1 := hperD i (lt_of_lt_of_le hi' hXleL)
    simp only [hL_eq, List.getElem_append_left hi',
      List.getElem_append_left (Nat.lt_of_add_right_lt hi')] at h1
    simpa [hZlen] using h1
  have hY_per : ∀ (i : ℕ) (hi : i + Z.length < Y.length),
      Y[i + Z.length]'hi = Y[i]'(Nat.lt_of_add_right_lt hi) := by
    intro i hi
    have hi' : i + d < Y.length := hZlen ▸ hi
    have hYleL : Y.length ≤ L.length := le_trans (Nat.le_add_left _ _) hpqL
    have hL_eq : L = Y ++ (List.replicate (b - 1) Y).flatten := by
      obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      simp [L, heq, hb', List.replicate_succ, List.flatten_cons]
    have h1 := hperD i (lt_of_lt_of_le hi' hYleL)
    simp only [hL_eq, List.getElem_append_left hi',
      List.getElem_append_left (Nat.lt_of_add_right_lt hi')] at h1
    simpa [hZlen] using h1
  have hX_rep := eq_replicate_take_of_period (X.length / d) X Z
    (by rw [hZlen, Nat.div_mul_cancel hdX]) (hZlen ▸ hd_pos) hX_pref hX_per
  have hY_rep := eq_replicate_take_of_period (Y.length / d) Y Z
    (by rw [hZlen, Nat.div_mul_cancel hdY]) (hZlen ▸ hd_pos) hY_pref hY_per
  rw [hX_rep, hY_rep, ← List.flatten_append, ← List.flatten_append,
    ← List.replicate_add, ← List.replicate_add, add_comm]

private lemma list_eq_of_replicate_eq {α : Type*} {n : ℕ} (hn : 1 ≤ n) {X Y : List α}
    (heq : (List.replicate n X).flatten = (List.replicate n Y).flatten) : X = Y := by
  have hlen := congrArg List.length heq
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at hlen
  have hXY : X.length = Y.length := Nat.eq_of_mul_eq_mul_left hn hlen
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [List.replicate_succ, List.flatten_cons] at heq
  have h1 := congrArg (List.take X.length) heq
  rw [List.take_append_of_le_length le_rfl, List.take_length,
    List.take_append_of_le_length hXY.le, hXY, List.take_length] at h1
  exact h1

private lemma pairProj_replicate_flatten (v w : V) (n : ℕ) (W : List (Syllable V)) :
    pairProj v w (List.replicate n W).flatten = (List.replicate n (pairProj v w W)).flatten := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

private lemma pairProj_self_eq_nil_iff (v : V) (W : List (Syllable V)) :
    pairProj v v W = [] ↔ ∀ s ∈ W, s.1 ≠ v := by
  induction W with
  | nil => simp
  | cons s W ih =>
    by_cases h : s.1 = v
    · simp [pairProj_cons_of_mem v v (Or.inl h), h]
    · rw [pairProj_cons_of_not_mem v v (by simp [h]), ih]
      simp [h]

private lemma pairProj_eq_nil_iff (v w : V) (W : List (Syllable V)) :
    pairProj v w W = [] ↔ ∀ s ∈ W, s.1 ≠ v ∧ s.1 ≠ w := by
  classical rw [pairProj_def, List.filter_eq_nil_iff]; simp [not_or]

private lemma mem_pairProj_iff (v w : V) (W : List (Syllable V)) (s : Syllable V) :
    s ∈ pairProj v w W ↔ s ∈ W ∧ (s.1 = v ∨ s.1 = w) := by
  classical rw [pairProj_def, List.mem_filter]; simp

/-- **Pair-Projection Characterization of Shuffle Equivalence**: two syllable words are
`Γ`-shuffle-equivalent if and only if their projections onto every non-adjacent vertex pair `{v, w}`
(including `{v}` when `v = w`) are identical. -/
theorem SyllableShuffleEquiv.iff_pairProj_eq {Γ : SimpleGraph V} {W₁ W₂ : List (Syllable V)} :
    SyllableShuffleEquiv Γ W₁ W₂ ↔
      ∀ v w : V, ¬ Γ.Adj v w → pairProj v w W₁ = pairProj v w W₂ := by
  refine ⟨fun h v w hn ↦ h.pairProj_eq hn, fun h ↦ ?_⟩
  classical
  induction W₁ using List.recOn generalizing W₂ with
  | nil =>
    have hnil : W₂ = [] := by
      by_contra hne
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil W₂ hne
      have hp := h s.1 s.1 (Γ.loopless.irrefl s.1)
      rw [pairProj_nil] at hp
      exact (pairProj_self_eq_nil_iff s.1 W₂).mp hp.symm s hs rfl
    subst hnil; exact .refl []
  | cons s W₁' ih =>
    have hsW₂ : ∃ t ∈ W₂, t.1 = s.1 := by
      by_contra! hno
      have hp := h s.1 s.1 (Γ.loopless.irrefl s.1)
      rw [pairProj_cons_of_mem s.1 s.1 (Or.inl rfl),
        (pairProj_self_eq_nil_iff s.1 W₂).mpr hno] at hp
      cases hp
    let idx := Nat.find (List.exists_mem_iff_getElem.mp hsW₂)
    have hidx_lt : idx < W₂.length := (Nat.find_spec (List.exists_mem_iff_getElem.mp hsW₂)).1
    have hidx_fst : (W₂[idx]'hidx_lt).1 = s.1 :=
      (Nat.find_spec (List.exists_mem_iff_getElem.mp hsW₂)).2
    have hpre_ne : ∀ a ∈ W₂.take idx, a.1 ≠ s.1 := fun a ha heq ↦ by
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp ha
      have hr_lt : r < idx := by rw [List.length_take, lt_min_iff] at hr; exact hr.1
      rw [List.getElem_take] at hget
      exact Nat.find_min (List.exists_mem_iff_getElem.mp hsW₂) hr_lt
        ⟨lt_trans hr_lt hidx_lt, by rw [hget]; exact heq⟩
    have hidx_eq : W₂[idx]'hidx_lt = s := by
      have hp := h s.1 s.1 (Γ.loopless.irrefl s.1)
      rw [pairProj_cons_of_mem s.1 s.1 (Or.inl rfl)] at hp
      have hW₂_eq : W₂ = W₂.take idx ++ W₂[idx]'hidx_lt :: W₂.drop (idx + 1) := by
        have h1 := (List.take_append_drop idx W₂).symm
        rwa [← List.cons_getElem_drop_succ (h := hidx_lt)] at h1
      conv_rhs at hp => rw [hW₂_eq, pairProj_append, pairProj_cons_of_mem s.1 s.1 (Or.inl hidx_fst)]
      have hp_pre : pairProj s.1 s.1 (W₂.take idx) = [] :=
        (pairProj_self_eq_nil_iff s.1 (W₂.take idx)).mpr hpre_ne
      rw [hp_pre, List.nil_append] at hp
      exact (List.cons.inj hp).1.symm
    have hadj_pre : ∀ a ∈ W₂.take idx, Γ.Adj s.1 a.1 := by
      intro a ha
      by_contra hnadj
      have hp := h s.1 a.1 hnadj
      have hW₂_eq : W₂ = W₂.take idx ++ s :: W₂.drop (idx + 1) := by
        have h1 := (List.take_append_drop idx W₂).symm
        rw [← hidx_eq]
        rwa [← List.cons_getElem_drop_succ (h := hidx_lt)] at h1
      rw [pairProj_cons_of_mem s.1 a.1 (Or.inl rfl)] at hp
      conv_rhs at hp => rw [hW₂_eq, pairProj_append]
      have hne_nil : pairProj s.1 a.1 (W₂.take idx) ≠ [] :=
        List.ne_nil_of_mem ((mem_pairProj_iff s.1 a.1 (W₂.take idx) a).mpr ⟨ha, Or.inr rfl⟩)
      obtain ⟨hd, tl, hhd⟩ := List.exists_cons_of_ne_nil hne_nil
      rw [hhd, List.cons_append] at hp
      have hds : hd = s := (List.cons.inj hp).1.symm
      have hhd_mem : hd ∈ pairProj s.1 a.1 (W₂.take idx) := hhd ▸ List.mem_cons_self
      exact hpre_ne hd ((mem_pairProj_iff s.1 a.1 (W₂.take idx) hd).mp hhd_mem).1 (hds ▸ rfl)
    have hW₂_eq : W₂ = W₂.take idx ++ s :: W₂.drop (idx + 1) := by
      have h1 := (List.take_append_drop idx W₂).symm
      rw [← hidx_eq]
      rwa [← List.cons_getElem_drop_succ (h := hidx_lt)] at h1
    have hsh_tail : SyllableShuffleEquiv Γ W₁' (W₂.take idx ++ W₂.drop (idx + 1)) := by
      refine ih fun v w hnadj ↦ ?_
      have hp := h v w hnadj
      conv_rhs at hp => rw [hW₂_eq, pairProj_append]
      by_cases hsv : s.1 = v ∨ s.1 = w
      · rw [pairProj_cons_of_mem v w hsv, pairProj_cons_of_mem v w hsv] at hp
        have hp_pre : pairProj v w (W₂.take idx) = [] := by
          rw [pairProj_eq_nil_iff]
          intro a ha
          refine ⟨fun hav ↦ ?_, fun haw ↦ ?_⟩
          · exact hnadj (hsv.elim (fun h1 ↦ (hpre_ne a ha (hav.trans h1.symm)).elim)
              fun h1 ↦ (h1 ▸ hav ▸ hadj_pre a ha).symm)
          · exact hnadj (hsv.elim (fun h1 ↦ h1 ▸ haw ▸ hadj_pre a ha)
              fun h1 ↦ (hpre_ne a ha (haw.trans h1.symm)).elim)
        rw [hp_pre, List.nil_append] at hp
        rw [pairProj_append, hp_pre, List.nil_append]
        exact (List.cons.inj hp).2
      · rw [pairProj_cons_of_not_mem v w hsv, pairProj_cons_of_not_mem v w hsv] at hp
        simpa [pairProj_append] using hp
    refine (hsh_tail.cons s).trans ?_
    conv_rhs => rw [hW₂_eq]
    exact SyllableShuffleEquiv.cons_append_of_adj s (W₂.drop (idx + 1)) hadj_pre

/-- **Root Cancellation for Shuffle Equivalence**: for `n ≥ 1`, `X^n ≡_sh Y^n` implies
`X ≡_sh Y`. -/
theorem SyllableShuffleEquiv.eq_of_replicate_eq {Γ : SimpleGraph V} {n : ℕ} (hn : 1 ≤ n)
    {X Y : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ (List.replicate n X).flatten (List.replicate n Y).flatten) :
    SyllableShuffleEquiv Γ X Y := by
  rw [SyllableShuffleEquiv.iff_pairProj_eq] at h ⊢
  intro v w hnadj
  have h1 := h v w hnadj
  rw [pairProj_replicate_flatten, pairProj_replicate_flatten] at h1
  exact list_eq_of_replicate_eq hn h1

/-- **Commutation of Shuffle Powers**: if `a, b ≥ 1` and `X^a ≡_sh Y^b`, then
`X ++ Y ≡_sh Y ++ X`. -/
theorem SyllableShuffleEquiv.comm_of_pow_eq {Γ : SimpleGraph V} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {X Y : List (Syllable V)}
    (h : SyllableShuffleEquiv Γ (List.replicate a X).flatten (List.replicate b Y).flatten) :
    SyllableShuffleEquiv Γ (X ++ Y) (Y ++ X) := by
  rw [SyllableShuffleEquiv.iff_pairProj_eq] at h ⊢
  intro v w hnadj
  have h1 := h v w hnadj
  rw [pairProj_replicate_flatten, pairProj_replicate_flatten] at h1
  simpa [pairProj_append] using list_comm_of_replicate_eq ha hb h1

/-- **Levi's Splitting Lemma** for `SyllableShuffleEquiv`: any shuffle equivalence
`A ++ B ≡_sh C ++ D` factors through words `E₁, E₂, E₃, E₄` with `E₂` adjacent to `E₃`. -/
theorem SyllableShuffleEquiv.levi {Γ : SimpleGraph V} :
    ∀ {A B C D : List (Syllable V)},
      SyllableShuffleEquiv Γ (A ++ B) (C ++ D) →
      ∃ E₁ E₂ E₃ E₄ : List (Syllable V),
        SyllableShuffleEquiv Γ A (E₁ ++ E₂) ∧
        SyllableShuffleEquiv Γ B (E₃ ++ E₄) ∧
        SyllableShuffleEquiv Γ C (E₁ ++ E₃) ∧
        SyllableShuffleEquiv Γ D (E₂ ++ E₄) ∧
        (∀ a ∈ E₂, ∀ b ∈ E₃, Γ.Adj a.1 b.1)
  | [], B, C, D, h => ⟨[], [], C, D, .refl [], h, .refl C, .refl D, fun _ hmem ↦ by cases hmem⟩
  | s :: A', B, C, D, h => by
    obtain ⟨pre, suf, heq, hpre, hsh⟩ := SyllableShuffleEquiv.cons_iff.mp h
    by_cases hlt : pre.length < C.length
    · let C' := pre ++ C.drop (pre.length + 1)
      have hC_eq : C = pre ++ s :: C.drop (pre.length + 1) := by
        have hC_take : C = C.take (pre.length + 1) ++ C.drop (pre.length + 1) :=
          (List.take_append_drop _ C).symm
        have hC_t : C.take (pre.length + 1) = pre ++ [s] := by
          have h1 := congrArg (List.take (pre.length + 1)) heq
          rw [List.take_append_of_le_length (Nat.succ_le_of_lt hlt)] at h1
          have h2 : (pre ++ s :: suf).take (pre.length + 1) = pre ++ [s] := by
            rw [List.take_append, List.take_of_length_le (Nat.le_succ _)]
            simp
          rw [h1, h2]
        conv_lhs => rw [hC_take, hC_t, List.append_assoc, List.singleton_append]
      have hps_eq : pre ++ suf = C' ++ D := by
        have hsuf : suf = C.drop (pre.length + 1) ++ D := by
          have h1 := congrArg (List.drop (pre.length + 1)) heq
          rw [List.drop_append_of_le_length (Nat.succ_le_of_lt hlt)] at h1
          have h2 : (pre ++ s :: suf).drop (pre.length + 1) = suf := by
            rw [List.drop_append, List.drop_of_length_le (Nat.le_succ _), List.nil_append,
              show pre.length + 1 - pre.length = 1 by omega, List.drop_succ_cons, List.drop_zero]
          rw [h2] at h1; exact h1.symm
        simp [C', hsuf, List.append_assoc]
      rw [hps_eq] at hsh
      obtain ⟨E₁, E₂, E₃, E₄, hA', hB, hC', hD, h23⟩ := SyllableShuffleEquiv.levi hsh
      refine ⟨s :: E₁, E₂, E₃, E₄, hA'.cons s, hB, ?_, hD, h23⟩
      have hC_sh : SyllableShuffleEquiv Γ C (s :: C') := by
        conv_lhs => rw [hC_eq]
        exact (SyllableShuffleEquiv.cons_append_of_adj s (C.drop (pre.length + 1)) hpre).symm
      exact hC_sh.trans (hC'.cons s)
    · have hge : C.length ≤ pre.length := Nat.le_of_not_lt hlt
      let pre' := pre.drop C.length
      have hpre_eq : pre = C ++ pre' := by
        have htake := congrArg (List.take C.length) heq
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hge] at htake
        exact (List.take_append_drop C.length pre).symm.trans (by rw [← htake])
      have hD_eq : D = pre' ++ s :: suf := by
        have hdrop := congrArg (List.drop C.length) heq
        rw [List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
          hpre_eq, List.append_assoc, List.drop_append_of_le_length le_rfl,
          List.drop_length, List.nil_append] at hdrop
        exact hdrop
      have hps_eq : pre ++ suf = C ++ (pre' ++ suf) := by rw [hpre_eq, List.append_assoc]
      rw [hps_eq] at hsh
      obtain ⟨E₁, E₂, E₃, E₄, hA', hB, hC, hD', h23⟩ := SyllableShuffleEquiv.levi hsh
      have hadj_C : ∀ a ∈ C, Γ.Adj s.1 a.1 := fun a ha ↦
        hpre a (hpre_eq ▸ List.mem_append_left _ ha)
      have hadj_E₁ : ∀ a ∈ E₁, Γ.Adj s.1 a.1 := fun a ha ↦
        hadj_C a (hC.perm.mem_iff.mpr (List.mem_append_left _ ha))
      have hadj_E₃ : ∀ b ∈ E₃, Γ.Adj s.1 b.1 := fun b hb ↦
        hadj_C b (hC.perm.mem_iff.mpr (List.mem_append_right _ hb))
      refine ⟨E₁, s :: E₂, E₃, E₄, ?_, hB, hC, ?_, fun a ha b hb ↦ ?_⟩
      · exact (hA'.cons s).trans (SyllableShuffleEquiv.cons_append_of_adj s E₂ hadj_E₁)
      · have hD_sh : SyllableShuffleEquiv Γ D (s :: (pre' ++ suf)) := by
          conv_lhs => rw [hD_eq]
          exact (SyllableShuffleEquiv.cons_append_of_adj s suf fun a ha ↦
            hpre a (hpre_eq ▸ List.mem_append_right _ ha)).symm
        exact hD_sh.trans (hD'.cons s)
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact hadj_E₃ b hb
        · exact h23 a ha' b hb

private def wordSuppSet (W : List (Syllable V)) : Set V :=
  {v : V | ∃ s ∈ W, s.1 = v}

private lemma mem_wordSuppSet_iff {W : List (Syllable V)} {v : V} :
    v ∈ wordSuppSet W ↔ ∃ s ∈ W, s.1 = v := Iff.rfl

private lemma wordSuppSet_eq_of_perm {W₁ W₂ : List (Syllable V)} (h : W₁.Perm W₂) :
    wordSuppSet W₁ = wordSuppSet W₂ := by
  ext v; simp [wordSuppSet, h.mem_iff]

private lemma wordSuppSet_append (W₁ W₂ : List (Syllable V)) :
    wordSuppSet (W₁ ++ W₂) = wordSuppSet W₁ ∪ wordSuppSet W₂ := by
  ext v; simp [wordSuppSet, or_and_right, exists_or]

private lemma not_both_nonempty_of_levi_comm {Γ : SimpleGraph V}
    {X Y E₁ E₂ E₃ E₄ : List (Syllable V)}
    (hconn : ((Γᶜ).induce (wordSuppSet (X ++ Y))).Connected)
    (hX₁₂ : SyllableShuffleEquiv Γ X (E₁ ++ E₂)) (hX₂₄ : SyllableShuffleEquiv Γ X (E₂ ++ E₄))
    (hY₃₄ : SyllableShuffleEquiv Γ Y (E₃ ++ E₄)) (hY₁₃ : SyllableShuffleEquiv Γ Y (E₁ ++ E₃))
    (h23 : ∀ a ∈ E₂, ∀ b ∈ E₃, Γ.Adj a.1 b.1)
    (hE₂ : E₂ ≠ []) (hE₃ : E₃ ≠ []) : False := by
  have hS_eq : wordSuppSet (X ++ Y) = wordSuppSet E₂ ∪ (wordSuppSet E₃ ∪ wordSuppSet E₁) := by
    rw [wordSuppSet_append, wordSuppSet_eq_of_perm hX₁₂.perm, wordSuppSet_eq_of_perm hY₁₃.perm,
      wordSuppSet_append, wordSuppSet_append]
    ext v; simp only [Set.mem_union]; tauto
  have hdisj₂₃ : Disjoint (wordSuppSet E₂) (wordSuppSet E₃) := by
    rw [Set.disjoint_left]
    intro u hu₂ hu₃
    obtain ⟨a, ha, rfl⟩ := mem_wordSuppSet_iff.mp hu₂
    obtain ⟨b, hb, hab⟩ := mem_wordSuppSet_iff.mp hu₃
    exact Γ.loopless.irrefl a.1 (hab ▸ h23 a ha b hb)
  have hadj_all : ∀ u ∈ wordSuppSet E₂, ∀ w ∈ wordSuppSet (X ++ Y),
      w ∉ wordSuppSet E₂ → Γ.Adj u w := by
    intro u hu₂ w hw hw₂
    rw [hS_eq] at hw
    rcases hw with hw₂' | hw₃ | hw₁
    · exact absurd hw₂' hw₂
    · obtain ⟨a, ha, rfl⟩ := mem_wordSuppSet_iff.mp hu₂
      obtain ⟨b, hb, rfl⟩ := mem_wordSuppSet_iff.mp hw₃
      exact h23 a ha b hb
    · by_contra hnadj
      have hw₃ : w ∉ wordSuppSet E₃ := fun hmem ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_wordSuppSet_iff.mp hu₂
        obtain ⟨b, hb, rfl⟩ := mem_wordSuppSet_iff.mp hmem
        exact hnadj (h23 a ha b hb)
      have hu₃ : u ∉ wordSuppSet E₃ := Set.disjoint_left.mp hdisj₂₃ hu₂
      have hpE₃ : pairProj u w E₃ = [] := by
        rw [pairProj_eq_nil_iff]
        intro b hb
        exact ⟨fun hbu ↦ hu₃ (mem_wordSuppSet_iff.mpr ⟨b, hb, hbu⟩),
          fun hbw ↦ hw₃ (mem_wordSuppSet_iff.mpr ⟨b, hb, hbw⟩)⟩
      have hp₁₄ : pairProj u w E₁ = pairProj u w E₄ := by
        have hpY := (hY₁₃.symm.trans hY₃₄).pairProj_eq hnadj
        simpa [pairProj_append, hpE₃] using hpY
      have hp_comm : pairProj u w E₁ ++ pairProj u w E₂ =
          pairProj u w E₂ ++ pairProj u w E₁ := by
        have hpX := (hX₁₂.symm.trans hX₂₄).pairProj_eq hnadj
        simpa [pairProj_append, ← hp₁₄] using hpX
      have hp₂_ne : pairProj u w E₂ ≠ [] := by
        obtain ⟨a, ha, rfl⟩ := mem_wordSuppSet_iff.mp hu₂
        exact List.ne_nil_of_mem ((mem_pairProj_iff a.1 w E₂ a).mpr ⟨ha, Or.inl rfl⟩)
      obtain ⟨s, hs₁, hs_fst⟩ := mem_wordSuppSet_iff.mp hw₁
      have hs_p₁ : s ∈ pairProj u w E₁ :=
        (mem_pairProj_iff u w E₁ s).mpr ⟨hs₁, Or.inr hs_fst⟩
      have hs_p₂ : s ∈ pairProj u w E₂ :=
        list_mem_of_comm_append (pairProj u w E₁ ++ pairProj u w E₂).length _ _
          (by simp) hp_comm hp₂_ne s hs_p₁
      exact hw₂ (mem_wordSuppSet_iff.mpr ⟨s, ((mem_pairProj_iff u w E₂ s).mp hs_p₂).1, hs_fst⟩)
  obtain ⟨a₂, ha₂⟩ := List.exists_mem_of_ne_nil E₂ hE₂
  obtain ⟨a₃, ha₃⟩ := List.exists_mem_of_ne_nil E₃ hE₃
  have ha₂_supp : a₂.1 ∈ wordSuppSet (X ++ Y) := by
    rw [hS_eq]; exact Set.mem_union_left _ (mem_wordSuppSet_iff.mpr ⟨a₂, ha₂, rfl⟩)
  have ha₃_supp : a₃.1 ∈ wordSuppSet (X ++ Y) := by
    rw [hS_eq]; exact Set.mem_union_right _ (Set.mem_union_left _
      (mem_wordSuppSet_iff.mpr ⟨a₃, ha₃, rfl⟩))
  obtain ⟨walk⟩ := hconn.preconnected ⟨a₂.1, ha₂_supp⟩ ⟨a₃.1, ha₃_supp⟩
  have hwalk_in : ∀ {x y : wordSuppSet (X ++ Y)},
      ((Γᶜ).induce (wordSuppSet (X ++ Y))).Walk x y →
      x.val ∈ wordSuppSet E₂ → y.val ∈ wordSuppSet E₂ := by
    intro x y w hx
    induction w with
    | nil => exact hx
    | cons hadj _ ih =>
      apply ih
      by_contra hv₂
      exact hadj.2 (hadj_all _ hx _ (Subtype.prop _) hv₂)
  exact Set.disjoint_left.mp hdisj₂₃
    (hwalk_in walk (mem_wordSuppSet_iff.mpr ⟨a₂, ha₂, rfl⟩))
    (mem_wordSuppSet_iff.mpr ⟨a₃, ha₃, rfl⟩)

/-- **Duboc's Trace-Monoid Commutation Theorem**: if two nonempty syllable words `X, Y` satisfy
`X ++ Y ≡_sh Y ++ X` and the complement graph `Γᶜ` on the vertex support of `X ++ Y` is
connected, then `X` and `Y` are both shuffle-equivalent to positive powers of a common nonempty
word `Z`. -/
theorem SyllableShuffleEquiv.duboc_comm_of_connected {Γ : SimpleGraph V} :
    ∀ (N : ℕ) (X Y : List (Syllable V)),
      X.length + Y.length ≤ N → X ≠ [] → Y ≠ [] →
      ((Γᶜ).induce {v : V | ∃ s ∈ X ++ Y, s.1 = v}).Connected →
      SyllableShuffleEquiv Γ (X ++ Y) (Y ++ X) →
      ∃ (Z : List (Syllable V)) (a b : ℕ), Z ≠ [] ∧ 1 ≤ a ∧ 1 ≤ b ∧
        SyllableShuffleEquiv Γ X (List.replicate a Z).flatten ∧
        SyllableShuffleEquiv Γ Y (List.replicate b Z).flatten
  | 0, X, _, hlen, hX, _, _, _ => by
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    exact (hX this).elim
  | N + 1, X, Y, hlen, hX, hY, hconn, hcomm => by
    change ((Γᶜ).induce (wordSuppSet (X ++ Y))).Connected at hconn
    obtain ⟨E₁, E₂, E₃, E₄, hX₁₂, hY₃₄, hY₁₃, hX₂₄, h23⟩ := SyllableShuffleEquiv.levi hcomm
    by_cases hE₂ : E₂ = []
    · subst hE₂; simp only [List.append_nil, List.nil_append] at hX₁₂ hX₂₄
      by_cases hE₃ : E₃ = []
      · subst hE₃; simp only [List.append_nil, List.nil_append] at hY₃₄ hY₁₃
        refine ⟨X, 1, 1, hX, le_rfl, le_rfl, by simpa using SyllableShuffleEquiv.refl X, ?_⟩
        simpa using hY₁₃.trans hX₁₂.symm
      · have hE₁_ne : E₁ ≠ [] := fun h0 ↦ hX (List.length_eq_zero_iff.mp
          (by simpa [h0] using hX₁₂.perm.length_eq))
        have hE₁₄ : SyllableShuffleEquiv Γ E₁ E₄ := hX₁₂.symm.trans hX₂₄
        have hcomm' : SyllableShuffleEquiv Γ (E₁ ++ E₃) (E₃ ++ E₁) :=
          hY₁₃.symm.trans (hY₃₄.trans (hE₁₄.symm.append_left E₃))
        have hS_eq : wordSuppSet (E₁ ++ E₃) = wordSuppSet (X ++ Y) := by
          rw [wordSuppSet_eq_of_perm hY₁₃.symm.perm, wordSuppSet_append,
            wordSuppSet_eq_of_perm hX₁₂.perm]
          exact (Set.union_eq_right.mpr fun v hv ↦ mem_wordSuppSet_iff.mpr (by
            obtain ⟨s, hs, rfl⟩ := mem_wordSuppSet_iff.mp hv
            exact ⟨s, hY₁₃.perm.mem_iff.mpr (List.mem_append_left _ hs), rfl⟩)).symm
        have hlen' : E₁.length + E₃.length ≤ N := by
          have := hY₁₃.length_eq; rw [List.length_append] at this
          have hXpos := List.length_pos_iff.mpr hX; omega
        obtain ⟨Z, a, b, hZ, ha, hb, hE₁Z, hE₃Z⟩ :=
          SyllableShuffleEquiv.duboc_comm_of_connected N E₁ E₃ hlen' hE₁_ne hE₃
            (show ((Γᶜ).induce (wordSuppSet (E₁ ++ E₃))).Connected from hS_eq ▸ hconn) hcomm'
        refine ⟨Z, a, a + b, hZ, ha, by omega, hX₁₂.trans hE₁Z, ?_⟩
        rw [List.replicate_add, List.flatten_append]
        exact hY₁₃.trans (hE₁Z.append hE₃Z)
    · by_cases hE₃ : E₃ = []
      · subst hE₃; simp only [List.append_nil, List.nil_append] at hY₃₄ hY₁₃
        have hE₁_ne : E₁ ≠ [] := fun h0 ↦ hY (List.length_eq_zero_iff.mp
          (by simpa [h0] using hY₁₃.perm.length_eq))
        have hE₁₄ : SyllableShuffleEquiv Γ E₁ E₄ := hY₁₃.symm.trans hY₃₄
        have hcomm' : SyllableShuffleEquiv Γ (E₁ ++ E₂) (E₂ ++ E₁) :=
          hX₁₂.symm.trans (hX₂₄.trans (hE₁₄.symm.append_left E₂))
        have hS_eq : wordSuppSet (E₁ ++ E₂) = wordSuppSet (X ++ Y) := by
          rw [wordSuppSet_eq_of_perm hX₁₂.symm.perm, wordSuppSet_append,
            wordSuppSet_eq_of_perm hY₁₃.perm]
          exact (Set.union_eq_left.mpr fun v hv ↦ mem_wordSuppSet_iff.mpr (by
            obtain ⟨s, hs, rfl⟩ := mem_wordSuppSet_iff.mp hv
            exact ⟨s, hX₁₂.perm.mem_iff.mpr (List.mem_append_left _ hs), rfl⟩)).symm
        have hlen' : E₁.length + E₂.length ≤ N := by
          have := hX₁₂.length_eq; rw [List.length_append] at this
          have hYpos := List.length_pos_iff.mpr hY; omega
        obtain ⟨Z, a, b, hZ, ha, hb, hE₁Z, hE₂Z⟩ :=
          SyllableShuffleEquiv.duboc_comm_of_connected N E₁ E₂ hlen' hE₁_ne hE₂
            (show ((Γᶜ).induce (wordSuppSet (E₁ ++ E₂))).Connected from hS_eq ▸ hconn) hcomm'
        refine ⟨Z, a + b, a, hZ, by omega, ha, ?_, hY₁₃.trans hE₁Z⟩
        rw [List.replicate_add, List.flatten_append]
        exact hX₁₂.trans (hE₁Z.append hE₂Z)
      · exact (not_both_nonempty_of_levi_comm hconn hX₁₂ hX₂₄ hY₃₄ hY₁₃ h23 hE₂ hE₃).elim

private lemma cons_reduce_prefix {Γ : SimpleGraph V} {s : Syllable V}
    {P T : List (Syllable V)} (hPT : IsReducedSyllableWord Γ (P ++ T))
    (hsP : ∃ p ∈ P, p.1 = s.1) :
    ∃ A : List (Syllable V), IsReducedSyllableWord Γ (A ++ T) ∧
      evalSyllableWord Γ A = evalSyllableWord Γ [s] * evalSyllableWord Γ P ∧
      ∀ a ∈ A, a.1 = s.1 ∨ a ∈ P := by
  classical
  by_cases hex : ∃ i : Fin P.length, (P[i]).1 = s.1 ∧ ∀ t : Fin P.length, t < i → Γ.Adj s.1 (P[t]).1
  · obtain ⟨i, hi_fst, hi_adj⟩ := hex
    simp only [Fin.getElem_fin] at hi_fst
    have hP_eq : P = P.take i.val ++ P[i.val] :: P.drop (i.val + 1) := by
      have h1 := (List.take_append_drop i.val P).symm
      rwa [← List.cons_getElem_drop_succ (h := i.isLt)] at h1
    let P' := P.take i.val ++ P.drop (i.val + 1)
    have hsh_P : SyllableShuffleEquiv Γ P (P[i.val] :: P') := by
      conv_lhs => rw [hP_eq]
      exact (SyllableShuffleEquiv.cons_append_of_adj (P[i.val]'i.isLt) (P.drop (i.val +
          1)) fun a ha ↦ by
        obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp ha
        have hti : t < i.val := by rw [List.length_take, lt_min_iff] at ht; exact ht.1
        rw [← hget, List.getElem_take, hi_fst]
        exact hi_adj ⟨t, lt_trans hti i.isLt⟩ hti).symm
    have hred_cons : IsReducedSyllableWord Γ (P[i.val] :: (P' ++ T)) :=
      ((hsh_P.append_right T).isReducedSyllableWord_iff).mp hPT
    by_cases hsum : s.2.val + (P[i.val]'i.isLt).2.val = 0
    · refine ⟨P', hred_cons.of_suffix ⟨[P[i.val]'i.isLt], rfl⟩, ?_, fun a ha ↦ Or.inr ?_⟩
      · rw [hsh_P.evalSyllableWord_eq, evalSyllableWord_cons, evalSyllableWord_cons,
          evalSyllableWord_nil, mul_one, ← mul_assoc, hi_fst, ← zpow_add, hsum, zpow_zero, one_mul]
      · rcases List.mem_append.mp ha with ha1 | ha2
        · exact List.mem_of_mem_take ha1
        · exact List.mem_of_mem_drop ha2
    · let s' : Syllable V := (s.1, ⟨s.2.val + (P[i.val]'i.isLt).2.val, hsum⟩)
      refine ⟨s' :: P', ?_, ?_, fun a ha ↦ ?_⟩
      · refine hred_cons.of_map_fst_eq ?_
        simpa [s'] using hi_fst
      · rw [hsh_P.evalSyllableWord_eq, evalSyllableWord_cons, evalSyllableWord_cons,
          evalSyllableWord_cons, evalSyllableWord_nil, mul_one, ← mul_assoc, hi_fst, ← zpow_add]
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inl rfl
        · rcases List.mem_append.mp ha' with ha1 | ha2
          · exact Or.inr (List.mem_of_mem_take ha1)
          · exact Or.inr (List.mem_of_mem_drop ha2)
  · refine ⟨s :: P, ?_, by simp, fun a ha ↦ ?_⟩
    · rw [isReducedSyllableWord_iff] at hPT ⊢
      intro i j hij hv
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (Nat.lt_irrefl 0 hij).elim
        | succ j' =>
          by_cases hjP : j'.val < P.length
          · push Not at hex
            have hjp : (P[j'.val]'hjP).1 = s.1 := by
              simpa [List.getElem_append_left hjP] using hv.symm
            obtain ⟨t, hti, hna⟩ := hex ⟨j'.val, hjP⟩ hjp
            refine ⟨⟨t.val + 1, by simp [List.length_append]; omega⟩, Nat.succ_pos _,
              Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hti)), ?_⟩
            simpa [List.getElem_append_left (lt_trans hti hjP)] using hna
          · obtain ⟨p, hp, hps⟩ := hsP
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hp
            refine ⟨⟨t + 1, by simp [List.length_append]; omega⟩, Nat.succ_pos _,
              Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega), ?_⟩
            simp [List.getElem_append_left ht, hps]
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact (Nat.not_lt_zero _ hij).elim
        | succ j' =>
          obtain ⟨k', hik', hkj', hna⟩ := hPT i' j' (Fin.succ_lt_succ_iff.mp hij)
            (by simpa using hv)
          exact ⟨k'.succ, Fin.succ_lt_succ_iff.mpr hik', Fin.succ_lt_succ_iff.mpr hkj',
            by simpa using hna⟩
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact Or.inl rfl
      · exact Or.inr ha'

/-- Multiplying a reduced word `W_c` (whose vertices lie in `supp(W_b)`) on the left of a
sufficiently large power `W_b ^ (W_c.length + t)` yields a reduced word `A ++ W_b ^ t`. -/
theorem reduce_left_mul_pow {Γ : SimpleGraph V} {W_b : List (Syllable V)}
    (hWb_pow : ∀ m : ℕ, IsReducedSyllableWord Γ (List.replicate m W_b).flatten)
    {t : ℕ} (W_c : List (Syllable V))
    (hsub : ∀ s ∈ W_c, ∃ w ∈ W_b, w.1 = s.1) :
    ∃ A : List (Syllable V),
      IsReducedSyllableWord Γ (A ++ (List.replicate t W_b).flatten) ∧
      evalSyllableWord Γ A = evalSyllableWord Γ W_c * evalSyllableWord Γ W_b ^ W_c.length ∧
      (∀ a ∈ A, ∃ w ∈ W_b, a.1 = w.1) := by
  induction W_c generalizing t with
  | nil => exact ⟨[], by simpa using hWb_pow t, by simp, fun _ h ↦ by cases h⟩
  | cons s W_c' ih =>
    obtain ⟨A', hred', heval', hsub'⟩ :=
      ih (t := t + 1) fun a ha ↦ hsub a (List.mem_cons_of_mem _ ha)
    have hred_app : IsReducedSyllableWord Γ ((A' ++ W_b) ++ (List.replicate t W_b).flatten) := by
      have h1 := hred'
      rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc] at h1
      exact h1
    obtain ⟨w, hw, hws⟩ := hsub s List.mem_cons_self
    obtain ⟨A, hredA, hevalA, hsubA⟩ := cons_reduce_prefix hred_app
      ⟨w, List.mem_append_right _ hw, hws⟩
    refine ⟨A, hredA, ?_, fun a ha ↦ ?_⟩
    · rw [hevalA, evalSyllableWord_append, heval', evalSyllableWord_cons, evalSyllableWord_cons,
        evalSyllableWord_nil, mul_one, List.length_cons, pow_succ]
      simp [mul_assoc]
    · rcases hsubA a ha with ha1 | ha2
      · exact ⟨w, hw, ha1.trans hws.symm⟩
      · rcases List.mem_append.mp ha2 with ha' | hw'
        · exact hsub' a ha'
        · exact ⟨a, hw', rfl⟩

end TraceMonoid

end RightAngledArtinGroup

end SimpleGraph

end
