module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelUnraveling

/-!
# Player I Strategy Pushforward for Closed Unraveling

Constructs the Lipschitz pushforward `unravelPushOne` sending a Player I strategy `σ` on
`unravelTree T S k` to a Player I strategy on `T`, together with its play-lifting, prefix-agreement,
and Lipschitz properties (Kechris §20.B, Lemma 20.7, Case 1).

## Main declarations
* `Descriptive.unravelPushOne`.
* `Descriptive.unravelPushOne_lift`, `Descriptive.unravelPushOne_agree_le`,
  `Descriptive.unravelPushOne_lipschitz`.
-/

public section

open Order PiNat Set

namespace Descriptive

section UnravelPushOne

private noncomputable def firstExit {α : Type 0} (S : Descriptive.tree α) (k : ℕ)
    (w : List α) : List α :=
  by classical
  exact if h : ∃ m : ℕ, 2 * k + 2 ≤ m ∧ m ≤ w.length ∧ w.take m ∉ S then
    w.take (Nat.find h)
  else w

private lemma firstExit_spec {α : Type 0} (S : Descriptive.tree α) (k : ℕ) {w : List α}
    (hw : 2 * k + 2 ≤ w.length) (hwS : w ∉ S) :
    firstExit S k w <+: w ∧ 2 * k + 2 ≤ (firstExit S k w).length ∧ firstExit S k w ∉ S := by
  classical
  have hex : ∃ m : ℕ, 2 * k + 2 ≤ m ∧ m ≤ w.length ∧ w.take m ∉ S :=
    ⟨w.length, hw, le_rfl, by simpa using hwS⟩
  have hspec := Nat.find_spec hex
  have hfe : firstExit S k w = w.take (Nat.find hex) := by dsimp only [firstExit]; split_ifs; rfl
  rw [hfe]
  exact ⟨List.take_prefix _ _, by rw [List.length_take, Nat.min_eq_left hspec.2.1]; exact hspec.1,
    hspec.2.2⟩

private lemma firstExit_eq_of_prefix {α : Type 0} (S : Descriptive.tree α) (k : ℕ)
    {u w : List α} (huw : u <+: w) (hu : 2 * k + 2 ≤ u.length) (huS : u ∉ S) :
    firstExit S k u = firstExit S k w := by
  classical
  have hwS : w ∉ S := fun h ↦ huS (Tree.mem_of_prefix huw h)
  have hw : 2 * k + 2 ≤ w.length := hu.trans huw.length_le
  have hexu : ∃ m : ℕ, 2 * k + 2 ≤ m ∧ m ≤ u.length ∧ u.take m ∉ S :=
    ⟨u.length, hu, le_rfl, by simpa using huS⟩
  have hexw : ∃ m : ℕ, 2 * k + 2 ≤ m ∧ m ≤ w.length ∧ w.take m ∉ S :=
    ⟨w.length, hw, le_rfl, by simpa using hwS⟩
  have htake_eq : ∀ m ≤ u.length, u.take m = w.take m := fun m hm ↦ by
    obtain ⟨t, rfl⟩ := huw; rw [List.take_append_of_le_length hm]
  have hsu := Nat.find_spec hexu
  have hsw := Nat.find_spec hexw
  have hle1 : Nat.find hexw ≤ Nat.find hexu :=
    Nat.find_min' hexw ⟨hsu.1, hsu.2.1.trans huw.length_le, by
      rw [← htake_eq _ hsu.2.1]; exact hsu.2.2⟩
  have hle2 : Nat.find hexu ≤ Nat.find hexw :=
    Nat.find_min' hexu ⟨hsw.1, hle1.trans hsu.2.1, by
      rw [htake_eq _ (hle1.trans hsu.2.1)]; exact hsw.2.2⟩
  have heq : Nat.find hexu = Nat.find hexw := le_antisymm hle2 hle1
  have hfu : firstExit S k u = u.take (Nat.find hexu) := by dsimp only [firstExit]; split_ifs; rfl
  have hfw : firstExit S k w = w.take (Nat.find hexw) := by dsimp only [firstExit]; split_ifs; rfl
  rw [hfu, hfw, ← heq, htake_eq _ hsu.2.1]

private lemma firstExit_eq_self {α : Type 0} (S : Descriptive.tree α) (k : ℕ) {w : List α}
    (hw : 2 * k + 2 ≤ w.length) (hwS : w ∉ S)
    (hprev : w.length = 2 * k + 2 ∨ ∀ m < w.length, w.take m ∈ S) :
    firstExit S k w = w := by
  classical
  have hex : ∃ m : ℕ, 2 * k + 2 ≤ m ∧ m ≤ w.length ∧ w.take m ∉ S :=
    ⟨w.length, hw, le_rfl, by simpa using hwS⟩
  have hspec := Nat.find_spec hex
  have heq : Nat.find hex = w.length := by
    rcases hprev with hlen | hall
    · omega
    · rcases eq_or_lt_of_le hspec.2.1 with h | hlt
      · exact h
      · exact False.elim (hspec.2.2 (hall _ hlt))
  have hfe : firstExit S k w = w.take (Nat.find hex) := by dsimp only [firstExit]; split_ifs; rfl
  rw [hfe, heq, List.take_length]

private noncomputable def σMove1 {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) (p : List T.Alpha) :
    Option (T.Alpha × Descriptive.tree T.Alpha) :=
  by classical
  exact if h : p.length = 2 * k ∧ p.map .base ∈ σ.tree then
    match stratOneMove σ (p.map .base) with
    | .move1 a Q => some (a, Q)
    | _ => none
  else none

private lemma σMove1_spec {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {p : List T.Alpha} (hp : p.length = 2 * k)
    (hpσ : p.map .base ∈ σ.tree) :
    ∃ (a₀ : T.Alpha) (Q : Descriptive.tree T.Alpha),
      σMove1 σ p = some (a₀, Q) ∧
      p.map .base ++ [.move1 a₀ Q] ∈ σ.tree ∧
      IsQuasiOne T (p ++ [a₀]) Q := by
  have he : Even (p.map UnravelAlpha.base).length := ⟨k, by simp [hp]; omega⟩
  have hmem := stratOneMove_mem σ hpσ he
  obtain ⟨Q, hc_eq, hQ1⟩ := unravelTree_step1_spec hp (σ.sub hmem)
  refine ⟨unravelProj (stratOneMove σ (p.map .base)), Q, ?_, hc_eq ▸ hmem, hQ1⟩
  dsimp only [σMove1]
  split_ifs with h
  · rw [hc_eq]; rfl
  · exact absurd ⟨hp, hpσ⟩ h

private lemma σMove1_congr {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {σ₁ σ₂ : StrategyOne (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ σ₁.tree ↔ s ∈ σ₂.tree))
    (hm : 2 * k + 1 ≤ m) (p : List T.Alpha) : σMove1 σ₁ p = σMove1 σ₂ p := by
  by_cases hp : p.length = 2 * k
  · have h0 : p.map .base ∈ σ₁.tree ↔ p.map .base ∈ σ₂.tree :=
      hagree _ (by simp [hp]; omega)
    have h1 : ∀ c, p.map .base ++ [c] ∈ σ₁.tree ↔ p.map .base ++ [c] ∈ σ₂.tree :=
      fun c ↦ hagree _ (by simp [hp]; omega)
    by_cases hp1 : p.map .base ∈ σ₁.tree
    · have hp2 : p.map .base ∈ σ₂.tree := h0.mp hp1
      simp only [σMove1, hp, hp1, hp2, and_self, ↓reduceDIte]
      rw [stratOneMove_congr h0 h1]
    · have hp2 : p.map .base ∉ σ₂.tree := mt h0.mpr hp1
      simp only [σMove1, hp, hp1, hp2, and_false, ↓reduceDIte]
  · simp only [σMove1, hp, false_and, ↓reduceDIte]

private def stepOneOp {T : PrunedTree} (S Q : Descriptive.tree T.Alpha) (k : ℕ)
    (W : Set (List T.Alpha)) : Set (List T.Alpha) :=
  { w : List T.Alpha | w ∈ Q ∧ 2 * k + 2 ≤ w.length ∧
    (w ∉ S ∨
     (Even w.length ∧ ∃ a : T.Alpha, w ++ [a] ∈ Q ∧ w ++ [a] ∈ W) ∨
     (Odd w.length ∧ ∀ b : T.Alpha, w ++ [b] ∈ Q → w ++ [b] ∈ W)) }

private lemma stepOneOp_mono {T : PrunedTree} (S Q : Descriptive.tree T.Alpha) (k : ℕ) :
    Monotone (stepOneOp S Q k) := by
  intro W₁ W₂ hsub w ⟨hwQ, hlen, hdisj⟩
  refine ⟨hwQ, hlen, ?_⟩
  rcases hdisj with hS | ⟨he, a, haQ, haW⟩ | ⟨ho, hall⟩
  · exact Or.inl hS
  · exact Or.inr (Or.inl ⟨he, a, haQ, hsub haW⟩)
  · exact Or.inr (Or.inr ⟨ho, fun b hb ↦ hsub (hall b hb)⟩)

private def maxQuasiTwo {α : Type 0} (Q : Descriptive.tree α) (q : List α)
    (W : Set (List α)) : Descriptive.tree α where
  val := { w : List α | w ∈ Q ∧ (w <+: q ∨ (q <+: w ∧ ∀ v, q <+: v → v <+: w → v ∉ W)) }
  property := fun w a ⟨hwaQ, hcomp⟩ ↦ by
    refine ⟨Tree.mem_of_append hwaQ, ?_⟩
    rcases hcomp with hle | ⟨hqwa, havoid⟩
    · exact Or.inl ((List.prefix_append w [a]).trans hle)
    · rcases prefix_or_prefix_of_prefix_append (List.prefix_append w [a]) hqwa with hle | hge
      · exact Or.inl hle
      · exact Or.inr ⟨hge, fun v hqv hvw ↦ havoid v hqv (hvw.trans (List.prefix_append w [a]))⟩

private lemma maxQuasiTwo_spec {T : PrunedTree} {S Q : Descriptive.tree T.Alpha} {k : ℕ}
    {q : List T.Alpha} (hqQ : q ∈ Q) (hqlen : q.length = 2 * k + 2)
    (hqW : q ∉ lfp (stepOneOp S Q k)) :
    IsQuasiTwo Q q (maxQuasiTwo Q q (lfp (stepOneOp S Q k))) ∧
      maxQuasiTwo Q q (lfp (stepOneOp S Q k)) ≤ S := by
  let W₁ := lfp (stepOneOp S Q k)
  let Q' := maxQuasiTwo Q q W₁
  have hq_avoid : ∀ v, q <+: v → v <+: q → v ∉ W₁ := fun v h1 h2 ↦ by
    have : v = q := List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)
    rwa [this]
  have hQ2 : IsQuasiTwo Q q Q' := by
    refine ⟨fun _ h ↦ h.1, ⟨hqQ, Or.inl List.prefix_rfl⟩,
      fun _ h ↦ h.2.imp id And.left, ?_, ?_⟩
    · intro w ⟨hwQ, hcomp⟩ hqw he a haQ
      have havoid_w : ∀ v, q <+: v → v <+: w → v ∉ W₁ := by
        rcases hcomp with hle | ⟨_, hav⟩
        · exact fun v h1 h2 ↦ hq_avoid v h1 (h2.trans hle)
        · exact hav
      have hwaW : w ++ [a] ∉ W₁ := fun hmem ↦
        havoid_w w hqw List.prefix_rfl (apply_subset_lfp (stepOneOp S Q k)
          ⟨hwQ, by have := hqw.length_le; omega, Or.inr (Or.inl ⟨he, a, haQ, hmem⟩)⟩)
      refine ⟨haQ, Or.inr ⟨hqw.trans (List.prefix_append w [a]), fun v hqv hvwa ↦ ?_⟩⟩
      rcases eq_or_lt_of_le hvwa.length_le with heq | hlt
      · have hv_eq : v = w ++ [a] := List.IsPrefix.eq_of_length hvwa heq
        rwa [hv_eq]
      · have hvw : v <+: w := by
          rw [List.prefix_iff_eq_take] at hvwa ⊢
          simpa [List.take_append_of_le_length (show v.length ≤ w.length by simp at hlt; omega)]
            using hvwa
        exact havoid_w v hqv hvw
    · intro w ⟨hwQ, hcomp⟩ hqw ho
      have havoid_w : ∀ v, q <+: v → v <+: w → v ∉ W₁ := by
        rcases hcomp with hle | ⟨_, hav⟩
        · exact fun v h1 h2 ↦ hq_avoid v h1 (h2.trans hle)
        · exact hav
      have hnot_all : ¬ ∀ b : T.Alpha, w ++ [b] ∈ Q → w ++ [b] ∈ W₁ := fun hall ↦
        havoid_w w hqw List.prefix_rfl (apply_subset_lfp (stepOneOp S Q k)
          ⟨hwQ, by have := hqw.length_le; omega, Or.inr (Or.inr ⟨ho, hall⟩)⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨b, hbQ, hbW⟩
      refine ⟨b, hbQ, Or.inr ⟨hqw.trans (List.prefix_append w [b]), fun v hqv hvwb ↦ ?_⟩⟩
      rcases eq_or_lt_of_le hvwb.length_le with heq | hlt
      · have hv_eq : v = w ++ [b] := List.IsPrefix.eq_of_length hvwb heq
        rwa [hv_eq]
      · have hvw : v <+: w := by
          rw [List.prefix_iff_eq_take] at hvwb ⊢
          simpa [List.take_append_of_le_length (show v.length ≤ w.length by simp at hlt; omega)]
            using hvwb
        exact havoid_w v hqv hvw
  have hqS : q ∈ S := by
    by_contra hqnotS
    exact hqW (apply_subset_lfp (stepOneOp S Q k) ⟨hqQ, by omega, Or.inl hqnotS⟩)
  have hsubS : Q' ≤ S := by
    intro w ⟨hwQ, hcomp⟩
    rcases hcomp with hle | ⟨hqw, hav⟩
    · exact Tree.mem_of_prefix hle hqS
    · by_contra hwnotS
      exact hav w hqw List.prefix_rfl
        (apply_subset_lfp (stepOneOp S Q k) ⟨hwQ, by have := hqw.length_le; omega, Or.inl hwnotS⟩)
  exact ⟨hQ2, hsubS⟩

private lemma not_mem_W_of_maxQuasiTwo {α : Type 0} {Q : Descriptive.tree α} {q w : List α}
    {W : Set (List α)} (hqw : q <+: w) (hqW : q ∉ W) (hw : w ∈ maxQuasiTwo Q q W) :
    w ∉ W := by
  rcases hw.2 with hle | ⟨_, hav⟩
  · have : w = q := List.IsPrefix.eq_of_length hle (le_antisymm hle.length_le hqw.length_le)
    rwa [this]
  · exact hav w hqw List.prefix_rfl

private noncomputable def pushOneMove {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) (w : List T.Alpha) : T.Alpha :=
  by classical
  exact if hlt : w.length < 2 * k then
    unravelProj (stratOneMove σ (w.map .base))
  else if heq : w.length = 2 * k then
    match σMove1 σ w with
    | some (a₀, _) => a₀
    | none => defaultLetter T
  else if hge : 2 * k + 2 ≤ w.length then
    match σMove1 σ (w.take (2 * k)) with
    | none => defaultLetter T
    | some (a₀, Q) =>
      let a₁ := w[2 * k + 1]'(by omega)
      let q := w.take (2 * k + 2)
      let W₁ := lfp (stepOneOp S Q k)
      if w ∉ S then
        unravelProj (stratOneMove σ (liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k w)) w))
      else if q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁ then
        unravelProj
          (stratOneMove σ (liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) w))
      else if hex : ∃ a : T.Alpha, w ++ [a] ∈ Q ∧ w ++ [a] ∈ W₁ ∧
          lfpRank (stepOneOp S Q k) (w ++ [a]) < lfpRank (stepOneOp S Q k) w then
        hex.choose
      else defaultLetter T
  else defaultLetter T

private lemma pushOneMove_congr {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {σ₁ σ₂ : StrategyOne (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ σ₁.tree ↔ s ∈ σ₂.tree))
    {w : List T.Alpha} (hwm : w.length + 1 ≤ m) :
    pushOneMove σ₁ w = pushOneMove σ₂ w := by
  by_cases hlt : w.length < 2 * k
  · simp only [pushOneMove, hlt, ↓reduceDIte]
    congr 1
    exact stratOneMove_congr (hagree _ (by simp; omega)) (fun _ ↦ hagree _ (by simp; omega))
  · by_cases heq : w.length = 2 * k
    · simp only [pushOneMove, heq, lt_self_iff_false, ↓reduceDIte]
      rw [σMove1_congr hagree (by omega) w]
    · by_cases hge : 2 * k + 2 ≤ w.length
      · simp only [pushOneMove, hlt, heq, hge, ↓reduceDIte]
        rw [σMove1_congr hagree (by omega) (w.take (2 * k))]
        cases σMove1 σ₂ (w.take (2 * k)) with
        | none => rfl
        | some p =>
          rcases p with ⟨a₀, Q⟩
          dsimp only
          by_cases hwS : w ∉ S
          · simp only [hwS, not_false_eq_true, ↓reduceIte]
            congr 1
            exact stratOneMove_congr (hagree _ (by simp [length_liftWord]; omega))
              (fun _ ↦ hagree _ (by simp [length_liftWord]; omega))
          · push Not at hwS
            by_cases hwB : w.take (2 * k + 2) ∉ lfp (stepOneOp S Q k) ∧
                w ∈ maxQuasiTwo Q (w.take (2 * k + 2)) (lfp (stepOneOp S Q k))
            · simp only [hwS, not_true_eq_false, hwB, not_false_eq_true, and_self, ↓reduceIte]
              congr 1
              exact stratOneMove_congr (hagree _ (by simp [length_liftWord]; omega))
                (fun _ ↦ hagree _ (by simp [length_liftWord]; omega))
            · simp only [hwS, not_true_eq_false, hwB, ↓reduceIte]
      · simp only [pushOneMove, hlt, heq, hge, ↓reduceDIte]

private def PushOneInv {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) (w : List T.Alpha) : Prop :=
  w ∈ T.tree ∧
  (w.length ≤ 2 * k → w.map .base ∈ σ.tree) ∧
  (∀ hge1 : 2 * k + 1 ≤ w.length,
    let p := w.take (2 * k)
    p.map .base ∈ σ.tree ∧
    ∃ (a₀ : T.Alpha) (Q : Descriptive.tree T.Alpha),
      σMove1 σ p = some (a₀, Q) ∧
      p.map .base ++ [.move1 a₀ Q] ∈ σ.tree ∧
      IsQuasiOne T (p ++ [a₀]) Q ∧
      w[2 * k]'(by omega) = a₀ ∧
      w ∈ Q ∧
      (∀ hge2 : 2 * k + 2 ≤ w.length,
        let a₁ := w[2 * k + 1]'(by omega)
        let q := w.take (2 * k + 2)
        let W₁ := lfp (stepOneOp S Q k)
        (w ∉ S → liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k w)) w ∈ σ.tree) ∧
        (w ∈ S → q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁ →
          liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) w ∈ σ.tree) ∧
        (w ∈ S → ¬ (q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁) → w ∈ W₁)))

private lemma pushOneInv_even_step {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {w : List T.Alpha}
    (hinv : PushOneInv σ w) (he : Even w.length) :
    PushOneInv σ (w ++ [pushOneMove σ w]) := by
  let a := pushOneMove σ w
  change PushOneInv σ (w ++ [a])
  rcases lt_trichotomy w.length (2 * k) with hlt | heq | hgt
  · have ha : a = unravelProj (stratOneMove σ (w.map .base)) := by
      simp only [a, pushOneMove, hlt, ↓reduceDIte]
    have hwσ : w.map .base ∈ σ.tree := hinv.2.1 hlt.le
    have hc := stratOneMove_mem σ hwσ (by simpa using he)
    have hle' : (w.map UnravelAlpha.base ++ [stratOneMove σ (w.map UnravelAlpha.base)]).length ≤
        2 * k := by simp; omega
    obtain ⟨htT, hseq⟩ := (unravelNode_le_iff hle').mp (σ.sub hc)
    have hmap : (w.map UnravelAlpha.base ++ [stratOneMove σ (w.map UnravelAlpha.base)]).map
        unravelProj = w ++ [a] := by
      simp [ha, List.map_map, Function.comp_def]
    have hwa_base : (w ++ [a]).map .base ∈ σ.tree := by
      rw [← hmap, ← hseq]; exact hc
    exact ⟨hmap ▸ htT, fun _ ↦ hwa_base, fun h ↦ absurd h (by simp; omega)⟩
  · have hwσ : w.map .base ∈ σ.tree := hinv.2.1 heq.le
    obtain ⟨a₀, Q, hm1, h1σ, hQ1⟩ := σMove1_spec σ heq hwσ
    have ha : a = a₀ := by
      simp only [a, pushOneMove, heq, lt_self_iff_false, ↓reduceDIte]
      rw [hm1]
    have htake : (w ++ [a]).take (2 * k) = w := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    refine ⟨ha ▸ hQ1.1 hQ1.2.1, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
    rw [htake]
    refine ⟨hwσ, a₀, Q, hm1, h1σ, hQ1, ?_, ha ▸ hQ1.2.1, fun h ↦ absurd h (by simp; omega)⟩
    rw [List.getElem_append_right (by omega)]; simp [heq, ha]
  · have hge2 : 2 * k + 2 ≤ w.length := by rcases he with ⟨r, hr⟩; omega
    obtain ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hw2k, hwQ, hbody⟩ := hinv.2.2 (by omega)
    let p := w.take (2 * k)
    have hp : p.length = 2 * k := by simp [p]; omega
    let a₁ := w[2 * k + 1]'(by omega)
    let q := w.take (2 * k + 2)
    let W₁ := lfp (stepOneOp S Q k)
    have hq_eq : q = p ++ [a₀, a₁] := by
      rw [show q = (w.take (2 * k + 1)) ++ [a₁] from
        List.take_succ_eq_append_getElem (by omega),
        show w.take (2 * k + 1) = p ++ [a₀] from by
          rw [← hw2k]; exact List.take_succ_eq_append_getElem (by omega)]
      simp [List.append_assoc]
    have hpw : p ++ [a₀, a₁] <+: w := hq_eq ▸ List.take_prefix _ _
    have hpwa : p ++ [a₀, a₁] <+: w ++ [a] := hpw.trans (List.prefix_append _ _)
    have htake_p : (w ++ [a]).take (2 * k) = p := by
      simp only [p]; rw [List.take_append_of_le_length (by omega)]
    have htake_q : (w ++ [a]).take (2 * k + 2) = q := by
      simp only [q]; rw [List.take_append_of_le_length (by omega)]
    have hwa2k : (w ++ [a])[2 * k]'(by simp; omega) = a₀ := by
      rw [List.getElem_append_left (by omega)]; exact hw2k
    have hwa2k1 : (w ++ [a])[2 * k + 1]'(by simp; omega) = a₁ := by
      rw [List.getElem_append_left (by omega)]
    obtain ⟨hA, hB, hC⟩ := hbody hge2
    by_cases hwS : w ∉ S
    · have ha : a = unravelProj
          (stratOneMove σ (liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k w)) w)) := by
        simp only [a, pushOneMove, show ¬ w.length < 2 * k by omega,
          show ¬ w.length = 2 * k by omega, hge2, ↓reduceDIte]
        rw [hm1]; simp only [hwS, not_false_eq_true, ↓reduceIte]; rfl
      have hsσ := hA hwS
      have hc := stratOneMove_mem σ hsσ (by simpa [length_liftWord] using he)
      obtain ⟨hceq, hwaQ, _⟩ := unravelTree_liftA_append hp hpw (σ.sub hc)
      have hwaS : w ++ [a] ∉ S := fun h ↦ hwS (Tree.mem_of_append h)
      have hfe_eq : firstExit S k (w ++ [a]) = firstExit S k w :=
        (firstExit_eq_of_prefix S k (List.prefix_append w [a]) hge2 hwS).symm
      have hlift : liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k (w ++ [a]))) (w ++ [a]) ∈
          σ.tree := by
        rw [hfe_eq, liftWord_append k _ _ hge2, ha, ← hceq]; exact hc
      refine ⟨hQ1.1 (ha ▸ hwaQ), fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
      rw [htake_p]
      refine ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hwa2k, ha ▸ hwaQ, fun _ ↦ ?_⟩
      simp only [hwa2k1, htake_q]
      exact ⟨fun _ ↦ hlift, fun h ↦ absurd h hwaS, fun h ↦ absurd h hwaS⟩
    · push Not at hwS
      by_cases hwB : q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁
      · have hwB' : w.take (2 * k + 2) ∉ lfp (stepOneOp S Q k) ∧
            w ∈ maxQuasiTwo Q (w.take (2 * k + 2)) (lfp (stepOneOp S Q k)) := hwB
        have ha : a = unravelProj
            (stratOneMove σ (liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) w)) := by
          simp only [a, pushOneMove, show ¬ w.length < 2 * k by omega,
            show ¬ w.length = 2 * k by omega, hge2, ↓reduceDIte]
          rw [hm1]
          simp only [hwS, not_true_eq_false, hwB', not_false_eq_true, and_self, ↓reduceIte]; rfl
        have hsσ := hB hwS hwB
        have hc := stratOneMove_mem σ hsσ (by simpa [length_liftWord] using he)
        obtain ⟨hceq, hwaQ'⟩ := unravelTree_liftB_append hp hpw (σ.sub hc)
        have hwaQ'a : w ++ [a] ∈ maxQuasiTwo Q q W₁ := ha ▸ hwaQ'
        have hspec := maxQuasiTwo_spec (Tree.mem_of_prefix (List.take_prefix _ _) hwQ)
          (by simp; omega) hwB.1
        have hwaS : w ++ [a] ∈ S := hspec.2 hwaQ'a
        have hlift : liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) (w ++ [a]) ∈
            σ.tree := by
          rw [liftWord_append k _ _ hge2, ha, ← hceq]; exact hc
        refine ⟨hQ1.1 hwaQ'a.1, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
        rw [htake_p]
        refine ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hwa2k, hwaQ'a.1, fun _ ↦ ?_⟩
        simp only [hwa2k1, htake_q]
        exact ⟨fun h ↦ absurd hwaS h, fun _ _ ↦ hlift, fun _ hnot ↦ absurd ⟨hwB.1, hwaQ'a⟩ hnot⟩
      · have hwW : w ∈ W₁ := hC hwS hwB
        have hstep := lfpRank_step (stepOneOp_mono S Q k) hwW
        have hex : ∃ a' : T.Alpha, w ++ [a'] ∈ Q ∧ w ++ [a'] ∈ W₁ ∧
            lfpRank (stepOneOp S Q k) (w ++ [a']) < lfpRank (stepOneOp S Q k) w := by
          rcases hstep.2.2 with hnotS | ⟨_, a', ha'Q, ha'W, ha'lt⟩ | ⟨ho, _⟩
          · exact absurd hwS hnotS
          · exact ⟨a', ha'Q, ha'W, ha'lt⟩
          · exact absurd ho (Nat.not_odd_iff_even.mpr he)
        have hwB' : ¬ (w.take (2 * k + 2) ∉ lfp (stepOneOp S Q k) ∧
            w ∈ maxQuasiTwo Q (w.take (2 * k + 2)) (lfp (stepOneOp S Q k))) := hwB
        have ha : a = hex.choose := by
          simp only [a, pushOneMove, show ¬ w.length < 2 * k by omega,
            show ¬ w.length = 2 * k by omega, hge2, ↓reduceDIte]
          rw [hm1]; simp only [hwS, not_true_eq_false, hwB', ↓reduceIte]
          split_ifs with h
          · rfl
          · exact absurd hex h
        obtain ⟨hwaQ, hwaW, _⟩ := ha ▸ hex.choose_spec
        refine ⟨hQ1.1 hwaQ, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
        rw [htake_p]
        refine ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hwa2k, hwaQ, fun _ ↦ ?_⟩
        simp only [hwa2k1, htake_q]
        refine ⟨fun hwaS ↦ ?_, fun _ hB' ↦ ?_, fun _ _ ↦ hwaW⟩
        · have hfe : firstExit S k (w ++ [a]) = w ++ [a] :=
            firstExit_eq_self S k (by simp; omega) hwaS (Or.inr fun m hm ↦ by
              have hm' : m ≤ w.length := by simp at hm; omega
              rw [List.take_append_of_le_length hm']
              exact Tree.mem_of_prefix (List.take_prefix _ _) hwS)
          rw [hfe]
          exact liftWord_A_prefix_mem_one σ hp hQ1 h1σ hwaQ hpwa hwaS
        · exact absurd hwaW (not_mem_W_of_maxQuasiTwo (hq_eq ▸ hpwa) hB'.1 hB'.2)

private lemma pushOneInv_odd_step {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {w : List T.Alpha}
    (hinv : PushOneInv σ w) (ho : Odd w.length) {b : T.Alpha} (hwbT : w ++ [b] ∈ T.tree) :
    PushOneInv σ (w ++ [b]) := by
  rcases lt_or_ge w.length (2 * k) with hlt | hge
  · have hle' : (w ++ [b]).length ≤ 2 * k := by simp; omega
    have hwσ : w.map .base ∈ σ.tree := hinv.2.1 hlt.le
    have hmemT : w.map .base ++ [.base b] ∈ (unravelTree T S k).tree :=
      (unravelNode_le_iff (by simp; omega)).mpr
        ⟨by simpa [List.map_map, Function.comp_def] using hwbT,
         by simp [List.map_map, Function.comp_def]⟩
    have hwbσ : (w ++ [b]).map .base ∈ σ.tree := by
      simpa using σ.odd_all hwσ (by simpa using ho) (.base b) hmemT
    exact ⟨hwbT, fun _ ↦ hwbσ, fun h ↦ absurd h (by simp; omega)⟩
  · have hge1 : 2 * k + 1 ≤ w.length := by rcases ho with ⟨r, hr⟩; omega
    obtain ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hw2k, hwQ, hbody⟩ := hinv.2.2 hge1
    let p := w.take (2 * k)
    have hp : p.length = 2 * k := by simp [p]; omega
    have hrw : p ++ [a₀] <+: w := by
      have hr_eq : w.take (2 * k + 1) = p ++ [a₀] := by
        rw [← hw2k]; exact List.take_succ_eq_append_getElem (by omega)
      rw [← hr_eq]; exact List.take_prefix _ _
    have hwbQ : w ++ [b] ∈ Q := hQ1.2.2.2.2 w hwQ hrw ho b hwbT
    have htake_p : (w ++ [b]).take (2 * k) = p := by
      simp only [p]; rw [List.take_append_of_le_length (by omega)]
    have hwb2k : (w ++ [b])[2 * k]'(by simp; omega) = a₀ := by
      rw [List.getElem_append_left (by omega)]; exact hw2k
    rcases eq_or_lt_of_le hge1 with heq1 | hgt1
    · have hw_eq : w = p ++ [a₀] := by
        have := List.take_of_length_le (show w.length ≤ 2 * k + 1 by omega)
        rw [← this, ← hw2k, List.take_succ_eq_append_getElem (by omega)]
      have htake_q : (w ++ [b]).take (2 * k + 2) = w ++ [b] :=
        List.take_of_length_le (by simp; omega)
      have hwb_eq : w ++ [b] = p ++ [a₀, b] := by rw [hw_eq]; simp [List.append_assoc]
      have hwb2k1 : (w ++ [b])[2 * k + 1]'(by simp; omega) = b := by
        rw [List.getElem_append_right (by omega)]; simp [← heq1]
      refine ⟨hwbT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
      rw [htake_p]
      refine ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hwb2k, hwbQ, fun _ ↦ ?_⟩
      simp only [hwb2k1, htake_q]
      refine ⟨fun hwbS ↦ ?_, fun _ hB' ↦ ?_, fun _ hnot ↦ ?_⟩
      · have hfe : firstExit S k (w ++ [b]) = w ++ [b] :=
          firstExit_eq_self S k (by simp; omega) hwbS (Or.inl (by simp; omega))
        rw [hfe]
        exact liftWord_A_prefix_mem_one σ hp hQ1 h1σ hwbQ (hwb_eq ▸ List.prefix_rfl) hwbS
      · have hspec := maxQuasiTwo_spec hwbQ (by simp; omega) hB'.1
        have hmemT : p.map .base ++ [.move1 a₀ Q] ++ [.move2B b (maxQuasiTwo Q (w ++ [b])
            (lfp (stepOneOp S Q k)))] ∈ (unravelTree T S k).tree := by
          rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]
          rw [← liftWord_eq_prefix_two hp, ← hwb_eq]
          exact liftWord_B_mem hp hQ1 (hwb_eq ▸ hspec.1) hspec.2 (hwb_eq ▸ List.prefix_rfl) hB'.2
        have hodd1 : Odd (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Q]).length :=
          ⟨k, by simp [hp]⟩
        rw [hwb_eq, liftWord_eq_prefix_two hp]
        have hres := σ.odd_all h1σ hodd1 _ hmemT
        rw [List.append_assoc, List.singleton_append, hwb_eq] at hres
        exact hres
      · by_contra hnotW
        exact hnot ⟨hnotW, ⟨hwbQ, Or.inl List.prefix_rfl⟩⟩
    · have hge2 : 2 * k + 2 ≤ w.length := by omega
      let a₁ := w[2 * k + 1]'(by omega)
      let q := w.take (2 * k + 2)
      let W₁ := lfp (stepOneOp S Q k)
      have hq_eq : q = p ++ [a₀, a₁] := by
        rw [show q = (w.take (2 * k + 1)) ++ [a₁] from
          List.take_succ_eq_append_getElem (by omega),
          show w.take (2 * k + 1) = p ++ [a₀] from by
            rw [← hw2k]; exact List.take_succ_eq_append_getElem (by omega)]
        simp [List.append_assoc]
      have hpw : p ++ [a₀, a₁] <+: w := hq_eq ▸ List.take_prefix _ _
      have hpwb : p ++ [a₀, a₁] <+: w ++ [b] := hpw.trans (List.prefix_append _ _)
      have htake_q : (w ++ [b]).take (2 * k + 2) = q := by
        simp only [q]; rw [List.take_append_of_le_length (by omega)]
      have hwb2k1 : (w ++ [b])[2 * k + 1]'(by simp; omega) = a₁ := by
        rw [List.getElem_append_left (by omega)]
      obtain ⟨hA, hB, hC⟩ := hbody hge2
      refine ⟨hwbT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩
      rw [htake_p]
      refine ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, hwb2k, hwbQ, fun _ ↦ ?_⟩
      simp only [hwb2k1, htake_q]
      by_cases hwS : w ∉ S
      · have hwbS : w ++ [b] ∉ S := fun h ↦ hwS (Tree.mem_of_append h)
        have hfe_eq : firstExit S k (w ++ [b]) = firstExit S k w :=
          (firstExit_eq_of_prefix S k (List.prefix_append w [b]) hge2 hwS).symm
        obtain ⟨hfe_pre, hfe_len, hfe_notS⟩ := firstExit_spec S k hge2 hwS
        have hfe_pw : p ++ [a₀, a₁] <+: firstExit S k w := by
          have hq_len : q.length = 2 * k + 2 := by simp [q]; omega
          rw [← hq_eq, List.prefix_iff_eq_take]
          have h1 := List.prefix_iff_eq_take.mp hfe_pre
          rw [h1, List.take_take, hq_len, Nat.min_eq_left hfe_len]
        have hmemT : liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k w)) w ++ [.base b] ∈
            (unravelTree T S k).tree := by
          rw [← liftWord_append k _ _ hge2]
          exact liftWord_A_mem hp hQ1 (Tree.mem_of_prefix hfe_pre hwQ) hfe_pw hfe_notS hpwb hwbQ
            (Or.inr (hfe_pre.trans (List.prefix_append w [b])))
        have hlift : liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k (w ++ [b]))) (w ++ [b]) ∈
            σ.tree := by
          rw [hfe_eq, liftWord_append k _ _ hge2]
          exact σ.odd_all (hA hwS) (by simpa [length_liftWord] using ho) (.base b) hmemT
        exact ⟨fun _ ↦ hlift, fun h ↦ absurd h hwbS, fun h ↦ absurd h hwbS⟩
      · push Not at hwS
        refine ⟨fun hwbS ↦ ?_, fun _ hB' ↦ ?_, fun hwbS hnotB' ↦ ?_⟩
        · have hfe : firstExit S k (w ++ [b]) = w ++ [b] :=
            firstExit_eq_self S k (by simp; omega) hwbS (Or.inr fun m hm ↦ by
              have hm' : m ≤ w.length := by simp at hm; omega
              rw [List.take_append_of_le_length hm']
              exact Tree.mem_of_prefix (List.take_prefix _ _) hwS)
          rw [hfe]
          exact liftWord_A_prefix_mem_one σ hp hQ1 h1σ hwbQ hpwb hwbS
        · have hwB : q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁ :=
            ⟨hB'.1, Tree.mem_of_append hB'.2⟩
          have hspec := maxQuasiTwo_spec (Tree.mem_of_prefix (List.take_prefix _ _) hwQ)
            (by simp; omega) hB'.1
          have hmemT : liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) w ++ [.base b] ∈
              (unravelTree T S k).tree := by
            rw [← liftWord_append k _ _ hge2]
            exact liftWord_B_mem hp hQ1 (hq_eq ▸ hspec.1) hspec.2 hpwb hB'.2
          rw [liftWord_append k _ _ hge2]
          exact σ.odd_all (hB hwS hwB) (by simpa [length_liftWord] using ho) (.base b) hmemT
        · by_cases hwB : q ∉ W₁ ∧ w ∈ maxQuasiTwo Q q W₁
          · by_contra hnotW
            refine hnotB' ⟨hwB.1, hwbQ, Or.inr ⟨hq_eq ▸ hpwb, fun v hqv hvwb ↦ ?_⟩⟩
            rcases eq_or_lt_of_le hvwb.length_le with heq | hlt
            · rwa [List.IsPrefix.eq_of_length hvwb heq]
            · have hvw : v <+: w := by
                rw [List.prefix_iff_eq_take] at hvwb ⊢
                simpa [List.take_append_of_le_length (show v.length ≤ w.length by
                  simp at hlt; omega)] using hvwb
              rcases hwB.2.2 with hle | ⟨_, hav⟩
              · have hveq : v = q := List.IsPrefix.eq_of_length (hvw.trans hle)
                  (le_antisymm (hvw.trans hle).length_le hqv.length_le)
                rw [hveq]; exact hwB.1
              · exact hav v hqv hvw
          · have hwW : w ∈ W₁ := hC hwS hwB
            have hstep := lfpRank_step (stepOneOp_mono S Q k) hwW
            rcases hstep.2.2 with hnotS | ⟨he, _⟩ | ⟨_, hall⟩
            · exact absurd hwS hnotS
            · exact absurd ho (Nat.not_odd_iff_even.mpr he)
            · exact (hall b hwbQ).1

private def pushOneMem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) : Set (List T.Alpha) :=
  { t : List T.Alpha | t ∈ T.tree ∧
      ∀ j : ℕ, (hj : 2 * j < t.length) → t[2 * j] = pushOneMove σ (t.take (2 * j)) }

private lemma pushOneInv_of_mem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {w : List T.Alpha} (hw : w ∈ pushOneMem σ) :
    PushOneInv σ w := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨T.nonempty, fun _ ↦ σ.nonempty, fun h ↦ absurd h (by simp)⟩
  | append_singleton u x ih =>
    have hu : u ∈ pushOneMem σ := by
      refine ⟨Tree.mem_of_append hw.1, fun j hj ↦ ?_⟩
      have h1 := hw.2 j (by simp; omega)
      rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
      exact h1
    have hinv_u := ih hu
    rcases Nat.even_or_odd u.length with he | ho
    · rcases he with ⟨j, hj⟩
      have hlen : u.length = 2 * j := by omega
      have hx : x = pushOneMove σ u := by
        have h1 := hw.2 j (by simp [hlen])
        rw [List.getElem_append_right (by omega), List.getElem_singleton,
          ← hlen, List.take_left] at h1
        exact h1
      rw [hx]
      exact pushOneInv_even_step σ hinv_u ⟨j, hj⟩
    · exact pushOneInv_odd_step σ hinv_u ho hw.1

/-- Pushforward of a Player I strategy `σ` on `unravelTree T S k` to `T`. -/
noncomputable def unravelPushOne {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) : StrategyOne T where
  tree := ⟨pushOneMem σ, fun u a ⟨huaT, hstep⟩ ↦ ⟨Tree.mem_of_append huaT, fun j hj ↦ by
    have h1 := hstep j (by simp; omega)
    rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
    exact h1⟩⟩
  sub := fun _ h ↦ h.1
  nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
  even_unique := fun u hu he ↦ by
    have hinv := pushOneInv_even_step σ (pushOneInv_of_mem σ hu) he
    refine ⟨pushOneMove σ u, ⟨hinv.1, fun j hj ↦ ?_⟩, fun a ha ↦ ?_⟩
    · rcases lt_or_eq_of_le (show 2 * j ≤ u.length by simp at hj; omega) with hlt | heq
      · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
        exact hu.2 j hlt
      · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]
    · rcases he with ⟨j, hj⟩
      have hlen : u.length = 2 * j := by omega
      have h1 := ha.2 j (by simp [hlen])
      rw [List.getElem_append_right (by omega), List.getElem_singleton,
        ← hlen, List.take_left] at h1
      exact h1
  odd_all := fun u hu ho b hubT ↦ ⟨hubT, fun j hj ↦ by
    rcases ho with ⟨r, hr⟩
    have hlt : 2 * j < u.length := by simp at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hu.2 j hlt⟩

/-- Every play `x` consistent with the pushed-forward Player I strategy `unravelPushOne σ` lifts
to a play `y` consistent with `σ` projecting to `x` via `unravelProj`. -/
lemma unravelPushOne_lift {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {x : ℕ → T.Alpha}
    (hx : x ∈ PaperLib.SetTheory.Descriptive.body (unravelPushOne σ).tree) :
    ∃ y ∈ PaperLib.SetTheory.Descriptive.body σ.tree, unravelProj ∘ y = x := by
  have hinv (n : ℕ) : PushOneInv σ (seqPrefix x n) := pushOneInv_of_mem σ (hx n)
  let p := seqPrefix x (2 * k)
  have hp : p.length = 2 * k := length_seqPrefix x (2 * k)
  have hp_eq (n : ℕ) (hn : 2 * k ≤ n) : (seqPrefix x n).take (2 * k) = p := by
    rw [take_seqPrefix, Nat.min_eq_left hn]
  obtain ⟨hpσ, a₀, Q, hm1, h1σ, hQ1, h2k_val, _, _⟩ := (hinv (2 * k + 1)).2.2 (by simp)
  rw [hp_eq (2 * k + 1) (by omega)] at hpσ hm1 h1σ hQ1
  have hx2k : x (2 * k) = a₀ := by
    have h1 := h2k_val; simpa [getElem_seqPrefix] using h1
  let a₁ := x (2 * k + 1)
  let q := seqPrefix x (2 * k + 2)
  let W₁ := lfp (stepOneOp S Q k)
  have hinv_body (n : ℕ) (hn : 2 * k + 2 ≤ n) :
      (seqPrefix x n ∉ S →
        liftWord k (.move1 a₀ Q) (.move2A a₁ (firstExit S k (seqPrefix x n)))
          (seqPrefix x n) ∈ σ.tree) ∧
      (seqPrefix x n ∈ S → q ∉ W₁ ∧ seqPrefix x n ∈ maxQuasiTwo Q q W₁ →
        liftWord k (.move1 a₀ Q) (.move2B a₁ (maxQuasiTwo Q q W₁)) (seqPrefix x n) ∈ σ.tree) ∧
      (seqPrefix x n ∈ S → ¬ (q ∉ W₁ ∧ seqPrefix x n ∈ maxQuasiTwo Q q W₁) →
        seqPrefix x n ∈ W₁) ∧
      seqPrefix x n ∈ Q := by
    obtain ⟨_, a₀', Q', hm1', _, _, _, hnQ, hbody⟩ := (hinv n).2.2 (by simp; omega)
    rw [hp_eq n (by omega)] at hm1'
    have hpair : a₀' = a₀ ∧ Q' = Q := by
      have := hm1'.symm.trans hm1; exact Prod.mk.inj (Option.some.inj this)
    rcases hpair with ⟨rfl, rfl⟩
    obtain ⟨hA, hB, hC⟩ := hbody (by simp; omega)
    have hq_take : (seqPrefix x n).take (2 * k + 2) = q := by
      rw [take_seqPrefix, Nat.min_eq_left hn]
    have ha1_eq : (seqPrefix x n)[2 * k + 1]'(by simp; omega) = a₁ := by simp [a₁]
    rw [ha1_eq] at hA hB
    rw [hq_take] at hB hC
    exact ⟨hA, hB, hC, hnQ⟩
  by_cases hex : ∃ n : ℕ, 2 * k + 2 ≤ n ∧ seqPrefix x n ∉ S
  · rcases hex with ⟨n₀, hn₀, hn₀S⟩
    let u₀ := firstExit S k (seqPrefix x n₀)
    let y : ℕ → UnravelAlpha T := fun i ↦
      if i = 2 * k then .move1 a₀ Q else if i = 2 * k + 1 then .move2A a₁ u₀ else .base (x i)
    refine ⟨y, fun n ↦ ?_, funext fun i ↦ ?_⟩
    · let N := max n n₀
      have hN_ge : 2 * k + 2 ≤ N := le_trans hn₀ (le_max_right n n₀)
      have hNS : seqPrefix x N ∉ S := fun h ↦
        hn₀S (Tree.mem_of_prefix (seqPrefix_prefix_of_le x (le_max_right n n₀)) h)
      have hfe_eq : firstExit S k (seqPrefix x N) = u₀ :=
        (firstExit_eq_of_prefix S k (seqPrefix_prefix_of_le x (le_max_right n n₀))
          (by simpa using hn₀) hn₀S).symm
      have hNσ : seqPrefix y N ∈ σ.tree := by
        rw [liftWord_seqPrefix, ← hfe_eq]
        exact (hinv_body N hN_ge).1 hNS
      exact Tree.mem_of_prefix (seqPrefix_prefix_of_le y (le_max_left n n₀)) hNσ
    · dsimp only [Function.comp_apply, y]
      split_ifs with h1 h2
      · rw [h1, hx2k]; rfl
      · rw [h2]; rfl
      · rfl
  · push Not at hex
    have hallB : ∀ n : ℕ, 2 * k + 2 ≤ n → q ∉ W₁ ∧ seqPrefix x n ∈ maxQuasiTwo Q q W₁ := by
      by_contra hnot
      push Not at hnot
      let R : Set Ordinal.{0} :=
        { α : Ordinal.{0} | ∃ n : ℕ, 2 * k + 2 ≤ n ∧ seqPrefix x n ∈ W₁ ∧
            lfpRank (stepOneOp S Q k) (seqPrefix x n) = α }
      have hRne : R.Nonempty := by
        rcases hnot with ⟨n, hn, hnotB⟩
        exact ⟨_, n, hn, (hinv_body n hn).2.2.1 (hex n hn) (fun ⟨h1, h2⟩ ↦ hnotB h1 h2), rfl⟩
      obtain ⟨n, hn, hnW, hrank⟩ := csInf_mem hRne
      have hnS : seqPrefix x n ∈ S := hex n hn
      have hn1_mem : seqPrefix x (n + 1) ∈ W₁ ∧
          lfpRank (stepOneOp S Q k) (seqPrefix x (n + 1)) <
            lfpRank (stepOneOp S Q k) (seqPrefix x n) := by
        rw [seqPrefix_succ]
        rcases Nat.even_or_odd n with he | ho
        · rcases he with ⟨j, hj⟩
          have hnj : n = 2 * j := by omega
          have hx_move : x n = pushOneMove σ (seqPrefix x n) := by
            have h1 := (hx (n + 1)).2 j (by simp; omega)
            rw [getElem_seqPrefix, take_seqPrefix, Nat.min_eq_left (by omega)] at h1
            simpa [← hnj] using h1
          have hnotB : ¬ (q ∉ W₁ ∧ seqPrefix x n ∈ maxQuasiTwo Q q W₁) := fun hB ↦
            not_mem_W_of_maxQuasiTwo (seqPrefix_prefix_of_le x hn) hB.1 hB.2 hnW
          have hstep := lfpRank_step (stepOneOp_mono S Q k) hnW
          have hex_a : ∃ a' : T.Alpha, seqPrefix x n ++ [a'] ∈ Q ∧ seqPrefix x n ++ [a'] ∈ W₁ ∧
              lfpRank (stepOneOp S Q k) (seqPrefix x n ++ [a']) <
                lfpRank (stepOneOp S Q k) (seqPrefix x n) := by
            rcases hstep.2.2 with hns | ⟨_, a', ha'Q, ha'W, ha'lt⟩ | ⟨ho', _⟩
            · exact absurd hnS hns
            · exact ⟨a', ha'Q, ha'W, ha'lt⟩
            · exact absurd ho' (Nat.not_odd_iff_even.mpr ⟨j, by simpa using hj⟩)
          have hxn_eq : x n = hex_a.choose := by
            rw [hx_move]
            have hq_take : (seqPrefix x n).take (2 * k + 2) = q := by
              rw [take_seqPrefix, Nat.min_eq_left hn]
            have hnotB' : ¬ ((seqPrefix x n).take (2 * k + 2) ∉ lfp (stepOneOp S Q k) ∧
                seqPrefix x n ∈ maxQuasiTwo Q ((seqPrefix x n).take (2 * k + 2))
                  (lfp (stepOneOp S Q k))) := by
              rwa [hq_take]
            simp only [pushOneMove, show ¬ (seqPrefix x n).length < 2 * k by simp; omega,
              show ¬ (seqPrefix x n).length = 2 * k by simp; omega,
              show 2 * k + 2 ≤ (seqPrefix x n).length by simp; omega, ↓reduceDIte,
              hp_eq n (by omega), hm1, hnS, not_true_eq_false, hnotB', ↓reduceIte]
            split_ifs with h
            · rfl
            · exact absurd hex_a h
          rw [hxn_eq]
          exact ⟨hex_a.choose_spec.2.1, hex_a.choose_spec.2.2⟩
        · have hstep := lfpRank_step (stepOneOp_mono S Q k) hnW
          rcases hstep.2.2 with hns | ⟨he', _⟩ | ⟨_, hall⟩
          · exact absurd hnS hns
          · exact absurd (by simpa using ho) (Nat.not_odd_iff_even.mpr he')
          · exact hall (x n) (by simpa [seqPrefix_succ] using (hinv_body (n + 1) (by omega)).2.2.2)
      exact not_le_of_gt (hrank ▸ hn1_mem.2) (csInf_le' (s := R) ⟨n + 1, by omega, hn1_mem.1, rfl⟩)
    let Q' := maxQuasiTwo Q q W₁
    let y : ℕ → UnravelAlpha T := fun i ↦
      if i = 2 * k then .move1 a₀ Q else if i = 2 * k + 1 then .move2B a₁ Q' else .base (x i)
    refine ⟨y, fun n ↦ ?_, funext fun i ↦ ?_⟩
    · let N := max n (2 * k + 2)
      have hN_ge : 2 * k + 2 ≤ N := le_max_right n (2 * k + 2)
      have hNσ : seqPrefix y N ∈ σ.tree := by
        rw [liftWord_seqPrefix]
        exact (hinv_body N hN_ge).2.1 (hex N hN_ge) (hallB N hN_ge)
      exact Tree.mem_of_prefix (seqPrefix_prefix_of_le y (le_max_left n (2 * k + 2))) hNσ
    · dsimp only [Function.comp_apply, y]
      split_ifs with h1 h2
      · rw [h1, hx2k]; rfl
      · rw [h2]; rfl
      · rfl

/-- On positions of length `≤ 2 * k`, the pushed-forward Player I strategy `unravelPushOne σ`
agrees with `σ` under the projection `unravelProj`. -/
lemma unravelPushOne_agree_le {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (σ : StrategyOne (unravelTree T S k)) {s : List (UnravelAlpha T)}
    (hs : s ∈ (unravelTree T S k).tree) (hlen : s.length ≤ 2 * k) :
    s.map unravelProj ∈ (unravelPushOne σ).tree ↔ s ∈ σ.tree := by
  obtain ⟨htT, hseq⟩ := (unravelNode_le_iff hlen).mp hs
  constructor
  · intro hm
    have hinv := pushOneInv_of_mem σ hm
    have hbase := hinv.2.1 (by simpa using hlen)
    rwa [← hseq] at hbase
  · intro hsσ
    refine ⟨htT, fun j hj ↦ ?_⟩
    have hj_s : 2 * j < s.length := by simpa using hj
    have hpre_σ : s.take (2 * j) ∈ σ.tree := Tree.mem_of_prefix (List.take_prefix _ _) hsσ
    have htake_eq : s.take (2 * j) = ((s.map unravelProj).take (2 * j)).map .base := by
      conv_lhs => rw [hseq]
      exact List.map_take.symm
    have hlt_take : ((s.map unravelProj).take (2 * j)).length < 2 * k := by simp; omega
    have hmove_eq : pushOneMove σ ((s.map unravelProj).take (2 * j)) =
        unravelProj (stratOneMove σ (s.take (2 * j))) := by
      simp only [pushOneMove, hlt_take, ↓reduceDIte, htake_eq]
    rw [hmove_eq, List.getElem_map]
    congr 1
    have hsucc : s.take (2 * j) ++ [s[2 * j]'hj_s] ∈ σ.tree := by
      rw [← List.take_succ_eq_append_getElem hj_s]
      exact Tree.mem_of_prefix (List.take_prefix _ _) hsσ
    exact stratOneMove_uniq σ hpre_σ ⟨j, by simp [hj_s.le]; omega⟩ hsucc

/-- The Player I strategy pushforward `unravelPushOne` is Lipschitz: agreement of two strategies
`σ₁, σ₂` on all positions of length `≤ m` implies agreement of their pushforwards on all positions
of length `≤ m`. -/
lemma unravelPushOne_lipschitz {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {σ₁ σ₂ : StrategyOne (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ σ₁.tree ↔ s ∈ σ₂.tree))
    {t : List T.Alpha} (ht : t.length ≤ m) :
    t ∈ (unravelPushOne σ₁).tree ↔ t ∈ (unravelPushOne σ₂).tree := by
  change t ∈ pushOneMem σ₁ ↔ t ∈ pushOneMem σ₂
  constructor
  · rintro ⟨htT, hstep⟩
    refine ⟨htT, fun j hj ↦ ?_⟩
    rw [hstep j hj]
    exact pushOneMove_congr hagree (by simp; omega)
  · rintro ⟨htT, hstep⟩
    refine ⟨htT, fun j hj ↦ ?_⟩
    rw [hstep j hj]
    exact (pushOneMove_congr hagree (by simp; omega)).symm

end UnravelPushOne

end Descriptive
