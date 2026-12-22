module

public import PaperLib.SetTheory.FineStructureDeterminacy.BorelUnraveling

/-!
# Player II Strategy Pushforward for Closed Unraveling

Constructs the Lipschitz pushforward `unravelPushTwo` sending a Player II strategy `τ` on
`unravelTree T S k` to a Player II strategy on `T`, together with its play-lifting,
prefix-agreement, and Lipschitz properties (Kechris §20.B, Lemma 20.7, Case 2).

## Main declarations
* `Descriptive.unravelPushTwo`.
* `Descriptive.unravelPushTwo_lift`, `Descriptive.unravelPushTwo_agree_le`,
  `Descriptive.unravelPushTwo_lipschitz`.
-/

public section

open Order PiNat Set

namespace Descriptive

section UnravelPushTwo

private def τTrunc {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) : Set (List (UnravelAlpha T)) :=
  { s : List (UnravelAlpha T) | s ∈ τ.tree ∧ s.length ≤ 2 * k + 2 }

private lemma τTrunc_congr {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {τ₁ τ₂ : StrategyTwo (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ τ₁.tree ↔ s ∈ τ₂.tree))
    (hm : 2 * k + 2 ≤ m) : τTrunc τ₁ = τTrunc τ₂ := by
  ext s
  exact and_congr_left fun hlen ↦ hagree s (hlen.trans hm)

private def stepTwoOp (T : PrunedTree) (S : Descriptive.tree T.Alpha) (_k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    (G : Set (List T.Alpha)) : Set (List T.Alpha) :=
  { w : List T.Alpha | w ∈ T.tree ∧ p ++ [a₀] <+: w ∧
    ((Odd w.length ∧ ∃ b : T.Alpha, w ++ [b] ∈ T.tree ∧ w ++ [b] ∈ G) ∨
     (Even w.length ∧ ∀ a : T.Alpha, w ++ [a] ∈ T.tree → w ++ [a] ∈ G) ∨
     (∃ (Q : Descriptive.tree T.Alpha) (b : T.Alpha),
        IsQuasiOne T (p ++ [a₀]) Q ∧
        p.map .base ++ [.move1 a₀ Q, .move2A b w] ∈ τ₀ ∧
        w ∈ Q ∧ p ++ [a₀, b] <+: w ∧ w ∉ S ∧
        ∀ v : List T.Alpha, w <+: v → v ∈ Q → Even v.length →
          ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q → v ++ [a] ∈ G) ∨
     (∃ (Q Q' : Descriptive.tree T.Alpha) (b : T.Alpha),
        IsQuasiOne T (p ++ [a₀]) Q ∧ IsQuasiTwo Q w Q' ∧ Q' ≤ S ∧
        w = p ++ [a₀, b] ∧
        p.map .base ++ [.move1 a₀ Q, .move2B b Q'] ∈ τ₀ ∧
        ∀ v : List T.Alpha, w <+: v → v ∈ Q' → Even v.length →
          ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q → v ++ [a] ∈ G)) }

private lemma stepTwoOp_mono (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T))) :
    Monotone (stepTwoOp T S k p a₀ τ₀) := by
  intro G₁ G₂ hsub w ⟨hwT, hrw, hdisj⟩
  refine ⟨hwT, hrw, ?_⟩
  rcases hdisj with ⟨ho, b, hbT, hbG⟩ | ⟨he, hall⟩ |
      ⟨Q, b, hQ1, h2τ, hwQ, hpre, hwS, hesc⟩ |
      ⟨Q, Q', b, hQ1, hQ2, hQ'S, hw_eq, h2τ, hesc⟩
  · exact Or.inl ⟨ho, b, hbT, hsub hbG⟩
  · exact Or.inr (Or.inl ⟨he, fun a ha ↦ hsub (hall a ha)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Q, b, hQ1, h2τ, hwQ, hpre, hwS,
      fun v hwv hvQ he a haT haQ ↦ hsub (hesc v hwv hvQ he a haT haQ)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Q, Q', b, hQ1, hQ2, hQ'S, hw_eq, h2τ,
      fun v hwv hvQ' he a haT haQ ↦ hsub (hesc v hwv hvQ' he a haT haQ)⟩))

private lemma r_mem_good {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {p : List T.Alpha} (hp : p.length = 2 * k)
    (hpτ : p.map .base ∈ τ.tree) {a₀ : T.Alpha} (hrT : p ++ [a₀] ∈ T.tree) :
    p ++ [a₀] ∈ lfp (stepTwoOp T S k p a₀ (τTrunc τ)) := by
  let r := p ++ [a₀]
  let F := stepTwoOp T S k p a₀ (τTrunc τ)
  let Good := lfp F
  by_contra hrGood
  let Qstar : Descriptive.tree T.Alpha :=
    ⟨{ w : List T.Alpha | w ∈ T.tree ∧ (w <+: r ∨ (r <+: w ∧ ∀ v, r <+: v → v <+: w → v ∉ Good)) },
      fun w a ⟨hwaT, hcomp⟩ ↦ by
        refine ⟨Tree.mem_of_append hwaT, ?_⟩
        rcases hcomp with hle | ⟨hrwa, hav⟩
        · exact Or.inl ((List.prefix_append w [a]).trans hle)
        · rcases prefix_or_prefix_of_prefix_append (List.prefix_append w [a]) hrwa with hle | hge
          · exact Or.inl hle
          · exact Or.inr ⟨hge, fun v hrv hvw ↦ hav v hrv (hvw.trans (List.prefix_append w [a]))⟩⟩
  have hnotGood_of_Qstar : ∀ w ∈ Qstar, r <+: w → w ∉ Good := fun w hw hrw ↦ by
    rcases hw.2 with hle | ⟨_, hav⟩
    · have : w = r := List.IsPrefix.eq_of_length hle (le_antisymm hle.length_le hrw.length_le)
      rwa [this]
    · exact hav w hrw List.prefix_rfl
  have havoid_of_Qstar : ∀ w ∈ Qstar, r <+: w → ∀ v, r <+: v → v <+: w → v ∉ Good :=
    fun w hw _ v hrv hvw ↦ by
      rcases hw.2 with hle | ⟨_, hav⟩
      · have : v = r := List.IsPrefix.eq_of_length (hvw.trans hle)
          (le_antisymm (hvw.trans hle).length_le hrv.length_le)
        rwa [this]
      · exact hav v hrv hvw
  have hQstar_ext : ∀ {w : List T.Alpha} {x : T.Alpha},
      w ∈ Qstar → r <+: w → w ++ [x] ∈ T.tree → w ++ [x] ∉ Good → w ++ [x] ∈ Qstar := by
    intro w x hwQ hrw hwxT hwxGood
    refine ⟨hwxT, Or.inr ⟨hrw.trans (List.prefix_append w [x]), fun v hrv hvwx ↦ ?_⟩⟩
    rcases eq_or_lt_of_le hvwx.length_le with heq | hlt
    · rwa [List.IsPrefix.eq_of_length hvwx heq]
    · have hvw : v <+: w := by
        rw [List.prefix_iff_eq_take] at hvwx ⊢
        simpa [List.take_append_of_le_length (show v.length ≤ w.length by simp at hlt; omega)]
          using hvwx
      exact havoid_of_Qstar w hwQ hrw v hrv hvw
  have hQ1 : IsQuasiOne T r Qstar := by
    refine ⟨fun _ h ↦ h.1, ⟨hrT, Or.inl List.prefix_rfl⟩,
      fun _ h ↦ h.2.imp id And.left, ?_, ?_⟩
    · intro w hwQ hrw he
      have hnotAll : ¬ ∀ a : T.Alpha, w ++ [a] ∈ T.tree → w ++ [a] ∈ Good := fun hall ↦
        hnotGood_of_Qstar w hwQ hrw (apply_subset_lfp F ⟨hwQ.1, hrw, Or.inr (Or.inl ⟨he, hall⟩)⟩)
      push Not at hnotAll
      rcases hnotAll with ⟨a, haT, haGood⟩
      exact ⟨a, hQstar_ext hwQ hrw haT haGood⟩
    · intro w hwQ hrw ho b hbT
      have hbGood : w ++ [b] ∉ Good := fun hmem ↦
        hnotGood_of_Qstar w hwQ hrw
          (apply_subset_lfp F ⟨hwQ.1, hrw, Or.inl ⟨ho, b, hbT, hmem⟩⟩)
      exact hQstar_ext hwQ hrw hbT hbGood
  have hesc : ∀ v : List T.Alpha, r <+: v → v ∈ Qstar → Even v.length →
      ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Qstar → v ++ [a] ∈ Good := by
    intro v hrv hvQ _ a haT haQ
    by_contra haGood
    exact haQ (hQstar_ext hvQ hrv haT haGood)
  have hs1T : p.map .base ++ [.move1 a₀ Qstar] ∈ (unravelTree T S k).tree :=
    unravelTree_move1_mem hp hQ1
  have hs1τ : p.map .base ++ [.move1 a₀ Qstar] ∈ τ.tree :=
    τ.even_all hpτ ⟨k, by simp [hp]; omega⟩ (.move1 a₀ Qstar) hs1T
  let c₂ := stratTwoMove τ (p.map .base ++ [.move1 a₀ Qstar])
  have hs2τ : p.map .base ++ [.move1 a₀ Qstar, c₂] ∈ τ.tree := by
    have hodd : Odd (p.map UnravelAlpha.base ++ [UnravelAlpha.move1 a₀ Qstar]).length :=
      ⟨k, by simp [hp]⟩
    simpa [List.append_assoc] using stratTwoMove_mem τ hs1τ hodd
  have hs2trunc : p.map .base ++ [.move1 a₀ Qstar, c₂] ∈ τTrunc τ :=
    ⟨hs2τ, by simp [hp]⟩
  rcases unravelTree_step2_cases hp (τ.sub hs2τ) with
      ⟨b, u, hc2, huQ, hpre, huS⟩ | ⟨b, Q', hc2, hQ2, hQ'S⟩
  · have hru : r <+: u :=
      ((show r <+: p ++ [a₀, b] by simp [r])).trans hpre
    have huGood : u ∈ Good := apply_subset_lfp F ⟨huQ.1, hru, Or.inr (Or.inr (Or.inl
      ⟨Qstar, b, hQ1, hc2 ▸ hs2trunc, huQ, hpre, huS,
        fun v huv hvQ he a haT haQ ↦ hesc v (hru.trans huv) hvQ he a haT haQ⟩))⟩
    exact hnotGood_of_Qstar u huQ hru huGood
  · let q := p ++ [a₀, b]
    have hrq : r <+: q := by simp [r, q]
    have hqQ : q ∈ Qstar := hQ2.1 hQ2.2.1
    have hqGood : q ∈ Good := apply_subset_lfp F ⟨hqQ.1, hrq, Or.inr (Or.inr (Or.inr
      ⟨Qstar, Q', b, hQ1, hQ2, hQ'S, rfl, hc2 ▸ hs2trunc,
        fun v hqv hvQ' he a haT haQ ↦ hesc v (hrq.trans hqv) (hQ2.1 hvQ') he a haT haQ⟩))⟩
    exact hnotGood_of_Qstar q hqQ hrq hqGood

private inductive Mode₂ (T : PrunedTree) : Type 1
  | chase
  | followA (Q : Descriptive.tree T.Alpha) (b : T.Alpha) (u : List T.Alpha) (bd : Ordinal.{0})
  | followB (Q : Descriptive.tree T.Alpha) (b : T.Alpha) (Q' : Descriptive.tree T.Alpha)
      (bd : Ordinal.{0})

private noncomputable def modeOrd (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    (w : List T.Alpha) : Mode₂ T → Ordinal.{0}
  | .chase => lfpRank (stepTwoOp T S k p a₀ τ₀) w
  | .followA _ _ _ bd => bd
  | .followB _ _ _ bd => bd

private noncomputable def promoteMode₂ (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    (w : List T.Alpha) (m : Mode₂ T) : Mode₂ T :=
  by classical
  exact match m with
  | .chase =>
    let F := stepTwoOp T S k p a₀ τ₀
    let G := { y : List T.Alpha | y ∈ lfp F ∧ lfpRank F y < lfpRank F w }
    if hA : ∃ (Q : Descriptive.tree T.Alpha) (b : T.Alpha),
        IsQuasiOne T (p ++ [a₀]) Q ∧ p.map .base ++ [.move1 a₀ Q, .move2A b w] ∈ τ₀ ∧
        w ∈ Q ∧ p ++ [a₀, b] <+: w ∧ w ∉ S ∧
        (∀ v : List T.Alpha, w <+: v → v ∈ Q → Even v.length →
          ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q → v ++ [a] ∈ G) then
      .followA hA.choose hA.choose_spec.choose w (lfpRank F w)
    else if hB : ∃ (Q Q' : Descriptive.tree T.Alpha) (b : T.Alpha),
        IsQuasiOne T (p ++ [a₀]) Q ∧ IsQuasiTwo Q w Q' ∧ Q' ≤ S ∧
        w = p ++ [a₀, b] ∧ p.map .base ++ [.move1 a₀ Q, .move2B b Q'] ∈ τ₀ ∧
        (∀ v : List T.Alpha, w <+: v → v ∈ Q' → Even v.length →
          ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q → v ++ [a] ∈ G) then
      .followB hB.choose hB.choose_spec.choose_spec.choose hB.choose_spec.choose (lfpRank F w)
    else .chase
  | .followA Q b u bd => .followA Q b u bd
  | .followB Q b Q' bd => .followB Q b Q' bd

private noncomputable def stepMode₂ {T : PrunedTree} (v : List T.Alpha) (m₁ : Mode₂ T)
    (x : T.Alpha) : Mode₂ T :=
  by classical
  exact match m₁ with
  | .chase => .chase
  | .followA Q _ _ _ => if Even v.length ∧ v ++ [x] ∉ Q then .chase else m₁
  | .followB Q _ _ _ => if Even v.length ∧ v ++ [x] ∉ Q then .chase else m₁

private noncomputable def runMode₂Aux (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T))) :
    List T.Alpha → Mode₂ T → List T.Alpha → Mode₂ T
  | _, m, [] => m
  | v, m, x :: xs =>
      let m₁ := promoteMode₂ T S k p a₀ τ₀ v m
      runMode₂Aux T S k p a₀ τ₀ (v ++ [x]) (stepMode₂ v m₁ x) xs

private lemma runMode₂Aux_append (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    (v : List T.Alpha) (m : Mode₂ T) (d : List T.Alpha) (x : T.Alpha) :
    runMode₂Aux T S k p a₀ τ₀ v m (d ++ [x]) =
      stepMode₂ (v ++ d) (promoteMode₂ T S k p a₀ τ₀ (v ++ d)
        (runMode₂Aux T S k p a₀ τ₀ v m d)) x := by
  induction d generalizing v m with
  | nil => simp [runMode₂Aux]
  | cons y ys ih =>
    simp only [List.cons_append, runMode₂Aux]
    rw [ih (v ++ [y]) (stepMode₂ v (promoteMode₂ T S k p a₀ τ₀ v m) y),
      List.append_assoc, List.singleton_append]

private noncomputable def runMode₂ (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    (w : List T.Alpha) : Mode₂ T :=
  runMode₂Aux T S k p a₀ τ₀ (p ++ [a₀]) .chase (w.drop (2 * k + 1))

private lemma runMode₂_base (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    {w : List T.Alpha} (hw : w.length ≤ 2 * k + 1) :
    runMode₂ T S k p a₀ τ₀ w = .chase := by
  simp only [runMode₂, List.drop_eq_nil_of_le hw, runMode₂Aux]

private lemma runMode₂_append (T : PrunedTree) (S : Descriptive.tree T.Alpha) (k : ℕ)
    (p : List T.Alpha) (a₀ : T.Alpha) (τ₀ : Set (List (UnravelAlpha T)))
    {w : List T.Alpha} (hw : 2 * k + 1 ≤ w.length) (hp : w.take (2 * k) = p)
    (ha₀ : w[2 * k]'(by omega) = a₀) (x : T.Alpha) :
    runMode₂ T S k p a₀ τ₀ (w ++ [x]) =
      stepMode₂ w (promoteMode₂ T S k p a₀ τ₀ w (runMode₂ T S k p a₀ τ₀ w)) x := by
  have htake : w.take (2 * k + 1) = p ++ [a₀] := by
    rw [← hp, ← ha₀]; exact List.take_succ_eq_append_getElem (by omega)
  have hrecons : p ++ [a₀] ++ w.drop (2 * k + 1) = w := by
    rw [← htake, List.take_append_drop]
  have hdrop : (w ++ [x]).drop (2 * k + 1) = w.drop (2 * k + 1) ++ [x] := by
    rw [List.drop_append, Nat.sub_eq_zero_of_le hw, List.drop_zero]
  simp only [runMode₂, hdrop]
  rw [runMode₂Aux_append, hrecons]

private noncomputable def pushTwoMove {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) (w : List T.Alpha) : T.Alpha :=
  by classical
  exact if hlt : w.length < 2 * k + 1 then
    unravelProj (stratTwoMove τ (w.map .base))
  else
    let p := w.take (2 * k)
    let a₀ := w[2 * k]'(by omega)
    let τ₀ := τTrunc τ
    let F := stepTwoOp T S k p a₀ τ₀
    match promoteMode₂ T S k p a₀ τ₀ w (runMode₂ T S k p a₀ τ₀ w) with
    | .chase =>
      if hex : ∃ b : T.Alpha, w ++ [b] ∈ T.tree ∧ w ++ [b] ∈ lfp F ∧
          lfpRank F (w ++ [b]) < lfpRank F w then
        hex.choose
      else defaultLetter T
    | .followA Q b u _ =>
      unravelProj (stratTwoMove τ (liftWord k (.move1 a₀ Q) (.move2A b u) w))
    | .followB Q b Q' _ =>
      unravelProj (stratTwoMove τ (liftWord k (.move1 a₀ Q) (.move2B b Q') w))

private lemma pushTwoMove_congr {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {τ₁ τ₂ : StrategyTwo (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ τ₁.tree ↔ s ∈ τ₂.tree))
    {w : List T.Alpha} (hwm : w.length + 1 ≤ m) :
    pushTwoMove τ₁ w = pushTwoMove τ₂ w := by
  by_cases hlt : w.length < 2 * k + 1
  · simp only [pushTwoMove, hlt, ↓reduceDIte]
    congr 1
    exact stratTwoMove_congr (hagree _ (by simp; omega)) (fun _ ↦ hagree _ (by simp; omega))
  · simp only [pushTwoMove, hlt, ↓reduceDIte]
    have htr : τTrunc τ₁ = τTrunc τ₂ := τTrunc_congr hagree (by omega)
    rw [htr]
    cases promoteMode₂ T S k (w.take (2 * k)) (w[2 * k]'(by omega)) (τTrunc τ₂) w
        (runMode₂ T S k (w.take (2 * k)) (w[2 * k]'(by omega)) (τTrunc τ₂) w) with
    | chase => rfl
    | followA Q b u bd =>
      dsimp only
      congr 1
      exact stratTwoMove_congr (hagree _ (by simp [length_liftWord]; omega))
        (fun _ ↦ hagree _ (by simp [length_liftWord]; omega))
    | followB Q b Q' bd =>
      dsimp only
      congr 1
      exact stratTwoMove_congr (hagree _ (by simp [length_liftWord]; omega))
        (fun _ ↦ hagree _ (by simp [length_liftWord]; omega))

private def ModeInv {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (p : List T.Alpha) (a₀ : T.Alpha) (τ : StrategyTwo (unravelTree T S k))
    (w : List T.Alpha) : Mode₂ T → Prop
  | .chase => w ∈ lfp (stepTwoOp T S k p a₀ (τTrunc τ))
  | .followA Q b u bd =>
      let F := stepTwoOp T S k p a₀ (τTrunc τ)
      IsQuasiOne T (p ++ [a₀]) Q ∧ u ∈ Q ∧ p ++ [a₀, b] <+: u ∧ u ∉ S ∧
      u <+: w ∧ w ∈ Q ∧ liftWord k (.move1 a₀ Q) (.move2A b u) w ∈ τ.tree ∧
      (∀ v : List T.Alpha, u <+: v → v ∈ Q → Even v.length →
        ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q →
          v ++ [a] ∈ lfp F ∧ lfpRank F (v ++ [a]) < bd)
  | .followB Q b Q' bd =>
      let F := stepTwoOp T S k p a₀ (τTrunc τ)
      IsQuasiOne T (p ++ [a₀]) Q ∧ IsQuasiTwo Q (p ++ [a₀, b]) Q' ∧ Q' ≤ S ∧
      p ++ [a₀, b] <+: w ∧ w ∈ Q' ∧ liftWord k (.move1 a₀ Q) (.move2B b Q') w ∈ τ.tree ∧
      (∀ v : List T.Alpha, p ++ [a₀, b] <+: v → v ∈ Q' → Even v.length →
        ∀ a : T.Alpha, v ++ [a] ∈ T.tree → v ++ [a] ∉ Q →
          v ++ [a] ∈ lfp F ∧ lfpRank F (v ++ [a]) < bd)

private lemma promoteMode₂_spec {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {p : List T.Alpha} (hp : p.length = 2 * k) (a₀ : T.Alpha)
    (τ : StrategyTwo (unravelTree T S k)) {w : List T.Alpha} {m : Mode₂ T}
    (hmi : ModeInv p a₀ τ w m) :
    let m₁ := promoteMode₂ T S k p a₀ (τTrunc τ) w m
    ModeInv p a₀ τ w m₁ ∧
    modeOrd T S k p a₀ (τTrunc τ) w m₁ = modeOrd T S k p a₀ (τTrunc τ) w m ∧
    (m₁ = .chase →
      let F := stepTwoOp T S k p a₀ (τTrunc τ)
      (Odd w.length ∧ ∃ b : T.Alpha, w ++ [b] ∈ T.tree ∧ w ++ [b] ∈ lfp F ∧
          lfpRank F (w ++ [b]) < lfpRank F w) ∨
      (Even w.length ∧ ∀ a : T.Alpha, w ++ [a] ∈ T.tree →
          w ++ [a] ∈ lfp F ∧ lfpRank F (w ++ [a]) < lfpRank F w)) := by
  cases m with
  | followA Q b u bd =>
    exact ⟨hmi, rfl, fun h ↦ by cases h⟩
  | followB Q b Q' bd =>
    exact ⟨hmi, rfl, fun h ↦ by cases h⟩
  | chase =>
    dsimp only [promoteMode₂]
    split_ifs with hA hB
    · obtain ⟨hQ1, h2τ, hwQ, hpre, hwS, hesc⟩ := hA.choose_spec.choose_spec
      have hlift : liftWord k (.move1 a₀ hA.choose)
          (.move2A hA.choose_spec.choose w) w ∈ τ.tree :=
        liftWord_A_prefix_mem_two τ hp hQ1 hwQ hpre hwS h2τ.1
      exact ⟨⟨hQ1, hwQ, hpre, hwS, List.prefix_rfl, hwQ, hlift, hesc⟩, rfl, fun h ↦ by cases h⟩
    · obtain ⟨hQ1, hQ2, hQ'S, hw_eq, h2τ, hesc⟩ := hB.choose_spec.choose_spec.choose_spec
      have hlift : liftWord k (.move1 a₀ hB.choose)
          (.move2B hB.choose_spec.choose_spec.choose hB.choose_spec.choose) w ∈ τ.tree := by
        have h1 : liftWord k (.move1 a₀ hB.choose)
            (.move2B hB.choose_spec.choose_spec.choose hB.choose_spec.choose)
            (p ++ [a₀, hB.choose_spec.choose_spec.choose]) ∈ τ.tree := by
          rw [liftWord_eq_prefix_two hp]; exact h2τ.1
        exact Eq.mpr (congrArg (fun u ↦ liftWord k (.move1 a₀ hB.choose)
          (.move2B hB.choose_spec.choose_spec.choose hB.choose_spec.choose) u ∈ τ.tree) hw_eq) h1
      refine ⟨⟨hQ1, hw_eq ▸ hQ2, hQ'S, hw_eq ▸ List.prefix_rfl, hQ2.2.1, hlift, ?_⟩,
        rfl, fun h ↦ by cases h⟩
      intro v hpre hvQ' he a haT haQ
      exact hesc v (hw_eq ▸ hpre) hvQ' he a haT haQ
    · refine ⟨hmi, rfl, fun _ ↦ ?_⟩
      have hstep := lfpRank_step (stepTwoOp_mono T S k p a₀ (τTrunc τ)) hmi
      rcases hstep.2.2 with ⟨ho, b, hbT, hbG⟩ | ⟨he, hall⟩ | h3 | h4
      · exact Or.inl ⟨ho, b, hbT, hbG.1, hbG.2⟩
      · exact Or.inr ⟨he, fun a haT ↦ hall a haT⟩
      · exact False.elim (hA h3)
      · exact False.elim (hB h4)

private def PushTwoInv {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) (w : List T.Alpha) : Prop :=
  w ∈ T.tree ∧
  (w.length ≤ 2 * k → w.map .base ∈ τ.tree) ∧
  (∀ hge1 : 2 * k + 1 ≤ w.length,
    let p := w.take (2 * k)
    let a₀ := w[2 * k]'(by omega)
    p.map .base ∈ τ.tree ∧
    ModeInv p a₀ τ w (runMode₂ T S k p a₀ (τTrunc τ) w))

private lemma pushTwoInv_odd_step {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {w : List T.Alpha}
    (hinv : PushTwoInv τ w) (ho : Odd w.length) :
    PushTwoInv τ (w ++ [pushTwoMove τ w]) ∧
    (∀ hge1 : 2 * k + 1 ≤ w.length,
      let p := w.take (2 * k)
      let a₀ := w[2 * k]'(by omega)
      let τ₀ := τTrunc τ
      let m := runMode₂ T S k p a₀ τ₀ w
      let m₁ := promoteMode₂ T S k p a₀ τ₀ w m
      let m' := runMode₂ T S k p a₀ τ₀ (w ++ [pushTwoMove τ w])
      (m' = m₁ ∧ m₁ ≠ .chase ∧
        modeOrd T S k p a₀ τ₀ (w ++ [pushTwoMove τ w]) m' = modeOrd T S k p a₀ τ₀ w m) ∨
      modeOrd T S k p a₀ τ₀ (w ++ [pushTwoMove τ w]) m' < modeOrd T S k p a₀ τ₀ w m) := by
  let b := pushTwoMove τ w
  change PushTwoInv τ (w ++ [b]) ∧ _
  rcases lt_or_ge w.length (2 * k + 1) with hlt | hge1
  · have hwle : w.length ≤ 2 * k := by omega
    have hb : b = unravelProj (stratTwoMove τ (w.map .base)) := by
      simp only [b, pushTwoMove, hlt, ↓reduceDIte]
    have hwτ : w.map .base ∈ τ.tree := hinv.2.1 hwle
    have hc := stratTwoMove_mem τ hwτ (by simpa using ho)
    have hle' : (w.map UnravelAlpha.base ++ [stratTwoMove τ (w.map UnravelAlpha.base)]).length ≤
        2 * k := by rcases ho with ⟨r, hr⟩; simp; omega
    obtain ⟨htT, hseq⟩ := (unravelNode_le_iff hle').mp (τ.sub hc)
    have hmap : (w.map UnravelAlpha.base ++ [stratTwoMove τ (w.map UnravelAlpha.base)]).map
        unravelProj = w ++ [b] := by
      simp [hb, List.map_map, Function.comp_def]
    have hwb_base : (w ++ [b]).map .base ∈ τ.tree := by
      rw [← hmap, ← hseq]; exact hc
    exact ⟨⟨hmap ▸ htT, fun _ ↦ hwb_base, fun h ↦ absurd h (by simp at hle'; simp; omega)⟩,
      fun h ↦ absurd h (by omega)⟩
  · obtain ⟨hpτ, hmi⟩ := hinv.2.2 hge1
    let p := w.take (2 * k)
    have hp : p.length = 2 * k := by simp [p]; omega
    let a₀ := w[2 * k]'(by omega)
    let τ₀ := τTrunc τ
    let F := stepTwoOp T S k p a₀ τ₀
    let m := runMode₂ T S k p a₀ τ₀ w
    let m₁ := promoteMode₂ T S k p a₀ τ₀ w m
    obtain ⟨hmi₁, hord₁, hchase⟩ := promoteMode₂_spec hp a₀ τ hmi
    change ModeInv p a₀ τ w m₁ at hmi₁
    change modeOrd T S k p a₀ τ₀ w m₁ = modeOrd T S k p a₀ τ₀ w m at hord₁
    change m₁ = .chase → _ at hchase
    have htake_p : (w ++ [b]).take (2 * k) = p := by
      simp only [p]; rw [List.take_append_of_le_length (by omega)]
    have hwb2k : (w ++ [b])[2 * k]'(by simp; omega) = a₀ := by
      rw [List.getElem_append_left (by omega)]
    have hrun_next : runMode₂ T S k p a₀ τ₀ (w ++ [b]) = stepMode₂ w m₁ b :=
      runMode₂_append T S k p a₀ τ₀ hge1 rfl rfl b
    have hnotEven : ¬ Even w.length := Nat.not_even_iff_odd.mpr ho
    cases hm1_eq : m₁ with
    | chase =>
      rw [hm1_eq] at hchase hmi₁ hord₁ hrun_next
      have hex : ∃ b' : T.Alpha, w ++ [b'] ∈ T.tree ∧ w ++ [b'] ∈ lfp F ∧
          lfpRank F (w ++ [b']) < lfpRank F w := by
        rcases hchase rfl with ⟨_, b', hb'T, hb'G, hb'lt⟩ | ⟨he, _⟩
        · exact ⟨b', hb'T, hb'G, hb'lt⟩
        · exact absurd he hnotEven
      have hb_eq : b = hex.choose := by
        simp only [b, pushTwoMove, show ¬ w.length < 2 * k + 1 by omega, ↓reduceDIte]
        change (match m₁ with | .chase => _ | .followA _ _ _ _ => _ | .followB _ _ _ _ => _) = _
        rw [hm1_eq]
        split_ifs with h
        · rfl
        · exact absurd hex h
      obtain ⟨hwbT, hwbG, hwb_lt⟩ := hb_eq ▸ hex.choose_spec
      have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [b]) = .chase := by
        rw [hrun_next]; rfl
      refine ⟨⟨hwbT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
      · simp only [htake_p, hwb2k]
        exact ⟨hpτ, hnext_eq ▸ hwbG⟩
      · right
        change modeOrd T S k p a₀ τ₀ (w ++ [b]) (runMode₂ T S k p a₀ τ₀ (w ++ [b])) <
          modeOrd T S k p a₀ τ₀ w m
        rw [hnext_eq, ← hord₁]
        exact hwb_lt
    | followA Q b₀ u bd =>
      rw [hm1_eq] at hmi₁ hord₁ hrun_next
      obtain ⟨hQ1, huQ, hpre, huS, huw, hwQ, hlift_w, hesc⟩ := hmi₁
      have hpw : p ++ [a₀, b₀] <+: w := hpre.trans huw
      have hw_ge2 : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
      have hb_eq : b = unravelProj
          (stratTwoMove τ (liftWord k (.move1 a₀ Q) (.move2A b₀ u) w)) := by
        simp only [b, pushTwoMove, show ¬ w.length < 2 * k + 1 by omega, ↓reduceDIte]
        change (match m₁ with | .chase => _ | .followA _ _ _ _ => _ | .followB _ _ _ _ => _) = _
        rw [hm1_eq]
      have hc := stratTwoMove_mem τ hlift_w (by simpa [length_liftWord] using ho)
      obtain ⟨hceq, hwbQ, _⟩ := unravelTree_liftA_append hp hpw (τ.sub hc)
      have hwbQb : w ++ [b] ∈ Q := hb_eq ▸ hwbQ
      have hlift_next : liftWord k (.move1 a₀ Q) (.move2A b₀ u) (w ++ [b]) ∈ τ.tree := by
        rw [liftWord_append k _ _ hw_ge2, hb_eq, ← hceq]; exact hc
      have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [b]) = .followA Q b₀ u bd := by
        rw [hrun_next]; simp only [stepMode₂, hnotEven, false_and, ↓reduceIte]
      refine ⟨⟨hQ1.1 hwbQb, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
      · simp only [htake_p, hwb2k]
        refine ⟨hpτ, ?_⟩
        rw [hnext_eq]
        exact ⟨hQ1, huQ, hpre, huS, huw.trans (List.prefix_append w [b]), hwbQb, hlift_next, hesc⟩
      · left
        change runMode₂ T S k p a₀ τ₀ (w ++ [b]) = m₁ ∧ m₁ ≠ .chase ∧
          modeOrd T S k p a₀ τ₀ (w ++ [b]) (runMode₂ T S k p a₀ τ₀ (w ++ [b])) =
            modeOrd T S k p a₀ τ₀ w m
        rw [hnext_eq, hm1_eq]
        exact ⟨rfl, (fun h ↦ by cases h), hord₁⟩
    | followB Q b₀ Q' bd =>
      rw [hm1_eq] at hmi₁ hord₁ hrun_next
      obtain ⟨hQ1, hQ2, hQ'S, hpw, hwQ', hlift_w, hesc⟩ := hmi₁
      have hw_ge2 : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
      have hb_eq : b = unravelProj
          (stratTwoMove τ (liftWord k (.move1 a₀ Q) (.move2B b₀ Q') w)) := by
        simp only [b, pushTwoMove, show ¬ w.length < 2 * k + 1 by omega, ↓reduceDIte]
        change (match m₁ with | .chase => _ | .followA _ _ _ _ => _ | .followB _ _ _ _ => _) = _
        rw [hm1_eq]
      have hc := stratTwoMove_mem τ hlift_w (by simpa [length_liftWord] using ho)
      obtain ⟨hceq, hwbQ'⟩ := unravelTree_liftB_append hp hpw (τ.sub hc)
      have hwbQ'b : w ++ [b] ∈ Q' := hb_eq ▸ hwbQ'
      have hlift_next : liftWord k (.move1 a₀ Q) (.move2B b₀ Q') (w ++ [b]) ∈ τ.tree := by
        rw [liftWord_append k _ _ hw_ge2, hb_eq, ← hceq]; exact hc
      have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [b]) = .followB Q b₀ Q' bd := by
        rw [hrun_next]; simp only [stepMode₂, hnotEven, false_and, ↓reduceIte]
      refine ⟨⟨hQ1.1 (hQ2.1 hwbQ'b), fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
      · simp only [htake_p, hwb2k]
        refine ⟨hpτ, ?_⟩
        rw [hnext_eq]
        exact ⟨hQ1, hQ2, hQ'S, hpw.trans (List.prefix_append w [b]), hwbQ'b, hlift_next, hesc⟩
      · left
        change runMode₂ T S k p a₀ τ₀ (w ++ [b]) = m₁ ∧ m₁ ≠ .chase ∧
          modeOrd T S k p a₀ τ₀ (w ++ [b]) (runMode₂ T S k p a₀ τ₀ (w ++ [b])) =
            modeOrd T S k p a₀ τ₀ w m
        rw [hnext_eq, hm1_eq]
        exact ⟨rfl, (fun h ↦ by cases h), hord₁⟩

private lemma pushTwoInv_even_step {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {w : List T.Alpha}
    (hinv : PushTwoInv τ w) (he : Even w.length) {a : T.Alpha} (hwaT : w ++ [a] ∈ T.tree) :
    PushTwoInv τ (w ++ [a]) ∧
    (∀ hge1 : 2 * k + 1 ≤ w.length,
      let p := w.take (2 * k)
      let a₀ := w[2 * k]'(by omega)
      let τ₀ := τTrunc τ
      let m := runMode₂ T S k p a₀ τ₀ w
      let m₁ := promoteMode₂ T S k p a₀ τ₀ w m
      let m' := runMode₂ T S k p a₀ τ₀ (w ++ [a])
      (m' = m₁ ∧ m₁ ≠ .chase ∧
        modeOrd T S k p a₀ τ₀ (w ++ [a]) m' = modeOrd T S k p a₀ τ₀ w m) ∨
      modeOrd T S k p a₀ τ₀ (w ++ [a]) m' < modeOrd T S k p a₀ τ₀ w m) := by
  rcases lt_trichotomy w.length (2 * k) with hlt | heq | hgt
  · have hwτ : w.map .base ∈ τ.tree := hinv.2.1 hlt.le
    have hmemT : w.map .base ++ [.base a] ∈ (unravelTree T S k).tree :=
      (unravelNode_le_iff (by simp; omega)).mpr
        ⟨by simpa [List.map_map, Function.comp_def] using hwaT,
         by simp [List.map_map, Function.comp_def]⟩
    have hwaτ : (w ++ [a]).map .base ∈ τ.tree := by
      simpa using τ.even_all hwτ (by simpa using he) (.base a) hmemT
    exact ⟨⟨hwaT, fun _ ↦ hwaτ, fun h ↦ absurd h (by simp; omega)⟩, fun h ↦ absurd h (by omega)⟩
  · have hwτ : w.map .base ∈ τ.tree := hinv.2.1 heq.le
    have htake : (w ++ [a]).take (2 * k) = w := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hwa2k : (w ++ [a])[2 * k]'(by simp; omega) = a := by
      rw [List.getElem_append_right (by omega)]; simp [heq]
    have hrun : runMode₂ T S k w a (τTrunc τ) (w ++ [a]) = .chase :=
      runMode₂_base T S k w a (τTrunc τ) (by simp; omega)
    refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun h ↦ absurd h (by omega)⟩
    simp only [htake, hwa2k]
    exact ⟨hwτ, hrun ▸ r_mem_good τ heq hwτ hwaT⟩
  · have hge1 : 2 * k + 1 ≤ w.length := by omega
    obtain ⟨hpτ, hmi⟩ := hinv.2.2 hge1
    let p := w.take (2 * k)
    have hp : p.length = 2 * k := by simp [p]; omega
    let a₀ := w[2 * k]'(by omega)
    let τ₀ := τTrunc τ
    let F := stepTwoOp T S k p a₀ τ₀
    let m := runMode₂ T S k p a₀ τ₀ w
    let m₁ := promoteMode₂ T S k p a₀ τ₀ w m
    obtain ⟨hmi₁, hord₁, hchase⟩ := promoteMode₂_spec hp a₀ τ hmi
    change ModeInv p a₀ τ w m₁ at hmi₁
    change modeOrd T S k p a₀ τ₀ w m₁ = modeOrd T S k p a₀ τ₀ w m at hord₁
    change m₁ = .chase → _ at hchase
    have htake_p : (w ++ [a]).take (2 * k) = p := by
      simp only [p]; rw [List.take_append_of_le_length (by omega)]
    have hwa2k : (w ++ [a])[2 * k]'(by simp; omega) = a₀ := by
      rw [List.getElem_append_left (by omega)]
    have hrun_next : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = stepMode₂ w m₁ a :=
      runMode₂_append T S k p a₀ τ₀ hge1 rfl rfl a
    have hnotOdd : ¬ Odd w.length := Nat.not_odd_iff_even.mpr he
    cases hm1_eq : m₁ with
    | chase =>
      rw [hm1_eq] at hchase hmi₁ hord₁ hrun_next
      have ⟨hwaG, hwa_lt⟩ : w ++ [a] ∈ lfp F ∧ lfpRank F (w ++ [a]) < lfpRank F w := by
        rcases hchase rfl with ⟨ho, _⟩ | ⟨_, hall⟩
        · exact absurd ho hnotOdd
        · exact hall a hwaT
      have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = .chase := by
        rw [hrun_next]; rfl
      refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
      · simp only [htake_p, hwa2k]
        exact ⟨hpτ, hnext_eq ▸ hwaG⟩
      · right
        change modeOrd T S k p a₀ τ₀ (w ++ [a]) (runMode₂ T S k p a₀ τ₀ (w ++ [a])) <
          modeOrd T S k p a₀ τ₀ w m
        rw [hnext_eq, ← hord₁]
        exact hwa_lt
    | followA Q b₀ u bd =>
      rw [hm1_eq] at hmi₁ hord₁ hrun_next
      obtain ⟨hQ1, huQ, hpre, huS, huw, hwQ, hlift_w, hesc⟩ := hmi₁
      have hpw : p ++ [a₀, b₀] <+: w := hpre.trans huw
      have hw_ge2 : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
      by_cases hwaQ : w ++ [a] ∈ Q
      · have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = .followA Q b₀ u bd := by
          rw [hrun_next]; simp only [stepMode₂, hwaQ, not_true_eq_false, and_false, ↓reduceIte]
        have hmemT : liftWord k (.move1 a₀ Q) (.move2A b₀ u) w ++ [.base a] ∈
            (unravelTree T S k).tree := by
          rw [← liftWord_append k _ _ hw_ge2]
          exact liftWord_A_mem hp hQ1 huQ hpre huS (hpw.trans (List.prefix_append w [a])) hwaQ
            (Or.inr (huw.trans (List.prefix_append w [a])))
        have hlift_next : liftWord k (.move1 a₀ Q) (.move2A b₀ u) (w ++ [a]) ∈ τ.tree := by
          rw [liftWord_append k _ _ hw_ge2]
          exact τ.even_all hlift_w (by simpa [length_liftWord] using he) (.base a) hmemT
        refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
        · simp only [htake_p, hwa2k]
          refine ⟨hpτ, ?_⟩
          rw [hnext_eq]
          exact ⟨hQ1, huQ, hpre, huS, huw.trans (List.prefix_append w [a]), hwaQ, hlift_next, hesc⟩
        · left
          change runMode₂ T S k p a₀ τ₀ (w ++ [a]) = m₁ ∧ m₁ ≠ .chase ∧
            modeOrd T S k p a₀ τ₀ (w ++ [a]) (runMode₂ T S k p a₀ τ₀ (w ++ [a])) =
              modeOrd T S k p a₀ τ₀ w m
          rw [hnext_eq, hm1_eq]
          exact ⟨rfl, (fun h ↦ by cases h), hord₁⟩
      · have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = .chase := by
          rw [hrun_next]; simp only [stepMode₂, he, hwaQ, not_false_eq_true, and_self, ↓reduceIte]
        obtain ⟨hwaG, hwa_lt⟩ := hesc w huw hwQ he a hwaT hwaQ
        refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
        · simp only [htake_p, hwa2k]
          exact ⟨hpτ, hnext_eq ▸ hwaG⟩
        · right
          change modeOrd T S k p a₀ τ₀ (w ++ [a]) (runMode₂ T S k p a₀ τ₀ (w ++ [a])) <
            modeOrd T S k p a₀ τ₀ w m
          rw [hnext_eq, ← hord₁]
          exact hwa_lt
    | followB Q b₀ Q' bd =>
      rw [hm1_eq] at hmi₁ hord₁ hrun_next
      obtain ⟨hQ1, hQ2, hQ'S, hpw, hwQ', hlift_w, hesc⟩ := hmi₁
      have hw_ge2 : 2 * k + 2 ≤ w.length := by have := hpw.length_le; simp [hp] at this; omega
      by_cases hwaQ : w ++ [a] ∈ Q
      · have hwaQ' : w ++ [a] ∈ Q' := hQ2.2.2.2.1 w hwQ' hpw he a hwaQ
        have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = .followB Q b₀ Q' bd := by
          rw [hrun_next]; simp only [stepMode₂, hwaQ, not_true_eq_false, and_false, ↓reduceIte]
        have hmemT : liftWord k (.move1 a₀ Q) (.move2B b₀ Q') w ++ [.base a] ∈
            (unravelTree T S k).tree := by
          rw [← liftWord_append k _ _ hw_ge2]
          exact liftWord_B_mem hp hQ1 hQ2 hQ'S (hpw.trans (List.prefix_append w [a])) hwaQ'
        have hlift_next : liftWord k (.move1 a₀ Q) (.move2B b₀ Q') (w ++ [a]) ∈ τ.tree := by
          rw [liftWord_append k _ _ hw_ge2]
          exact τ.even_all hlift_w (by simpa [length_liftWord] using he) (.base a) hmemT
        refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
        · simp only [htake_p, hwa2k]
          refine ⟨hpτ, ?_⟩
          rw [hnext_eq]
          exact ⟨hQ1, hQ2, hQ'S, hpw.trans (List.prefix_append w [a]), hwaQ', hlift_next, hesc⟩
        · left
          change runMode₂ T S k p a₀ τ₀ (w ++ [a]) = m₁ ∧ m₁ ≠ .chase ∧
            modeOrd T S k p a₀ τ₀ (w ++ [a]) (runMode₂ T S k p a₀ τ₀ (w ++ [a])) =
              modeOrd T S k p a₀ τ₀ w m
          rw [hnext_eq, hm1_eq]
          exact ⟨rfl, (fun h ↦ by cases h), hord₁⟩
      · have hnext_eq : runMode₂ T S k p a₀ τ₀ (w ++ [a]) = .chase := by
          rw [hrun_next]; simp only [stepMode₂, he, hwaQ, not_false_eq_true, and_self, ↓reduceIte]
        obtain ⟨hwaG, hwa_lt⟩ := hesc w hpw hwQ' he a hwaT hwaQ
        refine ⟨⟨hwaT, fun h ↦ absurd h (by simp; omega), fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
        · simp only [htake_p, hwa2k]
          exact ⟨hpτ, hnext_eq ▸ hwaG⟩
        · right
          change modeOrd T S k p a₀ τ₀ (w ++ [a]) (runMode₂ T S k p a₀ τ₀ (w ++ [a])) <
            modeOrd T S k p a₀ τ₀ w m
          rw [hnext_eq, ← hord₁]
          exact hwa_lt

private def pushTwoMem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) : Set (List T.Alpha) :=
  { t : List T.Alpha | t ∈ T.tree ∧
      ∀ j : ℕ, (hj : 2 * j + 1 < t.length) →
        t[2 * j + 1] = pushTwoMove τ (t.take (2 * j + 1)) }

private lemma pushTwoInv_of_mem {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {w : List T.Alpha} (hw : w ∈ pushTwoMem τ) :
    PushTwoInv τ w := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨T.nonempty, fun _ ↦ τ.nonempty, fun h ↦ absurd h (by simp)⟩
  | append_singleton u x ih =>
    have hu : u ∈ pushTwoMem τ := by
      refine ⟨Tree.mem_of_append hw.1, fun j hj ↦ ?_⟩
      have h1 := hw.2 j (by simp; omega)
      rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
      exact h1
    have hinv_u := ih hu
    rcases Nat.even_or_odd u.length with he | ho
    · exact (pushTwoInv_even_step τ hinv_u he hw.1).1
    · rcases ho with ⟨j, hj⟩
      have hx : x = pushTwoMove τ u := by
        have h1 := hw.2 j (by simp [hj])
        rw [List.getElem_append_right (by omega), List.getElem_singleton,
          ← hj, List.take_left] at h1
        exact h1
      rw [hx]
      exact (pushTwoInv_odd_step τ hinv_u ⟨j, hj⟩).1

/-- Pushforward of a Player II strategy `τ` on `unravelTree T S k` to `T`. -/
noncomputable def unravelPushTwo {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) : StrategyTwo T where
  tree := ⟨pushTwoMem τ, fun u a ⟨huaT, hstep⟩ ↦ ⟨Tree.mem_of_append huaT, fun j hj ↦ by
    have h1 := hstep j (by simp; omega)
    rw [List.getElem_append_left hj, List.take_append_of_le_length hj.le] at h1
    exact h1⟩⟩
  sub := fun _ h ↦ h.1
  nonempty := ⟨T.nonempty, fun _ hj ↦ absurd hj (by simp)⟩
  even_all := fun u hu he a huaT ↦ ⟨huaT, fun j hj ↦ by
    rcases he with ⟨r, hr⟩
    have hlt : 2 * j + 1 < u.length := by simp at hj; omega
    rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
    exact hu.2 j hlt⟩
  odd_unique := fun u hu ho ↦ by
    have hinv := (pushTwoInv_odd_step τ (pushTwoInv_of_mem τ hu) ho).1
    refine ⟨pushTwoMove τ u, ⟨hinv.1, fun j hj ↦ ?_⟩, fun b hb ↦ ?_⟩
    · rcases lt_or_eq_of_le (show 2 * j + 1 ≤ u.length by simp at hj; omega) with hlt | heq
      · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
        exact hu.2 j hlt
      · rw [List.getElem_append_right (by omega), List.getElem_singleton, heq, List.take_left]
    · rcases ho with ⟨j, hj⟩
      have h1 := hb.2 j (by simp [hj])
      rw [List.getElem_append_right (by omega), List.getElem_singleton,
        ← hj, List.take_left] at h1
      exact h1

/-- Every play `x` consistent with the pushed-forward Player II strategy `unravelPushTwo τ` lifts
to a play `y` consistent with `τ` projecting to `x` via `unravelProj`. -/
lemma unravelPushTwo_lift {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {x : ℕ → T.Alpha}
    (hx : x ∈ PaperLib.SetTheory.Descriptive.body (unravelPushTwo τ).tree) :
    ∃ y ∈ PaperLib.SetTheory.Descriptive.body τ.tree, unravelProj ∘ y = x := by
  have hinv (n : ℕ) : PushTwoInv τ (seqPrefix x n) := pushTwoInv_of_mem τ (hx n)
  let p := seqPrefix x (2 * k)
  let a₀ := x (2 * k)
  let τ₀ := τTrunc τ
  have hp_eq (n : ℕ) (hn : 2 * k ≤ n) : (seqPrefix x n).take (2 * k) = p := by
    rw [take_seqPrefix, Nat.min_eq_left hn]
  have ha0_eq (n : ℕ) (hn : 2 * k + 1 ≤ n) : (seqPrefix x n)[2 * k]'(by simp; omega) = a₀ := by
    simp [a₀]
  have hmi_at (n : ℕ) (hn : 2 * k + 1 ≤ n) :
      ModeInv p a₀ τ (seqPrefix x n) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n)) := by
    have h := (hinv n).2.2 (by simp; omega)
    simpa only [hp_eq n (by omega), ha0_eq n hn] using h.2
  have hstep_ord (n : ℕ) (hn : 2 * k + 1 ≤ n) :
      let m := runMode₂ T S k p a₀ τ₀ (seqPrefix x n)
      let m₁ := promoteMode₂ T S k p a₀ τ₀ (seqPrefix x n) m
      let m' := runMode₂ T S k p a₀ τ₀ (seqPrefix x (n + 1))
      (m' = m₁ ∧ m₁ ≠ .chase ∧
        modeOrd T S k p a₀ τ₀ (seqPrefix x (n + 1)) m' = modeOrd T S k p a₀ τ₀ (seqPrefix x n) m) ∨
      modeOrd T S k p a₀ τ₀ (seqPrefix x (n + 1)) m' < modeOrd T S k p a₀ τ₀ (seqPrefix x n) m := by
    rw [seqPrefix_succ]
    rcases Nat.even_or_odd n with he | ho
    · have h := (pushTwoInv_even_step τ (hinv n) (by simpa using he)
        (by simpa [seqPrefix_succ] using (hx (n + 1)).1)).2 (by simp; omega)
      simpa only [hp_eq n (by omega), ha0_eq n hn] using h
    · rcases ho with ⟨j, hj⟩
      have hx_move : x n = pushTwoMove τ (seqPrefix x n) := by
        have h1 := (hx (n + 1)).2 j (by simp; omega)
        rw [getElem_seqPrefix, take_seqPrefix, Nat.min_eq_left (by omega)] at h1
        simpa [← hj] using h1
      rw [hx_move]
      have h := (pushTwoInv_odd_step τ (hinv n) (by simpa using ⟨j, hj⟩)).2 (by simp; omega)
      simpa only [hp_eq n (by omega), ha0_eq n hn] using h
  let R : Set Ordinal.{0} :=
    { α : Ordinal.{0} | ∃ n : ℕ, 2 * k + 1 ≤ n ∧
        modeOrd T S k p a₀ τ₀ (seqPrefix x n) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n)) = α }
  have hRne : R.Nonempty := ⟨_, 2 * k + 1, le_rfl, rfl⟩
  obtain ⟨n₀, hn₀, hmin⟩ := csInf_mem hRne
  have hmin_step (n : ℕ) (hn : 2 * k + 1 ≤ n)
      (hα : modeOrd T S k p a₀ τ₀ (seqPrefix x n) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n)) =
        sInf R) :
      runMode₂ T S k p a₀ τ₀ (seqPrefix x (n + 1)) =
        promoteMode₂ T S k p a₀ τ₀ (seqPrefix x n) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n)) ∧
      promoteMode₂ T S k p a₀ τ₀ (seqPrefix x n) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n)) ≠
        .chase ∧
      modeOrd T S k p a₀ τ₀ (seqPrefix x (n + 1)) (runMode₂ T S k p a₀ τ₀ (seqPrefix x (n + 1))) =
        sInf R := by
    rcases hstep_ord n hn with ⟨hm', hne, hord⟩ | hlt
    · exact ⟨hm', hne, hord.trans hα⟩
    · exact False.elim (not_le_of_gt (hα ▸ hlt) (csInf_le' (s := R) ⟨n + 1, by omega, rfl⟩))
  let mStar := promoteMode₂ T S k p a₀ τ₀ (seqPrefix x n₀) (runMode₂ T S k p a₀ τ₀ (seqPrefix x n₀))
  obtain ⟨hm0, hmStar_ne, hord0⟩ := hmin_step n₀ hn₀ hmin
  have hconst (d : ℕ) :
      runMode₂ T S k p a₀ τ₀ (seqPrefix x (n₀ + 1 + d)) = mStar ∧
      modeOrd T S k p a₀ τ₀ (seqPrefix x (n₀ + 1 + d))
        (runMode₂ T S k p a₀ τ₀ (seqPrefix x (n₀ + 1 + d))) = sInf R := by
    induction d with
    | zero => exact ⟨hm0, hord0⟩
    | succ d ih =>
      obtain ⟨hnext, _, hord_next⟩ := hmin_step (n₀ + 1 + d) (by omega) ih.2
      have hprom_id : promoteMode₂ T S k p a₀ τ₀ (seqPrefix x (n₀ + 1 + d)) mStar = mStar := by
        cases hms : mStar with
        | chase => exact absurd hms hmStar_ne
        | followA _ _ _ _ => rfl
        | followB _ _ _ _ => rfl
      rw [ih.1, hprom_id] at hnext
      exact ⟨hnext, hord_next⟩
  have hmi_star (n : ℕ) (hn : n₀ + 1 ≤ n) : ModeInv p a₀ τ (seqPrefix x n) mStar := by
    have h1 := hmi_at n (by omega)
    have h2 := (hconst (n - (n₀ + 1))).1
    rw [show n₀ + 1 + (n - (n₀ + 1)) = n by omega] at h2
    rwa [h2] at h1
  have hget_b₀ {b₀ : T.Alpha} (hpre0 : p ++ [a₀, b₀] <+: seqPrefix x (n₀ + 1)) :
      x (2 * k + 1) = b₀ := by
    have hp_len : p.length = 2 * k := length_seqPrefix x (2 * k)
    obtain ⟨t, ht⟩ := hpre0
    have h1 := congrArg (fun l ↦ l[2 * k + 1]?) ht
    rw [List.getElem?_eq_getElem (by simp [hp_len]),
      List.getElem?_eq_getElem (by simp; omega),
      getElem_seqPrefix, List.getElem_append_left (by simp [hp_len]),
      List.getElem_append_right (by omega)] at h1
    simpa [hp_len] using Option.some.inj h1.symm
  have ⟨c₁, c₂, hc₁, hc₂, hlift_all⟩ :
      ∃ c₁ c₂ : UnravelAlpha T, unravelProj c₁ = a₀ ∧ unravelProj c₂ = x (2 * k + 1) ∧
        ∀ n, n₀ + 1 ≤ n → liftWord k c₁ c₂ (seqPrefix x n) ∈ τ.tree := by
    cases hmStar : mStar with
    | chase => exact absurd hmStar hmStar_ne
    | followA Q b₀ u bd =>
      have h0 := hmi_star (n₀ + 1) le_rfl
      rw [hmStar] at h0
      refine ⟨.move1 a₀ Q, .move2A b₀ u, rfl, (hget_b₀ (h0.2.2.1.trans h0.2.2.2.2.1)).symm,
        fun n hn ↦ ?_⟩
      have h := hmi_star n hn; rw [hmStar] at h; exact h.2.2.2.2.2.2.1
    | followB Q b₀ Q' bd =>
      have h0 := hmi_star (n₀ + 1) le_rfl
      rw [hmStar] at h0
      refine ⟨.move1 a₀ Q, .move2B b₀ Q', rfl, (hget_b₀ h0.2.2.2.1).symm, fun n hn ↦ ?_⟩
      have h := hmi_star n hn; rw [hmStar] at h; exact h.2.2.2.2.2.1
  let y : ℕ → UnravelAlpha T := fun i ↦
    if i = 2 * k then c₁ else if i = 2 * k + 1 then c₂ else .base (x i)
  refine ⟨y, fun n ↦ ?_, funext fun i ↦ ?_⟩
  · let N := max n (n₀ + 1)
    have hNτ : seqPrefix y N ∈ τ.tree := by
      rw [liftWord_seqPrefix]
      exact hlift_all N (le_max_right n (n₀ + 1))
    exact Tree.mem_of_prefix (seqPrefix_prefix_of_le y (le_max_left n (n₀ + 1))) hNτ
  · dsimp only [Function.comp_apply, y]
    split_ifs with h1 h2
    · rw [h1, hc₁]
    · rw [h2, hc₂]
    · rfl

/-- On positions of length `≤ 2 * k`, the pushed-forward Player II strategy `unravelPushTwo τ`
agrees with `τ` under the projection `unravelProj`. -/
lemma unravelPushTwo_agree_le {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    (τ : StrategyTwo (unravelTree T S k)) {s : List (UnravelAlpha T)}
    (hs : s ∈ (unravelTree T S k).tree) (hlen : s.length ≤ 2 * k) :
    s.map unravelProj ∈ (unravelPushTwo τ).tree ↔ s ∈ τ.tree := by
  obtain ⟨htT, hseq⟩ := (unravelNode_le_iff hlen).mp hs
  constructor
  · intro hm
    have hinv := pushTwoInv_of_mem τ hm
    have hbase := hinv.2.1 (by simpa using hlen)
    rwa [← hseq] at hbase
  · intro hsτ
    refine ⟨htT, fun j hj ↦ ?_⟩
    have hj_s : 2 * j + 1 < s.length := by simpa using hj
    have hpre_τ : s.take (2 * j + 1) ∈ τ.tree := Tree.mem_of_prefix (List.take_prefix _ _) hsτ
    have htake_eq : s.take (2 * j + 1) = ((s.map unravelProj).take (2 * j + 1)).map .base := by
      conv_lhs => rw [hseq]
      exact List.map_take.symm
    have hlt_take : ((s.map unravelProj).take (2 * j + 1)).length < 2 * k + 1 := by simp; omega
    have hmove_eq : pushTwoMove τ ((s.map unravelProj).take (2 * j + 1)) =
        unravelProj (stratTwoMove τ (s.take (2 * j + 1))) := by
      simp only [pushTwoMove, hlt_take, ↓reduceDIte, htake_eq]
    rw [hmove_eq, List.getElem_map]
    congr 1
    have hsucc : s.take (2 * j + 1) ++ [s[2 * j + 1]'hj_s] ∈ τ.tree := by
      rw [← List.take_succ_eq_append_getElem hj_s]
      exact Tree.mem_of_prefix (List.take_prefix _ _) hsτ
    exact stratTwoMove_uniq τ hpre_τ ⟨j, by simp [hj_s.le]⟩ hsucc

/-- The Player II strategy pushforward `unravelPushTwo` is Lipschitz: agreement of two strategies
`τ₁, τ₂` on all positions of length `≤ m` implies agreement of their pushforwards on all positions
of length `≤ m`. -/
lemma unravelPushTwo_lipschitz {T : PrunedTree} {S : Descriptive.tree T.Alpha} {k : ℕ}
    {τ₁ τ₂ : StrategyTwo (unravelTree T S k)} {m : ℕ}
    (hagree : ∀ s : List (UnravelAlpha T), s.length ≤ m → (s ∈ τ₁.tree ↔ s ∈ τ₂.tree))
    {t : List T.Alpha} (ht : t.length ≤ m) :
    t ∈ (unravelPushTwo τ₁).tree ↔ t ∈ (unravelPushTwo τ₂).tree := by
  change t ∈ pushTwoMem τ₁ ↔ t ∈ pushTwoMem τ₂
  constructor
  · rintro ⟨htT, hstep⟩
    refine ⟨htT, fun j hj ↦ ?_⟩
    rw [hstep j hj]
    exact pushTwoMove_congr hagree (by simp; omega)
  · rintro ⟨htT, hstep⟩
    refine ⟨htT, fun j hj ↦ ?_⟩
    rw [hstep j hj]
    exact (pushTwoMove_congr hagree (by simp; omega)).symm

end UnravelPushTwo

end Descriptive
