module

public import PaperLib.Computability.CommunicationComplexity.TreeProtocol

/-!
# Half-Duplex Communication Protocols, Adversarial Models, and Local Collapse

Deterministic two-player half-duplex communication protocols in the sense of Hoover, Impagliazzo,
Mihajlin, and Smal, supporting malicious and honest adversaries in silent rounds, global and local
leaf semantics, classical-to-half-duplex simulation, sequential monadic composition, and
local-to-global equivalence for total functions:

1. **Actions, events, and half-duplex trees (`HalfDuplexAction`, `HalfDuplexEvent`,
   `HalfDuplexTree`)**: `stepHalfDuplex`, `HalfDuplexTree.depth`, `HalfDuplexTree.mapLeaves`,
   `HalfDuplexTree.restrict`, `HalfDuplexTree.bind`, `HalfDuplexTree.seq`, `HalfDuplexTree.pi`.
2. **Protocol semantics and complexity (`HalfDuplexProtocol`)**: `HalfDuplexProtocol.runPair`,
   `HalfDuplexProtocol.runGlobal`, `HalfDuplexProtocol.runLocal`, `ComputesMalicious`,
   `ComputesHonest`, `ComputesLocalMalicious`, `ComputesLocalHonest`, `HasHalfDuplexComplexity`,
   `HasHonestHalfDuplexComplexity`, `HasLocalHalfDuplexComplexity`,
   `HasLocalHonestHalfDuplexComplexity`, `halfDuplexComplexity`, `honestHalfDuplexComplexity`,
   `localHalfDuplexComplexity`, `localHonestHalfDuplexComplexity`.
3. **Simulation and local-to-global equivalence**: `CommTree.toHalfDuplex`,
   `halfDuplexComplexity_le_classicalComplexity`,
   `honestHalfDuplexComplexity_le_halfDuplexComplexity`,
   `hasLocalHalfDuplexComplexity_iff_hasHalfDuplexComplexity_total`,
   `localHalfDuplexComplexity_eq_halfDuplexComplexity_total`,
   `hasLocalHonestHalfDuplexComplexity_iff_hasHonestHalfDuplexComplexity_total`,
   `localHonestHalfDuplexComplexity_eq_honestHalfDuplexComplexity_total`.
4. **Benchmarks and separation witnesses**: constants (`0`), two-value lower bounds (`≥ 1`), and
   a concrete 1-round half-duplex witness exhibiting spent, normal, and simultaneous-send behavior.

## References

* Mikhail Dektiarev, Nikolay Vereshchagin, *Half-duplex communication complexity with adversary
  can be less than the classical communication complexity*, arXiv:2405.16881 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CommunicationComplexity

variable {X Y Z Λ Λ' ΛA ΛB ΛA' ΛB' X' Y' : Type*}

/-! ### Half-Duplex Actions, Events, and Trees -/

/-- Local round action chosen by a player in a half-duplex communication protocol. -/
inductive HalfDuplexAction where
  /-- Transmit a single bit (`false` or `true`) over the half-duplex channel. -/
  | send (bit : Bool)
  /-- Listen to the half-duplex channel during the current round. -/
  | receive
  deriving DecidableEq, Repr

/-- Edge label (observed channel event) branching out of an internal node in a half-duplex tree. -/
inductive HalfDuplexEvent where
  /-- The player chose `send bit` during the round. -/
  | sent (bit : Bool)
  /-- The player chose `receive` and observed `bit` from the channel or adversary. -/
  | received (bit : Bool)
  deriving DecidableEq, Repr

/-- Underlying action determined uniquely by an observed half-duplex channel event. -/
def HalfDuplexEvent.toAction : HalfDuplexEvent → HalfDuplexAction
  | .sent b => .send b
  | .received _ => .receive
lemma HalfDuplexEvent.toAction_def (e : HalfDuplexEvent) :
    e.toAction = match e with | .sent b => .send b | .received _ => .receive := by
  cases e <;> rfl
@[simp, grind =] lemma HalfDuplexEvent.toAction_sent (b : Bool) :
    (HalfDuplexEvent.sent b).toAction = .send b := rfl
@[simp, grind =] lemma HalfDuplexEvent.toAction_received (b : Bool) :
    (HalfDuplexEvent.received b).toAction = .receive := rfl

/-- Pair of channel events experienced by Alice and Bob in one round under actions `(a, b)` and
adversary silent-round choice `adv`. -/
def stepHalfDuplex (a b : HalfDuplexAction) (adv : Bool × Bool) :
    HalfDuplexEvent × HalfDuplexEvent :=
  match a, b with
  | .send i, .receive => (.sent i, .received i)
  | .receive, .send j => (.received j, .sent j)
  | .send i, .send j => (.sent i, .sent j)
  | .receive, .receive => (.received adv.1, .received adv.2)

lemma stepHalfDuplex_def (a b : HalfDuplexAction) (adv : Bool × Bool) :
    stepHalfDuplex a b adv = match a, b with
      | .send i, .receive => (.sent i, .received i)
      | .receive, .send j => (.received j, .sent j)
      | .send i, .send j => (.sent i, .sent j)
      | .receive, .receive => (.received adv.1, .received adv.2) := rfl
@[simp, grind =] lemma stepHalfDuplex_send_receive (i : Bool) (adv : Bool × Bool) :
    stepHalfDuplex (.send i) .receive adv = (.sent i, .received i) := rfl
@[simp, grind =] lemma stepHalfDuplex_receive_send (j : Bool) (adv : Bool × Bool) :
    stepHalfDuplex .receive (.send j) adv = (.received j, .sent j) := rfl
@[simp, grind =] lemma stepHalfDuplex_send_send (i j : Bool) (adv : Bool × Bool) :
    stepHalfDuplex (.send i) (.send j) adv = (.sent i, .sent j) := rfl
@[simp, grind =] lemma stepHalfDuplex_receive_receive (adv : Bool × Bool) :
    stepHalfDuplex .receive .receive adv = (.received adv.1, .received adv.2) := rfl

@[simp, grind =] lemma toAction_fst_stepHalfDuplex (a b : HalfDuplexAction) (adv : Bool × Bool) :
    (stepHalfDuplex a b adv).1.toAction = a := by cases a <;> cases b <;> rfl
@[simp, grind =] lemma toAction_snd_stepHalfDuplex (a b : HalfDuplexAction) (adv : Bool × Bool) :
    (stepHalfDuplex a b adv).2.toAction = b := by cases a <;> cases b <;> rfl

/-- Single-player rooted $4$-ary decision tree for a half-duplex communication protocol on input
domain `X` with leaf labels in `Λ`. -/
inductive HalfDuplexTree (X Λ : Type*) where
  /-- Terminal leaf node labeled by `label : Λ`. -/
  | leaf (label : Λ)
  /-- Internal round node choosing an action from `x : X` and branching on all $4$ events. -/
  | node (decideAction : X → HalfDuplexAction)
      (onEvent : HalfDuplexEvent → HalfDuplexTree X Λ)

/-- Worst-case number of rounds (height) of a half-duplex tree. -/
def HalfDuplexTree.depth : HalfDuplexTree X Λ → ℕ
  | .leaf _ => 0
  | .node _ c => 1 + max (max (c (.sent false)).depth (c (.sent true)).depth)
      (max (c (.received false)).depth (c (.received true)).depth)
lemma HalfDuplexTree.depth_def (T : HalfDuplexTree X Λ) : T.depth = match T with
  | .leaf _ => 0
  | .node _ c => 1 + max (max (c (.sent false)).depth (c (.sent true)).depth)
      (max (c (.received false)).depth (c (.received true)).depth) := by
  cases T <;> rfl
@[simp, grind =] lemma HalfDuplexTree.depth_leaf (l : Λ) :
    (HalfDuplexTree.leaf l : HalfDuplexTree X Λ).depth = 0 := rfl
@[simp, grind =] lemma HalfDuplexTree.depth_node (d : X → HalfDuplexAction)
    (c : HalfDuplexEvent → HalfDuplexTree X Λ) :
    (HalfDuplexTree.node d c).depth = 1 + max (max (c (.sent false)).depth (c (.sent true)).depth)
      (max (c (.received false)).depth (c (.received true)).depth) := rfl

lemma HalfDuplexTree.depth_onEvent_le {d : X → HalfDuplexAction}
    {c : HalfDuplexEvent → HalfDuplexTree X Λ} (e : HalfDuplexEvent) :
    (c e).depth + 1 ≤ (HalfDuplexTree.node d c).depth := by
  rw [HalfDuplexTree.depth_node]
  cases e with
  | sent b => cases b <;> omega
  | received b => cases b <;> omega

/-- Relabel all leaves of a half-duplex tree via `φ : Λ → Λ'`. -/
def HalfDuplexTree.mapLeaves : HalfDuplexTree X Λ → (Λ → Λ') → HalfDuplexTree X Λ'
  | .leaf l, φ => .leaf (φ l)
  | .node d c, φ => .node d (fun e ↦ (c e).mapLeaves φ)
lemma HalfDuplexTree.mapLeaves_def (T : HalfDuplexTree X Λ) (φ : Λ → Λ') :
    T.mapLeaves φ = match T with
      | .leaf l => .leaf (φ l)
      | .node d c => .node d (fun e ↦ (c e).mapLeaves φ) := by cases T <;> rfl
@[simp, grind =] lemma HalfDuplexTree.mapLeaves_leaf (l : Λ) (φ : Λ → Λ') :
    (HalfDuplexTree.leaf l : HalfDuplexTree X Λ).mapLeaves φ = .leaf (φ l) := rfl
@[simp, grind =] lemma HalfDuplexTree.mapLeaves_node (d : X → HalfDuplexAction)
    (c : HalfDuplexEvent → HalfDuplexTree X Λ) (φ : Λ → Λ') :
    (HalfDuplexTree.node d c).mapLeaves φ = .node d (fun e ↦ (c e).mapLeaves φ) := rfl
@[simp, grind =] lemma HalfDuplexTree.depth_mapLeaves (T : HalfDuplexTree X Λ) (φ : Λ → Λ') :
    (T.mapLeaves φ).depth = T.depth := by
  induction T with
  | leaf _ => simp
  | node d c ih => simp [ih]

/-- Pull back a half-duplex tree along `ι : X' → X`. -/
def HalfDuplexTree.restrict : HalfDuplexTree X Λ → (X' → X) → HalfDuplexTree X' Λ
  | .leaf l, _ => .leaf l
  | .node d c, ι => .node (d ∘ ι) (fun e ↦ (c e).restrict ι)
lemma HalfDuplexTree.restrict_def (T : HalfDuplexTree X Λ) (ι : X' → X) :
    T.restrict ι = match T with
      | .leaf l => .leaf l
      | .node d c => .node (d ∘ ι) (fun e ↦ (c e).restrict ι) := by cases T <;> rfl
@[simp, grind =] lemma HalfDuplexTree.restrict_leaf (l : Λ) (ι : X' → X) :
    (HalfDuplexTree.leaf l : HalfDuplexTree X Λ).restrict ι = .leaf l := rfl
@[simp, grind =] lemma HalfDuplexTree.restrict_node (d : X → HalfDuplexAction)
    (c : HalfDuplexEvent → HalfDuplexTree X Λ) (ι : X' → X) :
    (HalfDuplexTree.node d c).restrict ι = .node (d ∘ ι) (fun e ↦ (c e).restrict ι) := rfl
@[simp, grind =] lemma HalfDuplexTree.depth_restrict (T : HalfDuplexTree X Λ) (ι : X' → X) :
    (T.restrict ι).depth = T.depth := by
  induction T with
  | leaf _ => simp
  | node d c ih => simp [ih]

/-- Sequential leaf substitution (monadic bind) replacing each leaf `l` with `k l`. -/
def HalfDuplexTree.bind : HalfDuplexTree X Λ → (Λ → HalfDuplexTree X Λ') → HalfDuplexTree X Λ'
  | .leaf l, k => k l
  | .node d c, k => .node d (fun e ↦ (c e).bind k)
lemma HalfDuplexTree.bind_def (T : HalfDuplexTree X Λ) (k : Λ → HalfDuplexTree X Λ') :
    T.bind k = match T with
      | .leaf l => k l
      | .node d c => .node d (fun e ↦ (c e).bind k) := by cases T <;> rfl
@[simp, grind =] lemma HalfDuplexTree.bind_leaf (l : Λ) (k : Λ → HalfDuplexTree X Λ') :
    (HalfDuplexTree.leaf l : HalfDuplexTree X Λ).bind k = k l := rfl
@[simp, grind =] lemma HalfDuplexTree.bind_node (d : X → HalfDuplexAction)
    (c : HalfDuplexEvent → HalfDuplexTree X Λ) (k : Λ → HalfDuplexTree X Λ') :
    (HalfDuplexTree.node d c).bind k = .node d (fun e ↦ (c e).bind k) := rfl

lemma HalfDuplexTree.depth_bind_le (T : HalfDuplexTree X Λ) (k : Λ → HalfDuplexTree X Λ')
    {d₂ : ℕ} (hk : ∀ l, (k l).depth ≤ d₂) : (T.bind k).depth ≤ T.depth + d₂ := by
  induction T with
  | leaf l => simpa using hk l
  | node d c ih =>
    simp only [bind_node, depth_node]
    have hsf := ih (.sent false)
    have hst := ih (.sent true)
    have hrf := ih (.received false)
    have hrt := ih (.received true)
    omega

/-- Sequential product of two half-duplex trees on `X`. -/
def HalfDuplexTree.seq (T₁ : HalfDuplexTree X Λ) (T₂ : HalfDuplexTree X Λ') :
    HalfDuplexTree X (Λ × Λ') :=
  T₁.bind (fun a ↦ T₂.mapLeaves (fun b ↦ (a, b)))
lemma HalfDuplexTree.seq_def (T₁ : HalfDuplexTree X Λ) (T₂ : HalfDuplexTree X Λ') :
    T₁.seq T₂ = T₁.bind (fun a ↦ T₂.mapLeaves (fun b ↦ (a, b))) := rfl
lemma HalfDuplexTree.depth_seq_le (T₁ : HalfDuplexTree X Λ) (T₂ : HalfDuplexTree X Λ') :
    (T₁.seq T₂).depth ≤ T₁.depth + T₂.depth :=
  T₁.depth_bind_le _ fun _ ↦ by simp

/-- Sequential composition of an `n`-tuple of half-duplex trees along `Fin n → X`. -/
def HalfDuplexTree.pi {X Λ : ℕ → Type*} :
    ∀ {n : ℕ}, (∀ i : Fin n, HalfDuplexTree (X i) (Λ i)) →
      HalfDuplexTree (∀ i : Fin n, X i) (∀ i : Fin n, Λ i)
  | 0, _ => .leaf (fun i ↦ Fin.elim0 i)
  | n + 1, T =>
    ((T 0).restrict (fun x ↦ x 0)).bind fun a₀ ↦
      (@HalfDuplexTree.pi (fun k ↦ X (k + 1)) (fun k ↦ Λ (k + 1)) n
          (fun i ↦ T i.succ)).restrict (fun x i ↦ x i.succ)
        |>.mapLeaves (Fin.cons (α := fun i : Fin (n + 1) ↦ Λ i.val) a₀)

lemma HalfDuplexTree.depth_pi_le {X Λ : ℕ → Type*} :
    ∀ {n : ℕ} (T : ∀ i : Fin n, HalfDuplexTree (X i) (Λ i)),
      (HalfDuplexTree.pi T).depth ≤ ∑ i : Fin n, (T i).depth
  | 0, _ => by simp [HalfDuplexTree.pi]
  | n + 1, T => by
    rw [HalfDuplexTree.pi, Fin.sum_univ_succ]
    refine le_trans (HalfDuplexTree.depth_bind_le _ _ (d₂ := ∑ i : Fin n, (T i.succ).depth)
      fun a₀ ↦ ?_) ?_
    · rw [HalfDuplexTree.depth_mapLeaves, HalfDuplexTree.depth_restrict]
      exact @HalfDuplexTree.depth_pi_le (fun k ↦ X (k + 1)) (fun k ↦ Λ (k + 1)) n
        (fun i ↦ T i.succ)
    · rw [HalfDuplexTree.depth_restrict]

/-! ### Half-Duplex Protocols, Execution, and Complexity -/

/-- A two-player half-duplex communication protocol consists of Alice's tree `alice` and Bob's
tree `bob`. -/
@[ext] structure HalfDuplexProtocol (X Y ΛA ΛB : Type*) where
  /-- Alice's local 4-ary half-duplex decision tree. -/
  alice : HalfDuplexTree X ΛA
  /-- Bob's local 4-ary half-duplex decision tree. -/
  bob : HalfDuplexTree Y ΛB

/-- Worst-case round depth of a half-duplex protocol. -/
def HalfDuplexProtocol.depth (P : HalfDuplexProtocol X Y ΛA ΛB) : ℕ :=
  max P.alice.depth P.bob.depth
lemma HalfDuplexProtocol.depth_def (P : HalfDuplexProtocol X Y ΛA ΛB) :
    P.depth = max P.alice.depth P.bob.depth := rfl

/-- Relabel Alice's and Bob's leaves independently. -/
def HalfDuplexProtocol.mapLeaves (P : HalfDuplexProtocol X Y ΛA ΛB)
    (φA : ΛA → ΛA') (φB : ΛB → ΛB') : HalfDuplexProtocol X Y ΛA' ΛB' where
  alice := P.alice.mapLeaves φA
  bob := P.bob.mapLeaves φB
lemma HalfDuplexProtocol.mapLeaves_def (P : HalfDuplexProtocol X Y ΛA ΛB)
    (φA : ΛA → ΛA') (φB : ΛB → ΛB') :
    P.mapLeaves φA φB = ⟨P.alice.mapLeaves φA, P.bob.mapLeaves φB⟩ := rfl
@[simp, grind =] lemma HalfDuplexProtocol.depth_mapLeaves (P : HalfDuplexProtocol X Y ΛA ΛB)
    (φA : ΛA → ΛA') (φB : ΛB → ΛB') : (P.mapLeaves φA φB).depth = P.depth := by
  simp [HalfDuplexProtocol.depth, HalfDuplexProtocol.mapLeaves]

/-- Pull back a half-duplex protocol along `ιX : X' → X` and `ιY : Y' → Y`. -/
def HalfDuplexProtocol.restrict (P : HalfDuplexProtocol X Y ΛA ΛB)
    (ιX : X' → X) (ιY : Y' → Y) : HalfDuplexProtocol X' Y' ΛA ΛB where
  alice := P.alice.restrict ιX
  bob := P.bob.restrict ιY
lemma HalfDuplexProtocol.restrict_def (P : HalfDuplexProtocol X Y ΛA ΛB)
    (ιX : X' → X) (ιY : Y' → Y) :
    P.restrict ιX ιY = ⟨P.alice.restrict ιX, P.bob.restrict ιY⟩ := rfl
@[simp, grind =] lemma HalfDuplexProtocol.depth_restrict (P : HalfDuplexProtocol X Y ΛA ΛB)
    (ιX : X' → X) (ιY : Y' → Y) : (P.restrict ιX ιY).depth = P.depth := by
  simp [HalfDuplexProtocol.depth, HalfDuplexProtocol.restrict]

/-- Execute `(tA, tB)` from round `r` under adversary stream `adv`, returning the reached leaf pair
and stopping round if both players reach a leaf simultaneously, or `none` if one stops early. -/
def runHalfDuplexStepFrom :
    HalfDuplexTree X ΛA → HalfDuplexTree Y ΛB → (ℕ → Bool × Bool) → ℕ → X → Y →
      Option (ΛA × ΛB × ℕ)
  | .leaf a, .leaf b, _, r, _, _ => some (a, b, r)
  | .leaf _, .node _ _, _, _, _, _ => none
  | .node _ _, .leaf _, _, _, _, _ => none
  | .node fA cA, .node fB cB, adv, r, x, y =>
    let ev := stepHalfDuplex (fA x) (fB y) (adv r)
    runHalfDuplexStepFrom (cA ev.1) (cB ev.2) adv (r + 1) x y

@[simp, grind =] lemma runHalfDuplexStepFrom_leaf_leaf (a : ΛA) (b : ΛB)
    (adv : ℕ → Bool × Bool) (r : ℕ) (x : X) (y : Y) :
    runHalfDuplexStepFrom (.leaf a) (.leaf b) adv r x y = some (a, b, r) := rfl
@[simp, grind =] lemma runHalfDuplexStepFrom_leaf_node (a : ΛA) (fB : Y → HalfDuplexAction)
    (cB : HalfDuplexEvent → HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool) (r : ℕ) (x : X) (y : Y) :
    runHalfDuplexStepFrom (.leaf a) (.node fB cB) adv r x y = none := rfl
@[simp, grind =] lemma runHalfDuplexStepFrom_node_leaf (fA : X → HalfDuplexAction)
    (cA : HalfDuplexEvent → HalfDuplexTree X ΛA) (b : ΛB) (adv : ℕ → Bool × Bool) (r : ℕ) (x : X)
    (y : Y) : runHalfDuplexStepFrom (.node fA cA) (.leaf b) adv r x y = none := rfl
@[simp, grind =] lemma runHalfDuplexStepFrom_node_node (fA : X → HalfDuplexAction)
    (cA : HalfDuplexEvent → HalfDuplexTree X ΛA) (fB : Y → HalfDuplexAction)
    (cB : HalfDuplexEvent → HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool) (r : ℕ) (x : X) (y : Y) :
    runHalfDuplexStepFrom (.node fA cA) (.node fB cB) adv r x y =
      runHalfDuplexStepFrom (cA (stepHalfDuplex (fA x) (fB y) (adv r)).1)
        (cB (stepHalfDuplex (fA x) (fB y) (adv r)).2) adv (r + 1) x y := rfl

lemma runHalfDuplexStepFrom_mapLeaves (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB)
    (φA : ΛA → ΛA') (φB : ΛB → ΛB') (adv : ℕ → Bool × Bool) (r : ℕ) (x : X) (y : Y) :
    runHalfDuplexStepFrom (tA.mapLeaves φA) (tB.mapLeaves φB) adv r x y =
      (runHalfDuplexStepFrom tA tB adv r x y).map (fun t ↦ (φA t.1, φB t.2.1, t.2.2)) := by
  induction tA generalizing tB r with
  | leaf a => cases tB <;> rfl
  | node fA cA ih =>
    cases tB with
    | leaf b => rfl
    | node fB cB =>
      simp only [HalfDuplexTree.mapLeaves_node, runHalfDuplexStepFrom_node_node]
      exact ih _ _ _

lemma runHalfDuplexStepFrom_restrict (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB)
    (ιX : X' → X) (ιY : Y' → Y) (adv : ℕ → Bool × Bool) (r : ℕ) (x' : X') (y' : Y') :
    runHalfDuplexStepFrom (tA.restrict ιX) (tB.restrict ιY) adv r x' y' =
      runHalfDuplexStepFrom tA tB adv r (ιX x') (ιY y') := by
  induction tA generalizing tB r with
  | leaf a => cases tB <;> rfl
  | node fA cA ih =>
    cases tB with
    | leaf b => rfl
    | node fB cB =>
      simp only [HalfDuplexTree.restrict_node, runHalfDuplexStepFrom_node_node,
        Function.comp_apply]
      exact ih _ _ _

lemma runHalfDuplexStepFrom_bind {tA : HalfDuplexTree X ΛA} {tB : HalfDuplexTree Y ΛB}
    {kA : ΛA → HalfDuplexTree X ΛA'} {kB : ΛB → HalfDuplexTree Y ΛB'}
    {adv : ℕ → Bool × Bool} {r r' : ℕ} {x : X} {y : Y} {a : ΛA} {b : ΛB}
    (h : runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r')) :
    runHalfDuplexStepFrom (tA.bind kA) (tB.bind kB) adv r x y =
      runHalfDuplexStepFrom (kA a) (kB b) adv r' x y := by
  induction tA generalizing tB r with
  | leaf a₀ =>
    cases tB with
    | leaf b₀ =>
      simp only [runHalfDuplexStepFrom_leaf_leaf, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | node _ _ => simp at h
  | node fA cA ih =>
    cases tB with
    | leaf _ => simp at h
    | node fB cB =>
      simp only [HalfDuplexTree.bind_node, runHalfDuplexStepFrom_node_node] at h ⊢
      exact ih _ h

/-- Leaf-label pair reached by executing a half-duplex protocol `P` under adversary stream `adv`. -/
def HalfDuplexProtocol.runPair (P : HalfDuplexProtocol X Y ΛA ΛB)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) : Option (ΛA × ΛB) :=
  (runHalfDuplexStepFrom P.alice P.bob adv 0 x y).map (fun t ↦ (t.1, t.2.1))
lemma HalfDuplexProtocol.runPair_def (P : HalfDuplexProtocol X Y ΛA ΛB)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    P.runPair adv x y =
      (runHalfDuplexStepFrom P.alice P.bob adv 0 x y).map (fun t ↦ (t.1, t.2.1)) := rfl

@[simp, grind =] lemma HalfDuplexProtocol.runPair_mapLeaves (P : HalfDuplexProtocol X Y ΛA ΛB)
    (φA : ΛA → ΛA') (φB : ΛB → ΛB') (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    (P.mapLeaves φA φB).runPair adv x y =
      (P.runPair adv x y).map (fun ab ↦ (φA ab.1, φB ab.2)) := by
  simp only [HalfDuplexProtocol.runPair, HalfDuplexProtocol.mapLeaves,
    runHalfDuplexStepFrom_mapLeaves, Option.map_map]
  rfl

@[simp, grind =] lemma HalfDuplexProtocol.runPair_restrict (P : HalfDuplexProtocol X Y ΛA ΛB)
    (ιX : X' → X) (ιY : Y' → Y) (adv : ℕ → Bool × Bool) (x' : X') (y' : Y') :
    (P.restrict ιX ιY).runPair adv x' y' = P.runPair adv (ιX x') (ιY y') := by
  simp only [HalfDuplexProtocol.runPair, HalfDuplexProtocol.restrict,
    runHalfDuplexStepFrom_restrict]

private lemma runHalfDuplexStepFrom_shift {tA : HalfDuplexTree X ΛA} {tB : HalfDuplexTree Y ΛB}
    {adv : ℕ → Bool × Bool} {r₀ s : ℕ} {x : X} {y : Y} :
    runHalfDuplexStepFrom tA tB adv (r₀ + s) x y =
      (runHalfDuplexStepFrom tA tB (fun t ↦ adv (r₀ + t)) s x y).map
        (fun t ↦ (t.1, t.2.1, r₀ + t.2.2)) := by
  induction tA generalizing tB s with
  | leaf a => cases tB <;> rfl
  | node fA cA ih =>
    cases tB with
    | leaf b => rfl
    | node fB cB =>
      simp only [runHalfDuplexStepFrom_node_node]
      simpa [Nat.add_assoc] using ih _ (s := s + 1)

lemma HalfDuplexProtocol.runPair_seq {P₁ : HalfDuplexProtocol X Y ΛA ΛB}
    {P₂ : HalfDuplexProtocol X Y ΛA' ΛB'} {adv : ℕ → Bool × Bool} {x : X} {y : Y}
    {a₁ : ΛA} {b₁ : ΛB} {r₁ : ℕ}
    (h₁ : runHalfDuplexStepFrom P₁.alice P₁.bob adv 0 x y = some (a₁, b₁, r₁)) :
    (⟨P₁.alice.seq P₂.alice, P₁.bob.seq P₂.bob⟩ :
        HalfDuplexProtocol X Y (ΛA × ΛA') (ΛB × ΛB')).runPair adv x y =
      (P₂.runPair (fun t ↦ adv (r₁ + t)) x y).map (fun ab₂ ↦ ((a₁, ab₂.1), (b₁, ab₂.2))) := by
  simp only [HalfDuplexProtocol.runPair, HalfDuplexTree.seq]
  rw [runHalfDuplexStepFrom_bind h₁, runHalfDuplexStepFrom_mapLeaves]
  have h0 := @runHalfDuplexStepFrom_shift _ _ _ _ P₂.alice P₂.bob adv r₁ 0 x y
  simp only [Nat.add_zero] at h0
  rw [h0]
  cases runHalfDuplexStepFrom P₂.alice P₂.bob (fun t ↦ adv (r₁ + t)) 0 x y <;> rfl

/-- Sequential $n$-fold product of half-duplex protocols along `Fin n → X` and `Fin n → Y`. -/
def HalfDuplexProtocol.pi {X Y ΛA ΛB : ℕ → Type*} {n : ℕ}
    (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i)) :
    HalfDuplexProtocol (∀ i : Fin n, X i) (∀ i : Fin n, Y i)
      (∀ i : Fin n, ΛA i) (∀ i : Fin n, ΛB i) where
  alice := HalfDuplexTree.pi (fun i ↦ (P i).alice)
  bob := HalfDuplexTree.pi (fun i ↦ (P i).bob)

lemma HalfDuplexProtocol.depth_pi_le {X Y ΛA ΛB : ℕ → Type*} {n : ℕ}
    (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i)) :
    (HalfDuplexProtocol.pi P).depth ≤ ∑ i : Fin n, (P i).depth := by
  rw [HalfDuplexProtocol.depth_def, HalfDuplexProtocol.pi]
  refine max_le ?_ ?_
  · exact (HalfDuplexTree.depth_pi_le _).trans (Finset.sum_le_sum fun i _ ↦ le_max_left _ _)
  · exact (HalfDuplexTree.depth_pi_le _).trans (Finset.sum_le_sum fun i _ ↦ le_max_right _ _)

private lemma runPair_pi_step (Advs : Set (ℕ → Bool × Bool))
    (hShift : ∀ r adv, adv ∈ Advs → (fun t ↦ adv (r + t)) ∈ Advs) :
    ∀ (n : ℕ) {X Y ΛA ΛB : ℕ → Type*}
      (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i))
      (adv : ℕ → Bool × Bool), adv ∈ Advs →
      ∀ (x : ∀ i : Fin n, X i) (y : ∀ i : Fin n, Y i)
        (a : ∀ i : Fin n, ΛA i) (b : ∀ i : Fin n, ΛB i),
      (∀ (i : Fin n) (adv' : ℕ → Bool × Bool),
        adv' ∈ Advs → (P i).runPair adv' (x i) (y i) = some (a i, b i)) →
      ∃ r, runHalfDuplexStepFrom (HalfDuplexProtocol.pi P).alice (HalfDuplexProtocol.pi P).bob
        adv 0 x y = some (a, b, r) := by
  intro n; induction n with
  | zero =>
    intro X Y ΛA ΛB P adv _ x y a b _
    refine ⟨0, ?_⟩
    simp only [HalfDuplexProtocol.pi, HalfDuplexTree.pi, runHalfDuplexStepFrom_leaf_leaf,
      Option.some.injEq, Prod.mk.injEq, and_true]
    exact ⟨funext fun i ↦ Fin.elim0 i, funext fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro X Y ΛA ΛB P adv hadv x y a b hall
    have h0 : ∃ r₀, runHalfDuplexStepFrom ((P 0).alice.restrict (fun x ↦ x 0))
        ((P 0).bob.restrict (fun y ↦ y 0)) adv 0 x y = some (a 0, b 0, r₀) := by
      rw [runHalfDuplexStepFrom_restrict]
      have hP0 := hall 0 adv hadv
      rw [HalfDuplexProtocol.runPair_def] at hP0
      cases hrun : runHalfDuplexStepFrom (P 0).alice (P 0).bob adv 0 (x 0) (y 0) with
      | none => rw [hrun] at hP0; simp at hP0
      | some t =>
        rcases t with ⟨a₀, b₀, r₀⟩
        simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP0
        exact ⟨r₀, by simp [hP0]⟩
    rcases h0 with ⟨r₀, hr₀⟩
    obtain ⟨r₁, hr₁⟩ := @ih (fun k ↦ X (k + 1)) (fun k ↦ Y (k + 1))
      (fun k ↦ ΛA (k + 1)) (fun k ↦ ΛB (k + 1)) (fun i ↦ P i.succ) (fun t ↦ adv (r₀ + t))
      (hShift r₀ adv hadv) (fun i ↦ x i.succ) (fun i ↦ y i.succ) (fun i ↦ a i.succ)
      (fun i ↦ b i.succ) (fun i adv' hadv' ↦ hall i.succ adv' hadv')
    refine ⟨r₀ + r₁, ?_⟩
    simp only [HalfDuplexProtocol.pi, HalfDuplexTree.pi]
    rw [runHalfDuplexStepFrom_bind hr₀, runHalfDuplexStepFrom_mapLeaves,
      runHalfDuplexStepFrom_restrict]
    have hsh := @runHalfDuplexStepFrom_shift _ _ _ _
      (@HalfDuplexTree.pi (fun k ↦ X (k + 1)) (fun k ↦ ΛA (k + 1)) n fun i ↦ (P i.succ).alice)
      (@HalfDuplexTree.pi (fun k ↦ Y (k + 1)) (fun k ↦ ΛB (k + 1)) n fun i ↦ (P i.succ).bob)
      adv r₀ 0 (fun i ↦ x i.succ) (fun i ↦ y i.succ)
    simp only [Nat.add_zero] at hsh
    rw [hsh]
    change Option.map _ (Option.map _ (runHalfDuplexStepFrom
      (@HalfDuplexProtocol.pi (fun k ↦ X (k + 1)) (fun k ↦ Y (k + 1))
        (fun k ↦ ΛA (k + 1)) (fun k ↦ ΛB (k + 1)) n fun i ↦ P i.succ).alice
      (@HalfDuplexProtocol.pi (fun k ↦ X (k + 1)) (fun k ↦ Y (k + 1))
        (fun k ↦ ΛA (k + 1)) (fun k ↦ ΛB (k + 1)) n fun i ↦ P i.succ).bob
      (fun t ↦ adv (r₀ + t)) 0 _ _)) = _
    rw [hr₁]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    exact ⟨Fin.cons_self_tail (α := fun i : Fin (n + 1) ↦ ΛA i.val) a,
      Fin.cons_self_tail (α := fun i : Fin (n + 1) ↦ ΛB i.val) b⟩

private lemma runPair_pi_for_advs {X Y ΛA ΛB : ℕ → Type*} (Advs : Set (ℕ → Bool × Bool))
    (hShift : ∀ r adv, adv ∈ Advs → (fun t ↦ adv (r + t)) ∈ Advs)
    {n : ℕ} (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i))
    (adv : ℕ → Bool × Bool) (hadv : adv ∈ Advs)
    (x : ∀ i : Fin n, X i) (y : ∀ i : Fin n, Y i)
    (a : ∀ i : Fin n, ΛA i) (b : ∀ i : Fin n, ΛB i)
    (hall : ∀ (i : Fin n) (adv' : ℕ → Bool × Bool),
      adv' ∈ Advs → (P i).runPair adv' (x i) (y i) = some (a i, b i)) :
    (HalfDuplexProtocol.pi P).runPair adv x y = some (a, b) := by
  rcases runPair_pi_step Advs hShift n P adv hadv x y a b hall with ⟨r, hr⟩
  simp [HalfDuplexProtocol.runPair_def, hr]

lemma HalfDuplexProtocol.runPair_pi {X Y ΛA ΛB : ℕ → Type*} {n : ℕ}
    (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i))
    (adv : ℕ → Bool × Bool) (x : ∀ i : Fin n, X i) (y : ∀ i : Fin n, Y i)
    (a : ∀ i : Fin n, ΛA i) (b : ∀ i : Fin n, ΛB i)
    (hall : ∀ (i : Fin n) (adv' : ℕ → Bool × Bool),
      (P i).runPair adv' (x i) (y i) = some (a i, b i)) :
    (HalfDuplexProtocol.pi P).runPair adv x y = some (a, b) :=
  runPair_pi_for_advs Set.univ (fun _ _ _ ↦ trivial) P adv trivial x y a b
    (fun i adv' _ ↦ hall i adv')

lemma HalfDuplexProtocol.runPair_pi_honest {X Y ΛA ΛB : ℕ → Type*} {n : ℕ}
    (P : ∀ i : Fin n, HalfDuplexProtocol (X i) (Y i) (ΛA i) (ΛB i))
    (adv : ℕ → Bool) (x : ∀ i : Fin n, X i) (y : ∀ i : Fin n, Y i)
    (a : ∀ i : Fin n, ΛA i) (b : ∀ i : Fin n, ΛB i)
    (hall : ∀ (i : Fin n) (adv' : ℕ → Bool),
      (P i).runPair (fun t ↦ (adv' t, adv' t)) (x i) (y i) = some (a i, b i)) :
    (HalfDuplexProtocol.pi P).runPair (fun t ↦ (adv t, adv t)) x y = some (a, b) := by
  refine runPair_pi_for_advs {adv : ℕ → Bool × Bool | ∀ t, (adv t).1 = (adv t).2}
    (fun r adv hadv t ↦ hadv (r + t)) P (fun t ↦ (adv t, adv t)) (fun _ ↦ rfl) x y a b ?_
  intro i adv' hadv'
  have heq : adv' = fun t ↦ ((adv' t).1, (adv' t).1) :=
    funext fun t ↦ Prod.ext rfl (hadv' t).symm
  rw [heq]
  exact hall i (fun t ↦ (adv' t).1)

/-- Global output of a half-duplex protocol with leaf labels in `Z`. -/
noncomputable def HalfDuplexProtocol.runGlobal (P : HalfDuplexProtocol X Y Z Z)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) : Option Z :=
  match P.runPair adv x y with
  | some (zA, zB) => @ite (Option Z) (zA = zB) (Classical.propDecidable _) (some zA) none
  | none => none

lemma HalfDuplexProtocol.runGlobal_def (P : HalfDuplexProtocol X Y Z Z)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    P.runGlobal adv x y = match P.runPair adv x y with
      | some (zA, zB) => @ite (Option Z) (zA = zB) (Classical.propDecidable _) (some zA) none
      | none => none := rfl

@[simp, grind =] lemma HalfDuplexProtocol.runGlobal_eq_some_iff
    (P : HalfDuplexProtocol X Y Z Z) (adv : ℕ → Bool × Bool) (x : X) (y : Y) (z : Z) :
    P.runGlobal adv x y = some z ↔ P.runPair adv x y = some (z, z) := by
  classical
  cases h : P.runPair adv x y with
  | none => simp [HalfDuplexProtocol.runGlobal_def, h]
  | some p =>
    rcases p with ⟨zA, zB⟩
    simp only [HalfDuplexProtocol.runGlobal_def, h]
    split_ifs with heq
    · subst heq; simp only [Option.some.injEq, Prod.mk.injEq, iff_self_and]
      exact fun hz ↦ hz
    · constructor
      · intro hnone; cases hnone
      · intro heq'; rcases Prod.mk.inj (Option.some.inj heq') with ⟨rfl, rfl⟩; exact (heq rfl).elim

@[simp, grind =] lemma HalfDuplexProtocol.runGlobal_restrict (P : HalfDuplexProtocol X Y Z Z)
    (ιX : X' → X) (ιY : Y' → Y) (adv : ℕ → Bool × Bool) (x' : X') (y' : Y') :
    (P.restrict ιX ιY).runGlobal adv x' y' = P.runGlobal adv (ιX x') (ιY y') := by
  classical
  simp only [HalfDuplexProtocol.runGlobal_def, HalfDuplexProtocol.runPair_restrict]

/-- Local output of a local half-duplex protocol with predictor leaf labels `(X → Z, Y → Z)`. -/
noncomputable def HalfDuplexProtocol.runLocal
    (P : HalfDuplexProtocol X Y (X → Z) (Y → Z)) (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    Option Z :=
  match P.runPair adv x y with
  | some (p, q) => @ite (Option Z) (p x = q y) (Classical.propDecidable _) (some (p x)) none
  | none => none

lemma HalfDuplexProtocol.runLocal_def (P : HalfDuplexProtocol X Y (X → Z) (Y → Z))
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    P.runLocal adv x y = match P.runPair adv x y with
      | some (p, q) => @ite (Option Z) (p x = q y) (Classical.propDecidable _) (some (p x)) none
      | none => none := rfl

@[simp, grind =] lemma HalfDuplexProtocol.runLocal_eq_some_iff
    (P : HalfDuplexProtocol X Y (X → Z) (Y → Z)) (adv : ℕ → Bool × Bool) (x : X) (y : Y)
    (z : Z) :
    P.runLocal adv x y = some z ↔
      ∃ p q, P.runPair adv x y = some (p, q) ∧ p x = z ∧ q y = z := by
  classical
  cases h : P.runPair adv x y with
  | none => simp [HalfDuplexProtocol.runLocal_def, h]
  | some pq =>
    rcases pq with ⟨p, q⟩
    simp only [HalfDuplexProtocol.runLocal_def, h]
    split_ifs with heq
    · constructor
      · intro hz; exact ⟨p, q, rfl, Option.some.inj hz, heq.symm.trans (Option.some.inj hz)⟩
      · rintro ⟨p', q', hpq, hpx, _⟩
        rcases Option.some.inj hpq with ⟨rfl, rfl⟩; exact congrArg some hpx
    · constructor
      · intro hz; simp at hz
      · rintro ⟨p', q', hpq, hpx, hqy⟩
        rcases Option.some.inj hpq with ⟨rfl, rfl⟩; exact heq (hpx.trans hqy.symm)

@[simp, grind =] lemma HalfDuplexProtocol.runLocal_restrict
    (P : HalfDuplexProtocol X Y (X → Z) (Y → Z)) (ιX : X' → X) (ιY : Y' → Y)
    (adv : ℕ → Bool × Bool) (x' : X') (y' : Y') :
    (P.mapLeaves (fun p x'' ↦ p (ιX x'')) (fun q y'' ↦ q (ιY y'')) |>.restrict ιX ιY).runLocal
        adv x' y' =
      P.runLocal adv (ιX x') (ιY y') := by
  classical
  simp only [HalfDuplexProtocol.runLocal_def, HalfDuplexProtocol.runPair_restrict,
    HalfDuplexProtocol.runPair_mapLeaves]
  cases P.runPair adv (ιX x') (ιY y') with
  | none => rfl
  | some pq => rfl

/-- Lift a global half-duplex protocol to a local one with constant predictors at every leaf. -/
def HalfDuplexProtocol.toLocal (P : HalfDuplexProtocol X Y Z Z) :
    HalfDuplexProtocol X Y (X → Z) (Y → Z) :=
  P.mapLeaves (fun z _ ↦ z) (fun z _ ↦ z)
lemma HalfDuplexProtocol.toLocal_def (P : HalfDuplexProtocol X Y Z Z) :
    P.toLocal = P.mapLeaves (fun z _ ↦ z) (fun z _ ↦ z) := rfl
@[simp, grind =] lemma HalfDuplexProtocol.depth_toLocal (P : HalfDuplexProtocol X Y Z Z) :
    P.toLocal.depth = P.depth := P.depth_mapLeaves _ _
@[simp, grind =] lemma HalfDuplexProtocol.runLocal_toLocal (P : HalfDuplexProtocol X Y Z Z)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    P.toLocal.runLocal adv x y = P.runGlobal adv x y := by
  classical
  simp only [HalfDuplexProtocol.toLocal, HalfDuplexProtocol.runLocal_def,
    HalfDuplexProtocol.runGlobal_def, HalfDuplexProtocol.runPair_mapLeaves]
  cases P.runPair adv x y <;> rfl

/-- `P` computes `f` against every malicious adversary. -/
def HalfDuplexProtocol.ComputesMalicious (P : HalfDuplexProtocol X Y Z Z)
    (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runGlobal adv x y = some z
lemma HalfDuplexProtocol.computesMalicious_def (P : HalfDuplexProtocol X Y Z Z)
    (f : X × Y → Option Z) : P.ComputesMalicious f =
      ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runGlobal adv x y = some z := rfl
@[simp, grind =] lemma HalfDuplexProtocol.computesMalicious_iff
    {P : HalfDuplexProtocol X Y Z Z} {f : X × Y → Option Z} :
    P.ComputesMalicious f ↔
      ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runGlobal adv x y = some z := Iff.rfl

/-- `P` computes `f` against every honest adversary (same bit sent to Alice and Bob in each silent
round). -/
def HalfDuplexProtocol.ComputesHonest (P : HalfDuplexProtocol X Y Z Z)
    (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool, P.runGlobal (fun t ↦ (adv t, adv t)) x y = some z
lemma HalfDuplexProtocol.computesHonest_def (P : HalfDuplexProtocol X Y Z Z)
    (f : X × Y → Option Z) : P.ComputesHonest f =
      ∀ x y z, f (x, y) = some z →
        ∀ adv : ℕ → Bool, P.runGlobal (fun t ↦ (adv t, adv t)) x y = some z := rfl
@[simp, grind =] lemma HalfDuplexProtocol.computesHonest_iff
    {P : HalfDuplexProtocol X Y Z Z} {f : X × Y → Option Z} :
    P.ComputesHonest f ↔ ∀ x y z, f (x, y) = some z →
      ∀ adv : ℕ → Bool, P.runGlobal (fun t ↦ (adv t, adv t)) x y = some z := Iff.rfl

lemma HalfDuplexProtocol.ComputesMalicious.computesHonest {P : HalfDuplexProtocol X Y Z Z}
    {f : X × Y → Option Z} (h : P.ComputesMalicious f) : P.ComputesHonest f :=
  fun x y z hz adv ↦ h x y z hz (fun t ↦ (adv t, adv t))

/-- `P` locally computes `f` against every malicious adversary. -/
def HalfDuplexProtocol.ComputesLocalMalicious (P : HalfDuplexProtocol X Y (X → Z) (Y → Z))
    (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runLocal adv x y = some z
lemma HalfDuplexProtocol.computesLocalMalicious_def
    (P : HalfDuplexProtocol X Y (X → Z) (Y → Z)) (f : X × Y → Option Z) :
    P.ComputesLocalMalicious f =
      ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runLocal adv x y = some z := rfl
@[simp, grind =] lemma HalfDuplexProtocol.computesLocalMalicious_iff
    {P : HalfDuplexProtocol X Y (X → Z) (Y → Z)} {f : X × Y → Option Z} :
    P.ComputesLocalMalicious f ↔
      ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool × Bool, P.runLocal adv x y = some z := Iff.rfl

/-- `P` locally computes `f` against every honest adversary. -/
def HalfDuplexProtocol.ComputesLocalHonest (P : HalfDuplexProtocol X Y (X → Z) (Y → Z))
    (f : X × Y → Option Z) : Prop :=
  ∀ x y z, f (x, y) = some z → ∀ adv : ℕ → Bool, P.runLocal (fun t ↦ (adv t, adv t)) x y = some z
lemma HalfDuplexProtocol.computesLocalHonest_def
    (P : HalfDuplexProtocol X Y (X → Z) (Y → Z)) (f : X × Y → Option Z) :
    P.ComputesLocalHonest f = ∀ x y z, f (x, y) = some z →
      ∀ adv : ℕ → Bool, P.runLocal (fun t ↦ (adv t, adv t)) x y = some z := rfl
@[simp, grind =] lemma HalfDuplexProtocol.computesLocalHonest_iff
    {P : HalfDuplexProtocol X Y (X → Z) (Y → Z)} {f : X × Y → Option Z} :
    P.ComputesLocalHonest f ↔ ∀ x y z, f (x, y) = some z →
      ∀ adv : ℕ → Bool, P.runLocal (fun t ↦ (adv t, adv t)) x y = some z := Iff.rfl

lemma HalfDuplexProtocol.ComputesLocalMalicious.computesLocalHonest
    {P : HalfDuplexProtocol X Y (X → Z) (Y → Z)} {f : X × Y → Option Z}
    (h : P.ComputesLocalMalicious f) : P.ComputesLocalHonest f :=
  fun x y z hz adv ↦ h x y z hz (fun t ↦ (adv t, adv t))

/-- Predicate asserting that `f` has half-duplex complexity (malicious adversary) at most `d`. -/
def HasHalfDuplexComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesMalicious f
lemma hasHalfDuplexComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasHalfDuplexComplexity f d =
      ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesMalicious f := rfl
@[simp, grind =] lemma hasHalfDuplexComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasHalfDuplexComplexity f d ↔
      ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesMalicious f := Iff.rfl
lemma HasHalfDuplexComplexity.mono {f : X × Y → Option Z} {d₁ d₂ : ℕ}
    (h : HasHalfDuplexComplexity f d₁) (hd : d₁ ≤ d₂) : HasHalfDuplexComplexity f d₂ :=
  let ⟨P, hPd, hP⟩ := h; ⟨P, hPd.trans hd, hP⟩
lemma HasHalfDuplexComplexity.comp {f : X × Y → Option Z} {d : ℕ}
    (h : HasHalfDuplexComplexity f d) (ιX : X' → X) (ιY : Y' → Y) :
    HasHalfDuplexComplexity (fun p ↦ f (ιX p.1, ιY p.2)) d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨P.restrict ιX ιY, by simpa using hPd, fun x' y' z hz adv ↦ by
    simpa using hP (ιX x') (ιY y') z hz adv⟩

/-- Predicate asserting that `f` has half-duplex complexity with honest adversary at most `d`. -/
def HasHonestHalfDuplexComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesHonest f
lemma hasHonestHalfDuplexComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasHonestHalfDuplexComplexity f d =
      ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesHonest f := rfl
@[simp, grind =] lemma hasHonestHalfDuplexComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasHonestHalfDuplexComplexity f d ↔
      ∃ P : HalfDuplexProtocol X Y Z Z, P.depth ≤ d ∧ P.ComputesHonest f := Iff.rfl
lemma HasHonestHalfDuplexComplexity.mono {f : X × Y → Option Z} {d₁ d₂ : ℕ}
    (h : HasHonestHalfDuplexComplexity f d₁) (hd : d₁ ≤ d₂) :
    HasHonestHalfDuplexComplexity f d₂ :=
  let ⟨P, hPd, hP⟩ := h; ⟨P, hPd.trans hd, hP⟩
lemma HasHonestHalfDuplexComplexity.comp {f : X × Y → Option Z} {d : ℕ}
    (h : HasHonestHalfDuplexComplexity f d) (ιX : X' → X) (ιY : Y' → Y) :
    HasHonestHalfDuplexComplexity (fun p ↦ f (ιX p.1, ιY p.2)) d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨P.restrict ιX ιY, by simpa using hPd, fun x' y' z hz adv ↦ by
    simpa using hP (ιX x') (ιY y') z hz adv⟩
theorem HasHalfDuplexComplexity.hasHonestHalfDuplexComplexity {f : X × Y → Option Z} {d : ℕ}
    (h : HasHalfDuplexComplexity f d) : HasHonestHalfDuplexComplexity f d :=
  let ⟨P, hPd, hP⟩ := h; ⟨P, hPd, hP.computesHonest⟩

/-- Sequential composition of malicious half-duplex protocols for total coordinate functions
`f i : X i × Y i → Z i` achieves complexity at most `∑ i, d i`. -/
theorem HasHalfDuplexComplexity.pi {X Y Z : ℕ → Type*} {n : ℕ}
    {f : ∀ i : Fin n, X i × Y i → Z i} {d : Fin n → ℕ}
    (h : ∀ i : Fin n, HasHalfDuplexComplexity (some ∘ f i) (d i)) :
    HasHalfDuplexComplexity
      (some ∘ fun p : (∀ i : Fin n, X i) × (∀ i : Fin n, Y i) ↦ fun i ↦ f i (p.1 i, p.2 i))
      (∑ i : Fin n, d i) := by
  choose P hPd hP using h
  refine ⟨HalfDuplexProtocol.pi P, (HalfDuplexProtocol.depth_pi_le P).trans
    (Finset.sum_le_sum fun i _ ↦ hPd i), fun x y z hz adv ↦ ?_⟩
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff]
  have hz' : (fun i ↦ f i (x i, y i)) = z := Option.some.inj hz
  subst hz'
  refine HalfDuplexProtocol.runPair_pi P adv x y _ _ fun i adv' ↦ ?_
  rw [← HalfDuplexProtocol.runGlobal_eq_some_iff]
  exact hP i (x i) (y i) (f i (x i, y i)) rfl adv'

/-- Sequential composition of honest-adversary half-duplex protocols for total coordinate functions
`f i : X i × Y i → Z i` achieves honest complexity at most `∑ i, d i`. -/
theorem HasHonestHalfDuplexComplexity.pi {X Y Z : ℕ → Type*} {n : ℕ}
    {f : ∀ i : Fin n, X i × Y i → Z i} {d : Fin n → ℕ}
    (h : ∀ i : Fin n, HasHonestHalfDuplexComplexity (some ∘ f i) (d i)) :
    HasHonestHalfDuplexComplexity
      (some ∘ fun p : (∀ i : Fin n, X i) × (∀ i : Fin n, Y i) ↦ fun i ↦ f i (p.1 i, p.2 i))
      (∑ i : Fin n, d i) := by
  choose P hPd hP using h
  refine ⟨HalfDuplexProtocol.pi P, (HalfDuplexProtocol.depth_pi_le P).trans
    (Finset.sum_le_sum fun i _ ↦ hPd i), fun x y z hz adv ↦ ?_⟩
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff]
  have hz' : (fun i ↦ f i (x i, y i)) = z := Option.some.inj hz
  subst hz'
  refine HalfDuplexProtocol.runPair_pi_honest P adv x y _ _ fun i adv' ↦ ?_
  rw [← HalfDuplexProtocol.runGlobal_eq_some_iff]
  exact hP i (x i) (y i) (f i (x i, y i)) rfl adv'

/-- Predicate asserting that `f` has local half-duplex complexity (malicious adversary) at most `d`.
-/
def HasLocalHalfDuplexComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalMalicious f
lemma hasLocalHalfDuplexComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasLocalHalfDuplexComplexity f d =
      ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalMalicious f :=
  rfl
@[simp, grind =] lemma hasLocalHalfDuplexComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasLocalHalfDuplexComplexity f d ↔
      ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalMalicious f :=
  Iff.rfl
theorem HasHalfDuplexComplexity.hasLocalHalfDuplexComplexity {f : X × Y → Option Z} {d : ℕ}
    (h : HasHalfDuplexComplexity f d) : HasLocalHalfDuplexComplexity f d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨P.toLocal, by simpa using hPd, fun x y z hz adv ↦ by simpa using hP x y z hz adv⟩

/-- Predicate asserting that `f` has local half-duplex complexity with honest adversary at most `d`.
-/
def HasLocalHonestHalfDuplexComplexity (f : X × Y → Option Z) (d : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalHonest f
lemma hasLocalHonestHalfDuplexComplexity_def (f : X × Y → Option Z) (d : ℕ) :
    HasLocalHonestHalfDuplexComplexity f d =
      ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalHonest f := rfl
@[simp, grind =] lemma hasLocalHonestHalfDuplexComplexity_iff {f : X × Y → Option Z} {d : ℕ} :
    HasLocalHonestHalfDuplexComplexity f d ↔
      ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧ P.ComputesLocalHonest f :=
  Iff.rfl
theorem HasHonestHalfDuplexComplexity.hasLocalHonestHalfDuplexComplexity {f : X × Y → Option Z}
    {d : ℕ} (h : HasHonestHalfDuplexComplexity f d) : HasLocalHonestHalfDuplexComplexity f d :=
  let ⟨P, hPd, hP⟩ := h
  ⟨P.toLocal, by simpa using hPd, fun x y z hz adv ↦ by simpa using hP x y z hz adv⟩

/-- Half-duplex complexity of `f` against a malicious adversary (defaults to `0` if unbounded). -/
noncomputable def halfDuplexComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasHalfDuplexComplexity f d}
lemma halfDuplexComplexity_def (f : X × Y → Option Z) :
    halfDuplexComplexity f = sInf {d | HasHalfDuplexComplexity f d} := rfl
lemma halfDuplexComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasHalfDuplexComplexity f d) : halfDuplexComplexity f ≤ d := Nat.sInf_le h
lemma le_halfDuplexComplexity_of_forall_not {f : X × Y → Option Z} {b d₀ : ℕ}
    (hEx : HasHalfDuplexComplexity f d₀) (hLow : ∀ d < b, ¬ HasHalfDuplexComplexity f d) :
    b ≤ halfDuplexComplexity f :=
  le_csInf ⟨d₀, hEx⟩ fun d hd ↦ by by_contra hlt; exact hLow d (Nat.lt_of_not_ge hlt) hd

/-- Half-duplex complexity of `f` against an honest adversary (defaults to `0` if unbounded). -/
noncomputable def honestHalfDuplexComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasHonestHalfDuplexComplexity f d}
lemma honestHalfDuplexComplexity_def (f : X × Y → Option Z) :
    honestHalfDuplexComplexity f = sInf {d | HasHonestHalfDuplexComplexity f d} := rfl
lemma honestHalfDuplexComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasHonestHalfDuplexComplexity f d) : honestHalfDuplexComplexity f ≤ d := Nat.sInf_le h
lemma le_honestHalfDuplexComplexity_of_forall_not {f : X × Y → Option Z} {b d₀ : ℕ}
    (hEx : HasHonestHalfDuplexComplexity f d₀)
    (hLow : ∀ d < b, ¬ HasHonestHalfDuplexComplexity f d) : b ≤ honestHalfDuplexComplexity f :=
  le_csInf ⟨d₀, hEx⟩ fun d hd ↦ by by_contra hlt; exact hLow d (Nat.lt_of_not_ge hlt) hd

/-- Local half-duplex complexity of `f` against a malicious adversary (defaults to `0` if
unbounded). -/
noncomputable def localHalfDuplexComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasLocalHalfDuplexComplexity f d}
lemma localHalfDuplexComplexity_def (f : X × Y → Option Z) :
    localHalfDuplexComplexity f = sInf {d | HasLocalHalfDuplexComplexity f d} := rfl
lemma localHalfDuplexComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasLocalHalfDuplexComplexity f d) : localHalfDuplexComplexity f ≤ d := Nat.sInf_le h

/-- Local half-duplex complexity of `f` against an honest adversary (defaults to `0` if
unbounded). -/
noncomputable def localHonestHalfDuplexComplexity (f : X × Y → Option Z) : ℕ :=
  sInf {d | HasLocalHonestHalfDuplexComplexity f d}
lemma localHonestHalfDuplexComplexity_def (f : X × Y → Option Z) :
    localHonestHalfDuplexComplexity f = sInf {d | HasLocalHonestHalfDuplexComplexity f d} := rfl
lemma localHonestHalfDuplexComplexity_le_of_exists {f : X × Y → Option Z} {d : ℕ}
    (h : HasLocalHonestHalfDuplexComplexity f d) :
    localHonestHalfDuplexComplexity f ≤ d := Nat.sInf_le h

/-- Honest-adversary half-duplex complexity never exceeds malicious-adversary complexity whenever
a finite-depth malicious protocol exists. -/
theorem honestHalfDuplexComplexity_le_halfDuplexComplexity {f : X × Y → Option Z}
    (hEx : ∃ d, HasHalfDuplexComplexity f d) :
    honestHalfDuplexComplexity f ≤ halfDuplexComplexity f :=
  let ⟨d₀, hd₀⟩ := hEx
  le_csInf ⟨d₀, hd₀⟩ fun _ hd ↦
    honestHalfDuplexComplexity_le_of_exists hd.hasHonestHalfDuplexComplexity

/-! ### Classical-to-Half-Duplex Embedding -/

/-- Alice's half-duplex simulation tree extracted from a classical communication tree. -/
def CommTree.toHalfDuplexTreeAlice : CommTree X Y Λ → HalfDuplexTree X Λ
  | .leaf l => .leaf l
  | .alice d z o => .node (fun x ↦ .send (d x)) fun e ↦ match e with
      | .sent false | .received false => z.toHalfDuplexTreeAlice
      | .sent true | .received true => o.toHalfDuplexTreeAlice
  | .bob _ z o => .node (fun _ ↦ .receive) fun e ↦ match e with
      | .sent false | .received false => z.toHalfDuplexTreeAlice
      | .sent true | .received true => o.toHalfDuplexTreeAlice

/-- Bob's half-duplex simulation tree extracted from a classical communication tree. -/
def CommTree.toHalfDuplexTreeBob : CommTree X Y Λ → HalfDuplexTree Y Λ
  | .leaf l => .leaf l
  | .alice _ z o => .node (fun _ ↦ .receive) fun e ↦ match e with
      | .sent false | .received false => z.toHalfDuplexTreeBob
      | .sent true | .received true => o.toHalfDuplexTreeBob
  | .bob d z o => .node (fun y ↦ .send (d y)) fun e ↦ match e with
      | .sent false | .received false => z.toHalfDuplexTreeBob
      | .sent true | .received true => o.toHalfDuplexTreeBob

@[simp, grind =] lemma CommTree.depth_toHalfDuplexTreeAlice (P : CommTree X Y Λ) :
    P.toHalfDuplexTreeAlice.depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ z o ihz iho =>
    simp only [toHalfDuplexTreeAlice, HalfDuplexTree.depth_node, depth_alice, ihz, iho]; omega
  | bob _ z o ihz iho =>
    simp only [toHalfDuplexTreeAlice, HalfDuplexTree.depth_node, depth_bob, ihz, iho]; omega

@[simp, grind =] lemma CommTree.depth_toHalfDuplexTreeBob (P : CommTree X Y Λ) :
    P.toHalfDuplexTreeBob.depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ z o ihz iho =>
    simp only [toHalfDuplexTreeBob, HalfDuplexTree.depth_node, depth_alice, ihz, iho]; omega
  | bob _ z o ihz iho =>
    simp only [toHalfDuplexTreeBob, HalfDuplexTree.depth_node, depth_bob, ihz, iho]; omega

/-- Canonical embedding of a classical communication tree `P` as a half-duplex protocol of the
same depth with no silent or spent rounds. -/
def CommTree.toHalfDuplex (P : CommTree X Y Z) : HalfDuplexProtocol X Y Z Z where
  alice := P.toHalfDuplexTreeAlice
  bob := P.toHalfDuplexTreeBob
lemma CommTree.toHalfDuplex_def (P : CommTree X Y Z) :
    P.toHalfDuplex = ⟨P.toHalfDuplexTreeAlice, P.toHalfDuplexTreeBob⟩ := rfl
@[simp, grind =] lemma CommTree.depth_toHalfDuplex (P : CommTree X Y Z) :
    P.toHalfDuplex.depth = P.depth := by simp [HalfDuplexProtocol.depth, CommTree.toHalfDuplex]

private lemma runHalfDuplexStepFrom_toHalfDuplex (P : CommTree X Y Z) (adv : ℕ → Bool × Bool)
    (r : ℕ) (x : X) (y : Y) :
    ∃ r', runHalfDuplexStepFrom P.toHalfDuplexTreeAlice P.toHalfDuplexTreeBob adv r x y =
      some (P.reachLabel x y, P.reachLabel x y, r') := by
  induction P generalizing r with
  | leaf l => exact ⟨r, rfl⟩
  | alice d z o ihz iho =>
    simp only [CommTree.toHalfDuplexTreeAlice, CommTree.toHalfDuplexTreeBob,
      runHalfDuplexStepFrom_node_node, stepHalfDuplex_send_receive, CommTree.reachLabel_alice]
    cases d x <;> [exact ihz _; exact iho _]
  | bob d z o ihz iho =>
    simp only [CommTree.toHalfDuplexTreeAlice, CommTree.toHalfDuplexTreeBob,
      runHalfDuplexStepFrom_node_node, stepHalfDuplex_receive_send, CommTree.reachLabel_bob]
    cases d y <;> [exact ihz _; exact iho _]

@[simp, grind =] lemma CommTree.runGlobal_toHalfDuplex (P : CommTree X Y Z)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    P.toHalfDuplex.runGlobal adv x y = some (P.runGlobal x y) := by
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def,
    CommTree.toHalfDuplex]
  obtain ⟨r', hr'⟩ := runHalfDuplexStepFrom_toHalfDuplex P adv 0 x y
  simp [hr', CommTree.runGlobal_eq]

/-- Every classical communication tree of depth $\le d$ converts to a malicious half-duplex
protocol of depth $\le d$. -/
theorem HasClassicalComplexity.hasHalfDuplexComplexity {f : X × Y → Option Z} {d : ℕ}
    (h : HasClassicalComplexity f d) : HasHalfDuplexComplexity f d := by
  rcases h with ⟨P, hPd, hP⟩
  refine ⟨P.toHalfDuplex, by simpa using hPd, fun x y z hz adv ↦ ?_⟩
  rw [CommTree.runGlobal_toHalfDuplex, hP x y z hz]

/-- Half-duplex complexity never exceeds classical complexity whenever a finite-depth classical
tree exists. -/
theorem halfDuplexComplexity_le_classicalComplexity {f : X × Y → Option Z}
    (hEx : ∃ d, HasClassicalComplexity f d) :
    halfDuplexComplexity f ≤ classicalComplexity f :=
  let ⟨d₀, hd₀⟩ := hEx
  le_csInf ⟨d₀, hd₀⟩ fun _ hd ↦ halfDuplexComplexity_le_of_exists hd.hasHalfDuplexComplexity

/-! ### Finite-Branching Operational Verification -/

/-- Decidable recursive check verifying whether `(tA, tB)` terminates synchronously with equal
leaf label `z` on `(x, y)` against every malicious adversary. -/
def HalfDuplexTree.alwaysOutputsMalicious [DecidableEq Z] (z : Z) :
    HalfDuplexTree X Z → HalfDuplexTree Y Z → X → Y → Bool
  | .leaf a, .leaf b, _, _ => decide (a = z ∧ b = z)
  | .leaf _, .node _ _, _, _ | .node _ _, .leaf _, _, _ => false
  | .node fA cA, .node fB cB, x, y =>
    match fA x, fB y with
    | .send i, .receive => (cA (.sent i)).alwaysOutputsMalicious z (cB (.received i)) x y
    | .receive, .send j => (cA (.received j)).alwaysOutputsMalicious z (cB (.sent j)) x y
    | .send i, .send j => (cA (.sent i)).alwaysOutputsMalicious z (cB (.sent j)) x y
    | .receive, .receive =>
      (cA (.received false)).alwaysOutputsMalicious z (cB (.received false)) x y &&
      (cA (.received false)).alwaysOutputsMalicious z (cB (.received true)) x y &&
      (cA (.received true)).alwaysOutputsMalicious z (cB (.received false)) x y &&
      (cA (.received true)).alwaysOutputsMalicious z (cB (.received true)) x y

/-- Decidable recursive check verifying whether `(tA, tB)` terminates synchronously with equal
leaf label `z` on `(x, y)` against every honest adversary. -/
def HalfDuplexTree.alwaysOutputsHonest [DecidableEq Z] (z : Z) :
    HalfDuplexTree X Z → HalfDuplexTree Y Z → X → Y → Bool
  | .leaf a, .leaf b, _, _ => decide (a = z ∧ b = z)
  | .leaf _, .node _ _, _, _ | .node _ _, .leaf _, _, _ => false
  | .node fA cA, .node fB cB, x, y =>
    match fA x, fB y with
    | .send i, .receive => (cA (.sent i)).alwaysOutputsHonest z (cB (.received i)) x y
    | .receive, .send j => (cA (.received j)).alwaysOutputsHonest z (cB (.sent j)) x y
    | .send i, .send j => (cA (.sent i)).alwaysOutputsHonest z (cB (.sent j)) x y
    | .receive, .receive =>
      (cA (.received false)).alwaysOutputsHonest z (cB (.received false)) x y &&
      (cA (.received true)).alwaysOutputsHonest z (cB (.received true)) x y

private lemma exists_step_of_alwaysOutputsMalicious [DecidableEq Z] {z : Z} :
    ∀ {tA : HalfDuplexTree X Z} {tB : HalfDuplexTree Y Z} {x : X} {y : Y}
      (adv : ℕ → Bool × Bool) (r : ℕ),
      tA.alwaysOutputsMalicious z tB x y = true →
      ∃ r', runHalfDuplexStepFrom tA tB adv r x y = some (z, z, r')
  | .leaf _, .leaf _, _, _, _, r, h => by
    simp only [HalfDuplexTree.alwaysOutputsMalicious, decide_eq_true_eq] at h
    exact ⟨r, by simp [h.1, h.2]⟩
  | .leaf _, .node _ _, _, _, _, _, h => by simp [HalfDuplexTree.alwaysOutputsMalicious] at h
  | .node _ _, .leaf _, _, _, _, _, h => by simp [HalfDuplexTree.alwaysOutputsMalicious] at h
  | .node fA _, .node fB _, x, y, adv, r, h => by
    simp only [HalfDuplexTree.alwaysOutputsMalicious] at h
    simp only [runHalfDuplexStepFrom_node_node]
    cases ha : fA x <;> cases hb : fB y <;> rw [ha, hb] at h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h
    · simp only [Bool.and_eq_true] at h
      cases b1 : (adv r).1 <;> cases b2 : (adv r).2
      · simpa [ha, hb, b1, b2] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h.1.1.1
      · simpa [ha, hb, b1, b2] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h.1.1.2
      · simpa [ha, hb, b1, b2] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h.1.2
      · simpa [ha, hb, b1, b2] using exists_step_of_alwaysOutputsMalicious adv (r + 1) h.2

private lemma exists_step_of_alwaysOutputsHonest [DecidableEq Z] {z : Z} :
    ∀ {tA : HalfDuplexTree X Z} {tB : HalfDuplexTree Y Z} {x : X} {y : Y}
      (adv : ℕ → Bool) (r : ℕ),
      tA.alwaysOutputsHonest z tB x y = true →
      ∃ r', runHalfDuplexStepFrom tA tB (fun t ↦ (adv t, adv t)) r x y = some (z, z, r')
  | .leaf _, .leaf _, _, _, _, r, h => by
    simp only [HalfDuplexTree.alwaysOutputsHonest, decide_eq_true_eq] at h
    exact ⟨r, by simp [h.1, h.2]⟩
  | .leaf _, .node _ _, _, _, _, _, h => by simp [HalfDuplexTree.alwaysOutputsHonest] at h
  | .node _ _, .leaf _, _, _, _, _, h => by simp [HalfDuplexTree.alwaysOutputsHonest] at h
  | .node fA _, .node fB _, x, y, adv, r, h => by
    simp only [HalfDuplexTree.alwaysOutputsHonest] at h
    simp only [runHalfDuplexStepFrom_node_node]
    cases ha : fA x <;> cases hb : fB y <;> rw [ha, hb] at h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsHonest adv (r + 1) h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsHonest adv (r + 1) h
    · simpa [ha, hb] using exists_step_of_alwaysOutputsHonest adv (r + 1) h
    · simp only [Bool.and_eq_true] at h
      cases b : adv r
      · simpa [ha, hb, b] using exists_step_of_alwaysOutputsHonest adv (r + 1) h.1
      · simpa [ha, hb, b] using exists_step_of_alwaysOutputsHonest adv (r + 1) h.2

/-- Soundness of `alwaysOutputsMalicious`: `P.runGlobal adv x y = some z` for every malicious
adversary `adv`. -/
theorem HalfDuplexProtocol.runGlobal_eq_some_of_alwaysOutputsMalicious [DecidableEq Z]
    (P : HalfDuplexProtocol X Y Z Z) {x : X} {y : Y} {z : Z}
    (h : P.alice.alwaysOutputsMalicious z P.bob x y = true) (adv : ℕ → Bool × Bool) :
    P.runGlobal adv x y = some z := by
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def]
  obtain ⟨r', hr'⟩ := exists_step_of_alwaysOutputsMalicious adv 0 h; simp [hr']

/-- Soundness of `alwaysOutputsHonest`: `P.runGlobal (fun t ↦ (adv t, adv t)) x y = some z` for
every honest adversary `adv`. -/
theorem HalfDuplexProtocol.runGlobal_eq_some_of_alwaysOutputsHonest [DecidableEq Z]
    (P : HalfDuplexProtocol X Y Z Z) {x : X} {y : Y} {z : Z}
    (h : P.alice.alwaysOutputsHonest z P.bob x y = true) (adv : ℕ → Bool) :
    P.runGlobal (fun t ↦ (adv t, adv t)) x y = some z := by
  rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def]
  obtain ⟨r', hr'⟩ := exists_step_of_alwaysOutputsHonest adv 0 h; simp [hr']

/-! ### Local-to-Global Equivalence for Total Functions -/

private def HalfDuplexTree.reachesPath :
    HalfDuplexTree X Λ → List HalfDuplexEvent → X → Prop
  | .leaf _, [], _ => True
  | .node d c, e :: es, x => d x = e.toAction ∧ (c e).reachesPath es x
  | _, _, _ => False

private def HalfDuplexTree.leafLabelAt :
    HalfDuplexTree X Λ → List HalfDuplexEvent → Option Λ
  | .leaf l, [] => some l
  | .node _ c, e :: es => (c e).leafLabelAt es
  | _, _ => none

private def aliceEventsFrom :
    HalfDuplexTree X ΛA → HalfDuplexTree Y ΛB → (ℕ → Bool × Bool) → ℕ → X → Y →
      List HalfDuplexEvent
  | .node fA cA, .node fB cB, adv, r, x, y =>
    let ev := stepHalfDuplex (fA x) (fB y) (adv r)
    ev.1 :: aliceEventsFrom (cA ev.1) (cB ev.2) adv (r + 1) x y
  | _, _, _, _, _, _ => []

private def bobEventsFrom :
    HalfDuplexTree X ΛA → HalfDuplexTree Y ΛB → (ℕ → Bool × Bool) → ℕ → X → Y →
      List HalfDuplexEvent
  | .node fA cA, .node fB cB, adv, r, x, y =>
    let ev := stepHalfDuplex (fA x) (fB y) (adv r)
    ev.2 :: bobEventsFrom (cA ev.1) (cB ev.2) adv (r + 1) x y
  | _, _, _, _, _, _ => []

private lemma leafLabelAt_aliceEventsFrom :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x : X) (y : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tA.leafLabelAt (aliceEventsFrom tA tB adv r x y) = some a
  | .leaf _, .leaf _, _, _, _, _, _, _, _, h => by
    simp only [runHalfDuplexStepFrom_leaf_leaf, Option.some.injEq, Prod.mk.injEq] at h
    simp [aliceEventsFrom, HalfDuplexTree.leafLabelAt, h.1]
  | .leaf _, .node _ _, _, _, _, _, _, _, _, h | .node _ _, .leaf _, _, _, _, _, _, _, _, h => by
    simp at h
  | .node _ _, .node _ _, adv, r, x, y, _, _, _, h =>
    leafLabelAt_aliceEventsFrom _ _ adv (r + 1) x y (by simpa using h)

private lemma leafLabelAt_bobEventsFrom :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x : X) (y : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tB.leafLabelAt (bobEventsFrom tA tB adv r x y) = some b
  | .leaf _, .leaf _, _, _, _, _, _, _, _, h => by
    simp only [runHalfDuplexStepFrom_leaf_leaf, Option.some.injEq, Prod.mk.injEq] at h
    simp [bobEventsFrom, HalfDuplexTree.leafLabelAt, h.2.1]
  | .leaf _, .node _ _, _, _, _, _, _, _, _, h | .node _ _, .leaf _, _, _, _, _, _, _, _, h => by
    simp at h
  | .node _ _, .node _ _, adv, r, x, y, _, _, _, h =>
    leafLabelAt_bobEventsFrom _ _ adv (r + 1) x y (by simpa using h)

private lemma reachesPath_aliceEventsFrom :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x : X) (y : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tA.reachesPath (aliceEventsFrom tA tB adv r x y) x
  | .leaf _, .leaf _, _, _, _, _, _, _, _, _ => trivial
  | .leaf _, .node _ _, _, _, _, _, _, _, _, h | .node _ _, .leaf _, _, _, _, _, _, _, _, h => by
    simp at h
  | .node _ _, .node _ _, adv, r, x, y, _, _, _, h =>
    ⟨(toAction_fst_stepHalfDuplex _ _ _).symm,
      reachesPath_aliceEventsFrom _ _ adv (r + 1) x y (by simpa using h)⟩

private lemma reachesPath_bobEventsFrom :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x : X) (y : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tB.reachesPath (bobEventsFrom tA tB adv r x y) y
  | .leaf _, .leaf _, _, _, _, _, _, _, _, _ => trivial
  | .leaf _, .node _ _, _, _, _, _, _, _, _, h | .node _ _, .leaf _, _, _, _, _, _, _, _, h => by
    simp at h
  | .node _ _, .node _ _, adv, r, x, y, _, _, _, h =>
    ⟨(toAction_snd_stepHalfDuplex _ _ _).symm,
      reachesPath_bobEventsFrom _ _ adv (r + 1) x y (by simpa using h)⟩

private lemma runHalfDuplexStepFrom_eq_of_reachesPath_alice :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x x' : X) (y : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tA.reachesPath (aliceEventsFrom tA tB adv r x y) x' →
      runHalfDuplexStepFrom tA tB adv r x' y = some (a, b, r')
  | .leaf _, .leaf _, _, _, _, _, _, _, _, _, h, _ => h
  | .leaf _, .node _ _, _, _, _, _, _, _, _, _, h, _
  | .node _ _, .leaf _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | .node _ _, .node _ _, adv, r, x, x', y, _, _, _, h, ⟨hd, hrest⟩ => by
    simp only [toAction_fst_stepHalfDuplex] at hd
    simp only [runHalfDuplexStepFrom_node_node] at h ⊢; rw [hd]
    exact runHalfDuplexStepFrom_eq_of_reachesPath_alice _ _ adv (r + 1) x x' y h hrest

private lemma runHalfDuplexStepFrom_eq_of_reachesPath_bob :
    ∀ (tA : HalfDuplexTree X ΛA) (tB : HalfDuplexTree Y ΛB) (adv : ℕ → Bool × Bool)
      (r : ℕ) (x : X) (y y' : Y) {a : ΛA} {b : ΛB} {r' : ℕ},
      runHalfDuplexStepFrom tA tB adv r x y = some (a, b, r') →
      tB.reachesPath (bobEventsFrom tA tB adv r x y) y' →
      runHalfDuplexStepFrom tA tB adv r x y' = some (a, b, r')
  | .leaf _, .leaf _, _, _, _, _, _, _, _, _, h, _ => h
  | .leaf _, .node _ _, _, _, _, _, _, _, _, _, h, _
  | .node _ _, .leaf _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | .node _ _, .node _ _, adv, r, x, y, y', _, _, _, h, ⟨hd, hrest⟩ => by
    simp only [toAction_snd_stepHalfDuplex] at hd
    simp only [runHalfDuplexStepFrom_node_node] at h ⊢; rw [hd]
    exact runHalfDuplexStepFrom_eq_of_reachesPath_bob _ _ adv (r + 1) x y y' h hrest

private noncomputable def relabelTreeByPath [Nonempty Z]
    (W : List HalfDuplexEvent → Option X) :
    HalfDuplexTree X (X → Z) → List HalfDuplexEvent → HalfDuplexTree X Z
  | .leaf p, revπ =>
    match W revπ.reverse with
    | some x₀ => .leaf (p x₀)
    | none => .leaf (Classical.arbitrary Z)
  | .node d c, revπ => .node d (fun e ↦ relabelTreeByPath W (c e) (e :: revπ))

private lemma depth_relabelTreeByPath [Nonempty Z] (W : List HalfDuplexEvent → Option X)
    (T : HalfDuplexTree X (X → Z)) (revπ : List HalfDuplexEvent) :
    (relabelTreeByPath W T revπ).depth = T.depth := by
  induction T generalizing revπ with
  | leaf p => dsimp only [relabelTreeByPath]; cases W revπ.reverse <;> rfl
  | node d c ih => simp [relabelTreeByPath, ih]

private lemma run_relabel_step [Nonempty Z]
    (WA : List HalfDuplexEvent → Option X) (WB : List HalfDuplexEvent → Option Y)
    (adv : ℕ → Bool × Bool) (x : X) (y : Y) :
    ∀ (tA : HalfDuplexTree X (X → Z)) (tB : HalfDuplexTree Y (Y → Z))
      (revA revB : List HalfDuplexEvent) (r : ℕ) (p : X → Z) (q : Y → Z) (r' : ℕ),
      runHalfDuplexStepFrom tA tB adv r x y = some (p, q, r') →
      ∀ (x₀ : X) (y₀ : Y),
      WA (revA.reverse ++ aliceEventsFrom tA tB adv r x y) = some x₀ →
      WB (revB.reverse ++ bobEventsFrom tA tB adv r x y) = some y₀ →
      runHalfDuplexStepFrom (relabelTreeByPath WA tA revA)
        (relabelTreeByPath WB tB revB) adv r x y = some (p x₀, q y₀, r')
  | .leaf _, .leaf _, revA, revB, _, _, _, _, h, x₀, y₀, hWA, hWB => by
    rcases Option.some.inj h with ⟨rfl, rfl, rfl⟩
    simp only [aliceEventsFrom, bobEventsFrom, List.append_nil] at hWA hWB
    simp [relabelTreeByPath, hWA, hWB]
  | .leaf _, .node _ _, _, _, _, _, _, _, h, _, _, _, _
  | .node _ _, .leaf _, _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | .node _ _, .node _ _, revA, revB, r, p, q, r', h, x₀, y₀, hWA, hWB => by
    simp only [runHalfDuplexStepFrom_node_node] at h
    simp only [aliceEventsFrom, bobEventsFrom] at hWA hWB
    rw [List.append_cons, ← List.reverse_cons] at hWA hWB
    exact run_relabel_step WA WB adv x y _ _ _ _ (r + 1) p q r' h x₀ y₀ hWA hWB

private lemma local_to_global_total_for_advs [Nonempty Z]
    (Advs : Set (ℕ → Bool × Bool)) (f : X × Y → Z) {d : ℕ}
    (hLoc : ∃ P : HalfDuplexProtocol X Y (X → Z) (Y → Z), P.depth ≤ d ∧
      ∀ x y adv, adv ∈ Advs → P.runLocal adv x y = some (f (x, y))) :
    ∃ Q : HalfDuplexProtocol X Y Z Z, Q.depth ≤ d ∧
      ∀ x y adv, adv ∈ Advs → Q.runGlobal adv x y = some (f (x, y)) := by
  classical
  rcases hLoc with ⟨P, hPd, hP⟩
  let WA : List HalfDuplexEvent → Option X := fun π ↦
    if h : ∃ (x : X) (y : Y) (adv : ℕ → Bool × Bool) (p : X → Z) (q : Y → Z) (r' : ℕ),
        adv ∈ Advs ∧ runHalfDuplexStepFrom P.alice P.bob adv 0 x y = some (p, q, r') ∧
          aliceEventsFrom P.alice P.bob adv 0 x y = π
    then some h.choose else none
  let WB : List HalfDuplexEvent → Option Y := fun π ↦
    if h : ∃ (y : Y) (x : X) (adv : ℕ → Bool × Bool) (p : X → Z) (q : Y → Z) (r' : ℕ),
        adv ∈ Advs ∧ runHalfDuplexStepFrom P.alice P.bob adv 0 x y = some (p, q, r') ∧
          bobEventsFrom P.alice P.bob adv 0 x y = π
    then some h.choose else none
  refine ⟨⟨relabelTreeByPath WA P.alice [], relabelTreeByPath WB P.bob []⟩,
    by simpa [HalfDuplexProtocol.depth, depth_relabelTreeByPath] using hPd, ?_⟩
  intro x y adv hadv
  rcases (HalfDuplexProtocol.runLocal_eq_some_iff P adv x y (f (x, y))).mp (hP x y adv hadv)
    with ⟨p, q, hpq, hpx, hqy⟩
  rw [HalfDuplexProtocol.runPair_def] at hpq
  cases hst : runHalfDuplexStepFrom P.alice P.bob adv 0 x y with
  | none => simp [hst] at hpq
  | some t =>
    rcases t with ⟨p', q', r'⟩
    simp only [hst, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩
    have hExA : ∃ (x₁ : X) (y₁ : Y) (adv₁ : ℕ → Bool × Bool) (p₁ : X → Z) (q₁ : Y → Z)
        (r₁ : ℕ), adv₁ ∈ Advs ∧ runHalfDuplexStepFrom P.alice P.bob adv₁ 0 x₁ y₁ =
          some (p₁, q₁, r₁) ∧
          aliceEventsFrom P.alice P.bob adv₁ 0 x₁ y₁ =
            aliceEventsFrom P.alice P.bob adv 0 x y := ⟨x, y, adv, p', q', r', hadv, hst, rfl⟩
    have hExB : ∃ (y₁ : Y) (x₁ : X) (adv₁ : ℕ → Bool × Bool) (p₁ : X → Z) (q₁ : Y → Z)
        (r₁ : ℕ), adv₁ ∈ Advs ∧ runHalfDuplexStepFrom P.alice P.bob adv₁ 0 x₁ y₁ =
          some (p₁, q₁, r₁) ∧
          bobEventsFrom P.alice P.bob adv₁ 0 x₁ y₁ =
            bobEventsFrom P.alice P.bob adv 0 x y := ⟨y, x, adv, p', q', r', hadv, hst, rfl⟩
    set x₀ := hExA.choose; rcases hExA.choose_spec with ⟨y₀, adv₀, p₀, q₀, r₀, hadv₀, hst₀, hπA⟩
    set y₁ := hExB.choose; rcases hExB.choose_spec with ⟨x₁, adv₁, p₁, q₁, r₁, hadv₁, hst₁, hπB⟩
    have hWA : WA (aliceEventsFrom P.alice P.bob adv 0 x y) = some x₀ := by
      dsimp only [WA]; split_ifs; rfl
    have hWB : WB (bobEventsFrom P.alice P.bob adv 0 x y) = some y₁ := by
      dsimp only [WB]; split_ifs; rfl
    have hcrossA := runHalfDuplexStepFrom_eq_of_reachesPath_alice P.alice P.bob adv₀ 0 x₀ x y₀ hst₀
      (hπA ▸ reachesPath_aliceEventsFrom P.alice P.bob adv 0 x y hst)
    have hcrossB := runHalfDuplexStepFrom_eq_of_reachesPath_bob P.alice P.bob adv₁ 0 x₁ y₁ y hst₁
      (hπB ▸ reachesPath_bobEventsFrom P.alice P.bob adv 0 x y hst)
    rcases (HalfDuplexProtocol.runLocal_eq_some_iff P adv₀ x₀ y₀ _).mp (hP x₀ y₀ adv₀ hadv₀)
      with ⟨p₀', q₀', hpq₀', hp₀'x₀, hq₀'y₀⟩
    rcases (HalfDuplexProtocol.runLocal_eq_some_iff P adv₀ x y₀ _).mp (hP x y₀ adv₀ hadv₀)
      with ⟨p₀'', q₀'', hpq₀'', hp₀''x, hq₀''y₀⟩
    rcases (HalfDuplexProtocol.runLocal_eq_some_iff P adv₁ x₁ y₁ _).mp (hP x₁ y₁ adv₁ hadv₁)
      with ⟨p₁', q₁', hpq₁', hp₁'x₁, hq₁'y₁⟩
    rcases (HalfDuplexProtocol.runLocal_eq_some_iff P adv₁ x₁ y _).mp (hP x₁ y adv₁ hadv₁)
      with ⟨p₁'', q₁'', hpq₁'', hp₁''x₁, hq₁''y⟩
    rw [HalfDuplexProtocol.runPair_def, hst₀] at hpq₀'
    rcases Prod.mk.inj (Option.some.inj hpq₀') with ⟨hp₀_eq, hq₀_eq⟩
    rw [HalfDuplexProtocol.runPair_def, hcrossA] at hpq₀''
    rcases Prod.mk.inj (Option.some.inj hpq₀'') with ⟨hp₀_eq', hq₀_eq'⟩
    rw [HalfDuplexProtocol.runPair_def, hst₁] at hpq₁'
    rcases Prod.mk.inj (Option.some.inj hpq₁') with ⟨hp₁_eq, hq₁_eq⟩
    rw [HalfDuplexProtocol.runPair_def, hcrossB] at hpq₁''
    rcases Prod.mk.inj (Option.some.inj hpq₁'') with ⟨hp₁_eq', hq₁_eq'⟩
    rw [← hp₀_eq] at hp₀'x₀; rw [← hq₀_eq] at hq₀'y₀
    rw [← hp₀_eq'] at hp₀''x; rw [← hq₀_eq'] at hq₀''y₀
    rw [← hp₁_eq] at hp₁'x₁; rw [← hq₁_eq] at hq₁'y₁
    rw [← hp₁_eq'] at hp₁''x₁; rw [← hq₁_eq'] at hq₁''y
    have hp_eq : p' = p₀ := Option.some.inj <|
      (leafLabelAt_aliceEventsFrom P.alice P.bob adv 0 x y hst).symm.trans <|
        hπA ▸ leafLabelAt_aliceEventsFrom P.alice P.bob adv₀ 0 x₀ y₀ hst₀
    have hq_eq : q' = q₁ := Option.some.inj <|
      (leafLabelAt_bobEventsFrom P.alice P.bob adv 0 x y hst).symm.trans <|
        hπB ▸ leafLabelAt_bobEventsFrom P.alice P.bob adv₁ 0 x₁ y₁ hst₁
    have hvalA : p' x₀ = f (x, y) :=
      (congrFun hp_eq x₀).trans <| hp₀'x₀.trans <| hq₀'y₀.symm.trans <|
        hq₀''y₀.trans <| hp₀''x.symm.trans <| (congrFun hp_eq.symm x).trans hpx
    have hvalB : q' y₁ = f (x, y) :=
      (congrFun hq_eq y₁).trans <| hq₁'y₁.trans <| hp₁'x₁.symm.trans <|
        hp₁''x₁.trans <| hq₁''y.symm.trans <| (congrFun hq_eq.symm y).trans hqy
    rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def]
    have hrun := run_relabel_step WA WB adv x y P.alice P.bob [] [] 0 p' q' r' hst x₀ y₁
      (by simpa using hWA) (by simpa using hWB)
    simp [hrun, hvalA, hvalB]

/-- **Local-to-Global Equivalence for Total Functions (Malicious Adversary)**: assuming
`[Nonempty Z]`, a total function `f : X × Y → Z` has local malicious half-duplex complexity $\le d$
iff it has global malicious half-duplex complexity $\le d$. -/
theorem hasLocalHalfDuplexComplexity_iff_hasHalfDuplexComplexity_total [Nonempty Z]
    {f : X × Y → Z} {d : ℕ} :
    HasLocalHalfDuplexComplexity (some ∘ f) d ↔ HasHalfDuplexComplexity (some ∘ f) d := by
  refine ⟨fun ⟨P, hPd, hP⟩ ↦ ?_, HasHalfDuplexComplexity.hasLocalHalfDuplexComplexity⟩
  rcases local_to_global_total_for_advs Set.univ f
    ⟨P, hPd, fun x y adv _ ↦ hP x y (f (x, y)) rfl adv⟩ with ⟨Q, hQd, hQ⟩
  refine ⟨Q, hQd, fun x y z hz adv ↦ ?_⟩
  rw [← Option.some.inj hz]
  exact hQ x y adv trivial

/-- For total functions `f : X × Y → Z` with `[Nonempty Z]`, local and global malicious
half-duplex complexities coincide. -/
theorem localHalfDuplexComplexity_eq_halfDuplexComplexity_total [Nonempty Z] {f : X × Y → Z} :
    localHalfDuplexComplexity (some ∘ f) = halfDuplexComplexity (some ∘ f) := by
  simp only [localHalfDuplexComplexity_def, halfDuplexComplexity_def,
    hasLocalHalfDuplexComplexity_iff_hasHalfDuplexComplexity_total]

/-- **Local-to-Global Equivalence for Total Functions (Honest Adversary)**: assuming
`[Nonempty Z]`, a total function `f : X × Y → Z` has local honest half-duplex complexity $\le d$
iff it has global honest half-duplex complexity $\le d$. -/
theorem hasLocalHonestHalfDuplexComplexity_iff_hasHonestHalfDuplexComplexity_total [Nonempty Z]
    {f : X × Y → Z} {d : ℕ} :
    HasLocalHonestHalfDuplexComplexity (some ∘ f) d ↔
      HasHonestHalfDuplexComplexity (some ∘ f) d := by
  refine ⟨fun ⟨P, hPd, hP⟩ ↦ ?_,
    HasHonestHalfDuplexComplexity.hasLocalHonestHalfDuplexComplexity⟩
  have hres := local_to_global_total_for_advs {adv : ℕ → Bool × Bool | ∀ t, (adv t).1 = (adv t).2}
    f ⟨P, hPd, fun x y adv hadv ↦ by
      have hadv' : adv = fun t ↦ ((adv t).1, (adv t).1) :=
        funext fun t ↦ Prod.ext rfl (hadv t).symm
      rw [hadv']
      exact hP x y (f (x, y)) rfl (fun t ↦ (adv t).1)⟩
  rcases hres with ⟨Q, hQd, hQ⟩
  exact ⟨Q, hQd, fun x y z hz adv ↦ by
    rw [Option.some.inj hz.symm]
    exact hQ x y (fun t ↦ (adv t, adv t)) (fun _ ↦ rfl)⟩

/-- For total functions `f : X × Y → Z` with `[Nonempty Z]`, local and global honest
half-duplex complexities coincide. -/
theorem localHonestHalfDuplexComplexity_eq_honestHalfDuplexComplexity_total [Nonempty Z]
    {f : X × Y → Z} :
    localHonestHalfDuplexComplexity (some ∘ f) = honestHalfDuplexComplexity (some ∘ f) := by
  simp only [localHonestHalfDuplexComplexity_def, honestHalfDuplexComplexity_def,
    hasLocalHonestHalfDuplexComplexity_iff_hasHonestHalfDuplexComplexity_total]

/-! ### Benchmarks and Separation Witnesses -/

/-- Every constant partial function has malicious half-duplex complexity $0$. -/
theorem hasHalfDuplexComplexity_const (z : Z) :
    HasHalfDuplexComplexity (fun _ : X × Y ↦ some z) 0 :=
  (hasClassicalComplexity_const z).hasHalfDuplexComplexity

@[simp] theorem halfDuplexComplexity_const (z : Z) :
    halfDuplexComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero (halfDuplexComplexity_le_of_exists (hasHalfDuplexComplexity_const z))

/-- Every constant partial function has honest-adversary half-duplex complexity $0$. -/
theorem hasHonestHalfDuplexComplexity_const (z : Z) :
    HasHonestHalfDuplexComplexity (fun _ : X × Y ↦ some z) 0 :=
  (hasHalfDuplexComplexity_const z).hasHonestHalfDuplexComplexity

@[simp] theorem honestHalfDuplexComplexity_const (z : Z) :
    honestHalfDuplexComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero
    (honestHalfDuplexComplexity_le_of_exists (hasHonestHalfDuplexComplexity_const z))

theorem hasLocalHalfDuplexComplexity_const (z : Z) :
    HasLocalHalfDuplexComplexity (fun _ : X × Y ↦ some z) 0 :=
  (hasHalfDuplexComplexity_const z).hasLocalHalfDuplexComplexity

@[simp] theorem localHalfDuplexComplexity_const (z : Z) :
    localHalfDuplexComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero
    (localHalfDuplexComplexity_le_of_exists (hasLocalHalfDuplexComplexity_const z))

theorem hasLocalHonestHalfDuplexComplexity_const (z : Z) :
    HasLocalHonestHalfDuplexComplexity (fun _ : X × Y ↦ some z) 0 :=
  (hasHonestHalfDuplexComplexity_const z).hasLocalHonestHalfDuplexComplexity

@[simp] theorem localHonestHalfDuplexComplexity_const (z : Z) :
    localHonestHalfDuplexComplexity (fun _ : X × Y ↦ some z) = 0 :=
  Nat.eq_zero_of_le_zero
    (localHonestHalfDuplexComplexity_le_of_exists (hasLocalHonestHalfDuplexComplexity_const z))

/-- Any partial function attaining two distinct values admits no $0$-round honest-adversary
half-duplex protocol. -/
theorem not_hasHonestHalfDuplexComplexity_zero_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} (h₁ : f p₁ = some z₁) (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) :
    ¬ HasHonestHalfDuplexComplexity f 0 := by
  rintro ⟨P, hPd, hP⟩
  have hAd : P.alice.depth = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hPd)
  have hBd : P.bob.depth = 0 := Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hPd)
  cases ha : P.alice with
  | node d c => simp [ha] at hAd
  | leaf a =>
    cases hb : P.bob with
    | node d c => simp [hb] at hBd
    | leaf b =>
      have hp₁ := hP p₁.1 p₁.2 z₁ h₁ (fun _ ↦ false)
      have hp₂ := hP p₂.1 p₂.2 z₂ h₂ (fun _ ↦ false)
      rw [HalfDuplexProtocol.runGlobal_eq_some_iff, HalfDuplexProtocol.runPair_def, ha, hb]
        at hp₁ hp₂
      simp only [runHalfDuplexStepFrom_leaf_leaf, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hp₁ hp₂
      exact hne (hp₁.1.symm.trans hp₂.1)

/-- Any partial function attaining two distinct values admits no $0$-round malicious half-duplex
protocol. -/
theorem not_hasHalfDuplexComplexity_zero_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} (h₁ : f p₁ = some z₁) (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) :
    ¬ HasHalfDuplexComplexity f 0 :=
  fun h ↦ not_hasHonestHalfDuplexComplexity_zero_of_ne h₁ h₂ hne h.hasHonestHalfDuplexComplexity

/-- Any partial function attaining two distinct values and admitting a finite-depth honest protocol
has honest-adversary half-duplex complexity at least $1$. -/
theorem one_le_honestHalfDuplexComplexity_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} {d₀ : ℕ} (hEx : HasHonestHalfDuplexComplexity f d₀) (h₁ : f p₁ = some z₁)
    (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) : 1 ≤ honestHalfDuplexComplexity f :=
  le_honestHalfDuplexComplexity_of_forall_not hEx fun d hd ↦ by
    obtain rfl : d = 0 := by omega
    exact not_hasHonestHalfDuplexComplexity_zero_of_ne h₁ h₂ hne

/-- Any partial function attaining two distinct values and admitting a finite-depth malicious
protocol has half-duplex complexity at least $1$. -/
theorem one_le_halfDuplexComplexity_of_ne {f : X × Y → Option Z} {p₁ p₂ : X × Y}
    {z₁ z₂ : Z} {d₀ : ℕ} (hEx : HasHalfDuplexComplexity f d₀) (h₁ : f p₁ = some z₁)
    (h₂ : f p₂ = some z₂) (hne : z₁ ≠ z₂) : 1 ≤ halfDuplexComplexity f :=
  le_halfDuplexComplexity_of_forall_not hEx fun d hd ↦ by
    obtain rfl : d = 0 := by omega
    exact not_hasHalfDuplexComplexity_zero_of_ne h₁ h₂ hne

/-- Non-vacuity and non-tautology witness on any `[Nontrivial]` carrier. -/
lemma exists_hasHalfDuplexComplexity_and_not {α : Type*} [Nontrivial α] :
    (∃ f : α × α → Option α, HasHalfDuplexComplexity f 0) ∧
      (∃ f : α × α → Option α, ¬ HasHonestHalfDuplexComplexity f 0) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  exact ⟨⟨fun _ ↦ some u, hasHalfDuplexComplexity_const u⟩, ⟨some ∘ Prod.fst,
    not_hasHonestHalfDuplexComplexity_zero_of_ne (p₁ := (u, u)) (p₂ := (v, u)) rfl rfl hne⟩⟩

/-- Canonical 1-round sample partial function on `Fin 3 × Fin 3` defined on `(0, 0) ↦ false`,
`(1, 1) ↦ true`, and `(1, 2) ↦ true`. -/
def sampleOneRoundPartialFun : Fin 3 × Fin 3 → Option Bool
  | (0, 0) => some false
  | (1, 1) => some true
  | (1, 2) => some true
  | _ => none

lemma sampleOneRoundPartialFun_def (p : Fin 3 × Fin 3) :
    sampleOneRoundPartialFun p = match p with
      | (0, 0) => some false
      | (1, 1) => some true
      | (1, 2) => some true
      | _ => none := rfl

/-- Concrete 1-round half-duplex protocol exhibiting simultaneous-send (`(0, 0)`, `(1, 1)`),
standard send/receive (`(1, 2)`), and silent-round failure (`(2, 2)`). -/
def sampleOneRoundProtocol : HalfDuplexProtocol (Fin 3) (Fin 3) Bool Bool where
  alice := .node (fun x : Fin 3 ↦ match x with
    | 0 => .send false
    | 1 => .send true
    | 2 => .receive) fun e ↦ match e with
    | .sent false | .received false => .leaf false
    | .sent true | .received true => .leaf true
  bob := .node (fun x : Fin 3 ↦ match x with
    | 0 => .send false
    | 1 => .send true
    | 2 => .receive) fun e ↦ match e with
    | .sent false => .leaf false
    | .sent true | .received false | .received true => .leaf true

lemma sampleOneRoundProtocol_depth : sampleOneRoundProtocol.depth = 1 := rfl

/-- `sampleOneRoundProtocol` computes `sampleOneRoundPartialFun` against every malicious
adversary. -/
theorem sampleOneRoundProtocol_computesMalicious :
    sampleOneRoundProtocol.ComputesMalicious sampleOneRoundPartialFun := by
  have hall : ∀ x y : Fin 3, (match sampleOneRoundPartialFun (x, y) with
      | none => true
      | some z =>
        sampleOneRoundProtocol.alice.alwaysOutputsMalicious z sampleOneRoundProtocol.bob x y) =
      true := by decide
  intro x y z hz adv
  have hxy := hall x y
  rw [hz] at hxy
  exact sampleOneRoundProtocol.runGlobal_eq_some_of_alwaysOutputsMalicious hxy adv

/-- The 1-round sample partial function has malicious half-duplex complexity equal to $1$. -/
@[simp] theorem halfDuplexComplexity_sampleOneRoundPartialFun :
    halfDuplexComplexity sampleOneRoundPartialFun = 1 :=
  le_antisymm
    (halfDuplexComplexity_le_of_exists
      ⟨sampleOneRoundProtocol, sampleOneRoundProtocol_depth.le,
        sampleOneRoundProtocol_computesMalicious⟩)
    (one_le_halfDuplexComplexity_of_ne
      ⟨sampleOneRoundProtocol, sampleOneRoundProtocol_depth.le,
        sampleOneRoundProtocol_computesMalicious⟩
      (p₁ := (0, 0)) (p₂ := (1, 1)) rfl rfl Bool.false_ne_true)

/-- On the silent input `(2, 2)` under silent bits `(false, false)`, Alice and Bob disagree and
the global output is `none`. -/
theorem sampleOneRoundProtocol_silent_none :
    sampleOneRoundProtocol.runGlobal (fun _ ↦ (false, false)) 2 2 = none := by
  classical
  simp [HalfDuplexProtocol.runGlobal_def, HalfDuplexProtocol.runPair_def,
    sampleOneRoundProtocol]

end CommunicationComplexity
