module

public import PaperLib.Computability.CommunicationComplexity.InteractiveProtocol

/-!
# Number-on-the-Forehead Multiparty Communication Complexity

This module develops the deterministic $k$-player Number-on-the-Forehead (NOF) communication
complexity model introduced by Chandra, Furstenberg, and Lipton (1983), extending the two-player
rectangle theory of `PaperLib.Computability.CommunicationComplexity.InteractiveProtocol`:

1. **Cylinders and cylinder intersections**: for a $k$-party input space $\prod_{i=0}^{k-1} X_i$,
   an $i$-cylinder (`IsCylinder i C`) is a subset whose membership is independent of player $i$'s
   input, and a cylinder intersection (`IsCylinderIntersection R`) is an intersection
   $\bigcap_i C_i$ of one $i$-cylinder per player. At $k = 2$, cylinder intersections coincide
   canonically with two-player combinatorial rectangles
   (`isCylinderIntersection_iff_isCombRectangle`).
2. **Deterministic NOF protocols and transcript partitions**: `NOFProtocol X Z c` models an
   adaptive $c$-bit deterministic blackboard protocol in which the speaker $i$ at round $t$ observes
   all inputs $(x_j)_{j \ne i}$ except their own. Every complete transcript fiber is a monochromatic
   cylinder intersection (`NOFProtocol.isCylinderIntersection_transcriptFiber`,
   `NOFProtocol.isMonochromatic_transcriptFiber`), partitioning the input space into at most $2^c$
   monochromatic cylinder intersections.
3. **Three-player XOR-Majority benchmark**: for $x, y, z \in \{0, 1\}^n$, the function
   $\mathrm{Maj}^{\oplus}_n(x, y, z) = \bigoplus_{i=1}^n \mathrm{Maj}(x_i, y_i, z_i) \in
   \mathbb{F}_2$ admits an explicit $3$-bit NOF protocol independent of $n$ via the
   $\mathbb{F}_2$-identity $\mathrm{Maj}(a, b, c) = a b + b c + c a$
   (`nofComplexity_xorMajority_le_three`). Conversely, for every $n \ge 1$, no $1$-bit NOF protocol
   computes $\mathrm{Maj}^{\oplus}_n$ (`two_le_nofComplexity_xorMajority`), and for $n = 1$ we
   establish the exact value `nofComplexity_xorMajority_one_eq_two` ($C_3(\mathrm{Maj}_1) = 2$).

## Main declarations

- `CommunicationComplexity.IsCylinder`, `CommunicationComplexity.isCylinder_def`,
  `CommunicationComplexity.isCylinder_iff`, `CommunicationComplexity.IsCylinderIntersection`,
  `CommunicationComplexity.isCylinderIntersection_def`,
  `CommunicationComplexity.isCylinderIntersection_iff`,
  `CommunicationComplexity.isCylinderIntersection_iff_isCombRectangle`: $k$-player cylinders,
  cylinder intersections, and their exact equivalence with combinatorial rectangles at $k = 2$.
- `CommunicationComplexity.NOFProtocol`, `CommunicationComplexity.NOFProtocol.stepBit`,
  `CommunicationComplexity.NOFProtocol.partialTranscript`,
  `CommunicationComplexity.NOFProtocol.transcript`, `CommunicationComplexity.NOFProtocol.run`,
  `CommunicationComplexity.NOFProtocol.Computes`,
  `CommunicationComplexity.NOFProtocol.transcriptFiber`,
  `CommunicationComplexity.NOFProtocol.isCylinderIntersection_transcriptFiber`,
  `CommunicationComplexity.NOFProtocol.isMonochromatic_transcriptFiber`,
  `CommunicationComplexity.HasNOFComplexity`, `CommunicationComplexity.nofComplexity`:
  deterministic NOF protocols, transcript cylinder-intersection partitions, and NOF communication
  complexity.
- `CommunicationComplexity.xorMajority`, `CommunicationComplexity.xorMajority_eq_sum_pairs`,
  `CommunicationComplexity.xorMajorityNOFProtocol`,
  `CommunicationComplexity.computes_xorMajorityNOFProtocol`,
  `CommunicationComplexity.nofComplexity_xorMajority_le_three`,
  `CommunicationComplexity.two_le_nofComplexity_xorMajority`,
  `CommunicationComplexity.nofComplexity_xorMajority_one_eq_two`,
  `CommunicationComplexity.nofComplexity_xorMajority_zero_eq_zero`: three-player XOR-Majority
  constant-bit protocol, universal lower bound for $n \ge 1$, and exact evaluation at $n = 0, 1$.
-/

@[expose] public section

namespace CommunicationComplexity

/-! ### Cylinders, Cylinder Intersections, and Two-Player Rectangle Equivalence -/

section Cylinders

variable {k : ℕ} {X : Fin k → Type*}

/-- A subset `C` of the $k$-party input space `∀ j : Fin k, X j` is an *`i`-cylinder* if its
membership does not depend on coordinate `i` (player `i`'s forehead input). -/
def IsCylinder (i : Fin k) (C : Set (∀ j : Fin k, X j)) : Prop :=
  ∀ ⦃x y : ∀ j : Fin k, X j⦄, (∀ j : Fin k, j ≠ i → x j = y j) → x ∈ C → y ∈ C

/-- Definitional equality unfolding `IsCylinder`. -/
lemma isCylinder_def (i : Fin k) (C : Set (∀ j : Fin k, X j)) :
    IsCylinder i C =
      ∀ ⦃x y : ∀ j : Fin k, X j⦄, (∀ j : Fin k, j ≠ i → x j = y j) → x ∈ C → y ∈ C := rfl

/-- Characterization of `IsCylinder` by coordinate-`i` independence. -/
@[simp, grind =] lemma isCylinder_iff {i : Fin k} {C : Set (∀ j : Fin k, X j)} :
    IsCylinder i C ↔
      ∀ ⦃x y : ∀ j : Fin k, X j⦄, (∀ j : Fin k, j ≠ i → x j = y j) → x ∈ C → y ∈ C := Iff.rfl

/-- Every empty set is an `i`-cylinder. -/
lemma isCylinder_empty (i : Fin k) : IsCylinder i (∅ : Set (∀ j : Fin k, X j)) :=
  fun _ _ _ hx ↦ False.elim hx

/-- The universal input space is an `i`-cylinder. -/
lemma isCylinder_univ (i : Fin k) : IsCylinder i (Set.univ : Set (∀ j : Fin k, X j)) :=
  fun _ _ _ _ ↦ trivial

/-- `i`-cylinders are closed under binary intersection. -/
lemma IsCylinder.inter {i : Fin k} {C₁ C₂ : Set (∀ j : Fin k, X j)}
    (h₁ : IsCylinder i C₁) (h₂ : IsCylinder i C₂) : IsCylinder i (C₁ ∩ C₂) :=
  fun _ _ hxy hx ↦ ⟨h₁ hxy hx.1, h₂ hxy hx.2⟩

/-- A subset `C` is an `i`-cylinder iff membership depends only on the coordinates `j ≠ i`. -/
lemma isCylinder_iff_exists_set {i : Fin k} {C : Set (∀ j : Fin k, X j)} :
    IsCylinder i C ↔
      ∃ S : Set (∀ j : Fin k, j ≠ i → X j), C = {x | (fun j _ ↦ x j) ∈ S} := by
  constructor
  · intro hC
    refine ⟨(fun x j _ ↦ x j) '' C, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, heq⟩
      exact hC (fun j hji ↦ congrFun (congrFun heq j) hji) hx
  · rintro ⟨S, rfl⟩ x y hxy hx
    have heq : (fun (j : Fin k) (_ : j ≠ i) ↦ x j) = (fun (j : Fin k) (_ : j ≠ i) ↦ y j) := by
      funext j hji
      exact hxy j hji
    simpa only [Set.mem_ofPred_eq, ← heq] using hx

/-- A subset `R` of the $k$-party input space is a *cylinder intersection* if it is an intersection
$\bigcap_{i : \mathrm{Fin}\,k} C_i$ where each $C_i$ is an $i$-cylinder. -/
def IsCylinderIntersection (R : Set (∀ j : Fin k, X j)) : Prop :=
  ∃ C : Fin k → Set (∀ j : Fin k, X j), (∀ i : Fin k, IsCylinder i (C i)) ∧ R = ⋂ i, C i

/-- Definitional equality unfolding `IsCylinderIntersection`. -/
lemma isCylinderIntersection_def (R : Set (∀ j : Fin k, X j)) :
    IsCylinderIntersection R =
      ∃ C : Fin k → Set (∀ j : Fin k, X j), (∀ i : Fin k, IsCylinder i (C i)) ∧ R = ⋂ i, C i :=
  rfl

/-- Characterization of `IsCylinderIntersection`. -/
@[simp, grind =] lemma isCylinderIntersection_iff {R : Set (∀ j : Fin k, X j)} :
    IsCylinderIntersection R ↔
      ∃ C : Fin k → Set (∀ j : Fin k, X j), (∀ i : Fin k, IsCylinder i (C i)) ∧ R = ⋂ i, C i :=
  Iff.rfl

/-- The universal input space is a cylinder intersection. -/
lemma isCylinderIntersection_univ :
    IsCylinderIntersection (Set.univ : Set (∀ j : Fin k, X j)) :=
  ⟨fun _ ↦ Set.univ, fun i ↦ isCylinder_univ i, by simp⟩

/-- The empty set is a cylinder intersection whenever `0 < k`. -/
lemma isCylinderIntersection_empty (hk : 0 < k) :
    IsCylinderIntersection (∅ : Set (∀ j : Fin k, X j)) := by
  refine ⟨fun _ ↦ ∅, fun i ↦ isCylinder_empty i, ?_⟩
  ext x
  simp only [Set.mem_empty_iff_false, Set.mem_iInter, false_iff, not_forall]
  exact ⟨⟨0, hk⟩, id⟩

/-- Every single `i`-cylinder is a cylinder intersection. -/
lemma IsCylinder.isCylinderIntersection {i : Fin k} {C : Set (∀ j : Fin k, X j)}
    (hC : IsCylinder i C) : IsCylinderIntersection C := by
  classical
  refine ⟨fun j ↦ if j = i then C else Set.univ, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hji
    · subst hji; exact hC
    · exact isCylinder_univ j
  · ext x
    simp only [Set.mem_iInter]
    constructor
    · intro hx j
      split_ifs with hji
      · exact hx
      · trivial
    · intro h
      simpa only [↓reduceIte] using h i

/-- Cylinder intersections are closed under binary intersection. -/
lemma IsCylinderIntersection.inter {R₁ R₂ : Set (∀ j : Fin k, X j)}
    (h₁ : IsCylinderIntersection R₁) (h₂ : IsCylinderIntersection R₂) :
    IsCylinderIntersection (R₁ ∩ R₂) := by
  rcases h₁ with ⟨C₁, hC₁, rfl⟩
  rcases h₂ with ⟨C₂, hC₂, rfl⟩
  refine ⟨fun i ↦ C₁ i ∩ C₂ i, fun i ↦ (hC₁ i).inter (hC₂ i), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, forall_and]

/-- Two-player dependent domain family indexing `X` at player `0` and `Y` at player `1`. -/
def pairDom.{u} (X Y : Type u) : Fin 2 → Type u
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y

/-- Definitional equality unfolding `pairDom`. -/
lemma pairDom_def.{u} (X Y : Type u) (i : Fin 2) :
    pairDom X Y i = match i with | ⟨0, _⟩ => X | ⟨1, _⟩ => Y := rfl

/-- Evaluating `pairDom X Y` at player `0` yields `X`. -/
@[simp, grind =] lemma pairDom_zero.{u} (X Y : Type u) : pairDom X Y 0 = X := rfl

/-- Evaluating `pairDom X Y` at player `1` yields `Y`. -/
@[simp, grind =] lemma pairDom_one.{u} (X Y : Type u) : pairDom X Y 1 = Y := rfl

/-- Canonical equivalence between the $2$-player dependent input space `∀ i : Fin 2, pairDom X Y i`
and the Cartesian product `X × Y`. -/
def pairDomEquiv.{u} (X Y : Type u) : (∀ i : Fin 2, pairDom X Y i) ≃ X × Y where
  toFun x := (x 0, x 1)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

@[simp, grind =] lemma pairDomEquiv_apply.{u} (X Y : Type u)
    (x : ∀ i : Fin 2, pairDom X Y i) : pairDomEquiv X Y x = (x 0, x 1) := rfl

@[simp, grind =] lemma pairDomEquiv_symm_zero.{u} (X Y : Type u) (p : X × Y) :
    (pairDomEquiv X Y).symm p 0 = p.1 := rfl

@[simp, grind =] lemma pairDomEquiv_symm_one.{u} (X Y : Type u) (p : X × Y) :
    (pairDomEquiv X Y).symm p 1 = p.2 := rfl

/-- **Two-player cylinder intersections coincide with combinatorial rectangles**: a subset
`R ⊆ X × Y` is a combinatorial rectangle iff its pullback under `pairDomEquiv X Y` is a
$2$-player cylinder intersection. -/
theorem isCylinderIntersection_iff_isCombRectangle.{u} {X Y : Type u} {R : Set (X × Y)} :
    IsCylinderIntersection ((pairDomEquiv X Y) ⁻¹' R) ↔ IsCombRectangle R := by
  constructor
  · rintro ⟨C, hC, hEq⟩
    let A : Set X := {a | ∃ y : Y, (pairDomEquiv X Y).symm (a, y) ∈ C 1}
    let B : Set Y := {b | ∃ x : X, (pairDomEquiv X Y).symm (x, b) ∈ C 0}
    refine ⟨A, B, ?_⟩
    ext ⟨a, b⟩
    simp only [Set.mem_prod, A, B, Set.mem_ofPred_eq]
    have hmem : (a, b) ∈ R ↔ (pairDomEquiv X Y).symm (a, b) ∈ ⋂ i : Fin 2, C i := by
      have h1 : (a, b) ∈ R ↔ (pairDomEquiv X Y).symm (a, b) ∈ (pairDomEquiv X Y) ⁻¹' R := by
        simp only [Set.mem_preimage, Equiv.apply_symm_apply]
      rw [h1, hEq]
    rw [hmem, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨⟨b, h 1⟩, ⟨a, h 0⟩⟩
    · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ i
      fin_cases i
      · refine hC 0 (fun j hj ↦ ?_) hx
        fin_cases j
        · exact absurd rfl hj
        · rfl
      · refine hC 1 (fun j hj ↦ ?_) hy
        fin_cases j
        · rfl
        · exact absurd rfl hj
  · rintro ⟨A, B, rfl⟩
    let C : Fin 2 → Set (∀ i : Fin 2, pairDom X Y i)
      | ⟨0, _⟩ => {x | x 1 ∈ B}
      | ⟨1, _⟩ => {x | x 0 ∈ A}
    refine ⟨C, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · intro x y hxy hx
        have h1 : x 1 = y 1 := hxy 1 (by decide)
        simpa only [C, Set.mem_ofPred_eq, ← h1] using hx
      · intro x y hxy hx
        have h0 : x 0 = y 0 := hxy 0 (by decide)
        simpa only [C, Set.mem_ofPred_eq, ← h0] using hx
    · ext x
      simp only [Set.mem_preimage, pairDomEquiv_apply, Set.mem_iInter]
      constructor
      · rintro ⟨hA, hB⟩ i
        fin_cases i
        · exact hB
        · exact hA
      · intro h
        exact ⟨h 1, h 0⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsCylinder` and `IsCylinderIntersection`. -/
lemma exists_isCylinder_and_not_isCylinderIntersection {α : Type*} [Nontrivial α] :
    (∃ C : Set (Fin 2 → α), IsCylinder (0 : Fin 2) C ∧ C.Nonempty ∧ C ≠ Set.univ) ∧
      (∃ R : Set (Fin 2 → α), ¬ IsCylinderIntersection R) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨⟨{x | x 1 = u}, ?_, ⟨fun _ ↦ u, rfl⟩, ?_⟩, ⟨{x | x 0 = x 1}, ?_⟩⟩
  · intro x y hxy hx
    have h1 : x 1 = y 1 := hxy 1 (by decide)
    exact h1.symm.trans hx
  · intro h
    have hmem : (fun _ : Fin 2 ↦ v) ∈ ({x : Fin 2 → α | x 1 = u} : Set (Fin 2 → α)) := by
      rw [h]; trivial
    exact hne hmem.symm
  · rintro ⟨C, hC, hEq⟩
    have huu : (fun _ : Fin 2 ↦ u) ∈ ⋂ i : Fin 2, C i := by
      rw [← hEq]; rfl
    have hvv : (fun _ : Fin 2 ↦ v) ∈ ⋂ i : Fin 2, C i := by
      rw [← hEq]; rfl
    let w : Fin 2 → α := fun i ↦ if i = 0 then u else v
    have hw0 : w ∈ C 0 := by
      refine hC 0 (fun j hj ↦ ?_) (Set.mem_iInter.mp hvv 0)
      fin_cases j
      · exact absurd rfl hj
      · rfl
    have hw1 : w ∈ C 1 := by
      refine hC 1 (fun j hj ↦ ?_) (Set.mem_iInter.mp huu 1)
      fin_cases j
      · rfl
      · exact absurd rfl hj
    have hw : w ∈ ({x : Fin 2 → α | x 0 = x 1} : Set (Fin 2 → α)) := by
      rw [hEq, Set.mem_iInter]
      intro i
      fin_cases i
      · exact hw0
      · exact hw1
    exact hne hw

end Cylinders

/-! ### Deterministic NOF Protocols, Transcript Cylinder-Intersection Partition, and Complexity -/

section NOFProtocols

/-- A $c$-bit deterministic $k$-player Number-on-the-Forehead (NOF) blackboard protocol on input
domains `X : Fin k → Type*` and output codomain `Z`. At each round `t < c`, the active speaker
`speaker t hist : Fin k` is determined by the prior transcript `hist` and broadcasts a single bit
computed from `hist` together with all players' inputs except their own. -/
@[ext] structure NOFProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) (c : ℕ) where
  /-- Speaker selection at round `t` as a function of the prior transcript `hist`. -/
  speaker : ∀ t : Fin c, (Fin t.val → Bool) → Fin k
  /-- Next-bit function for player `i` at round `t`, seeing all inputs `x j` with `j ≠ i`. -/
  sendBit : ∀ (t : Fin c) (i : Fin k), (∀ j : Fin k, j ≠ i → X j) → (Fin t.val → Bool) → Bool
  /-- Output decoding map from the complete $c$-bit transcript to `Z`. -/
  out : (Fin c → Bool) → Z

variable {k c : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- Single-round broadcast bit of a NOF protocol `P` at round `t` given full input profile `x` and
prior transcript `hist`. -/
def NOFProtocol.stepBit (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (t : Fin c) (hist : Fin t.val → Bool) : Bool :=
  let i := P.speaker t hist
  P.sendBit t i (fun j _ ↦ x j) hist

/-- Definitional unfolding of `NOFProtocol.stepBit`. -/
@[simp, grind =] lemma NOFProtocol.stepBit_eq (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (t : Fin c) (hist : Fin t.val → Bool) :
    P.stepBit x t hist = P.sendBit t (P.speaker t hist) (fun j _ ↦ x j) hist := rfl

/-- Partial transcript of length `m ≤ c` generated recursively by a NOF protocol `P` on `x`. -/
def NOFProtocol.partialTranscript (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ), m ≤ c → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    let prev := P.partialTranscript x m (Nat.le_of_succ_le hm)
    let nextBit := P.stepBit x ⟨m, hm⟩ prev
    fun i ↦ if hi : i.val < m then prev ⟨i.val, hi⟩ else nextBit

@[simp] lemma NOFProtocol.partialTranscript_zero (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (h0 : 0 ≤ c) : P.partialTranscript x 0 h0 = Fin.elim0 := rfl

lemma NOFProtocol.partialTranscript_succ (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (m : ℕ) (hm : m + 1 ≤ c) (i : Fin (m + 1)) :
    P.partialTranscript x (m + 1) hm i =
      if hi : i.val < m then P.partialTranscript x m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩
      else P.stepBit x ⟨m, hm⟩ (P.partialTranscript x m (Nat.le_of_succ_le hm)) := rfl

@[simp] lemma NOFProtocol.partialTranscript_succ_lt (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j)
    (m : ℕ) (hm : m + 1 ≤ c) {i : Fin (m + 1)} (hi : i.val < m) :
    P.partialTranscript x (m + 1) hm i =
      P.partialTranscript x m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩ := by
  simp [NOFProtocol.partialTranscript_succ, hi]

@[simp] lemma NOFProtocol.partialTranscript_succ_self (P : NOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) (m : ℕ) (hm : m + 1 ≤ c) :
    P.partialTranscript x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      P.stepBit x ⟨m, hm⟩ (P.partialTranscript x m (Nat.le_of_succ_le hm)) := by
  simp [NOFProtocol.partialTranscript_succ]

/-- Complete $c$-bit transcript produced by `P` on input profile `x`. -/
def NOFProtocol.transcript (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) : Fin c → Bool :=
  P.partialTranscript x c le_rfl

/-- Definitional equality for `NOFProtocol.transcript`. -/
lemma NOFProtocol.transcript_eq (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) :
    P.transcript x = P.partialTranscript x c le_rfl := rfl

/-- Output produced by `P` on input profile `x`. -/
def NOFProtocol.run (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) : Z :=
  P.out (P.transcript x)

/-- Evaluation formula for `NOFProtocol.run`. -/
@[simp, grind =] lemma NOFProtocol.run_eq (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) :
    P.run x = P.out (P.transcript x) := rfl

/-- A NOF protocol `P` computes `f` if `P.run x = f x` for every input profile `x`. -/
def NOFProtocol.Computes (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) : Prop :=
  ∀ x, P.run x = f x

/-- Definitional equality unfolding `NOFProtocol.Computes`. -/
lemma NOFProtocol.computes_def (P : NOFProtocol X Z c) (f : (∀ j : Fin k, X j) → Z) :
    P.Computes f = ∀ x, P.run x = f x := rfl

/-- Characterization of `NOFProtocol.Computes`. -/
@[simp, grind =] lemma NOFProtocol.computes_iff {P : NOFProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} : P.Computes f ↔ ∀ x, P.run x = f x := Iff.rfl

/-- Fiber of inputs producing a given complete transcript `τ : Fin c → Bool`. -/
def NOFProtocol.transcriptFiber (P : NOFProtocol X Z c) (τ : Fin c → Bool) :
    Set (∀ j : Fin k, X j) :=
  {x | P.transcript x = τ}

/-- Definitional equality for `NOFProtocol.transcriptFiber`. -/
lemma NOFProtocol.transcriptFiber_def (P : NOFProtocol X Z c) (τ : Fin c → Bool) :
    P.transcriptFiber τ = {x | P.transcript x = τ} := rfl

@[simp, grind =] lemma NOFProtocol.mem_transcriptFiber (P : NOFProtocol X Z c)
    (τ : Fin c → Bool) (x : ∀ j : Fin k, X j) :
    x ∈ P.transcriptFiber τ ↔ P.transcript x = τ := Iff.rfl

/-- Every partial-transcript fiber `{x | P.partialTranscript x m hm = τ}` is a cylinder
intersection. -/
theorem NOFProtocol.isCylinderIntersection_partialTranscript_eq (P : NOFProtocol X Z c) :
    ∀ (m : ℕ) (hm : m ≤ c) (τ : Fin m → Bool),
      IsCylinderIntersection {x | P.partialTranscript x m hm = τ} := by
  intro m
  induction m with
  | zero =>
    intro hm τ
    have huniv : {x | P.partialTranscript x 0 hm = τ} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      funext i
      exact Fin.elim0 i
    rw [huniv]
    exact isCylinderIntersection_univ
  | succ m ih =>
    intro hm τ
    let τ_prev : Fin m → Bool := prefixTranscript (Nat.le_succ m) τ
    let i₀ : Fin k := P.speaker ⟨m, hm⟩ τ_prev
    let S_prev : Set (∀ j : Fin k, X j) :=
      {x | P.partialTranscript x m (Nat.le_of_succ_le hm) = τ_prev}
    let S_step : Set (∀ j : Fin k, X j) :=
      {x | P.sendBit ⟨m, hm⟩ i₀ (fun j _ ↦ x j) τ_prev = τ ⟨m, Nat.lt_succ_self m⟩}
    have heq : {x | P.partialTranscript x (m + 1) hm = τ} = S_prev ∩ S_step := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S_prev, S_step]
      constructor
      · intro h
        have hprev : P.partialTranscript x m (Nat.le_of_succ_le hm) = τ_prev := by
          funext j
          have hj := congrFun h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          rw [NOFProtocol.partialTranscript_succ_lt P x m hm (i :=
              ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
            j.isLt] at hj
          exact hj
        refine ⟨hprev, ?_⟩
        have hlast := congrFun h ⟨m, Nat.lt_succ_self m⟩
        rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq, hprev] at hlast
        exact hlast
      · rintro ⟨hprev, hstep⟩
        funext j
        by_cases hj : j.val < m
        · rw [NOFProtocol.partialTranscript_succ_lt P x m hm hj, hprev]
          rfl
        · have hjm : j = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.isLt hj)
          subst hjm
          rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq, hprev]
          exact hstep
    rw [heq]
    have hstep_cyl : IsCylinder i₀ S_step := by
      intro x y hxy hx
      have harg : (fun (j : Fin k) (_ : j ≠ i₀) ↦ x j) = (fun (j : Fin k) (_ : j ≠ i₀) ↦ y j) := by
        funext j hji
        exact hxy j hji
      simpa only [S_step, Set.mem_ofPred_eq, ← harg] using hx
    exact (ih (Nat.le_of_succ_le hm) τ_prev).inter hstep_cyl.isCylinderIntersection

/-- **NOF Cylinder-Intersection Theorem**: every complete transcript fiber of a $c$-bit NOF
protocol is a cylinder intersection. -/
theorem NOFProtocol.isCylinderIntersection_transcriptFiber (P : NOFProtocol X Z c)
    (τ : Fin c → Bool) : IsCylinderIntersection (P.transcriptFiber τ) :=
  P.isCylinderIntersection_partialTranscript_eq c le_rfl τ

/-- The complete transcript fibers of `P` cover the entire input space. -/
lemma NOFProtocol.iUnion_transcriptFiber (P : NOFProtocol X Z c) :
    (⋃ τ : Fin c → Bool, P.transcriptFiber τ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, NOFProtocol.mem_transcriptFiber, Set.mem_univ, iff_true]
  exact ⟨P.transcript x, rfl⟩

/-- Distinct complete transcript fibers are pairwise disjoint. -/
lemma NOFProtocol.pairwise_disjoint_transcriptFiber (P : NOFProtocol X Z c) :
    Pairwise fun τ₁ τ₂ : Fin c → Bool ↦ Disjoint (P.transcriptFiber τ₁) (P.transcriptFiber τ₂) := by
  intro τ₁ τ₂ hne
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne (h1.symm.trans h2)

/-- Every transcript fiber is monochromatic for `P.run`. -/
lemma NOFProtocol.run_eq_out_of_mem_transcriptFiber (P : NOFProtocol X Z c)
    {τ : Fin c → Bool} {x : ∀ j : Fin k, X j} (hx : x ∈ P.transcriptFiber τ) :
    P.run x = P.out τ := by
  rw [NOFProtocol.run_eq, (P.mem_transcriptFiber τ x).mp hx]

/-- If `P` computes `f`, then every transcript fiber is constant (`f`-monochromatic). -/
theorem NOFProtocol.isMonochromatic_transcriptFiber {P : NOFProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) (τ : Fin c → Bool) :
    ∀ ⦃x y : ∀ j : Fin k, X j⦄, x ∈ P.transcriptFiber τ → y ∈ P.transcriptFiber τ → f x = f y := by
  intro x y hx hy
  rw [← hP x, ← hP y, P.run_eq_out_of_mem_transcriptFiber hx,
    P.run_eq_out_of_mem_transcriptFiber hy]

/-- Predicate asserting that `f` admits a $c$-bit deterministic $k$-player NOF protocol. -/
def HasNOFComplexity (f : (∀ j : Fin k, X j) → Z) (c : ℕ) : Prop :=
  ∃ P : NOFProtocol X Z c, P.Computes f

/-- Definitional equality unfolding `HasNOFComplexity`. -/
lemma hasNOFComplexity_def (f : (∀ j : Fin k, X j) → Z) (c : ℕ) :
    HasNOFComplexity f c = ∃ P : NOFProtocol X Z c, P.Computes f := rfl

@[simp, grind =] lemma hasNOFComplexity_iff {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasNOFComplexity f c ↔ ∃ P : NOFProtocol X Z c, P.Computes f := Iff.rfl

/-- Deterministic $k$-player NOF communication complexity $C_k(f)$, defined as the infimum of bit
counts `c` admitting a $c$-bit NOF protocol computing `f`. -/
noncomputable def nofComplexity (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  sInf {c : ℕ | HasNOFComplexity f c}

/-- Definitional equality unfolding `nofComplexity`. -/
lemma nofComplexity_def (f : (∀ j : Fin k, X j) → Z) :
    nofComplexity f = sInf {c : ℕ | HasNOFComplexity f c} := rfl

/-- Any $c$-bit NOF protocol computing `f` yields the upper bound `nofComplexity f ≤ c`. -/
lemma nofComplexity_le_of_computes {P : NOFProtocol X Z c} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.Computes f) : nofComplexity f ≤ c :=
  Nat.sInf_le ⟨P, hP⟩

/-- If `f` has some NOF protocol and no protocol of cost `< b` computes `f`, then
`b ≤ nofComplexity f`. -/
lemma le_nofComplexity_of_forall_not_computes {f : (∀ j : Fin k, X j) → Z} {b c₀ : ℕ}
    (hEx : HasNOFComplexity f c₀) (hLow : ∀ c < b, ¬ HasNOFComplexity f c) :
    b ≤ nofComplexity f := by
  refine le_csInf ⟨c₀, hEx⟩ fun c hc ↦ ?_
  by_contra hlt
  exact hLow c (Nat.lt_of_not_ge hlt) hc

/-- A $0$-bit NOF protocol can compute only constant functions. -/
lemma eq_of_computes_zero {P : NOFProtocol X Z 0} {f : (∀ j : Fin k, X j) → Z}
    (hP : P.Computes f) (x y : ∀ j : Fin k, X j) : f x = f y := by
  rw [← hP x, ← hP y, NOFProtocol.run_eq, NOFProtocol.run_eq]
  congr 1

/-- Positive and negative `[Nontrivial]` witnesses for `HasNOFComplexity`. -/
lemma exists_hasNOFComplexity_and_not {α : Type*} [Nontrivial α] :
    (∃ f : (Fin 2 → α) → α, HasNOFComplexity f 0) ∧
      (∃ f : (Fin 2 → α) → α, ¬ HasNOFComplexity f 0) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne α
  refine ⟨⟨fun _ ↦ u, ⟨⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ u⟩, fun _ ↦ rfl⟩⟩,
    ⟨fun x ↦ x 0, ?_⟩⟩
  rintro ⟨P, hP⟩
  exact hne (eq_of_computes_zero hP (fun _ ↦ u) (fun _ ↦ v))

end NOFProtocols

/-! ### Three-Player XOR-Majority: 3-Bit Protocol, Universal Lower Bound, and Exact Values -/

section ThreePlayerXorMajority

/-- The $3$-player XOR-Majority function on $n$-bit inputs $x, y, z \in \{0, 1\}^n$:
$\mathrm{Maj}^{\oplus}_n(x, y, z) = \sum_{i=0}^{n-1} \mathrm{Maj}(x_i, y_i, z_i) \in \mathbb{F}_2$,
where $\mathrm{Maj}(a, b, c) = 1$ iff $a + b + c \ge 2$. -/
def xorMajority (n : ℕ) (x : Fin 3 → Fin n → Bool) : ZMod 2 :=
  ∑ i : Fin n, if 2 ≤ (x 0 i).toNat + (x 1 i).toNat + (x 2 i).toNat then (1 : ZMod 2) else 0

/-- Definitional unfolding of `xorMajority`. -/
lemma xorMajority_def (n : ℕ) (x : Fin 3 → Fin n → Bool) :
    xorMajority n x =
      ∑ i : Fin n, if 2 ≤ (x 0 i).toNat + (x 1 i).toNat + (x 2 i).toNat then (1 : ZMod 2) else 0 :=
  rfl

/-- Elementary $\mathbb{F}_2$ identity: $\mathrm{Maj}(a, b, c) = a b + b c + c a$ in `ZMod 2`. -/
lemma majority_eq_sum_pairs_zmod2 (a b c : Bool) :
    (if 2 ≤ a.toNat + b.toNat + c.toNat then (1 : ZMod 2) else 0) =
      (if b && c then (1 : ZMod 2) else 0) +
      (if c && a then (1 : ZMod 2) else 0) +
      (if a && b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Pairwise inner product over $\mathbb{F}_2$ of two $n$-bit Boolean vectors, returned as a
`Bool`. -/
def boolInnerProd (n : ℕ) (u v : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if u i && v i then (1 : ZMod 2) else 0) = 1)

/-- Definitional unfolding of `boolInnerProd`. -/
lemma boolInnerProd_def (n : ℕ) (u v : Fin n → Bool) :
    boolInnerProd n u v =
      decide ((∑ i : Fin n, if u i && v i then (1 : ZMod 2) else 0) = 1) := rfl

/-- Converting `boolInnerProd n u v` back into `ZMod 2` recovers the exact $\mathbb{F}_2$ inner
product. -/
@[simp] lemma boolInnerProd_toZMod2 (n : ℕ) (u v : Fin n → Bool) :
    (if boolInnerProd n u v then (1 : ZMod 2) else 0) =
      ∑ i : Fin n, if u i && v i then (1 : ZMod 2) else 0 := by
  have hz : ∀ s : ZMod 2, (if decide (s = 1) then (1 : ZMod 2) else 0) = s := by decide
  exact hz _

/-- **Pairwise-Bilinear Decomposition of XOR-Majority**: over $\mathbb{F}_2$,
$\mathrm{Maj}^{\oplus}_n(x, y, z) = \langle y, z \rangle + \langle z, x \rangle +
\langle x, y \rangle$. -/
theorem xorMajority_eq_sum_pairs (n : ℕ) (x : Fin 3 → Fin n → Bool) :
    xorMajority n x =
      (if boolInnerProd n (x 1) (x 2) then (1 : ZMod 2) else 0) +
      (if boolInnerProd n (x 2) (x 0) then (1 : ZMod 2) else 0) +
      (if boolInnerProd n (x 0) (x 1) then (1 : ZMod 2) else 0) := by
  rw [boolInnerProd_toZMod2, boolInnerProd_toZMod2, boolInnerProd_toZMod2,
    xorMajority_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ majority_eq_sum_pairs_zmod2 (x 0 i) (x 1 i) (x 2 i)

/-- Explicit $3$-bit deterministic NOF protocol for $3$-player XOR-Majority:
- Round 0: Player 0 sees $(x_1, x_2)$ and sends $\langle x_1, x_2 \rangle \bmod 2$.
- Round 1: Player 1 sees $(x_2, x_0)$ and sends $\langle x_2, x_0 \rangle \bmod 2$.
- Round 2: Player 2 sees $(x_0, x_1)$ and sends $\langle x_0, x_1 \rangle \bmod 2$.
- Output: the $\mathbb{F}_2$-sum of the three broadcast bits. -/
def xorMajorityNOFProtocol (n : ℕ) : NOFProtocol (fun _ : Fin 3 ↦ Fin n → Bool) (ZMod 2) 3 where
  speaker t _ := t
  sendBit _ i others _ :=
    match i with
    | ⟨0, _⟩ => boolInnerProd n (others 1 (by simp)) (others 2 (by simp [Fin.ext_iff]))
    | ⟨1, _⟩ => boolInnerProd n (others 2 (by simp [Fin.ext_iff])) (others 0 (by simp))
    | ⟨2, _⟩ =>
      boolInnerProd n (others 0 (by simp [Fin.ext_iff])) (others 1 (by simp [Fin.ext_iff]))
  out τ :=
    (if τ 0 then (1 : ZMod 2) else 0) +
    (if τ 1 then (1 : ZMod 2) else 0) +
    (if τ 2 then (1 : ZMod 2) else 0)

/-- Definitional equality unfolding `xorMajorityNOFProtocol`. -/
lemma xorMajorityNOFProtocol_def (n : ℕ) :
    xorMajorityNOFProtocol n =
      { speaker := fun t _ ↦ t
        sendBit := fun _ i others _ ↦
          match i with
          | ⟨0, _⟩ =>
            boolInnerProd n (others 1 (by simp)) (others 2 (by simp [Fin.ext_iff]))
          | ⟨1, _⟩ =>
            boolInnerProd n (others 2 (by simp [Fin.ext_iff])) (others 0 (by simp))
          | ⟨2, _⟩ =>
            boolInnerProd n (others 0 (by simp [Fin.ext_iff]))
              (others 1 (by simp [Fin.ext_iff]))
        out := fun τ ↦
          (if τ 0 then (1 : ZMod 2) else 0) +
          (if τ 1 then (1 : ZMod 2) else 0) +
          (if τ 2 then (1 : ZMod 2) else 0) } := rfl

/-- The $3$-bit protocol `xorMajorityNOFProtocol n` computes `xorMajority n`. -/
theorem computes_xorMajorityNOFProtocol (n : ℕ) :
    (xorMajorityNOFProtocol n).Computes (xorMajority n) := by
  intro x
  rw [NOFProtocol.run_eq, xorMajority_eq_sum_pairs]
  rfl

/-- `xorMajority n` has $3$-player NOF complexity at most $3$ for every $n \in \mathbb{N}$. -/
theorem hasNOFComplexity_xorMajority_three (n : ℕ) : HasNOFComplexity (xorMajority n) 3 :=
  ⟨xorMajorityNOFProtocol n, computes_xorMajorityNOFProtocol n⟩

/-- **Three-Player NOF Upper Bound for XOR-Majority**: $C_3(\mathrm{Maj}^{\oplus}_n) \le 3$ for
every $n \in \mathbb{N}$ (independent of the input length $n$). -/
theorem nofComplexity_xorMajority_le_three (n : ℕ) : nofComplexity (xorMajority n) ≤ 3 :=
  nofComplexity_le_of_computes (computes_xorMajorityNOFProtocol n)

/-- At $n = 0$, `xorMajority 0` is identically `0`, so its $3$-player NOF complexity is `0`. -/
theorem nofComplexity_xorMajority_zero_eq_zero : nofComplexity (xorMajority 0) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine nofComplexity_le_of_computes
    (P := ⟨fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun _ ↦ (0 : ZMod 2)⟩) fun x ↦ ?_
  simp [NOFProtocol.run_eq, xorMajority_def]

/-- Helper embedding a $3$-bit tuple `(a, b, c)` into coordinate `0` of `Fin 3 → Fin n → Bool`
(setting all remaining coordinates to `false`). -/
private def embedFirstBit {n : ℕ} (a b c : Bool) : Fin 3 → Fin n → Bool
  | ⟨0, _⟩, i => if i.val = 0 then a else false
  | ⟨1, _⟩, i => if i.val = 0 then b else false
  | ⟨2, _⟩, i => if i.val = 0 then c else false

private lemma xorMajority_embedFirstBit {n : ℕ} (hn : 1 ≤ n) (a b c : Bool) :
    xorMajority n (embedFirstBit a b c) =
      if 2 ≤ a.toNat + b.toNat + c.toNat then (1 : ZMod 2) else 0 := by
  rw [xorMajority_def]
  have hzero : ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
      (if 2 ≤ (embedFirstBit a b c 0 i).toNat + (embedFirstBit a b c 1 i).toNat +
          (embedFirstBit a b c 2 i).toNat then (1 : ZMod 2) else 0) = 0 := by
    intro i hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [embedFirstBit, hi0]
  rw [Finset.sum_eq_single ⟨0, hn⟩ (fun i _ hi ↦ hzero i hi) (by simp)]
  simp [embedFirstBit]

/-- **Universal Lower Bound for Three-Player XOR-Majority**: for every $n \ge 1$, no $0$-bit or
$1$-bit deterministic NOF protocol can compute `xorMajority n`; hence
$2 \le C_3(\mathrm{Maj}^{\oplus}_n)$. -/
theorem two_le_nofComplexity_xorMajority {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ nofComplexity (xorMajority n) := by
  refine le_nofComplexity_of_forall_not_computes (hasNOFComplexity_xorMajority_three n) ?_
  intro c hc
  rintro ⟨P, hP⟩
  have hcase : c = 0 ∨ c = 1 := by omega
  rcases hcase with rfl | rfl
  · have h := eq_of_computes_zero hP (embedFirstBit false true false)
      (embedFirstBit true true false)
    rw [xorMajority_embedFirstBit hn, xorMajority_embedFirstBit hn] at h
    exact absurd h (by decide)
  · have hsame : ∀ x y : Fin 3 → Fin n → Bool,
        (∀ j : Fin 3, j ≠ P.speaker 0 Fin.elim0 → x j = y j) →
        xorMajority n x = xorMajority n y := by
      intro x y hxy
      rw [← hP x, ← hP y, NOFProtocol.run_eq, NOFProtocol.run_eq]
      congr 1
      funext t
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      change P.stepBit x 0 Fin.elim0 = P.stepBit y 0 Fin.elim0
      rw [NOFProtocol.stepBit_eq, NOFProtocol.stepBit_eq]
      have harg : (fun (j : Fin 3) (_ : j ≠ P.speaker 0 Fin.elim0) ↦ x j) =
          (fun (j : Fin 3) (_ : j ≠ P.speaker 0 Fin.elim0) ↦ y j) := by
        funext j hji
        exact hxy j hji
      exact congrArg (fun f ↦ P.sendBit 0 (P.speaker 0 Fin.elim0) f Fin.elim0) harg
    generalize P.speaker 0 Fin.elim0 = i₀ at hsame
    fin_cases i₀
    · have h := hsame (embedFirstBit false true false) (embedFirstBit true true false) (by
        intro j hj; fin_cases j
        · exact absurd rfl hj
        · rfl
        · rfl)
      rw [xorMajority_embedFirstBit hn, xorMajority_embedFirstBit hn] at h
      exact absurd h (by decide)
    · have h := hsame (embedFirstBit true false false) (embedFirstBit true true false) (by
        intro j hj; fin_cases j
        · rfl
        · exact absurd rfl hj
        · rfl)
      rw [xorMajority_embedFirstBit hn, xorMajority_embedFirstBit hn] at h
      exact absurd h (by decide)
    · have h := hsame (embedFirstBit true false false) (embedFirstBit true false true) (by
        intro j hj; fin_cases j
        · rfl
        · rfl
        · exact absurd rfl hj)
      rw [xorMajority_embedFirstBit hn, xorMajority_embedFirstBit hn] at h
      exact absurd h (by decide)

/-- Explicit $2$-bit adaptive NOF protocol for $n = 1$ (single-bit majority of $3$ bits):
- Round 0: Player 0 sees $(y, z)$ and sends `decide (y = z)`.
- Round 1: Player 1 sees $(x, z)$ and sends `z` if `y = z` (then `Maj = y = z`), otherwise sends `x`
  (when `y ≠ z`, `Maj(x, y, z) = x`).
- Output: the second broadcast bit. -/
def majorityOneNOFProtocol : NOFProtocol (fun _ : Fin 3 ↦ Fin 1 → Bool) (ZMod 2) 2 where
  speaker t _ := if t.val = 0 then 0 else 1
  sendBit t i others hist :=
    match t with
    | ⟨0, _⟩ =>
      match i with
      | ⟨0, _⟩ =>
        decide (others 1 (by simp) 0 = others 2 (by simp [Fin.ext_iff]) 0)
      | _ => false
    | ⟨1, _⟩ =>
      match i with
      | ⟨1, _⟩ =>
        if hist 0 then others 2 (by simp [Fin.ext_iff]) 0 else others 0 (by simp) 0
      | _ => false
  out τ := if τ 1 then (1 : ZMod 2) else 0

/-- Definitional equality unfolding `majorityOneNOFProtocol`. -/
lemma majorityOneNOFProtocol_def :
    majorityOneNOFProtocol =
      { speaker := fun t _ ↦ if t.val = 0 then 0 else 1
        sendBit := fun t i others hist ↦
          match t with
          | ⟨0, _⟩ =>
            match i with
            | ⟨0, _⟩ =>
              decide (others 1 (by simp) 0 = others 2 (by simp [Fin.ext_iff]) 0)
            | _ => false
          | ⟨1, _⟩ =>
            match i with
            | ⟨1, _⟩ =>
              if hist 0 then others 2 (by simp [Fin.ext_iff]) 0
              else others 0 (by simp) 0
            | _ => false
        out := fun τ ↦ if τ 1 then (1 : ZMod 2) else 0 } := rfl

/-- `majorityOneNOFProtocol` computes `xorMajority 1`. -/
theorem computes_majorityOneNOFProtocol :
    majorityOneNOFProtocol.Computes (xorMajority 1) := by
  intro x
  rw [NOFProtocol.run_eq, xorMajority_def]
  simp only [Fin.sum_univ_one]
  change (if (if decide (x 1 0 = x 2 0) then x 2 0 else x 0 0) then (1 : ZMod 2) else 0) =
    if 2 ≤ (x 0 0).toNat + (x 1 0).toNat + (x 2 0).toNat then (1 : ZMod 2) else 0
  cases x 0 0 <;> cases x 1 0 <;> cases x 2 0 <;> decide

/-- **Exact 3-Player NOF Complexity of Single-Bit Majority**: $C_3(\mathrm{Maj}^{\oplus}_1) = 2$. -/
theorem nofComplexity_xorMajority_one_eq_two : nofComplexity (xorMajority 1) = 2 :=
  le_antisymm (nofComplexity_le_of_computes computes_majorityOneNOFProtocol)
    (two_le_nofComplexity_xorMajority le_rfl)

end ThreePlayerXorMajority

end CommunicationComplexity
