module

public import PaperLib.GroupTheory.Automorphism.RoseNorm

import Mathlib.Tactic.Group

/-!
# Cyclic Turn Submodularity, Hoare's Cut-Capacity Identity, and Disjoint Whitehead Additivity

This module develops the combinatorial turn-crossing calculus for Whitehead cut automorphisms
`FreeGroup.whiteheadAut` on finitely generated free groups `FreeGroup (Fin g)` (`g : ℕ`):

- cyclic vertex turns `FreeGroup.cyclicTurns` and subset turn crossings `FreeGroup.turnCrosses`
  over arbitrary alphabets, together with turn cut capacities `FreeGroup.turnCutCap` and generator
  occurrence counts `FreeGroup.genOccCount` on `Fin g × Bool`;
- complement symmetry `FreeGroup.turnCutCap_compl` and Boolean submodularity
  `FreeGroup.turnCutCap_inter_add_compl_le` and `FreeGroup.turnCutCap_inter_add_union_le`;
- Hoare's exact cut-capacity identity `FreeGroup.cyclicNorm_whiteheadAut_mk_eq` expressing
  `(whiteheadAut A a (mk w)).cyclicNorm + genOccCount w a.1 = w.length + turnCutCap w A` for every
  Whitehead cut `(A, a)` and cyclically reduced word `w`, via explicit reduced local Hoare pieces
  and telescoping conjugators and coboundaries;
- exact cyclic-norm additivity `FreeGroup.cyclicNorm_disjoint_whiteheadAut_add_eq` for disjoint
  Whitehead cuts `(A, a)` and `(B, b)` satisfying `SignedGen.bar a ∉ B`, together with concrete
  nontrivial evaluation witnesses in genus `2`.

## Main declarations

- `FreeGroup.cyclicTurns`, `FreeGroup.turnCrosses`, `FreeGroup.turnCutCap`,
  `FreeGroup.genOccCount`:
  cyclic vertex turns, subset crossings, turn cut capacities, and generator occurrence counts.
- `FreeGroup.turnCutCap_compl`, `FreeGroup.turnCutCap_inter_add_compl_le`,
  `FreeGroup.turnCutCap_inter_add_union_le`:
  complement symmetry and Boolean submodularity of turn cut capacities.
- `FreeGroup.cyclicNorm_whiteheadAut_mk_eq`:
  Hoare's exact Whitehead cut-capacity formula on cyclically reduced words.
- `FreeGroup.cyclicNorm_disjoint_whiteheadAut_add_eq`:
  exact cyclic-norm additivity for disjoint Whitehead cuts `(A, a)` and `(B, b)` with
  `SignedGen.bar a ∉ B`.
- `FreeGroup.exists_turnCrosses_and_not_fin_two`,
  `FreeGroup.exists_turnCutCap_strict_submodular_fin_two`,
  `FreeGroup.hoare_cut_witness_fin_two`:
  nontrivial positive, negative, strict-submodularity, and Hoare evaluation witnesses in genus `2`.

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FreeGroup

/-! ### Cyclic Vertex Turns, Turn Cut Capacity, and Generator Occurrence Counts -/

section CyclicTurnsAndCrossings

variable {α : Type*}

/-- Cyclic list of adjacent vertex turns $(\bar{s}_r, s_{r+1})$ of a word
$w = [s_0, \dots, s_{m-1}]$ over signed generators $\alpha \times \mathrm{Bool}$, with indices read
cyclically modulo $m$ ($s_m = s_0$), and `[]` on the empty word. -/
def cyclicTurns (w : List (α × Bool)) : List ((α × Bool) × (α × Bool)) :=
  match w with
  | [] => []
  | s₀ :: rest => List.zip ((s₀ :: rest).map SignedGen.bar) (rest ++ [s₀])

/-- Definitional formula for `FreeGroup.cyclicTurns`. -/
lemma cyclicTurns_def (w : List (α × Bool)) :
    cyclicTurns w =
      match w with
      | [] => []
      | s₀ :: rest => List.zip ((s₀ :: rest).map SignedGen.bar) (rest ++ [s₀]) := rfl

/-- The empty word has no cyclic vertex turns. -/
@[simp, grind =] lemma cyclicTurns_nil : cyclicTurns ([] : List (α × Bool)) = [] := rfl

/-- Evaluation of `FreeGroup.cyclicTurns` on a nonempty word `s₀ :: rest`. -/
@[simp, grind =] lemma cyclicTurns_cons (s₀ : α × Bool) (rest : List (α × Bool)) :
    cyclicTurns (s₀ :: rest) = List.zip ((s₀ :: rest).map SignedGen.bar) (rest ++ [s₀]) := rfl

/-- The number of cyclic vertex turns of `w` equals `w.length`. -/
@[simp, grind =] lemma length_cyclicTurns (w : List (α × Bool)) :
    (cyclicTurns w).length = w.length := by cases w <;> simp

section DecidableCrossings

variable [DecidableEq α]

/-- Boolean predicate testing whether a vertex turn $p = (u, v)$ crosses a subset
$A \subseteq \alpha \times \mathrm{Bool}$, meaning that exactly one of $u$ and $v$ lies in $A$. -/
def turnCrosses (A : Finset (α × Bool)) (p : (α × Bool) × (α × Bool)) : Bool :=
  xor (decide (p.1 ∈ A)) (decide (p.2 ∈ A))

/-- Definitional formula for `FreeGroup.turnCrosses`. -/
lemma turnCrosses_def (A : Finset (α × Bool)) (p : (α × Bool) × (α × Bool)) :
    turnCrosses A p = xor (decide (p.1 ∈ A)) (decide (p.2 ∈ A)) := rfl

/-- Evaluation of `FreeGroup.turnCrosses A` on an explicit vertex turn `(u, v)`. -/
@[simp, grind =] lemma turnCrosses_mk (A : Finset (α × Bool)) (u v : α × Bool) :
    turnCrosses A (u, v) = xor (decide (u ∈ A)) (decide (v ∈ A)) := rfl

end DecidableCrossings

end CyclicTurnsAndCrossings

section TurnCutCapAndGenOcc

/-- **Turn cut capacity** $\mathrm{cut}_w(A)$ of a subset $A \subseteq \mathrm{Fin}\,g \times
\mathrm{Bool}$ with respect to a word $w$: the number of cyclic vertex turns $(\bar{s}_r, s_{r+1})$
of $w$ having exactly one endpoint in $A$. -/
def turnCutCap {g : ℕ} (w : List (Fin g × Bool)) (A : Finset (Fin g × Bool)) : ℕ :=
  (cyclicTurns w).countP (turnCrosses A)

/-- Definitional formula for `FreeGroup.turnCutCap`. -/
lemma turnCutCap_def {g : ℕ} (w : List (Fin g × Bool)) (A : Finset (Fin g × Bool)) :
    turnCutCap w A = (cyclicTurns w).countP (turnCrosses A) := rfl

/-- The turn cut capacity of the empty word with respect to any subset `A` is `0`. -/
@[simp, grind =] lemma turnCutCap_nil {g : ℕ} (A : Finset (Fin g × Bool)) :
    turnCutCap ([] : List (Fin g × Bool)) A = 0 := rfl

/-- **Generator occurrence count** $\mathrm{occ}_i(w)$ of generator $i \in \mathrm{Fin}\,g$ (with
either sign) in a word $w \in \mathrm{List}(\mathrm{Fin}\,g \times \mathrm{Bool})$. -/
def genOccCount {g : ℕ} (w : List (Fin g × Bool)) (i : Fin g) : ℕ :=
  w.countP fun s ↦ decide (s.1 = i)

/-- Definitional formula for `FreeGroup.genOccCount`. -/
lemma genOccCount_def {g : ℕ} (w : List (Fin g × Bool)) (i : Fin g) :
    genOccCount w i = w.countP fun s ↦ decide (s.1 = i) := rfl

/-- The generator occurrence count of any index `i` in the empty word is `0`. -/
@[simp, grind =] lemma genOccCount_nil {g : ℕ} (i : Fin g) :
    genOccCount ([] : List (Fin g × Bool)) i = 0 := rfl

/-- Recursion formula for `FreeGroup.genOccCount` on `s :: w`. -/
@[simp, grind =] lemma genOccCount_cons {g : ℕ} (s : Fin g × Bool) (w : List (Fin g × Bool))
    (i : Fin g) :
    genOccCount (s :: w) i = genOccCount w i + if s.1 = i then 1 else 0 := by
  dsimp only [genOccCount]; rw [List.countP_cons]; by_cases h : s.1 = i <;> simp [h]

/-- Additivity of `FreeGroup.genOccCount` under word concatenation. -/
@[simp, grind =] lemma genOccCount_append {g : ℕ} (w₁ w₂ : List (Fin g × Bool)) (i : Fin g) :
    genOccCount (w₁ ++ w₂) i = genOccCount w₁ i + genOccCount w₂ i := by
  simp [genOccCount, List.countP_append]

end TurnCutCapAndGenOcc

/-! ### Turn Cut Complement Symmetry and Boolean Submodularity -/

section TurnCutSubmodularity

private lemma countP_cons_toNat {α : Type*} (f : α → Bool) (x : α) (xs : List α) :
    (x :: xs).countP f = xs.countP f + (f x).toNat := by cases hf : f x <;> simp [hf]

private lemma bool_xor_inter_compl_le (a₁ a₂ b₁ b₂ : Bool) :
    (xor (a₁ && b₁) (a₂ && b₂)).toNat + (xor (!(a₁ || b₁)) (!(a₂ || b₂))).toNat ≤
      (xor a₁ a₂).toNat + (xor b₁ b₂).toNat := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

private lemma countP_add_le_of_pointwise {α : Type*} (L : List α) (p₁ p₂ q₁ q₂ : α → Bool)
    (hle : ∀ x, (p₁ x).toNat + (p₂ x).toNat ≤ (q₁ x).toNat + (q₂ x).toNat) :
    L.countP p₁ + L.countP p₂ ≤ L.countP q₁ + L.countP q₂ := by
  induction L with
  | nil => simp
  | cons x xs ih => have hx := hle x; simp only [countP_cons_toNat]; omega

/-- **Turn cut complement symmetry**: complementing $A \subseteq \mathrm{Fin}\,g \times
\mathrm{Bool}$ preserves `FreeGroup.turnCutCap w A`. -/
@[simp, grind =] theorem turnCutCap_compl {g : ℕ} (w : List (Fin g × Bool))
    (A : Finset (Fin g × Bool)) : turnCutCap w (Aᶜ) = turnCutCap w A := by
  dsimp only [turnCutCap]; congr 1; ext ⟨u, v⟩
  simp only [turnCrosses_mk, Finset.mem_compl, decide_not]
  cases decide (u ∈ A) <;> cases decide (v ∈ A) <;> rfl

/-- **Turn cut submodularity (complement-union form)**: for every word $w$ and all subsets
$A, B \subseteq \mathrm{Fin}\,g \times \mathrm{Bool}$,
$\mathrm{cut}_w(A \cap B) + \mathrm{cut}_w((A \cup B)^c) \le \mathrm{cut}_w(A) +
\mathrm{cut}_w(B)$. -/
theorem turnCutCap_inter_add_compl_le {g : ℕ} (w : List (Fin g × Bool))
    (A B : Finset (Fin g × Bool)) :
    turnCutCap w (A ∩ B) + turnCutCap w ((A ∪ B)ᶜ) ≤ turnCutCap w A + turnCutCap w B := by
  refine countP_add_le_of_pointwise (cyclicTurns w)
    (turnCrosses (A ∩ B)) (turnCrosses ((A ∪ B)ᶜ)) (turnCrosses A) (turnCrosses B) fun ⟨u, v⟩ ↦ ?_
  have h1 : ∀ z, decide (z ∈ A ∩ B) = (decide (z ∈ A) && decide (z ∈ B)) :=
    fun z ↦ by simp [Finset.mem_inter]
  have h2 : ∀ z, decide (z ∈ (A ∪ B)ᶜ) = !(decide (z ∈ A) || decide (z ∈ B)) :=
    fun z ↦ by simp [Finset.mem_compl]
  dsimp only [turnCrosses]; rw [h1 u, h1 v, h2 u, h2 v]; exact bool_xor_inter_compl_le _ _ _ _

/-- **Turn cut submodularity (union form)**: for every word $w$ and all subsets
$A, B \subseteq \mathrm{Fin}\,g \times \mathrm{Bool}$,
$\mathrm{cut}_w(A \cap B) + \mathrm{cut}_w(A \cup B) \le \mathrm{cut}_w(A) +
\mathrm{cut}_w(B)$. -/
theorem turnCutCap_inter_add_union_le {g : ℕ} (w : List (Fin g × Bool))
    (A B : Finset (Fin g × Bool)) :
    turnCutCap w (A ∩ B) + turnCutCap w (A ∪ B) ≤ turnCutCap w A + turnCutCap w B := by
  simpa only [turnCutCap_compl] using turnCutCap_inter_add_compl_le w A B

end TurnCutSubmodularity

/-! ### Local Hoare Pieces and Hoare's Exact Cut-Capacity Identity -/

section HoareCutIdentity

private def hoareBoundary {g : ℕ} (A : Finset (Fin g × Bool)) (a prev curr : Fin g × Bool) :
    List (Fin g × Bool) :=
  if prev = SignedGen.bar a ∧ curr ∈ A.erase a then []
  else if SignedGen.bar prev ∈ A.erase a then
    if curr ∈ A.erase a then [] else [SignedGen.bar a]
  else
    if curr ∈ A.erase a then [a] else []

private def hoarePiece {g : ℕ} (A : Finset (Fin g × Bool)) (a prev curr next : Fin g × Bool) :
    List (Fin g × Bool) :=
  if curr = a then
    if SignedGen.bar prev ∈ A.erase a then [] else [a]
  else if curr = SignedGen.bar a then
    hoareBoundary A a prev curr ++ (if next ∈ A.erase a then [] else [SignedGen.bar a])
  else
    hoareBoundary A a prev curr ++ [curr]

private def hoareCoboundary {g : ℕ} (A : Finset (Fin g × Bool)) (a u v : Fin g × Bool) : ℕ :=
  if u = SignedGen.bar a ∧ v ∉ A.erase a then 1 else 0

private def hoareConj {g : ℕ} (A : Finset (Fin g × Bool)) (a u v : Fin g × Bool) :
    FreeGroup (Fin g) :=
  if SignedGen.bar u ∈ A.erase a ∨ (u = SignedGen.bar a ∧ v ∈ A.erase a) then mk [a] else 1

private def hoareCanPrecede {g : ℕ} (A : Finset (Fin g × Bool)) (a u v x : Fin g × Bool) : Prop :=
  if u = a then x = a ∨ SignedGen.bar x ∈ A.erase a
  else if u = SignedGen.bar a then
    x = SignedGen.bar a ∨ (v ∈ A.erase a ∧ x ≠ a ∧ SignedGen.bar x ∉ A.erase a)
  else x = u

private lemma isWhiteheadCut_erase_props {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) :
    a ∈ A ∧ SignedGen.bar a ∉ A ∧ a ≠ SignedGen.bar a ∧
      SignedGen.bar a ∉ A.erase a ∧ a ∉ A.erase a := by
  obtain ⟨haA, hbarA⟩ := (isWhiteheadCut_iff A a).mp hcut
  exact ⟨haA, hbarA, (SignedGen.bar_ne_self a).symm,
    fun h ↦ hbarA (Finset.mem_of_mem_erase h), Finset.notMem_erase a A⟩

private lemma isReduced_pair_of_ne_bar {α : Type*} (z₁ z₂ : α × Bool)
    (hne : z₁ ≠ SignedGen.bar z₂) : IsReduced [z₁, z₂] :=
  (isReduced_cons_cons_iff z₁ z₂ []).mpr ⟨hne, IsReduced.singleton⟩

private lemma hoareConj_mul_mk_hoareBoundary {g : ℕ} (A : Finset (Fin g × Bool))
    (a prev curr : Fin g × Bool) :
    hoareConj A a prev curr * mk (hoareBoundary A a prev curr) =
      if curr ∈ A.erase a then mk [a] else 1 := by
  have hinv := mk_singleton_bar a
  dsimp only [hoareConj, hoareBoundary]
  by_cases h1 : prev = SignedGen.bar a ∧ curr ∈ A.erase a
  · simp [h1.1, h1.2, ← one_eq_mk]
  · simp only [h1, ↓reduceIte, or_false]
    by_cases hbp : SignedGen.bar prev ∈ A.erase a <;> by_cases hc : curr ∈ A.erase a <;>
      simp only [hbp, hc, ↓reduceIte, ← one_eq_mk, hinv, mul_one, one_mul, mul_inv_cancel]

private lemma hoareBoundary_of_notMem {g : ℕ} {A : Finset (Fin g × Bool)}
    {a prev curr : Fin g × Bool} (hc : curr ∉ A.erase a) :
    hoareBoundary A a prev curr =
      if SignedGen.bar prev ∈ A.erase a then [SignedGen.bar a] else [] := by
  simp [hoareBoundary, hc]

private lemma hoareBoundary_cases {g : ℕ} (A : Finset (Fin g × Bool))
    (a prev curr : Fin g × Bool) :
    (hoareBoundary A a prev curr = [a] ∧
        prev ≠ SignedGen.bar a ∧ SignedGen.bar prev ∉ A.erase a) ∨
      (hoareBoundary A a prev curr = [SignedGen.bar a] ∧
        SignedGen.bar prev ∈ A.erase a ∧ curr ∉ A.erase a) ∨
      (hoareBoundary A a prev curr = [] ∧
        (prev = SignedGen.bar a ∨ (SignedGen.bar prev ∈ A.erase a ↔ curr ∈ A.erase a))) := by
  dsimp only [hoareBoundary]
  by_cases hp : prev = SignedGen.bar a <;>
    by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
    by_cases hc : curr ∈ A.erase a <;>
    simp [hp, hbp, hc]

private lemma hoarePiece_isReduced {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) (prev curr next : Fin g × Bool) :
    IsReduced (hoarePiece A a prev curr next) := by
  obtain ⟨_, _, _, hbar_not_er, _⟩ := isWhiteheadCut_erase_props hcut
  by_cases hca : curr = a
  · subst curr
    by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
      simp [hoarePiece, hbp, IsReduced.nil, IsReduced.singleton]
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er]
      by_cases hbp : SignedGen.bar prev ∈ A.erase a <;> by_cases hn : next ∈ A.erase a <;>
        simp [hbp, hn, IsReduced.nil, IsReduced.singleton,
          isReduced_pair_of_ne_bar (SignedGen.bar a) (SignedGen.bar a) (by simp [hc_ne_a])]
    · simp only [hoarePiece, hca, hcbar, ↓reduceIte]
      rcases hoareBoundary_cases A a prev curr with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb]
      · exact isReduced_pair_of_ne_bar a curr fun h ↦
          hcbar (by simpa using (congrArg SignedGen.bar h).symm)
      · exact isReduced_pair_of_ne_bar (SignedGen.bar a) curr fun h ↦
          hca (by simpa using (congrArg SignedGen.bar h).symm)
      · exact IsReduced.singleton

private lemma hoarePiece_length_eq {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {prev curr next : Fin g × Bool}
    (hprev : prev ≠ SignedGen.bar curr) :
    (hoarePiece A a prev curr next).length + (if curr.1 = a.1 then 1 else 0) +
        hoareCoboundary A a prev curr =
      1 + (turnCrosses A (SignedGen.bar prev, curr)).toNat + hoareCoboundary A a curr next := by
  obtain ⟨haA, hbarA, ha_ne_bar, hbar_not_er, ha_not_er⟩ := isWhiteheadCut_erase_props hcut
  have hbp_er : ∀ {u : Fin g × Bool}, u ≠ SignedGen.bar a →
      (SignedGen.bar u ∈ A.erase a ↔ SignedGen.bar u ∈ A) :=
    fun hp ↦ Finset.mem_erase.trans
      (and_iff_right fun h ↦ hp (by simpa using congrArg SignedGen.bar h))
  by_cases hca : curr = a
  · subst curr
    by_cases hbpA : SignedGen.bar prev ∈ A <;>
      simp [hoarePiece, hoareCoboundary, turnCrosses, hprev, hbp_er hprev, hbpA, haA, ha_ne_bar]
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er]
      by_cases hp_bar : prev = SignedGen.bar a
      · subst prev
        by_cases hn : next ∈ A.erase a <;>
          simp [hoareCoboundary, turnCrosses, ha_not_er, haA, hbarA, hn]
      · by_cases hbpA : SignedGen.bar prev ∈ A <;> by_cases hn : next ∈ A.erase a <;>
          simp [hoareCoboundary, turnCrosses, hp_bar, hbp_er hp_bar, hbpA, hbarA, hn]
    · have hc_fst : curr.1 ≠ a.1 := fun h ↦
        ((SignedGen.fst_eq_iff_eq_or_eq_bar curr a).mp h).elim hca hcbar
      have hc_er : curr ∈ A.erase a ↔ curr ∈ A := Finset.mem_erase.trans (and_iff_right hca)
      simp only [hoarePiece, hoareBoundary, hoareCoboundary, hca, hcbar, hc_fst, ↓reduceIte]
      by_cases hp_bar : prev = SignedGen.bar a
      · subst prev; by_cases hcA : curr ∈ A <;> simp [turnCrosses, ha_not_er, haA, hc_er, hcA]
      · by_cases hbpA : SignedGen.bar prev ∈ A <;> by_cases hcA : curr ∈ A <;>
          simp [turnCrosses, hp_bar, hbp_er hp_bar, hbpA, hc_er, hcA]

private lemma whiteheadAut_mk_eq_hoareConj_mul {g : ℕ} {A : Finset (Fin g × Bool)}
    {a : Fin g × Bool} (hcut : IsWhiteheadCut A a) {prev curr next : Fin g × Bool}
    (hprev : prev ≠ SignedGen.bar curr) :
    whiteheadAut A a (mk [curr]) =
      hoareConj A a prev curr * mk (hoarePiece A a prev curr next) *
        (hoareConj A a curr next)⁻¹ := by
  obtain ⟨_, _, ha_ne_bar, hbar_not_er, ha_not_er⟩ := isWhiteheadCut_erase_props hcut
  rw [whiteheadAut_mk_singleton hcut curr]
  by_cases hca : curr = a
  · subst curr
    by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
      simp [hoarePiece, hoareConj, hbp, hprev, ha_not_er, hbar_not_er, ha_ne_bar, ← one_eq_mk]
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      have hinv := mk_singleton_bar a
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, ← mul_mk, ← mul_assoc,
        hoareConj_mul_mk_hoareBoundary, hbar_not_er, SignedGen.bar_bar, ha_not_er, one_mul, mul_one]
      by_cases hn : next ∈ A.erase a <;> simp [hoareConj, ha_not_er, hn, hinv, ← one_eq_mk]
    · simp only [hoarePiece, hca, hcbar, ↓reduceIte, ← mul_mk, ← mul_assoc,
        hoareConj_mul_mk_hoareBoundary]
      congr 1; by_cases hbc : SignedGen.bar curr ∈ A.erase a <;> simp [hoareConj, hcbar, hbc]

private lemma hoareCanPrecede_self {g : ℕ} (A : Finset (Fin g × Bool))
    (a u v : Fin g × Bool) : hoareCanPrecede A a u v u := by
  dsimp only [hoareCanPrecede]
  by_cases h1 : u = a <;> by_cases h2 : u = SignedGen.bar a <;> simp [h1, h2]

private lemma getLast?_hoarePiece_eq {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {prev curr next t : Fin g × Bool}
    (ht : (hoarePiece A a prev curr next).getLast? = some t) : t = curr := by
  obtain ⟨_, _, _, hbar_not_er, _⟩ := isWhiteheadCut_erase_props hcut
  by_cases hca : curr = a
  · subst curr
    by_cases hbp : SignedGen.bar prev ∈ A.erase a
    · simp [hoarePiece, hbp] at ht
    · simp only [hoarePiece, hbp, ↓reduceIte, List.getLast?_singleton, Option.some.injEq] at ht
      exact ht.symm
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er] at ht
      by_cases hbp : SignedGen.bar prev ∈ A.erase a <;> by_cases hn : next ∈ A.erase a
      · simp only [hbp, hn, ↓reduceIte, List.append_nil, List.getLast?_singleton,
          Option.some.injEq] at ht; exact ht.symm
      · simp only [hbp, hn, ↓reduceIte, List.cons_append, List.nil_append,
          List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ht
        exact ht.symm
      · simp [hbp, hn] at ht
      · simp only [hbp, hn, ↓reduceIte, List.nil_append, List.getLast?_singleton,
          Option.some.injEq] at ht; exact ht.symm
    · simp only [hoarePiece, hca, hcbar, ↓reduceIte, List.getLast?_concat, Option.some.injEq] at ht
      exact ht.symm

private lemma ne_bar_a_of_hoareCanPrecede {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {prev curr x : Fin g × Bool}
    (hp_bar : prev ≠ SignedGen.bar a) (hbp : SignedGen.bar prev ∉ A.erase a)
    (hx : hoareCanPrecede A a prev curr x) : x ≠ SignedGen.bar a := by
  obtain ⟨_, _, ha_ne_bar, _, ha_not_er⟩ := isWhiteheadCut_erase_props hcut
  by_cases hpa : prev = a
  · subst prev; simp only [hoareCanPrecede, ↓reduceIte] at hx
    exact hx.elim (fun h ↦ h ▸ ha_ne_bar) fun hbx h ↦
      ha_not_er (by rwa [h, SignedGen.bar_bar] at hbx)
  · simp only [hoareCanPrecede, hpa, hp_bar, ↓reduceIte] at hx; exact hx ▸ hp_bar

private lemma ne_a_of_hoareCanPrecede {g : ℕ} {A : Finset (Fin g × Bool)}
    {a prev curr x : Fin g × Bool} (hpa : prev ≠ a)
    (hnot : prev ≠ SignedGen.bar a ∨ curr ∉ A.erase a)
    (hx : hoareCanPrecede A a prev curr x) : x ≠ a := by
  by_cases hp_bar : prev = SignedGen.bar a
  · subst prev
    have hc_not : curr ∉ A.erase a := hnot.resolve_left (not_not.mpr rfl)
    simp only [hoareCanPrecede, SignedGen.bar_ne_self a, hc_not, false_and, or_false,
      ↓reduceIte] at hx
    exact hx ▸ SignedGen.bar_ne_self a
  · simp only [hoareCanPrecede, hpa, hp_bar, ↓reduceIte] at hx; exact hx ▸ hpa

private lemma hoarePiece_head_ne_bar {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {prev curr next s x : Fin g × Bool}
    (hprev : prev ≠ SignedGen.bar curr)
    (hs : (hoarePiece A a prev curr next).head? = some s)
    (hx : hoareCanPrecede A a prev curr x) : x ≠ SignedGen.bar s := by
  obtain ⟨_, _, _, hbar_not_er, _⟩ := isWhiteheadCut_erase_props hcut
  by_cases hca : curr = a
  · subst curr
    by_cases hbp : SignedGen.bar prev ∈ A.erase a
    · simp [hoarePiece, hbp] at hs
    · simp only [hoarePiece, hbp, ↓reduceIte, List.head?_cons, Option.some.injEq] at hs
      exact hs ▸ ne_bar_a_of_hoareCanPrecede hcut hprev hbp hx
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      have hpa : prev ≠ a := fun hp ↦ hprev (by rw [hp, SignedGen.bar_bar])
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er] at hs
      have hs_eq : s = SignedGen.bar a := by
        by_cases hbp : SignedGen.bar prev ∈ A.erase a <;> by_cases hn : next ∈ A.erase a
        · simp only [hbp, hn, ↓reduceIte, List.append_nil, List.head?_cons,
            Option.some.injEq] at hs; exact hs.symm
        · simp only [hbp, hn, ↓reduceIte, List.cons_append, List.head?_cons,
            Option.some.injEq] at hs; exact hs.symm
        · simp [hbp, hn] at hs
        · simp only [hbp, hn, ↓reduceIte, List.nil_append, List.head?_cons,
            Option.some.injEq] at hs; exact hs.symm
      rw [hs_eq, SignedGen.bar_bar]; exact ne_a_of_hoareCanPrecede hpa (Or.inr hbar_not_er) hx
    · simp only [hoarePiece, hca, hcbar, ↓reduceIte] at hs
      rcases hoareBoundary_cases A a prev curr with
        ⟨hb, hp_bar, hbp⟩ | ⟨hb, hbp, hc_not⟩ | ⟨hb, hsame⟩
      · rw [hb, List.cons_append, List.head?_cons, Option.some.injEq] at hs
        exact hs ▸ ne_bar_a_of_hoareCanPrecede hcut hp_bar hbp hx
      · rw [hb, List.cons_append, List.head?_cons, Option.some.injEq] at hs
        rw [← hs, SignedGen.bar_bar]
        exact ne_a_of_hoareCanPrecede (fun hp ↦ hbar_not_er (by rwa [hp] at hbp)) (Or.inr hc_not) hx
      · rw [hb, List.nil_append, List.head?_cons, Option.some.injEq] at hs
        rw [← hs]; intro hxeq; subst x
        by_cases hpa : prev = a
        · subst prev
          have hc_not : curr ∉ A.erase a := fun hc ↦
            hbar_not_er ((hsame.resolve_left (SignedGen.bar_ne_self a).symm).mpr hc)
          simp only [hoareCanPrecede, ↓reduceIte, SignedGen.bar_bar] at hx
          exact hx.elim (fun h ↦ hcbar (by simpa using congrArg SignedGen.bar h)) hc_not
        · by_cases hp_bar : prev = SignedGen.bar a
          · subst prev
            simp only [hoareCanPrecede, SignedGen.bar_ne_self a, SignedGen.bar_bar, ↓reduceIte]
              at hx
            exact hx.elim (fun h ↦ hca (by simpa using congrArg SignedGen.bar h))
              fun ⟨hc_er, _, hnot⟩ ↦ hnot hc_er
          · simp only [hoareCanPrecede, hpa, hp_bar, ↓reduceIte] at hx; exact hprev hx.symm

private lemma hoarePiece_empty_transfer {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {prev curr next x : Fin g × Bool}
    (hprev : prev ≠ SignedGen.bar curr)
    (hemp : hoarePiece A a prev curr next = [])
    (hx : hoareCanPrecede A a prev curr x) : hoareCanPrecede A a curr next x := by
  obtain ⟨_, _, _, hbar_not_er, _⟩ := isWhiteheadCut_erase_props hcut
  by_cases hca : curr = a
  · subst curr
    have hbp : SignedGen.bar prev ∈ A.erase a := by by_contra h; simp [hoarePiece, h] at hemp
    have hpa : prev ≠ a := fun hp ↦ hbar_not_er (by rwa [hp] at hbp)
    simp only [hoareCanPrecede, hpa, hprev, ↓reduceIte] at hx ⊢; exact Or.inr (hx ▸ hbp)
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      have hpa : prev ≠ a := fun hp ↦ hprev (by rw [hp, SignedGen.bar_bar])
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er,
        List.append_eq_nil_iff] at hemp
      have hbp : SignedGen.bar prev ∉ A.erase a := fun h ↦ by simp [h] at hemp
      have hn : next ∈ A.erase a := by by_contra h; simp [h] at hemp
      by_cases hp_bar : prev = SignedGen.bar a
      · subst prev
        simp only [hoareCanPrecede, hc_ne_a, hbar_not_er, false_and, or_false, ↓reduceIte] at hx ⊢
        exact Or.inl hx
      · simp only [hoareCanPrecede, hpa, hp_bar, hc_ne_a, ↓reduceIte] at hx ⊢
        exact hx ▸ Or.inr ⟨hn, hpa, hbp⟩
    · simp [hoarePiece, hca, hcbar] at hemp

private def hoareChain {g : ℕ} (A : Finset (Fin g × Bool)) (a prev : Fin g × Bool) :
    List (Fin g × Bool) → Fin g × Bool → Fin g × Bool → List (Fin g × Bool)
  | [], _, _ => []
  | [c], n₀, _ => hoarePiece A a prev c n₀
  | c :: d :: rest, n₀, n₁ => hoarePiece A a prev c d ++ hoareChain A a c (d :: rest) n₀ n₁

private lemma hoareChain_props {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) :
    ∀ (L : List (Fin g × Bool)) (prev n₀ n₁ : Fin g × Bool), L ≠ [] →
      IsReduced (prev :: (L ++ [n₀])) → n₀ ≠ SignedGen.bar n₁ →
      IsReduced (hoareChain A a prev L n₀ n₁) ∧
        (hoareChain A a prev L n₀ n₁).length + genOccCount L a.1 +
            hoareCoboundary A a prev (L.headD prev) =
          L.length + (List.zip ((prev :: L.dropLast).map SignedGen.bar) L).countP (turnCrosses A) +
            hoareCoboundary A a (L.getLastD prev) n₀ ∧
        whiteheadAut A a (mk L) = hoareConj A a prev (L.headD prev) *
          mk (hoareChain A a prev L n₀ n₁) * (hoareConj A a (L.getLastD prev) n₀)⁻¹ ∧
        (∀ s, (hoareChain A a prev L n₀ n₁).head? = some s →
          ∀ x, hoareCanPrecede A a prev (L.headD prev) x → x ≠ SignedGen.bar s) ∧
        (∀ t, (hoareChain A a prev L n₀ n₁).getLast? = some t →
          hoareCanPrecede A a (L.getLastD prev) n₀ t) ∧
        (hoareChain A a prev L n₀ n₁ = [] → ∀ x, hoareCanPrecede A a prev (L.headD prev) x →
          hoareCanPrecede A a (L.getLastD prev) n₀ x)
  | [], _, _, _, hne, _, _ => (hne rfl).elim
  | [c], prev, n₀, _, _, hred, _ => by
      simp only [List.singleton_append, isReduced_cons_cons_iff] at hred
      have hp_len := hoarePiece_length_eq hcut (next := n₀) hred.1
      refine ⟨hoarePiece_isReduced hcut prev c n₀, ?_,
        whiteheadAut_mk_eq_hoareConj_mul hcut hred.1,
        fun _ hs _ hx ↦ hoarePiece_head_ne_bar hcut hred.1 hs hx,
        fun _ ht ↦ getLast?_hoarePiece_eq hcut ht ▸ hoareCanPrecede_self A a c n₀,
        fun hemp _ hx ↦ hoarePiece_empty_transfer hcut hred.1 hemp hx⟩
      change (hoarePiece A a prev c n₀).length + genOccCount [c] a.1 + hoareCoboundary A a prev c =
        1 + [(SignedGen.bar prev, c)].countP (turnCrosses A) + hoareCoboundary A a c n₀
      rw [genOccCount_cons, genOccCount_nil, countP_cons_toNat, List.countP_nil]; omega
  | c :: d :: rest, prev, n₀, n₁, _, hred, hn₀₁ => by
      simp only [List.cons_append, isReduced_cons_cons_iff] at hred
      have hred_tail : IsReduced (c :: ((d :: rest) ++ [n₀])) := by
        simp only [List.cons_append, isReduced_cons_cons_iff]; exact ⟨hred.2.1, hred.2.2⟩
      have hp_len := hoarePiece_length_eq hcut (next := d) hred.1
      have hp_mk := whiteheadAut_mk_eq_hoareConj_mul hcut (next := d) hred.1
      obtain ⟨ih_red, ih_len, ih_mk, ih_head, ih_last, ih_emp⟩ :=
        hoareChain_props hcut (d :: rest) c n₀ n₁ (List.cons_ne_nil d rest) hred_tail hn₀₁
      simp only [List.headD_cons] at ih_len ih_mk ih_head ih_emp ⊢
      have hlast_eq : (c :: d :: rest).getLastD prev = (d :: rest).getLastD c := by
        simp [List.getLastD]
      have hc_def : hoareChain A a prev (c :: d :: rest) n₀ n₁ =
          hoarePiece A a prev c d ++ hoareChain A a c (d :: rest) n₀ n₁ := rfl
      rw [hc_def]
      set P := hoarePiece A a prev c d; set Q := hoareChain A a c (d :: rest) n₀ n₁
      refine ⟨isReduced_append_of_boundary (hoarePiece_isReduced hcut prev c d) ih_red
        fun u v hu hv ↦ ih_head v hv u
          (getLast?_hoarePiece_eq hcut hu ▸ hoareCanPrecede_self A a c d),
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hlast_eq, genOccCount_cons c (d :: rest), List.length_cons]
        have hc2 : (List.zip ((prev :: (c :: d :: rest).dropLast).map SignedGen.bar)
            (c :: d :: rest)).countP (turnCrosses A) =
            (List.zip ((c :: (d :: rest).dropLast).map SignedGen.bar) (d :: rest)).countP
              (turnCrosses A) + (turnCrosses A (SignedGen.bar prev, c)).toNat :=
          countP_cons_toNat _ _ _
        rw [hc2]; omega
      · rw [hlast_eq, show mk (c :: d :: rest) = mk [c] * mk (d :: rest) by
            rw [mul_mk, List.singleton_append], _root_.map_mul, hp_mk, ih_mk, ← mul_mk]
        group
      · intro s hs x hx; by_cases hP : P = []
        · rw [hP, List.nil_append] at hs
          exact ih_head s hs x (hoarePiece_empty_transfer hcut hred.1 hP hx)
        · rw [List.head?_append_of_ne_nil _ hP] at hs
          exact hoarePiece_head_ne_bar hcut hred.1 hs hx
      · intro t ht; rw [hlast_eq]; by_cases hQ : Q = []
        · rw [hQ, List.append_nil] at ht
          exact ih_emp hQ t (getLast?_hoarePiece_eq hcut ht ▸ hoareCanPrecede_self A a c d)
        · rw [List.getLast?_append_of_ne_nil _ hQ] at ht; exact ih_last t ht
      · intro hemp x hx; rw [hlast_eq]
        exact ih_emp (List.append_eq_nil_iff.mp hemp).2 x
          (hoarePiece_empty_transfer hcut hred.1 (List.append_eq_nil_iff.mp hemp).1 hx)

private lemma countP_zip_getLast_dropLast_eq_turnCutCap {g : ℕ} (C : Finset (Fin g × Bool))
    (M : List (Fin g × Bool)) (hM : M ≠ []) :
    (List.zip ((M.getLast hM :: M.dropLast).map SignedGen.bar) M).countP (turnCrosses C) =
      turnCutCap M C := by
  cases M with
  | nil => exact (hM rfl).elim
  | cons m₀ mrest =>
    dsimp only [turnCutCap, cyclicTurns]
    cases mrest using List.reverseRecOn with
    | nil => simp
    | append_singleton mid t =>
      have hgl : (m₀ :: (mid ++ [t])).getLast hM = t := by simp
      have hdl : (m₀ :: (mid ++ [t])).dropLast = m₀ :: mid := by
        rw [← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil t []),
          List.dropLast_singleton, List.append_nil]
      rw [hgl, hdl]
      have hm1 : (m₀ :: (mid ++ [t])).map SignedGen.bar =
          (m₀ :: mid).map SignedGen.bar ++ [SignedGen.bar t] := by simp [List.cons_append]
      have hz2 : List.zip ((m₀ :: (mid ++ [t])).map SignedGen.bar) ((mid ++ [t]) ++ [m₀]) =
          List.zip ((m₀ :: mid).map SignedGen.bar) (mid ++ [t]) ++ [(SignedGen.bar t, m₀)] := by
        rw [hm1, List.zip_append (by simp)]; rfl
      change ((SignedGen.bar t, m₀) ::
        List.zip ((m₀ :: mid).map SignedGen.bar) (mid ++ [t])).countP (turnCrosses C) = _
      rw [hz2, List.countP_cons, List.countP_append, List.countP_singleton, Nat.add_comm]

private def hoareCyclicWord {g : ℕ} (A : Finset (Fin g × Bool)) (a s₀ : Fin g × Bool)
    (rest : List (Fin g × Bool)) : List (Fin g × Bool) :=
  hoareChain A a ((s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)) (s₀ :: rest) s₀
    ((rest ++ [s₀]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil s₀ [])))

private lemma hoareCyclicWord_props {g : ℕ} {A : Finset (Fin g × Bool)} {a s₀ : Fin g × Bool}
    {rest : List (Fin g × Bool)} (hcut : IsWhiteheadCut A a)
    (hw : IsCyclicallyReduced (s₀ :: rest)) :
    IsCyclicallyReduced (hoareCyclicWord A a s₀ rest) ∧
      (whiteheadAut A a (mk (s₀ :: rest))).cyclicNorm = (hoareCyclicWord A a s₀ rest).length ∧
      whiteheadAut A a (mk (s₀ :: rest)) =
        hoareConj A a ((s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)) s₀ *
          mk (hoareCyclicWord A a s₀ rest) *
          (hoareConj A a ((s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)) s₀)⁻¹ ∧
      (hoareCyclicWord A a s₀ rest).length + genOccCount (s₀ :: rest) a.1 =
        (s₀ :: rest).length + turnCutCap (s₀ :: rest) A := by
  obtain ⟨hw_red, hw_ends⟩ := (isCyclicallyReduced_iff_head_getLast (s₀ :: rest)).mp hw
  set s_last := (s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)
  have hlast_opt : (s₀ :: rest).getLast? = some s_last := List.getLast?_eq_some_getLast _
  have hs_last_s₀ : s_last ≠ SignedGen.bar s₀ := fun h ↦
    hw_ends s₀ s_last rfl hlast_opt (by rw [h, SignedGen.bar_bar])
  have hred_ext : IsReduced (s_last :: ((s₀ :: rest) ++ [s₀])) := by
    have h1 : IsReduced ([s_last] ++ (s₀ :: rest)) :=
      isReduced_append_of_boundary IsReduced.singleton hw_red fun u v hu hv ↦ by
        simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hu hv
        exact hu ▸ hv ▸ hs_last_s₀
    simpa using isReduced_append_of_boundary h1 IsReduced.singleton fun u v hu hv ↦ by
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s₀ rest), hlast_opt,
        Option.some.injEq] at hu
      simp only [List.head?_cons, Option.some.injEq] at hv; exact hu ▸ hv ▸ hs_last_s₀
  set s₁ := (rest ++ [s₀]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil s₀ []))
  have hs₀_s₁ : s₀ ≠ SignedGen.bar s₁ := by
    cases rest with
    | nil => exact hs_last_s₀
    | cons d tl => exact ((isReduced_cons_cons_iff s₀ d tl).mp hw_red).1
  obtain ⟨hW_red, hW_len, hW_mk, hW_head, hW_last, _⟩ :=
    hoareChain_props hcut (s₀ :: rest) s_last s₀ s₁ (List.cons_ne_nil s₀ rest) hred_ext hs₀_s₁
  have hheadD : (s₀ :: rest).headD s_last = s₀ := rfl
  have hlastD : (s₀ :: rest).getLastD s_last = s_last := by
    rw [List.getLastD_eq_getLast?, hlast_opt]; rfl
  rw [hheadD, hlastD] at hW_len hW_mk; rw [hheadD] at hW_head; rw [hlastD] at hW_last
  have hW_cyc : IsCyclicallyReduced (hoareCyclicWord A a s₀ rest) :=
    (isCyclicallyReduced_iff_head_getLast _).mpr ⟨hW_red, fun u v hu hv huv ↦
      (hW_head u hu v (hW_last v hv)) (by rw [huv, SignedGen.bar_bar])⟩
  have hnormW : (whiteheadAut A a (mk (s₀ :: rest))).cyclicNorm =
      (hoareCyclicWord A a s₀ rest).length := by
    have hconj : (hoareConj A a s_last s₀)⁻¹ * whiteheadAut A a (mk (s₀ :: rest)) *
        ((hoareConj A a s_last s₀)⁻¹)⁻¹ = mk (hoareCyclicWord A a s₀ rest) := by
      change _ = mk (hoareChain A a s_last (s₀ :: rest) s₀ s₁); rw [hW_mk]; group
    rw [← cyclicNorm_conj (hoareConj A a s_last s₀)⁻¹, hconj,
      cyclicNorm_mk_of_isCyclicallyReduced hW_cyc]
  have hturns_perm : (List.zip ((s_last :: (s₀ :: rest).dropLast).map SignedGen.bar)
      (s₀ :: rest)).countP (turnCrosses A) = turnCutCap (s₀ :: rest) A :=
    countP_zip_getLast_dropLast_eq_turnCutCap A (s₀ :: rest) (List.cons_ne_nil s₀ rest)
  rw [hturns_perm] at hW_len
  exact ⟨hW_cyc, hnormW, hW_mk,
    by change (hoareChain A a s_last (s₀ :: rest) s₀ s₁).length + _ = _; omega⟩

/-- **Hoare's exact Whitehead cut-capacity formula**: for every Whitehead cut $(A, a)$ in rank $g$
and every cyclically reduced word $w \in \mathrm{List}(\mathrm{Fin}\,g \times \mathrm{Bool})$,
$\|W(A, a)(\mathrm{mk}\,w)\|_{\mathrm{cyc}} + \mathrm{occ}_{a.1}(w) = |w| + \mathrm{cut}_w(A)$. -/
theorem cyclicNorm_whiteheadAut_mk_eq {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) {w : List (Fin g × Bool)} (hw : IsCyclicallyReduced w) :
    (whiteheadAut A a (mk w)).cyclicNorm + genOccCount w a.1 =
      w.length + turnCutCap w A := by
  cases w with
  | nil => simp [← one_eq_mk]
  | cons s₀ rest =>
    obtain ⟨_, hnormW, _, hlenW⟩ := hoareCyclicWord_props hcut hw
    rwa [hnormW]

end HoareCutIdentity

/-! ### Disjoint Whitehead Cyclic-Norm Additivity -/

section DisjointCutAdditivity

private def chainCross {g : ℕ} (B : Finset (Fin g × Bool)) :
    Bool → List (Fin g × Bool) → ℕ × Bool
  | inB, [] => (0, inB)
  | inB, x :: xs =>
      let r := chainCross B (decide (SignedGen.bar x ∈ B)) xs
      ((xor inB (decide (x ∈ B))).toNat + r.1, r.2)

private lemma chainCross_append {g : ℕ} (B : Finset (Fin g × Bool)) (inB : Bool)
    (P Q : List (Fin g × Bool)) :
    chainCross B inB (P ++ Q) =
      ((chainCross B inB P).1 + (chainCross B (chainCross B inB P).2 Q).1,
       (chainCross B (chainCross B inB P).2 Q).2) := by
  induction P generalizing inB with
  | nil => simp [chainCross]
  | cons x xs ih =>
    simp only [List.cons_append, chainCross, ih (decide (SignedGen.bar x ∈ B)), Nat.add_assoc]

private lemma chainCross_snd_of_ne_nil {g : ℕ} (B : Finset (Fin g × Bool)) :
    ∀ (W : List (Fin g × Bool)) (inB : Bool) (hW : W ≠ []),
      (chainCross B inB W).2 = decide (SignedGen.bar (W.getLast hW) ∈ B)
  | [], _, hW => (hW rfl).elim
  | [_], _, _ => rfl
  | x :: y :: ys, _, _ =>
      chainCross_snd_of_ne_nil B (y :: ys) (decide (SignedGen.bar x ∈ B)) (List.cons_ne_nil y ys)

private lemma chainCross_fst_eq_zip_countP {g : ℕ} (B : Finset (Fin g × Bool))
    (prev : Fin g × Bool) :
    ∀ L : List (Fin g × Bool),
      (chainCross B (decide (SignedGen.bar prev ∈ B)) L).1 =
        (List.zip ((prev :: L.dropLast).map SignedGen.bar) L).countP (turnCrosses B)
  | [] => rfl
  | [x] => by
      change (turnCrosses B (SignedGen.bar prev, x)).toNat + 0 =
        [(SignedGen.bar prev, x)].countP (turnCrosses B)
      rw [countP_cons_toNat, List.countP_nil]; omega
  | x :: y :: ys => by
      have ih := chainCross_fst_eq_zip_countP B x (y :: ys)
      change (turnCrosses B (SignedGen.bar prev, x)).toNat +
          (chainCross B (decide (SignedGen.bar x ∈ B)) (y :: ys)).1 =
        ((SignedGen.bar prev, x) ::
          List.zip ((x :: (y :: ys).dropLast).map SignedGen.bar) (y :: ys)).countP (turnCrosses B)
      rw [ih, countP_cons_toNat, Nat.add_comm]

private def hoareDisjointState {g : ℕ} (A B : Finset (Fin g × Bool))
    (a p₀ prev curr : Fin g × Bool) : Bool :=
  (decide (prev = SignedGen.bar a) && decide (curr ∈ A.erase a) &&
    decide (SignedGen.bar p₀ ∈ B)) || decide (SignedGen.bar prev ∈ B)

private def hoareDisjointCob {g : ℕ} (a u : Fin g × Bool) (st : Bool) : ℕ :=
  if u = SignedGen.bar a ∧ st = true then 1 else 0

private lemma hoarePiece_disjoint_local {g : ℕ} {A B : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsWhiteheadCut A a) (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B)
    {bIdx : Fin g} (hb_ne : bIdx ≠ a.1) (p₀ prev curr next : Fin g × Bool) :
    genOccCount (hoarePiece A a prev curr next) bIdx = (if curr.1 = bIdx then 1 else 0) ∧
      (chainCross B (hoareDisjointState A B a p₀ prev curr)
          (hoarePiece A a prev curr next)).2 = hoareDisjointState A B a prev curr next ∧
      (chainCross B (hoareDisjointState A B a p₀ prev curr)
          (hoarePiece A a prev curr next)).1 +
        hoareDisjointCob a curr (hoareDisjointState A B a prev curr next) =
        (turnCrosses B (SignedGen.bar prev, curr)).toNat +
          hoareDisjointCob a prev (hoareDisjointState A B a p₀ prev curr) := by
  obtain ⟨haA, _, ha_ne_bar, hbar_not_er, ha_not_er⟩ := isWhiteheadCut_erase_props ha
  have ha_notB : a ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj haA h
  have ha_fst : a.1 ≠ bIdx := hb_ne.symm
  have hnotB_of_er : ∀ {z}, z ∈ A.erase a → z ∉ B :=
    fun h hb ↦ Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h) hb
  dsimp only [hoareDisjointState, hoareDisjointCob]
  by_cases hca : curr = a
  · subst curr
    by_cases hprev_bar : prev = SignedGen.bar a <;>
      by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
      by_cases hbpB : SignedGen.bar prev ∈ B
    all_goals
      first
      | exact False.elim (hnotB_of_er hbp hbpB)
      | exact False.elim (ha_not_er (by rwa [hprev_bar, SignedGen.bar_bar] at hbp))
      | simp [hoarePiece, chainCross, turnCrosses, hbp, hprev_bar, hbpB, ha_not_er, ha_notB, haB,
          ha_ne_bar, ha_fst]
  · by_cases hcbar : curr = SignedGen.bar a
    · subst curr
      have hc_ne_a : SignedGen.bar a ≠ a := SignedGen.bar_ne_self a
      simp only [hoarePiece, hc_ne_a, ↓reduceIte, hoareBoundary_of_notMem hbar_not_er]
      by_cases hprev_bar : prev = SignedGen.bar a <;>
        by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
        by_cases hn : next ∈ A.erase a <;>
        by_cases hbpB : SignedGen.bar prev ∈ B
      all_goals
        first
        | exact False.elim (hnotB_of_er hbp hbpB)
        | simp [chainCross, turnCrosses, hprev_bar, hbp, hbpB, hbar_not_er, hn,
            ha_notB, haB, ha_fst]
    · have hb_occ : genOccCount (hoareBoundary A a prev curr) bIdx = 0 := by
        dsimp only [hoareBoundary]; split_ifs <;> simp [ha_fst]
      have hne_nil : hoareBoundary A a prev curr ++ [curr] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil curr [])
      refine ⟨by simp [hoarePiece, hca, hcbar, hb_occ], by
        simp only [hoarePiece, hca, hcbar, ↓reduceIte,
          chainCross_snd_of_ne_nil B _ _ hne_nil, List.getLast_append_singleton,
          decide_false, Bool.false_and, Bool.false_or], ?_⟩
      simp only [hoarePiece, hca, hcbar, ↓reduceIte, false_and]
      by_cases hprev_bar : prev = SignedGen.bar a <;>
        by_cases hbp : SignedGen.bar prev ∈ A.erase a <;>
        by_cases hc_er : curr ∈ A.erase a <;>
        by_cases hp0B : SignedGen.bar p₀ ∈ B <;>
        by_cases hbpB : SignedGen.bar prev ∈ B <;>
        by_cases hcB : curr ∈ B
      all_goals
        first
        | exact False.elim (hnotB_of_er hc_er hcB)
        | exact False.elim (hnotB_of_er hbp hbpB)
        | exact False.elim (ha_not_er (by rwa [hprev_bar, SignedGen.bar_bar] at hbp))
        | exact False.elim (ha_notB (by rwa [hprev_bar, SignedGen.bar_bar] at hbpB))
        | simp [hoareBoundary, chainCross, turnCrosses, hprev_bar, hbp, hc_er,
            hp0B, hbpB, hcB, ha_notB, haB]

private def hoareChainStOut {g : ℕ} (A B : Finset (Fin g × Bool)) (a prev : Fin g × Bool)
    (L : List (Fin g × Bool)) (n₀ : Fin g × Bool) : Bool :=
  hoareDisjointState A B a ((prev :: L.dropLast).getLast (List.cons_ne_nil _ _))
    (L.getLastD prev) n₀

private lemma hoareChain_disjoint_props {g : ℕ} {A B : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (ha : IsWhiteheadCut A a) (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B)
    {bIdx : Fin g} (hb_ne : bIdx ≠ a.1) :
    ∀ (L : List (Fin g × Bool)) (p₀ prev n₀ n₁ : Fin g × Bool), L ≠ [] →
      genOccCount (hoareChain A a prev L n₀ n₁) bIdx = genOccCount L bIdx ∧
        (chainCross B (hoareDisjointState A B a p₀ prev (L.headD prev))
            (hoareChain A a prev L n₀ n₁)).2 = hoareChainStOut A B a prev L n₀ ∧
        (chainCross B (hoareDisjointState A B a p₀ prev (L.headD prev))
            (hoareChain A a prev L n₀ n₁)).1 +
          hoareDisjointCob a (L.getLastD prev) (hoareChainStOut A B a prev L n₀) =
          (List.zip ((prev :: L.dropLast).map SignedGen.bar) L).countP (turnCrosses B) +
            hoareDisjointCob a prev (hoareDisjointState A B a p₀ prev (L.headD prev))
  | [], _, _, _, _, hne => (hne rfl).elim
  | [c], p₀, prev, n₀, _, _ => by
      obtain ⟨hocc, hsnd, hfst⟩ := hoarePiece_disjoint_local ha hdisj haB hb_ne p₀ prev c n₀
      have hgld : ([c] : List (Fin g × Bool)).getLastD prev = c := rfl
      refine ⟨by simpa [hoareChain] using hocc, ?_, ?_⟩
      · dsimp only [hoareChainStOut]
        simpa only [hoareChain, List.headD_cons, hgld, List.dropLast_singleton,
          List.getLast_singleton] using hsnd
      · dsimp only [hoareChainStOut]
        simp only [hoareChain, List.headD_cons, hgld, List.dropLast_singleton,
          List.getLast_singleton, List.map_cons, List.map_nil, List.zip_cons_cons,
          List.zip_nil_right, countP_cons_toNat, List.countP_nil, zero_add]
        exact hfst
  | c :: d :: rest, p₀, prev, n₀, n₁, _ => by
      obtain ⟨hp_occ, hp_snd, hp_fst⟩ := hoarePiece_disjoint_local ha hdisj haB hb_ne p₀ prev c d
      obtain ⟨ih_occ, ih_snd, ih_fst⟩ :=
        hoareChain_disjoint_props ha hdisj haB hb_ne (d :: rest) prev c n₀ n₁
          (List.cons_ne_nil d rest)
      simp only [List.headD_cons] at ih_occ ih_snd ih_fst ⊢
      have hlast_eq : (c :: d :: rest).getLastD prev = (d :: rest).getLastD c := by
        simp [List.getLastD]
      have hdrop_eq : (c :: d :: rest).dropLast = c :: (d :: rest).dropLast := rfl
      have hc_def : hoareChain A a prev (c :: d :: rest) n₀ n₁ =
          hoarePiece A a prev c d ++ hoareChain A a c (d :: rest) n₀ n₁ := rfl
      have hstOut_eq : hoareChainStOut A B a prev (c :: d :: rest) n₀ =
          hoareChainStOut A B a c (d :: rest) n₀ := by
        dsimp only [hoareChainStOut]; rw [hlast_eq]; simp [hdrop_eq]
      rw [hc_def, hlast_eq, hstOut_eq]
      refine ⟨by rw [genOccCount_append, hp_occ, ih_occ, genOccCount_cons c (d :: rest)]; omega,
        by rw [chainCross_append, hp_snd, ih_snd], ?_⟩
      rw [chainCross_append, hp_snd, hdrop_eq, List.map_cons, List.zip_cons_cons,
        countP_cons_toNat]
      omega

/-- **Disjoint Whitehead cyclic-norm additivity**: if $(A, a)$ and $(B, b)$ are disjoint Whitehead
cuts in rank $g$ with $\bar{a} \notin B$, then for all $x \in \mathrm{FreeGroup}(\mathrm{Fin}\,g)$,
$\|W(B, b)(W(A, a)(x))\|_{\mathrm{cyc}} + \|x\|_{\mathrm{cyc}} =
\|W(A, a)(x)\|_{\mathrm{cyc}} + \|W(B, b)(x)\|_{\mathrm{cyc}}$. -/
theorem cyclicNorm_disjoint_whiteheadAut_add_eq {g : ℕ} {A B : Finset (Fin g × Bool)}
    {a b : Fin g × Bool} (ha : IsWhiteheadCut A a) (hb : IsWhiteheadCut B b)
    (hdisj : Disjoint A B) (haB : SignedGen.bar a ∉ B) (x : FreeGroup (Fin g)) :
    (whiteheadAut B b (whiteheadAut A a x)).cyclicNorm + x.cyclicNorm =
      (whiteheadAut A a x).cyclicNorm + (whiteheadAut B b x).cyclicNorm := by
  obtain ⟨w, u, hw, hlen, hux⟩ := exists_isCyclicallyReduced_conj x
  have hconj_aut : ∀ Ψ : MulAut (FreeGroup (Fin g)),
      (Ψ x).cyclicNorm = (Ψ (mk w)).cyclicNorm := fun Ψ ↦ by
    have hx : x = u⁻¹ * mk w * u := by rw [← hux]; group
    rw [hx, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    simpa using cyclicNorm_conj (Ψ u)⁻¹ (Ψ (mk w))
  rw [hlen.symm, hconj_aut (whiteheadAut A a), hconj_aut (whiteheadAut B b),
    show whiteheadAut B b (whiteheadAut A a x) = ((whiteheadAut A a).trans (whiteheadAut B b)) x
      from rfl, hconj_aut ((whiteheadAut A a).trans (whiteheadAut B b)), MulEquiv.trans_apply]
  obtain ⟨haA, _⟩ := (isWhiteheadCut_iff A a).mp ha
  obtain ⟨hbB, _⟩ := (isWhiteheadCut_iff B b).mp hb
  have hb_ne : b.1 ≠ a.1 := fun h ↦
    ((SignedGen.fst_eq_iff_eq_or_eq_bar b a).mp h).elim
      (fun heq ↦ Finset.disjoint_left.mp hdisj haA (heq ▸ hbB)) fun hbar ↦ haB (hbar ▸ hbB)
  cases w with
  | nil => simp [← one_eq_mk]
  | cons s₀ rest =>
    set s_last := (s₀ :: rest).getLast (List.cons_ne_nil s₀ rest)
    set s₁ := (rest ++ [s₀]).head (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil s₀ []))
    obtain ⟨hW_cyc, hnormW, hW_mk, _⟩ := hoareCyclicWord_props ha hw
    set W := hoareCyclicWord A a s₀ rest
    have hW_ne : W ≠ [] := fun hnil ↦ by
      have h1 : whiteheadAut A a (mk (s₀ :: rest)) = 1 := by rw [hW_mk, hnil, ← one_eq_mk]; group
      have htw := congrArg toWord ((whiteheadAut A a).injective (h1.trans (_root_.map_one _).symm))
      rw [toWord_mk, hw.isReduced.reduce_eq, toWord_one] at htw
      exact List.cons_ne_nil s₀ rest htw
    set pLast := (s_last :: (s₀ :: rest).dropLast).getLast (List.cons_ne_nil _ _)
    obtain ⟨hocc_eq, hsnd_eq, hfst_eq⟩ :=
      hoareChain_disjoint_props ha hdisj haB hb_ne (s₀ :: rest) pLast s_last s₀ s₁
        (List.cons_ne_nil s₀ rest)
    have hheadD : (s₀ :: rest).headD s_last = s₀ := rfl
    have hlastD : (s₀ :: rest).getLastD s_last = s_last := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast]; rfl
    have hstOut_loop : hoareChainStOut A B a s_last (s₀ :: rest) s₀ =
        hoareDisjointState A B a pLast s_last s₀ := by dsimp only [hoareChainStOut]; rw [hlastD]
    rw [hheadD, hstOut_loop] at hsnd_eq; rw [hheadD, hlastD, hstOut_loop] at hfst_eq
    change genOccCount W b.1 = genOccCount (s₀ :: rest) b.1 at hocc_eq
    change (chainCross B _ W).2 = _ at hsnd_eq; change (chainCross B _ W).1 + _ = _ at hfst_eq
    have hcab := Nat.add_right_cancel hfst_eq
    have hst_eq_Wlast : hoareDisjointState A B a pLast s_last s₀ =
        decide (SignedGen.bar (W.getLast hW_ne) ∈ B) := by
      rw [← hsnd_eq, chainCross_snd_of_ne_nil B W _ hW_ne]
    rw [hst_eq_Wlast, chainCross_fst_eq_zip_countP B (W.getLast hW_ne) W] at hcab
    have hcut_eq : turnCutCap W B = turnCutCap (s₀ :: rest) B := by
      rw [← countP_zip_getLast_dropLast_eq_turnCutCap B W hW_ne,
        ← countP_zip_getLast_dropLast_eq_turnCutCap B (s₀ :: rest) (List.cons_ne_nil s₀ rest)]
      exact hcab
    have hBA_norm : (whiteheadAut B b (whiteheadAut A a (mk (s₀ :: rest)))).cyclicNorm =
        (whiteheadAut B b (mk W)).cyclicNorm := by
      rw [hW_mk, _root_.map_mul, _root_.map_mul, _root_.map_inv,
        cyclicNorm_conj (whiteheadAut B b (hoareConj A a s_last s₀))]
    have hHoare_B := cyclicNorm_whiteheadAut_mk_eq hb hw
    have hHoare_BW := cyclicNorm_whiteheadAut_mk_eq hb hW_cyc
    have hW_len : W.length = (whiteheadAut A a (mk (s₀ :: rest))).cyclicNorm := hnormW.symm
    rw [hBA_norm]; omega

end DisjointCutAdditivity

/-! ### Concrete Nontrivial Evaluation Witnesses in Genus $2$ -/

section GenusTwoWitnesses

private lemma isCyclicallyReduced_pair_fin_two :
    IsCyclicallyReduced ([(0, true), (1, true)] : List (Fin 2 × Bool)) := by
  refine (isCyclicallyReduced_iff_head_getLast _).mpr
    ⟨(isReduced_cons_cons_iff _ _ []).mpr ⟨by decide, IsReduced.singleton⟩, fun u v hu hv ↦ ?_⟩
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq] at hu hv
  subst hu hv; decide

/-- Positive and negative witnesses for `FreeGroup.turnCrosses` on `Fin 2 × Bool`. -/
theorem exists_turnCrosses_and_not_fin_two :
    (∃ (A : Finset (Fin 2 × Bool)) (p : (Fin 2 × Bool) × (Fin 2 × Bool)),
      turnCrosses A p = true) ∧
      ∃ (A : Finset (Fin 2 × Bool)) (p : (Fin 2 × Bool) × (Fin 2 × Bool)),
        turnCrosses A p = false :=
  ⟨⟨{(0, false)}, ((0, false), (1, true)), by decide⟩,
   ⟨{(0, false), (1, true)}, ((0, false), (1, true)), by decide⟩⟩

/-- Strict submodularity witness for `FreeGroup.turnCutCap` on the cyclically reduced word
`[(0, true), (1, true)]` in rank $2$: the inequality in
`FreeGroup.turnCutCap_inter_add_union_le` is strict ($0 < 2$) for `C₁ = {(0, false)}` and
`C₂ = {(1, true)}`. -/
theorem exists_turnCutCap_strict_submodular_fin_two :
    ∃ (w : List (Fin 2 × Bool)) (C₁ C₂ : Finset (Fin 2 × Bool)),
      IsCyclicallyReduced w ∧ w ≠ [] ∧
        turnCutCap w (C₁ ∩ C₂) + turnCutCap w (C₁ ∪ C₂) <
          turnCutCap w C₁ + turnCutCap w C₂ :=
  ⟨[(0, true), (1, true)], {(0, false)}, {(1, true)},
   isCyclicallyReduced_pair_fin_two, List.cons_ne_nil _ _, by decide⟩

/-- Concrete genus-$2$ evaluation witness for Hoare's cut-capacity identity
`FreeGroup.cyclicNorm_whiteheadAut_mk_eq` on the nontrivial cyclically reduced word
`w = [(0, true), (1, true)]` ($\mathrm{mk}\,w = x_0 x_1 \in F_2$, of cyclic norm $2$):
the geometric Whitehead cut `A = {(0, false), (1, true)}` at `a = (0, false)` has
`turnCutCap w A = 0` and strictly reduces cyclic norm to $1$, while the geometric Whitehead cut
`B = {(0, false), (1, false)}` at `a = (0, false)` has `turnCutCap w B = 2` and strictly increases
cyclic norm to $3$. -/
theorem hoare_cut_witness_fin_two :
    let w : List (Fin 2 × Bool) := [(0, true), (1, true)]
    let A : Finset (Fin 2 × Bool) := {(0, false), (1, true)}
    let B : Finset (Fin 2 × Bool) := {(0, false), (1, false)}
    let a : Fin 2 × Bool := (0, false)
    IsCyclicallyReduced w ∧ IsGeometricWhiteheadCut A a ∧ IsGeometricWhiteheadCut B a ∧
      (mk w).cyclicNorm = 2 ∧ genOccCount w a.1 = 1 ∧ turnCutCap w A = 0 ∧ turnCutCap w B = 2 ∧
      (whiteheadAut A a (mk w)).cyclicNorm = 1 ∧ (whiteheadAut B a (mk w)).cyclicNorm = 3 := by
  dsimp only
  have hw := isCyclicallyReduced_pair_fin_two
  have hA : IsGeometricWhiteheadCut
      ({(0, false), (1, true)} : Finset (Fin 2 × Bool)) (0, false) := by decide
  have hB : IsGeometricWhiteheadCut
      ({(0, false), (1, false)} : Finset (Fin 2 × Bool)) (0, false) := by decide
  have hocc : genOccCount ([(0, true), (1, true)] : List (Fin 2 × Bool)) 0 = 1 := by decide
  have hcapA : turnCutCap ([(0, true), (1, true)] : List (Fin 2 × Bool))
      {(0, false), (1, true)} = 0 := by decide
  have hcapB : turnCutCap ([(0, true), (1, true)] : List (Fin 2 × Bool))
      {(0, false), (1, false)} = 2 := by decide
  have hHoareA := cyclicNorm_whiteheadAut_mk_eq ((isGeometricWhiteheadCut_iff _ _).mp hA).1 hw
  have hHoareB := cyclicNorm_whiteheadAut_mk_eq ((isGeometricWhiteheadCut_iff _ _).mp hB).1 hw
  dsimp only at hHoareA hHoareB; simp only [List.length_cons, List.length_nil] at hHoareA hHoareB
  refine ⟨hw, hA, hB, cyclicNorm_mk_of_isCyclicallyReduced hw, hocc, hcapA, hcapB, ?_, ?_⟩ <;>
    omega

end GenusTwoWitnesses

end FreeGroup
