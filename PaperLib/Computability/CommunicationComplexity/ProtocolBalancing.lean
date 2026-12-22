module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ENat.Lattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balancing Deterministic Communication Protocol Trees

Every deterministic two-party communication protocol tree with `ℓ` leaves can be simulated by an
equivalent deterministic protocol of depth at most `⌈2 log_{3/2} ℓ⌉` under standard Lean axioms. At
each stage when `ℓ ≥ 2`, descending from the root along any child exceeding `(2 / 3) ℓ` leaves finds
a subtree whose leaf count lies in `(ℓ / 3, 2 ℓ / 3]`; Alice and Bob spend two bits testing whether
their inputs reach that subtree, reducing the remaining leaf count by a factor of at most `2 / 3` on
every branch.

## Main definitions

* `PaperLib.Communication.ProtocolSplit`: decomposition of a deterministic protocol tree at an
  interior subtree with rectangular reachability predicates.

## Main results

* `PaperLib.Communication.exists_balanced_protocol`: every protocol `p` admits an equivalent
  protocol `q` with `q.run = p.run` and `q.depth ≤ ⌈2 * Real.logb (3 / 2) p.leafCount⌉₊`.
* `PaperLib.Communication.ecomplexityFun_le_ceil_two_mul_logb_leafCount`: the deterministic
  communication complexity of `p.run` is at most `⌈2 * Real.logb (3 / 2) p.leafCount⌉₊`.

## References

* A. Rao and A. Yehudayoff, *Communication Complexity: and Applications*, Cambridge University
  Press, 2020, Theorem 1.7, `doi:10.1017/9781108671644`.
* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997,
  Lemma 2.8.
-/

public section

namespace PaperLib.Communication

section Balancing

variable {X Y Z : Type*}

/-- Deterministic two-party binary communication protocol tree on inputs `X × Y` with outputs in
`Z`. -/
inductive Protocol (X Y Z : Type*) where
  /-- Leaf outputting a constant value `z : Z`. -/
  | output (z : Z) : Protocol X Y Z
  /-- Alice sends a bit `send x` and branches to `p₀` (on `false`) or `p₁` (on `true`). -/
  | alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z
  /-- Bob sends a bit `send y` and branches to `p₀` (on `false`) or `p₁` (on `true`). -/
  | bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) : Protocol X Y Z

namespace Protocol

/-- Output computed by a deterministic protocol on input pair `(x, y)`. -/
@[expose]
def run : Protocol X Y Z → X → Y → Z
  | .output z, _, _ => z
  | .alice send p₀ p₁, x, y => if send x then p₁.run x y else p₀.run x y
  | .bob send p₀ p₁, x, y => if send y then p₁.run x y else p₀.run x y

@[simp] theorem run_output (z : Z) (x : X) (y : Y) :
    (Protocol.output z : Protocol X Y Z).run x y = z := rfl

@[simp] theorem run_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (Protocol.alice send p₀ p₁).run x y = if send x then p₁.run x y else p₀.run x y := rfl

@[simp] theorem run_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) (x : X) (y : Y) :
    (Protocol.bob send p₀ p₁).run x y = if send y then p₁.run x y else p₀.run x y := rfl

/-- Worst-case communication depth (height) of a protocol tree. -/
@[expose]
def depth : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem depth_output (z : Z) : (Protocol.output z : Protocol X Y Z).depth = 0 := rfl

@[simp] theorem depth_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.alice send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem depth_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.bob send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

/-- Number of leaves in a protocol tree. -/
@[expose]
def leafCount : Protocol X Y Z → ℕ
  | .output _ => 1
  | .alice _ p₀ p₁ => p₀.leafCount + p₁.leafCount
  | .bob _ p₀ p₁ => p₀.leafCount + p₁.leafCount

@[simp] theorem leafCount_output (z : Z) :
    (Protocol.output z : Protocol X Y Z).leafCount = 1 := rfl

@[simp] theorem leafCount_alice (send : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.alice send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

@[simp] theorem leafCount_bob (send : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    (Protocol.bob send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

/-- Every protocol tree has at least one leaf. -/
theorem leafCount_pos : ∀ p : Protocol X Y Z, 1 ≤ p.leafCount
  | .output _ => le_rfl
  | .alice _ p₀ p₁ => by
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    simp only [leafCount_alice]
    omega
  | .bob _ p₀ p₁ => by
    have h0 := p₀.leafCount_pos
    have h1 := p₁.leafCount_pos
    simp only [leafCount_bob]
    omega

/-- Deterministic two-party communication complexity of `f : X → Y → Z` in `ℕ∞`. -/
@[expose]
noncomputable def ecomplexityFun (f : X → Y → Z) : ENat :=
  ⨅ (p : Protocol X Y Z) (_ : p.run = f), (p.depth : ENat)

/-- `ecomplexityFun f ≤ k` iff there exists a protocol computing `f` of depth at most `k`. -/
theorem ecomplexityFun_le_iff {f : X → Y → Z} {k : ℕ} :
    ecomplexityFun f ≤ (k : ENat) ↔ ∃ p : Protocol X Y Z, p.run = f ∧ p.depth ≤ k := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hge : ((k + 1 : ℕ) : ENat) ≤ ecomplexityFun f :=
      le_iInf fun p ↦ le_iInf fun hp ↦ Nat.cast_le.mpr (Nat.succ_le_of_lt (hnone p hp))
    have hlt : (k : ENat) < ((k + 1 : ℕ) : ENat) := Nat.cast_lt.mpr (Nat.lt_succ_self k)
    exact (lt_of_lt_of_le hlt (hge.trans h)).false
  · rintro ⟨p, rfl, hdepth⟩
    exact (iInf_le _ p).trans ((iInf_le _ rfl).trans (Nat.cast_le.mpr hdepth))

end Protocol

/-- Decomposition of a deterministic protocol tree into a chosen subtree `sub`, the residual
protocol `rest` obtained by splicing out `sub`, and the rectangular path predicates `alicePred` and
`bobPred` characterizing when execution enters `sub`. -/
@[ext]
structure ProtocolSplit (X Y Z : Type*) where
  /-- Extracted interior subtree. -/
  sub : Protocol X Y Z
  /-- Residual protocol when execution avoids `sub`. -/
  rest : Protocol X Y Z
  /-- Alice's path condition for reaching `sub`. -/
  alicePred : X → Bool
  /-- Bob's path condition for reaching `sub`. -/
  bobPred : Y → Bool

private def extractSplit (L : ℕ) :
    (cur : Protocol X Y Z) → (2 ≤ L) → (2 * L < 3 * cur.leafCount) → ProtocolSplit X Y Z
  | .output z, hL, hgt => by
    simp only [Protocol.leafCount_output] at hgt
    omega
  | .alice send p₀ p₁, hL, hgt =>
    if hp₀ : 2 * L < 3 * p₀.leafCount then
      let r := extractSplit L p₀ hL hp₀
      { sub := r.sub
        rest := .alice send r.rest p₁
        alicePred := fun x ↦ (!send x) && r.alicePred x
        bobPred := r.bobPred }
    else if hp₁ : 2 * L < 3 * p₁.leafCount then
      let r := extractSplit L p₁ hL hp₁
      { sub := r.sub
        rest := .alice send p₀ r.rest
        alicePred := fun x ↦ send x && r.alicePred x
        bobPred := r.bobPred }
    else if p₁.leafCount ≤ p₀.leafCount then
      { sub := p₀
        rest := p₁
        alicePred := fun x ↦ !send x
        bobPred := fun _ ↦ true }
    else
      { sub := p₁
        rest := p₀
        alicePred := send
        bobPred := fun _ ↦ true }
  | .bob send p₀ p₁, hL, hgt =>
    if hp₀ : 2 * L < 3 * p₀.leafCount then
      let r := extractSplit L p₀ hL hp₀
      { sub := r.sub
        rest := .bob send r.rest p₁
        alicePred := r.alicePred
        bobPred := fun y ↦ (!send y) && r.bobPred y }
    else if hp₁ : 2 * L < 3 * p₁.leafCount then
      let r := extractSplit L p₁ hL hp₁
      { sub := r.sub
        rest := .bob send p₀ r.rest
        alicePred := r.alicePred
        bobPred := fun y ↦ send y && r.bobPred y }
    else if p₁.leafCount ≤ p₀.leafCount then
      { sub := p₀
        rest := p₁
        alicePred := fun _ ↦ true
        bobPred := fun y ↦ !send y }
    else
      { sub := p₁
        rest := p₀
        alicePred := fun _ ↦ true
        bobPred := send }

private lemma extractSplit_spec {L : ℕ} (cur : Protocol X Y Z) (hL : 2 ≤ L)
    (hgt : 2 * L < 3 * cur.leafCount) :
    3 * (extractSplit L cur hL hgt).sub.leafCount ≤ 2 * L ∧
      L < 3 * (extractSplit L cur hL hgt).sub.leafCount ∧
      (extractSplit L cur hL hgt).sub.leafCount +
          (extractSplit L cur hL hgt).rest.leafCount = cur.leafCount ∧
      ∀ x y, cur.run x y =
        if (extractSplit L cur hL hgt).alicePred x && (extractSplit L cur hL hgt).bobPred y then
          (extractSplit L cur hL hgt).sub.run x y
        else
          (extractSplit L cur hL hgt).rest.run x y := by
  induction cur with
  | output z =>
    simp only [Protocol.leafCount_output] at hgt
    omega
  | alice send p₀ p₁ ih₀ ih₁ =>
    dsimp only [extractSplit]
    split_ifs with hp₀ hp₁ hle
    · obtain ⟨h1, h2, h3, h4⟩ := ih₀ hp₀
      refine ⟨h1, h2, ?_, fun x y ↦ ?_⟩
      · simp only [Protocol.leafCount_alice]
        omega
      · cases hx : send x <;> simp [hx, h4]
    · obtain ⟨h1, h2, h3, h4⟩ := ih₁ hp₁
      refine ⟨h1, h2, ?_, fun x y ↦ ?_⟩
      · simp only [Protocol.leafCount_alice]
        omega
      · cases hx : send x <;> simp [hx, h4]
    · simp only [Protocol.leafCount_alice] at hgt ⊢
      refine ⟨by omega, by omega, trivial, fun x y ↦ ?_⟩
      cases hx : send x <;> simp [hx]
    · simp only [Protocol.leafCount_alice] at hgt ⊢
      refine ⟨by omega, by omega, by omega, fun x y ↦ ?_⟩
      cases hx : send x <;> simp [hx]
  | bob send p₀ p₁ ih₀ ih₁ =>
    dsimp only [extractSplit]
    split_ifs with hp₀ hp₁ hle
    · obtain ⟨h1, h2, h3, h4⟩ := ih₀ hp₀
      refine ⟨h1, h2, ?_, fun x y ↦ ?_⟩
      · simp only [Protocol.leafCount_bob]
        omega
      · cases hy : send y <;> simp [hy, h4]
    · obtain ⟨h1, h2, h3, h4⟩ := ih₁ hp₁
      refine ⟨h1, h2, ?_, fun x y ↦ ?_⟩
      · simp only [Protocol.leafCount_bob]
        omega
      · cases hy : send y <;> simp [hy, h4]
    · simp only [Protocol.leafCount_bob] at hgt ⊢
      refine ⟨by omega, by omega, trivial, fun x y ↦ ?_⟩
      cases hy : send y <;> simp [hy]
    · simp only [Protocol.leafCount_bob] at hgt ⊢
      refine ⟨by omega, by omega, by omega, fun x y ↦ ?_⟩
      cases hy : send y <;> simp [hy]

private lemma ceil_two_mul_logb_step {m L : ℕ} (hm_pos : 1 ≤ m) (hL : 2 ≤ L)
    (hmL : 3 * m ≤ 2 * L) :
    ⌈2 * Real.logb (3 / 2) (m : ℝ)⌉₊ + 2 ≤ ⌈2 * Real.logb (3 / 2) (L : ℝ)⌉₊ := by
  have hb : (1 : ℝ) < 3 / 2 := by norm_num
  have hm_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hL_real : (0 : ℝ) < L := by positivity
  have hle_div : (m : ℝ) ≤ (2 / 3 : ℝ) * L := by
    have hcast : (3 : ℝ) * m ≤ 2 * L := by exact_mod_cast hmL
    linarith
  have hlog_le : Real.logb (3 / 2) (m : ℝ) ≤ Real.logb (3 / 2) (L : ℝ) - 1 := by
    calc Real.logb (3 / 2) (m : ℝ)
        ≤ Real.logb (3 / 2) ((2 / 3 : ℝ) * L) :=
          Real.logb_le_logb_of_le hb hm_real hle_div
      _ = Real.logb (3 / 2) (2 / 3 : ℝ) + Real.logb (3 / 2) (L : ℝ) :=
          Real.logb_mul (by norm_num) hL_real.ne'
      _ = Real.logb (3 / 2) (L : ℝ) - 1 := by
          have hinv : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
          rw [hinv, Real.logb_inv, Real.logb_self_eq_one hb]
          ring
  have hlogL_gt_one : 1 < Real.logb (3 / 2) (L : ℝ) := by
    calc (1 : ℝ) = Real.logb (3 / 2) (3 / 2) := (Real.logb_self_eq_one hb).symm
      _ < Real.logb (3 / 2) (L : ℝ) := by
        apply Real.logb_lt_logb hb (by norm_num)
        have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
  set k := ⌈2 * Real.logb (3 / 2) (L : ℝ)⌉₊
  have hk_ge : 2 * Real.logb (3 / 2) (L : ℝ) ≤ k := Nat.le_ceil _
  have hk2 : 2 ≤ k := by
    have hgt2 : (2 : ℝ) < k := by linarith
    exact_mod_cast hgt2.le
  have hm_le_k : ⌈2 * Real.logb (3 / 2) (m : ℝ)⌉₊ ≤ k - 2 := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_sub hk2]
    push_cast
    linarith
  omega

/-- **Protocol tree balancing** (Rao and Yehudayoff, Theorem 1.7): every deterministic two-party
protocol `p` with `ℓ = p.leafCount` leaves is equivalent to a deterministic protocol `q` computing
the same function (`q.run = p.run`) of depth at most `⌈2 * Real.logb (3 / 2) p.leafCount⌉₊`. -/
theorem exists_balanced_protocol (p : Protocol X Y Z) :
    ∃ q : Protocol X Y Z,
      q.run = p.run ∧ q.depth ≤ ⌈2 * Real.logb (3 / 2) (p.leafCount : ℝ)⌉₊ := by
  suffices h : ∀ n : ℕ, ∀ p : Protocol X Y Z, p.leafCount = n →
      ∃ q : Protocol X Y Z, q.run = p.run ∧ q.depth ≤ ⌈2 * Real.logb (3 / 2) (n : ℝ)⌉₊ from
    h p.leafCount p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hp
    have hpos : 0 < n := hp ▸ p.leafCount_pos
    rcases lt_or_ge n 2 with hn1 | hn2
    · cases p with
      | output z =>
        exact ⟨.output z, rfl, by simp⟩
      | alice send p₀ p₁ =>
        have h0 := p₀.leafCount_pos
        have h1 := p₁.leafCount_pos
        simp only [Protocol.leafCount_alice] at hp
        omega
      | bob send p₀ p₁ =>
        have h0 := p₀.leafCount_pos
        have h1 := p₁.leafCount_pos
        simp only [Protocol.leafCount_bob] at hp
        omega
    · have hgt : 2 * n < 3 * p.leafCount := by omega
      obtain ⟨hsub_le, hsub_gt, hsum, hrun⟩ := extractSplit_spec p hn2 hgt
      set s := extractSplit n p hn2 hgt
      have hsub_lt : s.sub.leafCount < n := by omega
      have hrest_le : 3 * s.rest.leafCount ≤ 2 * n := by omega
      have hrest_lt : s.rest.leafCount < n := by omega
      obtain ⟨q_sub, hq_sub_run, hq_sub_depth⟩ := ih s.sub.leafCount hsub_lt s.sub rfl
      obtain ⟨q_rest, hq_rest_run, hq_rest_depth⟩ := ih s.rest.leafCount hrest_lt s.rest rfl
      refine ⟨.alice s.alicePred q_rest (.bob s.bobPred q_rest q_sub), ?_, ?_⟩
      · funext x y
        rw [hrun x y]
        cases ha : s.alicePred x <;> cases hb : s.bobPred y <;>
          simp [ha, hb, hq_sub_run, hq_rest_run]
      · have hsub_bound : q_sub.depth + 2 ≤ ⌈2 * Real.logb (3 / 2) (n : ℝ)⌉₊ :=
          (Nat.add_le_add_right hq_sub_depth 2).trans
            (ceil_two_mul_logb_step s.sub.leafCount_pos hn2 hsub_le)
        have hrest_bound : q_rest.depth + 2 ≤ ⌈2 * Real.logb (3 / 2) (n : ℝ)⌉₊ :=
          (Nat.add_le_add_right hq_rest_depth 2).trans
            (ceil_two_mul_logb_step s.rest.leafCount_pos hn2 hrest_le)
        simp only [Protocol.depth_alice, Protocol.depth_bob]
        omega

/-- The deterministic communication complexity of `p.run` is bounded above by
`⌈2 * Real.logb (3 / 2) p.leafCount⌉₊`. -/
theorem ecomplexityFun_le_ceil_two_mul_logb_leafCount (p : Protocol X Y Z) :
    Protocol.ecomplexityFun p.run ≤ (⌈2 * Real.logb (3 / 2) (p.leafCount : ℝ)⌉₊ : ℕ) := by
  obtain ⟨q, hrun, hdepth⟩ := exists_balanced_protocol p
  exact Protocol.ecomplexityFun_le_iff.mpr ⟨q, hrun, hdepth⟩

end Balancing

end PaperLib.Communication
