module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A.RankOne
public import TauCeti.RepresentationTheory.Crystal.Character
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.Tensor
public import TauCeti.RepresentationTheory.Crystal.WeightTwist

/-!
# Iterated Word Tensor Crystals and Highest-Weight Concatenation

Over an arbitrary based root datum `(P, b)`, this module develops highest-weight elements and
direct-sum character additivity for normal crystals (`TauCeti.NormalCrystal`), constructs the
free-monoid word crystal `B*` (`List B`) under Kashiwara's tensor convention, proves the strict
monoidal concatenation morphism `B* ⊗ B* → B*` and contragredient word-reversal isomorphism
`(B*)^∨ ≃ (B^∨)*`, establishes highest-weight concatenation and prefix-dominance criteria,
constructs fixed-length tensor-power crystals `B^k` (`{w : List B // w.length = k}`) with
character identity `ch(B^k) = ch(B)^k`, and exhibits explicit `[Nontrivial]` rank-one `SL₂`
witnesses on `List Bool`.

## Main declarations

- `TauCeti.NormalCrystal.IsHighestWeight`: predicate `∀ i : b.support, c.e i x = none`, with
  `TauCeti.NormalCrystal.IsHighestWeight.mem_dominantChamber`,
  `TauCeti.NormalCrystal.tensor_e_eq_none_iff_le_coroot`,
  `TauCeti.NormalCrystal.isHighestWeight_tensor_iff`, and
  `TauCeti.NormalCrystal.isHighestWeight_tensor_iff_le_φ`.
- `TauCeti.NormalCrystal.formalCharacter_sigma`:
  direct-sum additivity `(sigma c).formalCharacter = ∑ k, (c k).formalCharacter`.
- `TauCeti.NormalCrystal.wordCrystal`: the normal crystal structure on `List B`, with
  `TauCeti.NormalCrystal.length_of_wordCrystal_e_eq_some`,
  `TauCeti.NormalCrystal.length_of_wordCrystal_f_eq_some`,
  `TauCeti.NormalCrystal.singletonHom`, `TauCeti.NormalCrystal.StrictHom.wordMap`, and
  `TauCeti.NormalCrystal.StrictIso.wordCongr`.
- `TauCeti.NormalCrystal.appendHom`: strict concatenation morphism
  `StrictHom (c.wordCrystal.tensor c.wordCrystal) c.wordCrystal`, explicit formulas on `u ++ v`,
  `TauCeti.NormalCrystal.isHighestWeight_wordCrystal_append_iff`,
  `TauCeti.NormalCrystal.IsHighestWeight.of_isPrefix`, and
  `TauCeti.NormalCrystal.IsHighestWeight.wt_mem_dominantChamber_of_isPrefix`.
- `TauCeti.NormalCrystal.wordPowerCrystal`, `TauCeti.NormalCrystal.wordPowerZeroIso`,
  `TauCeti.NormalCrystal.wordPowerSuccIso`,
  `TauCeti.NormalCrystal.formalCharacter_wordPowerCrystal`: fixed-length word crystals `B^k`
  and `ch(B^k) = ch(B)^k`.
- `TauCeti.NormalCrystal.reverseIso`: contragredient reversal strict isomorphism
  `StrictIso c.wordCrystal.dual c.dual.wordCrystal` via `List.reverse`.
- `TauCeti.NormalCrystal.typeAOneStdCrystal`,
  `TauCeti.NormalCrystal.isHighestWeight_typeAOneStdCrystal_false_true`,
  `TauCeti.NormalCrystal.not_isHighestWeight_typeAOneStdCrystal_true_false`: `[Nontrivial]`
  positive and negative witnesses on `List Bool` over `typeASimplyConnectedRootDatum 1`.
-/

public section

namespace TauCeti.NormalCrystal

universe u v w x₁ x₂ x₃

variable {ι : Type u} {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

section HighestWeight

variable {B : Type x₁} {B' : Type x₂} (c : NormalCrystal P b B)

/-- An element `x` of a normal crystal is **highest-weight** (or primitive) if every simple-root
raising operator returns `none` at `x`. -/
def IsHighestWeight (x : B) : Prop :=
  ∀ i : b.support, c.e i x = none

/-- Defining characterization of `TauCeti.NormalCrystal.IsHighestWeight`. -/
theorem isHighestWeight_iff {x : B} :
    c.IsHighestWeight x ↔ ∀ i : b.support, c.e i x = none := Iff.rfl

/-- Equivalence between `c.IsHighestWeight x` and vanishing of all `c.ε i x`. -/
@[simp, grind =]
theorem isHighestWeight_iff_forall_ε_eq_zero {x : B} :
    c.IsHighestWeight x ↔ ∀ i : b.support, c.ε i x = 0 :=
  forall_congr' fun _ ↦ c.ε_eq_zero_iff.symm

variable {c}

/-- Eliminator extracting `c.e i x = none` from `c.IsHighestWeight x`. -/
theorem IsHighestWeight.e_eq_none {x : B} (hx : c.IsHighestWeight x) (i : b.support) :
    c.e i x = none := hx i

/-- Eliminator extracting `c.ε i x = 0` from `c.IsHighestWeight x`. -/
theorem IsHighestWeight.ε_eq_zero {x : B} (hx : c.IsHighestWeight x) (i : b.support) :
    c.ε i x = 0 := c.ε_eq_zero_iff.mpr (hx i)

/-- At a highest-weight element `x`, `(c.φ i x : ℤ)` equals `⟨wt x, α_i^∨⟩`. -/
theorem IsHighestWeight.φ_eq_pairing {x : B} (hx : c.IsHighestWeight x) (i : b.support) :
    (c.φ i x : ℤ) = P.toLinearMap (c.wt x) (P.coroot i) := by
  simpa [hx.ε_eq_zero i] using c.φ_sub_ε i x

/-- The weight of any highest-weight element lies in `P.dominantChamber b`. -/
theorem IsHighestWeight.mem_dominantChamber {x : B} (hx : c.IsHighestWeight x) :
    c.wt x ∈ P.dominantChamber b := by
  rw [RootPairing.mem_dominantChamber]
  intro i hi
  change 0 ≤ P.toLinearMap (c.wt x) (P.coroot i)
  rw [← hx.φ_eq_pairing ⟨i, hi⟩]
  exact Int.natCast_nonneg _

/-- A strict crystal morphism preserves and reflects `IsHighestWeight`. -/
@[grind =]
theorem StrictHom.isHighestWeight_apply_iff {d : NormalCrystal P b B'} (ψ : StrictHom c d)
    (x : B) : d.IsHighestWeight (ψ x) ↔ c.IsHighestWeight x := by
  simp only [isHighestWeight_iff_forall_ε_eq_zero, ψ.ε_apply]

/-- A strict crystal morphism carries highest-weight elements to highest-weight elements. -/
theorem IsHighestWeight.map_strictHom {d : NormalCrystal P b B'} (ψ : StrictHom c d) {x : B}
    (hx : c.IsHighestWeight x) : d.IsHighestWeight (ψ x) :=
  (ψ.isHighestWeight_apply_iff x).mpr hx

/-- A strict crystal isomorphism preserves and reflects `IsHighestWeight`. -/
@[grind =]
theorem StrictIso.isHighestWeight_apply_iff {d : NormalCrystal P b B'} (ψ : StrictIso c d)
    (x : B) : d.IsHighestWeight (ψ x) ↔ c.IsHighestWeight x := by
  simp only [isHighestWeight_iff_forall_ε_eq_zero, ψ.ε_apply]

/-- A strict crystal isomorphism carries highest-weight elements to highest-weight elements. -/
theorem IsHighestWeight.map_strictIso {d : NormalCrystal P b B'} (ψ : StrictIso c d) {x : B}
    (hx : c.IsHighestWeight x) : d.IsHighestWeight (ψ x) :=
  (ψ.isHighestWeight_apply_iff x).mpr hx

/-- The unique element of a central one-element crystal is highest-weight. -/
theorem isHighestWeight_central (χ : X)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (x : PUnit) :
    (central χ hχ).IsHighestWeight x := by simp

/-- Central weight twists preserve `IsHighestWeight`. -/
@[grind =]
theorem isHighestWeight_weightTwist_iff (c : NormalCrystal P b B) (χ : X)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (x : B) :
    (c.weightTwist χ hχ).IsHighestWeight x ↔ c.IsHighestWeight x := by simp

end HighestWeight

section BinaryTensorHighest

variable {B₁ : Type x₁} {B₂ : Type x₂}
  (c : NormalCrystal P b B₁) (d : NormalCrystal P b B₂)

/-- Raising at `i` vanishes on `(x₁, x₂)` in `c.tensor d` iff `c.e i x₁ = none` and
`(d.ε i x₂ : ℤ) ≤ ⟨wt x₁, α_i^∨⟩`. -/
theorem tensor_e_eq_none_iff_le_coroot (i : b.support) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).e i (x₁, x₂) = none ↔
      c.e i x₁ = none ∧ (d.ε i x₂ : ℤ) ≤ P.toLinearMap (c.wt x₁) (P.coroot i) := by
  rw [tensor_e_eq_none_iff, ← c.ε_eq_zero_iff]
  have hsub := c.φ_sub_ε i x₁; omega

/-- Variant of `tensor_e_eq_none_iff_le_coroot` written in terms of `P.coroot'`. -/
theorem tensor_e_eq_none_iff_le_coroot' (i : b.support) (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).e i (x₁, x₂) = none ↔
      c.e i x₁ = none ∧ (d.ε i x₂ : ℤ) ≤ P.coroot' i (c.wt x₁) :=
  tensor_e_eq_none_iff_le_coroot c d i x₁ x₂

/-- Highest-weight criterion for binary tensor products in terms of `φ`. -/
theorem isHighestWeight_tensor_iff_le_φ (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).IsHighestWeight (x₁, x₂) ↔
      c.IsHighestWeight x₁ ∧ ∀ i : b.support, d.ε i x₂ ≤ c.φ i x₁ := by
  simp only [isHighestWeight_iff, tensor_e_eq_none_iff, forall_and]

/-- Highest-weight criterion for binary tensor products in terms of simple-coroot pairings:
`(x₁, x₂)` is highest-weight in `c.tensor d` iff `x₁` is highest-weight in `c` and
`(d.ε i x₂ : ℤ) ≤ ⟨wt x₁, α_i^∨⟩` for every simple root `i`. -/
theorem isHighestWeight_tensor_iff (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).IsHighestWeight (x₁, x₂) ↔
      c.IsHighestWeight x₁ ∧
        ∀ i : b.support, (d.ε i x₂ : ℤ) ≤ P.toLinearMap (c.wt x₁) (P.coroot i) := by
  simp only [isHighestWeight_iff, tensor_e_eq_none_iff_le_coroot, forall_and]

/-- Variant of `isHighestWeight_tensor_iff` written with `P.coroot'`. -/
theorem isHighestWeight_tensor_iff_le_coroot' (x₁ : B₁) (x₂ : B₂) :
    (c.tensor d).IsHighestWeight (x₁, x₂) ↔
      c.IsHighestWeight x₁ ∧
        ∀ i : b.support, (d.ε i x₂ : ℤ) ≤ P.coroot' i (c.wt x₁) :=
  isHighestWeight_tensor_iff c d x₁ x₂

end BinaryTensorHighest

/-- Additivity of formal characters over finite direct sums of finite normal crystals. -/
@[simp]
theorem formalCharacter_sigma {κ : Type*} [Fintype κ] {β : κ → Type*} [∀ k, Fintype (β k)]
    (c : ∀ k, NormalCrystal P b (β k)) :
    (sigma c).formalCharacter = ∑ k : κ, (c k).formalCharacter := by
  simp only [formalCharacter_def, Fintype.sum_sigma, sigma_wt]

section WordCrystal

variable {B : Type x₁} (c : NormalCrystal P b B)

private def wordWt : List B → X | [] => 0 | x :: u => c.wt x + wordWt u

private def wordEps (i : b.support) : List B → ℕ
  | [] => 0 | x :: u => c.ε i x + (wordEps i u - c.φ i x)

private def wordPhi (i : b.support) : List B → ℕ
  | [] => 0 | x :: u => wordPhi i u + (c.φ i x - wordEps c i u)

private def wordE (i : b.support) : List B → Option (List B)
  | [] => none
  | x :: u =>
    if wordEps c i u ≤ c.φ i x then (c.e i x).map (· :: u) else (wordE i u).map (x :: ·)

private def wordF (i : b.support) : List B → Option (List B)
  | [] => none
  | x :: u =>
    if wordEps c i u < c.φ i x then (c.f i x).map (· :: u) else (wordF i u).map (x :: ·)

private lemma wordCrystal_ε_eq_zero_aux (i : b.support) (w : List B) :
    wordEps c i w = 0 ↔ wordE c i w = none := by
  induction w with
  | nil => simp [wordEps, wordE]
  | cons x u ih =>
    simp only [wordEps, wordE]
    split_ifs <;> [rw [Option.map_eq_none_iff, ← c.ε_eq_zero_iff];
      rw [Option.map_eq_none_iff, ← ih]] <;> omega

private lemma wordCrystal_φ_eq_zero_aux (i : b.support) (w : List B) :
    wordPhi c i w = 0 ↔ wordF c i w = none := by
  induction w with
  | nil => simp [wordPhi, wordF]
  | cons x u ih =>
    simp only [wordPhi, wordF]
    split_ifs <;> [rw [Option.map_eq_none_iff, ← c.φ_eq_zero_iff];
      rw [Option.map_eq_none_iff, ← ih]] <;> omega

private lemma wordCrystal_φ_sub_ε_aux (i : b.support) (w : List B) :
    (wordPhi c i w : ℤ) - wordEps c i w = P.toLinearMap (wordWt c w) (P.coroot i) := by
  induction w with
  | nil => simp [wordPhi, wordEps, wordWt]
  | cons x u ih =>
    have hx := c.φ_sub_ε i x
    simp only [wordPhi, wordEps, wordWt, map_add, LinearMap.add_apply]; omega

private lemma wordCrystal_wt_of_e_aux {i : b.support} {w w' : List B}
    (h : wordE c i w = some w') : wordWt c w' = wordWt c w + P.root i := by
  induction w generalizing w' with
  | nil => simp [wordE] at h
  | cons x u ih =>
    simp only [wordE] at h
    split_ifs at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [wordWt, c.wt_of_e_eq_some hy]; abel
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [wordWt, ih hu']; abel

private lemma wordCrystal_ε_of_e_aux {i : b.support} {w w' : List B}
    (h : wordE c i w = some w') : wordEps c i w' + 1 = wordEps c i w := by
  induction w generalizing w' with
  | nil => simp [wordE] at h
  | cons x u ih =>
    simp only [wordE] at h
    split_ifs at h
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      have hε := c.ε_of_e_eq_some hy; have hφ := c.φ_of_e_eq_some hy
      simp only [wordEps]; omega
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
      have hε := ih hu'; simp only [wordEps]; omega

private lemma wordCrystal_f_eq_some_aux {i : b.support} {w w' : List B} :
    wordF c i w = some w' ↔ wordE c i w' = some w := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simp [wordF, wordE]
    | cons y v => simp only [wordF, wordE, reduceCtorEq, false_iff]; split_ifs <;> simp
  | cons x u ih =>
    cases w' with
    | nil => simp only [wordF, wordE, reduceCtorEq, iff_false]; split_ifs <;> simp
    | cons y v =>
      simp only [wordF, wordE]
      constructor <;> intro h <;> split_ifs at h
      · obtain ⟨z, hz, hzv⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := List.cons.inj hzv
        have hφ := c.φ_of_f_eq_some hz
        rw [ite_eq_left (by omega), c.e_eq_some_iff.mpr hz, Option.map_some]
      · obtain ⟨v', hv', hxv⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := List.cons.inj hxv
        have hev := ih.mp hv'; have hε := wordCrystal_ε_of_e_aux c hev
        rw [ite_eq_right (by omega), hev, Option.map_some]
      · obtain ⟨z, hz, hzu⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := List.cons.inj hzu
        have hφ := c.φ_of_e_eq_some hz
        rw [ite_eq_left (by omega), c.f_eq_some_iff.mpr hz, Option.map_some]
      · obtain ⟨u', hu', hyu⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl⟩ := List.cons.inj hyu
        have hε := wordCrystal_ε_of_e_aux c hu'
        rw [ite_eq_right (by omega), ih.mpr hu', Option.map_some]

/-- The **free-monoid word crystal** `B*` (`List B`) associated to a normal crystal `c` on `B`,
with Kashiwara's tensor convention. -/
def wordCrystal : NormalCrystal P b (List B) where
  wt := wordWt c
  e := wordE c
  f := wordF c
  ε := wordEps c
  φ := wordPhi c
  f_eq_some_iff := wordCrystal_f_eq_some_aux c
  wt_of_e_eq_some := wordCrystal_wt_of_e_aux c
  ε_eq_zero_iff := wordCrystal_ε_eq_zero_aux c _ _
  ε_of_e_eq_some := wordCrystal_ε_of_e_aux c
  φ_eq_zero_iff := wordCrystal_φ_eq_zero_aux c _ _
  φ_sub_ε := wordCrystal_φ_sub_ε_aux c

/-- The empty word has weight `0` in `c.wordCrystal`. -/
@[simp, grind =] theorem wordCrystal_wt_nil : c.wordCrystal.wt [] = 0 := (rfl)

/-- The weight of `x :: u` in `c.wordCrystal` is `c.wt x + c.wordCrystal.wt u`. -/
@[simp, grind =]
theorem wordCrystal_wt_cons (x : B) (u : List B) :
    c.wordCrystal.wt (x :: u) = c.wt x + c.wordCrystal.wt u := (rfl)

/-- The raising string length `ε i` vanishes on the empty word `[]`. -/
@[simp, grind =] theorem wordCrystal_ε_nil (i : b.support) : c.wordCrystal.ε i [] = 0 := (rfl)

/-- Recursive formula for `c.wordCrystal.ε i (x :: u)` under Kashiwara's tensor convention. -/
@[simp, grind =]
theorem wordCrystal_ε_cons (i : b.support) (x : B) (u : List B) :
    c.wordCrystal.ε i (x :: u) = c.ε i x + (c.wordCrystal.ε i u - c.φ i x) := (rfl)

/-- The lowering string length `φ i` vanishes on the empty word `[]`. -/
@[simp, grind =] theorem wordCrystal_φ_nil (i : b.support) : c.wordCrystal.φ i [] = 0 := (rfl)

/-- Recursive formula for `c.wordCrystal.φ i (x :: u)` under Kashiwara's tensor convention. -/
@[simp, grind =]
theorem wordCrystal_φ_cons (i : b.support) (x : B) (u : List B) :
    c.wordCrystal.φ i (x :: u) = c.wordCrystal.φ i u + (c.φ i x - c.wordCrystal.ε i u) := (rfl)

/-- The raising operator `e i` vanishes on the empty word `[]`. -/
@[simp, grind =] theorem wordCrystal_e_nil (i : b.support) : c.wordCrystal.e i [] = none := (rfl)

/-- The lowering operator `f i` vanishes on the empty word `[]`. -/
@[simp, grind =] theorem wordCrystal_f_nil (i : b.support) : c.wordCrystal.f i [] = none := (rfl)

/-- Recursive unfolding of `c.wordCrystal.e` on `x :: u`. -/
theorem wordCrystal_e_cons (i : b.support) (x : B) (u : List B) :
    c.wordCrystal.e i (x :: u) =
      if c.wordCrystal.ε i u ≤ c.φ i x then (c.e i x).map (· :: u)
      else (c.wordCrystal.e i u).map (x :: ·) := (rfl)

/-- Recursive unfolding of `c.wordCrystal.f` on `x :: u`. -/
theorem wordCrystal_f_cons (i : b.support) (x : B) (u : List B) :
    c.wordCrystal.f i (x :: u) =
      if c.wordCrystal.ε i u < c.φ i x then (c.f i x).map (· :: u)
      else (c.wordCrystal.f i u).map (x :: ·) := (rfl)

/-- When `c.wordCrystal.ε i u ≤ c.φ i x`, raising `x :: u` acts on the head letter `x`. -/
@[simp, grind =] theorem wordCrystal_e_cons_of_le {i : b.support} {x : B} {u : List B}
    (h : c.wordCrystal.ε i u ≤ c.φ i x) :
    c.wordCrystal.e i (x :: u) = (c.e i x).map (· :: u) := by
  rw [wordCrystal_e_cons, ite_eq_left h]

/-- When `c.φ i x < c.wordCrystal.ε i u`, raising `x :: u` acts on the tail word `u`. -/
@[simp, grind =] theorem wordCrystal_e_cons_of_lt {i : b.support} {x : B} {u : List B}
    (h : c.φ i x < c.wordCrystal.ε i u) :
    c.wordCrystal.e i (x :: u) = (c.wordCrystal.e i u).map (x :: ·) := by
  rw [wordCrystal_e_cons, ite_eq_right h.not_ge]

/-- When `c.wordCrystal.ε i u < c.φ i x`, lowering `x :: u` acts on the head letter `x`. -/
@[simp, grind =] theorem wordCrystal_f_cons_of_lt {i : b.support} {x : B} {u : List B}
    (h : c.wordCrystal.ε i u < c.φ i x) :
    c.wordCrystal.f i (x :: u) = (c.f i x).map (· :: u) := by
  rw [wordCrystal_f_cons, ite_eq_left h]

/-- When `c.φ i x ≤ c.wordCrystal.ε i u`, lowering `x :: u` acts on the tail word `u`. -/
@[simp, grind =] theorem wordCrystal_f_cons_of_le {i : b.support} {x : B} {u : List B}
    (h : c.φ i x ≤ c.wordCrystal.ε i u) :
    c.wordCrystal.f i (x :: u) = (c.wordCrystal.f i u).map (x :: ·) := by
  rw [wordCrystal_f_cons, ite_eq_right h.not_gt]

/-- Weight of a singleton word `[x]`. -/
theorem wordCrystal_wt_singleton (x : B) : c.wordCrystal.wt [x] = c.wt x := by simp

/-- Raising string length `ε i` on a singleton word `[x]`. -/
theorem wordCrystal_ε_singleton (i : b.support) (x : B) : c.wordCrystal.ε i [x] = c.ε i x := by
  simp

/-- Lowering string length `φ i` on a singleton word `[x]`. -/
theorem wordCrystal_φ_singleton (i : b.support) (x : B) : c.wordCrystal.φ i [x] = c.φ i x := by
  simp

/-- Raising operator `e i` on a singleton word `[x]`. -/
theorem wordCrystal_e_singleton (i : b.support) (x : B) :
    c.wordCrystal.e i [x] = (c.e i x).map (· :: []) := by simp

/-- Lowering operator `f i` on a singleton word `[x]`. -/
theorem wordCrystal_f_singleton (i : b.support) (x : B) :
    c.wordCrystal.f i [x] = (c.f i x).map (· :: []) := by
  rw [wordCrystal_f_cons]
  split_ifs with h
  · rfl
  · have hφ : c.φ i x = 0 := by simp at h; omega
    simp [c.φ_eq_zero_iff.mp hφ]

/-- The empty word `[]` is highest-weight in `c.wordCrystal`. -/
@[grind =]
theorem isHighestWeight_wordCrystal_nil : c.wordCrystal.IsHighestWeight [] := by simp

/-- A singleton word `[x]` is highest-weight in `c.wordCrystal` iff `x` is highest-weight in `c`. -/
@[grind =]
theorem isHighestWeight_wordCrystal_singleton_iff (x : B) :
    c.wordCrystal.IsHighestWeight [x] ↔ c.IsHighestWeight x := by
  simp [isHighestWeight_iff_forall_ε_eq_zero]

/-- Raising in `c.wordCrystal` preserves word length. -/
theorem length_of_wordCrystal_e_eq_some {i : b.support} {w w' : List B}
    (h : c.wordCrystal.e i w = some w') : w'.length = w.length := by
  induction w generalizing w' with
  | nil => simp at h
  | cons x u ih =>
    rw [wordCrystal_e_cons] at h
    split_ifs at h
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h; simp [ih hu']

/-- Lowering in `c.wordCrystal` preserves word length. -/
theorem length_of_wordCrystal_f_eq_some {i : b.support} {w w' : List B}
    (h : c.wordCrystal.f i w = some w') : w'.length = w.length :=
  (c.length_of_wordCrystal_e_eq_some (c.wordCrystal.f_eq_some_iff.mp h)).symm

/-- Adjacency in `c.wordCrystal.graph` preserves word length. -/
theorem length_eq_of_wordCrystal_graph_adj {w w' : List B}
    (h : c.wordCrystal.graph.Adj w w') : w'.length = w.length := by
  obtain ⟨i, h | h⟩ := c.wordCrystal.graph_adj_iff.mp h
  · exact c.length_of_wordCrystal_e_eq_some h
  · exact (c.length_of_wordCrystal_e_eq_some h).symm

/-- The singleton embedding `b ↦ [b]` as a strict morphism of normal crystals `B → B*`. -/
def singletonHom : StrictHom c c.wordCrystal where
  toFun x := [x]
  wt_toFun x := c.wordCrystal_wt_singleton x
  e_toFun i x := c.wordCrystal_e_singleton i x

/-- Pointwise evaluation of `c.singletonHom` sends `x` to `[x]`. -/
@[simp, grind =] theorem singletonHom_apply (x : B) : c.singletonHom x = [x] := (rfl)

/-- The singleton strict morphism `c.singletonHom` is injective. -/
theorem singletonHom_injective : Function.Injective c.singletonHom :=
  fun x y h ↦ (List.cons.inj (by simpa using h : [x] = [y])).1

end WordCrystal

section WordFunctoriality

variable {B₁ : Type x₁} {B₂ : Type x₂} {B₃ : Type x₃}
  {c : NormalCrystal P b B₁} {d : NormalCrystal P b B₂} {g : NormalCrystal P b B₃}

/-- Functoriality of `wordCrystal` on strict crystal morphisms, acting letterwise via `List.map`. -/
def StrictHom.wordMap (ψ : StrictHom c d) : StrictHom c.wordCrystal d.wordCrystal where
  toFun := List.map ψ
  wt_toFun w := by induction w with | nil => simp | cons x u ih => simp [ih]
  e_toFun i w := by
    have hε : ∀ u : List B₁, d.wordCrystal.ε i (u.map ψ) = c.wordCrystal.ε i u := by
      intro u; induction u with | nil => simp | cons x v ih => simp [ih]
    induction w with
    | nil => simp
    | cons x u ih =>
      simp only [List.map_cons, wordCrystal_e_cons, hε u, ψ.φ_apply]
      split_ifs <;> simp [ψ.e_apply, ih, Option.map_map, Function.comp_def]

/-- Pointwise action of `ψ.wordMap` on a word `w` is `w.map ψ`. -/
@[simp, grind =]
theorem StrictHom.wordMap_apply (ψ : StrictHom c d) (w : List B₁) :
    ψ.wordMap w = w.map ψ := (rfl)

/-- `StrictHom.wordMap` sends the identity morphism to the identity morphism on `wordCrystal`. -/
@[simp, grind =]
theorem StrictHom.wordMap_id : (StrictHom.id c).wordMap = StrictHom.id c.wordCrystal :=
  StrictHom.ext fun w ↦ by
    rw [wordMap_apply, StrictHom.id_apply]
    have hid : ⇑(StrictHom.id c) = _root_.id := funext fun x ↦ StrictHom.id_apply x
    simp [hid]

/-- `StrictHom.wordMap` preserves composition of strict crystal morphisms. -/
@[simp, grind =]
theorem StrictHom.wordMap_comp (χ : StrictHom d g) (ψ : StrictHom c d) :
    (χ.comp ψ).wordMap = χ.wordMap.comp ψ.wordMap :=
  StrictHom.ext fun w ↦ by
    rw [wordMap_apply, StrictHom.comp_apply, wordMap_apply, wordMap_apply, List.map_map]
    have hcomp : ⇑(χ.comp ψ) = ⇑χ ∘ ⇑ψ := funext fun x ↦ ψ.comp_apply x χ
    rw [hcomp]

/-- Functoriality of `wordCrystal` on strict crystal isomorphisms, acting letterwise via
`Equiv.listEquivOfEquiv`. -/
def StrictIso.wordCongr (ψ : StrictIso c d) : StrictIso c.wordCrystal d.wordCrystal where
  toEquiv := Equiv.listEquivOfEquiv ψ.toEquiv
  wt_toFun w := by simpa [Equiv.listEquivOfEquiv] using ψ.toStrictHom.wordMap.wt_apply w
  e_toFun i w := by
    have h := ψ.toStrictHom.wordMap.e_apply i w
    have hfn : ⇑ψ.toStrictHom.wordMap = List.map ⇑ψ := funext fun u ↦ by simp
    simpa [Equiv.listEquivOfEquiv, hfn] using h

/-- Pointwise forward action of `ψ.wordCongr` on a word `w` is `w.map ψ`. -/
@[simp, grind =]
theorem StrictIso.wordCongr_apply (ψ : StrictIso c d) (w : List B₁) :
    ψ.wordCongr w = w.map ψ := (rfl)

/-- Pointwise inverse action of `ψ.wordCongr.symm` on a word `w` is `w.map ψ.symm`. -/
@[simp, grind =]
theorem StrictIso.wordCongr_symm_apply (ψ : StrictIso c d) (w : List B₂) :
    ψ.wordCongr.symm w = w.map ψ.symm := by
  apply EquivLike.injective ψ.wordCongr
  rw [StrictIso.apply_symm_apply, wordCongr_apply, List.map_map]
  have hcomp : (⇑ψ ∘ ⇑ψ.symm) = _root_.id := funext fun y ↦ ψ.apply_symm_apply y
  simp [hcomp]

end WordFunctoriality

section WordAppend

variable {B : Type x₁} (c : NormalCrystal P b B)

private lemma wordCrystal_wt_append_aux (u v : List B) :
    c.wordCrystal.wt (u ++ v) = c.wordCrystal.wt u + c.wordCrystal.wt v := by
  induction u with | nil => simp | cons x u ih => simp [ih, add_assoc]

private lemma wordCrystal_ε_append_aux (i : b.support) (u v : List B) :
    c.wordCrystal.ε i (u ++ v) =
      c.wordCrystal.ε i u + (c.wordCrystal.ε i v - c.wordCrystal.φ i u) := by
  induction u with
  | nil => simp
  | cons x u ih => simp only [List.cons_append, wordCrystal_ε_cons, wordCrystal_φ_cons, ih]; omega

private lemma wordCrystal_e_append_aux (i : b.support) (u v : List B) :
    c.wordCrystal.e i (u ++ v) =
      if c.wordCrystal.ε i v ≤ c.wordCrystal.φ i u then (c.wordCrystal.e i u).map (· ++ v)
      else (c.wordCrystal.e i v).map (u ++ ·) := by
  induction u with
  | nil =>
    simp only [List.nil_append, wordCrystal_φ_nil, Nat.le_zero, wordCrystal_e_nil, Option.map_none]
    split_ifs with h
    · exact c.wordCrystal.ε_eq_zero_iff.mp h
    · cases c.wordCrystal.e i v <;> rfl
  | cons x u ih =>
    simp only [List.cons_append, wordCrystal_e_cons, wordCrystal_ε_append_aux, wordCrystal_φ_cons,
      ih]
    split_ifs <;> first | omega | simp [Option.map_map, Function.comp_def]

/-- Word concatenation `(u, v) ↦ u ++ v` is a strict morphism of normal crystals
`B* ⊗ B* → B*`. -/
def appendHom : StrictHom (c.wordCrystal.tensor c.wordCrystal) c.wordCrystal where
  toFun p := p.1 ++ p.2
  wt_toFun p := by rw [tensor_wt, wordCrystal_wt_append_aux]
  e_toFun i p := by
    obtain ⟨u, v⟩ := p
    rw [wordCrystal_e_append_aux, tensor_e]
    split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- Pointwise evaluation of `c.appendHom` concatenates the two words `p.1 ++ p.2`. -/
@[simp, grind =]
theorem appendHom_apply (p : List B × List B) : c.appendHom p = p.1 ++ p.2 := (rfl)

/-- Additivity of `c.wordCrystal.wt` under word concatenation `u ++ v`. -/
@[simp, grind =]
theorem wordCrystal_wt_append (u v : List B) :
    c.wordCrystal.wt (u ++ v) = c.wordCrystal.wt u + c.wordCrystal.wt v :=
  wordCrystal_wt_append_aux c u v

/-- Kashiwara tensor formula for `c.wordCrystal.ε i` on a concatenated word `u ++ v`. -/
@[simp, grind =]
theorem wordCrystal_ε_append (i : b.support) (u v : List B) :
    c.wordCrystal.ε i (u ++ v) =
      c.wordCrystal.ε i u + (c.wordCrystal.ε i v - c.wordCrystal.φ i u) :=
  wordCrystal_ε_append_aux c i u v

/-- Kashiwara tensor formula for `c.wordCrystal.φ i` on a concatenated word `u ++ v`. -/
@[simp, grind =]
theorem wordCrystal_φ_append (i : b.support) (u v : List B) :
    c.wordCrystal.φ i (u ++ v) =
      c.wordCrystal.φ i v + (c.wordCrystal.φ i u - c.wordCrystal.ε i v) := by
  have h := c.appendHom.φ_apply i (u, v)
  rwa [appendHom_apply, tensor_φ] at h

/-- Kashiwara's maximum formula for `ε i` on a concatenated word `u ++ v`. -/
theorem wordCrystal_ε_append_eq_max (i : b.support) (u v : List B) :
    (c.wordCrystal.ε i (u ++ v) : ℤ) =
      max (c.wordCrystal.ε i u : ℤ)
        (c.wordCrystal.ε i v - P.toLinearMap (c.wordCrystal.wt u) (P.coroot i)) := by
  rw [wordCrystal_ε_append, ← tensor_ε (c := c.wordCrystal) (d := c.wordCrystal) i (u, v)]
  exact tensor_ε_eq_max i (u, v)

/-- Kashiwara's maximum formula for `φ i` on a concatenated word `u ++ v`. -/
theorem wordCrystal_φ_append_eq_max (i : b.support) (u v : List B) :
    (c.wordCrystal.φ i (u ++ v) : ℤ) =
      max (c.wordCrystal.φ i v : ℤ)
        (c.wordCrystal.φ i u + P.toLinearMap (c.wordCrystal.wt v) (P.coroot i)) := by
  rw [wordCrystal_φ_append, ← tensor_φ (c := c.wordCrystal) (d := c.wordCrystal) i (u, v)]
  exact tensor_φ_eq_max i (u, v)

/-- Explicit formula for the raising operator `e i` on a concatenated word `u ++ v`. -/
theorem wordCrystal_e_append (i : b.support) (u v : List B) :
    c.wordCrystal.e i (u ++ v) =
      if c.wordCrystal.ε i v ≤ c.wordCrystal.φ i u then (c.wordCrystal.e i u).map (· ++ v)
      else (c.wordCrystal.e i v).map (u ++ ·) :=
  wordCrystal_e_append_aux c i u v

/-- Explicit formula for the lowering operator `f i` on a concatenated word `u ++ v`. -/
theorem wordCrystal_f_append (i : b.support) (u v : List B) :
    c.wordCrystal.f i (u ++ v) =
      if c.wordCrystal.ε i v < c.wordCrystal.φ i u then (c.wordCrystal.f i u).map (· ++ v)
      else (c.wordCrystal.f i v).map (u ++ ·) := by
  have hf := c.appendHom.f_apply i (u, v)
  simp only [appendHom_apply, tensor_f] at hf
  rw [hf]
  split_ifs <;> simp [Option.map_map, Function.comp_def]

/-- When `c.wordCrystal.ε i v ≤ c.wordCrystal.φ i u`, raising `u ++ v` acts on `u`. -/
@[simp, grind =] theorem wordCrystal_e_append_of_le {i : b.support} {u v : List B}
    (h : c.wordCrystal.ε i v ≤ c.wordCrystal.φ i u) :
    c.wordCrystal.e i (u ++ v) = (c.wordCrystal.e i u).map (· ++ v) := by
  rw [wordCrystal_e_append, ite_eq_left h]

/-- When `c.wordCrystal.φ i u < c.wordCrystal.ε i v`, raising `u ++ v` acts on `v`. -/
@[simp, grind =] theorem wordCrystal_e_append_of_lt {i : b.support} {u v : List B}
    (h : c.wordCrystal.φ i u < c.wordCrystal.ε i v) :
    c.wordCrystal.e i (u ++ v) = (c.wordCrystal.e i v).map (u ++ ·) := by
  rw [wordCrystal_e_append, ite_eq_right h.not_ge]

/-- When `c.wordCrystal.ε i v < c.wordCrystal.φ i u`, lowering `u ++ v` acts on `u`. -/
@[simp, grind =] theorem wordCrystal_f_append_of_lt {i : b.support} {u v : List B}
    (h : c.wordCrystal.ε i v < c.wordCrystal.φ i u) :
    c.wordCrystal.f i (u ++ v) = (c.wordCrystal.f i u).map (· ++ v) := by
  rw [wordCrystal_f_append, ite_eq_left h]

/-- When `c.wordCrystal.φ i u ≤ c.wordCrystal.ε i v`, lowering `u ++ v` acts on `v`. -/
@[simp, grind =] theorem wordCrystal_f_append_of_le {i : b.support} {u v : List B}
    (h : c.wordCrystal.φ i u ≤ c.wordCrystal.ε i v) :
    c.wordCrystal.f i (u ++ v) = (c.wordCrystal.f i v).map (u ++ ·) := by
  rw [wordCrystal_f_append, ite_eq_right h.not_gt]

/-- Highest-weight criterion for a concatenated word `u ++ v` in terms of `φ`. -/
theorem isHighestWeight_wordCrystal_append_iff_le_φ (u v : List B) :
    c.wordCrystal.IsHighestWeight (u ++ v) ↔
      c.wordCrystal.IsHighestWeight u ∧
        ∀ i : b.support, c.wordCrystal.ε i v ≤ c.wordCrystal.φ i u := by
  rw [← appendHom_apply c (u, v), c.appendHom.isHighestWeight_apply_iff,
    isHighestWeight_tensor_iff_le_φ]

/-- Highest-weight criterion for a concatenated word `u ++ v` in terms of simple-coroot pairings:
`u ++ v` is highest-weight in `c.wordCrystal` iff `u` is highest-weight and
`(c.wordCrystal.ε i v : ℤ) ≤ ⟨wt u, α_i^∨⟩` for every simple root `i`. -/
theorem isHighestWeight_wordCrystal_append_iff (u v : List B) :
    c.wordCrystal.IsHighestWeight (u ++ v) ↔
      c.wordCrystal.IsHighestWeight u ∧
        ∀ i : b.support,
          (c.wordCrystal.ε i v : ℤ) ≤ P.toLinearMap (c.wordCrystal.wt u) (P.coroot i) := by
  rw [← appendHom_apply c (u, v), c.appendHom.isHighestWeight_apply_iff,
    isHighestWeight_tensor_iff]

section PrefixStability

variable {c}

/-- Every prefix of a highest-weight word in `c.wordCrystal` is itself highest-weight. -/
theorem IsHighestWeight.of_isPrefix {u w : List B} (hpre : u <+: w)
    (hw : c.wordCrystal.IsHighestWeight w) : c.wordCrystal.IsHighestWeight u := by
  obtain ⟨v, rfl⟩ := hpre
  exact ((c.isHighestWeight_wordCrystal_append_iff u v).mp hw).1

/-- The weight of every prefix of a highest-weight word in `c.wordCrystal` lies in
`P.dominantChamber b`. -/
theorem IsHighestWeight.wt_mem_dominantChamber_of_isPrefix {u w : List B} (hpre : u <+: w)
    (hw : c.wordCrystal.IsHighestWeight w) : c.wordCrystal.wt u ∈ P.dominantChamber b :=
  (hw.of_isPrefix hpre).mem_dominantChamber

end PrefixStability

end WordAppend

section WordPower

variable {B : Type x₁} (c : NormalCrystal P b B)

/-- Equivalence between `{w : List B // w.length = k}` and `Fin k → B`. -/
def subtypeLengthEquivFin (B : Type x₁) (k : ℕ) :
    {w : List B // w.length = k} ≃ (Fin k → B) where
  toFun w i := w.val[i.val]'(by rw [w.property]; exact i.isLt)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := Subtype.ext <| List.ext_getElem (by simp [w.property]) fun _ _ _ ↦ by simp
  right_inv f := funext fun _ ↦ by simp

/-- Forward evaluation of `subtypeLengthEquivFin B k` returns the `i`-th entry of `w`. -/
@[simp, grind =] theorem subtypeLengthEquivFin_apply
    (k : ℕ) (w : {w : List B // w.length = k}) (i : Fin k) :
    subtypeLengthEquivFin B k w i = w.val[i.val]'(by rw [w.property]; exact i.isLt) := (rfl)

/-- Underlying list of `(subtypeLengthEquivFin B k).symm f` is `List.ofFn f`. -/
@[simp, grind =] theorem subtypeLengthEquivFin_symm_apply_val (k : ℕ) (f : Fin k → B) :
    ((subtypeLengthEquivFin B k).symm f).val = List.ofFn f := (rfl)

/-- Canonical `Fintype` instance on fixed-length words `{w : List B // w.length = k}` when `B` is
finite, transported from `Fin k → B`. -/
instance instFintypeSubtypeListLength [Fintype B] {k : ℕ} :
    Fintype {w : List B // w.length = k} :=
  Fintype.ofEquiv (Fin k → B) (subtypeLengthEquivFin B k).symm

/-- The **fixed-length word crystal** `B^k` on `{w : List B // w.length = k}`, obtained by
restricting `c.wordCrystal` to words of length `k`. -/
def wordPowerCrystal (k : ℕ) : NormalCrystal P b {w : List B // w.length = k} :=
  c.wordCrystal.restrict {w : List B | w.length = k} fun _ _ hadj hx ↦
    (c.length_eq_of_wordCrystal_graph_adj hadj).trans hx

/-- Defining equation for `TauCeti.NormalCrystal.wordPowerCrystal`. -/
theorem wordPowerCrystal_def (k : ℕ) :
    c.wordPowerCrystal k =
      c.wordCrystal.restrict {w : List B | w.length = k} fun _ _ hadj hx ↦
        (c.length_eq_of_wordCrystal_graph_adj hadj).trans hx := (rfl)

/-- The weight of `w` in `c.wordPowerCrystal k` equals `c.wordCrystal.wt w.1`. -/
@[simp, grind =]
theorem wordPowerCrystal_wt (k : ℕ) (w : {w : List B // w.length = k}) :
    (c.wordPowerCrystal k).wt w = c.wordCrystal.wt w.val := by
  rw [wordPowerCrystal_def]; exact restrict_wt (S := {w : List B | w.length = k}) w

/-- The raising string length `ε i` in `c.wordPowerCrystal k` equals `c.wordCrystal.ε i w.1`. -/
@[simp, grind =]
theorem wordPowerCrystal_ε (k : ℕ) (i : b.support) (w : {w : List B // w.length = k}) :
    (c.wordPowerCrystal k).ε i w = c.wordCrystal.ε i w.val := by
  rw [wordPowerCrystal_def]; exact restrict_ε (S := {w : List B | w.length = k}) w

/-- The lowering string length `φ i` in `c.wordPowerCrystal k` equals `c.wordCrystal.φ i w.1`. -/
@[simp, grind =]
theorem wordPowerCrystal_φ (k : ℕ) (i : b.support) (w : {w : List B // w.length = k}) :
    (c.wordPowerCrystal k).φ i w = c.wordCrystal.φ i w.val := by
  rw [wordPowerCrystal_def]; exact restrict_φ (S := {w : List B | w.length = k}) w

/-- Unattaching `(c.wordPowerCrystal k).e i w` recovers `c.wordCrystal.e i w.1`. -/
@[simp, grind =]
theorem unattach_wordPowerCrystal_e (k : ℕ) (i : b.support)
    (w : {w : List B // w.length = k}) :
    ((c.wordPowerCrystal k).e i w).unattach = c.wordCrystal.e i w.val := by
  rw [wordPowerCrystal_def]; exact unattach_restrict_e (S := {w : List B | w.length = k}) w

/-- Unattaching `(c.wordPowerCrystal k).f i w` recovers `c.wordCrystal.f i w.1`. -/
@[simp, grind =]
theorem unattach_wordPowerCrystal_f (k : ℕ) (i : b.support)
    (w : {w : List B // w.length = k}) :
    ((c.wordPowerCrystal k).f i w).unattach = c.wordCrystal.f i w.val := by
  rw [wordPowerCrystal_def]; exact unattach_restrict_f (S := {w : List B | w.length = k}) w

/-- Strict crystal morphism embedding `B^k` into `B*`. -/
def wordPowerHom (k : ℕ) : StrictHom (c.wordPowerCrystal k) c.wordCrystal :=
  c.wordCrystal.restrictHom {w : List B | w.length = k} fun _ _ hadj hx ↦
    (c.length_eq_of_wordCrystal_graph_adj hadj).trans hx

/-- Pointwise evaluation of `c.wordPowerHom k` forgets the length proof. -/
@[simp, grind =]
theorem wordPowerHom_apply (k : ℕ) (w : {w : List B // w.length = k}) :
    c.wordPowerHom k w = w.val := by
  change c.wordCrystal.restrictHom {w : List B | w.length = k} _ w = w.val; simp

private def wordPowerZeroEquiv (B : Type x₁) : {w : List B // w.length = 0} ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨[], rfl⟩
  left_inv w := Subtype.ext (List.eq_nil_of_length_eq_zero w.property).symm
  right_inv u := by cases u; rfl

/-- The length-zero word crystal `B^0` is strictly isomorphic to the central one-element crystal
of weight `0`. -/
def wordPowerZeroIso : StrictIso (c.wordPowerCrystal 0) (central 0 (by simp)) where
  toEquiv := wordPowerZeroEquiv B
  wt_toFun w := by simp [List.eq_nil_of_length_eq_zero w.property]
  e_toFun i w := by
    have he : (c.wordPowerCrystal 0).e i w = none := by
      rw [← Option.unattach_eq_none_iff, unattach_wordPowerCrystal_e,
        List.eq_nil_of_length_eq_zero w.property, wordCrystal_e_nil]
    simp [he]

/-- Forward evaluation of `c.wordPowerZeroIso` returns `PUnit.unit`. -/
@[simp, grind =]
theorem wordPowerZeroIso_apply (w : {w : List B // w.length = 0}) :
    c.wordPowerZeroIso w = PUnit.unit := (rfl)

/-- Underlying list of `c.wordPowerZeroIso.symm u` is `[]`. -/
@[simp, grind =]
theorem wordPowerZeroIso_symm_apply (u : PUnit) :
    (c.wordPowerZeroIso.symm u).val = [] :=
  List.eq_nil_of_length_eq_zero (c.wordPowerZeroIso.symm u).property

private def wordPowerSuccEquiv (B : Type x₁) (k : ℕ) :
    (B × {w : List B // w.length = k}) ≃ {w : List B // w.length = k + 1} where
  toFun p := ⟨p.1 :: p.2.val, congrArg Nat.succ p.2.property⟩
  invFun
    | ⟨x :: u, h⟩ => (x, ⟨u, Nat.succ.inj h⟩)
  left_inv
    | ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv
    | ⟨_ :: _, _⟩ => rfl

/-- Splitting a word of length `k + 1` into its head letter and length-`k` tail defines a strict
crystal isomorphism `B ⊗ B^k ≃ B^{k+1}`. -/
def wordPowerSuccIso (k : ℕ) :
    StrictIso (c.tensor (c.wordPowerCrystal k)) (c.wordPowerCrystal (k + 1)) where
  toEquiv := wordPowerSuccEquiv B k
  wt_toFun p := by obtain ⟨x, u⟩ := p; simp [wordPowerSuccEquiv]
  e_toFun i p := by
    obtain ⟨x, u⟩ := p
    apply Option.map_injective Subtype.val_injective
    rw [Option.map_map]
    change ((c.wordPowerCrystal (k + 1)).e i (wordPowerSuccEquiv B k (x, u))).unattach =
      Option.map (Subtype.val ∘ wordPowerSuccEquiv B k)
        ((c.tensor (c.wordPowerCrystal k)).e i (x, u))
    rw [unattach_wordPowerCrystal_e]
    change c.wordCrystal.e i (x :: u.val) = _
    rw [wordCrystal_e_cons, tensor_e, wordPowerCrystal_ε]
    split_ifs
    · simp [Option.map_map, Function.comp_def, wordPowerSuccEquiv]
    · rw [Option.map_map]
      have hfn : ((Subtype.val ∘ ⇑(wordPowerSuccEquiv B k)) ∘ fun v ↦ (x, v)) =
          ((x :: ·) ∘ Subtype.val) := funext fun _ ↦ rfl
      rw [hfn, ← Option.map_map]
      change _ = Option.map (x :: ·) ((c.wordPowerCrystal k).e i u).unattach
      rw [unattach_wordPowerCrystal_e]

/-- Underlying list of `c.wordPowerSuccIso k p` is `p.1 :: p.2.1`. -/
@[simp, grind =]
theorem wordPowerSuccIso_apply_val (k : ℕ) (p : B × {w : List B // w.length = k}) :
    (c.wordPowerSuccIso k p).val = p.1 :: p.2.val := (rfl)

/-- Inverse evaluation of `(c.wordPowerSuccIso k).symm` splits a cons word into head and tail. -/
@[simp, grind =]
theorem wordPowerSuccIso_symm_cons (k : ℕ) (x : B) (u : List B) (h : (x :: u).length = k + 1) :
    (c.wordPowerSuccIso k).symm ⟨x :: u, h⟩ = (x, ⟨u, Nat.succ.inj h⟩) := by
  apply EquivLike.injective (c.wordPowerSuccIso k)
  ext; simp

/-- Formal character of the central unit crystal `central 0 _` is `1 ∈ AddMonoidAlgebra ℤ X`. -/
theorem formalCharacter_central_zero :
    (central (P := P) (b := b) 0 (by simp) : NormalCrystal P b PUnit.{1}).formalCharacter = 1 := by
  rw [formalCharacter_def, Fintype.sum_unique, central_wt, AddMonoidAlgebra.one_def]

/-- Character power identity for fixed-length word crystals: `ch(B^k) = ch(B)^k` in
`AddMonoidAlgebra ℤ X`. -/
theorem formalCharacter_wordPowerCrystal [Fintype B] (k : ℕ) :
    (c.wordPowerCrystal k).formalCharacter = c.formalCharacter ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ← (wordPowerZeroIso.{u, v, w, x₁, 0} c).formalCharacter_eq,
      formalCharacter_central_zero]
  | succ k ih =>
    rw [(c.wordPowerSuccIso k).formalCharacter_eq, formalCharacter_tensor, ih, pow_succ']

end WordPower

section WordReverse

variable {B : Type x₁} (c : NormalCrystal P b B)

private def listReverseEquiv (B : Type x₁) : List B ≃ List B where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse

private lemma dual_wordCrystal_wt_reverse (w : List B) :
    c.dual.wordCrystal.wt w.reverse = c.wordCrystal.dual.wt w := by
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [List.reverse_cons, wordCrystal_wt_append, wordCrystal_wt_singleton, ih,
      c.wordCrystal.dual_wt (x :: u), c.wordCrystal.dual_wt u, c.dual_wt x, wordCrystal_wt_cons]
    abel

private lemma dual_wordCrystal_ε_φ_reverse (i : b.support) (w : List B) :
    c.dual.wordCrystal.ε i w.reverse = c.wordCrystal.φ i w ∧
      c.dual.wordCrystal.φ i w.reverse = c.wordCrystal.ε i w := by
  induction w with
  | nil => simp
  | cons x u ih =>
    obtain ⟨ihε, ihφ⟩ := ih
    rw [List.reverse_cons, wordCrystal_ε_append, wordCrystal_φ_append,
      wordCrystal_ε_singleton, wordCrystal_φ_singleton, dual_ε, dual_φ,
      wordCrystal_ε_cons, wordCrystal_φ_cons, ihε, ihφ]
    constructor <;> omega

private lemma dual_wordCrystal_e_reverse (i : b.support) (w : List B) :
    c.dual.wordCrystal.e i w.reverse = (c.wordCrystal.dual.e i w).map List.reverse := by
  induction w with
  | nil => simp
  | cons x u ih =>
    have hφ := (dual_wordCrystal_ε_φ_reverse c i u).2
    rw [List.reverse_cons, wordCrystal_e_append, wordCrystal_ε_singleton,
      wordCrystal_e_singleton, dual_ε, dual_e, dual_e, wordCrystal_f_cons, hφ]
    split_ifs <;> first | omega | simp [ih, Option.map_map, Function.comp_def]

/-- Contragredient word reversal `(B*)^∨ ≃ (B^∨)*` as a strict crystal isomorphism via
`List.reverse`. -/
def reverseIso : StrictIso c.wordCrystal.dual c.dual.wordCrystal where
  toEquiv := listReverseEquiv B
  wt_toFun := dual_wordCrystal_wt_reverse c
  e_toFun := dual_wordCrystal_e_reverse c

/-- Forward evaluation of `c.reverseIso` reverses the word `w`. -/
@[simp, grind =] theorem reverseIso_apply (w : List B) : c.reverseIso w = w.reverse := (rfl)

/-- Inverse evaluation of `c.reverseIso.symm` reverses the word `w`. -/
@[simp, grind =]
theorem reverseIso_symm_apply (w : List B) : c.reverseIso.symm w = w.reverse := by
  apply EquivLike.injective c.reverseIso; simp

end WordReverse

section TypeAOneWitnesses

private lemma typeAOne_eq_simpleIndex (i : (DynkinType.typeASimplyConnectedBase 1).support) :
    i.val = DynkinType.typeASimpleIndex 1 0 := by
  have hi := (DynkinType.mem_typeASimplyConnectedBase_support (n := 1) (k := i.val)).mp i.property
  ext; simp at hi ⊢; omega

private lemma typeAOne_root_apply (i : (DynkinType.typeASimplyConnectedBase 1).support) :
    (DynkinType.typeASimplyConnectedRootDatum 1).root i.val = fun _ ↦ 2 := by
  rw [typeAOne_eq_simpleIndex i, DynkinType.root_typeASimpleIndex]
  funext k; fin_cases k; decide

private lemma typeAOne_coroot_apply (i : (DynkinType.typeASimplyConnectedBase 1).support) :
    (DynkinType.typeASimplyConnectedRootDatum 1).coroot i.val = fun _ ↦ 1 := by
  rw [typeAOne_eq_simpleIndex i, DynkinType.coroot_typeASimpleIndex]
  funext k; fin_cases k; decide

/-- The standard two-element crystal on `Bool` (`false` of weight `+1`, `true` of weight `-1`) over
the pinned simply connected root datum of type `A₁` (`SL₂`). -/
def typeAOneStdCrystal :
    NormalCrystal (DynkinType.typeASimplyConnectedRootDatum 1)
      (DynkinType.typeASimplyConnectedBase 1) Bool where
  wt x := if x then fun _ ↦ -1 else fun _ ↦ 1
  e _ x := if x then some false else none
  f _ x := if x then none else some true
  ε _ x := if x then 1 else 0
  φ _ x := if x then 0 else 1
  f_eq_some_iff {i x y} := by cases x <;> cases y <;> simp
  wt_of_e_eq_some {i x y} h := by
    rw [typeAOne_root_apply i]
    cases x <;> cases y <;> simp at h
    funext k; fin_cases k; decide
  ε_eq_zero_iff {i x} := by cases x <;> simp
  ε_of_e_eq_some {i x y} h := by cases x <;> cases y <;> simp at h ⊢
  φ_eq_zero_iff {i x} := by cases x <;> simp
  φ_sub_ε i x := by
    rw [DynkinType.toLinearMap_typeASimplyConnectedRootDatum, typeAOne_coroot_apply i]
    cases x <;> decide

/-- Weight of `x : Bool` in `typeAOneStdCrystal`. -/
@[simp, grind =] theorem typeAOneStdCrystal_wt (x : Bool) :
    typeAOneStdCrystal.wt x = if x then fun _ ↦ -1 else fun _ ↦ 1 := (rfl)

/-- Raising operator `e i` of `typeAOneStdCrystal` on `x : Bool`. -/
@[simp, grind =] theorem typeAOneStdCrystal_e
    (i : (DynkinType.typeASimplyConnectedBase 1).support) (x : Bool) :
    typeAOneStdCrystal.e i x = if x then some false else none := (rfl)

/-- Lowering operator `f i` of `typeAOneStdCrystal` on `x : Bool`. -/
@[simp, grind =] theorem typeAOneStdCrystal_f
    (i : (DynkinType.typeASimplyConnectedBase 1).support) (x : Bool) :
    typeAOneStdCrystal.f i x = if x then none else some true := (rfl)

/-- Raising string length `ε i` of `typeAOneStdCrystal` on `x : Bool`. -/
@[simp, grind =] theorem typeAOneStdCrystal_ε
    (i : (DynkinType.typeASimplyConnectedBase 1).support) (x : Bool) :
    typeAOneStdCrystal.ε i x = if x then 1 else 0 := (rfl)

/-- Lowering string length `φ i` of `typeAOneStdCrystal` on `x : Bool`. -/
@[simp, grind =] theorem typeAOneStdCrystal_φ
    (i : (DynkinType.typeASimplyConnectedBase 1).support) (x : Bool) :
    typeAOneStdCrystal.φ i x = if x then 0 else 1 := (rfl)

/-- Positive `[Nontrivial]` witness on `List Bool`: the Yamanouchi word `[false, true]` is
highest-weight in `typeAOneStdCrystal.wordCrystal` (generating the trivial summand in
`B(ω₁) ⊗ B(ω₁)`). -/
theorem isHighestWeight_typeAOneStdCrystal_false_true :
    Nontrivial (List Bool) ∧ typeAOneStdCrystal.wordCrystal.IsHighestWeight [false, true] := by
  refine ⟨inferInstance, ?_⟩
  rw [isHighestWeight_iff_forall_ε_eq_zero]
  intro i; simp

/-- Negative `[Nontrivial]` witness on `List Bool`: the reversed word `[true, false]` is not
highest-weight in `typeAOneStdCrystal.wordCrystal` (raising sends `[true, false]` to
`[false, false]`). -/
theorem not_isHighestWeight_typeAOneStdCrystal_true_false :
    Nontrivial (List Bool) ∧ ¬ typeAOneStdCrystal.wordCrystal.IsHighestWeight [true, false] := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hmem : DynkinType.typeASimpleIndex 1 0 ∈
      (DynkinType.typeASimplyConnectedBase 1).support :=
    DynkinType.mem_typeASimplyConnectedBase_support.mpr (by simp)
  have h0 := h.ε_eq_zero ⟨DynkinType.typeASimpleIndex 1 0, hmem⟩
  simp at h0

/-- Combined `[Nontrivial]` separation witness for `IsHighestWeight` on `List Bool` over
`typeASimplyConnectedRootDatum 1`. -/
theorem exists_isHighestWeight_and_not_isHighestWeight_typeAOneStdCrystal :
    (∃ w : List Bool, typeAOneStdCrystal.wordCrystal.IsHighestWeight w) ∧
      (∃ w : List Bool, ¬ typeAOneStdCrystal.wordCrystal.IsHighestWeight w) :=
  ⟨⟨[false, true], isHighestWeight_typeAOneStdCrystal_false_true.2⟩,
    ⟨[true, false], not_isHighestWeight_typeAOneStdCrystal_true_false.2⟩⟩

end TypeAOneWitnesses

end TauCeti.NormalCrystal
